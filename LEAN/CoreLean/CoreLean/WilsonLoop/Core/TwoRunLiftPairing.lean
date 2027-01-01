module

public import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunRowRemainder

/-!
# The difference of two lifts against a source in divergence form

## Main statements

* `TwoRunStep.blk_lift_sub_single_le` retains exponential decay from the input row.
* `TwoRunStep.sum_blk_lift_sub_single_le` sums this bound over the blocks of run A.
* `TwoRunStep.exists_pair_lift_sub_le` tests the difference against `D*k + Dψ + q`.

## Implementation notes

The decay is measured in run B. The block centres of A inject into those of B, so the sum
over the output blocks uses the same constant as the sum over the input blocks. Summation by
parts puts only forward differences of the field in the pairing.

## References

* Supplement `lem:two-run-parameter-operators` (the half rate in the proof),
  `prop:two-run-gradients` (the functions `μ₁` and `μ₂`).
* Core `lem:covariance`(i), `eq:summation`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies PairConcrete ConcretePairing RetainedUnit SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The scalar pairing bounded by a sum over blocks (Core `eq:summation`): a bound on the
product times the block volume contributes once per block. -/
theorem norm_pair0_le_of_blocks {S : SeqDom} {f g : Form0 N (SequenceAverages.N0 S)}
    {P : Bp S → ℝ} (h : ∀ y x, x ∈ blockC S y →
      (a0 S * aB S y) ^ 4 * (‖f x‖ * ‖g x‖) ≤ P y) :
    ‖pair0 (aC S) f g‖ ≤ ∑ y, P y := by
  have ha := a0_pos S
  rw [pair0, UnitSchur.sum_cells (blockC S) (blockC_partition S)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have hb := aB_pos S y
  calc
    _ ≤ ∑ _x ∈ blockC S y, P y / aB S y ^ 4 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
      rw [norm_mul, norm_pow, show ‖aC S‖ = a0 S from
        (Complex.norm_real _).trans (Real.norm_of_nonneg ha.le)]
      refine (mul_le_mul_of_nonneg_left (norm_ntr_le_mul _ _) (by positivity)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      exact le_of_eq_of_le (by ring) (h y x hx)
    _ = P y := by
      rw [Finset.sum_const, nsmul_eq_mul, card_blockC, mul_div_cancel₀ _ (by positivity)]

namespace TwoRunStep

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

omit [NeZero N] in
open scoped Classical in
/-- Extension by zero and pointwise projection preserve the input row
(Supplement `lem:two-run-parameter-operators`). -/
private theorem extRows_piFun_single {S : SeqDom} {D : Set (Tor (ellT S.L S.mT))}
    (row : retainedTripleSetRows (S := S) D) (Z : Mat) :
    extRows (S := S) D (piFun hG _ (Pi.single row Z)) = Pi.single row.val (piProj hG Z) := by
  classical
  funext c
  by_cases hc : c = row.val
  · subst c
    rw [extRows, dite_eq_left row.property, Pi.single_eq_same]
    change piProj hG (Pi.single (M := fun _ ↦ Mat) row Z row) = _
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hc, extRows]
  split_ifs with h
  · have hne : (⟨c, h⟩ : retainedTripleSetRows (S := S) D) ≠ row :=
      fun e ↦ hc (congrArg Subtype.val e)
    change piProj hG (Pi.single (M := fun _ ↦ Mat) row Z ⟨c, h⟩) = 0
    rw [Pi.single_eq_of_ne hne]
    simpa using proj_smul hG 0 Z
  · rfl

open scoped Classical in
/-- **Decay of one column of `Q₁H^B - H^A`** (Supplement `lem:two-run-parameter-operators`,
proof). The centre `z` of B represents the output block `y` of A. Projecting the matrix
at the input row to the complex Lie algebra costs at most `√N`. -/
theorem blk_lift_sub_single_le (hs : T.IsParameter Yc σ s)
    (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat)
    (y : Bp T.A) (z : Bp T.shift.fine) (hz : T.shift.fine.ef z.val = T.A.ef y.val) :
    (fieldKind1 ν.β).blk T.quadA.U
      (T.shift.fieldMap T.quadB.U
          (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
            (Pi.single row Z)) -
        retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s)
          (T.rowsA Yc σ (Pi.single row Z))) y ≤
      defectCount ν.RW * Real.exp (16 * ν.κ) * |ν.B| * (|ν.Cfam| * T.ε) * T.spacing⁻¹ *
        (Real.exp (-(ν.δfam / 2 * T.shift.fine.dF z.val (layerInitialCenter row.val).val)) *
          (√N * ‖Z‖)) := by
  classical
  let η := piFun hG _ (Pi.single (M := fun _ ↦ Mat) row Z)
  -- Projecting the datum commutes with reading the rows in A.
  have hrows : piFun hG _ (T.rowsA Yc σ (Pi.single row Z)) = T.rowsA Yc σ η := by
    funext c
    change piProj hG (T.rowsA Yc σ _ c) = _
    rw [T.rowsA_apply Yc σ s hs, T.rowsA_apply Yc σ s hs]
    rfl
  have hext : extRows (S := T.shift.fine) (T.zB Yc σ) η = Pi.single row.val (piProj hG Z) :=
    extRows_piFun_single row Z
  obtain ⟨_, _, h, hsum⟩ := T.exists_hasSum_lift
  have hε := T.ε_pos.le
  have hB := h.majorant_nonneg
  have h' := h.mono (ε' := |ν.Cfam| * T.ε) (dataKind_isBlockNorm _ T.termsB.le_RM)
    (mul_le_mul_of_nonneg_right (le_abs_self _) hε)
  change (fieldKind1 ν.β).blk T.quadA.U (T.shift.fieldMap T.quadB.U
    ((T.opsB Yc σ s).H η).val - ((T.opsA Yc σ s).H (piFun hG _
      (T.rowsA Yc σ (Pi.single row Z)))).val) y ≤ _
  rw [hrows]
  refine (h'.blk_le_of_hasSum (fieldKind1_isContinuousBlockSeminorm ν.β) (by positivity)
    ν.δfam_pos T.isFullA (T.numB.RW_eq.symm ▸ T.settingB) ν.κ_nonneg T.rate_le
    (fun c _ ↦ norm_extendParam_le (Real.exp_pos _).le (fun c ↦ hs.norm_le c.1 c.2) c)
    (fun ι hι ↦ ?_) (dataKind_blk_nonneg _ _ _) (hsum Yc σ s hs η) y z hz).trans ?_
  · rw [← (h.walk ι).walkParam_eq] at hι
    refine (ParameterFamilies.X_subset_ySigma hι).trans fun x hx ↦ hs.region_subset ?_
    rw [ParameterFamilies.ySigma_eq, region_fine_succ] at hx
    exact hx
  · rw [T.vectorBlockSpacing_A, T.numA.RW_eq, zpow_neg_one, hext, abs_of_nonneg hB]
    have := defectCount_nonneg ν.RW
    have := T.spacing_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [dataKind_blk_single, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    exact mul_le_mul_of_nonneg_left (opNorm_proj_le hG Z) (Real.exp_pos _).le

open scoped Classical in
/-- **The sum of the scaled block norms of one column** (Supplement
`lem:two-run-parameter-operators`, proof). The constant is uniform in the volume. -/
theorem sum_blk_lift_sub_single_le (hs : T.IsParameter Yc σ s)
    (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat) :
    ∑ y : Bp T.A, T.spacing ^ 2 * (fieldKind1 ν.β).blk T.quadA.U
      (T.shift.fieldMap T.quadB.U
          (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ) (T.opsB Yc σ s)
            (Pi.single row Z)) -
        retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s)
          (T.rowsA Yc σ (Pi.single row Z))) y ≤
      ν.defectConst * T.ε * √N * (T.spacing * ‖Z‖) := by
  classical
  choose z hz using T.shift.exists_bp_ef_eq T.E_eq
  have hinj : Function.Injective z := by
    intro y y' he
    apply Subtype.ext
    apply emb_injective T.A.Lpos (SequenceAverages.N0_eq T.A)
    change T.A.ef y.val = T.A.ef y'.val
    rw [← hz y, ← hz y', he]
  -- Sum in B over the image of the injection, then enlarge to all centres.
  let c := (layerInitialCenter row.val).val
  let w (v : Bp T.shift.fine) := Real.exp (-(ν.δfam / 2 * T.shift.fine.dF c v.val))
  have hsum : ∑ y : Bp T.A, w (z y) ≤
      Real.exp (2 * (ν.δfam / 2)) * (2 / (1 - Real.exp (-(ν.δfam / 2 / 4)))) ^ 4 := by
    have hsub : ∑ y : Bp T.A, w (z y) ≤ ∑ v, w v := by
      change ∑ y : Bp T.A, w ((⟨z, hinj⟩ : Bp T.A ↪ Bp T.shift.fine) y) ≤ _
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
        (Real.exp_pos _).le
    exact hsub.trans (T.isFullB.sum_exp_neg_dF_le (half_pos ν.δfam_pos) c)
  let K := defectCount ν.RW * Real.exp (16 * ν.κ) * |ν.B| * (|ν.Cfam| * T.ε)
  have ht := T.spacing_pos
  have hK : 0 ≤ K := by
    have := T.ε_pos
    have := defectCount_nonneg ν.RW
    unfold K
    positivity
  calc
    _ ≤ ∑ y : Bp T.A, T.spacing ^ 2 * (K * T.spacing⁻¹ * (w (z y) * (√N * ‖Z‖))) := by
      refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      unfold w
      rw [T.shift.fine.dF_comm]
      exact blk_lift_sub_single_le hs row Z y (z y) (hz y)
    _ = T.spacing * K * ((∑ y : Bp T.A, w (z y)) * (√N * ‖Z‖)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      field_simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum (by positivity))
        (by positivity : 0 ≤ T.spacing * K)).trans_eq ?_
      unfold K TwoRunNumbers.defectConst
      ring

/-- Summation by parts for a field supported within `2a₀` of `Z^B(σ)` (Supplement
`prop:two-run-gradients`). Only the scalar entry needs transport, within `3a₀`. -/
private theorem norm_pair_source_le {D : Form1 N (SequenceAverages.N0 T.A)}
    (hD : ∀ μ x, D μ x ≠ 0 → ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * a0 T.A)
    (hU : ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * a0 T.A) →
      ∀ μ, T.quadA.U μ x ∈ G.carrier)
    (k : Form2 N (SequenceAverages.N0 T.A)) (ψ : Form0 N (SequenceAverages.N0 T.A))
    (q : Form1 N (SequenceAverages.N0 T.A)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ μ μ' x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * a0 T.A) →
      T.spacing ^ 2 * ‖k μ μ' x‖ ≤ M ∧ T.spacing ^ 2 * ‖ψ x‖ ≤ M ∧
        T.spacing ^ 3 * ‖q μ x‖ ≤ M) :
    ‖pairForm1 (aC T.A) D (Ds2 (aC T.A) T.quadA.U k + D0 (aC T.A) T.quadA.U ψ + q)‖ ≤
      24 * M * ∑ y : Bp T.A, T.spacing ^ 2 * (fieldKind1 ν.β).blk T.quadA.U D y := by
  let B (y : Bp T.A) := (fieldKind1 ν.β).blk T.quadA.U D y
  let P := M * ∑ y, T.spacing ^ 2 * B y
  have hB (y) : 0 ≤ B y := retainedBlockNorm_field_nonneg _ _ D y
  have hP : 0 ≤ P := mul_nonneg hM (Finset.sum_nonneg fun y _ ↦
    mul_nonneg (sq_nonneg _) (hB y))
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  -- Both divergence terms reduce to this estimate on a single forward difference.
  have hgrad (i j : Fin 4) (g : Form0 N (SequenceAverages.N0 T.A))
      (hg : ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * a0 T.A) →
        T.spacing ^ 2 * ‖g x‖ ≤ M) :
      ‖pair0 (aC T.A) (Dfw (aC T.A) T.quadA.U i (D j)) g‖ ≤ P := by
    unfold P
    rw [Finset.mul_sum]
    refine norm_pair0_le_of_blocks fun y x hx ↦ ?_
    by_cases hd : Dfw (aC T.A) T.quadA.U i (D j) x = 0
    · rw [hd, norm_zero, zero_mul, mul_zero]
      exact mul_nonneg hM (mul_nonneg (sq_nonneg _) (hB y))
    have hnear : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * a0 T.A := by
      by_cases hx₀ : D j x = 0
      · obtain ⟨p, hp, hdist⟩ := hD j (x + unit _ i) fun e ↦ hd (by simp [Dfw, hx₀, e, Ad])
        exact ⟨p, hp, (dist_triangle_left _ _ (T.A.ef (x + unit _ i))).trans
          (by linarith [dist_ef_add_unit (S := T.A) x i])⟩
      obtain ⟨p, hp, hdist⟩ := hD j x hx₀
      exact ⟨p, hp, by linarith⟩
    have hd' : ‖Dfw (aC T.A) T.quadA.U i (D j) x‖ ≤ B y :=
      (norm_le_pi_norm _ (j, i)).trans ((le_add_of_nonneg_left
        (mul_nonneg (inv_nonneg.mpr (mul_nonneg ha.le (aB_pos T.A y).le))
          (norm_nonneg _))).trans (blk_field_le T.quadA.U ν.β D y hx))
    rw [← vectorBlockSpacing_of_mem T.A y hx, T.vectorBlockSpacing_A]
    exact le_of_eq_of_le (by ring) (mul_le_mul (hg x hnear)
      (mul_le_mul_of_nonneg_left hd' (sq_nonneg T.spacing)) (by positivity) hM)
  have hval (i : Fin 4) : ‖pair0 (aC T.A) (D i) (q i)‖ ≤ P := by
    unfold P
    rw [Finset.mul_sum]
    refine norm_pair0_le_of_blocks fun y x hx ↦ ?_
    by_cases hd : D i x = 0
    · rw [hd, norm_zero, zero_mul, mul_zero]
      exact mul_nonneg hM (mul_nonneg (sq_nonneg _) (hB y))
    obtain ⟨p, hp, hdist⟩ := hD i x hd
    have hq := (h i i x ⟨p, hp, by linarith⟩).2.2
    have hv : ‖D i x‖ ≤ a0 T.A * aB T.A y * B y :=
      (norm_le_pi_norm (fun j ↦ D j x) i).trans (norm_le_retainedBlockNorm_field _ _ D hx)
    rw [← vectorBlockSpacing_of_mem T.A y hx, T.vectorBlockSpacing_A] at hv ⊢
    refine (le_of_eq_of_le (by ring) (mul_le_mul hq
      (mul_le_mul_of_nonneg_left hv ht.le) (by positivity) hM)).trans_eq ?_
    ring
  -- Count at most sixteen curl terms, four scalar terms and four value terms.
  have hcurl : ‖pair1 (aC T.A) D (Ds2 (aC T.A) T.quadA.U k)‖ ≤ 4 * (4 * P) := by
    rw [pair1_Ds2']
    refine (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ (n := fun _ ↦ P) fun j _ ↦
      ?_).trans_eq (by simp)
    split_ifs
    · refine hgrad i j _ fun x hx ↦ ?_
      obtain ⟨p, hp, hd⟩ := hx
      exact (h i j x ⟨p, hp, by linarith⟩).1
    · exact norm_zero.trans_le hP
  have hscalar : ‖pair1 (aC T.A) D (D0 (aC T.A) T.quadA.U ψ)‖ ≤ 4 * P := by
    refine (norm_sum_le_of_le _ (n := fun _ ↦ P) fun i _ ↦ ?_).trans_eq (by simp)
    -- Shift the backward difference back to its starting site.
    rw [D0, pair0_comm', pair0_Dfw, pair0_comm', pair0_Dbw_shift]
    refine hgrad i i _ fun x hx ↦ ?_
    rw [norm_neg, G.opNorm_Ad (hU x hx i)]
    obtain ⟨p, hp, hd⟩ := hx
    exact (h i i _ ⟨p, hp, (dist_triangle _ (T.A.ef x) _).trans
      (by linarith [dist_ef_add_unit (S := T.A) x i])⟩).2.1
  have hq : ‖pair1 (aC T.A) D q‖ ≤ 4 * P :=
    (norm_sum_le_of_le _ fun i _ ↦ hval i).trans_eq (by simp)
  rw [map_add, map_add, pairForm1_apply, pairForm1_apply, pairForm1_apply]
  refine (norm_add_le_of_le (norm_add_le_of_le hcurl hscalar) hq).trans_eq ?_
  unfold P B
  ring

open scoped Classical in
variable (hG ν) in
/-- **The lift defect against a source in divergence form** (Supplement
`prop:two-run-gradients`, the terms with `μ₁` and `μ₂`). The datum is at one row of B, read in A
by restriction. The three source bounds are needed only within `4a₀` of `Z^B(σ)`. -/
theorem exists_pair_lift_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (k : Form2 N (SequenceAverages.N0 T.A)) (ψ : Form0 N (SequenceAverages.N0 T.A))
        (q : Form1 N (SequenceAverages.N0 T.A)) {M : ℝ},
        (∀ μ μ' x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * a0 T.A) →
          T.spacing ^ 2 * ‖k μ μ' x‖ ≤ M ∧ T.spacing ^ 2 * ‖ψ x‖ ≤ M ∧
            T.spacing ^ 3 * ‖q μ x‖ ≤ M) →
      ∀ (row : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ)) (Z : Mat),
        ‖pairForm1 (aC T.A)
          (T.shift.fieldMap T.quadB.U (retainedTripleSetLift (S := T.shift.fine) hG (T.zB Yc σ)
              (T.opsB Yc σ s) (Pi.single row Z)) -
            retainedTripleSetLift (S := T.A) hG (T.zA Yc σ) (T.opsA Yc σ s)
              (T.rowsA Yc σ (Pi.single row Z)))
          (Ds2 (aC T.A) T.quadA.U k + D0 (aC T.A) T.quadA.U ψ + q)‖ ≤
            C * T.ε * M * (T.spacing * ‖Z‖) := by
  classical
  obtain ⟨c, hc, _, _, hU⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  have := ν.defectConst_nonneg
  refine ⟨c, hc, 24 * ν.defectConst * √N, by positivity, ?_⟩
  intro T hT Yc σ s hs k ψ q M h row Z
  have ha := a0_pos T.A
  -- A test row supplies a point of Z, hence a site where the source bounds apply.
  have hM : 0 ≤ M := by
    obtain ⟨x, hx⟩ := GridMaps.exists_fine_near T.A row.val.1.2.1
    have hd : dist (T.A.ef x) row.val.1.2.1 ≤ 4 * a0 T.A := by
      rw [dist_comm, dist_eq_norm]
      linarith
    exact (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans
      (h 0 0 x ⟨_, row.property, hd⟩).1
  refine (norm_pair_source_le (T := T) (Yc := Yc) (σ := σ) ?_ ?_ k ψ q hM h).trans ?_
  · intro μ x hx
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    by_contra! hfar
    let X := (T.opsB Yc σ s).H (piFun hG _ (Pi.single row Z))
    let X' := (T.opsA Yc σ s).H (piFun hG _ (T.rowsA Yc σ (Pi.single row Z)))
    let x := y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)
    apply hx
    change T.shift.fieldMap T.quadB.U X.val μ x - X'.val μ x = 0
    have hA : X'.val μ x = 0 := ((mem_retainedTripleFineSpace_iff _).1 X'.property).2 μ x
      fun hmem ↦ (hfar _ (zA_subset_zB hs hmem.1)).not_ge (by simp [x, ha.le])
    rw [hA, sub_zero]
    refine (T.shift.firstQ_apply_cast T.quadB.U X.val μ y).trans ?_
    refine Qstep_apply_eq_zero (Nat.succ_pos _) _ fun ρ z hz ↦
      ((mem_retainedTripleFineSpace_iff _).1 X.property).2 ρ z fun hmem ↦ ?_
    exact (hfar _ hmem.1).not_ge (T.shift.dist_le_of_boxBond hz)
  · rintro x ⟨p, hp, hd⟩
    refine (hU T hT x fun z hz ↦ hs.fine_mem_of_dist_zB hp ?_).1
    linarith [dist_triangle (T.shift.fine.ef z) (T.A.ef x) p, T.a0_le_spacing]
  · refine (mul_le_mul_of_nonneg_left (sum_blk_lift_sub_single_le hs row Z)
      (by positivity : 0 ≤ 24 * M)).trans_eq ?_
    ring

end TwoRunStep

end CoreLean.WilsonLoop
