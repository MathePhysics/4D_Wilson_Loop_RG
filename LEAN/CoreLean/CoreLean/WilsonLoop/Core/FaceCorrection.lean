module

public import CoreLean.BlockFormBumpCube
public import CoreLean.WilsonLoop.Core.FaceField
public import CoreLean.WilsonLoop.Core.PlaquetteActionExpansion
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The correction of a linearised average at one bond

The proof of `prop:wilson-local-complex` (Step A, by the route of this folder) changes a field near
the old region without a change of its linearised averages.  The averages are corrected bond by
bond: for a bond `c` of a layer `j ≥ 1`, a gauge field `U` with small plaquettes near `c` and
`v ∈ 𝔤` there is a form `Z` with values in `𝔤` on the fine bonds which join the two blocks of `c`,
whose linearised average is `v` at `c` and `0` at the other bonds.

The size of `Z` is `L^j ‖v‖`, a factor `L^j` more than that of a smooth form with this average.
The derivative of the action in the direction `Z` is nevertheless of the right size, as the
covariant exterior derivative of `Z` is `C‖v‖/a₀`, on `L^{3j}` plaquettes only: for plaquettes of at
most `α (a₀/a_j)²` in the two blocks it is at most `C α a_j ‖v‖`, without a power of `L^j`.  And no
plaquette with a corner outside the two blocks contributes.

## Main definitions

* `SequenceOperators.IsFaceCorrection G U c v C Z`: the properties of the correction.

## Main statements

* `SequenceOperators.exists_isFaceCorrection`: the corrections exist.
* `SequenceOperators.IsFaceCorrection.average_eq_zero`: the averages at the other bonds.
* `SequenceOperators.IsFaceCorrection.norm_fderiv_plaquetteActionOn_le`: the derivative of the
  action.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

/-- A linear map near a multiple of the identity on a real subspace of matrices which it maps into
itself is onto there, with the bound of the inverse. -/
theorem exists_mem_of_norm_sub_smul_le {N : ℕ} {V : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ)}
    (T : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) (hT : ∀ w ∈ V, T w ∈ V) {q : ℝ}
    (hq : 0 < q) (h : ∀ w ∈ V, ‖T w - q • w‖ ≤ q / 2 * ‖w‖) {v : Matrix (Fin N) (Fin N) ℂ}
    (hv : v ∈ V) : ∃ w ∈ V, T w = v ∧ q / 2 * ‖w‖ ≤ ‖v‖ := by
  have hle : ∀ w ∈ V, q / 2 * ‖w‖ ≤ ‖T w‖ := fun w hw ↦ by
    have h1 := norm_sub_norm_le (q • w) (q • w - T w)
    rw [sub_sub_cancel, norm_sub_rev, norm_smul, Real.norm_of_nonneg hq.le] at h1
    linarith [h w hw]
  have hinj : Function.Injective (T.restrict hT) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext ?_
    have h0 : T w = 0 := congrArg Subtype.val hw
    have h1 := hle w w.2
    rw [h0, norm_zero] at h1
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (by positivity))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨v, hv⟩
  have hw' : T w = v := congrArg Subtype.val hw
  exact ⟨w, w.2, hw', hw' ▸ hle w w.2⟩

namespace SequenceOperators

variable {S : SeqDom}

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

variable {c : LBond S} {U : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {w : Matrix (Fin N) (Fin N) ℂ}

/-! ### The correction of the average at one bond -/

/-- **A correction of the average at a bond `c` of the layers** (route of Step A of
`prop:wilson-local-complex`): a form `Z` with values in `𝔤` on the fine bonds which join the two
blocks of `c`, whose linearised average at `c` is `v`, whose covariant exterior derivative vanishes
at the plaquettes with a corner outside the two blocks and has a sum of at most
`C L^{3j} ‖v‖/a₀`. -/
structure IsFaceCorrection (G : GaugeGroup N) (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (v : Mat) (C : ℝ) (Z : Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- The values lie in `𝔤`. -/
  mem_lie : ∀ i x, Z i x ∈ G.lie
  /-- The form lives on the fine bonds which join the two blocks. -/
  crosses : ∀ i x, Z i x ≠ 0 → S.ef x ∈ S.Δy (c.1.1, c.1.2.1) ∧
    S.bend 0 (S.ef x) i ∈ S.Δy (c.1.1, S.bend c.1.1 c.1.2.1 c.1.2.2)
  /-- The average at `c`. -/
  average_eq : Qseq S (fun _ ↦ True) logM U Z c = v
  /-- The derivative lives on the plaquettes with their corners in the two blocks. -/
  plaqIn : ∀ i k x, D1 (a0 S : ℂ) U Z i k x ≠ 0 →
    PlaqIn (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) i k x
  /-- The sum of the derivative. -/
  sum_norm_D1_le : a0 S * ∑ x, ∑ i, ∑ k, ‖D1 (a0 S : ℂ) U Z i k x‖ ≤
    C * ((S.L : ℝ) ^ c.1.1) ^ 3 * ‖v‖

/-- **The correction does not change the average at another bond**, except at the coarser bonds
with `c` in or between their blocks. -/
theorem IsFaceCorrection.average_eq_zero [NeZero N] {v : Mat} {C : ℝ}
    {Z : Form1 N (SequenceAverages.N0 S)} (hZ : IsFaceCorrection G U c v C Z) {c' : LBond S}
    (hne : c' ≠ c) (h : c.1.1 < c'.1.1 → ¬InBlocks S c c') :
    Qseq S (fun _ ↦ True) logM U Z c' = 0 :=
  Qseq_eq_zero_of_crosses hZ.crosses hne h

/-- The straight average of the field over the face in the gauge `u`, and the bound of its values on
the bonds which the average reads. -/
theorem Qat_oneC_AdF1_faceField (hc : 1 ≤ c.1.1) :
    Qat S RelativeAverage.oneC (AdF1 u (faceField c u w)) (rowIndex S c) =
        ((((half S.L c.1.1 : ℝ) / (S.L : ℝ) ^ c.1.1) ^ 3 : ℝ) : ℂ) • w ∧
      (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ * ∑ e ∈ Bq S c.1.1 (initialFine S c) c.1.2.2,
        ‖AdF1 u (faceField c u w) e.2 e.1‖ ≤
          ((half S.L c.1.1 : ℝ) / (S.L : ℝ) ^ c.1.1) ^ 3 * ‖w‖ := by
  have hy := initialFine_inLat S c
  have hn : (0 : ℝ) < (S.L : ℝ) ^ c.1.1 := pow_pos (Nat.cast_pos.2 S.Lpos) _
  rw [AdF1_faceField]
  constructor
  · rw [Qat_one S _ (rowIndex_mem S c)]
    exact Qt_faceWeight (j := c.scale) hc c.2.1 hy _ w fun x ↦ ite_eq_left rfl
  · have h : ∑ e ∈ Bq S c.1.1 (initialFine S c) c.1.2.2, ‖(if e.2 = c.1.2.2 then
        ((faceWeight S c.1.1 (initialFine S c) c.1.2.2 e.1 : ℝ) : ℂ) • w else 0)‖ ≤
        (S.L : ℝ) ^ c.1.1 * (half S.L c.1.1 : ℝ) ^ 3 * ‖w‖ := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans ?_
      rw [Fintype.sum_prod_type]
      simp only [apply_ite norm, norm_zero, sum_ite_eq', mem_univ, ite_true, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg faceWeight_nonneg, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_univ_faceWeight (j := c.scale) hc c.2.1 hy).le
        (norm_nonneg _)
    calc _ ≤ (((S.L : ℝ) ^ c.1.1) ^ 4)⁻¹ *
          ((S.L : ℝ) ^ c.1.1 * (half S.L c.1.1 : ℝ) ^ 3 * ‖w‖) := by gcongr
      _ = _ := by field_simp

/-- **Every value in `𝔤` is the average of a correction** (route of Step A of
`prop:wilson-local-complex`), for a bond `c` of a layer `j ≥ 1`, at a gauge field whose plaquettes
in `rowBox S c`, the box of the sites within `3a_j/2` of the midpoint of `c`, are at most
`δ (a₀/a_{j-1})²`.  This is the unit of the layer below, and the box is larger than the two blocks
of `c`.  The numbers `δ > 0` and `C` depend on `L` and `G` only.

The field over the face has the size `L^j‖v‖`, but it is smooth along the face and vanishes at its
edges, so that its covariant exterior derivative has the size `‖v‖/a₀`, on `L^{3j}` plaquettes. -/
theorem exists_isFaceCorrection [NeZero N] (hGc : IsClosed G.mats) (hG : G.LieInput) {L : ℕ}
    (hL : 3 ≤ L) : ∃ δ > 0, ∃ C ≥ 0, ∀ S : SeqDom, S.L = L →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U → ∀ c : LBond S,
        1 ≤ c.1.1 → PlaqBoundHS U (rowBox S c) (δ * (a0 S / sp S.L S.k (c.1.1 - 1)) ^ 2) →
          ∀ v ∈ G.lie, ∃ Z, IsFaceCorrection G U c v C Z := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc
    NeZero.one_le L hL
  obtain ⟨δ₂, hδ₂, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc NeZero.one_le L hL
  obtain ⟨δ₃, hδ₃, hlie⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4, hε5⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧ ε ≤ δ₃ ∧
      C₁ * ε ≤ 1 / 2 := by
    refine ⟨min (1 / 4) (min δ₁ (min δ₂ (min δ₃ (1 / (2 * (C₁ + 1)))))), by positivity,
      by simp, by simp, by simp, by simp, ?_⟩
    calc _ ≤ (C₁ + 1) * (1 / (2 * (C₁ + 1))) := by
          gcongr
          · linarith
          · simp
      _ = 1 / 2 := by field_simp
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  refine ⟨ε / (19 * Real.sqrt N * (L : ℝ) ^ 2), by positivity, 6048, by norm_num,
    fun S hSL U hU c hc hP v hv ↦ ?_⟩
  have hs := fun l (hl : l < S.k) ↦ RetainedInteriorAveragesStep.level_size S hl
  have e : 19 * Real.sqrt N * (S.L : ℝ) ^ 2 * (ε / (19 * Real.sqrt N * (L : ℝ) ^ 2)) = ε := by
    rw [hSL]; field_simp
  obtain ⟨u, hu, hlog⟩ := rowBox_gauge_logs_on_box S U hU (by positivity) (by linarith) c hc hP
  rw [e] at hlog
  have hsm : HasSmallLogs U c u ε := fun i x hx hx' ↦
    hlog ⟨x, i, true⟩ (Xc_subset_rowBox S c hx) (Xc_subset_rowBox S c hx')
  have hB : ∀ b ∈ Bq S c.scale (initialFine S c) c.1.2.2, ∃ X : Mat,
      (U.gauge u) b.2 b.1 = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹ :=
    fun b hb ↦ hsm b.2 b.1 (mem_filter.1 hb).2.1 (mem_filter.1 hb).2.2
  -- the average of the field over the face, in the gauge `u`
  let T : Mat →ₗ[ℝ] Mat := ((RelativeAverage.AdL (u (initialFine S c))).toLinearMap ∘ₗ
    LinearMap.proj c ∘ₗ Qseq S (fun _ ↦ True) logM U ∘ₗ faceField c u).restrictScalars ℝ
  have hT : ∀ w, T w = Ad (u (initialFine S c))
      (Qseq S (fun _ ↦ True) logM U (faceField c u w) c) := fun w ↦ rfl
  set q : ℝ := ((half S.L c.1.1 : ℝ) / (S.L : ℝ) ^ c.1.1) ^ 3 with hq
  have hn : (0 : ℝ) < (S.L : ℝ) ^ c.1.1 := pow_pos (Nat.cast_pos.2 S.Lpos) _
  have hq1 : 1 / 27 ≤ q := by
    have hodd : (2 * half S.L c.1.1 + 1 : ℝ) = (S.L : ℝ) ^ c.1.1 := by
      exact_mod_cast two_half_add_one S.L_odd c.1.1
    have hr : (1 : ℝ) ≤ half S.L c.1.1 := by exact_mod_cast one_le_half (S := S) hc
    have h3 : 1 / 3 ≤ (half S.L c.1.1 : ℝ) / (S.L : ℝ) ^ c.1.1 := by
      rw [div_le_div_iff₀ (by norm_num) hn]
      linarith
    calc (1 / 27 : ℝ) = (1 / 3) ^ 3 := by norm_num
      _ ≤ q := pow_le_pow_left₀ (by norm_num) h3 3
  obtain ⟨w, hw, hwv, hwn⟩ := exists_mem_of_norm_sub_smul_le (V := GaugeGroup.lieSubmodule hG) T
    (fun w hw ↦ GaugeGroup.Ad_mem_lie (hu _) (hlie S hSL hs U hU c u hu hε.le hε4 hB _
      (faceField_mem_lie hu hw))) (by linarith : 0 < q) (fun w _ ↦ by
      obtain ⟨h1, h2⟩ := Qat_oneC_AdF1_faceField (u := u) (w := w) hc
      have h3 := hdiff S hSL hs (rowIndex_mem S c) (U.gauge u) hε.le hε2 hB
        (AdF1 u (faceField c u w))
      rw [hT, ← hcov S hSL hs U c u hu hε.le hε3 hB, qseq_rowIndex, ← Complex.coe_smul q w, ← h1]
      refine h3.trans ?_
      rw [mul_assoc]
      exact (mul_le_mul hε5 h2 (by positivity) (by norm_num)).trans_eq (by ring))
    (GaugeGroup.Ad_mem_lie (hu (initialFine S c)) hv)
  rw [G.opNorm_Ad (hu _)] at hwn
  refine ⟨faceField c u w, faceField_mem_lie hu hw, fun i x h ↦ faceField_crosses hc h, ?_,
    fun i k x h ↦ ((D1_faceField hu hU hc (by linarith) hsm i k x).2 h).2,
    (sum_norm_D1_faceField_le hu hU hc (by linarith) hsm).trans ?_⟩
  · have h := congrArg (Ad (u (initialFine S c))⁻¹) ((hT w).symm.trans hwv)
    simpa only [← Ad_mul, inv_mul_cancel, Ad_one] using h
  · have h : ‖w‖ ≤ 54 * ‖v‖ := by nlinarith [norm_nonneg w]
    calc _ ≤ 112 * ((S.L : ℝ) ^ c.1.1) ^ 3 * (54 * ‖v‖) := by gcongr
      _ = _ := by ring

/-- **The derivative of the action in the direction of a correction**: for plaquettes of at most
`α (a₀/a_j)²` in the two blocks of `c`, `j` its layer, and a weight of at most `z` there, it is at
most `z C α a_j ‖v‖`. -/
theorem IsFaceCorrection.norm_fderiv_plaquetteActionOn_le [NeZero N]
    (hU : LatticeKappa.IsGField G U) {v : Mat} {C : ℝ} {Z : Form1 N (SequenceAverages.N0 S)}
    (hZ : IsFaceCorrection G U c v C Z) (W : Finset (Site (SequenceAverages.N0 S)))
    (ζ : Site (SequenceAverages.N0 S) × Fin 4 × Fin 4 → ℝ) {z α : ℝ} (hz : 0 ≤ z) (hα : 0 ≤ α)
    (hP : ∀ p ∈ WilsonLoop.plaquettesIn W,
      PlaqIn (S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2) p.2.1 p.2.2 p.1 → |ζ p| ≤ z ∧
        hs (((plaq U p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) ≤ α * (a0 S / c.ac) ^ 2) :
    ‖fderiv ℂ (fun X ↦ WilsonLoop.plaquetteActionOn W ζ (expMul (a0 S : ℂ) X U)) 0 Z‖ ≤
      z * C * α * (c.ac * ‖v‖) := by
  have ha := a0_pos S
  have hac := c.ac_pos
  have hn : c.ac = (S.L : ℝ) ^ c.1.1 * a0 S := rfl
  rw [WilsonLoop.fderiv_plaquetteActionOn_expMul]
  have key : ∀ p ∈ WilsonLoop.plaquettesIn W, ‖(ζ p : ℂ) • fderiv ℂ (fun X ↦
      actionTerm (expMul (a0 S : ℂ) X U) p.2.1 p.2.2 p.1) 0 Z‖ ≤
        z * (a0 S ^ 2 * (α * (a0 S / c.ac) ^ 2)) * ‖D1 (a0 S : ℂ) U Z p.2.1 p.2.2 p.1‖ := by
    intro p hp
    rw [WilsonLoop.fderiv_actionTerm_expMul_zero ha.ne']
    by_cases h0 : D1 (a0 S : ℂ) U Z p.2.1 p.2.2 p.1 = 0
    · simp [h0, ntr]
    obtain ⟨h1, h2⟩ := hP p hp (hZ.plaqIn _ _ _ h0)
    have hW : ((plaq U p.2.1 p.2.2 p.1 : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      G.unitary _ (hU.hol_mem _)
    rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_eq_abs, mul_assoc, mul_assoc]
    gcongr
    exact (norm_ntr_mul_le _ _).trans (mul_le_mul ((hs_imW_le hW).trans h2)
      (hs_le_opNorm (NeZero.pos N) _) (hs_nonneg _) (by positivity))
  refine (norm_sum_le _ _).trans ((sum_le_sum key).trans ?_)
  rw [← mul_sum]
  have h1 : ∑ p ∈ WilsonLoop.plaquettesIn W, ‖D1 (a0 S : ℂ) U Z p.2.1 p.2.2 p.1‖ ≤
      ∑ x, ∑ i, ∑ k, ‖D1 (a0 S : ℂ) U Z i k x‖ := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans_eq ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _
  have h2 := (mul_le_mul_of_nonneg_left h1 ha.le).trans hZ.sum_norm_D1_le
  have hL := pow_pos (Nat.cast_pos.2 S.Lpos : (0 : ℝ) < S.L) c.1.1
  have h3 : a0 S * (α * (a0 S / c.ac) ^ 2) * ((S.L : ℝ) ^ c.1.1) ^ 3 = α * c.ac := by
    rw [hn]
    field_simp
  calc _ = z * (a0 S * (α * (a0 S / c.ac) ^ 2)) *
        (a0 S * ∑ p ∈ WilsonLoop.plaquettesIn W, ‖D1 (a0 S : ℂ) U Z p.2.1 p.2.2 p.1‖) := by ring
    _ ≤ z * (a0 S * (α * (a0 S / c.ac) ^ 2)) * (C * ((S.L : ℝ) ^ c.1.1) ^ 3 * ‖v‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = z * C * ‖v‖ * (a0 S * (α * (a0 S / c.ac) ^ 2) * ((S.L : ℝ) ^ c.1.1) ^ 3) := by ring
    _ = z * C * α * (c.ac * ‖v‖) := by rw [h3]; ring

end SequenceOperators

end CoreLean
