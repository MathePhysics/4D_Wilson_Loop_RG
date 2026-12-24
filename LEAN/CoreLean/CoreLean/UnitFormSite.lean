module

public import CoreLean.UnitFormBound

@[expose] public section

/-! # `lem:unit-form-walks`, (UF4e): the site bounds of the three terms of one cube

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "Terms of one cube": the value of `hLQ̃ν` at `b₀(c)` is
`(Lq_c)^{-1}L(Q̃ν)(c)`, of a norm of at most `2L³C_um` times the largest norm of `ν` on `B¹(c)`; the entries of the transpose
are bounded through the pairing; `(𝒢B)(b) = Σ_x β_{y,x}(b)^T B̃(y, x)`.

* `CmapV_bond_le`: `‖C_V X(b)‖ ≤ (1 + 2L³C_b)M` if `‖X(b)‖ ≤ M`, `X` is at most `M` on the bonds of `B¹(c')` for the (at
  most one, `cb_injective`) bond `c' ∈ 𝖼(𝒪)` with `b₀(c') = b`, and the unit maps at `c'` have the bounds of
  `unit_bounds_small`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open scoped Classical in
/-- **The bound of `C` at a bond** from the bounds of the unit maps at the (at most one) coarse bond carrying it. -/
lemma CmapV_bond_le [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (X : Form1 N (nn (hS S) S.mT S.k n)) {Cb M : ℝ} (hM0 : 0 ≤ M)
    (hCb : 0 ≤ Cb) (hb : ‖X b.1 b.2‖ ≤ M)
    (hA : ∀ c' ∈ cO S n, cb (hS S) S.mT S.k n c' = b →
      ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
        RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      (∀ B, ‖((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) B‖ ≤
        Cb * normC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 B) ∧
      (∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z → ‖X ν z‖ ≤ M)) :
    ‖CmapV S n V X b.1 b.2‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * M := by
  have hL3 : 0 ≤ 2 * Lr (hS S) ^ 3 := by have := Lr_pos (hS S); positivity
  set D := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n X) with hD
  have e : CmapV S n V X b.1 b.2 = restrictStarV S n X b.1 b.2 - hmapV S n V D b.1 b.2 := rfl
  have h1 : ‖restrictStarV S n X b.1 b.2‖ ≤ M := by
    unfold restrictStarV
    split_ifs
    · exact hb
    · simpa using hM0
  have h2 : ‖hmapV S n V D b.1 b.2‖ ≤ 2 * Lr (hS S) ^ 3 * Cb * M := by
    unfold hmapV
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases hex : ∃ c' ∈ Finset.univ.filter (· ∈ cO S n), cb (hS S) S.mT S.k n c' = b
    · obtain ⟨c0, hc0F, hcb⟩ := hex
      rw [Finset.sum_eq_single c0 (fun c' hc' hne => by
          rw [deltaB_apply, if_neg]
          rintro ⟨e1, e2⟩
          exact hne (cb_injective hn ((Prod.ext e1.symm e2.symm).trans hcb.symm)))
        (fun h => absurd hc0F h)]
      rw [deltaB_apply, if_pos ⟨by rw [hcb], by rw [hcb]⟩]
      obtain ⟨hinv, hQ, hX⟩ := hA c0 (Finset.mem_filter.1 hc0F).2 hcb
      have hn' : normC (RetainedUnit.cm (hS S) S.mT S.k n c0) (hS S) c0.1 (restrictStarV S n X) ≤ M :=
        normC_le_of_bonds hM0 fun ν z hz => by
          unfold restrictStarV
          split_ifs
          · exact hX ν z hz
          · simpa using hM0
      calc ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
            RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c0) c0.1 (hS S)) (D c0)‖
          ≤ ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
            RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c0) c0.1 (hS S))‖ * ‖D c0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * Lr (hS S) ^ 3 * (Cb * M) :=
            mul_le_mul hinv ((hQ _).trans (mul_le_mul_of_nonneg_left hn' hCb)) (norm_nonneg _) hL3
        _ = 2 * Lr (hS S) ^ 3 * Cb * M := by ring
    · push_neg at hex
      rw [Finset.sum_eq_zero fun c' hc' => by
        rw [deltaB_apply, if_neg]
        rintro ⟨e1, e2⟩
        exact hex c' hc' (Prod.ext e1.symm e2.symm)]
      simp only [norm_zero]
      positivity
  rw [e]
  calc ‖restrictStarV S n X b.1 b.2 - hmapV S n V D b.1 b.2‖
      ≤ ‖restrictStarV S n X b.1 b.2‖ + ‖hmapV S n V D b.1 b.2‖ := norm_sub_le _ _
    _ ≤ M + 2 * Lr (hS S) ^ 3 * Cb * M := add_le_add h1 h2
    _ = _ := by ring

/-- **The boxes `B¹(c)` cover a bond at most eight times**, for any set of coarse bonds (the proof of
`sum_normC_sq_le`, which uses only that `𝖼'` is a set of bonds of `T^{(j+1)}`). -/
theorem sum_normC_sq_le_set [NeZero N] {h m k j : ℕ} (s : Finset (Fin 4 × CoarseL h m k j)) (hj : j < k)
    (B : Form1 N (nn h m k j)) :
    ∑ c ∈ s, normC (RetainedUnit.cm h m k j c) h c.1 B ^ 2 ≤ 8 * ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
  classical
  set Gw : Site (nn h m k (j + 1)) → ℝ := fun w =>
    ∑ ν, ∑ x : BlockPaths.Pts h, ‖B ν (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x))‖ ^ 2 with hGw
  have hGw0 (w : Site (nn h m k (j + 1))) : 0 ≤ Gw w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hc (c : Fin 4 × CoarseL h m k j) :
      normC (RetainedUnit.cm h m k j c) h c.1 B ^ 2 ≤ Gw c.2 + Gw (c.2 + unit _ c.1) := by
    refine (normC_sq_le _ h c.1 B).trans ?_
    calc ∑ ν, ∑ z, (if InBc (RetainedUnit.cm h m k j c) h c.1 z then ‖B ν z‖ ^ 2 else 0)
        ≤ ∑ ν, (∑ x : BlockPaths.Pts h, ‖B ν (LatticePaths.ofs (up h m k j c.2) (BlockPaths.offP h x))‖ ^ 2 +
            ∑ x : BlockPaths.Pts h,
              ‖B ν (LatticePaths.ofs (up h m k j (c.2 + unit _ c.1)) (BlockPaths.offP h x))‖ ^ 2) :=
          Finset.sum_le_sum fun ν _ => sum_inBc_le hj c.2 c.1 (fun z => ‖B ν z‖ ^ 2) fun _ => by positivity
      _ = _ := by rw [Finset.sum_add_distrib]
  have hall : ∑ c ∈ s, normC (RetainedUnit.cm h m k j c) h c.1 B ^ 2 ≤
      ∑ c : Fin 4 × CoarseL h m k j, (Gw c.2 + Gw (c.2 + unit _ c.1)) :=
    (Finset.sum_le_sum fun c _ => hc c).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun c _ _ => add_nonneg (hGw0 _) (hGw0 _))
  have hshift (μ : Fin 4) : ∑ w : Site (nn h m k (j + 1)), Gw (w + unit _ μ) = ∑ w, Gw w :=
    Fintype.sum_equiv (Equiv.addRight (unit _ μ)) _ _ fun _ => rfl
  have htot : ∑ w : Site (nn h m k (j + 1)), Gw w = ∑ b : Fin 4 × Site (nn h m k j), ‖B b.1 b.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [hGw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Fintype.sum_prod_type' (fun w x => ‖B ν (LatticePaths.ofs (up h m k j w) (BlockPaths.offP h x))‖ ^ 2)]
    exact (blockDec_bijective h m k j hj).sum_comp (fun z => ‖B ν z‖ ^ 2)
  refine hall.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, hshift, htot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- `Σ_{c ∈ s}‖δ_bY‖_c ≤ 8‖Y‖` for any set `s` of coarse bonds (`sum_normC_sq_le_set`, `normC_deltaB_le`). -/
lemma sum_normC_deltaB_le_set [NeZero N] {h m k j : ℕ} (s : Finset (Fin 4 × CoarseL h m k j)) (hj : j < k)
    (b : Fin 4 × FineL h m k j) (Y : Mat) :
    ∑ c ∈ s, normC (RetainedUnit.cm h m k j c) h c.1 (deltaB b Y) ≤ 8 * ‖Y‖ := by
  by_cases hY : Y = 0
  · subst hY
    simp only [map_zero, norm_zero, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
    unfold normC
    rw [← restrictCL_apply, map_zero, norm_zero]
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hsq := sum_normC_sq_le_set s hj (deltaB b Y)
  rw [sum_norm_sq_deltaB] at hsq
  have hpt : ∀ c, normC (RetainedUnit.cm h m k j c) h c.1 (deltaB b Y) =
      normC (RetainedUnit.cm h m k j c) h c.1 (deltaB b Y) ^ 2 / ‖Y‖ := fun c => by
    rw [normC_deltaB_le]
    split_ifs
    · field_simp
    · simp
  calc ∑ c ∈ s, normC (RetainedUnit.cm h m k j c) h c.1 (deltaB b Y)
      = (∑ c ∈ s, normC (RetainedUnit.cm h m k j c) h c.1 (deltaB b Y) ^ 2) / ‖Y‖ := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => hpt c
    _ ≤ 8 * ‖Y‖ ^ 2 / ‖Y‖ := div_le_div_of_nonneg_right hsq hY0.le
    _ = 8 * ‖Y‖ := by field_simp

open scoped Classical in
/-- `‖R_{𝖻^*}X‖_c ≤ ‖X‖_c`. -/
lemma normC_restrictStarV_le {S : SeqDom} {n : ℕ} (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4)
    (X : Form1 N (nn (hS S) S.mT S.k n)) : normC y (hS S) μ (restrictStarV S n X) ≤ normC y (hS S) μ X :=
  normC_le_of_bonds (norm_nonneg _) fun ν z hz => by
    have e : ‖X ν z‖ ≤ normC y (hS S) μ X := by
      rw [← restrictC_of_bond hz X]
      exact (norm_le_pi_norm ((restrictC y (hS S) μ X) ν) z).trans (norm_le_pi_norm (restrictC y (hS S) μ X) ν)
    unfold restrictStarV
    split_ifs
    · exact e
    · simpa using (norm_nonneg _).trans e

open scoped Classical in
/-- **The `ℓ¹` size of `Cδ_bZ` at `V`**: `Σ_{b'}‖(C_Vδ_bZ)(b')‖ ≤ (1 + 16L³C_b)‖Z‖`, given the bounds of the unit maps
at the coarse bonds `c'` whose box `B¹(c')` contains `b` (at the others `Q̃(c')δ_bZ = 0`, `Qt_deltaB_far`). -/
lemma sum_CmapV_deltaB_le [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (Z : Mat) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hA : ∀ c' ∈ cO S n, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 b.1 b.2 →
      ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
        RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      (∀ B, ‖((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) B‖ ≤
        Cb * normC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 B)) :
    ∑ b' : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖CmapV S n V (deltaB b Z) b'.1 b'.2‖ ≤
      (1 + 16 * Lr (hS S) ^ 3 * Cb) * ‖Z‖ := by
  have hL3 : 0 ≤ 2 * Lr (hS S) ^ 3 := by have := Lr_pos (hS S); positivity
  set D := fun c => ((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) (restrictStarV S n (deltaB b Z)) with hD
  set Y := fun c => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
    RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (D c) with hY
  set F := Finset.univ.filter (· ∈ cO S n)
  have hq : ∀ c ∈ F, ‖Y c‖ ≤ 2 * Lr (hS S) ^ 3 * Cb *
      normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (deltaB b Z) := fun c hc => by
    by_cases hin : BondBc (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 b.1 b.2
    · obtain ⟨hinv, hQ⟩ := hA c (Finset.mem_filter.1 hc).2 hin
      calc ‖Y c‖ ≤ ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
            RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))‖ * ‖D c‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 2 * Lr (hS S) ^ 3 * (Cb * normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (deltaB b Z)) :=
            mul_le_mul hinv ((hQ _).trans (mul_le_mul_of_nonneg_left (normC_restrictStarV_le _ _ _) hCb))
              (norm_nonneg _) hL3
        _ = _ := by ring
    · have h0 : D c = 0 := by
        show ((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)
          (restrictStarV S n (deltaB b Z)) = 0
        rw [Qt_deltaB_far hroom V c b Z hin, smul_zero]
      have hY0 : Y c = 0 := by
        show Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
          RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (D c) = 0
        rw [h0, map_zero]
      rw [hY0, norm_zero]
      have : 0 ≤ normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (deltaB b Z) := norm_nonneg _
      positivity
  have hsplit : ∀ b' : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖CmapV S n V (deltaB b Z) b'.1 b'.2‖ ≤
      ‖deltaB b Z b'.1 b'.2‖ + ∑ c ∈ F, ‖deltaB (cb (hS S) S.mT S.k n c) (Y c) b'.1 b'.2‖ := fun b' => by
    have e : CmapV S n V (deltaB b Z) b'.1 b'.2 =
        restrictStarV S n (deltaB b Z) b'.1 b'.2 - hmapV S n V D b'.1 b'.2 := rfl
    have e2 : hmapV S n V D b'.1 b'.2 = ∑ c ∈ F, deltaB (cb (hS S) S.mT S.k n c) (Y c) b'.1 b'.2 := by
      unfold hmapV
      rw [Finset.sum_apply, Finset.sum_apply]
    rw [e, e2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
    unfold restrictStarV
    split_ifs
    · exact le_rfl
    · simp
  calc ∑ b' : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖CmapV S n V (deltaB b Z) b'.1 b'.2‖
      ≤ ∑ b' : Fin 4 × Site (nn (hS S) S.mT S.k n), (‖deltaB b Z b'.1 b'.2‖ +
          ∑ c ∈ F, ‖deltaB (cb (hS S) S.mT S.k n c) (Y c) b'.1 b'.2‖) := Finset.sum_le_sum fun b' _ => hsplit b'
    _ = ‖Z‖ + ∑ c ∈ F, ‖Y c‖ := by
        rw [Finset.sum_add_distrib, sum_norm_deltaB, Finset.sum_comm]
        simp only [sum_norm_deltaB]
    _ ≤ ‖Z‖ + ∑ c ∈ F, 2 * Lr (hS S) ^ 3 * Cb *
          normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (deltaB b Z) :=
        add_le_add le_rfl (Finset.sum_le_sum hq)
    _ = ‖Z‖ + 2 * Lr (hS S) ^ 3 * Cb *
          ∑ c ∈ F, normC (RetainedUnit.cm (hS S) S.mT S.k n c) (hS S) c.1 (deltaB b Z) := by rw [Finset.mul_sum]
    _ ≤ ‖Z‖ + 2 * Lr (hS S) ^ 3 * Cb * (8 * ‖Z‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_normC_deltaB_le_set F hn b Z) (by positivity))
    _ = _ := by ring

open scoped Classical in
/-- `Σ_c‖(liftF F)(c)‖ ≤ Σ_b‖F(b)‖`: the layer bonds carrying bonds of `𝖻(𝒪)` correspond injectively to them. -/
lemma sum_liftFL_le [NeZero N] {S : SeqDom} {n : ℕ} (F : Form1 N (nn (hS S) S.mT S.k n)) :
    ∑ c : LBond (oldSeq S n), ‖liftFL S n F c‖ ≤ ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖F b.1 b.2‖ := by
  set φ : LBond (oldSeq S n) → Fin 4 × Site (nn (hS S) S.mT S.k n) :=
    fun c => if hc : FromBO S n c then hc.choose else (0, 0) with hφ
  set A := Finset.univ.filter (FromBO S n)
  have e1 : ∑ c : LBond (oldSeq S n), ‖liftFL S n F c‖ = ∑ c ∈ A, ‖F (φ c).1 (φ c).2‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [liftFL_of hc, hφ]
      simp only [dif_pos hc]
    · rw [liftFL_of_not hc, norm_zero]
  have hinj : Set.InjOn φ A := fun c1 h1 c2 h2 he => by
    have hc1 : FromBO S n c1 := (Finset.mem_filter.1 h1).2
    have hc2 : FromBO S n c2 := (Finset.mem_filter.1 h2).2
    have e1' : φ c1 = hc1.choose := by simp only [hφ, dif_pos hc1]
    have e2' : φ c2 = hc2.choose := by simp only [hφ, dif_pos hc2]
    rw [e1', e2'] at he
    apply Subtype.ext
    rw [← hc1.choose_spec.2, ← hc2.choose_spec.2, he]
  rw [e1, ← Finset.sum_image (f := fun b : Fin 4 × Site (nn (hS S) S.mT S.k n) => ‖F b.1 b.2‖) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _

open scoped Classical in
/-- **The site bound of `Ĉᵀ`**: `‖Ĉᵀμ(c)‖ ≤ N(1 + 16L³C_b)M` if `‖μ‖ ≤ M` where `Ĉδ_cZ` does not vanish for some `Z`
(`ntr(ZĈᵀμ(c)) = Σ_{c''}ntr(μ(c'')(Ĉδ_cZ)(c''))`, `sum_CmapV_deltaB_le`, `norm_le_of_ntr_le`). -/
lemma chatT_site_le [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (c : LBond (oldSeq S n)) (μ : LBond (oldSeq S n) → Mat) {Cb M : ℝ} (hCb : 0 ≤ Cb) (hM0 : 0 ≤ M)
    (hA : ∀ hc : FromBO S n c, ∀ c' ∈ cO S n,
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 hc.choose.1 hc.choose.2 →
      ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
        RetainedUnit.qc V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S))‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      (∀ B, ‖((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hS S) B‖ ≤
        Cb * normC (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 B))
    (hμ : ∀ c'', (∃ Z, chat S n V (Pi.single c Z) c'' ≠ 0) → ‖μ c''‖ ≤ M) :
    ‖chatT S n V μ c‖ ≤ N * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M) := by
  have hK : 0 ≤ 1 + 16 * Lr (hS S) ^ 3 * Cb := by have := Lr_pos (hS S); positivity
  refine norm_le_of_ntr_le (by positivity) fun Z => ?_
  have hpair : ntr (Z * chatT S n V μ c) =
      ∑ c'', (1 : ℂ) * ntr (μ c'' * chat S n V (Pi.single c Z) c'') := by
    rw [← wpair_single, wpair_symm, chatT_spec, wpair_apply]
  have hsum : ∑ c'' : LBond (oldSeq S n), ‖chat S n V (Pi.single c Z) c''‖ ≤
      (1 + 16 * Lr (hS S) ^ 3 * Cb) * ‖Z‖ := by
    simp only [chat_apply]
    refine (sum_liftFL_le _).trans ?_
    by_cases hc : FromBO S n c
    · have hbO := hc.choose_spec.1
      have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
      have e2 : (Pi.single c Z : LBond (oldSeq S n) → Mat) = Pi.single (lbOf hn hc.choose hbO) Z := by
        rw [hcl]
      rw [e2, formOfDataL_single hn hbO]
      exact sum_CmapV_deltaB_le hn hroom V hc.choose Z hCb (hA hc)
    · rw [formOfDataL_single_not hn hc]
      have e0 : CmapV S n V 0 = 0 := map_zero (CmapVL S n V)
      rw [e0]
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
      positivity
  rw [hpair]
  calc ‖∑ c'', (1 : ℂ) * ntr (μ c'' * chat S n V (Pi.single c Z) c'')‖
      ≤ ∑ c'', ‖(1 : ℂ) * ntr (μ c'' * chat S n V (Pi.single c Z) c'')‖ := norm_sum_le _ _
    _ ≤ ∑ c'', M * ‖chat S n V (Pi.single c Z) c''‖ := Finset.sum_le_sum fun c'' _ => by
        by_cases h0 : chat S n V (Pi.single c Z) c'' = 0
        · rw [h0]; simp [ntr]
        · rw [one_mul]
          exact (norm_ntr_le_mul _ _).trans (mul_le_mul_of_nonneg_right (hμ c'' ⟨Z, h0⟩) (norm_nonneg _))
    _ = M * ∑ c'', ‖chat S n V (Pi.single c Z) c''‖ := by rw [Finset.mul_sum]
    _ ≤ M * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * ‖Z‖) := mul_le_mul_of_nonneg_left hsum hM0
    _ = (1 + 16 * Lr (hS S) ^ 3 * Cb) * M * ‖Z‖ := by ring

open scoped Classical in
/-- **The site bound of `𝒢`**: `‖(𝒢X)(b)‖ ≤ N·8|P_h|C_b²M` if `B̃` at the centres of the blocks containing `b` is
bounded by `C_b‖·‖_c` and `X` is at most `M` on the bonds of their boxes: `ntr(Z(𝒢X)(b)) =
Σ_{y,x}ntr(B̃_{y,x}(δ_bZ)B̃_{y,x}(X))` (`g2op_spec`), the first factor vanishes unless `b` is a bond of the block of `y`
(`Btil_zero_of_block`), and the boxes cover `b` at most eight times (`sum_normC_deltaB_le_set`). -/
lemma g2op_site_le [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (X : Form1 N (nn (hS S) S.mT S.k n)) {Cb M : ℝ} (hCb : 0 ≤ Cb)
    (hM0 : 0 ≤ M)
    (hB : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), Bm (up (hS S) S.mT S.k n y) (hS S) b.2 →
      Bm (up (hS S) S.mT S.k n y) (hS S) (b.2 + unit _ b.1) →
      (∀ (x : BlockPaths.Pts (hS S)) (B' : Form1 N (nn (hS S) S.mT S.k n)),
        ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x B'‖ ≤ Cb * normC (up (hS S) S.mT S.k n y) (hS S) 0 B') ∧
      (∀ ν z, BondBc (up (hS S) S.mT S.k n y) (hS S) 0 ν z → ‖X ν z‖ ≤ M)) :
    ‖g2op S n V X b.1 b.2‖ ≤ N * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2 * M) := by
  refine norm_le_of_ntr_le (by positivity) fun Z => ?_
  have hG : ntr (Z * g2op S n V X b.1 b.2) = G2bil S n V (deltaB b Z) X := by
    rw [← pF_deltaB, g2op_spec]
  rw [hG]
  unfold G2bil
  set F := Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1))
  set F' := Finset.univ.filter (fun x : BlockPaths.Pts (hS S) => BlockPaths.offP (hS S) x ≠ 0)
  have hterm : ∀ y ∈ F, ∀ x ∈ F',
      ‖ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x (deltaB b Z) * Btil V (up (hS S) S.mT S.k n y) (hS S) x X)‖ ≤
        Cb ^ 2 * M * normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z) := fun y _ x _ => by
    by_cases hin : Bm (up (hS S) S.mT S.k n y) (hS S) b.2 ∧ Bm (up (hS S) S.mT S.k n y) (hS S) (b.2 + unit _ b.1)
    · obtain ⟨hBt, hX⟩ := hB y hin.1 hin.2
      calc _ ≤ ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x (deltaB b Z)‖ *
              ‖Btil V (up (hS S) S.mT S.k n y) (hS S) x X‖ := norm_ntr_le_mul _ _
        _ ≤ (Cb * normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z)) * (Cb * M) :=
            mul_le_mul (hBt x _) ((hBt x X).trans (mul_le_mul_of_nonneg_left (normC_le_of_bonds hM0 hX) hCb))
              (norm_nonneg _) (mul_nonneg hCb (norm_nonneg _))
        _ = _ := by ring
    · have h0 : Btil V (up (hS S) S.mT S.k n y) (hS S) x (deltaB b Z) = 0 :=
        Btil_zero_of_block hroom V _ x _ fun ρ z hz hz' => by
          rw [deltaB_apply, if_neg]
          rintro ⟨e1, e2⟩
          subst e1; subst e2
          exact hin ⟨hz, hz'⟩
      rw [h0, Matrix.zero_mul]
      have : 0 ≤ normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z) := norm_nonneg _
      simp only [ntr, Matrix.trace_zero, mul_zero, norm_zero]
      positivity
  set e : Site (nn (hS S) S.mT S.k (n + 1)) ↪ Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) :=
    ⟨fun y => ((0 : Fin 4), y), fun y y' h => (Prod.ext_iff.1 h).2⟩
  have hcnt : ∑ y ∈ F, normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z) ≤ 8 * ‖Z‖ := by
    have := sum_normC_deltaB_le_set (F.map e) hn b Z
    rwa [Finset.sum_map] at this
  have hcard : (F'.card : ℝ) ≤ Fintype.card (BlockPaths.Pts (hS S)) := by
    exact_mod_cast Finset.card_le_univ _
  have hNM : 0 ≤ Cb ^ 2 * M := by positivity
  calc ‖∑ y ∈ F, ∑ x ∈ F', ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x (deltaB b Z) *
          Btil V (up (hS S) S.mT S.k n y) (hS S) x X)‖
      ≤ ∑ y ∈ F, ∑ x ∈ F', ‖ntr (Btil V (up (hS S) S.mT S.k n y) (hS S) x (deltaB b Z) *
          Btil V (up (hS S) S.mT S.k n y) (hS S) x X)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => norm_sum_le _ _)
    _ ≤ ∑ y ∈ F, ∑ _x ∈ F', Cb ^ 2 * M * normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z) :=
        Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun x hx => hterm y hy x hx
    _ = (F'.card : ℝ) * (Cb ^ 2 * M) * ∑ y ∈ F, normC (up (hS S) S.mT S.k n y) (hS S) 0 (deltaB b Z) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * (Cb ^ 2 * M) * (8 * ‖Z‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcard hNM) hcnt
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2 * M * ‖Z‖ := by ring

end WalkFamilies
end CoreLean

end
