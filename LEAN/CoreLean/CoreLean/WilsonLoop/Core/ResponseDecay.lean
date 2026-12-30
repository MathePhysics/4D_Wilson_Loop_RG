module

public import CoreLean.WilsonLoop.Core.BlockPoint
public import CoreLean.WilsonLoop.Core.WeightedResponse
public import CoreLean.ParamFinalA
public import CoreLean.NearDerivDecay
public import CoreLean.RetainedGlobalHolder
public import CoreLean.RetainedUnitSupportKernels

/-!
# The response with zero averages decays from its source

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field": on the sequence with the single layer `T^{(j)}` the response `P f` with zero averages of a source `f` which vanishes at the points of a distance of less than `D a_j` from a domain `X` is at most `C e^{-θD} a_j³‖f‖_∞` in the norm `‖·‖_X` of the terms, which contains the value, the gradient, and the Hölder norm of the gradient at the scale `j`.
The weight of `prop:divergence-operators` is the largest of `e^{-θ d(·, y)}` over the blocks `y` which meet `X`. It is one on `X`, and at most `e^{-θ(D - 1)}` where the source does not vanish.

* `blockSetWeight`, `blockSetWeight_rate`: the weight.
* `xNormF_le_of_weighted`: the norm `‖·‖_X` from the norms with the weight.
* `exists_xNormF_landauResponse_le`: the decay.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Set Lattices SeqDom SequenceAverages SequenceIndex WalkLocal GaugeGroup PairConcrete SequenceOperators SmallFieldBlocks SFBounds RetainedSmallField LatticePaths Transports WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The weight of a set of blocks**: the largest of `e^{-θ d(·, y)}` over the blocks `y` of the set. -/
def blockSetWeight (S : SeqDom) (θ : ℝ) (Y : Finset (Bp S)) (hY : Y.Nonempty) : Bp S → ℝ := fun z ↦ Y.sup' hY fun y ↦ pfWeight S θ y z

omit [NeZero N] in
/-- The weight of a set of blocks has the rate `θ`. -/
theorem blockSetWeight_rate {θ : ℝ} (hθ : 0 ≤ θ) {Y : Finset (Bp S)} (hY : Y.Nonempty) : landauWeightOfRate θ (blockSetWeight S θ Y hY) := by
  refine ⟨fun z ↦ ?_, fun z z' ↦ Finset.sup'_le _ _ fun y hy ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hY
    exact ((pfWeight_rate hθ y).1 z).trans_le (Finset.le_sup' (fun y ↦ pfWeight S θ y z) hy)
  · exact ((pfWeight_rate hθ y).2 z z').trans (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y ↦ pfWeight S θ y z') hy) (Real.exp_pos _).le)

omit [NeZero N] in
/-- The weight is at least one at the blocks of the set. -/
theorem one_le_blockSetWeight {θ : ℝ} {Y : Finset (Bp S)} (hY : Y.Nonempty) {y : Bp S} (hy : y ∈ Y) : 1 ≤ blockSetWeight S θ Y hY y :=
  (pfWeight_self θ y).symm.trans_le (Finset.le_sup' (fun y' ↦ pfWeight S θ y' y) hy)

/-- **The norm of the terms on a domain from the norms with a weight**: if the weight is at least one at the blocks which meet `X`, every site has the scale `j`, and the sum of the two weighted norms of `u` is at most `K`, then `‖u‖_X ≤ 4K`. -/
theorem xNormF_le_of_weighted {j : ℕ} (hsc : ∀ x, S.toDomSeq.sc x = j) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {w : Bp S → ℝ} (hw : ∀ y, 0 < w y) {X : Set (Tor (ellT S.L S.mT))}
    (hX : ∀ x, S.ef x ∈ X → 1 ≤ w (blockPoint x)) {u : Form1 N (SequenceAverages.N0 S)} {K : ℝ}
    (hu : landauFieldNorm RelativeAverage.oneC w u + retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u ≤ K) :
    xNormF S X j β u ≤ 4 * K := by
  have hsp : ∀ x, vectorBlockSpacing S x = sp S.L S.k j := fun x ↦ by
    rw [vectorBlockSpacing, hsc, mul_comm]
    rfl
  have hsp0 : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hN0 : 0 ≤ landauFieldNorm RelativeAverage.oneC w u := landauFieldNorm_nonneg _ _ (fun y ↦ (hw y).le) _
  have hH0 : 0 ≤ retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u := solution_holder_local_norm_nonneg _ w hw β (-2) _ (blockPoint 0)
  have hK : 0 ≤ K := (add_nonneg hN0 hH0).trans hu
  have hNK : landauFieldNorm RelativeAverage.oneC w u ≤ K := (le_add_of_nonneg_right hH0).trans hu
  have hHK : retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u ≤ K := (le_add_of_nonneg_left hN0).trans hu
  -- the values and the gradient on `X`
  have hval : ∀ μ x, S.ef x ∈ X → sp S.L S.k j * ‖u μ x‖ ≤ K := fun μ x hx ↦ by
    have h1 := (le_landauValueNorm w (-1) u μ x).trans ((le_max_left _ _).trans hNK)
    rw [hsp, neg_neg, Real.rpow_one, mul_assoc] at h1
    exact (le_mul_of_one_le_left (by positivity) (hX x hx)).trans h1
  have hgrad : ∀ (q : Fin 4 × Fin 4) x, S.ef x ∈ X → sp S.L S.k j ^ 2 * ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖ ≤ K := fun q x hx ↦ by
    have h1 := (le_landauValueNorm w (-2) (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) RelativeAverage.oneC i.1 (u i.2)) q x).trans ((le_max_right _ _).trans hNK)
    rw [hsp, neg_neg, Real.rpow_two, mul_assoc] at h1
    exact (le_mul_of_one_le_left (by positivity) (hX x hx)).trans h1
  have h4 : K ≤ 4 * K := by linarith only [hK]
  refine max_le (max_le ?_ ?_) ?_
  · rw [← le_div_iff₀' hsp0]
    refine (supOn_le_iff (by positivity)).2 fun q hq ↦ ?_
    rw [le_div_iff₀' hsp0]
    exact (hval q.1 q.2 hq.1).trans h4
  · rw [← le_div_iff₀' (pow_pos hsp0 2)]
    refine (supOn_le_iff (by positivity)).2 fun q hq ↦ ?_
    rw [le_div_iff₀' (pow_pos hsp0 2)]
    exact (hgrad (q.1, q.2.1) q.2.2 hq.1).trans h4
  -- the Hölder norm of the gradient
  rw [← le_div_iff₀' (pow_pos hsp0 2)]
  refine (holderNormOn_le_iff (by positivity)).2 fun q x x' γ hP hne hd hγ ↦ ?_
  have hx : S.ef x ∈ X := hP (left_mem_pairBox S _ (by simp [squareOffsets]) x x')
  have hx' : S.ef x' ∈ X := hP (right_mem_pairBox S _ (by simp [squareOffsets]) x x')
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast d1_pos hne
  have ht : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := div_pos hd0 hL
  rw [le_div_iff₀' (pow_pos hsp0 2)]
  rcases le_or_gt (2 * Blocks.d1 x x') (S.L ^ j) with hnear | hfar
  · -- both points lie in the cube of the block of `x`
    obtain ⟨A, H, hA, hH, hAH, -, hdiff⟩ := local_box_envelopes RelativeAverage.oneC w hw β (-2) (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) RelativeAverage.oneC i.1 (u i.2)) (blockPoint x)
    have hscb : S.toDomSeq.sc (blockPoint x).1 = j := hsc _
    have h1 : Blocks.dinf x (blockPoint x).1 < S.L ^ S.toDomSeq.sc (blockPoint x).1 := by
      rw [hscb, ← hsc x]
      exact dinf_bc_lt x
    have h2 : Blocks.dinf x' (blockPoint x).1 < S.L ^ S.toDomSeq.sc (blockPoint x).1 := by
      rw [hscb]
      have e1 := dinf_bc_le (S := S) x
      rw [hsc x] at e1
      have e2 := Blocks.dinf_triangle x' x (blockPoint x).1
      have e3 := Blocks.dinf_le_d1 x x'
      rw [Blocks.dinf_comm] at e3
      have e4 : 2 * Blocks.half S.L j < S.L ^ j := (Nat.lt_succ_self _).trans_eq (Blocks.two_half_add_one S.L_odd j)
      have e5 : Blocks.dinf x (blockPoint x).1 ≤ Blocks.half S.L j := e1
      omega
    have h3 := hdiff q x x' γ h1 h2 hne (by rw [hscb]; exact hd) hγ
    rw [aB, hscb] at h3
    have h5 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad ((RelativeAverage.oneC : Config N (SequenceAverages.N0 S)).hol γ) (Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x') - Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖ ≤ H := by
      refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg ht.le _)).trans_eq ?_
      rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
    have h6 : sp S.L S.k j ^ 2 * H ≤ K := by
      have e1 : (a0 S * aB S (blockPoint x)) = sp S.L S.k j := by
        rw [aB, hscb, mul_comm]
        rfl
      rw [e1] at hAH
      have e2 : H ≤ sp S.L S.k j ^ (-2 : ℝ) * retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u :=
        ((le_add_of_nonneg_left hA).trans (le_mul_of_one_le_left (add_nonneg hA hH) (hX x hx))).trans hAH
      calc sp S.L S.k j ^ 2 * H ≤ sp S.L S.k j ^ 2 * (sp S.L S.k j ^ (-2 : ℝ) * retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = retainedDivergenceOperatorGradientNorm RelativeAverage.oneC w β u := by
          rw [← mul_assoc, Real.rpow_neg hsp0.le, Real.rpow_two, mul_inv_cancel₀ (pow_pos hsp0 2).ne', one_mul]
        _ ≤ K := hHK
    exact (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (h6.trans h4)
  · -- the points are far apart
    have h1 : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ 2 := by
      have e1 : (1 / 2 : ℝ) ≤ (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by
        rw [le_div_iff₀ hL]
        have : (S.L : ℝ) ^ j < 2 * Blocks.d1 x x' := by exact_mod_cast hfar
        linarith only [this]
      calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ (1 / 2 : ℝ) ^ (-β) := Real.rpow_le_rpow_of_nonpos (by norm_num) e1 (by linarith only [hβ])
        _ = 2 ^ β := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1.le
        _ = 2 := Real.rpow_one 2
    have h2 : ‖Ad ((RelativeAverage.oneC : Config N (SequenceAverages.N0 S)).hol γ) (Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x') - Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖ ≤ ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x'‖ + ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖ := by
      rw [RelativeAverage.hol_oneC, show Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x') = Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x' by simp [Ad]]
      exact norm_sub_le _ _
    have h3 := hgrad q x hx
    have h5 := hgrad q x' hx'
    calc sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad ((RelativeAverage.oneC : Config N (SequenceAverages.N0 S)).hol γ) (Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x') - Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖)
        ≤ sp S.L S.k j ^ 2 * (2 * (‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x'‖ + ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) (by positivity)
      _ = 2 * (sp S.L S.k j ^ 2 * ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x'‖ + sp S.L S.k j ^ 2 * ‖Dfw (aC S) RelativeAverage.oneC q.1 (u q.2) x‖) := by ring
      _ ≤ 4 * K := by linarith only [h3, h5]

omit [NeZero N] in
/-- Every site of the sequence with the single layer `T^{(j)}` has the scale `j`. -/
theorem sc_eq_of_single_layer {j : ℕ} (hΩ : S.Ω j = Set.univ) (hΩ' : S.Ω (j + 1) = ∅) (x : Site (SequenceAverages.N0 S)) : S.toDomSeq.sc x = j := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ((S.toDomSeq.mem_iff x j).1 (show S.ef x ∈ S.Ω j from hΩ ▸ Set.mem_univ _))
  have h1 : S.ef x ∈ S.Ω (j + 1) := (S.toDomSeq.mem_iff x (j + 1)).2 h
  rw [hΩ'] at h1
  exact h1

/-- **The source in the norm with the weight of a domain**: if the points at which `f` does not vanish have at least the distance `D a_j` from `X`, then the weighted norm of `f` is at most `e^{-θ(D - 1)} a_j³ ‖f‖_∞`. -/
theorem landauValueNorm_blockSetWeight_le {j : ℕ} (hsc : ∀ x, S.toDomSeq.sc x = j) (hΩ' : S.Ω (j + 1) = ∅) {θ : ℝ} (hθ : 0 ≤ θ) {X : Set (Tor (ellT S.L S.mT))} {Y : Finset (Bp S)} (hY : Y.Nonempty)
    (hYX : ∀ y ∈ Y, ∃ x, S.ef x ∈ X ∧ blockPoint x = y) {f : Form1 N (SequenceAverages.N0 S)} {M D : ℝ} (hM : 0 ≤ M) (hf : ∀ μ x, ‖f μ x‖ ≤ M)
    (hD : ∀ μ x, f μ x ≠ 0 → ∀ x', S.ef x' ∈ X → D ≤ (Blocks.dinf x' x : ℝ) / (S.L : ℝ) ^ j) :
    landauValueNorm (blockSetWeight S θ Y hY) (-3) f ≤ Real.exp θ * Real.exp (-(θ * D)) * (sp S.L S.k j ^ 3 * M) := by
  have hsp : ∀ x, vectorBlockSpacing S x = sp S.L S.k j := fun x ↦ by
    rw [vectorBlockSpacing, hsc, mul_comm]
    rfl
  have hsp0 : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  refine landauValueNorm_le _ _ _ fun μ x ↦ ?_
  rw [hsp, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  by_cases h0 : f μ x = 0
  · rw [h0, norm_zero, mul_zero]
    positivity
  have hw : landauSiteWeight (blockSetWeight S θ Y hY) x ≤ Real.exp θ * Real.exp (-(θ * D)) := by
    refine Finset.sup'_le hY (fun y ↦ pfWeight S θ y (blockPoint x)) fun y hy ↦ ?_
    obtain ⟨x', hx', rfl⟩ := hYX y hy
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := Lattices.SeqDom.dF_ge_dinf S hΩ' (bc S.toDomSeq x) (bc S.toDomSeq x')
    have h2 := hD μ x h0 x' hx'
    have h3 : Blocks.dinf x' x ≤ S.L ^ j + Blocks.dinf (bc S.toDomSeq x) (bc S.toDomSeq x') := by
      have e1 := dinf_bc_le (S := S) x
      have e2 := dinf_bc_le (S := S) x'
      rw [hsc] at e1 e2
      have e3 := Blocks.dinf_triangle x' (bc S.toDomSeq x') x
      have e4 := Blocks.dinf_triangle (bc S.toDomSeq x') (bc S.toDomSeq x) x
      rw [Blocks.dinf_comm (bc S.toDomSeq x) x, Blocks.dinf_comm (bc S.toDomSeq x') (bc S.toDomSeq x)] at e4
      have e5 := Blocks.two_half_add_one S.L_odd j
      omega
    have h4 : D - 1 ≤ (Blocks.dinf (bc S.toDomSeq x) (bc S.toDomSeq x') : ℝ) / (S.L : ℝ) ^ j := by
      have e1 : (Blocks.dinf x' x : ℝ) ≤ (S.L : ℝ) ^ j + Blocks.dinf (bc S.toDomSeq x) (bc S.toDomSeq x') := by exact_mod_cast h3
      have e2 := h2.trans (div_le_div_of_nonneg_right e1 hL.le)
      rw [add_div, div_self hL.ne'] at e2
      linarith only [e2]
    have h5 : D - 1 ≤ dB S (blockPoint x) (blockPoint x') := h4.trans h1
    have h6 := mul_le_mul_of_nonneg_left h5 hθ
    linarith only [h6]
  rw [mul_assoc]
  exact mul_le_mul hw (mul_le_mul_of_nonneg_left (hf μ x) (by positivity)) (by positivity) (by positivity)

/-- **The response with zero averages decays from its source** (Core, the proof of `lem:cell-energy`, "The fine field"): on a sequence with the single layer `T^{(j)}` and a large block size, let `f` vanish at the points of a distance of less than `D a_j` from a domain `X`. Then `‖P f‖_X ≤ C e^{-θD} a_j³ ‖f‖_∞`, with a rate `θ` which depends on `L` and `G` only, and a number `C` which depends on `β` too. -/
theorem exists_xNormF_landauResponse_le [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ (Mc : ℕ) (θ : ℝ), 0 < θ ∧ ∀ {β : ℝ}, 0 < β → β < 1 → ∃ C : ℝ, 0 < C ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → ∀ j : ℕ, S.Ω j = Set.univ → S.Ω (j + 1) = ∅ →
      ∀ (X : Set (Tor (ellT S.L S.mT))), (∃ x, S.ef x ∈ X) → ∀ (f : Form1 N (SequenceAverages.N0 S)) (M D : ℝ), 0 ≤ M → (∀ μ x, ‖f μ x‖ ≤ M) →
        (∀ μ x, f μ x ≠ 0 → ∀ x', S.ef x' ∈ X → D ≤ (Blocks.dinf x' x : ℝ) / (S.L : ℝ) ^ j) →
          xNormF S X j β (landauResponse hG S f) ≤ C * Real.exp (-(θ * D)) * (sp S.L S.k j ^ 3 * M) := by
  classical
  obtain ⟨m, Mc, θ, hθ, h⟩ := exists_weighted_landauResponse hG L
  refine ⟨Mc, θ, hθ, fun {β} hβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h hβ hβ1
  refine ⟨4 * (C * Real.exp θ), by positivity, fun S hS hMc j hΩ hΩ' X ⟨x₀, hx₀⟩ f M D hM hf hD ↦ ?_⟩
  obtain ⟨hm, h⟩ := h S hS hMc
  have hsc := sc_eq_of_single_layer (S := retainedBaseReblock S m hm (retained_base_cells hm)) (j := j) hΩ hΩ'
  have hY : (Finset.univ.filter fun y ↦ ∃ x, (retainedBaseReblock S m hm (retained_base_cells hm)).ef x ∈ X ∧ blockPoint (S := retainedBaseReblock S m hm (retained_base_cells hm)) x = y).Nonempty :=
    ⟨blockPoint x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, x₀, hx₀, rfl⟩⟩
  have hw := blockSetWeight_rate hθ.le hY
  have h1 := h _ hw f
  have h2 := landauValueNorm_blockSetWeight_le (S := retainedBaseReblock S m hm (retained_base_cells hm)) hsc hΩ' hθ.le (X := X) hY (fun y hy ↦ (Finset.mem_filter.1 hy).2) (f := f) hM hf hD
  have h3 := xNormF_le_of_weighted (S := retainedBaseReblock S m hm (retained_base_cells hm)) hsc hβ hβ1 hw.1 (X := X) (fun x hx ↦ one_le_blockSetWeight hY (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩)) (h1.trans (mul_le_mul_of_nonneg_left h2 hC.le))
  refine le_trans (le_of_eq rfl) (h3.trans_eq ?_)
  change 4 * (C * (Real.exp θ * Real.exp (-(θ * D)) * (sp S.L S.k j ^ 3 * M))) = _
  ring

end CoreLean.WilsonLoop

end
