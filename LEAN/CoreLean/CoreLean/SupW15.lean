module

public import CoreLean.SupW14

@[expose] public section

/-! # The supremum of a transposed walk term with or without a difference

BALABAN_CORE.tex, l. 9917. With `ρ = (7/8)δ_sf`, `ε = log L/(R_W M_w)`, `c_v = max(0, c_val)`, at a configuration with
frames of the cubes of the walk, the supremum on the block of `y` of `G'^T_ω g` is bounded by sums over the points of the
first cube `□` of `ω`:

* length `0`, `g = f`: `c_va_y²Σ_ze^{-ρd(y,z)}[f]_z` (`supT_nil_id`, the block bound of the input factor);
* length `0`, `g = D f`: `JLa_yΣ_ze^{-ρd(y,z)}[f]_z` (`supT_nil_D`, from `input_D_profile` at `p = y`);
* positive length, `g = f`: `B(Bc)^mΣ_z c·c_vL²a_y²[f]_ze^{-((ρ-2ε)/2)D_ω(z)}` (`supT_cons_id`);
* positive length, `g = D f`: `B(Bc)^mΣ_z c·JLa_y[f]_ze^{-((ρ-ε)/2)D_ω(z)}` (`supT_cons_D`),

the source being the sum of its block pieces on the blocks of `□` (`input_decomp`, and `input_decomp_id`: `h_□` vanishes
on the blocks of the points of `𝐁` outside `□`, `cutoff_zero_off_stencil`), the chain bounded by `transposed_sup_pos`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
open Classical in
/-- **The input factor without a difference is the sum over the block pieces on the blocks of its cube.** -/
lemma input_decomp_id {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (k : Fine → Mat) :
    (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) k =
      ∑ z ∈ ptsB hM hR q, (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) (blockPiece k z) := by
  conv_lhs => rw [← sum_blockPiece k]
  rw [map_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
  have h0 : hCDir (N := N) S hM hR hD q (blockPiece k z) = 0 := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • blockPiece k z x = 0
    by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
    · rw [cutoff_zero_off_stencil hM hR hD q z hz hx (by rw [dinf_self'' S]; omega)]
      simp
    · rw [blockPiece_of_not_mem k z hx, smul_zero]
  change hCDir (N := N) S hM hR hD q (cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q) (hCDir (N := N) S hM hR hD q (blockPiece k z))) = 0
  rw [h0, map_zero, map_zero]

/-- **Length `0`, no difference.** -/
theorem supT_nil_id (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (q : Cube S hM hR) (hq : CubeFrame hM hR hme heM hD U α q) (f : Fine → Mat) (y : Bp S) :
    nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q [] f) y ≤
      max 0 (scalarValueCoeff S N (dsf0 S)) * aB S y ^ 2 *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
  rw [walkT_nil_eq hM hR hme heM hD]
  have hF := input_id_of_frame hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hq
  have hS0 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  by_cases hy : y ∈ ptsB hM hR q
  · refine ((hF f y).2 hy).trans (le_of_eq ?_)
    simp only [aB]
    rw [pow_mul']
  · rw [(hF f y).1 hy]
    exact mul_nonneg (mul_nonneg hcv (by positivity)) hS0

/-- **Length `0`, a difference.** -/
theorem supT_nil_D (U Vq : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ J : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J) (q : Cube S hM hR)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (b : Bool) (κ : Fin 4) (f : Fine → Mat)
    (y : Bp S) :
    nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q [] (Dd b U κ f)) y ≤
      J * S.L * aB S y * ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
  rw [walkT_nil_eq hM hR hme heM hD, input_decomp hM hR hme heM hD U q b κ f]
  refine (nrmB_sum_le _ _ y).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hP := input_D_profile hme heM U Vq hM₃ hm he hR₀ hD hwide hC₁ hLip hJ0 hJ q hUVq hDataq b κ f y z
  have hR0 : 0 ≤ J * S.L * aB S y * (Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z) :=
    mul_nonneg (mul_nonneg (mul_nonneg hJ0 (Nat.cast_nonneg _)) (aB_pos S y).le)
      (mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  by_cases hy : y ∈ ptsB hM hR q
  · refine (hP.2 y hy).trans (le_of_eq ?_)
    rw [S.dF_self, mul_zero, Real.exp_zero, mul_one, S.dF_comm z.1 y.1]
    ring
  · rw [hP.1 y hy]
    exact hR0

/-- **Positive length, no difference.** -/
theorem supT_cons_id (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B c : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (q qn : Cube S hM hR) (l m : List (Cube S hM hR)) (hl : l.reverse = qn :: m)
    (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r) (hfn : CubeFrame hM hR hme heM hD U α qn)
    (hfq : CubeFrame hM hR hme heM hD U α q) (f : Fine → Mat) (y : Bp S) (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q, WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q l f) y ≤
      B * (B * c) ^ m.length * ∑ z ∈ ptsB hM hR q, c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 *
        aB S y ^ 2) * nrmB S f z * Real.exp (-((7 / 8 * dsf0 S -
          2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * Dω z)) := by
  rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl]
  refine (nrmB_smul_le _ _ y).trans ?_
  rw [norm_pow, norm_neg, norm_one, one_pow, one_mul, input_decomp_id hme heM hD U q f]
  have hε : 0 ≤ 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :=
    mul_nonneg zero_le_two (div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le)
  have hρδ : 7 / 8 * dsf0 S ≤ dsf0 S := by have := dsf0_pos S; linarith
  have hA : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2 :=
    mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity)) (by positivity)
  exact transposed_sup_pos hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond hB hCoef hε hρε hρδ hsum q qn m
    hfr hfn (ptsB hM hR q) _ y hA (fun z => nrmB S f z) (fun z => nrmB_nonneg _ _)
    (fun z => (input_id_profile hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hfq f y z).1)
    (fun z => (input_id_profile hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond q hfq f y z).2) Dω hDω

/-- **Positive length, a difference.** -/
theorem supT_cons_D (U Vq : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ C₂ B c J : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hJ0 : 0 ≤ J)
    (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J)
    (hρε : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * S.dF x.1 z.1)) ≤ c)
    (q qn : Cube S hM hR) (l m : List (Cube S hM hR)) (hl : l.reverse = qn :: m)
    (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r) (hfn : CubeFrame hM hR hme heM hD U α qn)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (b : Bool) (κ : Fin 4) (f : Fine → Mat) (y : Bp S)
    (Dω : Bp S → ℝ)
    (hDω : ∀ z ∈ ptsB hM hR q, WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (m ++ [q]) y z (Dω z)) :
    nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q l (Dd b U κ f)) y ≤
      B * (B * c) ^ m.length * ∑ z ∈ ptsB hM hR q, c * (J * S.L * aB S y) * nrmB S f z *
        Real.exp (-((7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * Dω z)) := by
  rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl]
  refine (nrmB_smul_le _ _ y).trans ?_
  rw [norm_pow, norm_neg, norm_one, one_pow, one_mul, input_decomp hM hR hme heM hD U q b κ f]
  have hε : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hρδ : 7 / 8 * dsf0 S ≤ dsf0 S := by have := dsf0_pos S; linarith
  have hA : 0 ≤ J * S.L * aB S y := mul_nonneg (mul_nonneg hJ0 (Nat.cast_nonneg _)) (aB_pos S y).le
  exact transposed_sup_pos hme heM U hM₃ hm he hR₀ hD hwide hC₁ hLip hC₂ hSecond hB hCoef hε hρε hρδ hsum q qn m
    hfr hfn (ptsB hM hR q) _ y hA (fun z => nrmB S f z) (fun z => nrmB_nonneg _ _)
    (fun z => (input_D_profile hme heM U Vq hM₃ hm he hR₀ hD hwide hC₁ hLip hJ0 hJ q hUVq hDataq b κ f y z).1)
    (fun z => (input_D_profile hme heM U Vq hM₃ hm he hR₀ hD hwide hC₁ hLip hJ0 hJ q hUVq hDataq b κ f y z).2)
    Dω hDω

end CoreLean.WalkFamilies
