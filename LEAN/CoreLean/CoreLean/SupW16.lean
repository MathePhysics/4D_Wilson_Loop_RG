module

public import CoreLean.SupW15

@[expose] public section

/-! # (W1) bound of `fac·G'^T_ω𝒟'` in the supremum norms

BALABAN_CORE.tex, l. 9917. On the reversed walk of `(□, □₁, …, □_n)`, at a configuration with frames of its cubes, the
supremum of `fac·G'^T_ω𝒟'k` on the block of a point `y` of `□̃_n⁴` is at most `B_tθ^n𝔞_y^{p_𝒟'}Σ_{y' ∈ □̃⁴}e^{-δd_ω(y,y')}
‖k‖_{∞,Δ(y')}` (`supT_bound`), given `δ ≤ ((7/8)δ_sf - 2ε)/2`, `Bc ≤ θ`, and the four conditions on `B_t`: `c_v ≤ B_t`,
`JL ≤ B_t`, `Bc·c_vL² ≤ B_tθ`, `Bc·JL ≤ B_tθ`. The factors `a₀²` and `a₀` of `fac` combine with `a_y²` and `a_y` of the
bounds of `SupW15` into `𝔞_y² = (a₀a_y)²` and `𝔞_y`; the rates `ρ` and `(ρ - ε)/2`, `(ρ - 2ε)/2` exceed `δ`, and the walk
distance of the reversed walk is at most the distance for a walk of length `0` (`rev_isLow_nil`) and bounds the chains
otherwise (`rev_isLow`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The last step of the bounds: a constant below `B_tθ^n`, a nonnegative scale factor, and a sum below another. -/
lemma final_le {K Bt θ s S1 S2 : ℝ} (n : ℕ) (hK : K ≤ Bt * θ ^ n) (hK0 : 0 ≤ K) (hs : 0 ≤ s) (hS : S1 ≤ S2)
    (hS1 : 0 ≤ S1) : K * s * S1 ≤ Bt * θ ^ n * s * S2 :=
  (mul_le_mul_of_nonneg_left hS (mul_nonneg hK0 hs)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hs) (hS1.trans hS))

omit [NeZero N] in
/-- Lowering the rate of a weighted sum. -/
lemma sum_rate_le (X : Finset (Bp S)) (D n : Bp S → ℝ) (hD0 : ∀ z, 0 ≤ D z) (hn : ∀ z, 0 ≤ n z) {r δ : ℝ}
    (hδr : δ ≤ r) : ∑ z ∈ X, Real.exp (-(r * D z)) * n z ≤ ∑ z ∈ X, Real.exp (-(δ * D z)) * n z :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right hδr (hD0 z)))) (hn z)

/-- `‖a₀^k‖ = a₀^k`. -/
lemma norm_a0_pow (k : ℕ) : ‖(((SequenceAverages.a0 S : ℝ) : ℂ)) ^ k‖ = SequenceAverages.a0 S ^ k := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (SequenceAverages.a0_pos S)]

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **Length `0`, no difference.** -/
theorem supT_case_nil_id {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ} {α C₁ C₂ δ Bt θ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hδ0 : 0 ≤ δ) (hδρ : δ ≤ 7 / 8 * dsf0 S) (hZ : max 0 (scalarValueCoeff S N (dsf0 S)) ≤ Bt)
    (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) [q]) (hfq : CubeFrame hM hR hme heM hD U α q)
    (f : Fine → Mat) (y : Bp S) (hy9 : y.1 ∈ enl q 9) :
    SequenceAverages.a0 S ^ 2 * nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q [] f) y ≤
      Bt * θ ^ ([] : List (Cube S hM hR)).length * vectorBlockSpacing S y.1 ^ 2 *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q [] hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  have h1 := supT_nil_id hme heM U hM₃ hm he hR₀ hD Fact.out hC₁ hLip hC₂ hSecond q hfq f y
  set D := fun z : Bp S => (scalarWalkRev hD RW Fact.out q [] hq hc).dist y.1 z.1
  have h2 : ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z ≤
      ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      ((mul_le_mul_of_nonneg_left (rev_isLow_nil Fact.out hM₃ hq hc y z hy9) hδ0).trans
        (mul_le_mul_of_nonneg_right hδρ (S.dF_nonneg _ _))))) (nrmB_nonneg _ _)
  have h3 := sum_ptsB_le_enl hM₃ hq U f (fun z => δ * D z)
  have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have ha := SequenceAverages.a0_pos S
  have hvb : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  calc _ ≤ SequenceAverages.a0 S ^ 2 * (max 0 (scalarValueCoeff S N (dsf0 S)) * aB S y ^ 2 *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hcv (by positivity))))
          (by positivity)
    _ = max 0 (scalarValueCoeff S N (dsf0 S)) * vectorBlockSpacing S y.1 ^ 2 *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z := by rw [hvb]; ring
    _ ≤ _ := final_le 0 (by rw [pow_zero, mul_one]; exact hZ) hcv (by positivity) h3 hS1

open Classical in
/-- **Length `0`, a difference.** -/
theorem supT_case_nil_D {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ} {α C₁ J δ Bt θ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hJ0 : 0 ≤ J) (hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ J)
    (hδ0 : 0 ≤ δ) (hδρ : δ ≤ 7 / 8 * dsf0 S) (hZ : J * S.L ≤ Bt)
    (U Vq : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) [q])
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (b : Bool) (κ : Fin 4)
    (f : Fine → Mat) (y : Bp S) (hy9 : y.1 ∈ enl q 9) :
    SequenceAverages.a0 S ^ 1 * nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q [] (Dd b U κ f)) y ≤
      Bt * θ ^ ([] : List (Cube S hM hR)).length * vectorBlockSpacing S y.1 ^ 1 *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q [] hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  have h1 := supT_nil_D hme heM U Vq hM₃ hm he hR₀ hD Fact.out hC₁ hLip hJ0 hJ q hUVq hDataq b κ f y
  set D := fun z : Bp S => (scalarWalkRev hD RW Fact.out q [] hq hc).dist y.1 z.1
  have h2 : ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z ≤
      ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      ((mul_le_mul_of_nonneg_left (rev_isLow_nil Fact.out hM₃ hq hc y z hy9) hδ0).trans
        (mul_le_mul_of_nonneg_right hδρ (S.dF_nonneg _ _))))) (nrmB_nonneg _ _)
  have h3 := sum_ptsB_le_enl hM₃ hq U f (fun z => δ * D z)
  have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hJL : 0 ≤ J * S.L := mul_nonneg hJ0 (Nat.cast_nonneg _)
  have ha := SequenceAverages.a0_pos S
  have hvb : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  calc _ ≤ SequenceAverages.a0 S ^ 1 * (J * S.L * aB S y *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hJL (aB_pos S y).le)))
          (by positivity)
    _ = J * S.L * vectorBlockSpacing S y.1 ^ 1 *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z := by rw [hvb]; ring
    _ ≤ _ := final_le 0 (by rw [pow_zero, mul_one]; exact hZ) hJL
        (by rw [pow_one]; exact (vectorBlockSpacing_pos S y.1).le) h3 hS1

end CoreLean.WalkFamilies
