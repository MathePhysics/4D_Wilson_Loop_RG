module

public import CoreLean.SupW16

@[expose] public section

/-! # (W1) bound of `fac·G'^T_ω𝒟'` in the supremum norms: walks of positive length

BALABAN_CORE.tex, l. 9917. For the reversed walk of `(□, □₁, …, □_n)`, `n ≥ 1`, the bounds `supT_cons_id` and
`supT_cons_D` give `a₀^{p}[G'^T_ω𝒟'k]_y ≤ (BcA')(Bc)^{n-1}𝔞_y^{p}Σ_{z ∈ □}e^{-rD_ω(z)}[k]_z` with `A' = c_vL²`, `r =
(ρ - 2ε)/2` for `𝒟' = 1` and `A' = JL`, `r = (ρ - ε)/2` for a difference; with `δ ≤ r`, `Bc ≤ θ` and `BcA' ≤ B_tθ` this is
the bound of (W1) (`supT_case_cons_id`, `supT_case_cons_D`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Pulling a constant out of a weighted sum. -/
lemma sum_const_mul (X : Finset (Bp S)) (C : ℝ) (n E : Bp S → ℝ) :
    ∑ z ∈ X, C * n z * E z = C * ∑ z ∈ X, E z * n z := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

omit [NeZero N] in
/-- The constant of a walk of positive length. -/
lemma pos_const_le {B c A Bt θ : ℝ} (m : ℕ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hA : 0 ≤ A) (hθ : B * c ≤ θ)
    (hP : B * c * A ≤ Bt * θ) : B * c * A * (B * c) ^ m ≤ Bt * θ ^ (m + 1) := by
  have hBc : 0 ≤ B * c := mul_nonneg hB hc
  calc B * c * A * (B * c) ^ m ≤ Bt * θ * θ ^ m :=
        mul_le_mul hP (pow_le_pow_left₀ hBc hθ m) (pow_nonneg hBc _) ((mul_nonneg hBc hA).trans hP)
    _ = Bt * θ ^ (m + 1) := by ring

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **Positive length, no difference.** -/
theorem supT_case_cons_id {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ} {α C₁ C₂ B c δ Bt θ : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B)
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδr : δ ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hθ : B * c ≤ θ) (hP : B * c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) ≤ Bt * θ)
    (U : Config N (SequenceAverages.N0 S)) (q qn : Cube S hM hR) (l m : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hl : l.reverse = qn :: m) (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hfn : CubeFrame hM hR hme heM hD U α qn) (hfq : CubeFrame hM hR hme heM hD U α q)
    (f : Fine → Mat) (y : Bp S) (hy9 : y.1 ∈ enl qn 9) :
    SequenceAverages.a0 S ^ 2 * nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q l f) y ≤
      Bt * θ ^ l.length * vectorBlockSpacing S y.1 ^ 2 *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  set D := fun z : Bp S => (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 z.1
  set A := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * aB S y ^ 2
  set r := (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2
  have h1 := supT_cons_id hme heM U hM₃ hm he hR₀ hD Fact.out hC₁ hLip hC₂ hSecond hB hCoef hρε hsum
    q qn l m hl hfr hfn hfq f y D (fun z _ => rev_isLow Fact.out hM₃ hq hc hl y z hy9)
  have hc0 : 0 ≤ c := by
    obtain ⟨y₀⟩ : Nonempty (Bp S) := ⟨y⟩
    exact (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y₀)
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hcv (by positivity)) (by positivity)
  have h2 := sum_rate_le (ptsB hM hR q) D (fun z => nrmB S f z) (fun z => CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)
    (fun z => nrmB_nonneg _ _) hδr
  have h3 := sum_ptsB_le_enl hM₃ hq U f (fun z => δ * D z)
  have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hlen : l.length = m.length + 1 := by rw [← List.length_reverse, hl]; rfl
  have hvb : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have hK0 : 0 ≤ B * c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) * (B * c) ^ m.length :=
    mul_nonneg (mul_nonneg (mul_nonneg hB hc0) (mul_nonneg hcv (by positivity))) (pow_nonneg (mul_nonneg hB hc0) _)
  rw [sum_const_mul] at h1
  calc _ ≤ SequenceAverages.a0 S ^ 2 * (B * (B * c) ^ m.length * (c * A *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
          (mul_nonneg hc0 hA0)) (mul_nonneg hB (pow_nonneg (mul_nonneg hB hc0) _)))) (by positivity)
    _ = B * c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) * (B * c) ^ m.length *
          vectorBlockSpacing S y.1 ^ 2 * ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z := by
        rw [hvb]; ring
    _ ≤ _ := by
        rw [hlen]
        exact final_le (m.length + 1) (pos_const_le m.length hB hc0 (mul_nonneg hcv (by positivity)) hθ hP) hK0
          (by positivity) h3 hS1

open Classical in
/-- **Positive length, a difference.** -/
theorem supT_case_cons_D {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))] (hM₃ : 3 ≤ S.mM)
    (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ} {α C₁ C₂ B c J δ Bt θ : ℝ}
    (hC₁ : 0 ≤ C₁)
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
    (hδr : δ ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hθ : B * c ≤ θ) (hP : B * c * (J * S.L) ≤ Bt * θ)
    (U Vq : Config N (SequenceAverages.N0 S)) (q qn : Cube S hM hR) (l m : List (Cube S hM hR))
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hl : l.reverse = qn :: m) (hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r)
    (hfn : CubeFrame hM hR hme heM hD U α qn)
    (hUVq : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = Vq μ x)
    (hDataq : RetainedScalarWalkData S hM hR hme heM hD Vq α) (b : Bool) (κ : Fin 4)
    (f : Fine → Mat) (y : Bp S) (hy9 : y.1 ∈ enl qn 9) :
    SequenceAverages.a0 S ^ 1 * nrmB S (scalarDirichletWalkTLinear hM hR hme heM hD U q l (Dd b U κ f)) y ≤
      Bt * θ ^ l.length * vectorBlockSpacing S y.1 ^ 1 *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  set D := fun z : Bp S => (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 z.1
  set A := J * S.L * aB S y
  have h1 := supT_cons_D hme heM U Vq hM₃ hm he hR₀ hD Fact.out hC₁ hLip hC₂ hSecond hB hCoef hJ0 hJ hρε
    hsum q qn l m hl hfr hfn hUVq hDataq b κ f y D (fun z _ => rev_isLow Fact.out hM₃ hq hc hl y z hy9)
  have hc0 : 0 ≤ c := by
    obtain ⟨y₀⟩ : Nonempty (Bp S) := ⟨y⟩
    exact (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y₀)
  have hJL : 0 ≤ J * S.L := mul_nonneg hJ0 (Nat.cast_nonneg _)
  have hA0 : 0 ≤ A := mul_nonneg hJL (aB_pos S y).le
  have h2 := sum_rate_le (ptsB hM hR q) D (fun z => nrmB S f z) (fun z => CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)
    (fun z => nrmB_nonneg _ _) hδr
  have h3 := sum_ptsB_le_enl hM₃ hq U f (fun z => δ * D z)
  have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hlen : l.length = m.length + 1 := by rw [← List.length_reverse, hl]; rfl
  have hvb : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have hK0 : 0 ≤ B * c * (J * S.L) * (B * c) ^ m.length :=
    mul_nonneg (mul_nonneg (mul_nonneg hB hc0) hJL) (pow_nonneg (mul_nonneg hB hc0) _)
  rw [sum_const_mul] at h1
  calc _ ≤ SequenceAverages.a0 S ^ 1 * (B * (B * c) ^ m.length * (c * A *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
          (mul_nonneg hc0 hA0)) (mul_nonneg hB (pow_nonneg (mul_nonneg hB hc0) _))))
          (pow_nonneg (SequenceAverages.a0_pos S).le 1)
    _ = B * c * (J * S.L) * (B * c) ^ m.length *
          vectorBlockSpacing S y.1 ^ 1 * ∑ z ∈ ptsB hM hR q, Real.exp (-(δ * D z)) * nrmB S f z := by
        rw [hvb]; ring
    _ ≤ _ := by
        rw [hlen]
        exact final_le (m.length + 1) (pos_const_le m.length hB hc0 hJL hθ hP) hK0
          (by rw [pow_one]; exact (vectorBlockSpacing_pos S y.1).le) h3 hS1

end CoreLean.WalkFamilies
