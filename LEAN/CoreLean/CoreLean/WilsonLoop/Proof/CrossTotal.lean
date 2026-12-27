module

public import CoreLean.WilsonLoop.Proof.DoublingSum
public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# The total of the cross species — [WL] `lem:cross-total`

[WL] `lem:cross-total`: on every labelled term and at every step `k ≤ K'`, the groups of the cross
species present at the step `k` satisfy `Σ_W e^{θ(W)} ‖Y_W‖ ≤ A^×(𝒞)`, with the total
`A^×(𝒞) = P_{K'}(𝒞) [10 C_cr 𝔞̄ e^{-ν_× d_×/M} + 10 C^𝐑_cr S^𝐑(ḡ) e^{-ν d_×/(2 u_⋆ M)}]` of
`eq:cross-total`.  The proof sums the bounds `2^{k-j+1} A^×_j` of `eq:cross-bound` of the groups
made at the steps `j ≤ k`, and then over the scales with `eq:doubling-sum`.

This file proves the lemma for a dressed loop of the class (`DressedLoopForm.IsDressed`), whose
clause `eq:cross-bound` is stated for the groups of the cross species made at each step
(`DressedLoopForm.crossGroups`).

## Main statements

* `DressedLoopForm.IsDressed.summable_and_tsum_cross_le`: `Σ_W e^{θ(W)} ‖Y_W‖ ≤
  Σ_{1 ≤ j ≤ k} 2^{k-j+1} A^×_j` over the groups of the cross species, the sum converging, with
  the growth factors of the class (`DressedLoopBounds.crossGrowth`) for `2^{k-j+1}`; and
  `DressedLoopForm.IsDressed.summable_and_tsum_cross_le_of_noLargeFields`: without these factors
  on the term without large-field regions.
* `DressedLoopBounds.sum_crossGrowth_mul_crossBound_le`: the sum over the steps,
  `Σ_{j ≤ k} 2^{K'-j+1} A^×_j ≤ A^×(𝒞)`, for bounds `A^×_j` of the form of `eq:cross-bound`.
* `DressedLoopForm.IsDressed.tsum_cross_le_of_crossBound_le`: **[WL] `lem:cross-total`**, for
  such bounds.

## Implementation notes

* The numbers `A^×_j` of the class are data (`DressedLoopBounds.crossBound`); the run forms them
  from the parameters of the steps (`ParameterConstants.TubeSetting.runBounds`).  The lemma is
  stated for bounds with `A^×_j ≤ P L^{K'-j} (α_j e^{-c₁ x L^{K'-j}} + α'_j e^{-c₂ x L^{K'-j}})`,
  `0 ≤ α_j ≤ ᾱ`, `0 ≤ α'_j ≤ ᾱ'` at the steps `1 ≤ j ≤ k`: in [WL], `P = P_{K'}(𝒞)`, `x = d_×`,
  `α_j = C_cr 𝔞_j`,
  `c₁ = ν_×/M`, `α'_j = 𝟏_𝐑(j) C^𝐑_cr 𝔢̄(g_j)`, `c₂ = ν/(2 u_⋆ M)`, and the conditions
  `c₁ x ≥ 1`, `c₂ x ≥ 1` hold for `γ_q` small.
* [WL] sums `eq:cross-bound` with the weights `e^{θ(W) + λ_k(W) ν σ(W)}`; the lemma drops the
  factor `e^{λ ν σ(W)} ≥ 1`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:dressed-loop`(ii),
  `eq:cross-bound`, `eq:cross-total`, `lem:cross-total`, `eq:doubling-sum`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

variable {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}

/-- **The sum of the bounds of the cross species over the steps** ([WL], the proof of
`lem:cross-total`: "the left side is at most `Σ_{j ≤ K'} 2^{K'-j+1} A^×_j`", then
`eq:doubling-sum`).  Let `k ≤ K'`, and let the bounds of the cross species made at the steps
`1 ≤ j ≤ k` satisfy
`A^×_j ≤ P L^{K'-j} (α_j e^{-c₁ x L^{K'-j}} + α'_j e^{-c₂ x L^{K'-j}})` with `0 ≤ α_j ≤ ᾱ`,
`0 ≤ α'_j ≤ ᾱ'`, `ᾱ, ᾱ', P ≥ 0`, `x > 0`, `c₁ x ≥ 1`, `c₂ x ≥ 1` and a real number `L ≥ 3`.
Then, for growth factors `0 ≤ G_j ≤ 2^{K'-j+1}`,

`Σ_{1 ≤ j ≤ k} G_j A^×_j ≤ P (10 ᾱ e^{-c₁ x} + 10 ᾱ' e^{-c₂ x})`. -/
theorem DressedLoopBounds.sum_crossGrowth_mul_crossBound_le (b : DressedLoopBounds) {k K' : ℕ}
    (hk : k ≤ K') {L x c₁ c₂ P abar abar' : ℝ} (hx : 0 < x) (hL : 3 ≤ L) (hc₁ : 1 ≤ c₁ * x)
    (hc₂ : 1 ≤ c₂ * x) (hP : 0 ≤ P) (habar : 0 ≤ abar) (habar' : 0 ≤ abar') {α α' : ℕ → ℝ}
    (hα0 : ∀ j ∈ Icc 1 k, 0 ≤ α j) (hα : ∀ j ∈ Icc 1 k, α j ≤ abar)
    (hα'0 : ∀ j ∈ Icc 1 k, 0 ≤ α' j) (hα' : ∀ j ∈ Icc 1 k, α' j ≤ abar')
    {g : ℕ → ℝ} (hg0 : ∀ j ∈ Icc 1 k, 0 ≤ g j) (hg : ∀ j ∈ Icc 1 k, g j ≤ 2 ^ (K' - j + 1))
    (hb : ∀ j ∈ Icc 1 k, b.crossBound j ≤
      P * L ^ (K' - j) * (α j * Real.exp (-(c₁ * (x * L ^ (K' - j))))) +
        P * L ^ (K' - j) * (α' j * Real.exp (-(c₂ * (x * L ^ (K' - j)))))) :
    ∑ j ∈ Icc 1 k, g j * b.crossBound j ≤
      P * (10 * abar * Real.exp (-(c₁ * x)) + 10 * abar' * Real.exp (-(c₂ * x))) := by
  have hjK : ∀ j ∈ Icc 1 k, j ≤ K' := fun j hj ↦ (mem_Icc.1 hj).2.trans hk
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have h1 := sum_two_pow_mul_scale_exp_le hx hL hc₁ hP habar hjK hα
  have h2 := sum_two_pow_mul_scale_exp_le hx hL hc₂ hP habar' hjK hα'
  calc ∑ j ∈ Icc 1 k, g j * b.crossBound j
      ≤ ∑ j ∈ Icc 1 k, (2 ^ (K' - j + 1) *
            (P * L ^ (K' - j) * (α j * Real.exp (-(c₁ * (x * L ^ (K' - j)))))) +
          2 ^ (K' - j + 1) *
            (P * L ^ (K' - j) * (α' j * Real.exp (-(c₂ * (x * L ^ (K' - j))))))) := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [← mul_add]
        refine (mul_le_mul_of_nonneg_left (hb j hj) (hg0 j hj)).trans ?_
        have := hα0 j hj
        have := hα'0 j hj
        exact mul_le_mul_of_nonneg_right (hg j hj) (by positivity)
    _ ≤ 10 * (P * (abar * Real.exp (-(c₁ * x)))) + 10 * (P * (abar' * Real.exp (-(c₂ * x)))) := by
        rw [sum_add_distrib]
        exact add_le_add h1 h2
    _ = P * (10 * abar * Real.exp (-(c₁ * x)) + 10 * abar' * Real.exp (-(c₂ * x))) := by ring

namespace DressedLoopForm

variable {F : DressedLoopForm t γ (d := d)} {c : DressedLoopConstants Λ} {b : DressedLoopBounds}
  {a : ℂ} {hG : G.LieInput}

namespace IsDressed

/-- **The groups of the cross species, summed over the steps at which they were made**: if the
sum of the weighted norms of the groups of the cross species made at the step `j` is at most
`B_j` for `1 ≤ j ≤ k`, then `Σ_W e^{θ(W)} ‖Y_W‖ ≤ Σ_{1 ≤ j ≤ k} B_j` over all the groups of the
cross species, the sum converging: every group of the term was made at one of the steps
`1, …, k`, and `e^{θ(W)} ‖Y_W‖ ≤ e^{θ(W) + (15/16) ν σ(W)} ‖Y_W‖`. -/
theorem summable_and_tsum_cross_le_sum (h : F.IsDressed π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) {B : ℕ → ℝ}
    (hB : ∀ j ∈ Icc 1 k,
      ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG y) W ≤ B j) :
    Summable ({W | F.IsCrossSpecies W}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | F.IsCrossSpecies W}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤ ∑ j ∈ Icc 1 k, B j := by
  set f : TermGroup C γ t.label.ord_le → ℝ :=
    fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖ with hf
  set g : ℕ → TermGroup C γ t.label.ord_le → ℝ :=
    fun j ↦ (F.crossGroups j).indicator (F.crossWeight c a hG y) with hg
  have hf0 : ∀ W, 0 ≤ {W | F.IsCrossSpecies W}.indicator f W := fun W ↦
    Set.indicator_nonneg (fun W _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W
  have hw0 : ∀ W, 0 ≤ F.crossWeight c a hG y W := fun W ↦
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hg0 : ∀ j W, 0 ≤ g j W := fun j W ↦ Set.indicator_nonneg (fun W _ ↦ hw0 W) W
  have hfw : ∀ W, f W ≤ F.crossWeight c a hG y W := fun W ↦ by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have hν := c.ν_pos
    have hσ : 0 ≤ W.2.size C.M := by
      unfold InsertionGroup.size
      positivity
    have : 0 ≤ crossSizeRate * c.ν * W.2.size C.M := by
      unfold crossSizeRate
      positivity
    linarith
  have hle : ∀ W, {W | F.IsCrossSpecies W}.indicator f W ≤ ∑ j ∈ Icc 1 k, g j W := fun W ↦ by
    by_cases hW : F.IsCrossSpecies W
    · have hj : (W.1 : ℕ) + 1 ∈ Icc 1 k := mem_Icc.2 ⟨Nat.le_add_left _ _, W.1.2⟩
      rw [Set.indicator_of_mem (show W ∈ {W | F.IsCrossSpecies W} from hW)]
      refine (hfw W).trans ((le_of_eq ?_).trans (single_le_sum (fun j _ ↦ hg0 j W) hj))
      exact (Set.indicator_of_mem (show W ∈ F.crossGroups ((W.1 : ℕ) + 1) from ⟨hW, rfl⟩) _).symm
    · rw [Set.indicator_of_notMem (show W ∉ {W | F.IsCrossSpecies W} from hW)]
      exact sum_nonneg fun j _ ↦ hg0 j W
  have hgs : ∀ j ∈ Icc 1 k, Summable (g j) := fun j _ ↦ h.summable_crossWeight y hy j
  have hS : Summable fun W ↦ ∑ j ∈ Icc 1 k, g j W := summable_sum hgs
  have hfS := Summable.of_nonneg_of_le hf0 hle hS
  refine ⟨hfS, ?_⟩
  calc ∑' W, {W | F.IsCrossSpecies W}.indicator f W
      ≤ ∑' W, ∑ j ∈ Icc 1 k, g j W := hfS.tsum_le_tsum hle hS
    _ = ∑ j ∈ Icc 1 k, ∑' W, g j W := Summable.tsum_finsetSum hgs
    _ ≤ ∑ j ∈ Icc 1 k, B j := sum_le_sum hB

/-- **The groups of the cross species present at a step** ([WL], the proof of `lem:cross-total`:
"by `eq:cross-bound`, summed over `j ≤ k`"): on every term of the class, at a field of its
support, `Σ_W e^{θ(W)} ‖Y_W‖ ≤ Σ_{1 ≤ j ≤ k} 2^{k-j+1} A^×_j` over the groups of the cross
species, the sum converging; the factor `2^{k-j+1}` is the growth factor `b.crossGrowth j` of the
class. -/
theorem summable_and_tsum_cross_le (h : F.IsDressed π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) :
    Summable ({W | F.IsCrossSpecies W}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | F.IsCrossSpecies W}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
          ∑ j ∈ Icc 1 k, b.crossGrowth j * b.crossBound j :=
  h.summable_and_tsum_cross_le_sum hy fun j hj ↦ h.tsum_crossWeight_le y hy j (mem_Icc.1 hj).2

/-- **The groups of the cross species on the term without large-field regions** ([WL]
`eq:cross-bound`, last sentence, `lem:cross-wrapping`): there
`Σ_W e^{θ(W)} ‖Y_W‖ ≤ Σ_{1 ≤ j ≤ k} A^×_j`, without the factors `2^{k-j+1}`. -/
theorem summable_and_tsum_cross_le_of_noLargeFields (h : F.IsDressed π c b a hG)
    (hZ : t.label.NoLargeFields) {y : t.Field} (hy : t.integrand y ≠ 0) :
    Summable ({W | F.IsCrossSpecies W}.indicator fun W ↦
        Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) ∧
      ∑' W, {W | F.IsCrossSpecies W}.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
          ∑ j ∈ Icc 1 k, b.crossBound j :=
  h.summable_and_tsum_cross_le_sum hy fun j hj ↦
    h.tsum_crossWeight_le_of_noLargeFields hZ y hy j (mem_Icc.1 hj).2

/-- **[WL] `lem:cross-total`** (The Total of the Cross Species), for bounds of the form of
`eq:cross-bound`.  Let the step `k` be at most `K'`, and let the bounds of the cross species made
at the steps `1 ≤ j ≤ k` satisfy
`A^×_j ≤ P L^{K'-j} (α_j e^{-c₁ x L^{K'-j}} + α'_j e^{-c₂ x L^{K'-j}})` with `0 ≤ α_j ≤ ᾱ`,
`0 ≤ α'_j ≤ ᾱ'`, `ᾱ, ᾱ', P ≥ 0`, `x > 0`, `c₁ x ≥ 1`, `c₂ x ≥ 1` and a real number `L ≥ 3`, and let
the growth factors of the class be nonnegative and at most `2^{K'-j+1}` (in the run they are
`2^{k-j+1}`).  Then on every term of the class, at a field of its support, the groups of the
cross species satisfy

`Σ_W e^{θ(W)} ‖Y_W‖ ≤ P (10 ᾱ e^{-c₁ x} + 10 ᾱ' e^{-c₂ x})`.

In [WL] the right side is `A^×(𝒞)` (`eq:cross-total`): `P = P_{K'}(𝒞)`, `x = d_×`,
`ᾱ = C_cr 𝔞̄`, `c₁ = ν_×/M`, `ᾱ' = C^𝐑_cr S^𝐑(ḡ)`, `c₂ = ν/(2 u_⋆ M)`, since
`P_j(𝒞) = L^{K'-j} P_{K'}(𝒞)` and `d_j = L^{K'-j} d_×`. -/
theorem tsum_cross_le_of_crossBound_le (h : F.IsDressed π c b a hG) {y : t.Field}
    (hy : t.integrand y ≠ 0) {K' : ℕ} (hk : k ≤ K') {L x c₁ c₂ P abar abar' : ℝ} (hx : 0 < x)
    (hL : 3 ≤ L) (hc₁ : 1 ≤ c₁ * x) (hc₂ : 1 ≤ c₂ * x) (hP : 0 ≤ P) (habar : 0 ≤ abar)
    (habar' : 0 ≤ abar') {α α' : ℕ → ℝ} (hα0 : ∀ j ∈ Icc 1 k, 0 ≤ α j)
    (hα : ∀ j ∈ Icc 1 k, α j ≤ abar) (hα'0 : ∀ j ∈ Icc 1 k, 0 ≤ α' j)
    (hα' : ∀ j ∈ Icc 1 k, α' j ≤ abar')
    (hg0 : ∀ j ∈ Icc 1 k, 0 ≤ b.crossGrowth j)
    (hg : ∀ j ∈ Icc 1 k, b.crossGrowth j ≤ 2 ^ (K' - j + 1))
    (hb : ∀ j ∈ Icc 1 k, b.crossBound j ≤
      P * L ^ (K' - j) * (α j * Real.exp (-(c₁ * (x * L ^ (K' - j))))) +
        P * L ^ (K' - j) * (α' j * Real.exp (-(c₂ * (x * L ^ (K' - j)))))) :
    ∑' W, {W | F.IsCrossSpecies W}.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG y W‖) W ≤
        P * (10 * abar * Real.exp (-(c₁ * x)) + 10 * abar' * Real.exp (-(c₂ * x))) :=
  (h.summable_and_tsum_cross_le hy).2.trans
    (b.sum_crossGrowth_mul_crossBound_le hk hx hL hc₁ hc₂ hP habar habar' hα0 hα hα'0 hα' hg0
      hg hb)

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
