module

public import CoreLean.WilsonLoop.Proof.NewGroupTail

/-!
# The tail clause for the groups made at a step — [WL] `prop:new-deviation`, `eq:new-tail`

For a group `𝒢` made at the step `k + 1`, [WL] `prop:new-deviation` takes the coefficient
`b_𝒢 = (C_g / (c_an ᾱ_{k+1})) e^{θ(𝒢)} S_𝒢` of `eq:per-insertion` and
`β_𝒢 = b_𝒢 ℓ_𝒢 L^{2(k+1)}`.  The tail clause `eq:tail-clause` at the step `k + 1` asks, at a
traversal `𝔫` of the step `k + 1` and for `t ≥ 1`, for the bound `eq:new-tail`

`Σ_{𝒢 ∋ 𝔫, t^{(k+1)}_𝔫(𝒢) ≥ t} e^{ν σ(𝒢) + ν_e ext(𝒢)} β_𝒢`
`  ≤ (4 C_g C_{S'} / c_an) ρ̃_{k+1} L^{2(k+1)} W_t`.

This file proves it with the constant `C_g / c_an` and the radius `ᾱ_{k+1}` as parameters `K` and
`α`, and the rooted totals of `thm:size-bound` bounded by `2 C_{S'} ρ_{k+1}` as a parameter: the
summand is `(K / α) L^{2(k+1)}` times the term of `𝒢` in `eq:size-bound` (`weightedSize`), whose
tail sum is `StepGroup.tsum_weightedSize_le_tailSum_mul`; with `e^ν ≤ 2` the factor is
`4 K C_{S'} (ρ / α) L^{2(k+1)} W_t`.

## Main statements

* `StepGroup.ofReal_exp_mul_eq_ofReal_mul_weightedSize`: the summand of `eq:new-tail` is
  `x L^n` times the weight of `eq:size-bound`.
* `StepGroup.tsum_newDeviationCoeff_le`: **`eq:new-tail`**, for all the groups made at `𝔫`.
* `StepGroup.tsum_newDeviationCoeff_le_of_subset`: the same bound for any set of these groups,
  in particular the groups of the deviation species.

## Implementation notes

* The sum is over all the groups made at the traversal `𝔫` (`StepGroup.IsMadeAt`, which excludes
  the single-member groups of `def:groups-of-step`), before the restriction to a species; every
  `t`, including `t = 0`, is allowed.
* The factor `S_𝒢` stays in `ℝ≥0∞` and is never cancelled; it may vanish.
* No sign condition on `K`, `α`, `C_{S'}` or `ρ` is needed: when `K / α ≤ 0` the left side
  vanishes, and when the production prefactor `6 e^{2ν} R / ν` is not positive the bound of
  `StepGroup.tsum_weightedSize_le_tailSum_mul` vanishes.

## References

* [WL] `eq:per-insertion`, `eq:tail-weights`, `eq:tail-clause`, `cor:production-bound`,
  `prop:new-deviation`, `eq:new-tail`.
-/

@[expose] public section

open Finset
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- **The summand of `eq:new-tail`** ([WL] `prop:new-deviation`, "The tails"): with the
coefficient `b = x e^θ S` of `eq:per-insertion`, `e^{b' σ + ν_e ext} b ℓ L^n` is `x L^n` times
the weight `e^{θ + b' σ + ν_e ext} ℓ S` of the group in `eq:size-bound`.  Here `ℓ` is the number
of cubes of the domain. -/
theorem ofReal_exp_mul_eq_ofReal_mul_weightedSize [Finite κ] (A : StepGroup hk F P)
    (θ b' νe x : ℝ) (S : ℝ≥0∞) (n : ℕ) :
    ENNReal.ofReal (Real.exp (b' * A.toInsertionGroup.size C.M +
        νe * A.toInsertionGroup.extent C.M (boxConstant * C.M))) *
      ((ENNReal.ofReal (x * Real.exp θ) * S) * #A.toInsertionGroup.domain *
        (C.L : ℝ≥0∞) ^ n) =
    ENNReal.ofReal (x * (C.L : ℝ) ^ n) * A.weightedSize θ b' νe S := by
  rw [weightedSize, add_assoc, add_comm θ, Real.exp_add _ θ]
  simp only [ENNReal.ofReal_mul', Real.exp_nonneg, Nat.cast_nonneg, pow_nonneg,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast]
  ring

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {m : ℕ} [NeZero m]
  {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}

/-- **The tail clause for the groups made at a traversal** ([WL] `prop:new-deviation`,
`eq:new-tail`; `eq:tail-clause` at the step `k + 1`).  Let `K / α` stand for `C_g / (c_an ᾱ_{k+1})`,
so that the coefficient of `eq:per-insertion` is `b_𝒢 = (K / α) e^{θ(𝒢)} S_𝒢` and
`β_𝒢 = b_𝒢 ℓ_𝒢 L^{2(k+1)}`.  Under `Λ_* ≥ 1`, `e^ν ≤ 2`, the cube estimate `SizeBound` of
`thm:size-bound` with `6 e^{2ν} R / ν ≤ 2 C_{S'} ρ`, and the hypotheses of `cor:production-bound`
on `θ` and `S` at the traversal `𝔫`, the sum of `e^{ν σ(𝒢) + ν_e ext(𝒢)} β_𝒢` over the groups made
at `𝔫` with `t^{(k+1)}_𝔫(𝒢) ≥ r` is at most `4 K C_{S'} (ρ / α) L^{2(k+1)} W_r`. -/
theorem tsum_newDeviationCoeff_le (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q)
    (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) {νe R CS ρ α K : ℝ} {B θ : StepGroup hk F P → ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} (hB : SizeBound c.ν νe R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 2 * CS * ρ) (𝔫 : κ × ℕ)
    (hθ : ∀ g : StepGroup hk F P, g.IsMadeAt (.inl 𝔫) →
      θ g ≤ c.ν * g.toInsertionGroup.size C.M / 16)
    (hS : ∀ g : StepGroup hk F P, g.IsMadeAt (.inl 𝔫) →
      S g ≤ ENNReal.ofReal (3 * Real.exp (c.ν * g.toInsertionGroup.size C.M) * B g))
    (r : ℕ) :
    ∑' g : StepGroup hk F P, {g | g.IsMadeAt (.inl 𝔫) ∧
        r ≤ g.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫}.indicator
      (fun g ↦ ENNReal.ofReal (Real.exp (c.ν * g.toInsertionGroup.size C.M +
        νe * g.toInsertionGroup.extent C.M (boxConstant * C.M))) *
        ((ENNReal.ofReal (K / α * Real.exp (θ g)) * S g) *
          #g.toInsertionGroup.domain * (C.L : ℝ≥0∞) ^ (2 * (k + 1)))) g ≤
      ENNReal.ofReal (4 * K * CS * (ρ / α) * (C.L : ℝ) ^ (2 * (k + 1)) *
        tailSum c.tailRate r) := by
  set x := K / α * (C.L : ℝ) ^ (2 * (k + 1))
  set X := 6 * Real.exp (2 * c.ν) / c.ν * R
  set W := tailSum c.tailRate r
  simp_rw [ofReal_exp_mul_eq_ofReal_mul_weightedSize, Set.indicator_mul_right,
    ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_weightedSize_le_tailSum_mul hF hP hγ hΛ hB 𝔫 hθ hS r)).trans ?_
  rcases lt_or_ge x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx.le, zero_mul]
    exact zero_le
  rw [← ENNReal.ofReal_mul hx]
  refine ENNReal.ofReal_le_ofReal_iff'.2 ?_
  have hW := tailSum_nonneg c.tailRate r
  rcases le_or_gt X 0 with hX | hX
  · exact .inr (mul_nonpos_of_nonneg_of_nonpos hx
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hX))
  refine .inl ?_
  calc x * (Real.exp c.ν * W * X) ≤ x * (2 * W * (2 * CS * ρ)) := by gcongr
    _ = 4 * K * CS * (ρ / α) * (C.L : ℝ) ^ (2 * (k + 1)) * W := by ring

/-- **The tail clause for a set of the groups made at a traversal** ([WL] `prop:new-deviation`,
`eq:new-tail`): the bound of `tsum_newDeviationCoeff_le` for the sum over any set `s` of the groups
made at `𝔫` with `t^{(k+1)}_𝔫(𝒢) ≥ r`, in particular those of the deviation species. -/
theorem tsum_newDeviationCoeff_le_of_subset (hF : F.IsDressed π c b a hG)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q)
    (hΛ : 1 ≤ Λ) (hν : Real.exp c.ν ≤ 2) {νe R CS ρ α K : ℝ} {B θ : StepGroup hk F P → ℝ}
    {S : StepGroup hk F P → ℝ≥0∞} (hB : SizeBound c.ν νe R B)
    (hR : 6 * Real.exp (2 * c.ν) / c.ν * R ≤ 2 * CS * ρ) (𝔫 : κ × ℕ)
    (hθ : ∀ g : StepGroup hk F P, g.IsMadeAt (.inl 𝔫) →
      θ g ≤ c.ν * g.toInsertionGroup.size C.M / 16)
    (hS : ∀ g : StepGroup hk F P, g.IsMadeAt (.inl 𝔫) →
      S g ≤ ENNReal.ofReal (3 * Real.exp (c.ν * g.toInsertionGroup.size C.M) * B g))
    (r : ℕ) {s : Set (StepGroup hk F P)}
    (hs : s ⊆ {g | g.IsMadeAt (.inl 𝔫) ∧
      r ≤ g.toInsertionGroup.stepReachIndex C.M (boxConstant * C.M) (C.L ^ (k + 1)) 𝔫}) :
    ∑' g : StepGroup hk F P, s.indicator
      (fun g ↦ ENNReal.ofReal (Real.exp (c.ν * g.toInsertionGroup.size C.M +
        νe * g.toInsertionGroup.extent C.M (boxConstant * C.M))) *
        ((ENNReal.ofReal (K / α * Real.exp (θ g)) * S g) *
          #g.toInsertionGroup.domain * (C.L : ℝ≥0∞) ^ (2 * (k + 1)))) g ≤
      ENNReal.ofReal (4 * K * CS * (ρ / α) * (C.L : ℝ) ^ (2 * (k + 1)) *
        tailSum c.tailRate r) :=
  (tsum_le_tsum fun g ↦ Set.indicator_le_indicator_of_subset hs (fun _ ↦ zero_le) g).trans
    (tsum_newDeviationCoeff_le hF hP hγ hΛ hν hB hR 𝔫 hθ hS r)

end StepGroup

end CoreLean.WilsonLoop
