module

public import CoreLean.WilsonLoop.Proof.ConvexBound
public import CoreLean.WilsonLoop.Proof.LoopLengths
public import CoreLean.WilsonLoop.Proof.Reduction
public import Mathlib.Analysis.Complex.Exponential
public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds

/-!
# The estimates at the stopping step, and the uniform bound and the nonvanishing

[WL] §8 stops the induction at the step `K' = K - j_q` and writes the renormalised expectation
as a convex combination of the expectations of the terms of the density
(`thm:stopping-identity`): `W_K(𝒞) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`.  Three estimates bound it:

* `lem:term-bound`: `|Ŵ_ℓ| ≤ e^{B_E(𝒞) + I_*(𝒞)} ∏_{X ∈ Z(ℓ)} ω_A(X)` with `ω_A(X) ≥ 1`, and on
  the term `ℓ₀` without large fields the sum over the families is at most `e^{I_*(𝒞)} - 1`;
* `prop:large-field-weight`: `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_X ω_A(X) ≤ δ̄_LF Z_{ℓ₀}`;
* the bounds `eq:nonvanishing-quantities` of `B_E(𝒞)`, `I_*(𝒞)` and of the deviations `y(Cᵢ)` of
  the leading words on `ℓ₀` (`lem:flat-holonomy` at the background, `eq:flat-loop-constant`),
  by rates which tend to zero with the coupling.

From these, [WL] proves the uniform bound `thm:uniform-bound`
(`|W_K(𝒞)| ≤ e^{B_E + I_*} (1 + δ̄_LF)`, `eq:uniform-bound-split`) and the nonvanishing
`prop:nonvanishing` (`eq:nonvanishing-lower`, `eq:nonvanishing-function`,
`eq:nonvanishing-number`).  This file states the estimates for an RG construction
(`RGConstruction.StoppingEstimates`) and carries out these two proofs.

## Main definitions

* `CoreLean.WilsonLoop.StoppingCombination W A δ`: a presentation of a number `W` as a convex
  combination `∑_ℓ w_ℓ a_ℓ` with a distinguished term `ℓ₀`, under the bounds of `lem:term-bound`
  and `prop:large-field-weight` with the constants `A = e^{B_E + I_*}` and `δ = δ̄_LF`.
* `CoreLean.WilsonLoop.IsStoppingRate F h`: a factor and a rate of `eq:nonvanishing-quantities`.
* `CoreLean.WilsonLoop.RGConstruction.StoppingQuantities rg Λ_* m_T q`: the quantities `B_E(𝒞)`,
  `I_*(𝒞)`, `δ̄_LF` and the rates of `eq:nonvanishing-quantities` at the torus size `m_T` and the
  level `q`.
* `CoreLean.WilsonLoop.RGConstruction.StoppingEstimates rg Λ_* m_T q`: these quantities with the
  stopping identity and its estimates.
* `CoreLean.WilsonLoop.RGConstruction.StoppingEstimates.lengthBound`: the function `ℓ(c, ḡ)` of
  `eq:nonvanishing-function`.
* `CoreLean.WilsonLoop.RGConstruction.HasStoppingEstimates`: the estimates at every torus size
  and level.

## Main statements

* `CoreLean.WilsonLoop.StoppingCombination.norm_le`,
  `CoreLean.WilsonLoop.StoppingCombination.le_norm`: the bounds `eq:uniform-bound-split` and
  `eq:nonvanishing-lower` of the combination (`norm_tsum_weights_le`, `le_norm_tsum_weights`).
* `CoreLean.WilsonLoop.RGConstruction.HasStoppingEstimates.uniformBound`: **[WL]
  `thm:uniform-bound`** from the estimates.
* `CoreLean.WilsonLoop.RGConstruction.HasStoppingEstimates.nonvanishing`: **[WL]
  `prop:nonvanishing`** from the estimates.

## Implementation notes

* The densities of the construction are not yet defined in Lean, so the terms `ℓ` of the
  stopping identity are existential in `StoppingEstimates`: what is asserted of the renormalised
  expectation is that it has *some* presentation with these bounds, and the uniform bound and the
  nonvanishing use nothing else.  The presentation is not tied to the labelled terms of
  `ϱ_{K'}`: a presentation with one term is allowed whenever `‖W_K(𝒞)‖ ≤ e^{B_E + I_*}` (and the
  lower bound of `ℓ₀` holds).  The form with the labelled terms of the run of a construction of
  [WL] is `ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`
  (`Proof/StoppingTermEstimates.lean`), from which `StoppingEstimates` follows.
* The quantities `B_E(𝒞)`, `I_*(𝒞)` are functions of the data of the ensemble (`EnsembleData`),
  as in the last sentence of `thm:uniform-bound`.  The source's `I_*(𝒞)` (`eq:insertion-total`)
  contains the total `A^×(𝒞)` of the cross species (`eq:cross-total`), which depends on the least
  distance `d_×` between two loops at the scale `K'`, not a function of `EnsembleData`; it is one
  after `d_×` is replaced by its lower bound `a_{K'} ≤ d_×`, which only enlarges `A^×(𝒞)` and
  `I_*(𝒞)`, so that the estimates in this form follow from those of the source.
* In `eq:nonvanishing-function` the entries `1 / (10 F_E(c) h_E(ḡ))`, … are infinite where a
  factor vanishes.  `lengthBound` uses `F + 1`, `c + 1` and `h(ḡ) + ḡ` in their places: these are
  positive (for `ḡ > 0`) and larger, and `h(ḡ) + ḡ` tends to zero with `ḡ` as `h(ḡ)` does.  `ℓ` is
  existential in `prop:nonvanishing`, and this choice has its two properties (`ℓ` does not
  increase with `c`, and `ℓ(c, ḡ) → ∞` as `ḡ → 0⁺`).
* `eq:nonvanishing-number` reads `0.95 e^{-0.1} (2 - e^{0.05} - 0.05) - 0.05 e^{0.15} ≥ 0.71`;
  `one_half_le_nonvanishing_number` proves the bound `≥ 1/2` from `e^{-x} ≥ 1 - x` and
  `e^x ≤ 1 / (1 - x)`.

## References

* [WL] `sec:stopping-scale`: `thm:stopping-identity`, `prop:large-field-weight`,
  `lem:term-bound`, `thm:uniform-bound`; `sec:nonvanishing`: `prop:nonvanishing`,
  `lem:flat-holonomy`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### A convex combination with a distinguished term -/

/-- **A presentation of a number as a convex combination with a distinguished term** ([WL]
`thm:stopping-identity` with `lem:term-bound` and `prop:large-field-weight`): numbers `Z ℓ ≥ 0`
(the integrals of the terms) with `Z ℓ₀ > 0`, values `a ℓ` (the term expectations `⟨Ŵ_ℓ⟩_ℓ`)
and costs `ω ℓ ≥ 1` with `ω ℓ₀ = 1` (the products `∏_{X ∈ Z(ℓ)} ω_A(X)`), such that
`W = ∑_ℓ (Z ℓ / ∑_{ℓ'} Z ℓ') a ℓ`, `‖a ℓ‖ ≤ A ω ℓ` on the terms of positive mass, and
`∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`.  The terms are indexed by a countable type, as the labelled terms
of the density at the stopping step are.

The presentation is existential data: nothing ties it to the labelled terms of the density
`ϱ_{K'}` of [WL], and a presentation with one term (`Z = 1`, `ω = 1`, `a = W`) exists whenever
`‖W‖ ≤ A`.  Once the densities are defined, the presentation is to be the one of their labelled
terms (`TermExpansion`). -/
structure StoppingCombination (W : ℂ) (A δ : ℝ) where
  /-- The index type of the terms. -/
  Index : Type
  [countable : Countable Index]
  /-- The integrals `Z_ℓ` of the terms ([WL] `eq:term-integral`). -/
  mass : Index → ℝ
  /-- The costs `∏_{X ∈ Z(ℓ)} ω_A(X)` of the large-field components of the terms. -/
  cost : Index → ℝ
  /-- The values `⟨Ŵ_ℓ⟩_ℓ` of the terms ([WL] `eq:term-expectation`). -/
  value : Index → ℂ
  /-- The term `ℓ₀` without large fields. -/
  trivialTerm : Index
  /-- `Z_ℓ ≥ 0` ([WL] `thm:stopping-identity`). -/
  mass_nonneg : ∀ ℓ, 0 ≤ mass ℓ
  /-- `Z_{ℓ₀} > 0` ([WL] `prop:large-field-weight`). -/
  mass_trivialTerm_pos : 0 < mass trivialTerm
  /-- `ω_A(X) ≥ 1` ([WL] `lem:term-bound`). -/
  one_le_cost : ∀ ℓ, 1 ≤ cost ℓ
  /-- The product over the empty family of large-field components of `ℓ₀` ([WL] `lem:term-bound`).
  -/
  cost_trivialTerm : cost trivialTerm = 1
  /-- The sum of `prop:large-field-weight` converges. -/
  summable_mass_mul_cost : Summable fun ℓ ↦ mass ℓ * cost ℓ
  /-- The identity at the stopping scale ([WL] `eq:stopping-identity`). -/
  eq_tsum : W = ∑' ℓ, (mass ℓ / ∑' ℓ', mass ℓ') • value ℓ
  /-- The bound on the terms ([WL] `eq:term-bound`). -/
  norm_value_le : ∀ ℓ, 0 < mass ℓ → ‖value ℓ‖ ≤ A * cost ℓ
  /-- The weight of the large-field terms ([WL] `eq:large-field-weight`). -/
  tsum_mass_mul_cost_le :
    ∑' ℓ, ({trivialTerm}ᶜ : Set Index).indicator (fun ℓ ↦ mass ℓ * cost ℓ) ℓ ≤ δ * mass trivialTerm

namespace StoppingCombination

attribute [instance] countable

variable {W : ℂ} {A δ : ℝ}

/-- **The upper bound** ([WL] `eq:uniform-bound-split`): `‖W‖ ≤ A (1 + δ)`. -/
theorem norm_le (s : StoppingCombination W A δ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    ‖W‖ ≤ A * (1 + δ) := by
  have hsum : Summable s.mass := s.summable_mass_mul_cost.of_nonneg_of_le s.mass_nonneg
    fun ℓ ↦ le_mul_of_one_le_right (s.mass_nonneg ℓ) (s.one_le_cost ℓ)
  have hpos : 0 < ∑' ℓ, s.mass ℓ := s.mass_trivialTerm_pos.trans_le
    (hsum.le_tsum _ fun ℓ _ ↦ s.mass_nonneg ℓ)
  rw [s.eq_tsum]
  exact norm_tsum_weights_le s.mass_nonneg hpos hA hδ s.cost_trivialTerm s.norm_value_le
    s.summable_mass_mul_cost s.tsum_mass_mul_cost_le

/-- **The lower bound** ([WL] `eq:nonvanishing-lower`): `‖W‖ ≥ (1 - δ) ‖a ℓ₀‖ - A δ`. -/
theorem le_norm (s : StoppingCombination W A δ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    (1 - δ) * ‖s.value s.trivialTerm‖ - A * δ ≤ ‖W‖ := by
  have h := le_norm_tsum_weights s.mass_nonneg s.mass_trivialTerm_pos hA hδ s.one_le_cost
    s.norm_value_le s.summable_mass_mul_cost s.tsum_mass_mul_cost_le
  rwa [← s.eq_tsum] at h

end StoppingCombination

/-! ### Elementary facts -/

/-- **The number of `eq:nonvanishing-number`**: for `B ≤ 1/10`, `I ≤ 1/20`, `y ≤ 1/20` and
`0 ≤ δ ≤ 1/20`, `(1 - δ) e^{-B} (2 - e^I - y) - e^{B + I} δ ≥ 1/2` ([WL] states `≥ 0.71`). -/
theorem one_half_le_nonvanishing_number {B I y δ : ℝ} (hB : B ≤ 1 / 10) (hI : I ≤ 1 / 20)
    (hy : y ≤ 1 / 20) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 20) :
    1 / 2 ≤ (1 - δ) * (Real.exp (-B) * (2 - Real.exp I - y)) - Real.exp (B + I) * δ := by
  have e₁ : 9 / 10 ≤ Real.exp (-B) := by linarith [Real.add_one_le_exp (-B)]
  have e₂ : Real.exp I ≤ 20 / 19 := by
    calc Real.exp I ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 hI
      _ ≤ 1 / (1 - 1 / 20) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 20 / 19 := by norm_num
  have e₃ : Real.exp (B + I) ≤ 20 / 17 := by
    calc Real.exp (B + I) ≤ Real.exp (3 / 20) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / (1 - 3 / 20) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = 20 / 17 := by norm_num
  have hX : 341 / 380 ≤ 2 - Real.exp I - y := by linarith
  have h₁ : 9 / 10 * (341 / 380) ≤ Real.exp (-B) * (2 - Real.exp I - y) :=
    mul_le_mul e₁ hX (by norm_num) (Real.exp_pos _).le
  have h₂ : 19 / 20 * (9 / 10 * (341 / 380)) ≤
      (1 - δ) * (Real.exp (-B) * (2 - Real.exp I - y)) :=
    mul_le_mul (by linarith) h₁ (by norm_num) (by linarith)
  have h₃ : Real.exp (B + I) * δ ≤ 20 / 17 * (1 / 20) :=
    mul_le_mul e₃ hδ' hδ (by norm_num)
  linarith

/-- A `NonvanishingData` exists for every `γ₀ > 0`. -/
theorem NonvanishingData.nonempty {γ₀ : ℝ} (hγ : 0 < γ₀) :
    Nonempty (NonvanishingData γ₀) :=
  ⟨⟨γ₀, fun _ g ↦ g⁻¹, hγ, le_rfl, fun _ _ _ _ _ _ _ ↦ le_rfl, fun _ M _ ↦
    ⟨(max M 1)⁻¹, by positivity, fun g hg hg' ↦
      (le_max_left M 1).trans ((le_inv_comm₀ (by positivity : (0 : ℝ) < max M 1) hg).2 hg')⟩⟩⟩

/-! ### Factors and rates -/

/-- **A factor and a rate of [WL] `eq:nonvanishing-quantities`**: `F(c) ≥ 0` is nondecreasing in
`c ≥ 0`, and `h(ḡ) ≥ 0` tends to zero as `ḡ → 0⁺`.  The quantities of the stopping step are bounded
by products `F(c_𝒞) h(ḡ)`: the monotone factor lets a bound at one constant `c` serve all ensembles
with `c_𝒞 ≤ c`, and the rate makes the bound small with `ḡ`. -/
structure IsStoppingRate (F h : ℝ → ℝ) : Prop where
  factor_nonneg : ∀ c, 0 ≤ c → 0 ≤ F c
  monotoneOn_factor : MonotoneOn F (Ici 0)
  rate_nonneg : ∀ g, 0 ≤ h g
  tendsto_rate : Tendsto h (𝓝[>] 0) (𝓝 0)

namespace IsStoppingRate

variable {F₁ F₂ h₁ h₂ : ℝ → ℝ}

/-- The sums of the factors and of the rates are a factor and a rate. -/
theorem add (H₁ : IsStoppingRate F₁ h₁) (H₂ : IsStoppingRate F₂ h₂) :
    IsStoppingRate (F₁ + F₂) (h₁ + h₂) where
  factor_nonneg c hc := add_nonneg (H₁.factor_nonneg c hc) (H₂.factor_nonneg c hc)
  monotoneOn_factor := H₁.monotoneOn_factor.add H₂.monotoneOn_factor
  rate_nonneg g := add_nonneg (H₁.rate_nonneg g) (H₂.rate_nonneg g)
  tendsto_rate := (H₁.tendsto_rate.add H₂.tendsto_rate).trans_eq (by rw [add_zero])

/-- **Two bounds with factors and rates add up**: `F₁(c) h₁(ḡ) s + F₂(c) h₂(ḡ) s ≤
(F₁ + F₂)(c) (h₁ + h₂)(ḡ) s` for `c, s ≥ 0`. -/
theorem add_mul_le (H₁ : IsStoppingRate F₁ h₁) (H₂ : IsStoppingRate F₂ h₂) {c s : ℝ} (hc : 0 ≤ c)
    (g : ℝ) (hs : 0 ≤ s) :
    F₁ c * h₁ g * s + F₂ c * h₂ g * s ≤ (F₁ + F₂) c * (h₁ + h₂) g * s := by
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hs
  have h₃ := mul_nonneg (H₁.factor_nonneg c hc) (H₂.rate_nonneg g)
  have h₄ := mul_nonneg (H₂.factor_nonneg c hc) (H₁.rate_nonneg g)
  simp only [Pi.add_apply]
  linarith

end IsStoppingRate

/-! ### The estimates at the stopping step of an RG construction -/

namespace RGConstruction

variable {L : ℕ} [NeZero L] [CompactSpace G.carrier] (rg : RGConstruction G L)

/-- **The quantities of the stopping step** ([WL] §8 and the proof of `prop:nonvanishing`) of an
RG construction, at the torus size `m_T` and the level `q`: the quantities `B_E(𝒞)`
(`cor:remainder-sum`), `I_*(𝒞)` (`eq:insertion-total`) and `δ̄_LF` (`prop:large-field-weight`) at
the coupling `ḡ`, and the factors `F_E`, `F_I` and rates `h_E`, `h_I`, `h_y` of
`eq:nonvanishing-quantities`, with the bounds `eq:nonvanishing-quantities` of `B_E(𝒞)` and `I_*(𝒞)`
for every ensemble `𝒞` at the level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops:
`B_E(𝒞) ≤ F_E(c_𝒞) h_E(ḡ) ∑ᵢ (P(Cᵢ)/r(Cᵢ) + P_q(Cᵢ))` and
`I_*(𝒞) ≤ F_I(c_𝒞) h_I(ḡ) ∑ᵢ P_q(Cᵢ)`.

The rates and `δ̄_LF` tend to zero with `ḡ` ("the remark after `prop:large-field-weight`"), and
`F_E`, `F_I` are nondecreasing.  In [WL] all of these depend only on the constants of the
construction, `Λ_*`, `q` and `T/u`, as here.  `I_*(𝒞)` is the source's quantity with the distance
`d_×` of `eq:cross-total` replaced by its lower bound `a_{K'}` (module docstring).

The estimates which these quantities enter are `StoppingEstimates` (the stopping identity with
`StoppingCombination`) and `StoppingTermEstimates` (the same with the labelled terms,
`CoreLean.WilsonLoop.StoppingTerms`, `Proof/StoppingTerms.lean`). -/
structure StoppingQuantities (Λstar : ℝ) (mT q : ℕ) where
  /-- `B_E(𝒞)` at the coupling `ḡ` ([WL] `cor:remainder-sum`). -/
  remainderSum : ℝ → EnsembleData G → ℝ
  /-- `I_*(𝒞)` at the coupling `ḡ` ([WL] `eq:insertion-total`).  The source's `I_*(𝒞)` contains
  the total `A^×(𝒞)` of the cross species (`eq:cross-total`), which depends on the distance `d_×`
  between the loops; it is a function of `EnsembleData` once `d_×` is replaced by its lower bound
  `a_{K'} ≤ d_×`, which only enlarges it.  In the proof of `HasStoppingTermBounds` from the
  dressed loops of the terms this quantity is `I_*(𝒞) + 2 B_E(𝒞)`, because the terms with the label
  of `ℓ₀` have constants of their own (`WLConstruction.HasTrivialTermBounds`). -/
  insertionTotal : ℝ → EnsembleData G → ℝ
  /-- `δ̄_LF` at the coupling `ḡ` ([WL] `prop:large-field-weight`). -/
  largeFieldWeight : ℝ → ℝ
  /-- The factor `F_E` of `eq:nonvanishing-quantities`. -/
  remainderFactor : ℝ → ℝ
  /-- The factor `F_I` of `eq:nonvanishing-quantities`. -/
  insertionFactor : ℝ → ℝ
  /-- The rate `h_E` of `eq:nonvanishing-quantities`. -/
  remainderRate : ℝ → ℝ
  /-- The rate `h_I` of `eq:nonvanishing-quantities`. -/
  insertionRate : ℝ → ℝ
  /-- The rate `h_y` of `eq:nonvanishing-quantities`. -/
  flatRate : ℝ → ℝ
  /-- The threshold `m_G = min(1/10, log(1 + r_G))` of `lem:flat-holonomy`. -/
  flatThreshold : ℝ
  /-- `B_E(𝒞) ≥ 0` ([WL] `cor:remainder-sum`). -/
  remainderSum_nonneg : ∀ g d, 0 ≤ remainderSum g d
  /-- `I_*(𝒞) ≥ 0` ([WL] `eq:insertion-total`). -/
  insertionTotal_nonneg : ∀ g d, 0 ≤ insertionTotal g d
  /-- `δ̄_LF ≥ 0` ([WL] `prop:large-field-weight`). -/
  largeFieldWeight_nonneg : ∀ g, 0 ≤ largeFieldWeight g
  /-- `F_E ≥ 0` is nondecreasing, `h_E ≥ 0` and `h_E(ḡ) → 0` as `ḡ → 0⁺` ([WL]
  `eq:nonvanishing-quantities`). -/
  isStoppingRate_remainder : IsStoppingRate remainderFactor remainderRate
  /-- `F_I ≥ 0` is nondecreasing, `h_I ≥ 0` and `h_I(ḡ) → 0` as `ḡ → 0⁺` ([WL]
  `eq:nonvanishing-quantities`). -/
  isStoppingRate_insertion : IsStoppingRate insertionFactor insertionRate
  /-- `h_y ≥ 0` ([WL] `eq:nonvanishing-quantities`). -/
  flatRate_nonneg : ∀ g, 0 ≤ flatRate g
  /-- `δ̄_LF → 0` as `ḡ → 0⁺` ([WL], the remark after `prop:large-field-weight`). -/
  tendsto_largeFieldWeight : Tendsto largeFieldWeight (𝓝[>] 0) (𝓝 0)
  /-- `h_y(ḡ) → 0` as `ḡ → 0⁺` ([WL] `eq:nonvanishing-quantities`). -/
  tendsto_flatRate : Tendsto flatRate (𝓝[>] 0) (𝓝 0)
  /-- `m_G > 0` ([WL] `lem:flat-holonomy`). -/
  flatThreshold_pos : 0 < flatThreshold
  /-- The bound of `B_E(𝒞)` ([WL] `eq:nonvanishing-quantities`). -/
  remainderSum_le : ∀ g, 0 < g → g ≤ rg.constants.γ₀ → ∀ E : Ensemble (2 * L ^ (mT + q)) G,
    E.Admissible Λstar → rg.constants.qsharp E.repConst g ≤ q →
    remainderSum g E.data ≤ remainderFactor E.repConst * remainderRate g *
      (E.loops.map fun p ↦ p.1.isolationRatio + (p.1.perimeter : ℝ)).sum
  /-- The bound of `I_*(𝒞)` ([WL] `eq:nonvanishing-quantities`). -/
  insertionTotal_le : ∀ g, 0 < g → g ≤ rg.constants.γ₀ → ∀ E : Ensemble (2 * L ^ (mT + q)) G,
    E.Admissible Λstar → rg.constants.qsharp E.repConst g ≤ q →
    insertionTotal g E.data ≤ insertionFactor E.repConst * insertionRate g *
      (E.loops.map fun p ↦ (p.1.perimeter : ℝ)).sum

/-- **The estimates at the stopping step** ([WL] §8 and the proof of `prop:nonvanishing`) of an
RG construction, at the torus size `m_T` and the level `q`: the quantities of the stopping step
(`StoppingQuantities`) such that for every ensemble `𝒞` at the level `q ≥ q_♯(c_𝒞, ḡ)` with
admissible loops and every `K > j_q`

* the renormalised expectation `W_K(𝒞)` is a convex combination of the values of the terms with
  the bounds of `lem:term-bound` and `prop:large-field-weight` (`StoppingCombination`, with
  `A = e^{B_E + I_*}` and `δ = δ̄_LF`; `thm:stopping-identity`);
* on the term `ℓ₀`, if the loops have small diameter and `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`,
  `|⟨Ŵ_{ℓ₀}⟩| ≥ e^{-B_E}(2 - e^{I_*} - ∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²)`
  (`eq:trivial-term-from-below`, with `lem:flat-holonomy` at the background and
  `y(Cᵢ) ≤ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²`).

The presentation of `W_K(𝒞)` in `exists_stoppingCombination` is existential (see
`StoppingCombination`): it is not tied to the labelled terms of `ϱ_{K'}`.  The form with the
labelled terms is `StoppingTermEstimates`, from which these estimates follow
(`StoppingTermEstimates.toStoppingEstimates`). -/
structure StoppingEstimates (Λstar : ℝ) (mT q : ℕ) extends rg.StoppingQuantities Λstar mT q where
  /-- The identity at the stopping scale with its estimates ([WL] `thm:stopping-identity`,
  `lem:term-bound`, `prop:large-field-weight`, `eq:trivial-term-from-below`).  The presentation is
  existential: it is not tied to the labelled terms of `ϱ_{K'}`, a presentation with one term is
  allowed whenever `‖W_K(𝒞)‖ ≤ e^{B_E + I_*}` and the lower bound of `ℓ₀` holds, and it is to be
  restated with the labelled terms once the densities are defined. -/
  exists_stoppingCombination : ∀ g, 0 < g → g ≤ rg.constants.γ₀ →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar → rg.constants.qsharp E.repConst g ≤ q →
    ∀ K, rg.stoppingIndex g q < K →
      ∃ s : StoppingCombination (rg.renormExpect mT q g E K)
          (Real.exp (remainderSum g E.data + insertionTotal g E.data)) (largeFieldWeight g),
        E.SmallDiameter → (∀ p ∈ E.loops, flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ flatThreshold) →
          Real.exp (-remainderSum g E.data) * (2 - Real.exp (insertionTotal g E.data) -
            (E.loops.map fun p ↦ p.2.repConst * flatRate g * (p.1.perimeter : ℝ) ^ 2).sum) ≤
            ‖s.value s.trivialTerm‖

/-- **The estimates at the stopping step at every torus size and level** (`StoppingEstimates`;
[WL] §8 and the proof of `prop:nonvanishing`). -/
def HasStoppingEstimates (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → Nonempty (rg.StoppingEstimates Λstar mT q)

variable {rg} {Λstar : ℝ}

/-- **[WL] `thm:uniform-bound`** from the estimates at the stopping step:
`|W_K(𝒞)| ≤ B(𝒞) = e^{B_E(𝒞) + I_*(𝒞)} (1 + δ̄_LF)` (`eq:uniform-bound`), a number which depends on
`𝒞` only through its data. -/
theorem HasStoppingEstimates.uniformBound (h : rg.HasStoppingEstimates Λstar) :
    rg.UniformBound Λstar := by
  intro mT g hg hg' q hq
  obtain ⟨S⟩ := h mT q hq
  refine ⟨fun d ↦ Real.exp (S.remainderSum g d + S.insertionTotal g d) *
    (1 + S.largeFieldWeight g), fun E hE hlevel K hK ↦ ?_⟩
  obtain ⟨s, -⟩ := S.exists_stoppingCombination g hg hg' E hE hlevel K hK
  exact s.norm_le (Real.exp_pos _).le (S.largeFieldWeight_nonneg g)

namespace StoppingEstimates

variable {mT q : ℕ} (S : rg.StoppingEstimates Λstar mT q)

/-- **The function `ℓ(c, ḡ)` of [WL] `eq:nonvanishing-function`**: `0` if `q < q_♯(c, ḡ)`, and
otherwise the minimum of `1 / (10 F_E(c) h_E(ḡ))`, `1 / (20 F_I(c) h_I(ḡ))`,
`1 / (20 c h_y(ḡ))` and `m_G / h_y(ḡ)`, with `F + 1`, `c + 1` and `h(ḡ) + ḡ` in the places of `F`,
`c` and `h(ḡ)` (see the implementation notes of the module). -/
def lengthBound (c g : ℝ) : ℝ :=
  if rg.constants.qsharp c g ≤ q then
    min (min (1 / (10 * ((S.remainderFactor c + 1) * (S.remainderRate g + g))))
        (1 / (20 * ((S.insertionFactor c + 1) * (S.insertionRate g + g)))))
      (min (1 / (20 * ((c + 1) * (S.flatRate g + g)))) (S.flatThreshold / (S.flatRate g + g)))
  else 0

theorem lengthBound_nonneg {c g : ℝ} (hc : 0 ≤ c) (hg : 0 < g) : 0 ≤ S.lengthBound c g := by
  have := S.isStoppingRate_remainder.factor_nonneg c hc
  have := S.isStoppingRate_insertion.factor_nonneg c hc
  have := S.isStoppingRate_remainder.rate_nonneg g
  have := S.isStoppingRate_insertion.rate_nonneg g
  have := S.flatRate_nonneg g
  have := S.flatThreshold_pos
  unfold lengthBound
  split_ifs <;> positivity

/-- `ℓ` does not increase with `c`. -/
theorem lengthBound_le_lengthBound {c c' g : ℝ} (hc : 0 ≤ c) (hcc' : c ≤ c') (hg : 0 < g)
    (hg' : g ≤ rg.constants.γ₀) : S.lengthBound c' g ≤ S.lengthBound c g := by
  have hc' := hc.trans hcc'
  unfold lengthBound
  split_ifs with h' h h
  · have hE := S.isStoppingRate_remainder.monotoneOn_factor hc hc' hcc'
    have hI := S.isStoppingRate_insertion.monotoneOn_factor hc hc' hcc'
    have := S.isStoppingRate_remainder.factor_nonneg c hc
    have := S.isStoppingRate_insertion.factor_nonneg c hc
    have := S.isStoppingRate_remainder.rate_nonneg g
    have := S.isStoppingRate_insertion.rate_nonneg g
    have := S.flatRate_nonneg g
    gcongr
  · exact absurd ((rg.constants.qsharp_mono_left c c' g hc hcc' hg hg').trans h') h
  · have := S.lengthBound_nonneg hc hg
    rwa [lengthBound, ite_eq_left h] at this
  · exact le_rfl

/-- `ℓ(c, ḡ) → ∞` as `ḡ → 0⁺`. -/
theorem eventually_le_lengthBound {c : ℝ} (hc : 0 ≤ c) (M : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, M ≤ S.lengthBound c g := by
  obtain ⟨g₁, hg₁, hq⟩ := rg.constants.qsharp_eq_zero c hc
  have hid : Tendsto (fun g : ℝ ↦ g) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  have hlim : ∀ {h : ℝ → ℝ}, (∀ g, 0 ≤ h g) → Tendsto h (𝓝[>] 0) (𝓝 0) → ∀ a : ℝ, 0 < a →
      ∀ᶠ g in 𝓝[>] 0, M ≤ 1 / (a * (h g + g)) := fun {h} hh hlim a ha ↦ by
    have hX : Tendsto (fun g ↦ a * (h g + g)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hlim.add hid).const_mul a, ?_⟩
      filter_upwards [hpos] with g hg
      exact Set.mem_Ioi.2 (mul_pos ha (by linarith [hh g]))
    simpa [one_div] using hX.inv_tendsto_nhdsGT_zero.eventually_ge_atTop M
  have := S.isStoppingRate_remainder.factor_nonneg c hc
  have := S.isStoppingRate_insertion.factor_nonneg c hc
  filter_upwards [Ioc_mem_nhdsGT hg₁,
    hlim S.isStoppingRate_remainder.rate_nonneg S.isStoppingRate_remainder.tendsto_rate
      (10 * (S.remainderFactor c + 1)) (by positivity),
    hlim S.isStoppingRate_insertion.rate_nonneg S.isStoppingRate_insertion.tendsto_rate
      (20 * (S.insertionFactor c + 1)) (by positivity),
    hlim S.flatRate_nonneg S.tendsto_flatRate (20 * (c + 1)) (by positivity),
    hlim S.flatRate_nonneg S.tendsto_flatRate S.flatThreshold⁻¹ (inv_pos.2 S.flatThreshold_pos)]
    with g hg h₁ h₂ h₃ h₄
  rw [lengthBound, ite_eq_left ((hq g hg.1 hg.2).symm ▸ Nat.zero_le q)]
  simp only [mul_assoc] at h₁ h₂ h₃
  rw [one_div, mul_inv, inv_inv, ← div_eq_mul_inv] at h₄
  exact le_min (le_min h₁ h₂) (le_min h₃ h₄)

/-- **The data `ḡ₁`, `ℓ` of [WL] `prop:nonvanishing`** from the estimates: `ℓ` is `lengthBound`,
and `ḡ₁ ≤ γ₀` is so small that `δ̄_LF ≤ 1/20` on `(0, ḡ₁]`. -/
theorem exists_nonvanishingData : ∃ nv : NonvanishingData rg.constants.γ₀,
    nv.ℓ = S.lengthBound ∧ ∀ g, 0 < g → g ≤ nv.gbar₁ → S.largeFieldWeight g ≤ 1 / 20 := by
  obtain ⟨u, hu, hδ⟩ := eventually_nhdsGT_iff_exists_forall_le.1
    (S.tendsto_largeFieldWeight.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 20))
  have hγ := rg.constants.γ₀_pos
  refine ⟨⟨min u rg.constants.γ₀, S.lengthBound, lt_min hu hγ, min_le_right _ _,
    fun c c' g hc hcc' hg hg' ↦
      S.lengthBound_le_lengthBound hc hcc' hg (hg'.trans (min_le_right _ _)),
    fun c M hc ↦ eventually_nhdsGT_iff_exists_forall_le.1 (S.eventually_le_lengthBound hc M)⟩, rfl,
    fun g hg hg' ↦ hδ g hg (hg'.trans (min_le_left _ _))⟩

/-- **The proof of [WL] `prop:nonvanishing`** at one ensemble: if `δ̄_LF ≤ 1/20` and
`∑ᵢ (P_q(Cᵢ)² + P(Cᵢ)/r(Cᵢ)) ≤ ℓ(c_𝒞, ḡ)` for an ensemble of admissible loops of small diameter,
then `q ≥ q_♯(c_𝒞, ḡ)`, and `|W_K(𝒞)| ≥ 1/2` for every `K > j_q`: the four quantities `B_E(𝒞)`,
`I_*(𝒞)`, `∑ᵢ y(Cᵢ)` and `δ̄_LF` are at most `1/10`, `1/20`, `1/20`, `1/20`
(`eq:nonvanishing-quantities`, `eq:nonvanishing-function`), and `eq:nonvanishing-lower` gives
`eq:nonvanishing-number`. -/
theorem half_le_norm_renormExpect {g : ℝ} (hg : 0 < g) (hg' : g ≤ rg.constants.γ₀)
    (hδ : S.largeFieldWeight g ≤ 1 / 20) (E : Ensemble (2 * L ^ (mT + q)) G)
    (hE : E.Admissible Λstar) (hdiam : E.SmallDiameter)
    (hlen : E.lengthSum ≤ S.lengthBound E.repConst g) :
    rg.constants.qsharp E.repConst g ≤ q ∧
      ∀ K, rg.stoppingIndex g q < K → 1 / 2 ≤ ‖rg.renormExpect mT q g E K‖ := by
  set c := E.repConst
  have hc : 0 ≤ c := E.repConst_nonneg
  have hx := E.lengthSum_pos
  have hlevel : rg.constants.qsharp c g ≤ q := by
    by_contra h
    rw [lengthBound, ite_eq_right h] at hlen
    linarith
  refine ⟨hlevel, fun K hK ↦ ?_⟩
  rw [lengthBound, ite_eq_left hlevel] at hlen
  have hFE := S.isStoppingRate_remainder.factor_nonneg c hc
  have hFI := S.isStoppingRate_insertion.factor_nonneg c hc
  have hhE := S.isStoppingRate_remainder.rate_nonneg g
  have hhI := S.isStoppingRate_insertion.rate_nonneg g
  have hhy := S.flatRate_nonneg g
  have hm := S.flatThreshold_pos
  -- `x ≤ 1 / (a X)` gives `X x ≤ 1 / a`
  have key : ∀ {a X : ℝ}, 0 < a → 0 < X → E.lengthSum ≤ 1 / (a * X) → X * E.lengthSum ≤ 1 / a :=
    fun ha hX h ↦ by
      rw [le_div_iff₀ ha]
      rw [le_div_iff₀ (mul_pos ha hX)] at h
      linarith
  have k₁ := key (a := 10) (X := (S.remainderFactor c + 1) * (S.remainderRate g + g))
    (by norm_num) (by positivity) ((hlen.trans (min_le_left _ _)).trans (min_le_left _ _))
  have k₂ := key (a := 20) (X := (S.insertionFactor c + 1) * (S.insertionRate g + g))
    (by norm_num) (by positivity) ((hlen.trans (min_le_left _ _)).trans (min_le_right _ _))
  have k₃ := key (a := 20) (X := (c + 1) * (S.flatRate g + g))
    (by norm_num) (by positivity) ((hlen.trans (min_le_right _ _)).trans (min_le_left _ _))
  have k₄ : (S.flatRate g + g) * E.lengthSum ≤ S.flatThreshold := by
    have h := (hlen.trans (min_le_right _ _)).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the sums over the loops are at most the left side of `eq:nonvanishing-length`
  have hP : ∀ p : Loop (2 * L ^ (mT + q)) × Irrep G,
      (p.1.perimeter : ℝ) ≤ (p.1.perimeter : ℝ) ^ 2 := fun p ↦ by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have hsE : (E.loops.map fun p ↦ p.1.isolationRatio + (p.1.perimeter : ℝ)).sum ≤ E.lengthSum :=
    List.sum_le_sum fun p _ ↦ by linarith [hP p]
  have hsE₀ : 0 ≤ (E.loops.map fun p ↦ p.1.isolationRatio + (p.1.perimeter : ℝ)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact add_nonneg p.1.isolationRatio_nonneg (Nat.cast_nonneg _)
  have hsI : (E.loops.map fun p ↦ (p.1.perimeter : ℝ)).sum ≤ E.lengthSum :=
    List.sum_le_sum fun p _ ↦ by linarith [hP p, p.1.isolationRatio_nonneg]
  have hsI₀ : 0 ≤ (E.loops.map fun p ↦ (p.1.perimeter : ℝ)).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact Nat.cast_nonneg _
  -- the four quantities
  have hB : S.remainderSum g E.data ≤ 1 / 10 := by
    refine (S.remainderSum_le g hg hg' E hE hlevel).trans (le_trans ?_ k₁)
    calc S.remainderFactor c * S.remainderRate g * _
        ≤ (S.remainderFactor c + 1) * (S.remainderRate g + g) * _ := by gcongr <;> linarith
      _ ≤ _ := by gcongr
  have hI : S.insertionTotal g E.data ≤ 1 / 20 := by
    refine (S.insertionTotal_le g hg hg' E hE hlevel).trans (le_trans ?_ k₂)
    calc S.insertionFactor c * S.insertionRate g * _
        ≤ (S.insertionFactor c + 1) * (S.insertionRate g + g) * _ := by gcongr <;> linarith
      _ ≤ _ := by gcongr
  have hy : (E.loops.map fun p ↦ p.2.repConst * S.flatRate g * (p.1.perimeter : ℝ) ^ 2).sum ≤
      1 / 20 := by
    refine le_trans ?_ k₃
    calc _ ≤ (E.loops.map fun p ↦ (c + 1) * (S.flatRate g + g) *
          ((p.1.perimeter : ℝ) ^ 2 + p.1.isolationRatio)).sum :=
          List.sum_le_sum fun p hp ↦ by
            have := E.repConst_le hp
            have := p.1.isolationRatio_nonneg
            gcongr <;> linarith
      _ = (c + 1) * (S.flatRate g + g) * E.lengthSum := by
          rw [Ensemble.lengthSum, ← List.sum_map_mul_left]
  have hflat : ∀ p ∈ E.loops, S.flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ S.flatThreshold :=
    fun p hp ↦ by
      refine le_trans ?_ k₄
      have hle : (p.1.perimeter : ℝ) ^ 2 ≤ E.lengthSum :=
        (le_add_of_nonneg_right p.1.isolationRatio_nonneg).trans
          (List.single_le_sum (fun x hx ↦ by
            obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
            exact add_nonneg (sq_nonneg _) p.1.isolationRatio_nonneg) _
            (List.mem_map_of_mem hp))
      gcongr
      linarith
  -- `eq:nonvanishing-lower` and `eq:nonvanishing-number`
  obtain ⟨s, hs⟩ := S.exists_stoppingCombination g hg hg' E hE hlevel K hK
  have hδ₀ := S.largeFieldWeight_nonneg g
  refine (one_half_le_nonvanishing_number hB hI hy hδ₀ hδ).trans
    (le_trans ?_ (s.le_norm (Real.exp_pos _).le hδ₀))
  gcongr
  · linarith
  · exact hs hdiam hflat

end StoppingEstimates

/-- **[WL] `prop:nonvanishing`** from the estimates at the stopping step, with `K₀(𝒞) = j_q + 1`.
At the torus sizes and levels with `m_T + q = 0`, where there are no ensembles of [WL], the data
`ḡ₁`, `ℓ` are arbitrary. -/
theorem HasStoppingEstimates.nonvanishing (h : rg.HasStoppingEstimates Λstar) :
    Nonvanishing rg Λstar := by
  intro mT
  have key : ∀ q, ∃ nv : NonvanishingData rg.constants.γ₀, 1 ≤ mT + q →
      ∀ g, 0 < g → g ≤ rg.constants.γ₀ → g ≤ nv.gbar₁ →
        ∃ K₀ : EnsembleData G → ℕ, ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
          E.SmallDiameter → E.lengthSum ≤ nv.ℓ E.repConst g →
          rg.constants.qsharp E.repConst g ≤ q ∧ rg.stoppingIndex g q < K₀ E.data ∧
            ∀ K, K₀ E.data ≤ K → 1 / 2 ≤ ‖rg.renormExpect mT q g E K‖ := fun q ↦ by
    by_cases hq : 1 ≤ mT + q
    · obtain ⟨S⟩ := h mT q hq
      obtain ⟨nv, hℓ, hδ⟩ := S.exists_nonvanishingData
      refine ⟨nv, fun _ g hg hg' hg₁ ↦ ⟨fun _ ↦ rg.stoppingIndex g q + 1,
        fun E hE hdiam hlen ↦ ?_⟩⟩
      rw [hℓ] at hlen
      obtain ⟨hlevel, hK⟩ := S.half_le_norm_renormExpect hg hg' (hδ g hg hg₁) E hE hdiam hlen
      exact ⟨hlevel, Nat.lt_succ_self _, fun K hK' ↦ hK K hK'⟩
    · exact ⟨(NonvanishingData.nonempty rg.constants.γ₀_pos).some, fun h ↦ absurd h hq⟩
  choose nv hnv using key
  exact ⟨nv, fun g hg hg' q hq hg₁ ↦ hnv q hq g hg hg' hg₁⟩

end RGConstruction

end WilsonLoop

end CoreLean
