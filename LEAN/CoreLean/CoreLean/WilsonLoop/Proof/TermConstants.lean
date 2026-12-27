module

public import CoreLean.WilsonLoop.Core.KernelSymbol

/-!
# The constants of the terms — [WL] Appendix A, stage 4

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`) fixes at its
stage 4, after the block sizes and before the coupling, "the constants of the terms": the exponent
`κ₀ ≥ 13` of the bound `ϱ_j = ĝ_j^{κ₀}` of the `𝐑`-terms (`eq:r-bound`), the bound `E₀` of the
regular terms (Core `thm:small-field-step`), and the numbers of the second family of regular terms,
among them the constant `E^c_0` of its bounds `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` (Core
`thm:collected-step`).  The coefficient `β^c_{k+1}` of the second family is then bounded by
`C₉ C_δ E^c_{k+1}` (the proof of [WL] `prop:coefficients`(i)), with the constant `C₉` and the rate
`δ₄` of the decay of the kernels of Core `prop:polarisation`(i) and
`C_δ = Σ_{y ∈ ℤ⁴} |y|² e^{-δ₄|y|}`.  The coupling bound `γ` is chosen after all of them
(stage 6), small enough that `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`).

## Main definitions

* `TermConstants`: the numbers `κ₀`, `E₀`, `ᾱ₀`, `ᾱ₁`, `B₀`, `E^c_0` and the constants `C₉`, `δ₄`
  of `prop:polarisation`(i).
* `TermConstants.Ec`: the bound `E^c(g) = E^c_0 g^{κ₀ - 4}` of the second family at the reference
  coupling `g` of a scale.
* `TermConstants.Cδ`: `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}` (`expMoment`).

## Main statements

* `TermConstants.Ec_le_Ec`: `E^c(g)` is nondecreasing in the coupling, so that
  `E^c_j ≤ E^c_0 γ^{κ₀ - 4}` on a tube (the proof of [WL] `prop:coefficients`(i)).
* `TermConstants.eventually_Ec_le_E₀`: the condition `E^c_0 γ^{κ₀ - 4} ≤ E₀` of Core
  `eq:collected-constant` holds for all small `γ`, so it is a condition of the stage of `γ`.

## Implementation notes

* **What is not yet carried, each a debt.**
  * `C₉` and `δ₄` are free positive numbers here.  That they are constants of
    `prop:polarisation`(i) for the second family is the predicate
    `TermConstants.HasPolarisationDecay` (`Proof/TermPolarisation.lean`), relative to the sets of
    pairs of the constructions, which the run data do not yet carry (ledger #89), so the
    construction does not yet require it.  So at a statement where `T` is existential together
    with the coupling bound `γ`, the bound `C₉ C_δ E^c_{k+1}` of `β^c` is no stronger than a free
    constant; it gains its content where `T` is chosen before `γ`
    (`ZeroCouplingSetting.ExistsWLConstruction`).
  * The Core's lower bound `2^{11} (2^{6 · 2^{10}} + 1) e^{24κ} C_D⁴ ≤ E^c_0`
    (`eq:collected-constant`), which reads the constant `C_D` of `lem:collection-depth`.
  * The values of `E₀`, `ᾱ₀`, `ᾱ₁` which Core `thm:small-field-step` gives are not fields: they
    are a condition on the constants of a construction (`TermConstants.IsSmallFieldStepValues`,
    `WLConstantConditions.exists_isSmallFieldStepValues`, `Proof/ConstantConditions.lean`).  The
    lower bound of `B₀` and the factor `f_R > 1` of the stage, which the run data do not yet
    read, are not carried.
* **The order of the choices.**  [WL] `app:constants` places the numbers of the second family at
  stage 4; the Core (`sec:labels`, `sec:constants`) chooses `E^c_0` after the constant `C^α_0` of
  the radii, which [WL] places at stage 6, since `C_D` reads `C^α_0`.  Both choose it before `γ`.
  The [WL] order is met by taking `C^α_0` large, which makes `C_D` independent of it.

## References

* [WL] `app:constants` (stages 4 and 6), `eq:r-bound`, `prop:coefficients` and its proof.
* Core `thm:collected-step`, `eq:collected-constant`, `prop:polarisation`(i), `sec:labels`,
  `sec:constants`.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The constants of the terms** ([WL] `app:constants`, stage 4; Core `sec:labels`): the
exponent `κ₀ ≥ 13` of the bounds `ϱ_j = ĝ_j^{κ₀}` of the `𝐑`-terms, the bound `E₀ ≥ 1` and the
radii `ᾱ₀`, `ᾱ₁` of the regular terms, the bound `B₀` of the boundary terms, the constant
`E^c_0 > 0` of the bounds `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` of the second
family, and the constant `C₉ ≥ 0` and the rate `δ₄ > 0` of Core `prop:polarisation`(i), with which
`|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` (the proof of [WL] `prop:coefficients`(i)).

The lower bound of `E^c_0` of Core `eq:collected-constant` is not formalised (see the module
docstring); the defining property of `C₉`, `δ₄` is `TermConstants.HasPolarisationDecay`
(`Proof/TermPolarisation.lean`), which the construction does not yet require. -/
structure TermConstants where
  /-- The exponent `κ₀` of the bounds `ϱ_j = ĝ_j^{κ₀}` of the `𝐑`-terms ([WL] `eq:r-bound`). -/
  κ₀ : ℝ
  /-- The bound `E₀` of the regular terms (Core `thm:small-field-step`). -/
  E₀ : ℝ
  /-- The radius `ᾱ₀` of the spaces of the regular terms (Core `thm:small-field-step`). -/
  ᾱ₀ : ℝ
  /-- The radius `ᾱ₁` of the spaces of the regular terms (Core `thm:small-field-step`). -/
  ᾱ₁ : ℝ
  /-- The bound `B₀` of the boundary terms (Core `def:other-terms`(ii)). -/
  B₀ : ℝ
  /-- The constant `E^c_0` of the bounds of the second family (Core `thm:collected-step`). -/
  Ec₀ : ℝ
  /-- The constant `C₉` of the decay of the kernels, for a family with the bound one (Core
  `prop:polarisation`(i): `|Π_{μν}(x)| ≤ C₉ E e^{-δ₄|x|}` for a family with the bound `E`). -/
  C₉ : ℝ
  /-- The rate `δ₄` of the decay of the kernels (Core `prop:polarisation`(i)). -/
  δ₄ : ℝ
  /-- `κ₀ ≥ 13` ([WL] `app:constants`, stage 4), which contains the Core's `κ₀ > 8`. -/
  thirteen_le_κ₀ : 13 ≤ κ₀
  /-- `E₀ ≥ 1` (Core `sec:constants`). -/
  one_le_E₀ : 1 ≤ E₀
  /-- `ᾱ₀ > 0`. -/
  ᾱ₀_pos : 0 < ᾱ₀
  /-- `ᾱ₁ > 0`. -/
  ᾱ₁_pos : 0 < ᾱ₁
  /-- `B₀ > 0`. -/
  B₀_pos : 0 < B₀
  /-- `E^c_0 > 0`. -/
  Ec₀_pos : 0 < Ec₀
  /-- `C₉ ≥ 0`. -/
  C₉_nonneg : 0 ≤ C₉
  /-- `δ₄ > 0`. -/
  δ₄_pos : 0 < δ₄

namespace TermConstants

variable (T : TermConstants)

/-- **The bound `E^c(g) = E^c_0 g^{κ₀ - 4}` of the second family** at the reference coupling `g`
of a scale (Core `thm:collected-step`: `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`). -/
def Ec (g : ℝ) : ℝ := T.Ec₀ * g ^ (T.κ₀ - 4)

/-- **`C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}`** (the proof of [WL] `prop:coefficients`(i)). -/
def Cδ : ℝ := expMoment 4 2 T.δ₄

theorem eight_lt_κ₀ : 8 < T.κ₀ := by linarith [T.thirteen_le_κ₀]

theorem four_le_κ₀ : 4 ≤ T.κ₀ := by linarith [T.thirteen_le_κ₀]

theorem E₀_pos : 0 < T.E₀ := one_pos.trans_le T.one_le_E₀

theorem Cδ_nonneg : 0 ≤ T.Cδ := expMoment_nonneg _ _

theorem Ec_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ T.Ec g :=
  mul_nonneg T.Ec₀_pos.le (Real.rpow_nonneg hg _)

/-- **`E^c(g)` is nondecreasing in the coupling**, since `κ₀ ≥ 4`; in particular
`E^c_j ≤ E^c_0 γ^{κ₀ - 4}` for the reference couplings `ĝ_j ≤ γ` of a tube (the proof of [WL]
`prop:coefficients`(i)). -/
theorem Ec_le_Ec {g g' : ℝ} (hg : 0 ≤ g) (hgg' : g ≤ g') : T.Ec g ≤ T.Ec g' :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg hgg' (by linarith [T.four_le_κ₀]))
    T.Ec₀_pos.le

theorem monotoneOn_Ec : MonotoneOn T.Ec (Ici 0) :=
  fun _ hg _ _ hgg' ↦ T.Ec_le_Ec hg hgg'

/-- `E^c(g) → 0` as `g → 0⁺`, since `κ₀ > 4`. -/
theorem tendsto_Ec : Tendsto T.Ec (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun g : ℝ ↦ g ^ (T.κ₀ - 4)) (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuousAt_rpow_const 0 (T.κ₀ - 4) (Or.inr (by linarith [T.eight_lt_κ₀]))
    simpa [Real.zero_rpow (by linarith [T.eight_lt_κ₀] : T.κ₀ - 4 ≠ 0)] using
      this.tendsto.mono_left nhdsWithin_le_nhds
  have h' := h.const_mul T.Ec₀
  rw [mul_zero] at h'
  exact h'

/-- **The condition `E^c_0 γ^{κ₀ - 4} ≤ E₀` of Core `eq:collected-constant` holds for all small
`γ`**: it is a condition of the stage of `γ` ([WL] `app:constants`, stage 6), after the constants
of the terms. -/
theorem eventually_Ec_le_E₀ : ∀ᶠ γ in 𝓝[>] 0, T.Ec γ ≤ T.E₀ :=
  T.tendsto_Ec.eventually (ge_mem_nhds T.E₀_pos)

/-- **The bounds of the second family are at most `E₀` on the couplings below `γ`** if
`E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`). -/
theorem Ec_le_E₀ {γ g : ℝ} (hγ : T.Ec γ ≤ T.E₀) (hg : 0 ≤ g) (hgγ : g ≤ γ) : T.Ec g ≤ T.E₀ :=
  (T.Ec_le_Ec hg hgγ).trans hγ

end TermConstants

end WilsonLoop

end CoreLean
