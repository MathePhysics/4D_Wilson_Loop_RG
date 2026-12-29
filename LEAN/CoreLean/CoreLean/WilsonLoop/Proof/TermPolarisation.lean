module

public import CoreLean.WilsonLoop.Core.PolarisationConstants
public import CoreLean.WilsonLoop.Proof.TermConstants

/-!
# The constants `C₉`, `δ₄` of the terms are those of Core `prop:polarisation`(i)

The constants of the terms (`TermConstants`) carry two numbers `C₉ ≥ 0` and `δ₄ > 0` with which
[WL] bounds the coefficient of the second family, `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}` (the proof of
`prop:coefficients`(i)).  They are the constants of Core `prop:polarisation`(i) for the families of
regular terms on the pairs of the constructions, of which the second family `𝐄^{(k+1)}_c` with the
bound `E^c_{k+1}` is one (Core `thm:collected-step`(i)).  This file states that property of the
constants (`TermConstants.HasPolarisationDecay`) and derives from it the decay of the kernel of the
second family and the bound of its coefficient.

## Main definitions

* `CoreLean.WilsonLoop.TermConstants.HasPolarisationDecay`: `C₉`, `δ₄` are constants of
  `prop:polarisation`(i) (`IsPolarisationConstants`) for the families of regular terms on the pairs
  `𝔒` of the constructions, with their gauge fields, and the rate `κ` (`IsRegularAlong`,
  Core `def:derived-terms`), at the configurations `U(B)`.

## Main statements

* `TermConstants.HasPolarisationDecay.hasKernelDecay`: the polarisation of a second family with the
  bound `E^c(g) = E^c_0 g^{κ₀ - 4}` decays as `C₉ E^c(g) e^{-δ₄|b'_- - b_-|_∞}`.
* `TermConstants.HasPolarisationDecay.norm_torusMoment_le`: its coefficient has
  `|β(𝐄_c)| ≤ C₉ C_δ E^c(g)`, the bound of `RGConstruction.IsCollectedCoeff` (the proof of [WL]
  `prop:coefficients`(i)), at the minimal configurations `U_{n+1}(e^{iB})` of Core
  `def:polarisation` too (`RegularFamily.minimalCoeff` is `torusMoment` there).
* `TermConstants.HasPolarisationDecay.isPolarisationConstants_isRegular`: the constants serve for
  the families of regular terms on larger spaces too (the first family of a step).

## Implementation notes

* **The use of `prop:polarisation`(i) is tentative.**  The Core applies `prop:polarisation`(i),
  stated and proved for the families of regular terms on the spaces `𝔘^c_j(X; α₀, α₁)`, to the
  families on the pairs of the constructions (`thm:collected-step`(i), `eq:collected-coefficient`).
  Its proof by Cauchy estimates in the complex parameters `s`, `t` of the variation needs the
  complex families of those parameters to lie in the classes of `def:derived-terms` (the families
  over one gauge field of `IsRegularAlong`); the
  Core's own use beyond its stated class is therefore recorded as tentative until those classes
  are formalised.
* The sets `𝔓_j(X)` of the constructions, with their gauge fields, are still parameters of the
  densities (ledger #89), and the run data of the construction do not yet carry them, so the
  property is stated for given sets; the construction of [WL] requires it of its
  constants once its second family is formed (ledger #2114).

## References

* Core `prop:polarisation`(i), `def:derived-terms`, `thm:collected-step`(i),
  `eq:collected-coefficient`.
* [WL] `app:constants`, stage 4; `prop:coefficients` and its proof.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace TermConstants

variable (T : TermConstants) {N n p : ℕ} [NeZero n] [NeZero p] {π : CubeGrid n}
  {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N n)

/-- **`C₉` and `δ₄` of the constants of the terms are constants of Core `prop:polarisation`(i) for
the second family** ([WL] `app:constants`, stage 4; the proof of `prop:coefficients`(i)): every
family of regular terms on the pairs `𝔒` of the constructions, with their gauge fields, a
bound `E₀` and the rate `κ` (`RegularFamily.IsRegularAlong`, Core `def:derived-terms`), on the
second grid `c`, has a polarisation at the configurations `U(B)` with the decay
`‖Π(b, b')‖ ≤ C₉ E₀ e^{-δ₄|b'_- - b_-|_∞}` (`IsPolarisationConstants`).  The second family
`𝐄^{(k+1)}_c` of a step is such a family with the bound `E^c_{k+1}` (Core `thm:collected-step`(i));
the configurations of the Core are the minimal configurations `U_{k+1}(e^{iB})`
(`RegularFamily.minimalCoeff`).

This is tentative: `prop:polarisation`(i) is stated for the families of regular terms on the spaces
`𝔘^c_j(X; α₀, α₁)`, and applying it to the families on the pairs of the constructions
(`thm:collected-step`(i), `eq:collected-coefficient`) is the Core's own use beyond that class; its
Cauchy estimates need the complex `s`, `t`-families to lie in the classes of `def:derived-terms`. -/
def HasPolarisationDecay (c : CubeGrid n) (𝔒 : PairSetsOver N π) (κ : ℝ) : Prop :=
  IsPolarisationConstants a hG U
    (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegularAlong G 𝔒 E₀ κ) T.C₉ T.δ₄

namespace HasPolarisationDecay

variable {T a hG U} {c : CubeGrid n} {𝔒 : PairSetsOver N π} {κ : ℝ}

/-- **The polarisation of the second family decays** (Core `prop:polarisation`(i) for the second
family, `thm:collected-step`(i)): a family on the pairs of the constructions with the bound
`E^c(g) = E^c_0 g^{κ₀ - 4}` has `‖Π(b, b')‖ ≤ C₉ E^c(g) e^{-δ₄|b'_- - b_-|_∞}`. -/
theorem hasKernelDecay (h : T.HasPolarisationDecay a hG U c 𝔒 κ)
    {E : RegularFamily N π c} {g : ℝ} (hE : E.IsRegularAlong G 𝔒 (T.Ec g) κ) :
    E.HasKernelDecay a hG U (T.C₉ * T.Ec g) T.δ₄ :=
  h E _ hE

/-- **The coefficient of the second family** (the proof of [WL] `prop:coefficients`(i):
`|β(𝐄^{(k+1)}_c)| ≤ C₉ C_δ E^c_{k+1}`): a family on the pairs of the constructions with the bound
`E^c(g)` has `|β(𝐄_c)| ≤ C₉ C_δ E^c(g)`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}`
(`TermConstants.Cδ`).  This is the bound of `RGConstruction.IsCollectedCoeff`. -/
theorem norm_torusMoment_le (h : T.HasPolarisationDecay a hG U c 𝔒 κ)
    {E : RegularFamily N π c} {g : ℝ} (hE : E.IsRegularAlong G 𝔒 (T.Ec g) κ) :
    ‖E.torusMoment a hG U‖ ≤ T.C₉ * T.Cδ * T.Ec g := by
  rw [mul_right_comm]
  exact IsPolarisationConstants.norm_torusMoment_le h T.δ₄_pos hE

/-- **The constants serve for the families of regular terms** on spaces `𝔘` which contain the pairs
`𝔒` of the constructions (Core, the remark after `def:derived-terms`), such as the first family of
a step; membership in the spaces depends on the second entry at the interior bonds only, as in the
Core's spaces, and the pairs of the constructions take their values in `G^c` and `𝔤^c`. -/
theorem isPolarisationConstants_isRegular (h : T.HasPolarisationDecay a hG U c 𝔒 κ)
    {𝔘 : PairSets N π} (h𝔘 : ∀ X ∈ Cubes.domains π.num, PairOn.InteriorSaturated G (𝔘 X))
    (h𝔒 : ∀ X, overPairs 𝔒 X ⊆ 𝔘 X) (h𝔒c : ∀ X, ∀ q ∈ overPairs 𝔒 X, q.MemComplexified G) :
    IsPolarisationConstants a hG U
      (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegular G 𝔘 E₀ κ) T.C₉ T.δ₄ :=
  IsPolarisationConstants.of_isRegularAlong h h𝔘 h𝔒 h𝔒c

end HasPolarisationDecay

end TermConstants

end WilsonLoop

end CoreLean
