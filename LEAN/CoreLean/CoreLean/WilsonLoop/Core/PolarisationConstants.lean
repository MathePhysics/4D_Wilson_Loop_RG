module

public import CoreLean.WilsonLoop.Core.TorusMoment
public import CoreLean.WilsonLoop.Core.StepFunctional

/-!
# The constants `C₉`, `δ₄` of Core `prop:polarisation`(i)

Core `prop:polarisation`(i) bounds the kernel of a family of regular terms: for a family `𝐄` at
the scale `j` with the constants `α₀`, `α₁`, `E₀`, `κ` (`κ ≥ κ₁`), the polarisation of
`B ↦ Σ_z 𝐄(U_j(e^{iB}), z)` has `|Π(b, b')| ≤ C₉ E₀ e^{-δ₄|b_- - b'_-|/a_j}`, with numbers `C₉`,
`δ₄` which do not depend on the family, the torus or the scale.  [WL] applies it to the families
of each step, the first `𝐄_fl` and the second `𝐄_c` (the proof of `prop:coefficients`(i): "whose
proof uses of a family only that its terms are holomorphic and bounded"), and bounds their
coefficients by `C₉ C_δ E₀`, `C_δ = Σ_{y ∈ ℤ⁴} |y|² e^{-δ₄|y|}`.

This file states that property of two numbers for a class of families, so that a choice of `C₉`,
`δ₄` can be required to be constants of `prop:polarisation`(i), and derives the bound of the
coefficient from it.

## Main definitions

* `CoreLean.WilsonLoop.IsPolarisationDecay`: the polarisation of a function `F` of the fields of
  the torus decays, `‖Π(b, b')‖ ≤ C e^{-δ|b'_- - b_-|_∞}` for all positive bonds `b`, `b'` (the
  form of Core `prop:polarisation`(i)).
* `CoreLean.WilsonLoop.RegularFamily.HasKernelDecay`: so for the total `B ↦ Σ_z 𝐄(𝕋, U(B), z)` of
  a family.
* `CoreLean.WilsonLoop.IsPolarisationConstants`: `C₉`, `δ₄` are constants of
  `prop:polarisation`(i) for a class `𝒦` of families with their bounds: every family `𝐄` of the
  class with the bound `E₀` has the decay `C₉ E₀ e^{-δ₄|x|_∞}`.
* `CoreLean.WilsonLoop.RegularFamily.minimalCoeff`: the coefficient `β(𝐄)` of Core
  `def:polarisation` at the minimal configurations `U_{n+1}(e^{iB})` of the scale `n + 1` of the
  torus sequence (`torusMovedMinimiser`), the coefficient `torusMoment` at the configurations of
  the Core.

## Main statements

* `IsPolarisationDecay.isExpDecay_kernel`: the decay of the kernel `Π_{μν}(x)` of
  `def:polarisation`(ii), the bond pairs `(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)`.
* `RegularFamily.HasKernelDecay.norm_torusMoment_le`: `|β(𝐄)| ≤ C C_δ` under the decay
  (`RegularFamily.norm_torusMoment_le`).
* `IsPolarisationConstants.norm_torusMoment_le`: `|β(𝐄)| ≤ C₉ E₀ C_δ` for the families of the class
  (the proof of [WL] `prop:coefficients`(i)).
* `IsPolarisationConstants.of_isRegularAlong`: constants of `prop:polarisation`(i) for the families
  on the pairs of the constructions (Core `def:derived-terms`) are constants for the families of
  regular terms on larger spaces (`def:regular-terms`): such a family is a family on the pairs of
  the constructions (`RegularFamily.IsRegular.isRegularAlong`).
* `RegularFamily.minimalCoeff_eq_torusMoment_torusBackground`: the coefficient at
  `U_{n+1}(e^{iB})` is the coefficient at the minimal configurations `torusBackground` of the data
  `e^{iB}`.

## Implementation notes

* **The class of families is a parameter.**  Core `prop:polarisation` is stated for the families of
  regular terms on the spaces `𝔘^c_j(X; α₀, α₁)` (`def:regular-terms`), and the Core applies it
  also to the families on the pairs of the constructions (`thm:collected-step`(i),
  `eq:collected-coefficient`), whose sets `𝔓_j(X)` are still parameters of the densities (ledger
  #89).  That second use goes beyond the class for which `prop:polarisation` is stated and proved:
  the proof (Cauchy estimates in the complex parameters `s`, `t` of the variation) needs the
  complex families of those parameters to lie in the classes of `def:derived-terms`.  It is
  the Core's own use, and it is tentative here until those classes are formalised.  The
  predicate is therefore stated for a class `𝒦 E E₀` ("`E` is a family of the class with the bound
  `E₀`"), and the classes of the Core are `IsRegular` and `IsRegularAlong` at the rate
  `κ`.  Whether two given numbers are constants for the class of the construction is the content of
  `prop:polarisation`(i); its proof for upstream's presentation of the families is
  `exists_polarisationKernel_bounds` (`Core/RegularTermsPolarisation.lean`).
* **The configurations `U(B)` are an argument**, as in `Core/TorusMoment.lean`; the Core's are
  `U_j(e^{iB})`, and `RegularFamily.minimalCoeff` is the coefficient there.

## References

* Core `def:polarisation`, `prop:polarisation`(i), `def:regular-terms`, `def:derived-terms`,
  `thm:collected-step`, `eq:collected-coefficient`.
* [WL] `prop:coefficients` and its proof.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The decay of the polarisation of a function of the fields of the torus -/

section Decay

variable {d n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The polarisation of `F` decays as `C e^{-δ|x|_∞}`** (the form of Core `prop:polarisation`(i)):
for every two positive bonds `b = (μ, y)`, `b' = (ν, y')` of the torus `(ℤ/n)^d`,
`‖Π(b, b')‖ ≤ C e^{-δ|y' - y|_∞}`, with the coordinates of `y' - y` in `(-n/2, n/2]`, `Π(b, b')`
the coefficients of the polarisation (`polarisationCoeff`, `def:polarisation`(ii)). -/
def IsPolarisationDecay (F : (Fin d × (Fin d → ZMod n) → E) → W) (C δ : ℝ) : Prop :=
  ∀ b b' : Fin d × (Fin d → ZMod n), ‖polarisationCoeff F b b'‖ ≤
    C * Real.exp (-δ * ‖fun i ↦ ((b'.2 - b.2) i).valMinAbs‖)

namespace IsPolarisationDecay

variable {F : (Fin d × (Fin d → ZMod n) → E) → W} {C δ : ℝ}

/-- **The kernel decays**: `‖Π_{μν}(x)‖ ≤ C e^{-δ|x̃|_∞}`, the bond pairs `(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)`
(`polarisationKernel`). -/
theorem isExpDecay_kernel (h : IsPolarisationDecay F C δ) (μ ν : Fin d) :
    IsExpDecay C δ fun x ↦ ‖polarisationKernel F μ ν x‖ := fun x ↦ by
  simpa [polarisationKernel] using h (μ, 0) (ν, x)

/-- The constant of a decay bound is nonnegative. -/
theorem nonneg [NeZero d] (h : IsPolarisationDecay F C δ) : 0 ≤ C :=
  (h.isExpDecay_kernel 0 0).nonneg

/-- A decay bound stays true with a larger constant and a smaller rate. -/
theorem mono (h : IsPolarisationDecay F C δ) {C' δ' : ℝ} (hC : C ≤ C') (hδ : δ' ≤ δ) :
    IsPolarisationDecay F C' δ' := fun b b' ↦ by
  have hC₀ : 0 ≤ C := by simpa [← Pi.zero_def] using (norm_nonneg _).trans (h b b)
  exact (h b b').trans <| mul_le_mul hC (Real.exp_le_exp.2 <|
    mul_le_mul_of_nonneg_right (neg_le_neg hδ) (norm_nonneg _)) (Real.exp_pos _).le
      (hC₀.trans hC)

end IsPolarisationDecay

end Decay

/-! ### The decay of the polarisation of a family -/

namespace RegularFamily

variable {N n p : ℕ} [NeZero n] [NeZero p] {π c : CubeGrid n} {G : GaugeGroup N} (a : ℂ)
  (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N n)

/-- **The polarisation of a family decays as `C e^{-δ|x|_∞}`** (the form of Core
`prop:polarisation`(i)): the polarisation of the total `B ↦ Σ_z 𝐄(𝕋, U(B), z)` (`torusTotal`) has
`‖Π(b, b')‖ ≤ C e^{-δ|b'_- - b_-|_∞}` for all positive bonds `b`, `b'` (`IsPolarisationDecay`). -/
def HasKernelDecay (E : RegularFamily N π c) (C δ : ℝ) : Prop :=
  IsPolarisationDecay (E.torusTotal a hG U) C δ

variable {a hG U} {E : RegularFamily N π c} {C δ : ℝ}

/-- The constant of a decay bound is nonnegative. -/
theorem HasKernelDecay.nonneg (h : E.HasKernelDecay a hG U C δ) : 0 ≤ C :=
  IsPolarisationDecay.nonneg h

/-- A decay bound stays true with a larger constant and a smaller rate. -/
theorem HasKernelDecay.mono (h : E.HasKernelDecay a hG U C δ) {C' δ' : ℝ} (hC : C ≤ C')
    (hδ : δ' ≤ δ) : E.HasKernelDecay a hG U C' δ' :=
  IsPolarisationDecay.mono h hC hδ

/-- **The coefficient of a family with a decaying polarisation** (the proof of [WL]
`prop:coefficients`(i)): `|β(𝐄)| ≤ C C_δ`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ|y|_∞}`, from the decay of
the kernel `Π_{12}` (`IsPolarisationDecay.isExpDecay_kernel`). -/
theorem HasKernelDecay.norm_torusMoment_le (h : E.HasKernelDecay a hG U C δ) (hδ : 0 < δ) :
    ‖E.torusMoment a hG U‖ ≤ C * expMoment 4 2 δ :=
  E.norm_torusMoment_le a hG U hδ (IsPolarisationDecay.isExpDecay_kernel h 0 1)

end RegularFamily

/-! ### The constants of `prop:polarisation`(i) for a class of families -/

section Constants

variable {N n p : ℕ} [NeZero n] [NeZero p] {π c : CubeGrid n} {G : GaugeGroup N} (a : ℂ)
  (hG : G.LieInput) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (U : (Fin 4 × Site p → V) → Config N n)

/-- **`C₉` and `δ₄` are constants of Core `prop:polarisation`(i) for the class `𝒦` of families**,
at the configurations `U(B)`: every family `𝐄` of the class with the bound `E₀` (`𝒦 𝐄 E₀`) has a
polarisation with the decay `‖Π(b, b')‖ ≤ C₉ E₀ e^{-δ₄|b'_- - b_-|_∞}`
(`RegularFamily.HasKernelDecay`).  The
classes of the Core are the families of regular terms with the bound `E₀` on the spaces
`𝔘^c_j(X; α₀, α₁)` at the rate `κ ≥ κ₁` (`RegularFamily.IsRegular`, `def:regular-terms`), and those
on the pairs of the constructions (`RegularFamily.IsRegularAlong`, `def:derived-terms`;
tentative, see the module docstring), at the minimal configurations `U = U_j(e^{iB})`
(`RegularFamily.minimalCoeff`); the numbers are then those of `prop:polarisation`, which depend on
`L`, `G`, `M`, `κ`, `β_d`, `α₀`, `α₁` only. -/
def IsPolarisationConstants (𝒦 : RegularFamily N π c → ℝ → Prop) (C₉ δ₄ : ℝ) : Prop :=
  ∀ E E₀, 𝒦 E E₀ → E.HasKernelDecay a hG U (C₉ * E₀) δ₄

variable {a hG U} {𝒦 𝒦' : RegularFamily N π c → ℝ → Prop} {C₉ δ₄ : ℝ}

namespace IsPolarisationConstants

/-- **The coefficient of a family of the class** (the proof of [WL] `prop:coefficients`(i), from
Core `prop:polarisation`(i)): `|β(𝐄)| ≤ C₉ E₀ C_δ` for a family `𝐄` of the class with the bound
`E₀`, `C_δ = Σ_{y ∈ ℤ⁴} |y|_∞² e^{-δ₄|y|_∞}`. -/
theorem norm_torusMoment_le (h : IsPolarisationConstants a hG U 𝒦 C₉ δ₄) (hδ₄ : 0 < δ₄)
    {E : RegularFamily N π c} {E₀ : ℝ} (hE : 𝒦 E E₀) :
    ‖E.torusMoment a hG U‖ ≤ C₉ * E₀ * expMoment 4 2 δ₄ :=
  (h E E₀ hE).norm_torusMoment_le hδ₄

/-- Constants for a class are constants for every smaller class. -/
theorem anti (h : IsPolarisationConstants a hG U 𝒦 C₉ δ₄) (h𝒦 : ∀ E E₀, 𝒦' E E₀ → 𝒦 E E₀) :
    IsPolarisationConstants a hG U 𝒦' C₉ δ₄ :=
  fun E E₀ hE ↦ h E E₀ (h𝒦 E E₀ hE)

/-- A larger constant and a smaller rate are constants too, for a class of families with
nonnegative bounds. -/
theorem mono (h : IsPolarisationConstants a hG U 𝒦 C₉ δ₄) (h𝒦 : ∀ E E₀, 𝒦 E E₀ → 0 ≤ E₀)
    {C₉' δ₄' : ℝ} (hC : C₉ ≤ C₉') (hδ : δ₄' ≤ δ₄) : IsPolarisationConstants a hG U 𝒦 C₉' δ₄' :=
  fun E E₀ hE ↦ (h E E₀ hE).mono (mul_le_mul_of_nonneg_right hC (h𝒦 E E₀ hE)) hδ

/-- **Constants for the families on the pairs of the constructions are constants for the
families of regular terms** (Core, the remark after `def:derived-terms`: "a family of regular
terms with the constants `(α₀, α₁, E'₀, κ)` is such a family for every `ρ̄`"): if the pairs of the
constructions `𝔒` lie in the spaces `𝔘` and take their values in `G^c` and `𝔤^c`, every family of
regular terms on `𝔘` is a family on the pairs of the constructions with the same bound
(`RegularFamily.IsRegular.isRegularAlong_of_interiorSaturated`), the membership in the spaces
depending on the second entry at the interior bonds only. -/
theorem of_isRegularAlong {𝔘 : PairSets N π} {𝔒 : PairSetsOver N π} {κ : ℝ}
    (h : IsPolarisationConstants a hG U
      (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegularAlong G 𝔒 E₀ κ) C₉ δ₄)
    (h𝔘 : ∀ X ∈ Cubes.domains π.num, PairOn.InteriorSaturated G (𝔘 X))
    (h𝔒 : ∀ X, overPairs 𝔒 X ⊆ 𝔘 X)
    (h𝔒c : ∀ X, ∀ q ∈ overPairs 𝔒 X, q.MemComplexified G) :
    IsPolarisationConstants a hG U
      (fun (E : RegularFamily N π c) E₀ ↦ E.IsRegular G 𝔘 E₀ κ) C₉ δ₄ :=
  h.anti fun _ _ hE ↦ hE.isRegularAlong_of_interiorSaturated hG h𝔘 h𝔒 h𝔒c

end IsPolarisationConstants

end Constants

/-! ### The coefficient at the minimal configurations of the torus -/

namespace RegularFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k) (a : ℂ) {π c : CubeGrid S.size}

/-- **The coefficient `β(𝐄)` of a family at the minimal configurations of the scale `n + 1`** (Core
`def:polarisation`, `eq:coefficient`): the coefficient `torusMoment` of the total
`B ↦ Σ_z 𝐄(𝕋, U_{n+1}(e^{iB}), z)` at the minimal configurations `U_{n+1}(e^{iB})` of the scale
`n + 1` of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` for the
data `e^{iB}` at the trivial base (`torusMovedMinimiser`), with the numbers `a^v_0`, `a^v_1` of
`thm:minimiser`. -/
def minimalCoeff (E : RegularFamily N π c) : ℂ :=
  E.torusMoment a hG (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn)

omit [NeZero N] [NeZero R] in
/-- **The coefficient at the minimal configurations of the data `e^{iB}`**: the coefficient of
`def:polarisation` is `torusMoment` at `B ↦ U_{n+1}(e^{iB})`, the minimal configuration
`torusBackground` of the scale `n + 1` for the field `e^{iB}` (`GField.expChart`). -/
theorem minimalCoeff_eq_torusMoment_torusBackground (E : RegularFamily N π c) :
    E.minimalCoeff hr hG S e he R a₀v a₁v n hn a =
      E.torusMoment a hG fun B : Fin 4 × Site (S.cellNum (n + 1)) → GaugeGroup.LieSpace hG ↦
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn (GField.expChart B)).toConfig := by
  simp only [minimalCoeff, toConfig_torusBackground_expChart]

end RegularFamily

end WilsonLoop

end CoreLean
