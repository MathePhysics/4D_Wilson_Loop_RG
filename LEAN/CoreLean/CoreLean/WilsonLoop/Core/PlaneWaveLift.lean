module

public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.Core.SymbolForm

/-!
# The symbols at a plane wave read on a level

Supplement `S-lem:level-lift`(iv) reads the polarisation of a function `F` of the fields of the
lattice `T^{(k)}` at the configuration of the window on a level: near `0`,
`F(B) = 𝔣(g(⟨B⟩_p))` with the average `⟨B⟩_p` over the translations `T_p` of the plane wave of `p`,
a lift `g` of the fields of `T^{(k)}` to those of the level with `g(0) = 0`, and a function `𝔣` of
the fields of the level.  If `𝔣` is of class `C²` at `0`, invariant under the constant gauge
transformations (so that its derivative at `0` vanishes, for a simple group), with a polarisation
which vanishes on the gradients and is translation invariant (`IsLevelFunction`), and if the
derivative of `g` maps the plane wave `c e^{ip·y}` to a field `V` of the level up to a gradient,
then `c^* Π̂_F(q) c = |T^{(k)}|⁻¹ R(V)` with the form `R` (`symbolForm`) of the symbols of `𝔣`
(`IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`).  This is the step "the lift" of
Supplement `S-prop:current-total` and `S-prop:bare-from-top`, common to the terms of the current
and to the bare part of the window.

## Main definitions

* `IsLevelFunction f`: the hypotheses of `S-lem:level-lift`(iv) on the function `𝔣_j` of the level,
  with the translation invariance under which its symbols read its polarisation.

## Main statements

* `IsLevelFunction.star_dotProduct_planeWaveSymbol_mulVec_eq`: **the symbol at a plane wave read
  on the level**.

## References

* Supplement `S-lem:level-lift`(iv), `S-prop:current-total` ("The lift"), `S-prop:bare-from-top`
  ("The lift"), `S-prop:one-loop-window` (Step 2), `S-eq:level-form-symbol`.
-/

@[expose] public section

open Filter Matrix LinearMap
open scoped Topology

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {K : ℕ} [NeZero K]

/-- **A function of the fields of a level which its symbols read** (Supplement
`S-lem:level-lift`(iv), the hypotheses on the function `𝔣_j` of the fields of the level `j`, with
the translation invariance of `S-sec:symbols`): `f` is of class `C²` at `0`, invariant near `0`
under the constant gauge transformations with values in `G` (so that, for a simple group, its
derivative at `0` vanishes: `fderiv_eq_zero_of_comp_adField`), its polarisation vanishes on the
gradients (`VanishesOnGradients`), and its coefficients are invariant under the translations of
the lattice (`IsTranslationInvariantCoeff`), so that its polarisation is read on its symbols
(`polarisationForm_bondField_eq_symbolForm`). -/
structure IsLevelFunction (f : (Fin 4 × Site K → LieSpace hG) → ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f 0
  comp_adField : ∀ w : G.carrier, f ∘ adField hG _ w =ᶠ[𝓝 0] f
  vanishesOnGradients : VanishesOnGradients f
  isTranslationInvariantCoeff : IsTranslationInvariantCoeff f

namespace IsLevelFunction

variable {f : (Fin 4 × Site K → LieSpace hG) → ℝ}

/-- **The symbols of a function of a level are those of its polarisation**
(`planeWaveSymbol_eq_polarisationSymbol`). -/
theorem planeWaveSymbol_eq (hf : IsLevelFunction f) :
    (fun θ ↦ planeWaveSymbol f θ) = fun θ ↦ polarisationSymbol f (planeWave θ) :=
  funext fun θ ↦ planeWaveSymbol_eq_polarisationSymbol hf.isTranslationInvariantCoeff θ

/-- **The form of a function of a level at a field up to a gradient is the form of its symbols**
(Supplement `S-eq:level-form-symbol`, and `S-lem:level-sums`: `R_j(V + dλ) = R_j(V)`):
`Π_f((V + dω)^*, V + dω) = R(V)` for a field `V = bondField W` of the level with `W(0) = 0`
(`polarisationForm_add_bondGradient`, `polarisationForm_bondField_eq_symbolForm`). -/
theorem polarisationForm_bondField_add_bondGradient (hf : IsLevelFunction f)
    {W : Site K → Fin 4 → ℂ} (hW : W 0 = 0) (ω : Site K → ℂ) :
    polarisationForm f (bondField W + bondGradient ℂ ω) =
      symbolForm (fun θ ↦ planeWaveSymbol f θ) W := by
  rw [polarisationForm_add_bondGradient hf.contDiffAt hf.vanishesOnGradients, hf.planeWaveSymbol_eq,
    polarisationForm_bondField_eq_symbolForm hf.isTranslationInvariantCoeff hW]

variable {K' : ℕ} [NeZero K']

/-- **The symbol at a plane wave read on a level** (Supplement `S-lem:level-lift`(iv) with
`S-eq:symbol-plane-wave`; "The lift" of `S-prop:current-total` and `S-prop:bare-from-top`): for a
simple group, let `F` be a function of the fields of a lattice `T` which near `0` is
`f ∘ g ∘ ⟨·⟩_p`, with the average `⟨·⟩_p` over the translations which fix the plane wave of `q`
(`planeWaveAverage`), a map `g` of class `C²` at `0` with `g(0) = 0` into the fields of a level,
and a function `f` of the level which its symbols read (`IsLevelFunction`).  If the derivative of
`g` at `0` acts on the components alike, `Dg(0) = A ⊗ id_𝔤`, and the complexification of `A` maps
the plane wave `c e^{ip·y}` of `q` to `V + dω` with a field `V = bondField W` of the level,
`W(0) = 0`, then `c^* Π̂_F(q) c = |T|⁻¹ R(V)`, with the form `R` (`symbolForm`) of the symbols of
`f` and `|T| = K⁴`.

The proof: the average does not change the symbol at `q`
(`planeWaveSymbol_comp_planeWaveAverage`), the symbol at `q` is `|T|⁻¹ Π_{f ∘ g}(B^*, B)` at the
plane wave (`star_dotProduct_planeWaveSymbol_mulVec`), the chain rule reads it as `Π_f((AB)^*, AB)`
(`polarisationForm_comp_of_fderiv_eq_piExtend`), and `Π_f((V + dω)^*, V + dω) = R(V)`
(`polarisationForm_bondField_add_bondGradient`). -/
theorem star_dotProduct_planeWaveSymbol_mulVec_eq (hsimple : G.IsSimple) (hf : IsLevelFunction f)
    {g : (Fin 4 × Site K' → LieSpace hG) → (Fin 4 × Site K → LieSpace hG)}
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) {q : Site K'}
    {F : (Fin 4 × Site K' → LieSpace hG) → ℝ} (hF : F =ᶠ[𝓝 0] (f ∘ g) ∘ planeWaveAverage _ q)
    {A : (Fin 4 × Site K' → ℝ) →ₗ[ℝ] (Fin 4 × Site K → ℝ)}
    (hA : (fderiv ℝ g 0 : _ →ₗ[ℝ] _) = piExtend (LieSpace hG) A) {c : Fin 4 → ℂ}
    {W : Site K → Fin 4 → ℂ} (hW : W 0 = 0) {ω : Site K → ℂ}
    (hAq : piExtend ℂ A (planeWaveField q c) = bondField W + bondGradient ℂ ω) :
    star c ⬝ᵥ (planeWaveSymbol F q *ᵥ c) =
      ((K' : ℂ) ^ 4)⁻¹ * symbolForm (fun θ ↦ planeWaveSymbol f θ) W := by
  have hfg : ContDiffAt ℝ 2 (f ∘ g) 0 := (hg0 ▸ hf.contDiffAt).comp 0 hg
  rw [planeWaveSymbol_congr hF, planeWaveSymbol_comp_planeWaveAverage hfg,
    star_dotProduct_planeWaveSymbol_mulVec,
    polarisationForm_comp_of_fderiv_eq_piExtend hsimple hf.contDiffAt hg hg0 hf.comp_adField hA,
    hAq, hf.polarisationForm_bondField_add_bondGradient hW]

end IsLevelFunction

end CoreLean.WilsonLoop
