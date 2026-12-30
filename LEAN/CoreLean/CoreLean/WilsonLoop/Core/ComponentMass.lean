module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.ComponentForm
public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.RelicBox
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# The factor of a component

Core (`BALABAN_CORE.tex`), `def:component-factor`: the factor `𝔗_j(Z)` is the least `T` for which the density `I_j(Z) e^{-a_Z + Ĉ_Z}`, with the suprema `Ĉ` of the relic terms of the relic regions in `Z`, has a
measurable majorant `H` with `∫ q(w) H dτ⁰_Z ≤ T ∫ q dw` for every nonnegative measurable `q`. That one majorant has this property with `T = 𝔗_j(Z)`, and the factor with a weight, are in `Core/ComponentMassBound.lean`.

* `CoreTerm.relicSup`: the number `e^{Ĉ}` of a relic region at given fields of the component. The supremum is over the real arguments of the relic term at the rotation `1`, over the arguments on the families of the
  constructions which contain a real argument, and over the fields of the term outside the component.
* `DensityTerm.ComponentForm.replace`: the field of the term with other fields in one component.
* `CoreTerm.ComponentForm.massDensity`: the function under the integral.
* `CoreTerm.ComponentForm.componentMass`: the number `𝔗_j(Z)`.

## The exceptional case

If `Z` is a relic region of the scale `j`, then `w` is the field `V_j` on the bonds of `Z` with no end in the box, and the inequality for every `q` says that the image of `H τ⁰_Z` under `w` is at most `T dw`. This needs no
splitting of the fields. If there are no such bonds, `q` is a number, and `T` bounds the integral. The majorant is measurable in the fields of the component and those outside it together, so that the bounds of several
components can be integrated one after the other.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- **The sites within half a cube of `𝗋_n` of a component `X`**: the part of `X^{∼1}` near which the density `w_X` reads the field `V_n` (`CubeSystem.bondsNear`). The tests of the
cubes in it read no field of another component. -/
def Label.testNbhd (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  univ.filter fun x => ∃ y ∈ (C.pi n ℓ.ord_le).unionSites X, 2 * Blocks.dinf x y ≤ (C.r n ℓ.ord_le).side

theorem Label.mem_testNbhd {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size} :
    x ∈ ℓ.testNbhd X ↔ ∃ y ∈ (C.pi n ℓ.ord_le).unionSites X, 2 * Blocks.dinf x y ≤ (C.r n ℓ.ord_le).side := by
  rw [testNbhd, mem_filter, and_iff_right (mem_univ x)]

namespace DensityTerm.ComponentForm

variable [CompactSpace G.carrier] {t : DensityTerm C G n} (f : t.ComponentForm)

/-- The field of the term with the fields `ψ` in the component `X`, and those of `x` elsewhere. -/
def replace (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) : t.Field :=
  f.split.symm ((f.split x).1, Function.update (f.split x).2 X ψ)

@[simp]
theorem split_replace (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) : f.split (f.replace X x ψ) = ((f.split x).1, Function.update (f.split x).2 X ψ) :=
  f.split.apply_symm_apply _

@[simp]
theorem replace_self (X : t.label.largeComponents) (x : t.Field) : f.replace X x ((f.split x).2 X) = x := by
  rw [replace, Function.update_eq_self]
  exact f.split.symm_apply_apply x

theorem measurable_replace (X : t.label.largeComponents) (x : t.Field) : Measurable (f.replace X x) :=
  f.split.symm.measurable.comp (measurable_const.prodMk (measurable_update _))

end DensityTerm.ComponentForm

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G) (Sp : DensitySpaces N C)

/-- **The arguments at which the constructions read a relic term** (Core, `def:component-factor`), at the rotation `1`, for the fluctuation fields `F` and the pending variables `p`: the real arguments of its domain, and the
arguments on a holomorphic family of the class of the relic terms in its domain which contains a real argument. -/
def relicArguments (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics) (F : ScaleForms N C.size) (p : t.Pending) :
    Set (PairOn N ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube}) × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin r.1 → Form1 N C.size)) :=
  let B := (t.relicTerm r hr).term
  let X := {(t.relicTerm r hr).cube}
  {q | q ∈ B.domain X F p ∧ q.2.1 = 1 ∧ (BoundaryFamily.IsRealArg G q.1 F q.2.1 q.2.2 ∨
    ∃ φ ∈ Sp.relicFamiliesIn r.1 t.label.support (B.support X), φ.IsHolomorphic (B.tripleEmbedding X) ∧ Set.MapsTo φ.toFun φ.domain (B.domain X F p) ∧
      (∃ s ∈ φ.domain, φ.toFun s = q) ∧ ∃ s ∈ φ.domain, (φ.toFun s).2.1 = 1 ∧ BoundaryFamily.IsRealArg G (φ.toFun s).1 F (φ.toFun s).2.1 (φ.toFun s).2.2)}

variable {t} (f : t.ComponentForm)

/-- **The number `e^{Ĉ}`** of the relic region `r` at the fields `ψ` of the component `X` (Core, `def:component-factor`): the supremum of `e^{Re 𝖢}` over the arguments at which the constructions read the relic term, and over
the fields of the history set which equal `ψ` in `X`. -/
def relicSup (X : t.label.largeComponents) (r : t.label.relics) (ψ : f.Φ X) : ℝ≥0∞ :=
  ⨆ x ∈ t.history, ⨆ (_ : (f.split x).2 X = ψ), ⨆ q ∈ t.relicArguments Sp r.1 r.2 (t.fluct x) (t.pending x),
    ENNReal.ofReal (Real.exp ((t.relicTerm r.1 r.2).term {(t.relicTerm r.1 r.2).cube} q.1 (t.fluct x) (t.pending x) q.2.1 q.2.2).re)

/-- The relic regions in the component `X`. -/
def relicsIn (t : CoreTerm C G n) (X : Finset (C.pi n t.label.ord_le).Idx) : Finset t.label.relics :=
  univ.filter fun r => r.1.2 ⊆ (C.pi n t.label.ord_le).unionSites X

/-- **The bonds of `X` on which `V_n` is Haar distributed as a field of `X`** (Core, `def:component-factor`, the exceptional case): the bonds of the layer `n` in a relic region of the scale `n`, with no end in its box.
The box is that of the label from which the operation formed the region (`Label.Formation.relicBox`); in the label of the term itself the box `Label.treatedBox` of `X` is empty. -/
def freeBonds (t : CoreTerm C G n) (P : ROperationParams) (X : Finset (C.pi n t.label.ord_le).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  (t.label.componentBonds X ∩ t.label.toDomainSeq.layerBonds n t.label.ord_le) \ C.bondsMeeting n t.label.ord_le (t.formation.relicBox (fun _ ↦ P) X)

/-- **The function under the integral `𝔗_n(X)`** (Core, `def:component-factor`), at the fields `ψ` of `X` and the fields of `x` elsewhere: `e^{-a_X} w_X e^{∑ Ĉ}`, where the factors of the test function
`χ_n(Ω_n)` of the term do not vanish on the cubes of `𝗌_n` within half a cube of `𝗋_n` of `X`, where `w_X` reads `V_n` (`Label.testNbhd`; without the cubes of the sets `Y^{∼-6}` of the relic regions of the scale `n`, `Label.densityTestRegion`). The number `a_X` is formed with the coupling function of the term and the constant `2a_⋆ = a`. -/
def massDensity (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) (x : t.Field) (ψ : f.Φ X) : ℝ≥0∞ :=
  let y := f.replace X x ψ
  if c.historyTests.regionTest n t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd X) (t.toBlock y) = 0 then 0 else
    EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent X c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data y)))) * f.weight X (t.toBlock y) ψ * ∏ r ∈ t.relicsIn X, t.relicSup Sp f X r ψ

/-- **The factor `𝔗_n(X)` of a component** (Core, `def:component-factor`). -/
def componentMass (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) : ℝ≥0∞ :=
  sInf {M | ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧ (∀ x ψ, t.massDensity c Sp f heM₁ a g X x ψ ≤ F x ψ) ∧
    ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q →
      ∫⁻ ψ, q (GField.restrict (t.freeBonds P X) (t.toBlock (f.replace X x ψ))) * F x ψ ∂f.τ X ≤ M * ∫⁻ v, q v ∂Measure.pi fun _ => haar G}

end CoreTerm

end CoreLean.WilsonLoop

end
