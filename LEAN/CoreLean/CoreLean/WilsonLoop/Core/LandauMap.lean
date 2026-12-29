module

public import CoreLean.WilsonLoop.Core.BilinearBlochSymbolApply
public import CoreLean.WilsonLoop.Core.CurrentBondLocal
public import CoreLean.WilsonLoop.Core.LandauConstraintBondLocal
public import CoreLean.WilsonLoop.Core.LandauCriticalityVertices
public import CoreLean.WilsonLoop.Core.LandauGaugeOne
public import CoreLean.WilsonLoop.Core.LandauSystemTranslation
public import CoreLean.WilsonLoop.Core.TowerChartAffine
public import CoreLean.WilsonLoop.Core.IsScalingIntCast
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiMap

/-!
# The Landau system as one analytic map of the fine fields

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols"); Core `thm:background-field`(ii),
`def:landau-gauge`, `def:minimal`(i), `eq:constraint-field`.  The configuration
`U(B) = e^{iΦ(B)}` in the Landau gauge of the top level of the chain is a Landau critical field of
the data `e^{iℓB}`: its logarithmic coordinates `X = Φ(B)` solve three equations,

* the constraint `F₁(X) = L^{n+1}B` (`chainConstraintMap`), with `DF₁(0) = E₁ = Q_{n+1}(1)`;
* the criticality `F₂(X) = Π(X)J(X) = 0` (`chainCriticalityMap`), with `DF₂(0) = E₂ = Π𝐇(1)`;
* the Landau gauge `E₃X = 0` (`chainLandauGaugeOne`), linear.

Combined by the transposes of their linearisations, they form the **Landau map**
`F(X) = E₁ᵀF₁(X) + E₂ᵀF₂(X) + E₃ᵀE₃X` (`chainLandauMap`).  It is not an object of the sources:
it is a device for the implicit differentiation of `Φ`, one equation `F ∘ Φ = Ψ` with an
invertible linearisation in place of three.  It is real analytic at `0`
(`analyticAt_chainLandauMap`), its derivative at `0` is the Gram operator
`A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` of the Landau system at `U = 1` (`hasFDerivAt_chainLandauMap`), and
along the lift `Φ` it is linear, `F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`
(`eventually_chainLandauMap_formCast_landauLift`).  So `Φ` solves `F ∘ Φ = Ψ` with `Ψ` linear, the
form in which the symbol of the coefficient of second order of `Φ` is read off the fibre of `A` at
the momentum `0` (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap`,
`eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap`).  The remaining input is the
bilinear symbol of `D²F(0)` at the Bloch waves (`exists_hasBlochSymbol₂Along_chainLandauMap`).
`D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)` (`complexFDeriv₂_chainLandauMap`), where `D²F₁(0)` and
`D²F₂(0)` commute with the translations of the top lattice, `F₁` and `F₂` being equivariant
(`isEquivariantNear_chainConstraintMap`, `isEquivariantNear_chainCriticalityMap`), so that the
transposes act through their fibres at the trivial character; what is left are the bilinear
symbols of `D²F₁(0)` and `D²F₂(0)` (`exists_hasBlochSymbol₂Along_chainConstraintMap`,
`exists_hasBlochSymbol₂Along_chainCriticalityMap`).  `F₁` is bond-local.  `F₂(X) = Π(X)J(X)` is
the product of the projection `Π(X)`, whose vertices have fibre symbols
(`exists_hasBlochVertexFibresAlong_starProjection_ker_chainAverageAt`), and of the bond-local
current `J`, `J(0) = 0`: its symbol is given by the rule for such products
(`HasBlochSymbol₂On.clm_apply`).

## Main definitions

* `ZeroCouplingSetting.chainLandauMap P n m`: the Landau map `F`, valued in the `ℓ²` fields.
* `ZeroCouplingSetting.chainLandauGaugeTerm P n m`: its Landau gauge term `X ↦ E₃ᵀE₃X`.

## Main statements

* `ZeroCouplingSetting.eventually_chainLandauGaugeOne_formCast_landauLift`: `E₃Φ(B) = 0` near `0`.
* `ZeroCouplingSetting.analyticAt_chainLandauMap`, `ZeroCouplingSetting.contDiffAt_chainLandauMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainLandauMap`: `F` is analytic at `0` with `DF(0) = A`.
* `ZeroCouplingSetting.extendHom_fderiv_chainLandauMap`,
  `ZeroCouplingSetting.eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap`: `DF(0)~ = Ã`,
  whose fibre at the trivial character is the symbol of `A` at `0`.
* `ZeroCouplingSetting.eventually_chainLandauMap_formCast_landauLift`: `F(Φ(B)) = L^{n+1}E₁ᵀB`.
* `ZeroCouplingSetting.chainLandauMap_eq`: `F = E₁ᵀ ∘ F₁ + E₂ᵀ ∘ F₂ + E₃ᵀE₃`, by continuous linear
  maps (`chainLandauGaugeTerm`).
* `ZeroCouplingSetting.complexFDeriv₂_chainLandauMap`: `D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)`.
* `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_chainConstraintMap`,
  `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_chainCriticalityMap`: `D²F₁(0)` and `D²F₂(0)`
  have bilinear symbols at the Bloch waves.
* `ZeroCouplingSetting.exists_hasBlochSymbol₂Along_chainLandauMap`: so does `D²F(0)`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols`.
* Core `thm:background-field`(ii), `def:landau-gauge`, `def:minimal`(i), `eq:constraint-field`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- The plain `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "fieldForm " D:max =>
  RealForm.pi fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace

/-- The `ℓ²` `𝔤`-valued fields on `D`, as a real form of the complex fields. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-! ### The Landau gauge along the lift -/

/-- **`E₃Φ(B) = 0` near `0`** (Core `def:landau-gauge`, `thm:background-field`(ii)): in the regime,
on every torus of the chain, near `0` the lift `Φ(B) = a₀A` is `a₀` times a Landau critical field
`A` (`eventually_exists_landauCriticalField_chainFineForm`), in the Landau gauge of `1`, a linear
condition (`RetainedGauge.InLandauGauge.smul`); such fields have `E₃X = 0`
(`chainLandauGaugeOne_eq_zero_of_inLandauGauge`). -/
theorem eventually_chainLandauGaugeOne_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainLandauGaugeOne n m
        (WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B))) = 0 := by
  filter_upwards [eventually_exists_landauCriticalField_chainFineForm] with P hA n m
  filter_upwards [hA n m] with B ⟨A, hc, hF⟩
  refine P.chainLandauGaugeOne_eq_zero_of_inLandauGauge ?_
  have h := hc.inLandauGauge.smul (PairConcrete.aC (P.chainTorus n m).toSeqDom)
  rw [← hF, chainFineForm_eq_cast] at h
  exact h

/-! ### The Landau map -/

/-- **The Landau map** `F(X) = E₁ᵀF₁(X) + E₂ᵀF₂(X) + E₃ᵀE₃X` (Supplement `S-lem:top-taylor` (i);
Core `thm:background-field`(ii)): the constraint map `F₁` (`chainConstraintMap`), the criticality
map `F₂` (`chainCriticalityMap`) and the Landau gauge `E₃` (`chainLandauGaugeOne`), combined by the
transposes of their linearisations at `0`, `E₁ = Q_{n+1}(1)` (`chainAverageOne`) and
`E₂ = Π𝐇(1)` (`chainCriticalityOne`).

The map is not in the sources: it is a device of this formalisation for the implicit
differentiation of the lift `Φ`.  What is proved of it is that the three equations of the Landau
system give `F ∘ Φ = Ψ` with `Ψ` linear (`eventually_chainLandauMap_formCast_landauLift`); the
converse is not needed.  `DF(0)` is the Gram operator (`hasFDerivAt_chainLandauMap`), invertible,
so that `F` is a local equivalence at `0` and the Taylor coefficients of `Φ` are those of
`F⁻¹ ∘ Ψ`. -/
def chainLandauMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  (P.chainAverageOne n m).adjoint (P.chainConstraintMap n m X) +
    (P.chainCriticalityOne n m).adjoint (P.chainCriticalityMap n m X) +
      (P.chainLandauGaugeOne n m).adjoint (P.chainLandauGaugeOne n m (WithLp.toLp 2 X))

/-- **The Landau gauge term `X ↦ E₃ᵀE₃X` of `F`**, on the plain fields of the fine lattice, as a
continuous linear map. -/
def chainLandauGaugeTerm (n m : ℕ) :
    (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.toContinuousLinearMap ((P.chainLandauGaugeOne n m).adjoint ∘ₗ
    P.chainLandauGaugeOne n m ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)

@[simp]
theorem chainLandauGaugeTerm_apply {n m : ℕ}
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    P.chainLandauGaugeTerm n m X =
      (P.chainLandauGaugeOne n m).adjoint (P.chainLandauGaugeOne n m (WithLp.toLp 2 X)) :=
  rfl

open _root_.LinearMap (toContinuousLinearMap) in
/-- **`F = E₁ᵀ ∘ F₁ + E₂ᵀ ∘ F₂ + E₃ᵀE₃`**, the transposes and the Landau gauge term as continuous
linear maps (`chainLandauGaugeTerm`). -/
theorem chainLandauMap_eq (n m : ℕ) :
    P.chainLandauMap n m = fun X ↦
      toContinuousLinearMap (P.chainAverageOne n m).adjoint (P.chainConstraintMap n m X) +
        toContinuousLinearMap (P.chainCriticalityOne n m).adjoint (P.chainCriticalityMap n m X) +
          P.chainLandauGaugeTerm n m X :=
  rfl

/-- **`F` is real analytic at `0`** (`analyticAt_chainConstraintMap`,
`analyticAt_chainCriticalityMap`; the other factors are linear). -/
theorem analyticAt_chainLandauMap (n m : ℕ) : AnalyticAt ℝ (P.chainLandauMap n m) 0 := by
  rw [chainLandauMap_eq]
  exact ((((LinearMap.toContinuousLinearMap _).analyticAt _).comp
    (P.analyticAt_chainConstraintMap n m)).add
    (((LinearMap.toContinuousLinearMap _).analyticAt _).comp
      (P.analyticAt_chainCriticalityMap n m))).add ((P.chainLandauGaugeTerm n m).analyticAt 0)

/-- `F` is of class `C²` at `0`, as `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq` asks. -/
theorem contDiffAt_chainLandauMap (n m : ℕ) : ContDiffAt ℝ 2 (P.chainLandauMap n m) 0 :=
  (P.analyticAt_chainLandauMap n m).contDiffAt

/-- **`DF(0) = A`, the Gram operator of the Landau system at `U = 1`** (`chainLandauGramOne`):
`DF₁(0) = E₁` (`hasFDerivAt_chainConstraintMap`), `DF₂(0) = E₂`
(`hasFDerivAt_chainCriticalityMap`), so that `DF(0) = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`, read on the plain
fields of the fine lattice. -/
theorem hasFDerivAt_chainLandauMap (n m : ℕ) :
    HasFDerivAt (P.chainLandauMap n m)
      (LinearMap.toContinuousLinearMap (P.chainLandauGramOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 :=
  ((((LinearMap.toContinuousLinearMap (P.chainAverageOne n m).adjoint).hasFDerivAt.comp 0
    (P.hasFDerivAt_chainConstraintMap n m)).add
    ((LinearMap.toContinuousLinearMap (P.chainCriticalityOne n m).adjoint).hasFDerivAt.comp 0
      (P.hasFDerivAt_chainCriticalityMap n m))).add
    (P.chainLandauGaugeTerm n m).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- **`DF(0)~ = Ã`**: the complex extension of the derivative of `F` at `0` is that of the Gram
operator (`hasFDerivAt_chainLandauMap`), the plain and the `ℓ²` fields extending alike
(`RealForm.piLp_extendHom`). -/
theorem extendHom_fderiv_chainLandauMap (n m : ℕ) :
    (fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fderiv ℝ (P.chainLandauMap n m) 0 : _ →ₗ[ℝ] _) =
      P.complexChainLandauGramOne n m := by
  rw [(P.hasFDerivAt_chainLandauMap n m).fderiv, LinearMap.coe_toContinuousLinearMap,
    ← RealForm.piLp_extendHom, RealForm.extendHom_self]

/-- **The fibre of `DF(0)~` at the trivial character is the symbol of the Gram operator at `0`**
(`extendHom_fderiv_chainLandauMap`, `HasFibreSymbol.eventually_blochFibre_zero`): for a fibre
symbol `s` of `Ã`, as `exists_hasFibreSymbol_chainLandauGramOne` gives. -/
theorem eventually_blochFibre_zero_extendHom_fderiv_chainLandauMap {n : ℕ}
    {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ)}
    (hs : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (fun m ↦ P.complexChainLandauGramOne n m)
      s) :
    ∀ᶠ m in atTop, blochFibre (P.towerBondChart n m 0 (Nat.zero_le _))
      (P.towerBondChart n m 0 (Nat.zero_le _)) (planeWave 0)
      ((fieldForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fderiv ℝ (P.chainLandauMap n m) 0 : _ →ₗ[ℝ] _)) = s 0 := by
  filter_upwards [hs.eventually_blochFibre_zero] with m hm
  rw [extendHom_fderiv_chainLandauMap, hm]

/-- **`F(Φ(B)) = L^{n+1}E₁ᵀB` near `0`** (Core `thm:background-field`(ii); Supplement
`S-lem:level-lift`(ii)): in the regime, on every torus of the chain, near `0` the lift `Φ(B)` solves
the constraint `F₁(Φ(B)) = L^{n+1}B` (`eventually_chainConstraintMap_formCast_landauLift`), the
criticality `F₂(Φ(B)) = 0` (`eventually_chainCriticalityMap_formCast_landauLift`) and the Landau
gauge `E₃Φ(B) = 0` (`eventually_chainLandauGaugeOne_formCast_landauLift`): `F ∘ Φ` is linear. -/
theorem eventually_chainLandauMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainLandauMap n m (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) =
        ((L : ℝ) ^ (n + 1)) • (P.chainAverageOne n m).adjoint (P.topFieldCast n m B) := by
  filter_upwards [eventually_chainConstraintMap_formCast_landauLift,
    eventually_chainCriticalityMap_formCast_landauLift,
    eventually_chainLandauGaugeOne_formCast_landauLift] with P h₁ h₂ h₃ n m
  filter_upwards [h₁ n m, h₂ n m, h₃ n m] with B hB₁ hB₂ hB₃
  rw [chainLandauMap, hB₁, hB₂, hB₃, map_zero, map_zero, add_zero, add_zero, map_smul]

/-! ### The bilinear symbol of the second derivative -/

open _root_.LinearMap (toContinuousLinearMap) in
/-- **`D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)`** on the complex fields (Supplement `S-lem:top-taylor`
(i)): the Landau gauge `E₃ᵀE₃` is linear and has no second derivative, and the transposes act
through their complex extensions (`complexFDeriv₂_add`, `complexFDeriv₂_clm_comp`,
`complexFDeriv₂_continuousLinearMap`). -/
theorem complexFDeriv₂_chainLandauMap (n m : ℕ) :
    complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainLandauMap n m) =
      (complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.chainConstraintMap n m)).compr₂
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainAverageOne n m).adjoint) +
        (complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCriticalityMap n m)).compr₂
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCriticalityOne n m).adjoint) := by
  have h₁ := (P.analyticAt_chainConstraintMap n m).contDiffAt (n := 2)
  have h₂ := (P.analyticAt_chainCriticalityMap n m).contDiffAt (n := 2)
  have h₁' : ContDiffAt ℝ 2 (fun X ↦ toContinuousLinearMap (P.chainAverageOne n m).adjoint
      (P.chainConstraintMap n m X)) 0 := (toContinuousLinearMap _).contDiff.contDiffAt.comp _ h₁
  have h₂' : ContDiffAt ℝ 2 (fun X ↦ toContinuousLinearMap (P.chainCriticalityOne n m).adjoint
      (P.chainCriticalityMap n m X)) 0 := (toContinuousLinearMap _).contDiff.contDiffAt.comp _ h₂
  rw [chainLandauMap_eq,
    complexFDeriv₂_add _ _ (h₁'.add h₂') (P.chainLandauGaugeTerm n m).contDiff.contDiffAt,
    complexFDeriv₂_continuousLinearMap, add_zero, complexFDeriv₂_add _ _ h₁' h₂',
    complexFDeriv₂_clm_comp _ _ (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) _ h₁,
    complexFDeriv₂_clm_comp _ _ (cellForm (Fin 4 × Site (P.levelSize n m 0))) _ h₂]
  rfl

attribute [local instance] AddAction.prodSnd in
/-- **The second derivative of the constraint map has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): for every step `n + 1`, there is
`f₁(p)`, bilinear from the values on a cell of the fine lattice to those on a cell of the top
lattice, such that on the tori of the chain the values on the cells of `D²F₁(0)~[ψ_{-q}u, ψ_q u']`
have the symbol `f₁(p)[u, u']` (`HasBlochSymbol₂Along`).

`F₁` is a bond-local map of the fine lattice decimated to the top lattice, with one stencil for
all the tori (`exists_isStencilOf_chainConstraintMap`: at `1` the relative average at a
bond of the top layer is `a_c⁻¹` times the `(n + 1)`-fold composite of the relative averages of one
step); the charts of the tower are affine over the charts of the bonds of the levels
(`towerBondChart_isAffineIntOver`), and the second derivatives of maps with one regular stencil
have its bilinear symbol (`exists_hasBlochFibreSymbol₂Along_of_isStencilOf`, from the
values of the second derivatives at the Bloch waves on the large tori,
`eventually_blochRestrict_complexFDeriv₂_eq_bondMapSymbol₂`). -/
theorem exists_hasBlochSymbol₂Along_chainConstraintMap (n : ℕ) :
    ∃ f₁ : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ),
      HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.chainConstraintMap n m)) f₁ := by
  obtain ⟨σ, hσ, hF⟩ := P.exists_isStencilOf_chainConstraintMap n
  obtain ⟨f₁, hf₁⟩ := P.exists_hasBlochFibreSymbol₂Along_of_isStencilOf n (n + 1) le_rfl
    (hσ.of_le le_top) hF
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  exact ⟨f₁, hf₁.hasBlochSymbol₂Along⟩

open scoped LinearMap.ModuleTopology in
/-- **The second derivative of the criticality map has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): for every step `n + 1`, there is
`f₂(p)`, bilinear on the values on a cell of the fine lattice, such that on the tori of the chain
the values on the cells of `D²F₂(0)~[ψ_{-q}u, ψ_q u']` have the symbol `f₂(p)[u, u']`
(`HasBlochSymbol₂Along`).

`F₂(X) = Π(X)J(X)` is the product of the projection `Π(X)` onto the kernel of the average of the
tower and of the current `J`, `J(0) = 0`, so the rule for products applies
(`HasBlochSymbol₂On.clm_apply`), with

* the fibre at the trivial character of `Π(0) = 1 - Qᵀ(QQᵀ)⁻¹Q`
  (`exists_hasFibreSymbol_chainAverageKerProjOne`);
* the fibre symbols of the vertices of `Π(X)`, read at the plane wave of `q` for the Bloch wave of
  `-q` (`exists_hasBlochVertexFibresAlong_starProjection_ker_chainAverageAt`);
* the symbol of `DJ(0) = 𝐇(1)` (`exists_hasLimitKernel_levelHessian_one`) and the bilinear symbol of
  `D²J(0)`, the current being bond-local (`exists_hasBlochFibreSymbol₂Along_chainCurrentAt`). -/
theorem exists_hasBlochSymbol₂Along_chainCriticalityMap (n : ℕ) :
    ∃ f₂ : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
      HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCriticalityMap n m)) f₂ := by
  obtain ⟨j₂, hj₂⟩ := P.exists_hasBlochFibreSymbol₂Along_chainCurrentAt n
  obtain ⟨e, he, -⟩ := P.exists_hasFibreSymbol_chainAverageKerProjOne n
  obtain ⟨_, g₁', _, _, hg⟩ :=
    P.exists_hasBlochVertexFibresAlong_starProjection_ker_chainAverageAt n
  obtain ⟨S, κ, hS, hH⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hh := hH.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  simp only [← RealForm.extendHom_self] at hh
  have hj₁ := hh.isTorusSymbolAlong_external
    (fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ)
    (continuous_kernelSymbol S κ).continuousOn
  refine ⟨_, HasBlochSymbol₂On.clm_apply (a₀ := e 0) (t := fun p ↦ g₁' p p)
    (A := fun m X ↦ (LinearMap.ker (P.chainAverageAt n m X)).starProjection)
    (J := fun m ↦ P.chainCurrentAt n m) (ζ := fun m ↦ P.towerFieldRep n m 0)
    (ρ := fun m ↦ P.levelBondRep n m (.id _) 0)
    (ev := fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (c := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ RealForm.isComplexification_translation _ _ _)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0)
    (.of_forall fun m ↦ (P.analyticAt_starProjection_ker_chainAverageAt n m).contDiffAt)
    (.of_forall fun m ↦ (P.analyticAt_chainCurrentAt n m).contDiffAt)
    (.of_forall fun m ↦ P.chainCurrentAt_zero n m)
    (.of_forall fun m ↦ P.isEquivariantNear_chainCurrentAt 0) ?_
    (fun u ↦ IsTorusFibreSymbolAlong.isTorusSymbolAlong_diag (hg.vertex' u))
    (hj₁.congr (fun m _ q ↦ ?_) fun _ _ ↦ rfl) hj₂.hasBlochSymbol₂Along⟩
  · simpa only [starProjection_ker_chainAverageAt_zero] using he.eventually_blochFibre_zero
  · rw [(P.hasFDerivAt_chainCurrentAt n m).fderiv, LinearMap.coe_toContinuousLinearMap,
      ← RealForm.piLp_extendHom]

/-- **The second derivative of the Landau map has a bilinear symbol at the Bloch waves**
(Supplement `S-sec:symbols`, "Symbols"; `S-lem:top-taylor` (i)): for every step `n + 1`, there is
`f(p)`, bilinear on the values on a cell of the fine lattice, such that on the tori of the chain
the values on the cells of `D²F(0)~[ψ_{-q}u, ψ_q u']` at the Bloch waves of `-q` and `q` with the
values `u`, `u'` have the symbol `f(p)[u, u']` (`HasBlochSymbol₂Along`).

`D²F(0) = E₁ᵀD²F₁(0) + E₂ᵀD²F₂(0)` (`complexFDeriv₂_chainLandauMap`), where `D²F₁(0)` and
`D²F₂(0)` have bilinear symbols `f₁`, `f₂` (`exists_hasBlochSymbol₂Along_chainConstraintMap`,
`exists_hasBlochSymbol₂Along_chainCriticalityMap`) and commute with the translations of the top
lattice, `F₁` and `F₂` being equivariant (`isEquivariantNear_chainConstraintMap`,
`isEquivariantNear_chainCriticalityMap`, `isIntertwiningMap_complexFDeriv₂`).  So the transposes
act through their fibres at the trivial character (`HasBlochSymbol₂On.compr₂`), the adjoints
`q(0)^*`, `e₂(0)^*` of the symbols of `E₁` and `E₂` (`HasFibreSymbol.adjoint`), and
`f(p) = q(0)^* f₁(p) + e₂(0)^* f₂(p)`. -/
theorem exists_hasBlochSymbol₂Along_chainLandauMap (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
            (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
      HasBlochSymbol₂Along atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ complexFDeriv₂ (fieldForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainLandauMap n m)) f := by
  obtain ⟨f₁, hf₁⟩ := P.exists_hasBlochSymbol₂Along_chainConstraintMap n
  obtain ⟨f₂, hf₂⟩ := P.exists_hasBlochSymbol₂Along_chainCriticalityMap n
  obtain ⟨q, hq, -⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  obtain ⟨e₂, he₂, -⟩ := P.exists_hasFibreSymbol_chainCriticalityOne n
  have hE₁ (m : ℕ) := P.isIntertwiningMap_chainAverageOne (n := n) (m := m)
  have hE₂ (m : ℕ) := P.isIntertwiningMap_chainCriticalityOne (n := n) (m := m)
  have hq' := hq.adjoint _ _ (.of_forall fun m ↦ (hE₁ m).extendHom_translationL2 _ _)
  have he₂' := he₂.adjoint _ _ (.of_forall fun m ↦ (hE₂ m).extendHom_translationL2 _ _)
  have hz (m : ℕ) := RealForm.isComplexification_translation (Site ((P.chainScales n m).cellNum
    (n + 1))) (Fin 4 × Site (P.levelSize n m 0)) (LieSpace.realForm G.lieInput_of_compactSpace)
  have hB₁ := hf₁.compr₂ (.of_forall fun m ↦ isIntertwiningMap_complexFDeriv₂ (hz m)
    (P.isComplexification_levelBondRep n m (.id _) (n + 1))
    (P.isEquivariantNear_chainConstraintMap 0))
    hq'.eventually_blochFibre_zero
  have hB₂ := hf₂.compr₂ (.of_forall fun m ↦ isIntertwiningMap_complexFDeriv₂ (hz m)
    (P.isComplexification_levelBondRep n m (.id _) 0) (P.isEquivariantNear_chainCriticalityMap 0))
    he₂'.eventually_blochFibre_zero
  exact ⟨_, (hB₁.add hB₂).congr' (.of_forall fun m ↦ P.complexFDeriv₂_chainLandauMap n m)
    fun _ ↦ rfl⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
