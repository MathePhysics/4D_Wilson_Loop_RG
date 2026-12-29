module

public import CoreLean.WilsonLoop.Core.FibreSymbolGramInverse
public import CoreLean.WilsonLoop.Core.LevelAverageComposite
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol
public import CoreLean.WilsonLoop.Core.TowerGaugeAverageSymbol
public import CoreLean.WilsonLoop.Core.TowerGradientSymbol
public import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse

/-!
# The Landau system of the lift at `U = 1` and its symbols

Supplement `S-lem:top-taylor` (i): the coefficient of first order of the logarithm `Φ` of the
configuration in the Landau gauge is `a₀H_kB`, and `X = H_kB` is the only solution of three linear
equations at `U = 1` (Core `def:operators`, `prop:fixed-points`, `def:landau-gauge`):

* the constraint `L^{n+1} Q_{n+1}(1) X = B`, i.e. `Q̃_n(1) ⋯ Q̃_0(1) X = L^{n+1} B` for the steps
  of the tower, normalised by `L²` (`seqComp_levelStep`);
* the criticality: `⟨∂X, ∂δ⟩ = 0` for `Q_{n+1}(1)δ = 0`, i.e. `𝐇(1)X ∈ ran Q_{n+1}(1)ᵀ`, i.e.
  `Π 𝐇(1) X = 0` for the orthogonal projection `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` onto `ker Q_{n+1}(1)`;
* the Landau gauge `R(1)D^*(1)X = 0`, `R` the orthogonal projection onto `Δ(ker Q')` (Core
  `def:operators`(iii)), i.e. `ΔDᵀX ∈ ran Q'ᵀ`, i.e. `Π' Δ Dᵀ X = 0` for the orthogonal projection
  `Π' = 1 - P_{n+1}ᵀ P_{n+1}` onto `ker P_{n+1}`, `P_{n+1} = P̃_n ⋯ P̃_0` the coarse gauge average
  (`P_{n+1}P_{n+1}ᵀ = 1`, `seqComp_levelGaugeAverage_comp_adjoint`) and `Δ = DᵀD`.

On the tori of the chain these are the operators `E₁ = Q_{n+1}(1)` (`chainAverageOne`),
`E₂ = Π 𝐇(1)` (`chainCriticalityOne`) and `E₃ = Π' Δ Dᵀ` (`chainLandauGaugeOne`) of the `ℓ²`
fields of the tower, which commute with the translations of the top lattice.  Their complex
extensions have symbols along the chain, continuous and periodic: `q(p)`
(`exists_hasFibreSymbol_seqComp_chainLevelStep_one`), `(1 - q^*(qq^*)⁻¹q) h(p)`
(`criticalitySymbol`, `hasFibreSymbol_chainCriticalityOne`, after the symbol `1 - q^*(qq^*)⁻¹q` of
the projection `Π` onto `ker Q_{n+1}(1)`, `averageKerProjSymbol`,
`hasFibreSymbol_chainAverageKerProjOne`, `qq^*` being invertible as `q(p)` is onto) and
`(1 - g^*g) d^*d d^*` (`landauGaugeSymbol`, `hasFibreSymbol_chainLandauGaugeOne`), with `h`, `d`
the symbols of `𝐇(1)`, `D(1)`, and `g` that of `P_{n+1}(1)`
(`exists_hasFibreSymbol_chainGaugeAverageOne`; `P_j(1)` of every level `j ≤ n + 1`,
`exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one`).

The normal equations of the system, and the symbol of their Gram operator, are in
`Core/LandauSymbolsKernel.lean`.

## Main definitions

* `ZeroCouplingSetting.chainAverageOne`, `ZeroCouplingSetting.chainGaugeAverageOne`: the averages
  `Q_{n+1}(1)` of the `1`-forms and `P_{n+1}(1)` of the `0`-forms, from the fine lattice to the top.
* `ZeroCouplingSetting.chainCriticalityOne`: `E₂ = (1 - Qᵀ(QQᵀ)⁻¹Q) 𝐇(1)`.
* `ZeroCouplingSetting.chainLandauGaugeOne`: `E₃ = (1 - PᵀP) DᵀD Dᵀ`.
* `ZeroCouplingSetting.chainLandauGramOne`: `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`.
* `ZeroCouplingSetting.complexChainAverageOne`, … : the complex extensions of the operators.
* `averageKerProjSymbol`: the symbol `1 - q^*(qq^*)⁻¹q` of `Π = 1 - Qᵀ(QQᵀ)⁻¹Q`.
* `criticalitySymbol`, `ZeroCouplingSetting.landauGaugeSymbol`: the symbols
  `(1 - q^*(qq^*)⁻¹q) h` of `E₂` and `(1 - g^*g) d^*d d^*` of `E₃`.
* `ZeroCouplingSetting.topFieldCast`: the fields of the top lattice as fields of the level `n + 1`
  of the tower.

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_chainCriticalityOne`, … : the operators commute with the
  translations of the top lattice.
* `ZeroCouplingSetting.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one`,
  `ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeAverageOne`,
  `ZeroCouplingSetting.hasFibreSymbol_chainAverageKerProjOne`,
  `ZeroCouplingSetting.hasFibreSymbol_chainCriticalityOne`,
  `ZeroCouplingSetting.hasFibreSymbol_chainLandauGaugeOne`: their symbols
  (`exists_hasFibreSymbol_chainAverageKerProjOne`, `exists_hasFibreSymbol_chainCriticalityOne`,
  `exists_hasFibreSymbol_chainLandauGaugeOne`).
* `ZeroCouplingSetting.chainAverageOne_toLp_formCast`: `Q_{n+1}(1) = L^{2(n+1)} Q_{n+1}` on the
  fields of the fine lattice of the torus, and the kernels agree
  (`chainAverageOne_toLp_formCast_eq_zero_iff`).
* `ZeroCouplingSetting.chainAverageKerProjOne_eq_starProjection`: `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` is the
  orthogonal projection onto `ker Q_{n+1}(1)`.
* `ZeroCouplingSetting.chainCriticalityOne_eq_zero_iff`: `E₂X = 0` iff `𝐇(1)X ⊥ ker Q_{n+1}(1)`.
* `ZeroCouplingSetting.extendHom_topFieldCast`,
  `ZeroCouplingSetting.hasFibreSymbol_complexTopFieldCast`: the reading of the top fields is a
  transport, with the symbol `v ↦ v ∘ (d ↦ (d.1, ()))`;
  `isIntertwiningMap_translation_complexTopFieldCast`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols").
* Core `def:operators`, `prop:fixed-points`, `prop:linearising`, `def:landau-gauge`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section CriticalitySymbol

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The symbol `1 - q^*(qq^*)⁻¹q` of the projection `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` onto `ker Q_{n+1}(1)`**
(Supplement `S-sec:symbols`, "Symbols": "inverses, projections ... are taken fibrewise"), for a
symbol `q` of `Q_{n+1}(1)`: the projection taken fibrewise, `1 - P` with `P` the projection
onto the range of `q(p)^*` (`RealForm.rangeProj`), for the extended inner products of the cells
(`RealForm.adjoint`). -/
def averageKerProjSymbol {D D' : Type} [Fintype D] [Fintype D']
    (q : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (D → 𝔤ᶜ) :=
  LinearMap.id - (cellForm D').rangeProj (cellForm D) ((cellForm D).adjoint (cellForm D') (q p))

/-- **The symbol of the projection onto `ker Q_{n+1}(1)` is `1 - q^*(qq^*)⁻¹q`**
(`RealForm.adjoint_adjoint`). -/
theorem averageKerProjSymbol_eq {D D' : Type} [Fintype D] [Fintype D']
    (q : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)) (p : EuclideanSpace ℝ (Fin 4)) :
    averageKerProjSymbol q p = LinearMap.id - (cellForm D).adjoint (cellForm D') (q p) ∘ₗ
      Ring.inverse (q p ∘ₗ (cellForm D).adjoint (cellForm D') (q p)) ∘ₗ q p := by
  rw [averageKerProjSymbol, RealForm.rangeProj, RealForm.adjoint_adjoint]

/-- **The symbol `(1 - q^*(qq^*)⁻¹q) h` of the criticality operator `E₂ = Π 𝐇(1)`**, for symbols
`q` of `Q_{n+1}(1)` and `h` of `𝐇(1)`: the symbol of the projection `Π` onto `ker Q_{n+1}(1)`
(`averageKerProjSymbol`) after `h`. -/
def criticalitySymbol {D D' : Type} [Fintype D] [Fintype D']
    (q : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ))
    (h : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → 𝔤ᶜ)) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (D → 𝔤ᶜ) :=
  averageKerProjSymbol q p ∘ₗ h p

/-- **The criticality symbol is `(1 - q^*(qq^*)⁻¹q) h`** (`averageKerProjSymbol_eq`). -/
theorem criticalitySymbol_eq {D D' : Type} [Fintype D] [Fintype D']
    (q : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ))
    (h : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → 𝔤ᶜ)) (p : EuclideanSpace ℝ (Fin 4)) :
    criticalitySymbol q h p = (LinearMap.id - (cellForm D).adjoint (cellForm D') (q p) ∘ₗ
      Ring.inverse (q p ∘ₗ (cellForm D).adjoint (cellForm D') (q p)) ∘ₗ q p) ∘ₗ h p := by
  rw [criticalitySymbol, averageKerProjSymbol_eq]

end CriticalitySymbol

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LieSpace LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-! ### The operators -/

/-- **The average `Q_{n+1}(1)` of the `1`-forms from the fine lattice to the top lattice** (Core
`def:operators`(i), `eq:composite-linear-part`): the composite `Q̃_n(1) ⋯ Q̃_0(1)` of the steps of
the levels of the chain at `U = 1`. -/
abbrev chainAverageOne (n m : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  seqComp (P.chainLevelStep n m 1) (n + 1)

/-- **The coarse gauge average `P_{n+1}(1)` of the `0`-forms from the fine lattice to the top
lattice** (Supplement `S-eq:linear-setting`, `S-eq:covariance-of-average`; Core `eq:block-average`):
the composite `P̃_n(1) ⋯ P̃_0(1)` of the coarse gauge averages of the levels at `U = 1`. -/
abbrev chainGaugeAverageOne (n m : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (n + 1))) :=
  seqComp (P.chainLevelGaugeAverage n m 1) (n + 1)

/-- **The orthogonal projection `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` onto the kernel of `Q = Q_{n+1}(1)`**
(`Q` is onto, `surjective_seqComp_chainLevelStep_one`, so `QQᵀ` is invertible,
`isUnit_chainAverageOne_comp_adjoint`). -/
def chainAverageKerProjOne (n m : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  LinearMap.id - (P.chainAverageOne n m).adjoint ∘ₗ
    Ring.inverse (P.chainAverageOne n m ∘ₗ (P.chainAverageOne n m).adjoint) ∘ₗ
      P.chainAverageOne n m

/-- **The criticality operator `E₂ = Π 𝐇(1)`** (Core `prop:fixed-points`, Supplement
`S-lem:alias-summability`(i): the lift `H_kB` minimises `⟨∂A, ∂A⟩` under `Q_k A = B`): the
Hessian `𝐇(1)` followed by the orthogonal projection `Π` onto the kernel of `Q = Q_{n+1}(1)`
(`chainAverageKerProjOne`).  A field `X` is critical, `⟨∂X, ∂δ⟩ = ⟨𝐇(1)X, δ⟩ = 0` for every `δ`
with `Qδ = 0`, exactly when `E₂X = 0`. -/
def chainCriticalityOne (n m : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  P.chainAverageKerProjOne n m ∘ₗ
    levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0))

/-- **`Π' = 1 - PᵀP` for the coarse gauge average `P = P_{n+1}(1)`**: as `PPᵀ = 1`
(`seqComp_levelGaugeAverage_comp_adjoint`; `chainGaugeAverageOne_comp_adjoint`), it is the
orthogonal projection onto the kernel of `P` (`chainGaugeAverageKerProjOne_eq_starProjection`). -/
def chainGaugeAverageKerProjOne (n m : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :=
  LinearMap.id - (P.chainGaugeAverageOne n m).adjoint ∘ₗ P.chainGaugeAverageOne n m

/-- **The Laplacian `Δ = DᵀD` of the `0`-forms of the fine lattice at `U = 1`**, `D = D̄_0(1)` the
gradient (`chainLevelGaugeAction_one`). -/
def chainLaplacianOne (n m : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))) :=
  (P.chainLevelGaugeAction n m 1 0).adjoint ∘ₗ P.chainLevelGaugeAction n m 1 0

/-- **The operator of the linearised Landau gauge `E₃ = Π' Δ Dᵀ`** (Core `def:operators`(iii),
`def:landau-gauge`: `R(1)D^*(1)X = 0`, with `R` the orthogonal projection onto `Δ(ker Q')`): the
transpose `Dᵀ` of the gradient `D = D̄_0(1)` of the fine lattice, the Laplacian `Δ = DᵀD`
(`chainLaplacianOne`) and the orthogonal projection `Π'` onto the kernel of the coarse gauge
average `P = P_{n+1}(1)` (`chainGaugeAverageKerProjOne`).  A field `X` in the Landau gauge of
`1` has `E₃X = 0` (`chainLandauGaugeOne_eq_zero_of_inLandauGauge`): `DᵀX ⊥ Δ(ker P)` gives
`ΔDᵀX ⊥ ker P`. -/
def chainLandauGaugeOne (n m : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) :=
  (P.chainGaugeAverageKerProjOne n m ∘ₗ P.chainLaplacianOne n m) ∘ₗ
    (P.chainLevelGaugeAction n m 1 0).adjoint

/-- **The Gram operator of the Landau system at `U = 1`**, `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`
(`chainAverageOne`, `chainCriticalityOne`, `chainLandauGaugeOne`): the normal equations of the
three equations of the lift.  A field `X` with `E₁X = Y`, `E₂X = 0`, `E₃X = 0` solves
`AX = E₁ᵀY`. -/
def chainLandauGramOne (n m : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.chainAverageOne n m).adjoint ∘ₗ P.chainAverageOne n m +
    (P.chainCriticalityOne n m).adjoint ∘ₗ P.chainCriticalityOne n m +
      (P.chainLandauGaugeOne n m).adjoint ∘ₗ P.chainLandauGaugeOne n m

/-- **A field `X` solving the three equations solves the normal equations**:
`E₁X = Y`, `E₂X = 0`, `E₃X = 0` give `AX = E₁ᵀY`. -/
theorem chainLandauGramOne_apply {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    {Y : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1)))}
    (h₁ : P.chainAverageOne n m X = Y)
    (h₂ : P.chainCriticalityOne n m X = 0) (h₃ : P.chainLandauGaugeOne n m X = 0) :
    P.chainLandauGramOne n m X = (P.chainAverageOne n m).adjoint Y := by
  simp [chainLandauGramOne, h₁, h₂, h₃]

/-! ### The complex extensions -/

/-- The complex extension of `Q_{n+1}(1)` (`chainAverageOne`). -/
abbrev complexChainAverageOne (n m : ℕ) :
    (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.chainAverageOne n m)

/-- The complex extension of the criticality operator `E₂` (`chainCriticalityOne`). -/
abbrev complexChainCriticalityOne (n m : ℕ) :
    Module.End ℂ (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainCriticalityOne n m)

/-- The complex extension of the projection `Π` onto `ker Q_{n+1}(1)` (`chainAverageKerProjOne`). -/
abbrev complexChainAverageKerProjOne (n m : ℕ) :
    Module.End ℂ (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.chainAverageKerProjOne n m)

/-- The complex extension of the operator of the Landau gauge `E₃` (`chainLandauGaugeOne`). -/
abbrev complexChainLandauGaugeOne (n m : ℕ) :
    (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) →ₗ[ℂ] (Site (P.levelSize n m 0) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
    (cellForm (Site (P.levelSize n m 0))) (P.chainLandauGaugeOne n m)

/-- The complex extension of the Gram operator `A` (`chainLandauGramOne`). -/
abbrev complexChainLandauGramOne (n m : ℕ) :
    Module.End ℂ (Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend (P.chainLandauGramOne n m)

/-! ### The operators commute with the translations of the top lattice -/

section Translations

variable {n m : ℕ}

/-- **`Q_{n+1}(1)` commutes with the translations of the top lattice**
(`isIntertwiningMap_seqComp_chainLevelStep_one`). -/
theorem isIntertwiningMap_chainAverageOne :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) (n + 1)) (P.chainAverageOne n m) :=
  P.isIntertwiningMap_seqComp_chainLevelStep_one le_rfl

/-- **`P̃_j(1)` commutes with the translations of the top lattice**, `j ≤ n`
(`isIntertwiningMap_levelGaugeAverage`: `M^j(1) = 1` is invariant). -/
theorem isIntertwiningMap_chainLevelGaugeAverage_one {j : ℕ} (hj : j ≤ n) :
    (P.levelSiteRep n m (AddMonoidHom.id _) j).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) (j + 1)) (P.chainLevelGaugeAverage n m 1 j) := by
  simpa only [MonoidHom.comp_id] using
    isIntertwiningMap_levelGaugeAverage (fun j ↦ (P.towerTranslationHom n m j).comp
      (AddMonoidHom.id _)) (MonoidHom.id _)
      ((Nat.lt_succ_of_le hj).trans_le (P.succ_le_chainScales_k m (Fin.last n)))
      (fun g ↦ P.up_towerTranslationHom hj g)
      fun k ↦ P.translate_Mpow_towerTranslationHom _ _ (P.isTopTranslationInvariant_one n m _)
        (Nat.le_succ_of_le hj)

/-- **`P_j(1)` commutes with the translations of the top lattice**, `j ≤ n + 1`
(`isIntertwiningMap_chainLevelGaugeAverage_one`, `isIntertwiningMap_seqComp`). -/
theorem isIntertwiningMap_seqComp_chainLevelGaugeAverage_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelSiteRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) j) (seqComp (P.chainLevelGaugeAverage n m 1) j) :=
  isIntertwiningMap_seqComp (ρ := fun j ↦ P.levelSiteRep n m (AddMonoidHom.id _) j)
    fun _ hi ↦ P.isIntertwiningMap_chainLevelGaugeAverage_one (by omega)

/-- **`P_{n+1}(1)` commutes with the translations of the top lattice**
(`isIntertwiningMap_seqComp_chainLevelGaugeAverage_one`). -/
theorem isIntertwiningMap_chainGaugeAverageOne :
    (P.levelSiteRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) (n + 1)) (P.chainGaugeAverageOne n m) :=
  P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one le_rfl

/-- **`𝐇(1)` commutes with the translations of the top lattice**: it is `h(1)`
(`chainGaugeInvariantHessian_one_eq_levelHessian`,
`isIntertwiningMap_chainGaugeInvariantHessian_one`). -/
theorem isIntertwiningMap_levelHessian_one :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0))) := by
  rw [← P.chainGaugeInvariantHessian_one_eq_levelHessian n m]
  exact P.isIntertwiningMap_chainGaugeInvariantHessian_one (AddMonoidHom.id _)

/-- **`E₂ = Π 𝐇(1)` commutes with the translations of the top lattice**: so do `Q`, its transpose
(the translations are unitary) and the inverse of `QQᵀ`. -/
theorem isIntertwiningMap_chainCriticalityOne :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.chainCriticalityOne n m) := by
  have hQ := P.isIntertwiningMap_chainAverageOne (n := n) (m := m)
  have hQa := hQ.adjoint (P.isUnitary_levelBondRep _ _ _ _) (P.isUnitary_levelBondRep _ _ _ _)
  exact ((isIntertwiningMap_id _).sub (hQa.comp ((hQ.comp hQa).ringInverse.comp hQ))).comp
    P.isIntertwiningMap_levelHessian_one

/-- **`E₃ = Π' Δ Dᵀ` commutes with the translations of the top lattice**: so do `D = D̄_0(1)`
(`isIntertwiningMap_chainLevelGaugeAction_one`), `P_{n+1}(1)` and their transposes. -/
theorem isIntertwiningMap_chainLandauGaugeOne :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) 0) (P.chainLandauGaugeOne n m) := by
  have hD := P.isIntertwiningMap_chainLevelGaugeAction_one (n := n) (m := m) (AddMonoidHom.id _)
    (Nat.zero_le _)
  have hDa := hD.adjoint (P.isUnitary_levelSiteRep _ _ _ _) (P.isUnitary_levelBondRep _ _ _ _)
  have hP := P.isIntertwiningMap_chainGaugeAverageOne (n := n) (m := m)
  have hPa := hP.adjoint (P.isUnitary_levelSiteRep _ _ _ _) (P.isUnitary_levelSiteRep _ _ _ _)
  unfold chainLandauGaugeOne chainGaugeAverageKerProjOne chainLaplacianOne
  exact (((isIntertwiningMap_id _).sub (hPa.comp hP)).comp (hDa.comp hD)).comp hDa

end Translations

/-- **`Q_{n+1}(1) Q_{n+1}(1)ᵀ` is invertible**: `Q_{n+1}(1)` is onto
(`surjective_seqComp_chainLevelStep_one`), so its transpose is injective
(`LinearMap.orthogonal_range`) and so is `QQᵀ` (`LinearMap.ker_self_comp_adjoint`). -/
theorem isUnit_chainAverageOne_comp_adjoint (n m : ℕ) :
    IsUnit (P.chainAverageOne n m ∘ₗ (P.chainAverageOne n m).adjoint) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_self_comp_adjoint,
    ← LinearMap.orthogonal_range,
    LinearMap.range_eq_top.2 (P.surjective_seqComp_chainLevelStep_one m le_rfl),
    Submodule.top_orthogonal_eq_bot]

/-- **`Π = 1 - Qᵀ(QQᵀ)⁻¹Q` is the orthogonal projection onto `ker Q_{n+1}(1)`**
(`LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`,
`isUnit_chainAverageOne_comp_adjoint`). -/
theorem chainAverageKerProjOne_eq_starProjection (n m : ℕ) :
    P.chainAverageKerProjOne n m =
      ((LinearMap.ker (P.chainAverageOne n m)).starProjection : Module.End ℝ _) :=
  LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection _
    (P.isUnit_chainAverageOne_comp_adjoint n m)

/-- **`Q_{n+1}(1)` is `L^{2(n+1)}` times the average `Q_{n+1}` of the torus** (Core
`eq:composite-linear-part` at `U = 1`, `prop:momentum-space`(i)): on the `ℓ²` field of a form `A`
of the fine lattice of the torus, transported to the tower, the composite of the steps of the
chain at `U = 1` is `L^{2(n+1)}` times the field of `Q_{n+1}A = levelAverage (n + 1) A`, transported
to the level `n + 1` (`Scales.seqComp_levelStep_inBall_one_toLp`; the factor is that of the
normalisation of the steps by `L²`, `levelStep`). -/
theorem chainAverageOne_toLp_formCast (n m : ℕ)
    (A : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) :
    P.chainAverageOne n m (WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn A)) =
      (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) •
        WithLp.toLp 2 (formCast _ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
          ((P.chainScales n m).levelAverage _ (n + 1)
            ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)) A)) := by
  have h : P.chainLevelStep n m 1 = levelStep G.lieInput_of_compactSpace
      (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
      (Average.InBall P.r) Average.logU 1 := by
    change levelStep _ _ _ _ _ _ (P.towerConfig n m 1) = _
    rw [towerConfig, Config.cast_one]
  rw [chainAverageOne, h]
  exact (P.chainScales n m).seqComp_levelStep_inBall_one_toLp _ _ (P.le_chainScales_k m le_rfl) A

/-- **The kernel of `Q_{n+1}(1)` is that of the average `Q_{n+1}` of the torus**, transported
(`chainAverageOne_toLp_formCast`, `L ≠ 0`). -/
theorem chainAverageOne_toLp_formCast_eq_zero_iff {n m : ℕ}
    {A : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace} :
    P.chainAverageOne n m (WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn A)) = 0 ↔
      (P.chainScales n m).levelAverage _ (n + 1)
        ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)) A = 0 := by
  rw [chainAverageOne_toLp_formCast, smul_eq_zero, or_iff_right
    (Nat.cast_ne_zero.2 (pow_ne_zero _ (P.chainScales n m).L_pos.ne')), WithLp.toLp_eq_zero,
    LinearEquiv.map_eq_zero_iff]

/-- **The fields killed by `E₂ = Π 𝐇(1)` are those whose Hessian is orthogonal to
`ker Q_{n+1}(1)`**: `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` is the orthogonal projection onto `ker Q`
(`chainAverageKerProjOne_eq_starProjection`). -/
theorem chainCriticalityOne_eq_zero_iff {n m : ℕ}
    {X : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))} :
    P.chainCriticalityOne n m X = 0 ↔
      levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)) X ∈
        (LinearMap.ker (P.chainAverageOne n m))ᗮ := by
  rw [chainCriticalityOne, LinearMap.comp_apply, chainAverageKerProjOne_eq_starProjection,
    ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff]

/-! ### The symbols -/

/-- **The symbol of the projection `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` onto `ker Q_{n+1}(1)`** (Supplement
`S-sec:symbols`, "Symbols": "inverses, projections ... are taken fibrewise"): along the chain, for
symbols `q` of `Q_{n+1}(1)`, continuous, periodic and onto at every momentum, the complex extension
of `Π` has the symbol `1 - q(p)^*(q(p)q(p)^*)⁻¹q(p)` (`averageKerProjSymbol`), continuous, since
`q(p)q(p)^*` is invertible at every `p`, and periodic. -/
theorem hasFibreSymbol_chainAverageKerProjOne (n : ℕ)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl) (fun m ↦ P.complexChainAverageOne n m) q)
    (hc : Continuous q) (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
      q (p + ℓ) = q p) (hsurj : ∀ p, Function.Surjective (q p)) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainAverageKerProjOne n m)
        (averageKerProjSymbol q) ∧
      Continuous (averageKerProjSymbol q) ∧
      ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
        averageKerProjSymbol q (p + ℓ) = averageKerProjSymbol q p := by
  simp only [funext (averageKerProjSymbol_eq q)]
  -- the complex extensions commute with the translations
  have hQi (m : ℕ) :=
    (P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  have hQai (m : ℕ) :=
    (P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).extendHom_adjoint_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  -- the symbols `q^*` of `Qᵀ` and `(qq^*)⁻¹` of `(QQᵀ)⁻¹`
  have hQa := hq.adjoint _ _ (.of_forall hQi)
  have hM := hq.ringInverse_comp_adjoint _ _ (.of_forall hQi)
    (.of_forall fun m ↦ P.surjective_seqComp_chainLevelStep_one m le_rfl)
  have hMi (m : ℕ) :=
    ((P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).comp
      ((P.isIntertwiningMap_chainAverageOne (n := n) (m := m)).adjoint
        isUnitary_translationL2 isUnitary_translationL2)).ringInverse.extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  have hK := (HasFibreSymbol.id atTop _).sub ((hq.comp hM (.of_forall hQi)).comp hQa
    (.of_forall fun m ↦ (hMi m).comp (hQi m)))
  have hqa : Continuous fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))) (q p) :=
    (RealForm.continuous_adjoint _ _).comp hc
  refine ⟨?_, ?_, fun ℓ hℓ p ↦ ?_⟩
  · convert hK using 2 with m
    rw [complexChainAverageKerProjOne, chainAverageKerProjOne, RealForm.extendHom_self,
      RealForm.extend_sub, RealForm.extend_id,
      ← RealForm.extendHom_self (f := LinearMap.adjoint _ ∘ₗ _),
      RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))),
      RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))]
  · exact continuous_const.sub (hqa.linearMap_comp
      ((hc.ringInverse_comp_realFormAdjoint _ _ hsurj).linearMap_comp hc))
  · simp only [hper ℓ hℓ]

/-- **The symbol of the criticality operator `E₂ = Π 𝐇(1)`** (Supplement `S-sec:symbols`,
"Symbols": "inverses, projections ... are taken fibrewise"): along the chain, for symbols `q` of
`Q_{n+1}(1)`, onto at every momentum, and `h` of `𝐇(1)`, continuous and periodic, the complex
extension of `E₂` has the symbol `(1 - q(p)^*(q(p)q(p)^*)⁻¹q(p)) h(p)`, continuous and periodic:
the symbol of the projection `Π` (`hasFibreSymbol_chainAverageKerProjOne`) after `h`. -/
theorem hasFibreSymbol_chainCriticalityOne (n : ℕ)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl) (fun m ↦ P.complexChainAverageOne n m) q)
    (hc : Continuous q) (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
      q (p + ℓ) = q p) (hsurj : ∀ p, Function.Surjective (q p))
    {h : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)))) h)
    (hhc : Continuous h) (hhper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
      h (p + ℓ) = h p) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainCriticalityOne n m) (criticalitySymbol q h) ∧
      Continuous (criticalitySymbol q h) ∧
      ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
        criticalitySymbol q h (p + ℓ) = criticalitySymbol q h p := by
  obtain ⟨hK, hKc, hKper⟩ := P.hasFibreSymbol_chainAverageKerProjOne n hq hc hper hsurj
  have hHi (m : ℕ) :=
    (P.isIntertwiningMap_levelHessian_one (n := n) (m := m)).extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  refine ⟨?_, hKc.linearMap_comp hhc, fun ℓ hℓ p ↦ ?_⟩
  · convert hh.comp hK (.of_forall hHi) using 2 with m
    · rw [complexChainCriticalityOne, chainCriticalityOne,
        RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0)))]
    · rfl
  · simp only [criticalitySymbol, hKper ℓ hℓ, hhper ℓ hℓ]

/-- **The projection `Π = 1 - Qᵀ(QQᵀ)⁻¹Q` onto `ker Q_{n+1}(1)` has a symbol along the chain**,
continuous and periodic (`hasFibreSymbol_chainAverageKerProjOne`, with the symbol `q` of
`Q_{n+1}(1)` of `exists_hasFibreSymbol_seqComp_chainLevelStep_one`). -/
theorem exists_hasFibreSymbol_chainAverageKerProjOne (n : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainAverageKerProjOne n m) e ∧
      Continuous e ∧ ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, e (p + ℓ) = e p := by
  obtain ⟨q, hq, hc, hper, hsurj⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  exact ⟨_, P.hasFibreSymbol_chainAverageKerProjOne n hq hc hper hsurj⟩

/-- **The criticality operator `E₂ = Π 𝐇(1)` has a symbol along the chain**, continuous and
periodic (`hasFibreSymbol_chainCriticalityOne`, with the symbol `q` of `Q_{n+1}(1)` of
`exists_hasFibreSymbol_seqComp_chainLevelStep_one` and the symbol of `𝐇(1)` of
`exists_hasLimitKernel_levelHessian_one`). -/
theorem exists_hasFibreSymbol_chainCriticalityOne (n : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainCriticalityOne n m) e ∧
      Continuous e ∧ ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, e (p + ℓ) = e p := by
  obtain ⟨q, hq, hc, hper, hsurj⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  obtain ⟨S, κ, hS, hH⟩ := P.exists_hasLimitKernel_levelHessian_one n
  have hh := hH.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS
  simp only [← RealForm.extendHom_self] at hh
  exact ⟨_, P.hasFibreSymbol_chainCriticalityOne n hq hc hper hsurj hh
    (continuous_kernelSymbol S κ) fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ⟩

/-- **The coarse gauge average `P_j(1)` has a symbol along the chain** (Supplement
`S-sec:symbols`, "Symbols": at `U = 1` the fibre of each operator is its infinite-volume symbol),
for every `j ≤ n + 1`: the fibres of its complex extension at the plane waves, from the cells of
the sites of the fine lattice to those of the level `j`, are eventually `g(p)` at the momenta,
with `g` continuous and periodic modulo `2πℤ^4`.  Each step `P̃_i(1)` is the block mean of the
`0`-forms, a decimated stencil with the symbol of a kernel of finite range
(`exists_hasFibreSymbol_chainLevelGaugeAverage_one`), and commutes with the translations
(`isIntertwiningMap_chainLevelGaugeAverage_one`); the composite has the composite symbol
(`exists_hasFibreSymbol_seqComp`). -/
theorem exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j hj)
        (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) g ∧
      Continuous g ∧ MomentumPeriodic g := by
  choose S κ _ h using fun i (hi : i < n + 1) ↦
    P.exists_hasFibreSymbol_chainLevelGaugeAverage_one n i (Nat.le_of_lt_succ hi)
  have hT : ∀ᶠ m in atTop, ∀ i < n + 1,
      (P.levelSiteRep n m (AddMonoidHom.id _) i).IsIntertwiningMap
        (P.levelSiteRep n m (AddMonoidHom.id _) (i + 1)) (P.chainLevelGaugeAverage n m 1 i) :=
    .of_forall fun _ i hi ↦ P.isIntertwiningMap_chainLevelGaugeAverage_one (Nat.le_of_lt_succ hi)
  obtain ⟨g, hg, hc, hper, -⟩ := exists_hasFibreSymbol_seqComp
    (LieSpace.realForm G.lieInput_of_compactSpace) (T := fun m i ↦ P.chainLevelGaugeAverage n m 1 i)
    (c := fun m i hi ↦ P.towerChart n m i hi) hT (fun i hi ↦ kernelSymbol (S i hi) (κ i hi)) h
    (fun i hi ↦ continuous_kernelSymbol (S i hi) (κ i hi))
    (fun i hi ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice (S i hi) (κ i hi) p hℓ) j hj
  exact ⟨g, hg, hc, hper⟩

/-- **The coarse gauge average `P_{n+1}(1)` has a symbol along the chain**, from the cells of the
sites of the fine lattice to the one-point cells of the top lattice, continuous and periodic
(`exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one` at `j = n + 1`). -/
theorem exists_hasFibreSymbol_chainGaugeAverageOne (n : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m (n + 1) le_rfl)
        (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m (n + 1)))) (P.chainGaugeAverageOne n m)) g ∧
      Continuous g ∧ MomentumPeriodic g :=
  P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n (n + 1) le_rfl

/-- **The symbol `(1 - g^*g) d^*d d^*` of the operator of the Landau gauge `E₃ = Π' Δ Dᵀ`**, for a
symbol `g` of `P_{n+1}(1)`, with `d = levelGaugeSymbol` the symbol of the gradient `D̄_0(1)`, for
the extended inner products of the cells (`RealForm.adjoint`). -/
def landauGaugeSymbol (n : ℕ)
    (g : EuclideanSpace ℝ (Fin 4) →
      ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ))
    (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  ((LinearMap.id - (cellForm (Fin 4 → Fin (L ^ (n + 1)))).adjoint
      (cellForm (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))) (g p) ∘ₗ g p) ∘ₗ
    ((cellForm (Fin 4 → Fin (L ^ (n + 1 - 0)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))) (P.levelGaugeSymbol n 0 p) ∘ₗ
        P.levelGaugeSymbol n 0 p)) ∘ₗ
    (cellForm (Fin 4 → Fin (L ^ (n + 1 - 0)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))) (P.levelGaugeSymbol n 0 p)

/-- **The symbol of the operator of the Landau gauge `E₃ = Π' Δ Dᵀ`** (Supplement `S-sec:symbols`,
"Symbols"): along the chain, for a symbol `g` of `P_{n+1}(1)`, continuous and periodic, the complex
extension of `E₃` has the symbol `(1 - g(p)^*g(p)) d(p)^*d(p) d(p)^*` (`landauGaugeSymbol`), `d`
the symbol of the gradient `D̄_0(1)` (`hasFibreSymbol_chainLevelGaugeAction_one`), continuous and
periodic. -/
theorem hasFibreSymbol_chainLandauGaugeOne (n : ℕ)
    {g : EuclideanSpace ℝ (Fin 4) →
      ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m (n + 1) le_rfl)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m (n + 1)))) (P.chainGaugeAverageOne n m)) g)
    (hgc : Continuous g)
    (hgper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, g (p + ℓ) = g p) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainLandauGaugeOne n m) (P.landauGaugeSymbol n g) ∧
      Continuous (P.landauGaugeSymbol n g) ∧
      ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p,
        P.landauGaugeSymbol n g (p + ℓ) = P.landauGaugeSymbol n g p := by
  -- the complex extensions commute with the translations
  have hPi (m : ℕ) :=
    (P.isIntertwiningMap_chainGaugeAverageOne (n := n) (m := m)).extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  have hDi (m : ℕ) :=
    P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one (m := m) (Nat.zero_le (n + 1))
  have hDai (m : ℕ) := P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one
    (m := m) (Nat.zero_le (n + 1))
  -- the symbols of `Π' = 1 - PᵀP`, `Δ = DᵀD` and `E₃ = Π'ΔDᵀ`
  have hproj := (HasFibreSymbol.id atTop _).sub
    (hg.comp (hg.adjoint _ _ (.of_forall hPi)) (.of_forall hPi))
  have hd := P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have hda := P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have h := hda.comp ((hd.comp hda (.of_forall hDi)).comp hproj
    (.of_forall fun m ↦ (hDai m).comp (hDi m))) (.of_forall hDai)
  unfold landauGaugeSymbol
  refine ⟨?_, ?_, fun ℓ hℓ p ↦ ?_⟩
  · convert h using 2 with m
    rw [complexChainLandauGaugeOne, chainLandauGaugeOne, chainGaugeAverageKerProjOne,
      chainLaplacianOne,
      RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))), RealForm.extendHom_self,
      RealForm.extend_comp, RealForm.extend_sub, RealForm.extend_id,
      ← RealForm.extendHom_self (f := LinearMap.adjoint (P.chainGaugeAverageOne n m) ∘ₗ _),
      RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m (n + 1)))),
      ← RealForm.extendHom_self (f := LinearMap.adjoint (P.chainLevelGaugeAction n m 1 0) ∘ₗ _),
      RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0)))]
  · have hdc := P.continuous_levelGaugeSymbol n 0
    have hdac := P.continuous_adjoint_levelGaugeSymbol n 0
    have hgac := (RealForm.continuous_adjoint (cellForm (Fin 4 → Fin (L ^ (n + 1))))
      (cellForm (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))).comp hgc
    exact ((continuous_const.sub (hgac.linearMap_comp hgc)).linearMap_comp
      (hdac.linearMap_comp hdc)).linearMap_comp hdac
  · simp only [hgper ℓ hℓ, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ]

/-- **The operator of the Landau gauge `E₃ = Π' Δ Dᵀ` has a symbol along the chain**, continuous
and periodic (`hasFibreSymbol_chainLandauGaugeOne`, with the symbol of `P_{n+1}(1)` of
`exists_hasFibreSymbol_chainGaugeAverageOne`). -/
theorem exists_hasFibreSymbol_chainLandauGaugeOne (n : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainLandauGaugeOne n m) e ∧
      Continuous e ∧ ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, e (p + ℓ) = e p := by
  obtain ⟨g, hg, hgc, hgper⟩ := P.exists_hasFibreSymbol_chainGaugeAverageOne n
  exact ⟨_, P.hasFibreSymbol_chainLandauGaugeOne n hg hgc hgper⟩

/-! ### The fields of the top lattice on the tower -/

section TopFields

attribute [local instance] AddAction.prodSnd

/-- **The fields of the top lattice read on the level `n + 1` of the tower**: `T^{(n+1)}` is the
top lattice (`Scales.cellNum_eq_nn`), and a field `B` of its `1`-forms is the `ℓ²` field of its
cast `formCast`.  This is the right side `B` of the constraint, read where `Q_{n+1}(1)` lands. -/
def topFieldCast (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
      →ₗ[ℝ] LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    (formCast (LieSpace G.lieInput_of_compactSpace)
      (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))).toLinearMap

@[simp]
theorem topFieldCast_apply (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.topFieldCast n m B =
      WithLp.toLp 2 (formCast _ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)) B) :=
  rfl

open scoped RealInnerProductSpace in
/-- The fields transported to the top lattice of the tower have the unit-spacing pairing
of the original fields (`S-eq:current-leg`). -/
theorem inner_topFieldCast (n m : ℕ)
    (B D : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    ⟪P.topFieldCast n m B, P.topFieldCast n m D⟫ = ∑ b, ⟪B b, D b⟫ := by
  rw [topFieldCast_apply, topFieldCast_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv ((Equiv.refl _).prodCongr
    (Site.castEquiv (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm))
    _ _ fun _ ↦ rfl

/-- **The reading of the top fields commutes with the translations of the top lattice**: the
translations of `T^{(n+1)}` act on the level `n + 1` of the tower through the cast
(`towerTranslationHom_apply`, `Scales.cellCentreHom_self`); the cast is additive
(`Site.cast_add`). -/
theorem isIntertwiningMap_translation_complexTopFieldCast (n m : ℕ) :
    (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsIntertwiningMap
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1))))
      ((RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.topFieldCast n m)) := by
  refine (RealForm.isComplexification_translation _ _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep ((P.towerTranslationHom n m (n + 1)).comp
      (AddMonoidHom.id _)) _) ⟨fun g f ↦ PiLp.ext fun b ↦ ?_⟩
  change f _ = f _
  congr 1
  refine Prod.ext rfl ?_
  change Multiplicative.toAdd g + _ = Site.cast _ (P.towerTranslationHom n m (n + 1)
    (Multiplicative.toAdd g) + b.2)
  rw [P.towerTranslationHom_apply le_rfl, Scales.cellCentreHom_self, AddMonoidHom.id_apply,
    Site.cast_add, Site.cast_cast, Site.cast_rfl]
  rfl

/-- **The complex extension of the reading of the top fields is the transport of the complex
fields** along `cellNum (n + 1) = levelSize n m (n + 1)` (`formCast`,
`RealForm.eq_extendHom_of_incl`). -/
theorem extendHom_topFieldCast (n m : ℕ) :
    (RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.topFieldCast n m) =
      LinearMap.funLeft ℂ 𝔤ᶜ fun b ↦
        (b.1, b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm) :=
  (RealForm.eq_extendHom_of_incl _ _ fun _ ↦ rfl).symm

/-- **The symbol of the reading of the top fields** (Supplement `S-sec:symbols`, "Symbols"): from
the one-point cells of the top lattice to the cells of the bonds of the level `n + 1` of the tower,
which have one point too (`L^{n+1-(n+1)} = 1`), the fibres of the complex extension of
`topFieldCast` are the relabelling `v ↦ v ∘ (d ↦ (d.1, ()))` of the directions: the chart of the
level `n + 1` is the cast of the top lattice (`towerTranslationHom_apply`,
`Scales.cellCentreHom_self`), with the offset `0` of the one point of a cell, so that the cell at
the origin of both charts is read without a phase (`extendHom_topFieldCast`, `blochFibre_apply`). -/
theorem hasFibreSymbol_complexTopFieldCast (n : ℕ) :
    HasFibreSymbol atTop
      (fun m ↦ (AddAction.FundamentalChart.self
        (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ (RealForm.pi fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) (P.topFieldCast n m))
      fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ
        fun d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) ↦ (d.1, ()) := by
  refine .of_forall fun m q ↦ LinearMap.ext fun v ↦ funext fun d ↦ ?_
  dsimp only
  rw [extendHom_topFieldCast, blochFibre_apply, blochRestrict_apply, LinearMap.funLeft_apply,
    LinearMap.funLeft_apply]
  -- the bond at the origin of the cell of the level `n + 1` is the origin of the top lattice
  have hd : ((P.towerBondChart n m (n + 1) le_rfl).equiv (0, d)).2.cast
      (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm = 0 := by
    rw [towerBondChart, FundamentalChart.prodSnd_equiv_apply, towerChart_equiv_apply, map_zero,
      zero_add, Site.cast_cast, Site.cast_rfl]
    funext μ
    have h1 : (d.2 μ : ℕ) < 1 := (d.2 μ).isLt.trans_eq (by rw [Nat.sub_self, pow_zero])
    simp [blockOffset, Nat.lt_one_iff.1 h1]
  have hp : (((P.towerBondChart n m (n + 1) le_rfl).equiv (0, d)).1,
      ((P.towerBondChart n m (n + 1) le_rfl).equiv (0, d)).2.cast
        (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm) =
      ((FundamentalChart.self (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4)).equiv
        (0, (d.1, ())) :=
    Prod.ext rfl hd
  rw [hp, blochWave_apply_equiv, AddChar.map_zero_eq_one, one_smul]

end TopFields

end ZeroCouplingSetting

end CoreLean.WilsonLoop
