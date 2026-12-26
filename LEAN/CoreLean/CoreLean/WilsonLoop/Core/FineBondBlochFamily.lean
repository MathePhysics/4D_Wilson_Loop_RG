module

public import CoreLean.WilsonLoop.Core.BareFamilyCovariance
public import CoreLean.WilsonLoop.Core.BlochVertexFamilyGerm
public import CoreLean.WilsonLoop.Core.BlochVertexFamilyLinear
public import CoreLean.WilsonLoop.Core.BondStencilCovariance
public import CoreLean.WilsonLoop.Core.ChainReferenceStencil
public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.TorusFibreSymbol
public import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# The Bloch vertex families of operators on the fine bonds of the chain

## Main definitions

* `ZeroCouplingSetting.HasFineBondBlochFamilyOn`: a family of operators on the bonds of the fine
  lattices is a Bloch vertex family along the chain on a reading of the symbols, with the bonds read
  in the charts `ZeroCouplingSetting.towerBondChart` of the cells of the top lattice.
* `ZeroCouplingSetting.HasFineBondBlochFamily`, `ZeroCouplingSetting.HasFineBondBlochFibres`: off
  the singular points, and at every pair of labels.

## Main statements

* `HasFibreSymbol.isTorusFibreSymbolAlong_bareMapFamily_zero`: a continuous periodic fibre symbol of
  the maps `A_m(1)` is a symbol at `0` of their bare families.
* `ZeroCouplingSetting.isBlochVertexFamilyOn_bareMapFamily`: the bare family of a map of the
  fine configurations covariant at the gauge fields, of class `C²` at `0`, with a fibre symbol at
  `0` and symbols of its vertices, is a Bloch vertex family;
  `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareMapFamily`: the same at every pair of
  labels, from a fibre symbol of the map at the trivial configuration.
* `ZeroCouplingSetting.exists_isBlochFibreFamilyAlong_bareMapFamily_of_reference`: so is the bare
  family of a map with the stencil of one reference torus.
* `ZeroCouplingSetting.HasFineBondBlochFamilyOn.congr`, `.sub`, `.inverse`: the rules for germs,
  differences and inverses of `IsBlochVertexFamilyOn`, without the charts and symbols.

## References

* Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

section SymbolZero

open scoped LinearMap.ModuleTopology

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {α : Type*} {l : Filter α} {K M : α → ℕ}
  [∀ a, NeZero (K a)] {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, InnerProductSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, InnerProductSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}

/-- **A fibre symbol of the maps at the trivial configuration is a symbol at `0` of the bare
families** (Supplement `S-sec:symbols`, "Symbols"): the value at `0` of the bare family of `A_a` is
`A_a(1)` (`bareMapFamily_zero`), so a continuous periodic symbol `g` of the fibres of the `A_a(1)`
is the symbol of the fibres of its values at `0`, at every pair of labels
(`HasFibreSymbol.isTorusFibreSymbolAlong`). -/
theorem HasFibreSymbol.isTorusFibreSymbolAlong_bareMapFamily_zero
    {A : ∀ a, Config N (M a) → V a →ₗ[ℝ] W a}
    {g : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg : HasFibreSymbol l c c' (fun a ↦ (e a).extendHom (e' a) (A a 1)) g) (hc : Continuous g)
    (hp : MomentumPeriodic g) :
    IsTorusFibreSymbolAlong l K (fun a q' _ ↦ blochFibre (c a) (c' a) (planeWave q')
      ((e a).extendHom (e' a) (bareMapFamily hG (A a) 0 : V a →ₗ[ℝ] W a))) fun p' _ ↦ g p' := by
  simp only [bareMapFamily_zero, LinearMap.coe_toContinuousLinearMap]
  exact hg.isTorusFibreSymbolAlong hc hp

end SymbolZero

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The assembly of the Bloch vertex families of the fine configurations -/

/-- **The bare family of a map of the fine configurations is a Bloch vertex family**
(`IsBlochVertexFamilyAlong`; Supplement `S-sec:symbols`, "Cosets", "Symbols"): for a step `n + 1`
and maps `A_m` of the fine configurations of the tori of the chain between the `𝔤`-valued `ℓ²`
functions on sets `Y_m`, `Y'_m` on which the translations of `T^{(n+1)}` act through
representations `ρ`, `σ` complexified to the translations of the complex fields, if `A_m` is
covariant at the gauge fields (`IsGaugeTranslationCovariant`), its bare family `z ↦ A_m(e^{iz})`
is eventually of class `C²` at `0`, on a reading of the symbols the fibres of `A_m(1)` in the
charts `c`, `c'` have the symbol `s.f₀` and its vertices at the Bloch waves of the top lattice
(`towerBondChart`) the symbols `s.g₁`, …, then the bare family is a Bloch vertex family with the
symbols `s`: the configurations
`e^{iz}` are gauge fields (`IsGaugeTranslationCovariant.isCovariantNear_bareMapFamily`), and the
translations of the fields complexify (`RealForm.isComplexification_translation`). -/
theorem isBlochVertexFamilyOn_bareMapFamily {n : ℕ} {D D' : Type*} {Y Y' : ℕ → Type*}
    [∀ m, Fintype (Y m)] [∀ m, Fintype (Y' m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y m))}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y' m))}
    (hρ : ∀ m, (RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2).IsComplexification (ρ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)))
    (hσ : ∀ m, (RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2).IsComplexification (σ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)))
    {A : ∀ m, Config N (P.levelSize n m 0) → LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Y' m)}
    (hA : ∀ m, IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0) (ρ m) (σ m) (A m))
    (hC : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (bareMapFamily h𝔤 (A m)) 0)
    {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {I : ∀ m, Site ((P.chainScales n m).cellNum (n + 1)) →
      Site ((P.chainScales n m).cellNum (n + 1)) → Prop}
    {s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ D 𝔤ᶜ D' 𝔤ᶜ}
    (h₀ : IsTorusSymbolOn atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) (R {0}) I
      (fun m q' _ ↦ blochFibre (c m) (c' m) (planeWave q')
        ((RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2).extendHom (RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
          (bareMapFamily h𝔤 (A m) 0 :
            LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ]
              LieSpace.L2 h𝔤 (Y' m))))
      (fun p' _ ↦ s.f₀ p'))
    (h : HasBlochVertexSymbolsOn R I atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        𝔤ᵣ)
      (fun m _ ↦ bareMapFamily h𝔤 (A m)) s.g₁ s.g₁' s.g₁₀ s.g₂) :
    IsBlochVertexFamilyOn R I atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ 𝔤ᵣ) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ 𝔤ᵣ) 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦
        𝔤ᵣ)
      (fun m ↦ P.towerFieldRep n m 0) ρ σ
      (fun m _ ↦ bareMapFamily h𝔤 (A m)) s where
  isComplexification_left := hρ
  isComplexification_right := hσ
  isCovariantNear := .of_forall fun m _ ↦ (hA m).isCovariantNear_bareMapFamily _ _
  contDiffAt := hC.mono fun _ h _ ↦ h
  symbol_zero := h₀
  isComplexification_field _ := RealForm.isComplexification_translation _ _ _
  hasBlochVertexSymbols := h

/-- **The assembly from a fibre symbol at the trivial configuration**
(`isBlochVertexFamilyOn_bareMapFamily`,
`HasFibreSymbol.isTorusFibreSymbolAlong_bareMapFamily_zero`): if the maps `A_m(1)` have the
continuous periodic fibre symbol `g`, there are symbols of the Bloch vertex family at every pair of
labels, with `g` at `0`. -/
theorem exists_isBlochFibreFamilyAlong_bareMapFamily {n : ℕ} {D D' : Type*}
    {Y Y' : ℕ → Type*} [∀ m, Fintype (Y m)] [∀ m, Fintype (Y' m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {ρ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y m))}
    {σ : ∀ m, Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))))
      (LieSpace.L2 h𝔤 (Y' m))}
    (hρ : ∀ m, (cellForm (Y m)).IsComplexification (ρ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)))
    (hσ : ∀ m, (cellForm (Y' m)).IsComplexification (σ m)
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)))
    {A : ∀ m, Config N (P.levelSize n m 0) → LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ] LieSpace.L2 h𝔤 (Y' m)}
    (hA : ∀ m, IsGaugeTranslationCovariant G (P.towerTranslationHom n m 0) (ρ m) (σ m) (A m))
    (hC : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (bareMapFamily h𝔤 (A m)) 0)
    {g : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop c c'
      (fun m ↦ (cellForm (Y m)).extendHom (cellForm (Y' m)) (A m 1)) g)
    (hc : Continuous g) (hp : MomentumPeriodic g)
    {g₁ g₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)}
    {g₁₀ : EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)}
    {g₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)}
    (h : HasBlochVertexFibresAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Y m)) (fun m ↦ cellForm (Y' m))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
      (fun m _ ↦ bareMapFamily h𝔤 (A m)) g₁ g₁' g₁₀ g₂) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ D 𝔤ᶜ D' 𝔤ᶜ, s.f₀ = g ∧
      IsBlochFibreFamilyAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Y m)) (fun m ↦ cellForm (Y' m))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) ρ σ (fun m _ ↦ bareMapFamily h𝔤 (A m)) s :=
  ⟨⟨g, g₁, g₁', g₁₀, g₂⟩, rfl, P.isBlochVertexFamilyOn_bareMapFamily hρ hσ hA hC
    (hg.isTorusFibreSymbolAlong_bareMapFamily_zero h𝔤 hc hp) h⟩

/-- **The assembly from one reference torus** (Supplement `S-sec:symbols`, "Cosets", "Symbols",
`S-eq:vertex-symbols`): if the bare families of the maps `A_m` of the fine configurations are, on
the large tori, bond-local stencils with the coefficients of the family on one torus `𝕋_{m'}`, are
of class `C²` at `0`, and the `A_m(1)` have the continuous periodic fibre symbol `g`, then they are
a Bloch vertex family at every pair of labels, with the symbol `g` at `0`.  The stencil gives the
covariance under the translations (`IsDecimatedBondLocalStencil.isCovariantNear`) and the symbols of
the vertices (`hasStencilBlochVertexSymbolsAlong_of_reference`). -/
theorem exists_isBlochFibreFamilyAlong_bareMapFamily_of_reference {n m' : ℕ} {D D' : Type*}
    [Fintype D] [Finite D'] {Y Y' : ℕ → Type*}
    [∀ m, Fintype (Y m)] [∀ m, DecidableEq (Y m)] [∀ m, Fintype (Y' m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
    {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}
    {A : ∀ m, Config N (P.levelSize n m 0) → LieSpace.L2 h𝔤 (Y m) →ₗ[ℝ] LieSpace.L2 h𝔤 (Y' m)}
    (hS : ∀ᶠ m in atTop, IsDecimatedBondLocalStencil (c m) (c' m) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (c m') (c' m') (bareMapFamily h𝔤 (A m'))) (bareMapFamily h𝔤 (A m)))
    (hC : ∀ m, ContDiffAt ℝ 2 (bareMapFamily h𝔤 (A m)) 0)
    {g : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop c c'
      (fun m ↦ (cellForm (Y m)).extendHom (cellForm (Y' m)) (A m 1)) g)
    (hc : Continuous g) (hp : MomentumPeriodic g) :
    ∃ s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1)))) 𝔤ᶜ D 𝔤ᶜ D' 𝔤ᶜ, s.f₀ = g ∧
      IsBlochFibreFamilyAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Y m)) (fun m ↦ cellForm (Y' m))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ translationL2 ℝ (LieSpace h𝔤) _ (Y m))
        (fun m ↦ translationL2 ℝ (LieSpace h𝔤) _ (Y' m)) (fun m _ ↦ bareMapFamily h𝔤 (A m)) s := by
  classical
  exact ⟨{ f₀ := g, g₁ := _, g₁' := _, g₁₀ := _, g₂ := _ }, rfl, {
    isComplexification_left := fun _ ↦ RealForm.isComplexification_translationL2 _ _ _
    isComplexification_right := fun _ ↦ RealForm.isComplexification_translationL2 _ _ _
    isComplexification_field := fun _ ↦ RealForm.isComplexification_translation _ _ _
    isCovariantNear := hS.mono fun m hm _ ↦
      hm.isCovariantNear (.id _) (P.towerTranslationHom n m 0) 0
    contDiffAt := .of_forall fun m _ ↦ hC m
    symbol_zero := hg.isTorusFibreSymbolAlong_bareMapFamily_zero h𝔤 hc hp
    hasBlochVertexSymbols := (P.hasStencilBlochVertexSymbolsAlong_of_reference
      (Nat.zero_le _) 𝔤ᵣ (fun m ↦ bareMapFamily h𝔤 (A m)) hS
      (contDiffAt_referenceStencilCoeff (c m') (c' m') (hC m')) 𝔤ᵣ 𝔤ᵣ).hasBlochVertexFibresAlong }⟩

/-! ### The operators on the fine bonds -/

/-- **The families of operators on the fine bonds with Bloch vertices along the chain** (Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`).  The operators `A_m(z)` act on the `𝔤`-valued
`ℓ²` functions on the bonds of the fine lattices of the tori `𝕋_m` of the chain for the step `n + 1`
and depend on the fine field `z`.  The predicate says that for some symbols they are a Bloch vertex
family under the translations of `T^{(n+1)}`, on the reading `R` of the singular shifts and `I` of
the labels, with the bonds read in the charts of its cells. -/
def HasFineBondBlochFamilyOn (n : ℕ)
    (R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (I : ∀ m, Site ((P.chainScales n m).cellNum (n + 1)) →
      Site ((P.chainScales n m).cellNum (n + 1)) → Prop)
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) : Prop :=
  ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
    IsBlochVertexFamilyOn R I atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ ↦ A m) s

/-- **`HasFineBondBlochFamilyOn` off the singular points of the vertices**, the reading of the
one-loop integrands (`IsBlochVertexFamilyAlong`). -/
abbrev HasFineBondBlochFamily (n : ℕ)
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) : Prop :=
  P.HasFineBondBlochFamilyOn n torusSymbolRegularSet
    (TorusSymbolRegularLabels fun m ↦ (P.chainScales n m).cellNum (n + 1)) A

/-- **`HasFineBondBlochFamilyOn` at every pair of labels**, with continuous symbols
(`IsBlochFibreFamilyAlong`). -/
abbrev HasFineBondBlochFibres (n : ℕ)
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) : Prop :=
  P.HasFineBondBlochFamilyOn n (fun _ ↦ Set.univ) (fun _ _ _ ↦ True) A

variable {P} {n : ℕ}
  {A B : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}

/-- **Symbols at every pair of labels are symbols off the singular points**
(`IsBlochFibreFamilyAlong.isBlochVertexFamilyAlong`). -/
theorem HasFineBondBlochFibres.hasFineBondBlochFamily (hA : P.HasFineBondBlochFibres n A) :
    P.HasFineBondBlochFamily n A :=
  let ⟨s, hs⟩ := hA
  ⟨s, IsBlochFibreFamilyAlong.isBlochVertexFamilyAlong hs⟩

namespace HasFineBondBlochFamilyOn

variable {R : Finset ℤ → Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {I : ∀ m, Site ((P.chainScales n m).cellNum (n + 1)) →
    Site ((P.chainScales n m).cellNum (n + 1)) → Prop}

/-- **The predicate depends only on the germs at zero** on the large tori of the chain
(`IsBlochVertexFamilyOn.congr_of_eventuallyEq`). -/
theorem congr (hA : P.HasFineBondBlochFamilyOn n R I A) (h : ∀ᶠ m in atTop, A m =ᶠ[𝓝 0] B m) :
    P.HasFineBondBlochFamilyOn n R I B :=
  let ⟨s, hs⟩ := hA
  ⟨s, hs.congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (h.mono fun _ hm _ ↦ hm.symm)⟩

/-- **The rule for differences** (`IsBlochVertexFamilyOn.sub`). -/
theorem sub (hA : P.HasFineBondBlochFamilyOn n R I A) (hB : P.HasFineBondBlochFamilyOn n R I B) :
    P.HasFineBondBlochFamilyOn n R I fun m z ↦ A m z - B m z :=
  let ⟨_, hs⟩ := hA
  let ⟨_, ht⟩ := hB
  ⟨_, hs.sub ht⟩

/-- **The rule for inverses** (`IsBlochVertexFamilyOn.inverse`), on a reading of the singular
shifts: the operators at zero are invertible and their inverses have a continuous periodic fibre
symbol. -/
theorem inverse (hR : IsShiftReading (fun m ↦ (P.chainScales n m).cellNum (n + 1)) R I)
    (hA : P.HasFineBondBlochFamilyOn n R I A) (hu : ∀ m, (A m 0).IsInvertible)
    {g : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hc : Continuous g) (hp : MomentumPeriodic g)
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
        ((A m 0).inverse : _ →ₗ[ℝ] _)) g) :
    P.HasFineBondBlochFamilyOn n R I fun m z ↦ (A m z).inverse :=
  let ⟨_, hs⟩ := hA
  ⟨_, hs.inverse hR (.of_forall fun m _ ↦ hu m) (g₀ := g) <| by
    simpa only [RealForm.extendHom_self] using
      (hg.isTorusFibreSymbolAlong hc hp).mono (Set.subset_univ _) fun _ _ _ _ ↦ trivial⟩

end HasFineBondBlochFamilyOn

end ZeroCouplingSetting

end CoreLean.WilsonLoop
