module

public import CoreLean.WilsonLoop.Core.BondBracketVertices
public import CoreLean.WilsonLoop.Core.HessianDefectBracket
public import CoreLean.WilsonLoop.Core.HessianDifferenceOperator

/-!
# The vertices in a free current of the Hessian defect and of the Hessian difference

Supplement `S-prop:current-terms`, `S-eq:hessian-difference`: at `U = 1`, along the chain, the
operators `𝒩_1(c)` (`hessianDefect`) and `K_Λ(1, c)` (`hessianDifferenceOperator`) of a step, linear
in the current, are Bloch vertex families in a free current `c` on the bonds of the fine lattice,
for every gauge parameter `Λ` with a fibre symbol.  Their symbols are products of the symbols of the
bracket with the current (`bondBracketSymbols`), of the gradient, of the reading at the base points,
and of `Λ`.  For `Λ = φ = D⁺`, whose symbol is singular at `p ≡ 0`
(`isBondSiteFamily_const_gaugeParameter_one`), this is `K(1, c)`; for the gauge parameter
`λ_A = G' R D^* A` of the Landau gauge it is `Δ'_π(1, c)` of Core `def:landau-operators`(i)
(`PairConcrete.Data.piF1_deltaPiAt_valForm1L2`).

The current is any `1`-form of the fine lattice, not only one of the form `Qᵀ B`; the families
along other currents follow by the chain rule for a linear map of the fields.

## Main definitions

* `ZeroCouplingSetting.hessianDefectSymbols`: the symbols of `c ↦ 𝒩_1(c)`.
* `ZeroCouplingSetting.hessianDifferenceSymbols`: those of `c ↦ K_Λ(1, c)`, from those of `Λ`.

## Main statements

* `hessianDifferenceOperator_eq_add_adjoint`: the operator as `S + Sᵀ`.
* `ZeroCouplingSetting.isSiteBondFamily_hessianDefect_one`.
* `ZeroCouplingSetting.isBondBondFamily_hessianDifferenceOperator_one`,
  `ZeroCouplingSetting.isBondBondFamily_hessianDifference_one`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms`, `S-eq:hessian-defect`,
  `S-eq:hessian-difference`, `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`.
* Core `def:landau-operators`(i).
-/

@[expose] public section

open Filter Representation LinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The operator of the Hessian difference is `S + Sᵀ`**, `S = M φ - ½ (D φ)ᵀ M φ` (Supplement
`S-eq:hessian-difference`). -/
theorem hessianDifferenceOperator_eq_add_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (D : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) (M : F →ₗ[ℝ] E) :
    hessianDifferenceOperator D φ M =
      (M ∘ₗ φ - (2 : ℝ)⁻¹ • (D ∘ₗ φ).adjoint ∘ₗ M ∘ₗ φ) +
        (M ∘ₗ φ - (2 : ℝ)⁻¹ • (D ∘ₗ φ).adjoint ∘ₗ M ∘ₗ φ).adjoint := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [hessianDifferenceOperator_apply, map_sub, LinearMap.adjoint.map_smulₛₗ,
    LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, starRingEnd_apply, star_trivial,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_add]
  module

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-! ### The Hessian defect -/

/-- **The symbols of `c ↦ 𝒩_1(c)`**, from the `0`-forms to the `1`-forms: those of
`½ ⁅c, ·⁆ (D + 2 ι)`, by the Leibniz rules (`BlochVertexSymbols.comp`). -/
def hessianDefectSymbols (n : ℕ) :
    BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 → Fin (L ^ (n + 1 - 0))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ :=
  (bondBracketSymbols G L n).comp
    (BlochVertexSymbols.const (P.levelGaugeSymbol n 0) + ((2 : ℝ) : ℂ) • BlochVertexSymbols.const
      fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ Prod.snd)

/-- **The Hessian defect of a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`, `S-eq:hessian-defect`, `S-eq:vertex-symbols`): the family `c ↦ 𝒩_1(c)` of
maps from the `0`-forms to the `1`-forms of the fine lattice. -/
theorem isSiteBondFamily_hessianDefect_one (n : ℕ) :
    P.IsSiteBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
        (hessianDefect h𝔤 (1 : Config N (P.levelSize n m 0)) (WithLp.toLp 2 c)))
      (P.hessianDefectSymbols n) := by
  have h := (P.isBondBondFamily_halfLieL2 n).comp
    ((P.isSiteBondFamily_const_covariantDerivative_one n).add
      ((P.isSiteBondFamily_const_funLeftL2_snd n).const_smul 2))
  refine cast (congrArg (P.IsSiteBondFamily n · _) ?_) h
  funext m c
  rw [hessianDefect_eq h𝔤 (U := 1) fun _ _ ↦ one_mem _]
  rfl

/-! ### The Hessian difference for a gauge parameter -/

variable {P} {n : ℕ} {Λ : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace
    (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))}

variable (P) in
/-- **The symbols of `c ↦ K_Λ(1, c)`** from the symbols `t` of the gauge parameter `Λ`: those of
`S + Sᵀ`, `S = 𝒩(c) Λ - ½ (D Λ)ᵀ 𝒩(c) Λ` (`hessianDifferenceOperator_eq_add_adjoint`). -/
def hessianDifferenceSymbols (n : ℕ)
    (t : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - 0))) 𝔤ᶜ) :
    BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ :=
  let s := (P.hessianDefectSymbols n).comp t - (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
    (((BlochVertexSymbols.const (P.levelGaugeSymbol n 0)).comp t).adjoint
      (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)).comp
        ((P.hessianDefectSymbols n).comp t)
  s + s.adjoint (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤)

/-- **The Hessian difference of a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`, `S-eq:hessian-difference`, `S-eq:vertex-symbols`; Core
`def:landau-operators`(i)), for a gauge parameter `Λ` with the symbols `t`: the family
`c ↦ K_Λ(1, c)`, with the symbols `hessianDifferenceSymbols`. -/
theorem isBondBondFamily_hessianDifferenceOperator_one
    {t : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - 0))) 𝔤ᶜ}
    (hΛ : P.IsBondSiteFamily n (fun m _ ↦ LinearMap.toContinuousLinearMap (Λ m)) t) :
    P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
        (hessianDifferenceOperator
          (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0))) (Λ m)
          (hessianDefect h𝔤 (1 : Config N (P.levelSize n m 0)) (WithLp.toLp 2 c))))
      (P.hessianDifferenceSymbols n t) := by
  simp only [hessianDifferenceOperator_eq_add_adjoint]
  have hB := (P.isSiteBondFamily_hessianDefect_one n).comp hΛ
  have hS := hB.sub ((((P.isSiteBondFamily_const_covariantDerivative_one n).comp
    hΛ).adjoint.comp hB).const_smul (2 : ℝ)⁻¹)
  exact hS.add (IsBlochVertexFamilyAlong.adjoint hS)

variable (P) in
/-- **The Hessian difference `K(1, c)` of a free current is a Bloch vertex family** (Supplement
`S-prop:current-terms`, `S-eq:hessian-difference`): the case `Λ = φ = D⁺`. -/
theorem isBondBondFamily_hessianDifference_one (n : ℕ) :
    P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
        (hessianDifference h𝔤 (1 : Config N (P.levelSize n m 0)) (WithLp.toLp 2 c)))
      (P.hessianDifferenceSymbols n (BlochVertexSymbols.const (P.fineGaugeParameterSymbol n))) :=
  isBondBondFamily_hessianDifferenceOperator_one (P.isBondSiteFamily_const_gaugeParameter_one n)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
