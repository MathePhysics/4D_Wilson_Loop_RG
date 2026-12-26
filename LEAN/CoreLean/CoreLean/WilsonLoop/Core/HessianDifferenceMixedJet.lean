module

public import CoreLean.WilsonLoop.Core.HessianDifferenceBounds
public import CoreLean.WilsonLoop.Core.OneLoopMixedJetZero

/-!
# The Hessian difference of a current in a background field has a one-loop mixed jet

We consider the Hessian difference `K_Λ(U, c)` with an independent current (Supplement
`S-eq:hessian-difference`, Core `def:landau-operators`(i)) for a background `U` and a gauge
parameter `Λ` which depend on two fields `(x, y)`, and for a current `c(x, y)` which vanishes at
`(0, 0)`.  At a configuration with values in `G` it is `S + Sᵀ`, `S = 𝒩 Λ - ½ (D Λ)ᵀ 𝒩 Λ` with
`𝒩 = ½ ⁅c, ·⁆ (D_U + 2 ι)`, so its first orders and its mixed derivative come from those of `Λ`, of
`D_U Λ` and of the bracket with the current.  With a factor `r ≤ 1` for the spacing, `r Λ` may have
the degree `1`: the bracket costs nothing and vanishes at `(0, 0)`, so the family has the degree `0`
and every insertion costs `1` (Supplement `S-prop:current-terms`(d)).

## Main statements

* `ZeroCouplingSetting.isOneLoopMixedJet_hessianDifferenceOperator`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:hessian-defect`, `S-eq:hessian-difference`; Core
  `def:landau-operators`(i).
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable (n m : ℕ) in
/-- The pairs `(x, y)` of fields of the top lattice: the background and the field of the current. -/
abbrev TopFieldPair : Type :=
  (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) ×
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)

/-- **A family of operators on the `1`-forms of the fine lattice, in two fields of the top lattice,
with a one-loop mixed jet** (Supplement `S-prop:current-terms`(d)). -/
abbrev IsBondBondMixedJet (n : ℕ)
    (F : ∀ m, P.TopFieldPair n m →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) (w κ M : ℝ) : Prop :=
  IsOneLoopMixedJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m _ ↦ F m) w κ M

/-- **A family of maps from the `1`-forms to the `0`-forms of the fine lattice, in two fields of the
top lattice, with a one-loop mixed jet**, as `IsBondBondMixedJet`. -/
abbrev IsBondSiteMixedJet (n : ℕ)
    (F : ∀ m, P.TopFieldPair n m →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))) (w κ M : ℝ) : Prop :=
  IsOneLoopMixedJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
    (fun m _ ↦ F m) w κ M

/-- The constant of the mixed jet of the Hessian difference, for the constants `M₀` of the bracket
with the current, `M₁` of `r Λ` and `M₂` of `D Λ`. -/
def hessianDifferenceMixedConst (M₀ M₁ M₂ : ℝ) : ℝ :=
  2 * ((1 + 3 * M₂) * (6 * M₀ * (M₂ + 24 * M₁)))

variable {P} {n : ℕ} {U : ∀ m, P.TopFieldPair n m → Config N (P.levelSize n m 0)}
  {Λ : ∀ m, P.TopFieldPair n m →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))}
  {c : ∀ m, P.TopFieldPair n m →
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}

/-- **The Hessian difference of a current in a background field has a one-loop mixed jet**
(Supplement `S-prop:current-terms`(d), `S-eq:hessian-difference`): for a gauge parameter `Λ` with
`r Λ` of a degree `w ∈ [0, 1]` and `D_U Λ` of the degree `0`, every insertion at the cost `1`,
`0 ≤ r ≤ 1`,
and for a current `c` which vanishes at `(0, 0)` and whose bracket costs nothing, the family
`r K_Λ(U, c)` has the degree `0` and every insertion costs `1`. -/
theorem isOneLoopMixedJet_hessianDifferenceOperator {r w M₀ M₁ M₂ : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hU : ∀ᶠ m in atTop, ∀ᶠ p in 𝓝 0, LatticeKappa.IsGField G (U m p))
    (hc : P.IsBondBondMixedJet n (fun m p ↦ LieSpace.halfLieL2 h𝔤 _ (c m p)) 0 0 M₀)
    (hc0 : ∀ᶠ m in atTop, c m 0 = 0)
    (hΛ : P.IsBondSiteMixedJet n (fun m p ↦ r • LinearMap.toContinuousLinearMap (Λ m p)) w 1 M₁)
    (hD : P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (U m p) ∘ₗ Λ m p)) 0 1 M₂) :
    P.IsBondBondMixedJet n (fun m p ↦ r • LinearMap.toContinuousLinearMap
      (hessianDifferenceOperator (covariantDerivative h𝔤 1 (U m p)) (Λ m p)
        (hessianDefect h𝔤 (U m p) (c m p)))) 0 1 (hessianDifferenceMixedConst M₀ M₁ M₂) := by
  have hv : ∀ᶠ m in atTop, ∀ _ : Site ((P.chainScales n m).cellNum (n + 1)),
      LieSpace.halfLieL2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) (c m 0) = 0 :=
    hc0.mono fun m h _ ↦ by rw [h, map_zero]
  have hι := (P.isOneLoopSiteBond_funLeftL2_snd n 1).isOneLoopMixedJet_snd
  have h1 := ((hc.mono_degree zero_le_one).comp hD le_rfl le_rfl (add_zero 0)).const_smul r
  have h2 := ((hc.mono_of_apply_zero (w' := -w) (κ' := 1) hv (by linarith)
    (by linarith)).comp_of_nonneg_or_apply_zero (hι.comp hΛ le_rfl hw (zero_add w))
      (.inr hv) (.inl hw) (neg_add_cancel w)).const_smul 2
  have hN := h1.add h2
  have hS := hN.sub ((hD.adjoint.comp hN le_rfl le_rfl (add_zero 0)).const_smul (2 : ℝ)⁻¹)
  refine ((hS.add hS.adjoint).congr_of_eventuallyEq (hU.mono fun m hm _ ↦ hm.mono fun p hp ↦
    ?_)).mono ?_
  · have h := hessianDefect_eq h𝔤 hp (c m p)
    refine ((smul_hessianDifferenceOperator_eq r (LieSpace.halfLieL2 h𝔤 _ (c m p)) _ _ _
      rfl).trans ?_).symm
    beta_reduce
    rw [h]
    rfl
  · rw [hessianDifferenceMixedConst, abs_of_nonneg hr]
    have h : r * (6 * M₀ * M₂) ≤ 6 * M₀ * M₂ := mul_le_of_le_one_left (by positivity) hr1
    norm_num
    nlinarith [mul_nonneg hM₂ (sub_nonneg.2 h)]

end CoreLean.WilsonLoop.ZeroCouplingSetting
