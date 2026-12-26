module

public import CoreLean.WilsonLoop.Core.BondBracketBounds
public import CoreLean.WilsonLoop.Core.CurrentOperatorVertices

/-!
# The Hessian difference of the current of a coarse field has one-loop bounds

The Hessian difference `K_Λ(1, c) = S + Sᵀ`, `S = 𝒩(c) Λ - ½ (D Λ)ᵀ 𝒩(c) Λ`, for a gauge parameter
`Λ`, is linear in the current `c`, with `𝒩(c) = ½ ⁅c, ·⁆ (D + 2 ι)`.  At the current `c = Qᵀ B` of a
field `B` of the top lattice, and with a factor `r ≤ 1` for the spacing, its vertices have the
degree of `r Λ`, which is `1` for the gauge parameter `D⁺` of the fine lattice and `0` for those of
the levels.  The gradient `D` enters only through `D Λ`, of the degree `0`.

## Main definitions

* `ZeroCouplingSetting.IsOneLoopBondBond`, `ZeroCouplingSetting.IsOneLoopSiteBond`,
  `ZeroCouplingSetting.IsOneLoopBondSite`: the vertex families with one-loop bounds, in the fields
  of the top lattice, of maps between the forms of the fine lattice.
* `hessianDifferenceConst`.

## Main statements

* `ZeroCouplingSetting.isOneLoopVertexFamily_hessianDifferenceOperator`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:hessian-defect`, `S-eq:hessian-difference`; Core
  `def:landau-operators`(i).
-/

@[expose] public section

open Filter Representation LinearMap

noncomputable section

namespace CoreLean.WilsonLoop

/-- The operator of the Hessian difference for `M = T (D + 2 ι)`, as a sum of composites of bounded
operators, with the factor `r` at `Λ`. -/
theorem smul_hessianDifferenceOperator_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (T : E →L[ℝ] E) (D ι : F →ₗ[ℝ] E) (Λ : E →ₗ[ℝ] F)
    {A : E →L[ℝ] E} (hA : A = r • T ∘L toContinuousLinearMap (D ∘ₗ Λ) +
      (2 : ℝ) • T ∘L toContinuousLinearMap ι ∘L (r • toContinuousLinearMap Λ)) :
    (A - (2 : ℝ)⁻¹ • ContinuousLinearMap.adjoint (toContinuousLinearMap (D ∘ₗ Λ)) ∘L A) +
      ContinuousLinearMap.adjoint
        (A - (2 : ℝ)⁻¹ • ContinuousLinearMap.adjoint (toContinuousLinearMap (D ∘ₗ Λ)) ∘L A) =
      r • toContinuousLinearMap (hessianDifferenceOperator D Λ
        (T.toLinearMap ∘ₗ (D + (2 : ℝ) • ι))) := by
  have hA' : A = r • toContinuousLinearMap ((T.toLinearMap ∘ₗ (D + (2 : ℝ) • ι)) ∘ₗ Λ) := by
    ext x
    simp only [hA, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    module
  set S := (T.toLinearMap ∘ₗ (D + (2 : ℝ) • ι)) ∘ₗ Λ -
    (2 : ℝ)⁻¹ • (D ∘ₗ Λ).adjoint ∘ₗ (T.toLinearMap ∘ₗ (D + (2 : ℝ) • ι)) ∘ₗ Λ with hS
  have h : A - (2 : ℝ)⁻¹ • ContinuousLinearMap.adjoint (toContinuousLinearMap (D ∘ₗ Λ)) ∘L A =
      r • toContinuousLinearMap S := by
    rw [hA', hS, map_sub, map_smul, smul_sub, ContinuousLinearMap.comp_smul, smul_comm r]
    rfl
  rw [h, hessianDifferenceOperator_eq_add_adjoint, map_add, smul_add, ← hS]
  congr 1
  rw [map_smulₛₗ]
  rfl

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- The embedding of the functions on `D` in those on `κ × D` multiplies the norm by `√|κ|`. -/
theorem norm_cellL_funLeft_snd_le_sqrt {E V κ D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] [Fintype κ]
    [Fintype D] (e : RealForm E V) :
    ‖e.cellL e (LinearMap.funLeft ℂ V (Prod.snd : κ × D → D))‖ ≤ √(Fintype.card κ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine le_of_eq ?_
  simp only [RealForm.cellL_apply, RealForm.cellEquiv_apply, LinearMap.funLeft_apply,
    RealForm.cellEquiv_symm_apply, LinearEquiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-! ### The kinds of families -/

/-- **A family of operators on the `1`-forms of the fine lattice with one-loop bounds**, in the
fields `B` of the top lattice (Supplement `S-prop:current-terms`(d)). -/
abbrev IsOneLoopBondBond (n : ℕ)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m _ ↦ A m) w κ M

/-- **A family of maps from the `0`-forms to the `1`-forms of the fine lattice with one-loop
bounds**, as `IsOneLoopBondBond`. -/
abbrev IsOneLoopSiteBond (n : ℕ)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m _ ↦ A m) w κ M

/-- **A family of maps from the `1`-forms to the `0`-forms of the fine lattice with one-loop
bounds**, as `IsOneLoopBondBond`. -/
abbrev IsOneLoopBondSite (n : ℕ)
    (A : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))) (w κ M : ℝ) : Prop :=
  IsOneLoopVertexFamily atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
    (fun m _ ↦ A m) w κ M

/-! ### The Hessian difference -/

/-- The embedding of the `0`-forms as `1`-forms constant in the directions. -/
theorem isOneLoopSiteBond_funLeftL2_snd (n : ℕ) (κ : ℝ) :
    P.IsOneLoopSiteBond n (fun m _ ↦ LinearMap.toContinuousLinearMap (LieSpace.funLeftL2 h𝔤
      (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0)))) 0 κ 2 := by
  have h4 : √(Fintype.card (Fin 4)) ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  exact .of_isBlochVertexFamilyAlong_const (P.isSiteBondFamily_const_funLeftL2_snd n)
    ((isSingularFactor_const ((𝔤ᵣ).cellL 𝔤ᵣ (LinearMap.funLeft ℂ 𝔤ᶜ
      (Prod.snd : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → _)))).mono
        ((norm_cellL_funLeft_snd_le_sqrt _).trans h4))

variable (G) in
/-- The constant of the Hessian difference for a gauge parameter `Λ`, `‖r Λ‖ ≤ M₁`,
`‖D Λ‖ ≤ M₂`. -/
def hessianDifferenceConst (M₁ M₂ : ℝ) : ℝ :=
  2 * ((1 + 3 * M₂) * (48 * ‖halfBracketC G‖ * (M₂ + 24 * M₁)))

variable {P} {n : ℕ} {Λ : ∀ m, LieSpace.L2 G.lieInput_of_compactSpace
    (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0))}

/-- **The Hessian difference of the current of a coarse field has one-loop bounds** (Supplement
`S-prop:current-terms`(d), `S-eq:hessian-difference`): for a gauge parameter `Λ` with `r Λ` of the
degree `w ≤ 1` and `D Λ` of the degree `0`, `0 ≤ r ≤ 1`, the family `B ↦ r K_Λ(1, Qᵀ B)` has the
degree `0` and every insertion costs `1`. -/
theorem isOneLoopVertexFamily_hessianDifferenceOperator {r w M₁ M₂ : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hΛ : P.IsOneLoopBondSite n (fun m _ ↦ r • LinearMap.toContinuousLinearMap (Λ m)) w 0 M₁)
    (hD : P.IsOneLoopBondBond n (fun m _ ↦ LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ Λ m)) 0 0 M₂) :
    P.IsOneLoopBondBond n (fun m B ↦ r • LinearMap.toContinuousLinearMap
        (hessianDifferenceOperator
          (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0))) (Λ m)
          (hessianDefect h𝔤 (1 : Config N (P.levelSize n m 0))
            (WithLp.toLp 2 (P.currentAverageField n m B)))))
      0 1 (hessianDifferenceConst G M₁ M₂) := by
  have hβ := norm_nonneg (halfBracketC G)
  have hM₁ := hΛ.nonneg
  have hM₂ := hD.nonneg
  have hB := P.isOneLoopVertexFamily_halfLieL2_currentAverageField n
  -- `r ½ ⁅c, ·⁆ D Λ` and `r ½ ⁅c, ·⁆ ι Λ`
  have h1 := ((hB.comp hD le_rfl le_rfl (add_zero 0)).const_smul r).of_apply_zero
    (.of_forall fun m _ ↦ by simp) le_rfl
  have h2 := ((hB.comp ((P.isOneLoopSiteBond_funLeftL2_snd n 0).comp hΛ le_rfl hw (zero_add w))
    le_rfl hw (zero_add w)).const_smul 2).of_apply_zero
      (.of_forall fun m _ ↦ by simp) hw
  have hN := (h1.mono_degree (κ' := 1) (by simp)).add
    (h2.mono_degree (κ' := 1) (by simpa using hw1))
  have hS := hN.sub (((hD.mono_degree (κ' := 1) zero_le_one).adjoint.comp hN le_rfl
    le_rfl (add_zero 0)).const_smul (2 : ℝ)⁻¹)
  refine ((hS.add hS.adjoint).congr fun m _ B ↦ ?_).mono ?_
  · have h := hessianDefect_eq h𝔤 (U := (1 : Config N (P.levelSize n m 0)))
      (fun _ _ ↦ one_mem _) (WithLp.toLp 2 (P.currentAverageField n m B))
    refine (smul_hessianDifferenceOperator_eq r _ _ _ _ rfl).trans ?_
    beta_reduce
    rw [h]
    rfl
  · rw [hessianDifferenceConst, abs_of_nonneg hr]
    have h : r * (6 * (8 * ‖halfBracketC G‖) * M₂) ≤ 48 * ‖halfBracketC G‖ * M₂ :=
      (mul_le_of_le_one_left (by positivity) hr1).trans_eq (by ring)
    norm_num
    nlinarith [mul_nonneg hM₂ (sub_nonneg.2 h)]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
