module

public import CoreLean.WilsonLoop.Core.LevelCurrentTerm
public import CoreLean.WilsonLoop.Core.LevelUnitSecondOrderVertices

/-!
# The vertices of the operator of the current term

The second term `⟨H₁ h C̃^{(2)}(B, B'), 𝐉⟩` of the form of a step (Core `eq:unit-form`) has on the
`𝔤`-valued functions the operator `a₀⁴ a_j⁻¹ S(V̄, H₁(V)ᵀ J(V))ᵀ`, with `S(V̄, w)` the pairing of
`h C̃^{(2)}(M^j(V))` with a field `w` on the bonds of the level (`levelCurrentTermAt`).  At
`V = e^{iz}` the pairings are a Bloch vertex family in the pair `(z, w)`, and `z ↦ H₁(V)ᵀ J(V)` is a
map of the fields with symbols, `H₁` being a Bloch vertex family and the current vanishing at
`z = 0`.  So the operators of the current term are a Bloch vertex family, with symbols at every pair
of labels.

## Main statements

* `ZeroCouplingSetting.bareMapFamily_levelCurrentTermAt`: the operator as a value of the family of
  the pairs `(z, w)`.
* `ZeroCouplingSetting.eventually_exists_isBlochFibreFamilyAlong_bareLevelCurrentTerm`: **the
  vertices of the operator of the current term**.

## References

Core `eq:unit-form`, `def:landau-operators`(iv).  Supplement `S-sec:symbols` ("Symbols"),
`S-eq:vertex-symbols`, `S-prop:current-terms`(c), (d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ 𝔤ᵣ) 2

/-- The pairing of `h C̃^{(2)}(M^j(e^{iz}))` with the field `Hᵀ c` of the level is, between the
reading `R` of the fine bonds at the bonds of the level and its transpose, a value of the family of
the pairs `(z, w)`, `w` the field `(H R)ᵀ c` on the fine bonds. -/
theorem levelUnitSecondOrderAt_pairingOperator_adjoint_eq (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace)
    (H : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    LinearMap.toContinuousLinearMap ((P.levelUnitSecondOrderAt n m j hj
        (expField G.lieInput_of_compactSpace 1 z).toConfig).pairingOperator (H.adjoint c)) =
      (LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj)).comp
        ((P.levelUnitSecondOrderFamily n m j hj
          fun x ↦ (z x, ((H ∘ₗ P.levelFineReading n m j hj).adjoint c).ofLp x)).comp
            (ContinuousLinearMap.adjoint
              (LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj)))) := by
  rw [levelUnitSecondOrderFamily_eq, P.toLp_adjoint_comp_levelFineReading hj H c]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [← LinearMap.adjoint_toContinuousLinearMap]

/-- **The operator of the current term as a value of the family of the pairs of fields** (Core
`eq:unit-form`), at `V = e^{iz}`, for any family `H(V)` of linear maps from the fields on the bonds
of the level to the fine `1`-forms, with the current at the spacing `1`. -/
theorem bareMapFamily_levelCurrentTermAt (hj : j ≤ n)
    (H : Config N (P.levelSize n m 0) →
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
        LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    bareMapFamily h𝔤 (fun V ↦ P.levelCurrentTermAt n m j hj V (H V)
        (LieSpace.projForm1L2 h𝔤 _ (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V))) z =
      ((P.chainScales n m).spacing 0 * ((P.chainScales n m).spacing j)⁻¹) •
        ContinuousLinearMap.adjoint
          ((LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj)).comp
            ((P.levelUnitSecondOrderFamily n m j hj fun x ↦ (z x,
              ((H (expField h𝔤 1 z).toConfig ∘ₗ P.levelFineReading n m j hj).adjoint
                (P.chainCurrentAt n m z)).ofLp x)).comp
                  (ContinuousLinearMap.adjoint
                    (LinearMap.toContinuousLinearMap (P.levelFineReading n m j hj))))) := by
  have ha := ((P.chainScales n m).spacing_pos 0).ne'
  rw [← levelUnitSecondOrderAt_pairingOperator_adjoint_eq, bareMapFamily, levelCurrentTermAt,
    P.projForm1L2_current_expField, map_smul, map_smul, map_smul, map_smul, map_smul, smul_smul,
    LinearMap.adjoint_toContinuousLinearMap]
  congr 1
  field_simp

/-- **The vertices of the operator of the current term** `a₀⁴ a_j⁻¹ S(V̄, H₁(V)ᵀ J(V))ᵀ` of the
level `j` (Core `eq:unit-form`; Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`), in
the regime, with symbols at every pair of labels. -/
theorem eventually_exists_isBlochFibreFamilyAlong_bareLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j : ℕ, ∀ hj : j ≤ n, ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochFibreFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 fun V ↦
          P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V)
            (LieSpace.projForm1L2 h𝔤 _
              (current ((P.chainScales n m).spacing 0 : ℂ) h𝔤 V))) s := by
  filter_upwards [eventually_exists_isBlochFibreFamilyAlong_bareLevelG1Minimiser] with P h n j hj
  obtain ⟨_, fH⟩ := h n j hj
  obtain ⟨_, _, hw⟩ := P.exists_isBlochFibreFieldMapAlong_adjoint_chainCurrentAt hj fH
  obtain ⟨_, fS⟩ := P.exists_isBlochFibreFamilyAlong_levelUnitSecondOrderFamily n j hj
    (RealForm.prod 𝔤ᵣ 𝔤ᵣ) (.id ℝ _)
  have fR := P.isBlochFibreFamilyAlong_levelFineReading hj
  have hR := isShiftReading_univ (ι := Fin 4) fun m ↦ (P.chainScales n m).cellNum (n + 1)
  have hS := fR.comp <|
    (fS.comp_isBlochFieldMapOn hR (IsBlochFieldMapOn.fieldPair hw)).comp hR fR.adjoint
  refine ⟨_, (hS.adjoint.const_smul ((P.chainScales n 0).spacing 0 *
    ((P.chainScales n 0).spacing j)⁻¹)).congr_of_eventuallyEq
    (.of_forall fun _ _ ↦ (LinearMap.continuous_of_finiteDimensional _).continuousAt)
    (.of_forall fun m _ ↦ .of_forall fun z ↦ ?_)⟩
  rw [bareMapFamily_levelCurrentTermAt, P.chainScales_spacing_eq n m 0 0,
    P.chainScales_spacing_eq n m 0 j]
  rfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
