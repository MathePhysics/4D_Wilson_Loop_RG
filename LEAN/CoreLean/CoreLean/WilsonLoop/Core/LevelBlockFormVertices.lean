module

public import CoreLean.WilsonLoop.Core.LevelFormOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelGreenVertices
public import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
public import CoreLean.WilsonLoop.Core.LevelLayerCovariance

/-!
# Bloch vertices of the inverse on the bonds of the layers

Core `def:landau-operators`(iv), `eq:unit-form`, Supplement `S-sec:symbols`, `S-eq:vertex-symbols`.

## Main statements

* `eventually_bareLayerProduct_eq_and_adjoint_inverse` identifies the product of the real
  families with the compression of the layer covariance near zero, and the block term
  with the transpose of its inverse minus the identity.
* `eventually_exists_isBlochVertexFamilyAlong_bareLevelG1` inverts the operator
  `G_1⁻¹` of `Core/LevelGreenVertices.lean` using the positive Landau symbol at zero.
* `eventually_exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct` reduces the
  vertices of the inverse to those of the average and the fine Green operator.

## Implementation notes

`bareLayerProduct` uses the transpose for the unweighted scalar products. Its scalar
factors are constant along the chain. For the inverse rule the symbol at zero is
obtained directly from the block term at the trivial configuration.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- The product `a_j⁻² (L^j)⁴ Q G₁ Qᵀ` of the bare families (Core `eq:unit-form`).
The spacing is taken at index zero of the chain since every torus has `k = n+1`. -/
def bareLayerProduct (n m j : ℕ) (hj : j ≤ n)
    (z : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) :=
  let Q := bareMapFamily h𝔤 (P.levelLayerAverageAt n m j hj) z
  let F := bareMapFamily h𝔤 (P.levelG1At n m j hj) z
  ((P.chainScales n 0).spacing j ^ 2)⁻¹ • ((L : ℝ) ^ j) ^ 4 •
    Q.comp (F.comp (ContinuousLinearMap.adjoint Q))

/-- The factorisation of the first term of Core `eq:unit-form` near the trivial field,
in the regime. Both assertions concern the same pair `(exp(iz), J(exp(iz)))`. -/
theorem eventually_bareLayerProduct_eq_and_adjoint_inverse [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n, ∀ᶠ z in 𝓝 0,
      P.bareLayerProduct n m j hj z = bareMapFamily h𝔤 (P.levelLayerCovarianceAt n m j hj) z ∧
        ContinuousLinearMap.adjoint (P.bareLayerProduct n m j hj z).inverse + -1 =
          bareMapFamily h𝔤 (P.levelReFormOperatorAt (unitFormBlock h𝔤) n m j hj) z := by
  filter_upwards [eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P h n m j hj
  filter_upwards [h n m j hj] with z hz
  let V := (expField h𝔤 1 z).toConfig
  have ha := P.levelLayerCovarianceAt_eq_product n m j hj (V := V) hz.1 hz.2
  rw [P.chainScales_spacing_eq n m 0 j] at ha
  have hT := PairConcrete.Data.preservesLie_layerCovariance (S := P.levelSeq n m j hj)
    (hG := h𝔤) (d := (P.levelUnitDataAt n m j hj V).pair) hz.1 rfl rfl hz.2
  have hb := P.levelReFormOperatorAt_unitFormBlock_eq_adjoint_inverse n m j hj (V := V) hT
  unfold V at ha hb
  have he : P.bareLayerProduct n m j hj z =
      bareMapFamily h𝔤 (P.levelLayerCovarianceAt n m j hj) z := by
    simp only [bareLayerProduct, bareMapFamily, ha, map_smul]
    rfl
  refine ⟨he, ?_⟩
  rw [he, bareMapFamily, bareMapFamily, hb, map_sub,
    LinearMap.adjoint_toContinuousLinearMap, LinearMap.toContinuousLinearMap_ringInverse,
    ContinuousLinearMap.ringInverse_eq_inverse, sub_eq_add_neg]
  rfl

/-- **Inverting the layer product** (Supplement `S-sec:symbols`, `S-eq:vertex-symbols`).
The inverse at zero has symbol `f + 1` where `f` is the symbol of the block term.
This uses symmetry only at the trivial field. -/
theorem exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct (n j : ℕ) (hj : j ≤ n)
    (hz : ∀ m, P.bareLayerProduct n m j hj 0 =
      LinearMap.toContinuousLinearMap (P.levelLayerCovarianceAt n m j hj 1))
    {s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ}
    (h : IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ P.bareLayerProduct n m j hj) s) :
    ∃ t : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ z ↦ (P.bareLayerProduct n m j hj z).inverse) t := by
  obtain ⟨f, hc, hp, hf⟩ :=
    P.exists_hasFibreSymbol_extend_levelReFormOperatorAt_unitFormBlock_one n j hj
  refine ⟨_, h.inverse ?_ (g₀ := fun p ↦ f p + LinearMap.id) ?_⟩
  · refine .of_forall fun m _ ↦ ?_
    rw [hz]
    exact ((P.isUnit_levelLayerCovarianceAt_one n m j hj).map
      (Module.End.toContinuousLinearMap _)).isInvertible
  · have hs := (hf.add (HasFibreSymbol.id _ _)).isTorusSymbolAlong_of_continuousOn
      (fun ℓ hℓ p ↦ by simp only [hp ℓ hℓ p]) {0} (hc.add continuous_const).continuousOn
    refine hs.congr (fun m _ _ ↦ ?_) fun _ _ ↦ rfl
    rw [hz, ← ContinuousLinearMap.ringInverse_eq_inverse, ContinuousLinearMap.coe_ringInverse,
      LinearMap.coe_toContinuousLinearMap, P.ringInverse_levelLayerCovarianceAt_one,
      RealForm.extendHom_self, RealForm.extend_add, Module.End.one_eq_id, RealForm.extend_id]

/-- **The average of the old sequence** (Core `def:operators`(i), Supplement
`S-sec:symbols`). The stencil of the composite reads the fine field directly
on a single reference torus. At zero the symbol is that of the composite
of the level steps, multiplied by `L^(-2j)`. The construction works for every
setting (`exists_isBlochFibreFamilyAlong_bareLevelLayerAverage`). -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelLayerAverage
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ ↦ bareMapFamily h𝔤 (P.levelLayerAverageAt n m j j.is_le)) s := by
  exact .of_forall fun P n j ↦
    let ⟨s, hs⟩ := P.exists_isBlochFibreFamilyAlong_bareLevelLayerAverage n j j.is_le
    ⟨s, hs.isBlochVertexFamilyAlong⟩

/-- **The fine Green operator of the old sequence** (Core `def:landau-operators`(iv),
Supplement `S-eq:step-form`, `S-eq:vertex-symbols`). Invert the difference of
the three families of `LevelGreenVertices`, using the continuous inverse symbol
at the trivial field. The comparison with the compressed inverse only needs
to hold near zero on each torus. -/
theorem eventually_exists_isBlochVertexFamilyAlong_bareLevelG1 [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1),
      P.HasFineBondBlochFamily n fun m ↦
        bareMapFamily h𝔤 (P.levelG1At n m j j.is_le) := by
  filter_upwards [eventually_hasFineBondBlochFibres_bareLevelG1Inverse,
    eventually_retainedLandauRealAt_levelUnitDataAt_expField] with P hA hR n j
  obtain ⟨g, hc, hp, hg⟩ :=
    P.exists_hasFibreSymbol_ringInverse_levelG1InverseAt_one n j j.is_le
  refine ((hA n j j.is_le).hasFineBondBlochFamily.inverse (isShiftReading_torusSymbolRegularSet _)
    (fun m ↦ ?_) hc hp ?_).congr (.of_forall fun m ↦ ?_)
  · rw [bareMapFamily_zero]
    exact ((P.isUnit_levelG1InverseAt_one n m j j.is_le).map
      (Module.End.toContinuousLinearMap _)).isInvertible
  · simpa only [bareMapFamily_zero, ← ContinuousLinearMap.ringInverse_eq_inverse,
      ContinuousLinearMap.coe_ringInverse, LinearMap.coe_toContinuousLinearMap] using hg
  have hk := P.eventually_landauInvertible_levelUnitData_of_tendsto n m j j.is_le
    ((P.analyticFamilyAt_expField_cast n m).tendsto (P.expField_cast_zero n m))
  filter_upwards [hR n m j j.is_le, hk] with z hz hK
  rw [bareMapFamily, bareMapFamily, P.levelG1At_eq_ringInverse n m j j.is_le hz.1 hz.2 hK,
    LinearMap.toContinuousLinearMap_ringInverse, ContinuousLinearMap.ringInverse_eq_inverse]

/-- **The inverse of the layer product along the chain** (Core `def:landau-operators`(iv),
`eq:unit-form`, Supplement `S-eq:vertex-symbols`). The same inverse enters `H₁`.
The three families in the formula for the fine Green operator remain open. -/
theorem eventually_exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ, ∀ j : Fin (n + 1), ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j j.is_le)
        (fun m ↦ P.levelBondChart n m j j.is_le) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ z ↦ (P.bareLayerProduct n m j j.is_le z).inverse) s := by
  filter_upwards [eventually_bareLayerProduct_eq_and_adjoint_inverse,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelLayerAverage,
    eventually_exists_isBlochVertexFamilyAlong_bareLevelG1] with P he hQ hG n j
  obtain ⟨_, hq⟩ := hQ n j
  obtain ⟨_, hg⟩ := hG n j
  have hprod := ((hq.comp (IsBlochVertexFamilyAlong.comp hg hq.adjoint)).const_smul
    (((L : ℝ) ^ (j : ℕ)) ^ 4)).const_smul (((P.chainScales n 0).spacing j ^ 2)⁻¹)
  have hz (m : ℕ) : P.bareLayerProduct n m j j.is_le 0 =
      LinearMap.toContinuousLinearMap (P.levelLayerCovarianceAt n m j j.is_le 1) :=
    (he n m j j.is_le).self_of_nhds.1.trans (bareMapFamily_zero _ _)
  exact P.exists_isBlochVertexFamilyAlong_inverse_bareLayerProduct n j j.is_le hz hprod

end CoreLean.WilsonLoop.ZeroCouplingSetting
