module

public import CoreLean.WilsonLoop.Core.LevelBlockTermAt
public import CoreLean.WilsonLoop.Core.LevelG1MinimiserAt
public import CoreLean.WilsonLoop.Core.LevelRegularStepGamma
public import CoreLean.WilsonLoop.Core.LevelNormalisationVertices
public import CoreLean.WilsonLoop.Core.StarFormOperator

/-!
# The operator of the step at a configuration near `1`, in a free current

The operator `Γ̃^{(j)}(U, c)` on the star bonds, of the form of the step with the regular gauge
parameter (Supplement `S-prop:current-terms`(b)), is the symmetric part of `C(V)ᵀ B̃(V, c) C(V)` for
the three terms `B̃(V, c)` of Core `eq:unit-form` on the `𝔤`-valued forms of the unit lattice: the
block term `levelBlockTermAt`, the current term `levelCurrentTermAt` at the minimiser `H₁(V)`, and
the gauge fixing.

## Main definitions

* `ZeroCouplingSetting.levelRegularFormAt`: the operator of the three terms.
* `ZeroCouplingSetting.levelRegularFactorAt`: `C(V)ᵀ B̃(V, c) C(V)`.

## Main statements

* `ZeroCouplingSetting.IsRealLevelConfig.levelRegularStepGamma_eq`.

## References

* Core `eq:unit-form`, `def:unit-form`(ii), `def:unit-walks`(iii); Supplement
  `S-prop:current-terms`(b), (d).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

/-- The operator `O_β` of the symmetrised sum of the three terms is the symmetric part of that of
the sum. -/
theorem UnitFormData.starFormOperator_unitFormWith {N L m : ℕ} [NeZero (L * m)] {G : GaugeGroup N}
    (hG : G.LieInput) (d : UnitFormData N L m)
    (Bop : Module.End ℂ (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ))
    (H₁ : (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 d.S)) (c : Form1 N (SequenceAverages.N0 d.S)) :
    d.starFormOperator hG (unitFormWith d Bop H₁ c) =
      (2 : ℝ)⁻¹ • (d.starFormOperator hG (unitFormSumWith d Bop H₁ c) +
        (d.starFormOperator hG (unitFormSumWith d Bop H₁ c)).adjoint) := by
  rw [← starFormOperator_flip, ← starFormOperator_add, unitFormWith, starFormOperator,
    show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, reFormL2Operator_ofReal_smul, starFormOperator,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The operator on the star bonds of the form of Core `eq:unit-form` is the symmetric part of
`Cᵀ B̃ C`** (Core `def:unit-walks`(iii)), for the operator `B̃` of the three terms on the `𝔤`-valued
forms, at data with a real invertible average. -/
theorem UnitFormData.starGammaOf_unitFormWith {N L m : ℕ} [NeZero N] [NeZero (L * m)]
    {G : GaugeGroup N} {hG : G.LieInput} {d : UnitFormData N L m}
    (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
    {Bop : Module.End ℂ (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ)}
    {H₁ : (SequenceIndex.LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 d.S)} {c : Form1 N (SequenceAverages.N0 d.S)}
    {T T' : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (L * m)))}
    (hT : reFormL2Operator hG (unitFormBlockWith d Bop) = T)
    (hT' : reFormL2Operator hG (unitFormCurrentWith d H₁ c) = T')
    {F : Module.End ℝ (LieSpace.L2 hG d.sets.starBonds)}
    (hF : (lieFormProj hG d.proj d.sets.starBonds).adjoint ∘ₗ
      (T - (2 : ℝ) • T' + reFormL2Operator hG (unitFormGauge d)) ∘ₗ
        lieFormProj hG d.proj d.sets.starBonds = F) :
    d.starGammaOf hG (unitFormWith d Bop H₁ c) = (2 : ℝ)⁻¹ • (F + F.adjoint) := by
  rw [starGammaOf_eq_starFormOperator_of_isSymm hV isSymm_unitFormWith,
    starFormOperator_unitFormWith, ← hF, ← hT, ← hT', ← reFormL2Operator_unitFormSumWith]
  rfl

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

section Def

variable (n m j) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
  (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))

/-- **The operator of the three terms of Core `eq:unit-form`** at `V` in a free current `c`, with
the regular gauge parameter (Supplement `S-prop:current-terms`(b)). -/
def levelRegularFormAt :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  P.levelBlockTermAt n m j hj V c -
      (2 : ℝ) • P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V) c +
    P.levelReFormOperatorAt unitFormGauge n m j hj V

/-- **`C(V)ᵀ B̃(V, c) C(V)`** on the star bonds (Core `def:unit-walks`(iii)). -/
def levelRegularFactorAt :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds) :=
  (P.levelStarProjAt n m j hj V).adjoint ∘ₗ P.levelRegularFormAt n m j hj V c ∘ₗ
    P.levelStarProjAt n m j hj V

end Def

variable {P} {hj : j ≤ n}

/-- **The operator of the step with the regular gauge parameter at the data of `V`** (Core
`def:unit-walks`(iii), Supplement `S-prop:current-terms`(b)). -/
theorem IsRealLevelConfig.starGammaOf_levelUnitDataAt [ConnectedSpace G.carrier]
    {V : Config N (P.levelSize n m 0)} (h : P.IsRealLevelConfig hj V)
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hR : (P.levelUnitDataAt n m j hj V).pair.RegInvertible h𝔤 (valForm1L2 h𝔤 _ c))
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitDataAt n m j hj V).config
      (P.levelSets n m j hj).coarse) :
    (P.levelUnitDataAt n m j hj V).starGammaOf h𝔤 (stepRegularForm h𝔤 (P.levelUnitDataAt n m j hj V)
        (valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) c)) =
      (2 : ℝ)⁻¹ • (P.levelRegularFactorAt n m j hj V c +
        (P.levelRegularFactorAt n m j hj V c).adjoint) := by
  have hB := h.reFormL2Operator_unitFormBlockWith_levelUnitDataAt hR
  have hC := h.reFormL2Operator_unitFormCurrentWith_stepH1 hK c
  refine UnitFormData.starGammaOf_unitFormWith hV hB hC ?_
  rw [levelRegularFactorAt, levelRegularFormAt, levelStarProjAt_def, levelReFormOperatorAt_def]
  rfl

/-- **`Γ̃^{(j)}(U, c)` is the symmetric part of `C(V)ᵀ B̃(V, c) C(V)`** (Core `def:unit-walks`(iii),
`eq:unit-form`, Supplement `S-prop:current-terms`(b)), where the operators to invert are
invertible. -/
theorem IsRealLevelConfig.levelRegularStepGamma_eq [ConnectedSpace G.carrier]
    {U : Config N (P.chainScales n m).size} (h : P.IsRealLevelConfig hj (P.towerConfig n m U))
    (hK : (P.levelUnitDataAt n m j hj (P.towerConfig n m U)).pair.LandauInvertible
      (S := P.levelSeq n m j hj) h𝔤)
    {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hR : (P.levelUnitDataAt n m j hj (P.towerConfig n m U)).pair.RegInvertible h𝔤
      (valForm1L2 h𝔤 _ c))
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    P.levelRegularStepGamma n m j hj U c =
      (2 : ℝ)⁻¹ • (P.levelRegularFactorAt n m j hj (P.towerConfig n m U) c +
        (P.levelRegularFactorAt n m j hj (P.towerConfig n m U) c).adjoint) := by
  have hc := (P.cast_towerConfig n m U).symm
  have hV' := Eq.subst (motive := fun V ↦ IsRealUnitAverage G P.r (P.chainScales n m).L
    (P.levelUnitData n m j hj V).config (P.levelSets n m j hj).coarse) hc hV
  refine Eq.trans ?_ (h.starGammaOf_levelUnitDataAt hK hR hV')
  exact congrArg (fun V ↦ P.levelRegularStepGamma n m j hj V c) hc

end ZeroCouplingSetting

end CoreLean.WilsonLoop
