module

public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The family of pairs of an argument of an operation

Core, `prop:membership-operation`: the pairs from the real pairs to an argument, over the gauge field at which the chain of an operation is centred.

* `OperationSetting.IsArgumentChain`, `OperationSetting.IsArgumentFamily`.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages RetainedVariational Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationSetting

variable (S : OperationSetting G K T f c ϖ a C n)

/-- **The chain of an argument of an operation** (Core, `prop:membership-operation`): the stages of the chain on the domain `Y` of the pair, the centres of the boxes, and the gauge field at which the chain is centred, with its regularity, without the pair itself. The fields `fc`
of the treated components are those of a point of the operation. -/
structure IsArgumentChain (Cb : ℝ) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) : Prop where
  stage : ∀ D ∈ 𝒟, S.A.IsPieceStage D ∧ D.Y = Yp
  /-- The fields of a component in the domain of the second link are those of a point of the operation, and the gauge field at which the chain is centred is the new background of this point on the bonds of the component (Core, `lem:label-data-background`, `prop:chain-real`). -/
  component : ∀ D ∈ 𝒟, ∀ X (hX : X ∈ S.ξ.treated), X ⊆ D.Y₂ → ∃ x V w, S.IsComponentPoint hX x V w (fc X) ∧
    EqOnBondsIn ((C.pi n S.t.1.label.ord_le).unionSites X) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig
  /-- The terms of the operators of the parameter fields read the second entry of a pair only, and the torus is large (Core, `prop:parameter-field`, `thm:r-operation`). -/
  pairFunction : S.A.E.IsPairFunction
  /-- The walks of the third field read the current at their last cube (Core, `prop:parameter-field`(i)). -/
  readsCurrent : S.A.E.label.ReadsCurrent
  torus : 10 * C.L ^ C.eM < C.L ^ C.mT
  /-- The boxes in the domain of the pair have the centres at the average of the gauge field, with the radius `C_b ρ_{1,n}` of the outer variables (Core, `prop:first-configuration`, before `def:box-pair`). -/
  box : ∀ X ∈ S.ξ.treated, X ⊆ Yp → S.A.centre.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (Cb * S.Φ.ρ.ρ₁ n)
    (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base)
  /-- The chain is formed at the real background of the operation (Core, `prop:chain-real`). -/
  centre : ∀ D ∈ 𝒟, S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated fc)
  /-- The gauge field is regular on the part of the domain in `W⁺ ∪ 𝒵`, on which the first link reads it (Core, `def:chain-base`(i), `lem:local-reference`). -/
  regular : SupportField.restrict ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) (S.A.centre.chainOf S.ξ.treated fc).base ∈
    regularFields (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.supportPlus ∪ S.t.1.label.treatedRegion S.ξ.treated)) B.hG (Cb * S.Φ.ρ.ρ₁ n)
  /-- The gauge field is in the axial gauge of the new sequence (Core, `def:chain-base`(i)). -/
  axial : ∀ D ∈ 𝒟, ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X, ∀ m < (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x,
    (TransportRule.mean C.toScales S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG).chainStep S.A.𝔫.cubeTest.hr
      ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1) m x = 1
  /-- The fields of the boxes at the centre are the values `V^r_Λ[U]` and `V₀[U]` of the box at the gauge field (Core, `prop:first-configuration`, `prop:second-configuration`). -/
  boxField : ∀ X ∈ S.ξ.treated, X ⊆ Yp → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, S.A.centre.chain.boxField.toConfig b.1 b.2 =
    S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig b.1 b.2
  cutReference : ∀ X ∈ S.ξ.treated, X ⊆ Yp → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, S.A.centre.chain.cutReference.toComplex n b.1 b.2 =
    S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig n b.1 b.2
  /-- The half boxes of all treated components are regular at the field of the chain: the functions `Π_X` of the term do not vanish at its fields (Core, `prop:membership-operation`, `def:box-fluctuation`(v)). -/
  halfRegular : ∀ X ∈ S.ξ.treated, S.t.1.label.IsBoxHalfRegular (S.op n) X S.A.𝔫 (S.A.centre.chainOf S.ξ.treated fc).oldField
  /-- The domain of the term is not empty (Core, `def:density`). -/
  nonempty : S.A.D.Nonempty

/-- **A family of pairs from the real pairs to an argument of an operation** (Core, `prop:membership-operation`): the pairs lie in `𝔈_n(Y; θρ)` for the new sequence, over the gauge field at which the chain is centred, and the fields `fc`
of the treated components are those of a point of the operation. -/
structure IsArgumentFamily (Cb : ℝ) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
    (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) : Prop extends S.IsArgumentChain Cb 𝒟 Yp fc where
  order : p.j = n
  domains : ∀ i, p.Ω i = C.toScales.toTorus ((S.A.h𝒳.chainNewSeq S.A.hL).Ω i)
  /-- The pair is a pair on `Y ∩ W` (Core, `def:label`), with the part of `Y` in the treated components, and it is continued by its gauge field. -/
  set : p.X = C.toScales.toTorus ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))
  off : ∀ z, ∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)),
    (Pz z).Ub b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig b.1 b.2
  gauge : p.U = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig.cast S.Φ.D₀.size_eq_N0
  at_I : Pz Complex.I = p
  fixed : ∀ z, (Pz z).j = p.j ∧ (Pz z).Ω = p.Ω ∧ (Pz z).X = p.X ∧ (Pz z).U = p.U
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ ((Pz z).Ub μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ (∀ μ x, AnalyticAt ℂ (fun z ↦ (Pz z).J μ x) (y * Complex.I)) ∧ FormsAnalyticAt p.X Fz (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, (Pz x).IsReal G ∧ FormsReal G p.X (Fz x)
  mem : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (Pz (y * Complex.I), Fz (y * Complex.I)) ∈ formedSet S.Φ.Q₀ S.Φ.ρ S.Φ.roots .strict

end OperationSetting

end CoreLean.WilsonLoop

end
