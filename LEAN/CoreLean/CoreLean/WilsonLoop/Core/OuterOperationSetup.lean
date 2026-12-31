module

public import CoreLean.WilsonLoop.Core.OperationSecondLink
public import CoreLean.WilsonLoop.Core.OuterOperationLocal

/-!
# The data of the outer family for an operation

Core, `prop:chain-excess`, `prop:chain-membership`(iii): the sets, the sequences, and the fields in the hypotheses of `MinimiserConstants.IsMinimalOrbit.exists_outerFamilyOn` for an operation.

* `OperationFamily.OuterConstants`: the constants of that theorem.
* `OperationFamily.SecondLink.flow`: the argument of the collar flow of the second link.
* `OperationFamily.excess`: the allowance of the excess.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

abbrev ops : OperationParams := (S.op S.n).toOperationParams
abbrev Y₂ : Finset (Site C.size) := (C.pi S.n S.ℓ.ord_le).unionSites S.D.Y₂
abbrev Y₃ : Finset (Site C.size) := (C.pi S.n S.ℓ.ord_le).unionSites S.D.Y₃
/-- The part of the support outside the old region, and the common sequence of the second and the third link. -/
abbrev outerSites : Finset (Site C.size) := S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.supportPlus)
abbrev common := S.A.h𝒳.commonSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁
/-- The gauge field of the centre on the sites of the second link. -/
abbrev base₂ : SupportField G S.setting₂.X := SupportField.restrict S.setting₂.X S.centre.base
abbrev realField : Config N C.size := (S.base₂.extend 1).toConfig

/-- The third configuration, formed with the fixed centre. -/
abbrev config₁ (z : ℂ) : Config N C.size := S.A.h𝒳.thirdConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.supportPlus S.D.Y₁ S.Y₂ S.Y₃ S.centre (S.args z)

theorem config₁_eq (z : ℂ) : S.config₁ z = S.config z := (S.config_eq z).symm ▸ rfl

/-- The constants of `MinimiserConstants.IsMinimalOrbit.exists_outerFamilyOn`. -/
structure OuterConstants where
  δ : ℝ
  C₀ : ℝ
  Cm : ℝ
  Cd : ℝ
  A₀ : ℝ
  c : ℝ
  ϱ : ℝ
  rF : ℝ
  Am : ℝ
  Bm : ℝ
  Kg : ℝ
  pos : 0 < δ ∧ 0 ≤ C₀ ∧ 0 ≤ Cm ∧ 0 ≤ Cd ∧ 1 ≤ A₀ ∧ 0 < c ∧ 0 < rF ∧ 1 ≤ Am ∧ 1 ≤ Bm ∧ 0 < Kg

namespace SecondLink

variable {S} (L : S.SecondLink)

/-- The argument of the collar flow, and the configuration of the argument over it. -/
abbrev flow (z : ℂ) : FlowArgument N C.toScales := ⟨(L.J z).toFlowBase, L.𝒜 z, L.E z⟩
abbrev argument (z : ℂ) : Config N C.size := expMul (C.spacing 0 : ℂ) (L.𝔄 z) (L.flow z).config
end SecondLink

/-- The allowance of the excess. -/
def excess (Q : OuterConstants) (κ σ ϱd s : Site C.size → ℝ) (x : Site C.size) : ℝ :=
  let q := S.common.spacingAt x / S.setting₂.D.spacingAt x
  8 * (4 * (Q.C₀ * κ x) + q * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) + ϱd x) + q ^ 2 * (5125 * N * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x)) + 2 * 4 * s x

end OperationFamily

end CoreLean.WilsonLoop

end
