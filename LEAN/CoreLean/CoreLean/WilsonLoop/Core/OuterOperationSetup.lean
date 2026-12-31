module

public import CoreLean.WilsonLoop.Core.OperationSecondLink
public import CoreLean.WilsonLoop.Core.OuterOperationLocal
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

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
abbrev outerSites : Finset (Site C.size) := S.D.Y₁ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)
abbrev common := S.A.h𝒳.commonSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁
/-- The sites of the second link in the domain of the pair. -/
abbrev pairSites₂ : Finset (Site C.size) := S.setting₂.X ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated)
/-- The gauge field of the centre on the sites of the second link. -/
abbrev base₂ : SupportField G S.setting₂.X := SupportField.restrict S.setting₂.X S.centre.base
abbrev realField : Config N C.size := (S.base₂.extend 1).toConfig

/-- The third configuration, formed with the fixed centre. -/
abbrev config₁ (z : ℂ) : Config N C.size := S.A.h𝒳.thirdConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ S.Y₂ S.Y₃ S.centre (S.args z)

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

/-! ### The domain of the pair -/

/-- The sites of the second link in the support lie in the domain of the pair. -/
theorem pairSites₂_subset (hg : S.A.IsPieceGeometry) : S.pairSites₂ ⊆ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) := by
  obtain ⟨-, -, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1
  have h : S.setting₂.X ⊆ (C.pi n S.ℓ.ord_le).unionSites S.Yp := by
    rw [← (S.h𝒟 S.D S.hD).2]
    exact Finset.inter_subset_left.trans (hD₂₃.trans (((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _).trans hD₃))
  exact Finset.inter_subset_inter_right h

theorem toTorus_pairSites₂_subset (hg : S.A.IsPieceGeometry) : C.toScales.toTorus S.pairSites₂ ⊆ S.p.X := by
  rw [S.hpX]
  exact C.toScales.toTorus_mono (S.pairSites₂_subset hg)

/-- A bond lies in the domain of the pair on the torus, if it lies there on the lattice of the label. -/
theorem cast_mem_bondsOf_pair_iff {b : Fin 4 × Site C.size} : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1 ↔
    b ∈ bondsIn ((C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated)) := by
  rw [S.hpX]
  exact cast_mem_bondsOf_fineSet_iff (S.Φ.D₀.ef_preimage_toTorus _)

/-- A bond of the second link in the domain of the pair is a bond of `pairSites₂`. -/
theorem mem_bondsIn_pairSites₂ {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn S.setting₂.X)
    (h : b ∈ bondsIn ((C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated))) : b ∈ bondsIn S.pairSites₂ := by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  obtain ⟨h₃, h₄⟩ := mem_bondsIn.1 h
  exact mem_bondsIn.2 ⟨Finset.mem_inter.2 ⟨h₁, (Finset.mem_inter.1 h₃).2⟩, Finset.mem_inter.2 ⟨h₂, (Finset.mem_inter.1 h₄).2⟩⟩

/-- The form of the base which the pair carries, at a bond of the domain of the pair. -/
theorem castBase_apply (F : Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) {b : Fin 4 × Site C.size} (hb : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1) :
    Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) F) b.1 b.2 = F b.1 (b.2.cast S.Φ.D₀.size_eq_N0) := by
  have h := Form1.cast_apply_cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) F) b.1 (b.2.cast S.Φ.D₀.size_eq_N0)
  rw [Site.cast_cast_symm] at h
  rw [h]
  exact Form1.restrictOn_apply_of_mem F (σ := b.1) (w := b.2.cast S.Φ.D₀.size_eq_N0) hb

/-- Outside the domain of the pair this form is zero. -/
theorem castBase_apply_of_notMem (F : Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) {b : Fin 4 × Site C.size} (hb : b.2.cast S.Φ.D₀.size_eq_N0 ∉ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1) :
    Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) F) b.1 b.2 = 0 := by
  have h := Form1.cast_apply_cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) F) b.1 (b.2.cast S.Φ.D₀.size_eq_N0)
  rw [Site.cast_cast_symm] at h
  rw [h]
  exact Form1.restrictOn_apply_of_notMem F (σ := b.1) (w := b.2.cast S.Φ.D₀.size_eq_N0) hb

/-- Outside the domain of the pair the argument of the second link is the gauge field. -/
theorem SecondLink.argument_eq_realField (L : S.SecondLink) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn S.setting₂.X) (h : b ∉ bondsIn S.pairSites₂) :
    L.argument (y * Complex.I) b.1 b.2 = S.realField b.1 b.2 := by
  have h₁ : (S.v (y * Complex.I)).F.pairConfig b.1 b.2 = S.centre.base.toConfig b.1 b.2 := S.hpoff _ b fun h' ↦ h (S.mem_bondsIn_pairSites₂ hb h')
  rw [L.argument_eq y hy] at h₁
  exact h₁.trans (SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1 b hb).symm

/-- The allowance of the excess. -/
def excess (Q : OuterConstants) (κ σ ϱd s : Site C.size → ℝ) (x : Site C.size) : ℝ :=
  let q := S.common.spacingAt x / S.setting₂.D.spacingAt x
  8 * (4 * (Q.C₀ * κ x) + q * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x) + ϱd x) + q ^ 2 * (5125 * N * ((K.m.Cfl + K.m.Cβ K.ν.βd) * σ x)) + 2 * 4 * s x

end OperationFamily

end CoreLean.WilsonLoop

end
