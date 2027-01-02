module

public import CoreLean.WilsonLoop.Core.OperationJointForm

/-!
# The frames of a stage at one point

Core, `def:chain-entries`, `def:chain-fields`, `prop:parameter-field`, `prop:membership-operation`: at a point with the properties of the first two links and a good second frame, the three fields of a stage are defined with small data, and the frames are those of the pairs of the chain.

* `OperationSetting.isPieceFrame_of_isGoodFrame`: **the frames and the bounds on the data at one point**.
-/

@[expose] public section

open Filter Finset Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes PairConcrete RetainedSmallField SequenceIndex ParamExp Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The frames and the bounds on the data at one point of the polydisc** (Core, `def:chain-entries`, `def:chain-fields`, `prop:parameter-field`), for a point with the properties of the first two links and a good second frame. -/
theorem OperationSetting.isPieceFrame_of_isGoodFrame {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G} {D : S.t.1.label.ChainDomains} {ν : LinkNumbers (N := N)} {m : S.LinkMaps}
    {b₀ ε t tΛ τ₀ ς : ℝ} (hb₀ : 16 ≤ b₀) {B₀ : FlowBase N C.toScales} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : Form1 N C.size} {u : S.A.TermPiecePoint} {s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ} (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁))
    (h : S.IsLinkPoint fc D ν m b₀ ε t tΛ τ₀ ς B₀ g 𝔄 u s) (hf : u.f = fc) (hbase : ∀ μ x, u.F.config μ x ∈ G.complexified) {v k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h₂ : S.IsSecondFrameAt u D s v k (u.pieceFrames D s).second) (hg : S.IsGoodFrame u D (u.pieceFrames D s).second) : u.IsPieceFrame D s := by
  refine { frames := ?_, small := fun a' ha' ↦ ?_, base_mem := fun b _ ↦ hbase b.1 b.2, first_mem := fun b _ ↦ h.frame_mem b.1 b.2, second_mem := fun b _ ↦ hg.mem_complexified b.1 b.2 }
  · subst hf
    exact ⟨fun b _ ↦ congrFun (congrFun h.frame_config b.1) b.2, fun b _ ↦ h.frame_entry b.1 b.2, fun b _ ↦ congrFun (congrFun h₂.config_eq b.1) b.2, fun b _ ↦ h₂.entry_eq b.1 b.2⟩
  · have ha₁ : 1 ≤ a' := by
      rcases ha' with h' | h'
      · rw [h']
        norm_num
      · exact h'.ge
    have ha₂ : a' ≤ 16 := by
      rcases ha' with h' | h'
      · exact h'.le
      · rw [h']
        norm_num
    exact ⟨(h.first a' ha₁ (ha₂.trans hb₀)).1.of_shrink, (h.first a' ha₁ (ha₂.trans hb₀)).2, (h.second a' ha₁ (ha₂.trans hb₀)).1.of_shrink, (h.second a' ha₁ (ha₂.trans hb₀)).2, hg.defined s hs,
      ParameterFamilies.IsSmallSource.of_factor_le (a := 16) (a' := a') (hg.small s hs) ha₂⟩

end CoreLean.WilsonLoop

end
