module

public import CoreLean.LAFamilyLin
public import CoreLean.LARepMove
public import CoreLean.LARepFamily

@[expose] public section

/-! # Functions of the quadruples of a holomorphic family of representatives

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the first three terms of `eq:potential-pair` are
formed at the quadruples `q₁(t)`. `repQuad_family_compose`: a function `Φ(q, A)` of a quadruple and a second variable
which is holomorphic along the linear family `w ↦ Quad.move U (v₀ + w)`, `w ∈ lieCQuadSub`, at the parameter of `q₁(t₀)`,
is holomorphic in `(t, A)` at `(t₀, A₀)` along `q₁(t)` (`repQuad_eq_move`, `analyticAt_quad_family`), provided the forms
`(A'(t), K(t), ψ(t), p″(t))` stay in `v₀ + lieCQuadSub` near `t₀`.
* `repQuad_family_compose`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))

/-- **A function of the quadruple along the quadruples of a holomorphic family of representatives** (see the module
documentation). -/
theorem repQuad_family_compose {G : GaugeGroup N} {hG : G.LieInput} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (Φ : Quad (TT) N → X → ℂ) {Z : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (qf : E → RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : E → RetainedSmallField.XBonds S Z → Mat) {t₀ : E}
    (hrep : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) (v₀ : Q4)
    (hmem : ∀ᶠ t in nhds t₀, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4) - v₀ ∈ lieCQuadSub (S := TT) G hG)
    (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀) (hp : AnalyticAt ℂ pf t₀)
    (A₀ : X)
    (h : AnalyticAt ℂ (fun p : lieCQuadSub (S := TT) G hG × X =>
      Φ (Quad.move (S := TT) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) (v₀ + (p.1 : Q4))) p.2)
      (⟨_, hmem.self_of_nhds⟩, A₀)) :
    AnalyticAt ℂ (fun p : E × X => Φ (repQuad S n mw hmw' hC (qf p.1) U (Kf p.1) (ψf p.1) (pf p.1)) p.2) (t₀, A₀) := by
  have hv := repQuad_family_analyticAt S n mw hmw' hC qf U A'f hrep Kf ψf pf hA hK hψ hp
  have hc := analyticAt_quad_family (G := G) (hG := hG) Φ (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
    v₀ (fun t => ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4)) hmem hv A₀ h
  refine hc.congr ((continuousAt_fst.eventually hrep).mono fun p hp => ?_)
  show Φ (Quad.move (S := TT) _ _) p.2 = Φ (repQuad S n mw hmw' hC (qf p.1) U (Kf p.1) (ψf p.1) (pf p.1)) p.2
  exact congrArg (fun q => Φ q p.2) (repQuad_eq_move S n mw hmw' hC (qf p.1) U (A'f p.1) hp (Kf p.1) (ψf p.1)
    (pf p.1)).symm

end RetainedUnit
end CoreLean
