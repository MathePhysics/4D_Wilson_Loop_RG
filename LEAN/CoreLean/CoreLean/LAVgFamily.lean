module

public import CoreLean.LAPairHolo
public import CoreLean.LARepFamily2
public import CoreLean.LARestrForms

@[expose] public section

/-! # The potentials `V_g` and `V_J` along a holomorphic family of representatives

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the first two terms of `eq:potential-pair` are
`V_g` and `V_J` of `lem:remainder-local` at the quadruple `q₁(t)` of the representative. `lem:remainder-local`(ii) gives
their holomorphy along linear families `w ↦ Quad.move U (v + φw)` jointly with `A`; with `W := lieCQuadSub`, `φ` its
inclusion and `v := 0`, `repQuad_family_compose` carries it to `(t, A) ↦ V(q₁(t), A)` as soon as the forms of `q₁(t)` lie
in `lieCQuadSub` near `t₀` (`repQuad_restr_mem`) and depend holomorphically on `t`. The hypothesis `hHol` is the conjunct (ii) of
`remainder_local` at fixed `Y`, `cset`, `bset`, with its admissibility and its radius left general.
* `VgVJ_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))

/-- **`V_g` and `V_J` along a holomorphic family of representatives** (see the module documentation). -/
theorem VgVJ_family_analyticAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (Adm : Quad (TT) N → Prop) (r : ℝ)
    (hHol : ∀ (U : Config N (SequenceAverages.N0 (TT))) (v : Q4)
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ w₀ : W, Adm (Quad.move U (v + φ w₀)) →
      ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₀‖ < r →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
        cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n)
        (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀))
    {Z : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (qf : E → RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : E → RetainedSmallField.XBonds S Z → Mat) {t₀ : E}
    (hrep : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S))
    (hmem : ∀ᶠ t in nhds t₀, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG)
    (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀) (hp : AnalyticAt ℂ pf t₀)
    (hadm : Adm (repQuad S n mw hmw' hC (qf t₀) U (Kf t₀) (ψf t₀) (pf t₀)))
    (A₀ : Form1 N (nn (hS S) S.mT S.k n)) (hA₀ : ‖(g : ℂ) • A₀‖ < r) :
    AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      cset bset rM g (yUnion S n) (repQuad S n mw hmw' hC (qf p.1) U (Kf p.1) (ψf p.1) (pf p.1)) Y p.2) (t₀, A₀) ∧
    AnalyticAt ℂ (fun p : E × Form1 N (nn (hS S) S.mT S.k n) => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n)
      (repQuad S n mw hmw' hC (qf p.1) U (Kf p.1) (ψf p.1) (pf p.1)) Y p.2) (t₀, A₀) := by
  have hmem0 : ∀ᶠ t in nhds t₀, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4) - 0 ∈ lieCQuadSub (S := TT) G hG :=
    hmem.mono fun t ht => by rw [sub_zero]; exact ht
  have hLie : ∀ w : lieCQuadSub (S := TT) G hG, LieCQuad (S := TT) G (0 + (lieCQuadSub (S := TT) G hG).subtypeL w) :=
    fun w => by rw [zero_add]; exact w.2.1
  have hSkew : ∀ (w : lieCQuadSub (S := TT) G hG) μ ν x, (0 + (lieCQuadSub (S := TT) G hG).subtypeL w).2.1 μ ν x =
      -(0 + (lieCQuadSub (S := TT) G hG).subtypeL w).2.1 ν μ x :=
    fun w μ ν x => by rw [zero_add]; exact w.2.2 μ ν x
  have hadm' : Adm (Quad.move (S := TT) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      (0 + (lieCQuadSub (S := TT) G hG).subtypeL ⟨_, hmem0.self_of_nhds⟩)) := by
    rw [zero_add]
    have e := repQuad_eq_move S n mw hmw' hC (qf t₀) U (A'f t₀) hrep.self_of_nhds (Kf t₀) (ψf t₀) (pf t₀)
    rw [e] at hadm
    simpa only [Submodule.subtypeL_apply, sub_zero] using hadm
  obtain ⟨h1, h2⟩ := hHol (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) 0
    (lieCQuadSub (S := TT) G hG).subtypeL hLie hSkew ⟨_, hmem0.self_of_nhds⟩ hadm' A₀ hA₀
  exact ⟨repQuad_family_compose S n mw hmw' hC (G := G) (hG := hG)
      (fun q A => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q Y A)
      qf U A'f hrep Kf ψf pf 0 hmem0 hA hK hψ hp A₀ h1,
    repQuad_family_compose S n mw hmw' hC (G := G) (hG := hG)
      (fun q A => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q Y A)
      qf U A'f hrep Kf ψf pf 0 hmem0 hA hK hψ hp A₀ h2⟩

end RetainedUnit
end CoreLean
