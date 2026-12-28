module

public import CoreLean.LAQuadSub
public import CoreLean.LARepMove
public import CoreLean.LARepFamily

@[expose] public section

/-! # Functions of a quadruple and of a constituent function along a holomorphic family of representatives

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the third term of `eq:potential-pair` is formed at
the quadruple `q₁(t)` of the representative and with the functions `𝖪_𝔠` of the constituents at the pair `q(t)`, both
depending on the parameter `t`. `cons_term_rows` (hence `consTQ_family_analyticAt`) gives holomorphy along linear
families `w ↦ Quad.move U (v + φw)` with a function `F(w, A; 𝓗)` which may depend on the parameter `w`. We take the linear
family over `W := lieCQuadSub × E`, `φ(w, t) := w`, `v := 0`, with the function `F(t, A; 𝓗)`, which reads the second
coordinate only, and compose with `t ↦ ((P(v(t)), t), A)`, `P` a continuous linear projection onto `lieCQuadSub` and
`v(t)` the forms of `q₁(t)`, which is `Quad.move U (v(t))` (`repQuad_eq_move`). The hypothesis on `F` asks for
holomorphy at the fields of the quadruples `Quad.move U w` with `(w, A)` in an open set `O` and `t` in an open set `V`
independently: the functions of the constituents of the first two kinds are holomorphic on such products, the bounds of
their fields being taken with respect to the fixed real part.
* `cons_rep_family_analyticAt`. -/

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

/-- **A function of a quadruple and of a constituent function along a holomorphic family of representatives** (see the
module documentation). -/
theorem cons_rep_family_analyticAt {G : GaugeGroup N} {hG : G.LieInput} {X Hs Pσ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Hs] [NormedSpace ℂ Hs]
    (T : Quad (TT) N → (Hs → ℂ) → X → ℂ) (Good : Quad (TT) N → X → Prop) (fld : Quad (TT) N → X → Pσ → Hs)
    (Disc : Set Pσ) (U₀ : Config N (SequenceAverages.N0 (TT)))
    (hT : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × X)), IsOpen O' → ∀ (F : W × X → Hs → ℂ),
      (∀ p : W × X, Good (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc,
        AnalyticAt ℂ (fun q : (W × X) × Hs => F q.1 q.2) (p, fld (Quad.move U₀ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₀ : X), Good (Quad.move U₀ (0 + φ w₀)) A₀ → (w₀, A₀) ∈ O' →
      AnalyticAt ℂ (fun p : W × X => T (Quad.move U₀ (0 + φ p.1)) (F p) p.2) (w₀, A₀))
    {Z : Set (Tor (ellT S.L S.mT))} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (qf : E → RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (hU₀ : supportedConfigValue S (RetainedSmallField.fineSet S Z) U = U₀)
    (A'f : E → RetainedSmallField.XBonds S Z → Mat)
    (Kf : E → Form2 N (SequenceAverages.N0 S)) (ψf : E → Form0 N (SequenceAverages.N0 S))
    (pf : E → Form1 N (SequenceAverages.N0 S)) {V : Set E} (hV : IsOpen V)
    (hrep : ∀ t ∈ V, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (hmem : ∀ t ∈ V, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : E} (ht₀ : t₀ ∈ V) (hA : AnalyticAt ℂ A'f t₀) (hK : AnalyticAt ℂ Kf t₀) (hψ : AnalyticAt ℂ ψf t₀)
    (hp : AnalyticAt ℂ pf t₀) (F : E × X → Hs → ℂ) {O : Set (lieCQuadSub (S := TT) G hG × X)} (hO : IsOpen O)
    (hF : ∀ t ∈ V, ∀ (w : lieCQuadSub (S := TT) G hG) (A : X), (w, A) ∈ O → Good (Quad.move U₀ (w : Q4)) A →
      ∀ s ∈ Disc, AnalyticAt ℂ (fun q : (E × X) × Hs => F q.1 q.2) ((t, A), fld (Quad.move U₀ (w : Q4)) A s))
    (A₀ : X) (hO₀ : (⟨_, hmem t₀ ht₀⟩, A₀) ∈ O)
    (hgood : Good (repQuad S n mw hmw' hC (qf t₀) U (Kf t₀) (ψf t₀) (pf t₀)) A₀) :
    AnalyticAt ℂ (fun p : E × X => T (repQuad S n mw hmw' hC (qf p.1) U (Kf p.1) (ψf p.1) (pf p.1)) (F p) p.2)
      (t₀, A₀) := by
  -- the linear family over `lieCQuadSub × E`
  set W := lieCQuadSub (S := TT) G hG × E
  set φ : W →L[ℂ] Q4 := (lieCQuadSub (S := TT) G hG).subtypeL.comp (ContinuousLinearMap.fst ℂ _ E) with hφd
  have hφv : ∀ w : W, 0 + φ w = (w.1 : Q4) := fun w => by rw [zero_add]; rfl
  have hLie : ∀ w, LieCQuad G (0 + φ w) := fun w => by rw [hφv]; exact w.1.2.1
  have hSkew : ∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x := fun w μ ν x => by rw [hφv]; exact w.1.2.2 μ ν x
  set O' : Set (W × X) := {p | p.1.2 ∈ V ∧ (p.1.1, p.2) ∈ O} with hO'd
  have hO' : IsOpen O' :=
    (hV.preimage (continuous_snd.comp continuous_fst)).inter
      (hO.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  set F' : W × X → Hs → ℂ := fun p H => F (p.1.2, p.2) H with hF'd
  have hF' : ∀ p : W × X, Good (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc,
      AnalyticAt ℂ (fun q : (W × X) × Hs => F' q.1 q.2) (p, fld (Quad.move U₀ (0 + φ p.1)) p.2 s) := by
    intro p hg hp s hs
    rw [hφv] at hg ⊢
    have H := hF p.1.2 hp.1 p.1.1 p.2 hp.2 hg s hs
    have hin : AnalyticAt ℂ (fun q : (W × X) × Hs => ((q.1.1.2, q.1.2), q.2))
        (p, fld (Quad.move U₀ (p.1.1 : Q4)) p.2 s) :=
      ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).prod (analyticAt_snd.comp analyticAt_fst)).prod
        analyticAt_snd
    exact AnalyticAt.comp_of_eq H hin rfl
  -- the base point
  set w₀ : W := (⟨_, hmem t₀ ht₀⟩, t₀)
  have hmove : ∀ t ∈ V, repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t) =
      Quad.move U₀ ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
        (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) : Q4) := fun t ht => by
    rw [← hU₀]; exact repQuad_eq_move S n mw hmw' hC (qf t) U (A'f t) (hrep t ht) (Kf t) (ψf t) (pf t)
  have hg₀ : Good (Quad.move U₀ (0 + φ w₀)) A₀ := by rw [hφv, ← hmove t₀ ht₀]; exact hgood
  have H := hT φ hLie hSkew O' hO' F' hF' w₀ A₀ hg₀ ⟨ht₀, hO₀⟩
  -- the projection onto `lieCQuadSub`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lieCQuadSub (S := TT) G hG)
  set P : Q4 →L[ℂ] lieCQuadSub (S := TT) G hG :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto (lieCQuadSub (S := TT) G hG) q hq) with hPd
  have hP : ∀ x (hx : x ∈ lieCQuadSub (S := TT) G hG), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hq ⟨x, hx⟩
  have hrepE : ∀ᶠ t in nhds t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b :=
    Filter.eventually_of_mem (hV.mem_nhds ht₀) hrep
  have hv := repQuad_family_analyticAt S n mw hmw' hC qf U A'f hrepE Kf ψf pf hA hK hψ hp
  set vf : E → Q4 := fun t => (RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
    (repQuad S n mw hmw' hC (qf t) U (Kf t) (ψf t) (pf t)).p) with hvf
  have hj : AnalyticAt ℂ (fun p : E × X => (((P (vf p.1), p.1) : W), p.2)) (t₀, A₀) :=
    ((AnalyticAt.comp_of_eq (g := fun t => P (vf t)) ((P.analyticAt _).comp hv) analyticAt_fst rfl).prod
      analyticAt_fst).prod analyticAt_snd
  have e₀ : P (vf t₀) = ⟨vf t₀, hmem t₀ ht₀⟩ := hP _ (hmem t₀ ht₀)
  have hc := AnalyticAt.comp_of_eq H hj (by rw [e₀])
  refine hc.congr ((continuousAt_fst.eventually (hV.mem_nhds ht₀)).mono fun p hp => ?_)
  have ep : P (vf p.1) = ⟨vf p.1, hmem p.1 hp⟩ := hP _ (hmem p.1 hp)
  simp only [Function.comp_apply, hφv, hF'd, ep]
  rw [hmove p.1 hp]

end RetainedUnit
end CoreLean
