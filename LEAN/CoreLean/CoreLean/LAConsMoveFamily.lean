module

public import CoreLean.LAQuadSub
public import CoreLean.LocalUnitsUnits
public import CoreLean.P3B8
public import CoreLean.BGA5
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # Functions of a quadruple, a constituent function, and a transported function along a holomorphic family

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the fourth term of `eq:potential-pair` is formed at
the quadruple of the critical pair, `Quad.move U₀ (v(t))` with `v(t) = (F(t), 0, 0, p(t))`, with the functions `𝖪_□` of
the cubes at the critical pair, and at the transported function `A^T(t, A)`; all three depend holomorphically on the
parameter `t` (`chart_critical_family_analyticAt`, `critK_family_analyticAt`, `chart_transport_family_analyticAt`). As in
`cons_rep_family_analyticAt`, the linear family is taken over `W := lieCQuadSub × (E × X)`, `φ(w, p) := w`, with the
function `F(t; 𝓗)` reading the parameter, and composed with `(t, A) ↦ ((P(v(t)), (t, A)), A^T(t, A))`.
* `cons_move_family_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **A function of a moved quadruple, a constituent function, and a transported function along a holomorphic family**
(see the module documentation). -/
theorem cons_move_family_analyticAt {G : GaugeGroup N} {hG : G.LieInput} {X : Type} {Hs Pσ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Hs] [NormedSpace ℂ Hs]
    (T : Quad S N → (Hs → ℂ) → X → ℂ) (Good : Quad S N → X → Prop) (fld : Quad S N → X → Pσ → Hs)
    (Disc : Set Pσ) (U₀ : Config N (SequenceAverages.N0 S))
    (hT : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4),
      (∀ w, LieCQuad G (0 + φ w)) → (∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x) →
      ∀ (O' : Set (W × X)), IsOpen O' → ∀ (F : W × X → Hs → ℂ),
      (∀ p : W × X, Good (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc,
        AnalyticAt ℂ (fun q : (W × X) × Hs => F q.1 q.2) (p, fld (Quad.move U₀ (0 + φ p.1)) p.2 s)) →
      ∀ (w₀ : W) (A₀ : X), Good (Quad.move U₀ (0 + φ w₀)) A₀ → (w₀, A₀) ∈ O' →
      AnalyticAt ℂ (fun p : W × X => T (Quad.move U₀ (0 + φ p.1)) (F p) p.2) (w₀, A₀))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (vf : E → Q4) {V : Set E} (hV : IsOpen V) (hmem : ∀ t ∈ V, vf t ∈ lieCQuadSub (S := S) G hG)
    {t₀ : E} (ht₀ : t₀ ∈ V) (hvf : AnalyticAt ℂ vf t₀) (Af : E × X → X) {A₀ : X} (hAf : AnalyticAt ℂ Af (t₀, A₀))
    (F : E → Hs → ℂ) {O : Set (lieCQuadSub (S := S) G hG × X)} (hO : IsOpen O)
    (hF : ∀ t ∈ V, ∀ (w : lieCQuadSub (S := S) G hG) (A : X), (w, A) ∈ O → Good (Quad.move U₀ (w : Q4)) A →
      ∀ s ∈ Disc, AnalyticAt ℂ (fun q : E × Hs => F q.1 q.2) (t, fld (Quad.move U₀ (w : Q4)) A s))
    (hO₀ : (⟨_, hmem t₀ ht₀⟩, Af (t₀, A₀)) ∈ O) (hgood : Good (Quad.move U₀ (vf t₀)) (Af (t₀, A₀))) :
    AnalyticAt ℂ (fun p : E × X => T (Quad.move U₀ (vf p.1)) (F p.1) (Af p)) (t₀, A₀) := by
  -- the linear family over `lieCQuadSub × (E × X)`
  set φ : (lieCQuadSub (S := S) G hG × (E × X)) →L[ℂ] Q4 := (lieCQuadSub (S := S) G hG).subtypeL.comp (ContinuousLinearMap.fst ℂ _ (E × X)) with hφd
  have hφv : ∀ w : (lieCQuadSub (S := S) G hG × (E × X)), 0 + φ w = (w.1 : Q4) := fun w => by rw [zero_add]; rfl
  have hLie : ∀ w, LieCQuad G (0 + φ w) := fun w => by rw [hφv]; exact w.1.2.1
  have hSkew : ∀ w μ ν x, (0 + φ w).2.1 μ ν x = -(0 + φ w).2.1 ν μ x := fun w μ ν x => by rw [hφv]; exact w.1.2.2 μ ν x
  set O' : Set ((lieCQuadSub (S := S) G hG × (E × X)) × X) := {p | p.1.2.1 ∈ V ∧ (p.1.1, p.2) ∈ O} with hO'd
  have hO' : IsOpen O' :=
    (hV.preimage (continuous_fst.comp (continuous_snd.comp continuous_fst))).inter
      (hO.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  set F' : (lieCQuadSub (S := S) G hG × (E × X)) × X → Hs → ℂ := fun p H => F p.1.2.1 H with hF'd
  have hF' : ∀ p : (lieCQuadSub (S := S) G hG × (E × X)) × X, Good (Quad.move U₀ (0 + φ p.1)) p.2 → p ∈ O' → ∀ s ∈ Disc,
      AnalyticAt ℂ (fun q : ((lieCQuadSub (S := S) G hG × (E × X)) × X) × Hs => F' q.1 q.2) (p, fld (Quad.move U₀ (0 + φ p.1)) p.2 s) := by
    intro p hg hp s hs
    rw [hφv] at hg ⊢
    have H := hF p.1.2.1 hp.1 p.1.1 p.2 hp.2 hg s hs
    have hin : AnalyticAt ℂ (fun q : ((lieCQuadSub (S := S) G hG × (E × X)) × X) × Hs => (q.1.1.2.1, q.2))
        (p, fld (Quad.move U₀ (p.1.1 : Q4)) p.2 s) :=
      (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))).prod analyticAt_snd
    exact AnalyticAt.comp_of_eq H hin rfl
  -- the base point
  have hg₀ : Good (Quad.move U₀ (0 + φ ((⟨_, hmem t₀ ht₀⟩, (t₀, A₀)) : (lieCQuadSub (S := S) G hG × (E × X))))) (Af (t₀, A₀)) := by
    rw [hφv]; exact hgood
  have H := hT φ hLie hSkew O' hO' F' hF' ((⟨_, hmem t₀ ht₀⟩, (t₀, A₀)) : (lieCQuadSub (S := S) G hG × (E × X))) (Af (t₀, A₀)) hg₀ ⟨ht₀, hO₀⟩
  -- the projection onto `lieCQuadSub`
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lieCQuadSub (S := S) G hG)
  set P : Q4 →L[ℂ] lieCQuadSub (S := S) G hG :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto (lieCQuadSub (S := S) G hG) q hq) with hPd
  have hP : ∀ x (hx : x ∈ lieCQuadSub (S := S) G hG), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hq ⟨x, hx⟩
  have hj : AnalyticAt ℂ (fun p : E × X => (((P (vf p.1), p) : (lieCQuadSub (S := S) G hG × (E × X))), Af p)) (t₀, A₀) :=
    ((AnalyticAt.comp_of_eq (g := fun t => P (vf t)) ((P.analyticAt _).comp hvf) analyticAt_fst rfl).prod
      analyticAt_id).prod hAf
  have e₀ : P (vf t₀) = ⟨vf t₀, hmem t₀ ht₀⟩ := hP _ (hmem t₀ ht₀)
  have hc := AnalyticAt.comp_of_eq H hj (by rw [e₀])
  refine hc.congr ((continuousAt_fst.eventually (hV.mem_nhds ht₀)).mono fun p hp => ?_)
  have ep : P (vf p.1) = ⟨vf p.1, hmem p.1 hp⟩ := hP _ (hmem p.1 hp)
  simp only [Function.comp_apply, hφv, hF'd, ep]

end RetainedUnit
end CoreLean
