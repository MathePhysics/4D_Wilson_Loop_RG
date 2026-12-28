module

public import CoreLean.IntHolo
public import CoreLean.CubeTerms2

@[expose] public section

/-! # `lem:cube-terms`(i): the holomorphy of the term of a box

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(i): "`𝖼^Z_𝖥` … is a holomorphic function of `𝓗` and of the form
`A'` of the representative at a fixed real part", with the proof: "The integrand is holomorphic in `𝐀'_t`, `δ𝐀`, and
`A'`, by Lemmata `lem:box-data`(i) and `lem:box-function`(i), and it is continuous in `t`."

The integrand `D𝖥(P(Φ(𝔥, t𝐀')))[P(D_AΦ(𝔥, t𝐀')[δ𝐀])]`, with `Φ = B^Z` analytic jointly in `(𝔥, 𝐀)` at `(𝔥, t𝐀')` and
`𝖥` analytic at `P(Φ(𝔥, t𝐀'))`, is analytic jointly in `(t, 𝔥, 𝐀', δ𝐀)` (`integrand_analyticAt`): near the point
the partial derivative `D_AΦ` is `DΦ ∘ inr`, analytic as the derivative of an analytic map, and the application of an
analytic family of linear maps to an analytic vector is analytic. Then the integral over `t ∈ [0, 1]` is holomorphic
in `(𝔥, 𝐀', δ𝐀)` (`boxInt_differentiableAt`, by `IntHolo.differentiableAt_integral_of_analyticAt`).
* `analyticAt_clm_apply`, `integrand_analyticAt`, `boxInt_differentiableAt`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- The application of an analytic family of linear maps to an analytic vector is analytic. -/
theorem analyticAt_clm_apply {D X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (a : D → X →L[ℂ] Y) (b : D → X) (p : D)
    (ha : AnalyticAt ℂ a p) (hb : AnalyticAt ℂ b p) : AnalyticAt ℂ (fun q => a q (b q)) p :=
  AnalyticAt.comp (g := fun r : (X →L[ℂ] Y) × X => (ContinuousLinearMap.id ℂ (X →L[ℂ] Y)) r.1 r.2)
    (f := fun q => (a q, b q)) ((ContinuousLinearMap.id ℂ (X →L[ℂ] Y)).analyticAt_bilinear (a p, b p))
    (ha.prod hb)

/-- **The integrand is analytic** (see the module documentation). -/
theorem integrand_analyticAt {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (Φ : E × E → V) (P : V →L[ℂ] W) (F : W → ℂ) (h₀ A₀ δA₀ : E) (s₀ : ℂ)
    (hΦ : AnalyticAt ℂ Φ (h₀, s₀ • A₀)) (hF : AnalyticAt ℂ F (P (Φ (h₀, s₀ • A₀)))) :
    AnalyticAt ℂ (fun p : ℂ × (E × E × E) =>
      fderiv ℂ F (P (Φ (p.2.1, p.1 • p.2.2.1))) (P (fderiv ℂ (fun A => Φ (p.2.1, A)) (p.1 • p.2.2.1) p.2.2.2)))
      (s₀, (h₀, A₀, δA₀)) := by
  set ψ : ℂ × (E × E × E) → E × E := fun p => (p.2.1, p.1 • p.2.2.1) with hψ
  have hψa : ∀ p, AnalyticAt ℂ ψ p := fun p =>
    (analyticAt_fst.comp analyticAt_snd).prod
      (analyticAt_fst.smul (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
  have hψ0 : ψ (s₀, (h₀, A₀, δA₀)) = (h₀, s₀ • A₀) := rfl
  -- the function with the full derivative
  set g : ℂ × (E × E × E) → ℂ := fun p =>
    fderiv ℂ F (P (Φ (ψ p))) (P (fderiv ℂ Φ (ψ p) ((0 : E), p.2.2.2))) with hg
  have hΦψ : AnalyticAt ℂ Φ (ψ (s₀, (h₀, A₀, δA₀))) := by rw [hψ0]; exact hΦ
  have h1 : AnalyticAt ℂ (fun p => fderiv ℂ Φ (ψ p)) (s₀, (h₀, A₀, δA₀)) := hΦψ.fderiv.comp (hψa _)
  have h2 : AnalyticAt ℂ (fun p : ℂ × (E × E × E) => ((0 : E), p.2.2.2)) (s₀, (h₀, A₀, δA₀)) :=
    analyticAt_const.prod (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))
  have h3 : AnalyticAt ℂ (fun p => P (fderiv ℂ Φ (ψ p) ((0 : E), p.2.2.2))) (s₀, (h₀, A₀, δA₀)) :=
    P.analyticAt _ |>.comp (analyticAt_clm_apply _ _ _ h1 h2)
  have hFψ : AnalyticAt ℂ F (P (Φ (ψ (s₀, (h₀, A₀, δA₀))))) := by rw [hψ0]; exact hF
  have h4 : AnalyticAt ℂ (fun p => fderiv ℂ F (P (Φ (ψ p)))) (s₀, (h₀, A₀, δA₀)) :=
    AnalyticAt.comp (g := fderiv ℂ F) (f := fun p => P (Φ (ψ p))) hFψ.fderiv
      (AnalyticAt.comp (g := P) (f := fun p => Φ (ψ p)) (P.analyticAt _) (hΦψ.comp (hψa _)))
  have hgA : AnalyticAt ℂ g (s₀, (h₀, A₀, δA₀)) := analyticAt_clm_apply _ _ _ h4 h3
  -- near the point the partial derivative is the full derivative on the second factor
  refine hgA.congr ?_
  have hev : ∀ᶠ p in 𝓝 (s₀, (h₀, A₀, δA₀)), AnalyticAt ℂ Φ (ψ p) :=
    (hψa _).continuousAt.eventually (hΦψ.eventually_analyticAt)
  filter_upwards [hev] with p hp
  have hd : HasFDerivAt (fun A => Φ (p.2.1, A)) ((fderiv ℂ Φ (ψ p)).comp (ContinuousLinearMap.inr ℂ E E))
      (p.1 • p.2.2.1) := by
    have hin : HasFDerivAt (fun A : E => (p.2.1, A)) (ContinuousLinearMap.inr ℂ E E) (p.1 • p.2.2.1) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hΦd : HasFDerivAt Φ (fderiv ℂ Φ (ψ p)) (p.2.1, p.1 • p.2.2.1) := hp.differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp (g := Φ) (f := fun A : E => (p.2.1, A)) (p.1 • p.2.2.1) hΦd hin
  show fderiv ℂ F (P (Φ (ψ p))) (P (fderiv ℂ Φ (ψ p) ((0 : E), p.2.2.2))) =
    fderiv ℂ F (P (Φ (p.2.1, p.1 • p.2.2.1))) (P (fderiv ℂ (fun A => Φ (p.2.1, A)) (p.1 • p.2.2.1) p.2.2.2))
  rw [hd.fderiv]
  rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

/-- **`𝖼^Z_𝖥` is holomorphic in `(𝔥, 𝐀', δ𝐀)`** where `B^Z` is analytic at `(𝔥, t𝐀')` and `𝖥` at `B^Z(t𝐀')`,
`t ∈ [0, 1]` (see the module documentation). -/
theorem boxInt_differentiableAt {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) (h₀ A₀ δA₀ : Form1 N (SequenceAverages.N0 S))
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      boxB Q Z j hj p.1 p.2) (h₀, (t : ℂ) • A₀))
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ F (projL hG (boxB Q Z j hj h₀ ((t : ℂ) • A₀)))) :
    DifferentiableAt ℂ (fun w : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S) => boxInt Q Z hj F w.1 w.2.1 w.2.2) (h₀, A₀, δA₀) := by
  refine IntHolo.differentiableAt_integral_of_analyticAt
    (fun p : ℂ × (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S)) =>
      fderiv ℂ F (projL hG (boxB Q Z j hj p.2.1 (p.1 • p.2.2.1)))
        (projL hG (fderiv ℂ (boxB Q Z j hj p.2.1) (p.1 • p.2.2.1) p.2.2.2))) (h₀, A₀, δA₀) fun t ht => ?_
  exact integrand_analyticAt (fun p => boxB Q Z j hj p.1 p.2) (projL hG) F h₀ A₀ δA₀ (t : ℂ) (hΦ t ht) (hF t ht)

end RetainedSmallField
end CoreLean

end
