module

public import CoreLean.WilsonLoop.Core.JoinedStepFamily
public import CoreLean.WilsonLoop.Core.PairConj

@[expose] public section

/-!
# The conjugate of a joined pair

Core (`BALABAN_CORE.tex`), `prop:chain-membership`, `thm:step-density`(iii). A joined pair is the value at `i` of a family of pairs which is holomorphic at the segment
from `-i` to `i` and real at the real parameters near zero. By the identity theorem the value of the family at `\bar z` is the conjugate of its value at `z`. So the
conjugate pair is the value at `-i`, which is joined to real pairs as well, and the real part of a family of terms is defined at the joined pairs if the family is.

* `eq_on_segment`: the identity theorem on the segment.
* `JoinedToReal.conj`: the conjugate of a joined pair is joined.
* `RTermFamily.IsDefinedOnJoined.realPart`, `RTermFamily.castGrid_realPart`.
-/

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal RetainedUnit WalkFamilies ConjAlgebra

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The identity theorem on the segment** from `-i` to `i`. -/
theorem eq_on_segment {f g : ℂ → Mat} (hf : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ f (y * Complex.I)) (hg : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ g (y * Complex.I))
    (h : ∀ᶠ r : ℝ in 𝓝 0, f r = g r) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : f (y * Complex.I) = g (y * Complex.I) := by
  have hU : IsPreconnected ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have h0 : (0 : ℂ) ∈ (fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by simp⟩
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r hr => Complex.ofReal_ne_zero.2 hr⟩
  have h1 : ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = g z := ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (𝕜 := ℂ) ?_ ?_ hU h0 h1 ⟨y, hy, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩; exact hf t ht
  · rintro _ ⟨t, ht, rfl⟩; exact hg t ht

/-- The function `z ↦ f(\bar z)^*` is holomorphic where `f` is holomorphic at the conjugate point. -/
theorem analyticAt_star_star {f : ℂ → Mat} {z : ℂ} (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => star (f (star w))) (star z) := by
  have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have h2 : Tendsto (star : ℂ → ℂ) (𝓝 (star z)) (𝓝 z) := continuous_star.tendsto' _ _ (star_star z)
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ((h2.eventually h1).mono fun w hw => ?_)
  have h3 := hw.star_star
  rwa [star_star] at h3

/-- **The conjugate of a joined pair is joined** to real pairs within the class, with the same label and the same gauge field. -/
theorem JoinedToReal.conj {𝔓 : Set (PairData S N × BaseForms N S)} {p : PairData S N × BaseForms N S} (h : JoinedToReal G 𝔓 p) :
    ∃ p' : PairData S N × BaseForms N S, JoinedToReal G 𝔓 p' ∧ p'.1.j = p.1.j ∧ p'.1.Ω = p.1.Ω ∧ p'.1.X = p.1.X ∧
      p'.1.Ub = (fun μ x => conjU (p.1.Ub μ x)) ∧ p'.1.J = (fun μ x => (p.1.J μ x)ᴴ) ∧ p'.1.U = p.1.U := by
  obtain ⟨Pz, Fz, e1, e2, h1, h2, h3, h4⟩ := h
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hI : ∀ y : ℝ, star ((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I := fun y => by
    rw [star_mul', show star (y : ℂ) = (y : ℂ) from Complex.conj_ofReal y, show star Complex.I = -Complex.I from Complex.conj_I]
    push_cast; ring
  have hn : ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 := fun y hy => ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  have hs : ∀ {f : ℂ → Mat}, (∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ f (y * Complex.I)) →
      ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun w => star (f (star w))) (y * Complex.I) := fun {f} hf y hy => by
    have h5 := analyticAt_star_star (hf _ (hn y hy))
    rwa [hI, neg_neg] at h5
  have hr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
  have eI : star (((-1 : ℝ) : ℂ) * Complex.I) = Complex.I := by rw [hI]; push_cast; ring
  refine ⟨_, JoinedToReal.segment (p := p) h1 h2 h3 h4 hm, (h1 _).1, (h1 _).2.1, (h1 _).2.2.1, ?_, ?_, (h1 _).2.2.2⟩
  · funext μ x
    have h5 := eq_on_segment (f := fun z => star ((Pz (star z)).Ub μ x : Mat) * ((Pz z).Ub μ x : Mat)) (g := fun _ => 1)
      (fun y hy => (hs (f := fun z => ((Pz z).Ub μ x : Mat)) (fun y hy => (h2 y hy).1 μ x) y hy).mul ((h2 y hy).1 μ x)) (fun _ _ => analyticAt_const)
      (h3.mono fun r h => by
        show star ((Pz (star (r : ℂ))).Ub μ x : Mat) * ((Pz r).Ub μ x : Mat) = 1
        rw [hr]
        exact Matrix.mem_unitaryGroup_iff'.1 (G.unitary _ (h.1 μ x).1)) hm
    have h6 : star (p.1.Ub μ x) * (Pz (((-1 : ℝ) : ℂ) * Complex.I)).Ub μ x = 1 := Units.ext (by
      rw [← e1]
      have h7 : star ((Pz (star (((-1 : ℝ) : ℂ) * Complex.I))).Ub μ x : Mat) * ((Pz (((-1 : ℝ) : ℂ) * Complex.I)).Ub μ x : Mat) = 1 := h5
      rw [eI] at h7
      exact h7)
    exact (inv_eq_of_mul_eq_one_right h6).symm
  · funext μ x
    have h5 := eq_on_segment (f := fun z => (Pz z).J μ x) (g := fun z => star ((Pz (star z)).J μ x))
      (fun y hy => (h2 y hy).2.1 μ x) (hs fun y hy => (h2 y hy).2.1 μ x)
      (h3.mono fun r h => by
        show (Pz r).J μ x = star ((Pz (star (r : ℂ))).J μ x)
        rw [hr]
        exact (GaugeGroup.mem_lie_iff.1 (h.1 μ x).2).2.symm) hm
    refine h5.trans ?_
    show star ((Pz (star (((-1 : ℝ) : ℂ) * Complex.I))).J μ x) = (p.1.J μ x)ᴴ
    rw [eI, e1]
    rfl

/-- **The real part of a family is defined at the joined pairs** if the family is. -/
theorem RTermFamily.IsDefinedOnJoined.realPart {j : ℕ} {hj : j ≤ S.k} {R : RTermFamily N (stepGrid S hj)} {r : CubeGrid (SequenceAverages.N0 S)}
    {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {s : PairSize} (h : R.IsDefinedOnJoined r Q ρ 𝓡 s) : R.realPart.IsDefinedOnJoined r Q ρ 𝓡 s := by
  intro X hX P F hJ hint hsep hPj hPX
  obtain ⟨⟨P', F'⟩, hJ', a1, a2, a3, a4, a5, -⟩ := hJ.conj
  obtain ⟨j', Ω', X', Ub', J', U'⟩ := P'
  obtain ⟨jP, Ω, XP, Ub, J, U⟩ := P
  obtain rfl : j' = jP := a1
  obtain rfl : Ω' = Ω := a2
  obtain rfl : X' = XP := a3
  obtain rfl : Ub' = fun μ x => conjU (Ub μ x) := a4
  obtain rfl : J' = fun μ x => (J μ x)ᴴ := a5
  have h1 := h X hX _ F hJ hint hsep hPj hPX
  have h2 := h X hX _ F' hJ' hint ⟨hsep.zero, hsep.sep⟩ hPj hPX
  intro g hg hc Y hY e
  refine ⟨h1 g hg hc Y hY e, ?_⟩
  exact (congrArg (· ∈ R.domain Y) (PairOn.conj_transport ((stepGrid S hj).liftSymm g) e (pairRestrict (R.sites X) (Ub, J)))).mpr (h2 g hg hc Y hY e)

/-- The real part of a transported family. -/
theorem RTermFamily.castGrid_realPart {n n' : ℕ} [NeZero n] [NeZero n'] {π : CubeGrid n} (R : RTermFamily N π) (e : n = n') (π' : CubeGrid n')
    (hs : π'.side = π.side) : R.realPart.castGrid e π' hs = (R.castGrid e π' hs).realPart := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  rfl

end CoreLean.WilsonLoop

end
