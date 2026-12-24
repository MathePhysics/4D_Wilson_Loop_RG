module

public import CoreLean.FT2

@[expose] public section

/-! # `prop:far-terms`, FT3: the derivative is holomorphic in the other variables

`prop:far-terms`: "the derivative is a holomorphic function of the pair, of the two fields, and of the two functions";
proof: "The holomorphy in the other variables follows from the representation of the derivative by Cauchy's integral
over the circle." Instead of Cauchy's integral we use the analytic local representative of the term: on the
coordinate space `V = M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻 × Ω¹ × Ω¹ × Ω⁰ × Ω⁰ × ℂ` the map `Φ(c, a, δa, p, δp, t)`, the coordinates
of the moved pair of `mkPair(c)` with the field `a + tδa` and the function `p + tδp`, is analytic (SS7a, SS7b); the term
agrees near the moved pair at `t = 0` with an analytic function `F` of the coordinates (`RegularTerms.holo`), so near
`(w₀, 0)` the term along a differentiable family is `Ψ(fam(w), t)` with `Ψ = F ∘ Φ` analytic. The derivative at `t = 0`
is then `DΨ(fam(w), 0)(0, …, 0, 1)` for `w` near `w₀`, and `DΨ` is analytic (`AnalyticAt.fderiv`), so the derivative
is differentiable in `w` (`far_term_holo`). This is the content of the core's sentence, and the families are those of
`def:pair-families` (differentiable maps on open polydiscs of `ℂ^m`), with the hypotheses of `prop:far-terms` at every
point (`line_quads`).
* `FarCoords`, `farMap`, `farFam`, `farMap_analyticAt`, `far_term_holo`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coordinate space of `(c, a, δa, p, δp, t)`. -/
abbrev FarCoords (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) :=
  PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × ℂ

/-- `Φ(c, a, δa, p, δp, t)`: the coordinates of the moved pair of `mkPair(c)` with `a + tδa` and `p + tδp`. -/
def farMap {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    (v : FarCoords (N := N) S X) : PairCoords (N := N) S X :=
  pairCoords S (movedPair S hG (mkPair v.1) (v.2.1 + v.2.2.2.2.2 • v.2.2.1) (v.2.2.2.1 + v.2.2.2.2.2 • v.2.2.2.2.1))

/-- The family `(w, t) ↦ (coordinates of q(w), 𝐀₀(w), δ𝐀(w), ψ'₀(w), δψ'(w), t)`. -/
def farFam {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {m : ℕ} (qf : (Fin m → ℂ) → PairOn (N := N) S X)
    (A₀f δAf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S)) (ψ₀f δψf : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 S))
    (p : (Fin m → ℂ) × ℂ) : FarCoords (N := N) S X :=
  (pairCoords S (qf p.1), A₀f p.1, δAf p.1, ψ₀f p.1, δψf p.1, p.2)

/-- **`Φ` is analytic** at every point whose first coordinates are invertible. -/
theorem farMap_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
    (v₀ : FarCoords (N := N) S X) (hunit : ∀ b, IsUnit (v₀.1.1 b)) : AnalyticAt ℂ (farMap hG) v₀ := by
  have hq' : AnalyticAt ℂ (fun v : FarCoords (N := N) S X => pairCoords S (mkPair v.1)) v₀ := by
    have hev : (fun v : FarCoords (N := N) S X => v.1) =ᶠ[𝓝 v₀] fun v => pairCoords S (mkPair v.1) :=
      (continuous_fst.continuousAt.eventually (coords_mkPair_eventually _ hunit)).mono fun v hv => hv.symm
    exact analyticAt_fst.congr hev
  have hp1 : AnalyticAt ℂ (fun v : FarCoords (N := N) S X => v.2.1 + v.2.2.2.2.2 • v.2.2.1) v₀ :=
    (analyticAt_fst.comp analyticAt_snd).add
      ((analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))).smul
        (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)))
  have hp2 : AnalyticAt ℂ (fun v : FarCoords (N := N) S X => v.2.2.2.1 + v.2.2.2.2.2 • v.2.2.2.2.1) v₀ :=
    (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).add
      ((analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))).smul
        (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))))
  exact movedPair_coords_analyticAt hG (fun v : FarCoords (N := N) S X => mkPair v.1)
    (fun v => v.2.1 + v.2.2.2.2.2 • v.2.2.1) (fun v => v.2.2.2.1 + v.2.2.2.2.2 • v.2.2.2.2.1) hq'
    (fun μ x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp1 μ) x) (fun x => analyticAt_pi_iff.1 hp2 x)

/-- **The derivative `eq:far-term` is holomorphic in the pair, the two fields, and the two functions**
(see the module documentation). -/
theorem far_term_holo (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : RegularTerms Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {r : ℝ}, 0 < r →
    ∀ {m : ℕ} (c : Fin m → ℂ) (rr : Fin m → ℝ) (qf : (Fin m → ℂ) → PairOn (N := N) S X)
      (A₀f δAf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S))
      (ψ₀f δψf : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 S)),
      DifferentiableOn ℂ (fun w => pairCoords S (qf w)) (polydisc c rr) → DifferentiableOn ℂ A₀f (polydisc c rr) →
      DifferentiableOn ℂ δAf (polydisc c rr) → DifferentiableOn ℂ ψ₀f (polydisc c rr) →
      DifferentiableOn ℂ δψf (polydisc c rr) →
      (∀ w ∈ polydisc c rr, ∀ t : ℂ, ‖t‖ < 2 * r →
        (qf w, A₀f w + t • δAf w, ψ₀f w + t • δψf w) ∈ shiftQuads Q j X α₀ α₁ (c₁₅ * min α₀ α₁)) →
      DifferentiableOn ℂ (fun w => deriv (fun t : ℂ => T.E X (movedPair S hG (qf w) (A₀f w + t • δAf w)
        (ψ₀f w + t • δψf w)) z) 0) (polydisc c rr) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz r hr m c rr qf A₀f δAf ψ₀f δψf
    hq hA hdA hψ hdψ hfam w₀ hw₀
  obtain ⟨hB, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have hmem : ∀ w ∈ polydisc c rr, ∀ t : ℂ, ‖t‖ < 2 * r →
      movedPair S hG (qf w) (A₀f w + t • δAf w) (ψ₀f w + t • δψf w) ∈ pairSpace₂ Q j X α₀ α₁ :=
    fun w hw t ht => (hB _ (hfam w hw t ht)).1
  have hopen := isOpen_polydisc c rr
  have hn := hopen.mem_nhds hw₀
  have hunit : ∀ b, IsUnit ((farFam qf A₀f δAf ψ₀f δψf (w₀, 0)).1.1 b) := fun b => ((qf w₀).1 b).isUnit
  have hΦ := farMap_analyticAt hG _ hunit
  -- the analytic representative of the term
  have h0R : ‖(0 : ℂ)‖ < 2 * r := by rw [norm_zero]; linarith only [hr]
  have hp₀ := hmem w₀ hw₀ 0 h0R
  have hΦ₀ : farMap hG (farFam qf A₀f δAf ψ₀f δψf (w₀, 0)) =
      pairCoords S (movedPair S hG (qf w₀) (A₀f w₀ + (0 : ℂ) • δAf w₀) (ψ₀f w₀ + (0 : ℂ) • δψf w₀)) := by
    show pairCoords S (movedPair S hG (mkPair (pairCoords S (qf w₀))) (A₀f w₀ + (0 : ℂ) • δAf w₀)
      (ψ₀f w₀ + (0 : ℂ) • δψf w₀)) = _
    rw [mkPair_coords]
  obtain ⟨O, -, hOmem, hF⟩ := T.holo X hX z hz
  obtain ⟨F, hFan, hev⟩ := hF _ (pairSpace₂_manifold hComplex hp₀) (hOmem _ hp₀)
  have hΨ : AnalyticAt ℂ (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf (w₀, 0)) := hFan.comp_of_eq hΦ hΦ₀
  -- the family and its continuity at `(w₀, 0)`
  have hfam0 : DifferentiableAt ℂ (fun w => farFam qf A₀f δAf ψ₀f δψf (w, 0)) w₀ :=
    show DifferentiableAt ℂ (fun w => (pairCoords S (qf w), A₀f w, δAf w, ψ₀f w, δψf w, (0 : ℂ))) w₀ from
    (hq.differentiableAt hn).prodMk ((hA.differentiableAt hn).prodMk ((hdA.differentiableAt hn).prodMk ((hψ.differentiableAt hn).prodMk ((hdψ.differentiableAt hn).prodMk (differentiableAt_const _)))))
  have hfamc : ContinuousAt (farFam qf A₀f δAf ψ₀f δψf) (w₀, 0) := by
    show ContinuousAt (fun p : (Fin m → ℂ) × ℂ => (pairCoords S (qf p.1), A₀f p.1, δAf p.1, ψ₀f p.1, δψf p.1, p.2))
      (w₀, 0)
    have h1 : ContinuousAt (fun p : (Fin m → ℂ) × ℂ => p.1) (w₀, 0) := continuous_fst.continuousAt
    exact (((hq.differentiableAt hn).continuousAt.comp h1).prodMk (((hA.differentiableAt hn).continuousAt.comp h1).prodMk
      (((hdA.differentiableAt hn).continuousAt.comp h1).prodMk (((hψ.differentiableAt hn).continuousAt.comp h1).prodMk
      (((hdψ.differentiableAt hn).continuousAt.comp h1).prodMk continuous_snd.continuousAt)))))
  -- near `(w₀, 0)` the term is `Ψ ∘ farFam qf A₀f δAf ψ₀f δψf`
  have hK : ∀ᶠ p in 𝓝 ((w₀, 0) : (Fin m → ℂ) × ℂ),
      T.E X (movedPair S hG (qf p.1) (A₀f p.1 + p.2 • δAf p.1) (ψ₀f p.1 + p.2 • δψf p.1)) z =
        (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf p) := by
    have h1 := (hΦ.continuousAt.comp hfamc).tendsto
    rw [Function.comp_apply, hΦ₀] at h1
    have h2 := h1.eventually hev
    have h3 : polydisc c rr ×ˢ ball (0 : ℂ) (2 * r) ∈ 𝓝 ((w₀, 0) : (Fin m → ℂ) × ℂ) :=
      (hopen.prod isOpen_ball).mem_nhds ⟨hw₀, by rw [mem_ball_zero_iff]; exact h0R⟩
    filter_upwards [h2, h3] with p hp1 hp2
    have hpm := hmem p.1 hp2.1 p.2 (mem_ball_zero_iff.1 hp2.2)
    refine hp1 _ (pairSpace₂_manifold hComplex hpm) ?_
    show pairCoords S (movedPair S hG (qf p.1) (A₀f p.1 + p.2 • δAf p.1) (ψ₀f p.1 + p.2 • δψf p.1)) =
      pairCoords S (movedPair S hG (mkPair (pairCoords S (qf p.1))) (A₀f p.1 + p.2 • δAf p.1)
        (ψ₀f p.1 + p.2 • δψf p.1))
    rw [mkPair_coords]
  obtain ⟨Wn, hWn, Vn, hVn, hWV⟩ := mem_nhds_prod_iff.1 hK
  have hΨev : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf (w, 0)) :=
    hfam0.continuousAt.tendsto.eventually hΨ.eventually_analyticAt
  -- the derivative near `w₀`
  set e : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × ℂ := (0, 0, 0, 0, 0, 1) with he
  have hD : (fun w => deriv (fun t : ℂ => T.E X (movedPair S hG (qf w) (A₀f w + t • δAf w)
      (ψ₀f w + t • δψf w)) z) 0) =ᶠ[𝓝 w₀]
        fun w => fderiv ℂ (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf (w, 0)) e := by
    filter_upwards [hWn, hΨev] with w hw hwa
    have hloc : (fun t : ℂ => T.E X (movedPair S hG (qf w) (A₀f w + t • δAf w) (ψ₀f w + t • δψf w)) z) =ᶠ[𝓝 0]
        fun t => (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf (w, t)) := by
      filter_upwards [hVn] with t ht
      have h := hWV (Set.mk_mem_prod hw ht)
      dsimp only [Set.mem_ofPred_eq] at h
      exact h
    rw [hloc.deriv_eq]
    have hline : HasDerivAt (fun t : ℂ => farFam qf A₀f δAf ψ₀f δψf (w, t)) e 0 := by
      rw [he]
      show HasDerivAt (fun t : ℂ => (pairCoords S (qf w), A₀f w, δAf w, ψ₀f w, δψf w, t)) _ 0
      exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id 0)))))
    exact (hwa.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  have hdiff : DifferentiableAt ℂ (fun w => fderiv ℂ (F ∘ farMap (S := S) hG) (farFam qf A₀f δAf ψ₀f δψf (w, 0)) e) w₀ :=
    (hΨ.fderiv.differentiableAt.comp w₀ hfam0).clm_apply (differentiableAt_const _)
  exact (hdiff.congr_of_eventuallyEq hD).differentiableWithinAt

end RetainedSmallField
end CoreLean

end
