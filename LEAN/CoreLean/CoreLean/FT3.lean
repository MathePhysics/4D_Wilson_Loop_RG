module

public import CoreLean.SS7c

@[expose] public section

/-! # `prop:far-terms`, FT3: the derivative is holomorphic in the other variables

`prop:far-terms`: "the derivative is a holomorphic function of the pair, of the two fields, and of the two functions";
proof: "The holomorphy in the other variables follows from the representation of the derivative by Cauchy's integral
over the circle." Instead of Cauchy's integral we use the analytic local representative of the term: on the
coordinate space `V = M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻 × Ω¹ × Ω¹ × Ω⁰ × Ω⁰ × ℂ` the map `Φ(c, a, δa, p, δp, t)`, the coordinates
of the moved pair of `mkPair(c)` with the field `a + tδa` and the function `p + tδp`, is analytic (SS7a, SS7b); the term
agrees near the moved pair at `t = 0` with an analytic function `F` of the coordinates (`OldFamily.holo`), so near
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

/-- The derivative in `t` at `0` of an analytic function of `(w, t)` is differentiable in `w`. -/
theorem differentiableAt_deriv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : V × ℂ → ℂ} {w₀ : V}
    (h : ∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ g (w, 0)) : DifferentiableAt ℂ (fun w => deriv (fun t : ℂ => g (w, t)) 0) w₀ := by
  have hD : (fun w => deriv (fun t : ℂ => g (w, t)) 0) =ᶠ[𝓝 w₀] fun w => fderiv ℂ g (w, 0) (0, 1) := h.mono fun w hw =>
    (hw.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id 0))).deriv
  have hι : DifferentiableAt ℂ (fun w : V => (w, (0 : ℂ))) w₀ := differentiableAt_id.prodMk (differentiableAt_const _)
  exact ((DifferentiableAt.comp w₀ h.self_of_nhds.fderiv.differentiableAt hι).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hD

/-- **The derivative `eq:far-term` is holomorphic in the pair, the two fields, and the two functions**
(see the module documentation). -/
theorem far_term_holo (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {r : ℝ}, 0 < r →
    ∀ {m : ℕ} (c : Fin m → ℂ) (rr : Fin m → ℝ) (qf : (Fin m → ℂ) → PairOn (N := N) S X)
      (A₀f δAf : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 S))
      (ψ₀f δψf : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 S)),
      DifferentiableOn ℂ (fun w => pairCoords S (qf w)) (polydisc c rr) → DifferentiableOn ℂ A₀f (polydisc c rr) →
      DifferentiableOn ℂ δAf (polydisc c rr) → DifferentiableOn ℂ ψ₀f (polydisc c rr) →
      DifferentiableOn ℂ δψf (polydisc c rr) →
      ∀ U, (∀ w ∈ polydisc c rr, ∀ t : ℂ, ‖t‖ < 2 * r →
        (qf w, A₀f w + t • δAf w, ψ₀f w + t • δψf w) ∈ shiftQuadsAt T.dom X U (c₁₅ * min α₀ α₁)) →
      DifferentiableOn ℂ (fun w => deriv (fun t : ℂ => T.E X (movedPair S hG (qf w) (A₀f w + t • δAf w)
        (ψ₀f w + t • δψf w)) z) 0) (polydisc c rr) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz r hr m c rr qf A₀f δAf ψ₀f δψf
    hq hA hdA hψ hdψ U hfam w₀ hw₀
  obtain ⟨-, hH, -⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ hα₀a hα₁a T hX hz
  have hopen := isOpen_polydisc c rr
  have hO : IsOpen (polydisc c rr ×ˢ ball (0 : ℂ) (2 * r)) := hopen.prod isOpen_ball
  have h1 : MapsTo Prod.fst (polydisc c rr ×ˢ ball (0 : ℂ) (2 * r)) (polydisc c rr) := fun p hp => hp.1
  -- the term is holomorphic in the parameter and in `t`
  have hK := HoloOsgood.analyticOnNhd_of_differentiableOn hO (hH hO (fun p => qf p.1) (fun p => A₀f p.1 + p.2 • δAf p.1)
    (fun p => ψ₀f p.1 + p.2 • δψf p.1) (hq.comp differentiableOn_fst h1)
    ((hA.comp differentiableOn_fst h1).add (differentiableOn_snd.smul (hdA.comp differentiableOn_fst h1)))
    ((hψ.comp differentiableOn_fst h1).add (differentiableOn_snd.smul (hdψ.comp differentiableOn_fst h1)))
    U fun p hp => hfam p.1 hp.1 p.2 (mem_ball_zero_iff.1 hp.2))
  exact (differentiableAt_deriv_snd ((hopen.eventually_mem hw₀).mono fun w hw =>
    hK (w, 0) ⟨hw, mem_ball_self (by linarith only [hr])⟩)).differentiableWithinAt

end RetainedSmallField
end CoreLean

end
