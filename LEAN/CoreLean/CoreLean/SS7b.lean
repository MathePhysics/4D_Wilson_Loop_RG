module

public import CoreLean.SS7a

@[expose] public section

/-! # `prop:space-stability`(ii), SS7b: the moved pair along differentiable families

The families of `def:pair-families` are differentiable maps on open polydiscs of `ℂ^m`; SS7a gives analyticity along
analytic families. On the coordinate space `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻 × Ω¹ × Ω⁰` the map
`(c, 𝐀, ψ') ↦ (coordinates of the moved pair of mkPair(c))`, with `mkPair(c)` the pair whose first entries are the units
`c₁(b)` (and `id` where `c₁(b)` is not invertible), is analytic at every point whose first coordinates are invertible:
near such a point the units form an open set (`Units.isOpen`), so `mkPair` inverts `pairCoords`
(`coords_mkPair_eventually`) and SS7a applies to the analytic family `w ↦ (mkPair(w.1), w.2.1, w.2.2)`. Since
`mkPair(pairCoords q) = q` (`mkPair_coords`), the coordinates of the moved pair along a differentiable family of
`(𝐔, 𝐉, 𝐀, ψ')` are the composition of this analytic map with the family, hence differentiable
(`movedPair_coords_differentiableAt`).
* `mkPair`, `mkPair_coords`, `coords_mkPair_eventually`, `movedPair_coords_differentiableAt`. -/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom}

open Classical in
/-- The pair with the coordinates `c`: the first entries are the units `c₁(b)`, and `id` where `c₁(b)` is not a unit. -/
def mkPair {X : Set (Tor (ellT S.L S.mT))} (c : PairCoords (N := N) S X) : PairOn (N := N) S X :=
  (fun b => if h : IsUnit (c.1 b) then h.unit else 1, c.2)

omit [NeZero N] in
open Classical in
theorem mkPair_coords {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X) : mkPair (pairCoords S q) = q := by
  refine Prod.ext (funext fun b => ?_) rfl
  show (if h : IsUnit ((q.1 b : GLN) : Mat) then h.unit else 1) = q.1 b
  rw [dite_eq_left_of_eq_true (eq_true (q.1 b).isUnit)]
  exact Units.ext rfl

omit [NeZero N] in
open Classical in
theorem coords_mkPair_eventually {X : Set (Tor (ellT S.L S.mT))} (c₀ : PairCoords (N := N) S X)
    (h : ∀ b, IsUnit (c₀.1 b)) : ∀ᶠ c in 𝓝 c₀, pairCoords S (mkPair c) = c := by
  have hopen : IsOpen {c : PairCoords (N := N) S X | ∀ b, IsUnit (c.1 b)} := by
    have e : {c : PairCoords (N := N) S X | ∀ b, IsUnit (c.1 b)} =
        ⋂ b, (fun c : PairCoords (N := N) S X => c.1 b) ⁻¹' {x : Mat | IsUnit x} := by
      ext c; simp
    rw [e]
    exact isOpen_iInter_of_finite fun b =>
      Units.isOpen.preimage ((continuous_apply b).comp continuous_fst)
  filter_upwards [hopen.mem_nhds h] with c hc
  refine Prod.ext (funext fun b => ?_) rfl
  show (((if h : IsUnit (c.1 b) then h.unit else 1 : GLN)) : Mat) = c.1 b
  rw [dite_eq_left_of_eq_true (eq_true (hc b))]
  rfl

/-- **The coordinates of the moved pair are differentiable along a differentiable family of `(𝐔, 𝐉, 𝐀, ψ')`.** -/
theorem movedPair_coords_differentiableAt (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (qf : F → PairOn (N := N) S X)
    (Af : F → Form1 N (SequenceAverages.N0 S)) (ψf : F → Form0 N (SequenceAverages.N0 S)) {t : F}
    (hq : DifferentiableAt ℂ (fun t' => pairCoords S (qf t')) t) (hA : DifferentiableAt ℂ Af t)
    (hψ : DifferentiableAt ℂ ψf t) :
    DifferentiableAt ℂ (fun t' => pairCoords S (movedPair S hG (qf t') (Af t') (ψf t'))) t := by
  -- the analytic map on the coordinates
  set w₀ : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) :=
    (pairCoords S (qf t), Af t, ψf t) with hw₀
  have hunit : ∀ b, IsUnit ((pairCoords S (qf t)).1 b) := fun b => (qf t).1 b |>.isUnit
  have hq' : AnalyticAt ℂ (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) => pairCoords S (mkPair w.1)) w₀ := by
    have hev : (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) => w.1) =ᶠ[𝓝 w₀] fun w => pairCoords S (mkPair w.1) :=
      (continuous_fst.continuousAt.eventually (coords_mkPair_eventually _ hunit)).mono fun w hw => hw.symm
    exact (analyticAt_fst).congr hev
  have hA' : ∀ μ x, AnalyticAt ℂ (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) => w.2.1 μ x) w₀ := fun μ x => by
    have h1 : AnalyticAt ℂ (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) => w.2.1) w₀ := analyticAt_fst.comp analyticAt_snd
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 μ) x
  have hψ' : ∀ x, AnalyticAt ℂ (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) => w.2.2 x) w₀ := fun x => by
    have h1 : AnalyticAt ℂ (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) => w.2.2) w₀ := analyticAt_snd.comp analyticAt_snd
    exact analyticAt_pi_iff.1 h1 x
  have hΦ := movedPair_coords_analyticAt hG (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) => mkPair w.1) (fun w => w.2.1) (fun w => w.2.2) hq' hA' hψ'
  -- the composition with the family
  have hfam : DifferentiableAt ℂ (fun t' => (pairCoords S (qf t'), Af t', ψf t')) t := hq.prodMk (hA.prodMk hψ)
  have hc := hΦ.differentiableAt.comp t hfam
  have e : (fun t' => pairCoords S (movedPair S hG (qf t') (Af t') (ψf t'))) =
      (fun w : PairCoords (N := N) S X × Form1 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) =>
        pairCoords S (movedPair S hG (mkPair w.1) w.2.1 w.2.2)) ∘
        (fun t' => (pairCoords S (qf t'), Af t', ψf t')) := by
    funext t'
    simp only [Function.comp, mkPair_coords]
  rw [e]
  exact hc

end RetainedSmallField
end CoreLean

end
