module

public import CoreLean.WilsonLoop.Core.StepArgDomain
public import CoreLean.WilsonLoop.Core.OpenRead

@[expose] public section

/-!
# An open set of arguments of a step

The domains of the terms of a density are open (`BoundaryFamily.HasOpenDomains`), and those of a new boundary term are formed from the set of the arguments on which its
parts are defined. The bounds of a step's argument are not strict, so that the set `stepDat` is not open. Here an open set is placed between the sets `stepDat` for two
systems of numbers.

* `RepArgs.eventually_eventually`: a property which holds near a representative holds near all representatives near it.
* `stepOpen`: the arguments with the bounds of a step on an open set of parameters; `isRelOpen_stepOpen`.
* `stepDat_subset_stepOpen`, `stepOpen_subset_stepDat`: it contains the set `stepDat` with smaller numbers and is contained in the one with its own numbers.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

section General

variable {n j : ℕ} [NeZero n]

/-- The rotation of the arguments over a base has values in `G^c`. -/
theorem RepArgs.r_ofCoords_mem {x : RepArgs N n j} (hr : ∀ y, x.r y ∈ G.complexified) (z : RepCoords hG n j) (y : Site n) : (x.ofCoords z).r y ∈ G.complexified := by
  refine G.complexified.mul_mem (Subgroup.subset_closure ⟨-Complex.I • (z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ), (G.lieCSubmodule hG).smul_mem _ (z.2.2.1 y).2, ?_⟩) (hr y)
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The arguments over a base are a holomorphic family. -/
theorem RepArgs.isFamilyAt_ofCoords {x : RepArgs N n j} (hr : ∀ y, x.r y ∈ G.complexified) (z₀ : RepCoords hG n j) :
    RepArgs.IsFamilyAt G (fun z : RepCoords hG n j => x.ofCoords z) z₀ := by
  have hA : AnalyticAt ℂ (fun z : RepCoords hG n j => z.1) z₀ := analyticAt_fst
  have hp : AnalyticAt ℂ (fun z : RepCoords hG n j => z.2.1) z₀ := analyticAt_fst.comp analyticAt_snd
  have hh : AnalyticAt ℂ (fun z : RepCoords hG n j => z.2.2.2) z₀ := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, fun y => (RepArgs.analyticAt_r (x₀ := x) z₀ y).1, ?_, ?_⟩
  · exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA μ) y)
  · exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp μ) y)
  · exact AnalyticAt.pi fun i => AnalyticAt.pi fun μ => AnalyticAt.pi fun y =>
      ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hh i) μ) y)
  · exact Filter.Eventually.of_forall fun z => ⟨fun μ y => (z.1 μ y).2, fun μ y => (z.2.1 μ y).2, RepArgs.r_ofCoords_mem hr z, fun i μ y => (z.2.2.2 i μ y).2⟩

/-- **A property which holds near a representative holds near all representatives near it.** -/
theorem RepArgs.eventually_eventually (hGc : IsClosed G.mats) {x : RepArgs N n j} (hr : ∀ y, x.r y ∈ G.complexified) {𝒟 : Set (RepArgs N n j)}
    (h : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟) :
    ∀ᶠ z in 𝓝 (x.coords hG), ∀ᶠ z' in 𝓝 ((x.ofCoords z).coords hG), (x.ofCoords z).ofCoords z' ∈ 𝒟 := by
  have hs : ∀ᶠ z in 𝓝 (x.coords hG), ∀ y, ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024 := by
    refine Filter.eventually_all.2 fun y => ?_
    have c1 : Continuous fun z : RepCoords hG n j => ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ :=
      (continuous_subtype_val.comp ((continuous_apply y).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).norm
    refine (c1.tendsto (x.coords hG)).eventually_lt_const ?_
    change ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024
    rw [norm_zero]
    norm_num
  filter_upwards [h.eventually_nhds, hs] with z h1 h2
  have hr' : ∀ y, (x.ofCoords z).r y ∈ G.complexified := RepArgs.r_ofCoords_mem hr z
  have e : x.ofCoords z = (x.ofCoords z).ofCoords ((x.ofCoords z).coords hG) :=
    (RepArgs.ofCoords_coords (hG := hG) (x := x.ofCoords z) (fun μ y => (z.1 μ y).2) (fun μ y => (z.2.1 μ y).2) fun i μ y => (z.2.2.2 i μ y).2).symm
  obtain ⟨ζ, k1, k2, k3⟩ := (RepArgs.isFamilyAt_ofCoords (hG := hG) hr' ((x.ofCoords z).coords hG)).exists_coords hG hGc (x₀ := x) hr h2 e
  filter_upwards [k1.continuousAt.eventually (by rw [k2]; exact h1), k3] with z' h3 h4
  exact h4 ▸ h3

end General

variable {S : SeqDom} {i : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ B : ℝ}
  {Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin i → ℝ} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)}

/-- **An open set of arguments of a step**: the bounds of `stepDat` hold at all parameters of an open set over a representative. -/
def stepOpen (hG : G.LieInput) (S : SeqDom) {Y : Finset (Site (SequenceAverages.N0 S))} (W : Finset (Site (SequenceAverages.N0 S))) (Yt Ys : Set (Tor (ellT S.L S.mT)))
    (βd t n' γ₀ B : ℝ) (Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))) (δ : Fin i → ℝ) (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) i)) : Set (BdArgs N (SequenceAverages.N0 S) i Y) :=
  {s | ∀ b, s.1.J b ∈ G.lieC} ∩ sysDat (hG := hG) (P := Unit) G Y W (fun _ _ x₀ O => ∀ z ∈ O, IsStepArg hG S Yt Ys βd t n' γ₀ x₀.U (x₀.ofCoords z).A x₀.K x₀.ψ (x₀.ofCoords z).p ∧
    (∀ l, ∀ e ∈ Bo l, AdBound ((x₀.ofCoords z).r e.2) B ∧ ‖(x₀.ofCoords z).field l e‖ < δ l) ∧
      ∀ᶠ z' in 𝓝 ((x₀.ofCoords z).coords hG), (x₀.ofCoords z).ofCoords z' ∈ 𝒟) (aC S) (fun _ _ _ => 0) ()

theorem isRelOpen_stepOpen (hGc : IsClosed G.mats) : BdArgs.IsRelOpen G Set.univ (stepOpen hG S (Y := Y) W Yt Ys βd t n' γ₀ B Bo δ 𝒟) := fun s hs hc =>
  (isRelOpen_sysDat hGc (PairConcrete.aC_ne S) _ _ s hs.2 hc).mono fun _ ha s' e hc' hu => ⟨fun b => (hc'.1 b).2, ha s' e hc' hu⟩

theorem stepOpen_subset_stepDat : stepOpen hG S (Y := Y) W Yt Ys βd t n' γ₀ B Bo δ 𝒟 ⊆ stepDat hG S W Yt Ys βd t n' γ₀ B Bo δ 𝒟 := by
  rintro s ⟨hJ, x, hx, x₀, O, z, -, hb, hO, hz, -, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hO z hz
  exact ⟨hJ, _, hx, h1, (RepArgs.IsBase.ofCoords (T := S) hb z).r_mem, fun l μ y => (z.2.2.2 l μ y).2, h2, h3⟩

/-- **The set `stepOpen` contains the arguments with smaller numbers.** -/
theorem stepDat_subset_stepOpen (hGc : IsClosed G.mats) {ε B' : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hB' : B < B') :
    stepDat hG S (Y := Y) W Yt Ys βd t n' γ₀ B Bo δ 𝒟 ⊆ stepOpen hG S W Yt Ys βd t (n' + ε) (γ₀ + ε) B' Bo δ 𝒟 := by
  rintro s ⟨hJ, x, hx, h1, h2, h3, h4, h5⟩
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hx.A_mem hx.p_mem h3
  have h6 : ∀ᶠ z in 𝓝 (x.coords hG), ∀ l, ∀ e : Fin 4 × Site (SequenceAverages.N0 S), e ∈ Bo l → AdBound ((x.ofCoords z).r e.2) B' ∧ ‖(x.ofCoords z).field l e‖ < δ l := by
    refine Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun e => Filter.eventually_imp_distrib_left.2 fun he => ?_
    obtain ⟨k1, k2⟩ := h4 l e he
    have k3 := RepArgs.analyticAt_r (x₀ := x) (x.coords hG) e.2
    refine (eventually_adBound k3.1.continuousAt k3.2.continuousAt hB hB' (by rw [e0]; exact k1)).and ?_
    have k4 : ContinuousAt (fun z : RepCoords hG (SequenceAverages.N0 S) i => ‖(x.ofCoords z).field l e‖) (x.coords hG) :=
      (RepArgs.analyticAt_field (x₀ := x) (x.coords hG)).continuousAt.norm
    exact k4.tendsto.eventually_lt_const (by rw [e0]; exact k2)
  refine ⟨hJ, hx.mem_sysDat h2 h3 ((h1.eventually hε hx.A_mem hx.p_mem).and (h6.and (RepArgs.eventually_eventually hGc h2 h5))) fun O _ hO z hz => hO z hz⟩

end CoreLean.WilsonLoop

end
