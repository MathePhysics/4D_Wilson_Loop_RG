module

public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.StepBgArg

@[expose] public section

/-!
# The potentials of a step are needed at the arguments with the bounds of a step only

Core, the proof of `thm:step-density` ("The domains"): the potentials of a step are functions of the arguments on a set `𝒟`. The set of the arguments of a new boundary term
(`stepSet`) does not change if `𝒟` is intersected with the set of the arguments with the bounds of the step: these bounds are open conditions. Hence every potential is
needed at such arguments only, and for the outer variables with the bounds of the tests.

* `stepBounds`: the arguments with the bounds of a step.
* `stepOpen_subset_inter`, `boundedArgs`, `stepSet_eq_boundedArgs`: the set of the arguments of a new boundary term does not change.
* `eventually_mem_stepBounds_ofBackground`: the arguments near those of a background have the bounds.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **A property which holds on an open set of parameters over a base** holds near every representative with small logarithms in this set. -/
theorem RepArgs.eventually_of_open {n j : ℕ} [NeZero n] (hGc : IsClosed G.mats) {x : RepArgs N n j} (hr : ∀ y, x.r y ∈ G.complexified) {O : Set (RepCoords hG n j)}
    (hO : IsOpen O) {𝒟 : Set (RepArgs N n j)} (h : ∀ w ∈ O, x.ofCoords w ∈ 𝒟) {z : RepCoords hG n j} (hz : z ∈ O)
    (hl : ∀ y, ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024) :
    ∀ᶠ z' in 𝓝 ((x.ofCoords z).coords hG), (x.ofCoords z).ofCoords z' ∈ 𝒟 := by
  have hr' : ∀ y, (x.ofCoords z).r y ∈ G.complexified := RepArgs.r_ofCoords_mem hr z
  have e : x.ofCoords z = (x.ofCoords z).ofCoords ((x.ofCoords z).coords hG) :=
    (RepArgs.ofCoords_coords (hG := hG) (x := x.ofCoords z) (fun μ y => (z.1 μ y).2) (fun μ y => (z.2.1 μ y).2) fun i μ y => (z.2.2.2 i μ y).2).symm
  obtain ⟨ζ, k1, k2, k3⟩ := (RepArgs.isFamilyAt_ofCoords (hG := hG) hr' ((x.ofCoords z).coords hG)).exists_coords hG hGc (x₀ := x) hr hl e
  filter_upwards [k1.continuousAt.eventually (by rw [k2]; exact hO.mem_nhds hz), k3] with z' h3 h4
  exact h4 ▸ h _ h3

omit [NeZero N] in
/-- The parameters with small logarithms of the rotation form an open set. -/
theorem isOpen_smallLog {n j : ℕ} [NeZero n] : IsOpen {z : RepCoords hG n j | ∀ y, ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024} := by
  rw [show {z : RepCoords hG n j | ∀ y, ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024} = ⋂ y, {z | ‖(z.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024} from
    Set.ext fun z => by rw [Set.mem_iInter]; rfl]
  refine isOpen_iInter_of_finite fun y => isOpen_lt ?_ continuous_const
  exact (continuous_subtype_val.comp ((continuous_apply y).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).norm

variable {S : SeqDom} {j : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))} {P : Type*} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ B θ : ℝ}
  {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {𝒟₀ : Set (RepArgs N (SequenceAverages.N0 S) j)} {g φ₁ φ₂ : ℝ} {i : Fin j}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : P}

variable (hG S Yt Ys βd t n' γ₀ B Bo δ) in
/-- **The arguments with the bounds of a step.** -/
def stepBounds : Set (RepArgs N (SequenceAverages.N0 S) j) :=
  {x | IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p ∧ (∀ l, ∀ e ∈ Bo l, AdBound (x.r e.2) B ∧ ‖x.field l e‖ < δ l) ∧ ∀ l μ y, x.h l μ y ∈ G.lieC}

/-- **The open set of the arguments of a step does not change** if the set of the potentials is intersected with the set of the arguments with these bounds. -/
theorem stepOpen_subset_inter (hGc : IsClosed G.mats) :
    stepOpen hG S (Y := Y) W Yt Ys βd t n' γ₀ B Bo δ 𝒟₀ ⊆ stepOpen hG S W Yt Ys βd t n' γ₀ B Bo δ (𝒟₀ ∩ stepBounds hG S Yt Ys βd t n' γ₀ B Bo δ) := by
  rintro s ⟨hJ, x, hx, x₀, O, z, hOo, hb, hsys, hz, hl, rfl⟩
  refine ⟨hJ, _, hx, x₀, O ∩ {w | ∀ y, ‖(w.2.2.1 y : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024}, z, hOo.inter isOpen_smallLog, hb, fun w hw => ?_, ⟨hz, hl⟩, hl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hsys w hw.1
  refine ⟨h1, h2, h3.and (RepArgs.eventually_of_open hGc hb.r_mem hOo (fun v hv => ?_) hw.1 hw.2)⟩
  exact ⟨(hsys v hv).1, (hsys v hv).2.1, fun l μ y => (v.2.2.2 l μ y).2⟩

variable (hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟) in
/-- **The arguments of `𝒟` with the bounds of a step**, for the outer variables with the bounds of the tests. -/
def boundedArgs (F : ScaleForms N (SequenceAverages.N0 S)) (p : P) : Set (RepArgs N (SequenceAverages.N0 S) j) :=
  {x | StepOuter G g φ₁ φ₂ i (Bo i) Nb F ∧ x ∈ 𝒟 F p ∩ stepBounds hG S Yt Ys βd t n' γ₀ (1 + θ) Bo δ}

omit [NeZero N] in
theorem stepOpen_mono {𝒟₁ : Set (RepArgs N (SequenceAverages.N0 S) j)} (h : 𝒟₀ ⊆ 𝒟₁) :
    stepOpen hG S (Y := Y) W Yt Ys βd t n' γ₀ B Bo δ 𝒟₀ ⊆ stepOpen hG S W Yt Ys βd t n' γ₀ B Bo δ 𝒟₁ := by
  rintro s ⟨hJ, x, hx, x₀, O, z, hOo, hb, hsys, hz, hl, rfl⟩
  exact ⟨hJ, _, hx, x₀, O, z, hOo, hb, fun w hw => ⟨(hsys w hw).1, (hsys w hw).2.1, (hsys w hw).2.2.mono fun _ k => h k⟩, hz, hl, rfl⟩

/-- **The set of the arguments of a new boundary term does not change** if the potentials are given at the arguments with the bounds of the step only. -/
theorem stepSet_eq_boundedArgs (hGc : IsClosed G.mats) :
    stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p =
      stepSet hG S W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 (boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟) F p := by
  have h1 : boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 F p ⊆ 𝒟 F p := fun x hx => hx.2.1
  refine Set.Subset.antisymm (fun s hs => ⟨hs.1, ?_⟩) fun s hs => ⟨hs.1, stepOpen_mono h1 hs.2⟩
  have h2 : 𝒟 F p ∩ stepBounds hG S Yt Ys βd t n' γ₀ (1 + θ) Bo δ ⊆ boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 F p := fun x hx => ⟨hs.1.1, hx⟩
  exact stepOpen_mono h2 (stepOpen_subset_inter hGc hs.2)

omit [NeZero N] in
/-- The set does not depend on a parameter on which `𝒟` does not depend. -/
theorem boundedArgs_congr {p' : P} (h : 𝒟 F p = 𝒟 F p') :
    boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 F p = boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 F p' := by
  unfold boundedArgs
  rw [h]

variable {U : Config N (SequenceAverages.N0 S)} {h : Fin j → Form1 N (SequenceAverages.N0 S)}

/-- **The arguments near those of a background have the bounds of a step**, with larger numbers. -/
theorem eventually_mem_stepBounds_ofBackground (hle : G.carrier ≤ G.complexified) (hU : ∀ μ z, U μ z ∈ G.carrier) (hh : ∀ l μ z, h l μ z ∈ G.lieC)
    (harg : IsStepArg hG S Yt Ys βd t n' γ₀ U 0 0 0 (_root_.CoreLean.current (aC S) hG U)) {ε : ℝ} (hε : 0 < ε) (hB : 1 < B)
    (hhδ : ∀ l, ∀ e ∈ Bo l, ‖h l e.1 e.2‖ < δ l) :
    ∀ᶠ z in 𝓝 ((RepArgs.ofBackground hG (aC S) U h).coords hG), (RepArgs.ofBackground hG (aC S) U h).ofCoords z ∈
      stepBounds hG S Yt Ys βd t (n' + ε) (γ₀ + ε) B Bo δ := by
  have hA : ∀ μ y, (RepArgs.ofBackground hG (aC S) U h).A μ y ∈ G.lieC := fun _ _ => (G.lieCSubmodule hG).zero_mem
  have hp : ∀ μ y, (RepArgs.ofBackground hG (aC S) U h).p μ y ∈ G.lieC := fun μ z => current_mem_lieC _ hG (fun μ z => hle (hU μ z)) μ z
  have e0 : (RepArgs.ofBackground hG (aC S) U h).ofCoords ((RepArgs.ofBackground hG (aC S) U h).coords hG) = RepArgs.ofBackground hG (aC S) U h :=
    RepArgs.ofCoords_coords hA hp hh
  have h6 : ∀ᶠ z in 𝓝 ((RepArgs.ofBackground hG (aC S) U h).coords hG), ∀ l, ∀ e : Fin 4 × Site (SequenceAverages.N0 S), e ∈ Bo l →
      AdBound (((RepArgs.ofBackground hG (aC S) U h).ofCoords z).r e.2) B ∧ ‖((RepArgs.ofBackground hG (aC S) U h).ofCoords z).field l e‖ < δ l := by
    refine Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun e => Filter.eventually_imp_distrib_left.2 fun he => ?_
    have k3 := RepArgs.analyticAt_r (x₀ := RepArgs.ofBackground hG (aC S) U h) ((RepArgs.ofBackground hG (aC S) U h).coords hG) e.2
    refine (eventually_adBound k3.1.continuousAt k3.2.continuousAt zero_le_one hB (by rw [e0]; exact adBound_one le_rfl)).and ?_
    have k4 : ContinuousAt (fun z : RepCoords hG (SequenceAverages.N0 S) j => ‖((RepArgs.ofBackground hG (aC S) U h).ofCoords z).field l e‖)
        ((RepArgs.ofBackground hG (aC S) U h).coords hG) := (RepArgs.analyticAt_field (x₀ := RepArgs.ofBackground hG (aC S) U h) _).continuousAt.norm
    refine k4.tendsto.eventually_lt_const ?_
    rw [e0, RepArgs.field_ofBackground]
    exact hhδ l e he
  have h1 : IsStepArg hG S Yt Ys βd t n' γ₀ (RepArgs.ofBackground hG (aC S) U h).U (RepArgs.ofBackground hG (aC S) U h).A (RepArgs.ofBackground hG (aC S) U h).K
    (RepArgs.ofBackground hG (aC S) U h).ψ (RepArgs.ofBackground hG (aC S) U h).p := harg
  filter_upwards [h1.eventually hε hA hp, h6] with z k1 k2
  exact ⟨k1, k2, fun l μ y => (z.2.2.2 l μ y).2⟩

end CoreLean.WilsonLoop

end
