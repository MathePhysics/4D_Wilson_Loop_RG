module

public import CoreLean.WilsonLoop.Core.StepPartsSystems
public import CoreLean.WilsonLoop.Core.StepPartSystems
public import CoreLean.WilsonLoop.Core.ReadOuter

@[expose] public section

/-!
# The outer potentials and the potentials of the weights as parts of a boundary term

Core, the proof of `thm:step-density`: the potentials at the inner field `0`, the potentials of the tail, and the potentials of the weights are holomorphic functions of
the arguments near the representative `(U, 0, 0, 0, J(U))` of the background, and their values there are the summands of `P(X)`.

* `HasPart.of_near`: a number with systems near the representatives of the backgrounds.
* `HasPart.of_value`: the value of a function of the arguments.
* `HasPart.of_split`: the value of a potential which is read through a splitting.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

section Near

variable {N n j : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)} {a : ℂ} {hG : G.LieInput}
  {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop} {e : ∀ F p x₀ O, 𝒮 F p x₀ O → RepCoords hG n j → ℂ}

/-- **A number with systems near the representatives of the backgrounds has a part.** -/
theorem HasPart.of_near {b : ℝ} (hP : IsReadPart G W Rb A (sysDat G Y W 𝒮 a) (sysPart G Y W 𝒮 a e) b ∧ HasSystemValues G Y W 𝒮 a e)
    {𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y)} (h𝒜 : ∀ F p, 𝒜 F p ⊆ sysDat G Y W 𝒮 a F p) (hle : G.carrier ≤ G.complexified) {Ω : Type*} {F : Ω → ScaleForms N n}
    {p : Ω → P} {U : Ω → Config N n} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier) {h : Ω → Fin j → Form1 N n} (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop}
    (hfree : free → ∀ F p p', (∀ x₀ O, 𝒮 F p x₀ O ↔ 𝒮 F p' x₀ O) ∧ ∀ x₀ O (h : 𝒮 F p x₀ O) (h' : 𝒮 F p' x₀ O), e F p x₀ O h = e F p' x₀ O h') {z : Ω → ℂ}
    {Q : Ω → RepCoords hG n j → Prop} (hQ : ∀ ω, ∀ᶠ v in 𝓝 ((RepArgs.ofBackground hG a (U ω) (h ω)).coords hG), Q ω v)
    (hS : ∀ ω O, IsOpen O → (∀ v ∈ O, Q ω v) → 𝒮 (F ω) (p ω) (RepArgs.ofBackground hG a (U ω) (h ω)) O)
    (hz : ∀ ω O (h' : 𝒮 (F ω) (p ω) (RepArgs.ofBackground hG a (U ω) (h ω)) O), e (F ω) (p ω) _ O h' ((RepArgs.ofBackground hG a (U ω) (h ω)).coords hG) = z ω) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), 1, h ω)) free z b := by
  refine HasPart.of_systems hP h𝒜 hle hU hh hfree fun ω => ?_
  obtain ⟨O, hO, hOo, hc⟩ := eventually_nhds_iff.1 (hQ ω)
  exact ⟨O, hS ω O hOo hO, hOo, hc, hz ω O _⟩

/-- The representative of a background has its own coordinates. -/
theorem RepArgs.ofCoords_ofBackground (hle : G.carrier ≤ G.complexified) {U : Config N n} (hU : ∀ μ z, U μ z ∈ G.carrier) {h : Fin j → Form1 N n}
    (hh : ∀ i μ z, h i μ z ∈ G.lieC) : (RepArgs.ofBackground hG a U h).ofCoords ((RepArgs.ofBackground hG a U h).coords hG) = RepArgs.ofBackground hG a U h :=
  RepArgs.ofCoords_coords (fun _ _ => (G.lieCSubmodule hG).zero_mem) (fun μ z => current_mem_lieC a hG (fun μ z => hle (hU μ z)) μ z) hh

end Near

section Value

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {P : Type*} {T : SeqDom}
  {V₁ : ScaleForms N (SequenceAverages.N0 T) → P → RepArgs N (SequenceAverages.N0 T) j → ℂ}
  {𝒟 : ScaleForms N (SequenceAverages.N0 T) → P → Set (RepArgs N (SequenceAverages.N0 T) j)} {b : ℝ}

omit [NeZero N] in
theorem OuterSys.congr {f : ScaleForms N (SequenceAverages.N0 T)} {p p' : P} (h1 : 𝒟 f p = 𝒟 f p') (h2 : V₁ f p = V₁ f p')
    {x₀ : RepArgs N (SequenceAverages.N0 T) j} {O : Set (RepCoords hG (SequenceAverages.N0 T) j)} (h : OuterSys hG V₁ 𝒟 b f p x₀ O) : OuterSys hG V₁ 𝒟 b f p' x₀ O :=
  ⟨fun z hz => h1 ▸ h.read z hz, h2 ▸ h.holo, fun z hz => h2 ▸ h.bd z hz⟩

/-- **The value of a function of the arguments at the background has a part.** -/
theorem HasPart.of_value (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {Y W : Finset (Site (SequenceAverages.N0 T))}
    {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 T))} {An : Finset (Site (SequenceAverages.N0 T))} (hV : ValInvariant G (PairConcrete.aC T) Y (Y ∩ W) Rb An V₁ 𝒟)
    {𝒜 : ScaleForms N (SequenceAverages.N0 T) → P → Set (BdArgs N (SequenceAverages.N0 T) j Y)}
    (h𝒜 : ∀ F p, 𝒜 F p ⊆ sysDat G Y W (OuterSys hG V₁ 𝒟 b) (PairConcrete.aC T) F p) {Ω : Type*} {F : Ω → ScaleForms N (SequenceAverages.N0 T)} {p : Ω → P}
    {U : Ω → Config N (SequenceAverages.N0 T)} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier) {h : Ω → Fin j → Form1 N (SequenceAverages.N0 T)}
    (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop} (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V₁ F p = V₁ F p') {z : Ω → ℂ}
    (h𝒟 : ∀ ω, ∀ᶠ v in 𝓝 ((RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).coords hG),
      (RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).ofCoords v ∈ 𝒟 (F ω) (p ω))
    (han : ∀ ω, AnalyticAt ℂ (fun v => V₁ (F ω) (p ω) ((RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).ofCoords v))
      ((RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).coords hG))
    (hb : ∀ ω, ∀ᶠ v in 𝓝 ((RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).coords hG),
      ‖V₁ (F ω) (p ω) ((RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)).ofCoords v)‖ ≤ b)
    (hz : ∀ ω, V₁ (F ω) (p ω) (RepArgs.ofBackground hG (PairConcrete.aC T) (U ω) (h ω)) = z ω) :
    HasPart G W Rb An 𝒜 F p (fun ω => (PairOn.ofCurrent (PairConcrete.aC T) hG Y (U ω), 1, h ω)) free z b := by
  refine HasPart.of_near (isReadPart_ofValue hGc (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne') hV) h𝒜 hle hU hh
    (fun hf F p p' => ⟨fun x₀ O => ⟨fun h => h.congr (hfree hf F p p').1 (hfree hf F p p').2, fun h => h.congr (hfree hf F p p').1.symm (hfree hf F p p').2.symm⟩,
      fun x₀ O _ _ => funext fun v => congrFun (hfree hf F p p').2 (x₀.ofCoords v)⟩)
    (fun ω => ((h𝒟 ω).and (han ω).eventually_analyticAt).and (hb ω))
    (fun ω O _ hO => ⟨fun v hv => (hO v hv).1.1, fun v hv => (hO v hv).1.2, fun v hv => (hO v hv).2⟩) fun ω O _ => ?_
  exact (congrArg (V₁ (F ω) (p ω)) (RepArgs.ofCoords_ofBackground hle (hU ω) (hh ω))).trans (hz ω)

end Value

section Split

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {P : Type*} {rM : ℝ} {F₀ : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F₀ hj hmw hC ΩD γ CD} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (SplitArgs N (TT))} {V : ScaleForms N (SequenceAverages.N0 (TT)) → P → SplitArgs N (TT) → ℂ} {b : ℝ}

/-- **The value of a potential which is read through a splitting at the background has a part.** -/
theorem HasPart.of_split (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hg : 0 < g) {D₁ D₂ : Set (Site (SequenceAverages.N0 (TT)))}
    (hV : ∀ f p, IsSplitPotential G D₁ D₂ (𝒟 f p) (V f p) b) {Y W : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
    {An : Finset (Site (SequenceAverages.N0 (TT)))} (hD₁ : ∀ y ∈ D₁, y ∈ Y ∩ W) (hD₂ : ∀ y ∈ D₂, y ∈ Y ∩ W)
    (hR : ∀ b ∈ Bo, b ∈ Sc → (fineRec hmw hC b).2 ∈ D₂ → fineRec hmw hC b ∈ Rb i)
    {𝒜 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (BdArgs N (SequenceAverages.N0 (TT)) j Y)}
    (h𝒜 : ∀ F p, 𝒜 F p ⊆ sysDat G Y W (SplitSys A g ϑ Sc Tc Bo i 𝒟) (PairConcrete.aC (TT)) F p) {Ω : Type*} {F : Ω → ScaleForms N (SequenceAverages.N0 (TT))} {p : Ω → P}
    {U : Ω → Config N (SequenceAverages.N0 (TT))} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier) {h : Ω → Fin j → Form1 N (SequenceAverages.N0 (TT))}
    (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop} (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V F p = V F p') {z : Ω → ℂ}
    (hsm : ∀ ω, ∀ b ∈ Bo, (RepArgs.ofBackground hG (PairConcrete.aC (TT)) (U ω) (h ω)).SmallAt hG g i (F ω) (fineRec hmw hC b))
    (h𝒟 : ∀ ω, ∀ᶠ v in 𝓝 ((RepArgs.ofBackground hG (PairConcrete.aC (TT)) (U ω) (h ω)).coords hG),
      ((RepArgs.ofBackground hG (PairConcrete.aC (TT)) (U ω) (h ω)).ofCoords v).splitArgs A g ϑ Sc Tc Bo i (F ω) ∈ 𝒟 (F ω) (p ω))
    (hz : ∀ ω, V (F ω) (p ω) ((RepArgs.ofBackground hG (PairConcrete.aC (TT)) (U ω) (h ω)).splitArgs A g ϑ Sc Tc Bo i (F ω)) = z ω) :
    HasPart G W Rb An 𝒜 F p (fun ω => (PairOn.ofCurrent (PairConcrete.aC (TT)) hG Y (U ω), 1, h ω)) free z b := by
  refine HasPart.of_near (isReadPart_ofSplit hGc hg hV hD₁ hD₂ hR) h𝒜 hle hU hh
    (fun hf F p p' => ⟨fun x₀ O => ⟨fun h => ⟨h.small, fun z hz => (hfree hf F p p').1 ▸ h.mem z hz⟩, fun h => ⟨h.small, fun z hz => (hfree hf F p p').1.symm ▸ h.mem z hz⟩⟩,
      fun x₀ O _ _ => funext fun v => congrFun (hfree hf F p p').2 _⟩)
    (fun ω => (?_ : ∀ᶠ v in _, ∀ b ∈ Bo, ((RepArgs.ofBackground hG (PairConcrete.aC (TT)) (U ω) (h ω)).ofCoords v).SmallAt hG g i (F ω) (fineRec hmw hC b)).and (h𝒟 ω))
    (fun ω O _ hO => ⟨fun v hv => (hO v hv).1, fun v hv => (hO v hv).2⟩) fun ω O _ => ?_
  · exact Filter.eventually_all.2 fun b => Filter.eventually_imp_distrib_left.2 fun hbo => (hsm ω b hbo).eventually (fun _ _ => (G.lieCSubmodule hG).zero_mem)
      (fun μ z => current_mem_lieC _ hG (fun μ z => hle (hU ω μ z)) μ z) (hh ω)
  · exact (congrArg (fun x : RepArgs N (SequenceAverages.N0 (TT)) j => V (F ω) (p ω) (x.splitArgs A g ϑ Sc Tc Bo i (F ω)))
      (RepArgs.ofCoords_ofBackground hle (hU ω) (hh ω))).trans (hz ω)

end Split

end CoreLean.WilsonLoop

end
