module

public import CoreLean.WilsonLoop.Core.StepDatOpen
public import CoreLean.WilsonLoop.Core.StepMembers
public import CoreLean.WilsonLoop.Core.ReadJacobian

@[expose] public section

/-!
# The set of arguments on which the parts of a new boundary term are defined

Core, the proof of `thm:step-density` ("The domains"): the parts of a new boundary term are defined at the arguments with the bounds of a step, for an outer variable with the
bounds of the tests, at the pairs at which the subtracted and the collected `𝐑`-terms are defined.

* `StepOuter`: the bounds of the outer variable: it has values in `𝔤`, is at most `φ₂` at the outer bonds and at most `φ₁` near the inner ones.
* `stepSet`: the set of the arguments; `isRelOpen_stepSet`; `mem_stepSet`: it contains the arguments of `stepDat` with smaller numbers.
* `exists_rep_of_mem_stepSet`: its arguments have a representative with the bounds of the step.
* `StepRep`: a representative with the bounds of a step; `StepRep.systemAt_inner`, `StepRep.systemAt_det`, `StepRep.systemAt_jac`: it has a system
  of these parts; `StepRep.eventually_cutDom`: its splitting stays in the domain of the cut walks.
* `stepSet_subset_sysDat`, `stepSet_subset_jacobianDat`: the sets of the parts contain the set of the arguments; `HasPart.of_stepSet`: a number with systems at the
  representatives of a step has a part on it.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {j : ℕ} {Y W : Finset (Site (SequenceAverages.N0 S))} {P : Type*}

variable (G) in
/-- **The bounds of the outer variable of a step** at the outer bonds `Bo`: values in `𝔤`, `g‖A'‖ < 1/64`, at most `φ₂`, and at most `φ₁` at the bonds `Nb` near the inner ones. -/
structure StepOuter {n : ℕ} (g φ₁ φ₂ : ℝ) (i : Fin j) (Bo Nb : Set (Fin 4 × Site n)) (F : ScaleForms N n) : Prop where
  mem : ∀ e ∈ Bo, F (i + 1) e.1 e.2 ∈ G.lie
  small : ∀ e ∈ Bo, g * ‖F (i + 1) e.1 e.2‖ < 1 / 64
  far : ∀ e ∈ Bo, ‖F (i + 1) e.1 e.2‖ ≤ φ₂
  near : ∀ e ∈ Nb, ‖F (i + 1) e.1 e.2‖ ≤ φ₁

/-- The bounds read the outer variable at the scale `i + 1` only; in particular the cut at the scale of the term does not change them. -/
theorem StepOuter.congr {n : ℕ} {g φ₁ φ₂ : ℝ} {i : Fin j} {Bo Nb : Set (Fin 4 × Site n)} {F F' : ScaleForms N n} (h : StepOuter G g φ₁ φ₂ i Bo Nb F)
    (e : F (i + 1) = F' (i + 1)) : StepOuter G g φ₁ φ₂ i Bo Nb F' :=
  ⟨e ▸ h.mem, e ▸ h.small, e ▸ h.far, e ▸ h.near⟩

/-- **The set of arguments on which the parts of a new boundary term are defined**, for an outer variable `F` and a parameter `p`. -/
def stepSet (hG : G.LieInput) (S : SeqDom) {Y : Finset (Site (SequenceAverages.N0 S))} (W : Finset (Site (SequenceAverages.N0 S))) (Yt Ys : Set (Tor (ellT S.L S.mT)))
    (βd t n' γ₀ θ : ℝ) (Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) (δ : Fin j → ℝ) (g φ₁ φ₂ : ℝ) (i : Fin j) (Nb : Set (Fin 4 × Site (SequenceAverages.N0 S)))
    (𝒬 : Set (PairOn N Y)) (𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)) (F : ScaleForms N (SequenceAverages.N0 S)) (p : P) :
    Set (BdArgs N (SequenceAverages.N0 S) j Y) :=
  {s | StepOuter G g φ₁ φ₂ i (Bo i) Nb F ∧ s.1 ∈ 𝒬} ∩ stepOpen hG S W Yt Ys βd t n' γ₀ (1 + θ) Bo δ (𝒟 F p)

variable {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ θ : ℝ} {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {g φ₁ φ₂ : ℝ} {i : Fin j}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : P}

/-- The set is open. -/
theorem isRelOpen_stepSet (hGc : IsClosed G.mats) (h𝒬 : TermPairSet G W 𝒬) :
    BdArgs.IsRelOpen G Set.univ (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p) := by
  refine BdArgs.IsRelOpen.inter (fun s hs hc => ?_) (isRelOpen_stepOpen hGc)
  exact (h𝒬.isRelOpen s hs.2 hc).mono fun _ ha s' e h1 h2 => ⟨hs.1, ha s' e h1 h2⟩

/-- **The set contains the arguments of `stepDat` with smaller numbers.** -/
theorem mem_stepSet (hGc : IsClosed G.mats) {ε θ' : ℝ} (hε : 0 < ε) (hθ : 0 ≤ θ) (hθ' : θ < θ') (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F)
    {s : BdArgs N (SequenceAverages.N0 S) j Y} (hs : s ∈ stepDat hG S W Yt Ys βd t n' γ₀ (1 + θ) Bo δ (𝒟 F p)) (hq : s.1 ∈ 𝒬) :
    s ∈ stepSet hG S W Yt Ys βd t (n' + ε) (γ₀ + ε) θ' Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p :=
  ⟨⟨hF, hq⟩, stepDat_subset_stepOpen hGc hε (by linarith only [hθ]) (by linarith only [hθ']) hs⟩

theorem stepSet_subset_stepDat : stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p ⊆ stepDat hG S W Yt Ys βd t n' γ₀ (1 + θ) Bo δ (𝒟 F p) :=
  fun _ hs => stepOpen_subset_stepDat hs.2

variable (hG S Yt Ys βd t n' γ₀ θ Bo δ g i) in
/-- **A representative with the bounds of a step**, for the outer variable `F` and the set `𝒟'` of the arguments of the potentials. -/
structure StepRep (𝒟' : Set (RepArgs N (SequenceAverages.N0 S) j)) (F : ScaleForms N (SequenceAverages.N0 S)) (x : RepArgs N (SequenceAverages.N0 S) j) : Prop where
  base : x.IsBase G
  forms : x.LieForms G
  field_mem : ∀ l μ y, x.h l μ y ∈ G.lieC
  arg : IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p
  bonds : ∀ e ∈ Bo i, x.SmallAt hG g i F e ∧ AdBound (x.r e.2) (1 + θ) ∧ ‖x.field i e‖ ≤ δ i
  near : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟'

/-- **The arguments of the set have a representative with the bounds of the step.** -/
theorem exists_rep_of_mem_stepSet {s : BdArgs N (SequenceAverages.N0 S) j Y} (hs : s ∈ stepSet hG S W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p) (hδ : δ i ≤ 1 / 32) :
    ∃ x : RepArgs N (SequenceAverages.N0 S) j, x.Represents G (aC S) W s ∧ StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x := by
  obtain ⟨-, x, hx, h1, h2, h3, h4, h5⟩ := stepSet_subset_stepDat hs
  exact ⟨x, hx, RepArgs.Represents.isBase (a := aC S) hx h2, ⟨hx.A_mem, hx.p_mem⟩, h3, h1,
    fun e he => ⟨⟨hs.1.1.mem e he, hs.1.1.small e he, (h4 i e he).2.trans_le hδ⟩, (h4 i e he).1, (h4 i e he).2.le⟩, h5⟩

/-- **The set of a part contains the arguments**, if every representative with the bounds of a step has a system. -/
theorem stepSet_subset_sysDat {𝒮 : ScaleForms N (SequenceAverages.N0 S) → P → RepArgs N (SequenceAverages.N0 S) j → Set (RepCoords hG (SequenceAverages.N0 S) j) → Prop}
    (hδ : δ i ≤ 1 / 32) (hS : ∀ x, StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x → x.SystemAt 𝒮 F p) :
    stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p ⊆ sysDat G Y W 𝒮 (aC S) F p := fun s hs => by
  obtain ⟨x, hx, h⟩ := exists_rep_of_mem_stepSet hs hδ
  exact RepArgs.Represents.mem_of_systemAt (a := aC S) hx h.base.r_mem h.field_mem (hS x hs.1.1 h)

/-- **A number with systems at the representatives of a step has a part** on the set of the arguments of the step. The value is that of a system at the representative of the
background. -/
theorem HasPart.of_stepSet {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
    {𝒮 : ScaleForms N (SequenceAverages.N0 S) → P → RepArgs N (SequenceAverages.N0 S) j → Set (RepCoords hG (SequenceAverages.N0 S) j) → Prop}
    {e : ∀ F p x₀ O, 𝒮 F p x₀ O → RepCoords hG (SequenceAverages.N0 S) j → ℂ} {b : ℝ}
    (hP : IsReadPart G W Rb An (sysDat G Y W 𝒮 (aC S)) (sysPart G Y W 𝒮 (aC S) e) b ∧ HasSystemValues G Y W 𝒮 (aC S) e) (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32)
    (hS : ∀ F p x, StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x → x.SystemAt 𝒮 F p) {Ω : Type*}
    {Fl : Ω → ScaleForms N (SequenceAverages.N0 S)} {pa : Ω → P} {U : Ω → Config N (SequenceAverages.N0 S)} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier)
    {h : Ω → Fin j → Form1 N (SequenceAverages.N0 S)} (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop}
    (hfree : free → ∀ F p p', (∀ x₀ O, 𝒮 F p x₀ O ↔ 𝒮 F p' x₀ O) ∧ ∀ x₀ O (h : 𝒮 F p x₀ O) (h' : 𝒮 F p' x₀ O), e F p x₀ O h = e F p' x₀ O h')
    (hbg : ∀ ω, StepOuter G g φ₁ φ₂ i (Bo i) Nb (Fl ω) ∧ StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 (Fl ω) (pa ω)) (Fl ω) (RepArgs.ofBackground hG (aC S) (U ω) (h ω))) {z : Ω → ℂ}
    (hz : ∀ ω O (hS : 𝒮 (Fl ω) (pa ω) (RepArgs.ofBackground hG (aC S) (U ω) (h ω)) O), (RepArgs.ofBackground hG (aC S) (U ω) (h ω)).coords hG ∈ O →
      e (Fl ω) (pa ω) _ O hS ((RepArgs.ofBackground hG (aC S) (U ω) (h ω)).coords hG) = z ω) :
    HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω)) free z b :=
  HasPart.of_systems hP (fun F p => stepSet_subset_sysDat hδ (hS F p)) hle hU hh hfree fun ω => by
    obtain ⟨O, hO, hc, hS'⟩ := hS _ _ _ (hbg ω).1 (hbg ω).2
    exact ⟨O, hS', hO, hc, hz ω O hS' hc⟩

/-- **The set of the terms of the Jacobian** contains the arguments, for bonds among the outer ones. -/
theorem stepSet_subset_jacobianDat {ι : Type*} {sb : Finset ι} {c : ι → Fin 4 × Site (SequenceAverages.N0 S)} (hc : ∀ k ∈ sb, c k ∈ Bo i) {η : ℝ} (hη : δ i ≤ η) :
    stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p ⊆ jacobianDat G sb c g η i F p := by
  intro s hs k hk
  obtain ⟨-, x, hx, -, h2, h3, h4, -⟩ := stepSet_subset_stepDat hs
  have e : unrotated i s (c k) = x.field i (c k) := by
    unfold unrotated RepArgs.field
    rw [hx.eq_r, hx.eq_h]
  rw [e]
  exact ⟨hs.1.1.mem _ (hc k hk), hs.1.1.small _ (hc k hk), GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (h2 _)) (h3 i _ _), (h4 i _ (hc k hk)).2.trans_le hη⟩

section Walks

open WalkBridge PartitionUnity MultiscaleAverages CompressedInverse ConcretePairing Contracted Contracted.Grid GridMaps WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw hC

variable {rM : ℝ} {F₀ : ActNums} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F₀ hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {ϑ : ℝ} {Sc Tc Bw : Set (Bd S n)}
  {Ysh : Set (Tor (ellT S.L S.mT))} {R : ℝ}

variable (A Yt Ys βd t n' γ₀ Ysh R) in
/-- **The conclusion of `cor:step-argument-admissible` for the arguments with the bounds of a step** (`exists_eventually_admissible`). -/
def StepAdm (j : ℕ) : Prop := ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.IsBase G → x.LieForms G → IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p → x.AdmNear A Ysh R

variable {x : RepArgs N (SequenceAverages.N0 S) j}

/-- **The system of the terms of the inner integral** of a union `X` of cubes: the numerical conditions are those of `prop:inner-pairs`. -/
theorem StepRep.systemAt_inner (hx : StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F) (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R j) (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hδ0 : 0 ≤ δ i)
    (hγr : 0 ≤ F₀.γr) (hSb : Sb ⊆ bStarO S n) {X Λ : Finset (scaleGrid S (n + 1)).Idx} {rr CA tI T₂ η κ E₀ ε₀ εV' D : ℝ} (ht : 0 < tI) (hX : IsReadable S Ysh (A.nearX Sb rr X))
    (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (hCR : CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) ≤ R) (hR : 1 < R) (hg : 0 < g) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hNb : ∀ b₀ ∈ bdsIn Sb X, ∀ c : LBond (TT), key S n b₀ = c.1 → ∀ b ∈ Bw, ∀ c' : LBond (TT), key S n b = c'.1 →
      (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → fineRec hmw hC b ∈ Nb)
    (hT₂ : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) < T₂)
    (hmean : F₀.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) < 1 / 3 * tI)
    (him : F₀.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) / R +
      F₀.meanBd (TT) CD * ((6 * θ * φ₂ + 10 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * (6 * θ * φ₂ + 10 * (g⁻¹ * δ i))) < η)
    {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    (hV₀ : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 F p) →
      IsPot G Λ Sb O κ E₀ ε₀ (5 / 3 * tI) fun Y z B => V₀ F p (x.ofCoords z) Y B)
    {E₁ ε₁ : ℝ} (hE₁ : 1 ≤ E₁) (hε₁0 : 0 ≤ ε₁) (hV₁ : ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 F p) →
      IsPot G Λ Sb O κ E₁ ε₁ (5 / 3 * tI) fun Y z B => V₀ F p (x.ofCoords z) Y B)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F₀.δI * (S.L : ℝ) ^ S.mM) (hE₀ : 1 ≤ E₀) (hε₀ : 0 ≤ ε₀)
    (hε₁ : ε₁ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂ ≤ εV')
    (hε₂ : (E₁ + 32 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * tI ^ 2) * (ε₁ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) ≤ E₀ * εV') :
    x.SystemAt (InnerSys A Sb g ϑ Sc Tc Bw i X rr CA tI T₂ η κ E₀ (ε₀ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) εV' Λ V₀ 𝒟 ht) F p :=
  RepArgs.systemAt_inner (A := A) (D := D) (φ₁ := φ₁) (φ₂ := φ₂) (δ := δ i) (θ := θ) (R := R) hx.base hx.forms hx.field_mem hγr hSb ht hCA hCR hR
    ((hA x hx.base hx.forms hx.arg).mono fun z hz a ha => hz a ha _ hX) hg hφ₁ hφ₂ hδ0 hθ hθ1
    (fun b hb' => (hx.bonds _ (hBw b hb')).1) (fun b hb' => (hx.bonds _ (hBw b hb')).2.1) (fun b hb' => hF.far _ (hBw b hb')) (fun b hb' => (hx.bonds _ (hBw b hb')).2.2)
    (fun b₀ hb₀ c hc b hb' c' hc' hd => hF.near _ (hNb b₀ hb₀ c hc b hb' c' hc' hd)) hT₂ hmean him hx.near (hV₀ x hx.base) hE₁ hε₁0 (hV₁ x hx.base) hM hκ hκM hE₀ hε₀ hε₁ hε₂

/-- **The splitting stays in the domain of the cut walks** near a representative with the bounds of a step. -/
theorem StepRep.eventually_cutDom (hx : StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x) (hle : G.carrier ≤ G.complexified) (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R j) (hR : 1 ≤ R)
    (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hg : 0 < g)
    (hSb : ∀ b ∈ Bw, ∀ c : LBond (TT), key S n b = c.1 → c ∈ A.outerSet Sb) {Yc : Finset A.cubes.Idx} (hY : IsReadable S Ysh (CoreLean.WilsonLoop.cubeSet A.cubes Yc)) {tO : ℝ}
    (ht : ∀ c : LBond (TT), WalkFamilies.cm c ∈ CoreLean.WilsonLoop.cubeSet A.cubes Yc → ‖A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bw i F) c‖ < tO) :
    ∀ᶠ z in 𝓝 (x.coords hG), RepArgs.splitArgs A g ϑ Sc Tc Bw i F (x.ofCoords z) ∈ A.cutDom Sb Yc tO :=
  RepArgs.eventually_cutDom hg hx.base hx.forms hx.field_mem (fun b hb' => (hx.bonds _ (hBw b hb')).1) hSb
    (((hA x hx.base hx.forms hx.arg).quad hle hx.base hR).mono fun _ hz => hz _ hY) ht

end Walks

section Setting

variable {Ps : PairTerms.Setting} {Y W : Finset (Site (SequenceAverages.N0 Ps.S))} {Yt Ys Ysh : Set (Tor (ellT Ps.S.L Ps.S.mT))} {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 Ps.S))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 Ps.S))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 Ps.S) → P → Set (RepArgs N (SequenceAverages.N0 Ps.S) j)}
  {F : ScaleForms N (SequenceAverages.N0 Ps.S)}

variable (hG Ps Yt Ys βd t n' γ₀ Ysh) in
/-- The quadruples of the arguments with the bounds of a step are admissible for the walks of the determinant and of the functions `𝗓_c`. -/
def SettingAdm (j : ℕ) : Prop := ∀ x : RepArgs N (SequenceAverages.N0 Ps.T) j, x.IsBase G → x.LieForms G → IsStepArg hG Ps.S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p →
  ∀ᶠ z in 𝓝 (x.coords hG), ∀ X : Set (Site (SequenceAverages.N0 Ps.T)), IsReadable Ps.S Ysh X → WalkFamilies.Admissible Ps.hD Ps.RW (Ps.Q G) X (x.ofCoords z).quad

variable {x : RepArgs N (SequenceAverages.N0 Ps.S) j} {𝒟' : Set (RepArgs N (SequenceAverages.N0 Ps.S) j)}

/-- **The system of a determinant term.** -/
theorem StepRep.systemAt_det (hx : StepRep hG Ps.S Yt Ys βd t n' γ₀ θ Bo δ g i 𝒟' F x) (hA : SettingAdm hG βd t n' γ₀ Ps Yt Ys Ysh j) {Wf : Set (Site (SequenceAverages.N0 Ps.T))}
    (hWf : IsReadable Ps.S Ysh Wf) : RepArgs.SystemAt (n := SequenceAverages.N0 Ps.T) (detSys hG Wf) F p x :=
  RepArgs.systemAt_det (Ps := Ps) (hA x hx.base hx.forms hx.arg) hWf

/-- **The system of the function `𝗓_c`.** -/
theorem StepRep.systemAt_jac (hx : StepRep hG Ps.S Yt Ys βd t n' γ₀ θ Bo δ g i 𝒟' F x) (hA : SettingAdm hG βd t n' γ₀ Ps Yt Ys Ysh j) {c₀ : ℝ} (hc₀ : Ps.cGam ≤ c₀) (hR3 : 3 ≤ Ps.S.R)
    {Z : Set (Tor (ellT Ps.S.L Ps.S.mT))} (hZ : IsReadable Ps.S Ysh (WalkFamilies.Xminus Ps.T Z)) {c : Fin 4 × Site (MultiscaleAverages.nn (hS Ps.S) Ps.S.mT Ps.S.k (Ps.n + 1))} (hc : c ∈ cO Ps.S Ps.n)
    (hball : ∀ z, dist z (levelPoint Ps.S (Ps.n + 1) c.2) ≤ gridSide Ps.S (Ps.S.L ^ Ps.S.mM) Ps.n → z ∈ Z) :
    RepArgs.SystemAt (n := SequenceAverages.N0 Ps.T) (jacSys hG Ps.S Ps.n c₀ (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c)) F p x :=
  RepArgs.systemAt_jac (Ps := Ps) (hA x hx.base hx.forms hx.arg) hc₀ hR3 hZ hc hball

end Setting

end CoreLean.WilsonLoop

end
