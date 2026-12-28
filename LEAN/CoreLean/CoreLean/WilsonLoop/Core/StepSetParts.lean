module

public import CoreLean.WilsonLoop.Core.StepSet
public import CoreLean.WilsonLoop.Core.InnerAtBackground
public import CoreLean.WilsonLoop.Core.WeightsAtBackground

@[expose] public section

/-!
# The terms of a new boundary term as parts on the set of the arguments of a step

Core, the proof of `thm:step-density` (`eq:new-boundary-term`, "The domains"): each of the terms of a new boundary term is defined on the set `stepSet` of the arguments with
the bounds of a step, with its bound, and has its value at the backgrounds.

* `StepBg`: backgrounds, boundary fields, and outer variables with the bounds of a step.
* `StepBg.det`: the terms of the determinant; `StepBg.exists_jacAt`: the functions `𝗓_c`; `StepBg.inner`: the terms of the inner integral; `StepBg.split`: the potentials which
  are read through a splitting; `StepBg.argPotential`: the potentials of the step at the outer field; `StepBg.exists_jacobian`: the terms of the Jacobian.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

universe v

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {Ω : Type*} {pa : Ω → P}

section General

variable {S : SeqDom} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
  {An : Finset (Site (SequenceAverages.N0 S))} {Fl : Ω → ScaleForms N (SequenceAverages.N0 S)} {U : Ω → Config N (SequenceAverages.N0 S)}
  {h : Ω → Fin j → Form1 N (SequenceAverages.N0 S)}

/-- **Backgrounds with the bounds of a step**: a family of gauge fields `U ω`, boundary fields `h ω`, and outer variables `Fl ω`. -/
structure StepBg (hG : G.LieInput) (S : SeqDom) (Yt Ys : Set (Tor (ellT S.L S.mT))) (βd t n' γ₀ θ : ℝ) (Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) (δ : Fin j → ℝ)
    (g φ₁ φ₂ : ℝ) (i : Fin j) (Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))) (𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j))
    (Fl : Ω → ScaleForms N (SequenceAverages.N0 S)) (pa : Ω → P) (U : Ω → Config N (SequenceAverages.N0 S)) (h : Ω → Fin j → Form1 N (SequenceAverages.N0 S)) : Prop where
  U_mem : ∀ ω μ z, U ω μ z ∈ G.carrier
  h_mem : ∀ ω i μ z, h ω i μ z ∈ G.lieC
  outer : ∀ ω, StepOuter G g φ₁ φ₂ i (Bo i) Nb (Fl ω)
  rep : ∀ ω, StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 (Fl ω) (pa ω)) (Fl ω) (RepArgs.ofBackground hG (aC S) (U ω) (h ω))

/-- **The potentials of the step at the outer field** are parts on the set of the arguments. -/
theorem StepBg.argPotential (hb : StepBg hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32)
    {n : ℕ} {R : Set (Bd S n)} {tV b : ℝ} (ht : 0 < tV) {V : ScaleForms N (SequenceAverages.N0 S) → P → RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ}
    (hV : ∀ F p, IsArgPotential hG Y (Y ∩ W) Rb An F (𝒟 F p) R tV (V F p) b) (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V F p = V F p') :
    HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω)) free
      (fun ω => V (Fl ω) (pa ω) (RepArgs.ofBackground hG (aC S) (U ω) (h ω)) 0) b :=
  HasPart.of_argPotential hGc hle ht hV (fun F p s hs => by
    obtain ⟨x, hx, k⟩ := exists_rep_of_mem_stepSet hs hδ
    exact ⟨x, hx, k.base.r_mem, k.field_mem, k.near⟩) hb.U_mem hb.h_mem hfree (fun ω => (hb.rep ω).near) fun _ => rfl

/-- **The terms of the Jacobian** are parts on the set of the arguments. -/
theorem StepBg.exists_jacobian : ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j}
    {free : Prop} {Ω : Type*} {pa : Ω → P} {S : SeqDom} {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))}
    {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)}
    {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)} {An : Finset (Site (SequenceAverages.N0 S))}
    {Fl : Ω → ScaleForms N (SequenceAverages.N0 S)} {U : Ω → Config N (SequenceAverages.N0 S)} {h : Ω → Fin j → Form1 N (SequenceAverages.N0 S)}
    {ι : Type*} {β : Type v} {sb : Finset ι} {c : ι → Fin 4 × Site (SequenceAverages.N0 S)} {b : ι → β} {ϑ : ℝ} {Tb : Set β},
    0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → C * δ i ≤ ϑ → (∀ k ∈ sb, c k ∈ Bo i ∧ (c k).2 ∈ Y ∧ c k ∈ Rb i) →
      HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω)) free
        (fun ω => jacobianVal hG sb c b g ϑ Tb i (Fl ω) (pa ω) ((PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω) : BdArgs N _ j Y))
        (sb.card * (C * Module.finrank ℝ (GaugeGroup.LieSpace hG) * δ i / ϑ)) := by
  obtain ⟨C, hC, K⟩ := exists_isReadPart_jacobian.{v}
  refine ⟨C, hC, ?_⟩
  intro N _ G hG j P βd t n' γ₀ θ g φ₁ φ₂ δ i free Ω pa S Y W Yt Ys Bo Rb Nb 𝒬 𝒟 An Fl U h ι β sb c b ϑ Tb hg hϑ hϑ' hη hc
  exact ⟨_, _, K hg hϑ hϑ' hη fun k hk => (hc k hk).2, fun F p => stepSet_subset_jacobianDat (fun k hk => (hc k hk).1) le_rfl, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

end General

section Walks

open WalkBridge PartitionUnity MultiscaleAverages CompressedInverse ConcretePairing Contracted Contracted.Grid GridMaps WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw hC

variable {S : SeqDom} {rM : ℝ} {F₀ : ActNums} {n : ℕ} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F₀ hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {ϑ : ℝ} {Sc Tc Bw : Set (Bd S n)}
  {Ysh : Set (Tor (ellT S.L S.mT))} {R : ℝ}
  {Y W : Finset (Site (SequenceAverages.N0 (TT)))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (TT)))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)}
  {An : Finset (Site (SequenceAverages.N0 (TT)))} {Fl : Ω → ScaleForms N (SequenceAverages.N0 (TT))} {U : Ω → Config N (SequenceAverages.N0 (TT))}
  {h : Ω → Fin j → Form1 N (SequenceAverages.N0 (TT))}

/-- **The potentials which are read through a splitting** (those of the tail, of `ℜ`, and of `𝔚`) are parts on the set of the arguments, if the splitting stays in the set `𝒟s` of the
potential near every representative with the bounds of a step. -/
theorem StepBg.split (hb : StepBg hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32)
    (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hg : 0 < g) {𝒟s : Set (SplitArgs N (TT))}
    (hs : ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x →
      ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ Sc Tc Bw i F ∈ 𝒟s)
    {D₁ D₂ : Set (Site (SequenceAverages.N0 (TT)))} {b : ℝ} {V : SplitArgs N (TT) → ℂ} (hV : IsSplitPotential G D₁ D₂ 𝒟s V b)
    (hD₁ : ∀ y ∈ D₁, y ∈ Y ∩ W) (hD₂ : ∀ y ∈ D₂, y ∈ Y ∩ W) (hRb : ∀ b ∈ Bw, b ∈ Sc → (fineRec hmw hC b).2 ∈ D₂ → fineRec hmw hC b ∈ Rb i) :
    HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω)) free
      (fun ω => V ((RepArgs.ofBackground hG (aC S) (U ω) (h ω)).splitArgs A g ϑ Sc Tc Bw i (Fl ω))) b := by
  refine HasPart.of_stepSet (S := S) (𝒟 := 𝒟) (isReadPart_ofSplit (𝒟 := fun _ _ => 𝒟s) (V := fun _ _ => V) hGc hg (fun _ _ => hV) hD₁ hD₂ hRb) hle hδ
    (fun F p x hF hx => RepArgs.systemAt_split hx.forms hx.field_mem (fun b hb' => (hx.bonds _ (hBw b hb')).1) (hs F p x hF hx)) hb.U_mem hb.h_mem
    (fun _ _ _ _ => ⟨fun _ _ => ⟨fun h => ⟨h.small, h.mem⟩, fun h => ⟨h.small, h.mem⟩⟩, fun _ _ _ _ => rfl⟩) (fun ω => ⟨hb.outer ω, hb.rep ω⟩) fun ω O _ _ => ?_
  exact congrArg (fun x : RepArgs N (SequenceAverages.N0 (TT)) j => V (x.splitArgs A g ϑ Sc Tc Bw i (Fl ω)))
    (RepArgs.ofCoords_ofBackground hle (hb.U_mem ω) (hb.h_mem ω))

/-- **The terms of the inner integral** are parts on the set of the arguments. The value at a background is that of an inner system of the background with the same outer field and
the same potentials. -/
theorem StepBg.inner (hb : StepBg hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32)
    (hδ0 : 0 ≤ δ i) (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R j) (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hRX : 32 * S.L ≤ F₀.RX + 9) (hγr : 0 ≤ F₀.γr) (hSb : Sb ⊆ bStarO S n)
    {X Λ : Finset (scaleGrid S (n + 1)).Idx} {rr CA tI T₂ η κ E₀ ε₀ εV' D : ℝ} (ht : 0 < tI) (hX : IsReadable S Ysh (A.nearX Sb rr X))
    (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (hCR : CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) ≤ R) (hR : 1 < R) (hg : 0 < g) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hNb : ∀ b₀ ∈ bdsIn Sb X, ∀ c : LBond (TT), key S n b₀ = c.1 → ∀ b ∈ Bw, ∀ c' : LBond (TT), key S n b = c'.1 →
      (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → fineRec hmw hC b ∈ Nb)
    (hT₂ : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) < T₂)
    (hmean : F₀.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) < 1 / 3 * tI)
    (him : F₀.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) / R +
      F₀.meanBd (TT) CD * ((6 * θ * φ₂ + 10 * (g⁻¹ * δ i)) + Real.exp (-(F₀.δI / 8 * D)) * (6 * θ * φ₂ + 10 * (g⁻¹ * δ i))) < η)
    {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    (hV₀ : ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 F p) →
      IsPot G Λ Sb O κ E₀ ε₀ (5 / 3 * tI) fun Y z B => V₀ F p (x.ofCoords z) Y B)
    {E₁ ε₁ : ℝ} (hE₁ : 1 ≤ E₁) (hε₁0 : 0 ≤ ε₁) (hV₁ : ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (TT)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O →
      (∀ z ∈ O, x.ofCoords z ∈ 𝒟 F p) → IsPot G Λ Sb O κ E₁ ε₁ (5 / 3 * tI) fun Y z B => V₀ F p (x.ofCoords z) Y B)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F₀.δI * (S.L : ℝ) ^ S.mM) (hE₀ : 1 ≤ E₀) (hε₀ : 0 ≤ ε₀)
    (hε₁ : ε₁ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂ ≤ εV')
    (hε₂ : (E₁ + 32 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * tI ^ 2) * (ε₁ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) ≤ E₀ * εV')
    -- the bound
    {cA Cr : ℝ} (hc : ActConst F₀ N (Module.finrank ℝ (HS hG)) cA CA Cr) (hη : 0 ≤ η) (hcond : ActCond F₀ S cA CA κ εV' (4 / 3 * tI))
    (hθM : thM F₀ N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) tI (thM F₀ N Cr ((S.L : ℝ) ^ S.mM) η) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)))
    (hD : ∀ y ∈ A.nearX Sb rr X ∩ walkZone A.hD F₀.RW, y ∈ Y ∩ W) (hRb : ∀ b ∈ Bw, b ∈ Sc → (fineRec hmw hC b).2 ∈ A.nearX Sb rr X ∩ walkZone A.hD F₀.RW → fineRec hmw hC b ∈ Rb i)
    (hV : PotInvariant G hj hmw hC Y (Y ∩ W) Rb An Sb X tI V₀ 𝒟) (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V₀ F p = V₀ F p')
    -- the systems of the backgrounds
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Ω → Set Pr} {T₂' η' : ℝ} {w₂ : Ω → Pr → QuadCoord hG (S := TT)}
    {f₂ : Ω → Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ} (h₂ : ∀ ω, A.IsInnerSystem Sb rr Finset.univ (𝓛 ω) CA tI T₂' η' (U ω) (w₂ ω) (f₂ ω))
    {V₂ : Ω → Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (hP₂ : ∀ ω, IsPot G Λ Sb (𝓛 ω) κ E₀ (ε₀ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) (5 / 3 * tI) (A.innerV Sb rr Finset.univ (U ω) (w₂ ω) (f₂ ω) (V₂ ω)))
    {l : Ω → Pr} (hl : ∀ ω, l ω ∈ 𝓛 ω)
    (hq : ∀ ω, WalkFamilies.pt hG (U ω) (w₂ ω (l ω)) = ⟨U ω, 0, 0, _root_.CoreLean.current (aC (TT)) hG (U ω)⟩)
    (hf : ∀ ω c, f₂ ω (l ω) c = A.lif ((RepArgs.ofBackground hG (aC (TT)) (U ω) (h ω)).outerFd hG hmw hC g ϑ Sc Tc Bw i (Fl ω)) c)
    (hVe : ∀ ω Y, WalkFamilies.Meets Λ Y → coarseSet S hj Y ⊆ X → ∀ B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * tI),
      V₂ ω Y (l ω) B = V₀ (Fl ω) (pa ω) (RepArgs.ofBackground hG (aC (TT)) (U ω) (h ω)) Y B) :
    HasPart G W Rb An (stepSet hG S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC S) hG Y (U ω), 1, h ω)) free
      (fun ω => A.innerE Sb rr Finset.univ (U ω) (w₂ ω) (f₂ ω) ht (hP₂ ω) (l ω) X)
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) tI (thM F₀ N Cr ((S.L : ℝ) ^ S.mM) η) * Real.exp (-(23 / 20 * κ * (scaleGrid S (n + 1)).d X ∅))) := by
  refine HasPart.of_stepSet (S := S) (𝒟 := 𝒟) (isReadPart_inner hGc hle hRX hγr hSb hCA hc ht hη hcond hθM hκ₂ hε hD hRb hV) hle hδ
    (fun F p x hF hx => hx.systemAt_inner (D := D) (ϑ := ϑ) (Sc := Sc) (Tc := Tc) hF hA hBw hδ0 hγr hSb ht hX hCA hCR hR hg hφ₁ hφ₂ hθ hθ1 hNb hT₂ hmean him (hV₀ F p) hE₁ hε₁0 (hV₁ F p) hM hκ hκM hE₀ hε₀ hε₁ hε₂)
    hb.U_mem hb.h_mem (fun hf F p p' => ?_) (fun ω => ⟨hb.outer ω, hb.rep ω⟩) fun ω O hS hO => ?_
  · obtain ⟨e1, e2⟩ := hfree hf F p p'
    have key : ∀ (x₀ : RepArgs N (SequenceAverages.N0 (TT)) j) (O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j))
        (v v' : RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ), v = v' →
        ∀ (k : IsPot G Λ Sb O κ E₀ (ε₀ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) (5 / 3 * tI) (A.innerV Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG)
            (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bw i F)) fun Y z B => v (x₀.ofCoords z) Y B))
          (k' : IsPot G Λ Sb O κ E₀ (ε₀ + F₀.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr tI T₂) (5 / 3 * tI) (A.innerV Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG)
            (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bw i F)) fun Y z B => v' (x₀.ofCoords z) Y B)),
          (fun z => A.innerE Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bw i F)) ht k z X) =
            fun z => A.innerE Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bw i F)) ht k' z X := by
      rintro x₀ O v _ rfl k k'
      rfl
    exact ⟨fun x₀ O => ⟨fun k => ⟨e1 ▸ k.read, k.small, k.inner, e2 ▸ k.pot, fun μ h1 h2 => by simpa only [e2] using k.shift μ h1 h2⟩,
      fun k => ⟨e1 ▸ k.read, k.small, k.inner, e2 ▸ k.pot, fun μ h1 h2 => by simpa only [e2] using k.shift μ h1 h2⟩⟩,
      fun x₀ O k k' => key x₀ O _ _ e2 k.pot k'.pot⟩
  · have e0 := RepArgs.ofCoords_ofBackground (hG := hG) (a := aC (TT)) hle (hb.U_mem ω) (hb.h_mem ω)
    refine innerSysE_eq_innerE hle hRX hγr hSb hCA ht hS (hb.rep ω).base hO (h₂ ω) (Finset.subset_univ X) (hP₂ ω) (hl ω) ?_ (fun c _ => ?_) fun Y hY hYX B hB => ?_
    · exact (hq ω).trans (RepArgs.quad_ofBackground.symm.trans (congrArg (fun x : RepArgs N (SequenceAverages.N0 (TT)) j => x.quad) e0.symm))
    · exact (hf ω c).trans (congrArg (fun x : RepArgs N (SequenceAverages.N0 (TT)) j => A.lif (x.outerFd hG hmw hC g ϑ Sc Tc Bw i (Fl ω)) c) e0.symm)
    · exact (hVe ω Y hY hYX B hB).trans (congrArg (fun x : RepArgs N (SequenceAverages.N0 (TT)) j => V₀ (Fl ω) (pa ω) x Y B) e0.symm)

end Walks

section Setting

variable {Ps : PairTerms.Setting} {Y W : Finset (Site (SequenceAverages.N0 Ps.T))} {Yt Ys Ysh : Set (Tor (ellT Ps.S.L Ps.S.mT))}
  {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 Ps.T))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 Ps.T))} {𝒬 : Set (PairOn N Y)}
  {𝒟 : ScaleForms N (SequenceAverages.N0 Ps.T) → P → Set (RepArgs N (SequenceAverages.N0 Ps.T) j)} {An : Finset (Site (SequenceAverages.N0 Ps.T))}
  {Fl : Ω → ScaleForms N (SequenceAverages.N0 Ps.T)} {U : Ω → Config N (SequenceAverages.N0 Ps.T)} {h : Ω → Fin j → Form1 N (SequenceAverages.N0 Ps.T)}

/-- **The terms of the determinant** are parts on the set of the arguments. -/
theorem StepBg.det (hb : StepBg hG Ps.S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) (hδ : δ i ≤ 1 / 32)
    (hA : SettingAdm hG βd t n' γ₀ Ps Yt Ys Ysh j) (D : PairTerms.DetData Ps G) {C : Finset (Tor (ellT Ps.S.L Ps.S.mT))} {Wf : Set (Site (SequenceAverages.N0 Ps.T))}
    (hWr : IsReadable Ps.S Ysh Wf)
    (hWf : ∀ ω₁ : RWalk Ps.hD Ps.RW, Xplus Ps.n ω₁ ⊆ ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c → ω₁.X ⊆ Wf)
    (hC : ∀ c ∈ C, c ∈ Lat (ellT Ps.T.L Ps.T.mT) (piSide (S := Ps.T) Ps.m Ps.n)) (hD : ∀ y ∈ (Ps.T.ef ⁻¹' ⋃ c ∈ C, cell (piSide (S := Ps.T) Ps.m Ps.n) c) ∩ walkZone Ps.hD Ps.RW, y ∈ Y ∩ W) :
    HasPart G W Rb An (stepSet hG Ps.S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC Ps.S) hG Y (U ω), 1, h ω)) free
      (fun ω => WalkFamilies.Ed hG Ps.hmn D.ω D.K D.Sset C ⟨U ω, 0, 0, _root_.CoreLean.current (aC Ps.T) hG (U ω)⟩) (D.Cdet hG * C.card * Real.exp (-(D.κ₁ - 1) * C.card)) := by
  refine HasPart.of_stepSet (S := Ps.S) (𝒟 := 𝒟) (isReadPart_det hGc hle hWf hC hD) hle hδ (fun F p x _ hx => hx.systemAt_det hA hWr) hb.U_mem hb.h_mem
    (fun _ _ _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩) (fun ω => ⟨hb.outer ω, hb.rep ω⟩) fun ω O _ _ => ?_
  exact congrArg (WalkFamilies.Ed hG Ps.hmn D.ω D.K D.Sset C) ((congrArg (fun x : RepArgs N (SequenceAverages.N0 Ps.T) j => x.quad)
    (RepArgs.ofCoords_ofBackground hle (hb.U_mem ω) (hb.h_mem ω))).trans RepArgs.quad_ofBackground)

omit [NeZero N] in
/-- **The functions `𝗓_c`** are parts on the set of the arguments (`lem:jacobian-factor`), if the number `c_Γ` of the walks is small. -/
theorem StepBg.exists_jacAt [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hb : ℕ) (hh : 28 ≤ 2 * hb + 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {Ω : Type*} {pa : Ω → P} {Ps : PairTerms.Setting}
      {Y W : Finset (Site (SequenceAverages.N0 Ps.T))} {Yt Ys Ysh : Set (Tor (ellT Ps.S.L Ps.S.mT))} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 Ps.T))}
      {Nb : Set (Fin 4 × Site (SequenceAverages.N0 Ps.T))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 Ps.T) → P → Set (RepArgs N (SequenceAverages.N0 Ps.T) j)}
      {An : Finset (Site (SequenceAverages.N0 Ps.T))} {Fl : Ω → ScaleForms N (SequenceAverages.N0 Ps.T)} {U : Ω → Config N (SequenceAverages.N0 Ps.T)}
      {h : Ω → Fin j → Form1 N (SequenceAverages.N0 Ps.T)}, hS Ps.S = hb → (∀ l, 4 * hS Ps.S + 4 ≤ MultiscaleAverages.nn (hS Ps.S) Ps.S.mT Ps.S.k l) →
      8 * hS Ps.S + 8 ≤ MultiscaleAverages.nn (hS Ps.S) Ps.S.mT Ps.S.k Ps.n → Ps.cGam ≤ c₀ → 3 ≤ Ps.S.R →
      StepBg hG Ps.S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h → δ i ≤ 1 / 32 → SettingAdm hG βd t n' γ₀ Ps Yt Ys Ysh j →
      ∀ {Z : Set (Tor (ellT Ps.S.L Ps.S.mT))}, IsReadable Ps.S Ysh (WalkFamilies.Xminus Ps.T Z) →
      ∀ {c : Fin 4 × Site (MultiscaleAverages.nn (hS Ps.S) Ps.S.mT Ps.S.k (Ps.n + 1))}, c ∈ cO Ps.S Ps.n →
        (∀ z, dist z (levelPoint Ps.S (Ps.n + 1) c.2) ≤ gridSide Ps.S (Ps.S.L ^ Ps.S.mM) Ps.n → z ∈ Z) →
        (∀ x ∈ jacBox Ps.S Ps.n (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c), x ∈ Y ∩ W) →
        HasPart G W Rb An (stepSet hG Ps.S (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa (fun ω => (PairOn.ofCurrent (aC Ps.S) hG Y (U ω), 1, h ω)) free
          (fun ω => jacAt hG Ps.S Ps.n (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c) c.1 (U ω)) ((Module.finrank ℝ (JacReal.VR hG) : ℝ) / 3) := by
  obtain ⟨c₀, hc₀, K⟩ := exists_isReadPart_jacAt (hG := hG) hGc hconn hb hh
  refine ⟨c₀, hc₀, ?_⟩
  intro j P βd t n' γ₀ θ g φ₁ φ₂ δ i free Ω pa Ps Y W Yt Ys Ysh Bo Rb Nb 𝒬 𝒟 An Fl U h h1 h2 h3 hc hR3 hB hδ hA Z hZ c hcO hball hbox
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  refine HasPart.of_stepSet (S := Ps.S) (𝒟 := 𝒟) (K Ps.S h1 h2 Ps.hn.le h3 (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c) c.1 hbox) hle hδ
    (fun F p x _ hx => hx.systemAt_jac hA hc hR3 hZ hcO hball) hB.U_mem hB.h_mem (fun _ _ _ _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩)
    (fun ω => ⟨hB.outer ω, hB.rep ω⟩) fun ω O _ _ => ?_
  exact congrArg (jacAt hG Ps.S Ps.n (RetainedUnit.cm (hS Ps.S) Ps.S.mT Ps.S.k Ps.n c) c.1) ((congrArg (fun x : RepArgs N (SequenceAverages.N0 Ps.S) j => x.config (aC Ps.S))
    (RepArgs.ofCoords_ofBackground (n := SequenceAverages.N0 Ps.S) hle (hB.U_mem ω) (hB.h_mem ω))).trans RepArgs.config_ofBackground)

end Setting

end CoreLean.WilsonLoop

end
