module

public import CoreLean.WilsonLoop.Core.StepFamilyParts
public import CoreLean.WilsonLoop.Core.StepSplitSets

@[expose] public section

/-!
# The collected potentials for a family of steps

Core, the proof of `thm:step-density` (`eq:new-boundary-term`): the outer potentials `v'(X)` with those of the tail, and the terms `ℜ(X)` and `𝔚(X)` of the weights have parts
on the set of the arguments of a step.

* `HasPart.splitPolymer`: potentials which are read through a splitting, collected into the domains of the next scale, at the outer fields of the steps.
* `HasPart.outerPolymer`: the outer potentials; `HasPart.remPolymer`: the terms `ℜ(X)`; `HasPart.chgPolymer`: the terms `𝔚(X)`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
  {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (S ω₀).seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} [Fact ((S ω₀).seqDom.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
  {Λ : Finset (C.r (n + 1) hk).Idx} {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ ϑ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P}
  {Y W : Finset (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Yt Ys : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {𝒬 : Set (PairOn N Y)}
  {𝒟 : ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → P → Set (RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j)}
  {An : Finset (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))}
  {U : Ωs → Config N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))} {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}

/-- The outer field of a step of the family on the bonds of the layers. -/
def outerDataAt (A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG) (ω : Ωs) : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ :=
  A.dataOf (S ω₀).size_eq (σ.outerBonds Λ) ((S ω).outerField Λ (A' ω))

/-- The outer variable of a step of the family on the bonds of the layers. -/
def outerVarAt (A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG) (ω : Ωs) : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ :=
  A.dataOf (S ω₀).size_eq (σ.outerBonds Λ) (A' ω)

variable {H' : CubeGrid (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))} {X : Finset H'.Idx}

/-- **Potentials which are read through a splitting, collected into a domain `X`** of the next scale, are a part on the set of the arguments; the value is taken at the outer
fields of the steps and their differences from the outer variables. -/
theorem HasPart.splitPolymer (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    {𝒟s : Finset A.cubes.Idx → Set (SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC))}
    (hs : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j,
      StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x →
      ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ ((S ω₀).castBonds (S ω₀).boundaryBonds) ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
        (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) i F ∈ 𝒟s Y')
    {D₁ D₂ : Finset A.cubes.Idx → Set (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {b : Finset A.cubes.Idx → ℝ}
    {V : Finset A.cubes.Idx → SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC) → ℂ}
    (hV : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → IsSplitPotential G (D₁ Y') (D₂ Y') (𝒟s Y') (V Y') (b Y'))
    (hD : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → (∀ y ∈ D₁ Y', y ∈ Y ∩ W) ∧ (∀ y ∈ D₂ Y', y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds → (fineRec hmw hC b).2 ∈ D₂ Y' → fineRec hmw hC b ∈ Rb i) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
      (fun ω => A.remainderTerm H' (fun Y' => V Y' ⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), outerDataAt S ω₀ A A' ω,
        outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω⟩) X)
      (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X), b Y') := by
  refine HasPart.remainderTerm A fun Y' hY' hX' => ?_
  obtain ⟨h1, h2, h3⟩ := hD Y' hY' hX'
  refine HasPart.congr (StepBg.split hb hGc hle hδ hBw hg (hs Y' hY' hX') (hV Y' hY' hX') h1 h2 h3) (fun ω => ?_) le_rfl
  have k := HistoryTests.BoundaryChangeStep.splitArgs_ofBackground (S := S ω) (U := U ω) A (hA ω)
  rw [hgS ω, ← hϑ] at k
  exact congrArg (V Y') k

/-- **The outer potentials `v'(X)`** (Core, `eq:outer-potentials`) are a part on the set of the arguments: the potentials of the step at the outer field for the domains which do
not meet `Λ'`, and the potentials of the tail of the outer field. -/
theorem HasPart.outerPolymer (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    (hRX : 32 * (S ω₀).seqDom.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) {Sb : Set (Bd (S ω₀).seqDom n)} (hSb : Sb ⊆ bStarO (S ω₀).seqDom n)
    -- the potentials of the step
    {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} {bv Vv : Ωs → Finset (scaleGrid (S ω₀).seqDom n).Idx → ℂ} {Rs : Set (Bd (S ω₀).seqDom n)} {tV : ℝ} (htV : 0 < tV)
    {V₀ : ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → P → RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j →
      Finset (scaleGrid (S ω₀).seqDom n).Idx → Fd N (S ω₀).seqDom n → ℂ} {b₁ : Finset (scaleGrid (S ω₀).seqDom n).Idx → ℝ} (hb₁ : ∀ Y', 0 ≤ b₁ Y')
    (hV : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → Disjoint (gset (S ω₀).seqDom n Y') (gset (S ω₀).seqDom (n + 1) Λ') → ∀ F p,
      IsArgPotential (S := (S ω₀).seqDom) hG Y (Y ∩ W) Rb An F (𝒟 F p) Rs tV (fun x => V₀ F p x Y') (b₁ Y'))
    (hVv : ∀ ω, ∀ Y', CubeGrid.activityCentre A.cubes H' Y' = X → IsConn Y' → Disjoint (gset (S ω₀).seqDom n Y') (gset (S ω₀).seqDom (n + 1) Λ') →
      V₀ (Fl ω) (pa ω) (RepArgs.ofBackground hG (aC (S ω₀).seqDom) (U ω) (h ω)) Y' 0 = (if Meets Λ₀ Y' then bv ω Y' else 0) + Vv ω Y')
    (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V₀ F p = V₀ F p')
    -- the potentials of the tail
    {r κ κ₀ tO : ℝ} (hκ : 0 ≤ κ) (hκ₀ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ₀) (hκM : 2 ^ 17 * (3 * (κ + 1 + κ₀)) ≤ F.δI * ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) (htO : 0 ≤ tO)
    (hs : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j,
      StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x →
      ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ ((S ω₀).castBonds (S ω₀).boundaryBonds) ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
        (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) i F ∈ A.tailDom Y' tO)
    (hD : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → (∀ y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds →
        (fineRec hmw hC b).2 ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
      (fun ω => A.remainderTerm H' (A.outerPotential Λ₀ Λ' (bv ω) (Vv ω)
        (fun Y' => A.tailOuterPot Sb r Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω))) X)
      (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X), (b₁ Y' + A.tailBound r κ κ₀ tO (A.cubes.linSize Y'))) := by
  refine HasPart.remainderTerm A fun Y' hY' hX' => HasPart.outerPotential A (hb₁ Y') (fun hc hd => ?_) ?_
  · exact HasPart.congr (StepBg.argPotential hb hGc hle hδ htV (hV Y' hY' hX' hd)
      fun hf F p p' => ⟨(hfree hf F p p').1, funext fun x => congrFun (congrFun (hfree hf F p p').2 x) Y'⟩) (fun ω => hVv ω Y' hX' hc hd) le_rfl
  · obtain ⟨h1, h2⟩ := hD Y' hY' hX'
    refine HasPart.congr (StepBg.split hb hGc hle hδ hBw hg (hs Y' hY' hX') (A.isSplitPotential_tailOuter (r := r) hRX hγr hSb hle hκ hκ₀ hκM htO) h1 h1 h2) (fun ω => ?_) le_rfl
    have k := HistoryTests.BoundaryChangeStep.splitArgs_ofBackground (S := S ω) (U := U ω) A (hA ω)
    rw [hgS ω, ← hϑ] at k
    have k₁ := congrArg (fun y : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC) => A.tailOuterPot Sb r Y' y.quad y.φ) k
    have k₂ := congrArg (fun q : Quad (walkSeq (S ω₀).seqDom n mw hmw hC) N => A.tailOuterPot Sb r Y' q (outerDataAt S ω₀ A A' ω))
      (SplitArgs.quad_background (T := walkSeq (S ω₀).seqDom n mw hmw hC) hG (U := U ω) (φ := outerDataAt S ω₀ A A' ω) (δ := outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω))
    exact k₁.trans k₂

section Weights

variable {Sb : Set (Bd (S ω₀).seqDom n)} {κc : Type*} {comp : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → κc}
  {Yc : κc → Set (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Nu : Finset A.cubes.Idx → SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC) → ℂ}
  {Ψ : Ωs → A.outerI Sb → Quad (walkSeq (S ω₀).seqDom n mw hmw hC) N}
  {u : Ωs → A.outerI Sb → Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D₁ : Finset A.cubes.Idx → Set (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {ℓ₀ κ tO : ℝ} {bu : Finset A.cubes.Idx → ℝ}
  {𝒟s : Finset A.cubes.Idx → Set (SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC))}

/-- **The terms `ℜ(X)` of the numbers `P(X)`** are a part on the set of the arguments: the potentials of the cut walks, and those of the uncut walks, which are the functions
`Nu Y` of the splittings in the sets `𝒟s Y`. -/
theorem HasPart.remPolymer (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    (hRX : 32 * (S ω₀).seqDom.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO (S ω₀).seqDom n)
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) x) (hκ : 0 ≤ κ)
    (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) (htO : 0 ≤ tO)
    (hI : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ μ x, x ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW →
      x + unit _ μ ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → IsInteriorBond (walkSeq (S ω₀).seqDom n mw hmw hC) (D₁ Y') μ x)
    (h𝒟 : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → 𝒟s Y' ⊆ A.cutDom Sb Y' tO)
    (hNu : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X →
      IsSplitPotential G (D₁ Y') (CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW) (𝒟s Y') (Nu Y') (bu Y'))
    (hs : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j,
      StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x →
      ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ ((S ω₀).castBonds (S ω₀).boundaryBonds) ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
        (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) i F ∈ 𝒟s Y')
    (hD : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → (∀ y ∈ D₁ Y', y ∈ Y ∩ W) ∧ (∀ y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds →
        (fineRec hmw hC b).2 ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i)
    -- the values of the uncut potentials at the backgrounds
    (hNv : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ ω, Nu Y' ⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), outerDataAt S ω₀ A A' ω,
        outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω⟩ =
      A.uncutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
      (fun ω => A.remainderTerm H' (fun Y' => A.cutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω) +
        A.uncutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) X)
      (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X), (A.cutBound ℓ₀ κ tO (A.cubes.linSize Y') + bu Y')) := by
  refine HasPart.congr (HasPart.splitPolymer S ω₀ A hb hGc hle hδ hg hgS hϑ hA hBw hs
    (fun Y' hY' hX' => A.isSplitPotential_rem hRX hγr hSb hle h1 h2 hκ hκM (hI Y' hY' hX') htO (h𝒟 Y' hY' hX') (hNu Y' hY' hX')) hD) (fun ω => ?_) le_rfl
  refine Finset.sum_congr rfl fun Y' hY' => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hY'
  exact A.remPot_background (hNv Y' h3 h4 ω)

/-- **The terms `𝔚(X)` of the numbers `P(X)`** are a part on the set of the arguments, with the small factor `ϱ⁻¹` if the fields `φ + sδ`, `|s| < ϱ`, are in the sets `𝒟s Y`. -/
theorem HasPart.chgPolymer (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    (hRX : 32 * (S ω₀).seqDom.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO (S ω₀).seqDom n)
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) x) (hκ : 0 ≤ κ)
    (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) (htO : 0 ≤ tO)
    (hI : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ μ x, x ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW →
      x + unit _ μ ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → IsInteriorBond (walkSeq (S ω₀).seqDom n mw hmw hC) (D₁ Y') μ x)
    (h𝒟 : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → 𝒟s Y' ⊆ A.cutDom Sb Y' tO)
    (hNu : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X →
      IsSplitPotential G (D₁ Y') (CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW) (𝒟s Y') (Nu Y') (bu Y')) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hs : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ F p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j,
      StepOuter G g φ₁ φ₂ i (Bo i) Nb F → StepRep hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x →
      ∀ᶠ z in 𝓝 (x.coords hG), (x.ofCoords z).splitArgs A g ϑ ((S ω₀).castBonds (S ω₀).boundaryBonds) ((S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region))
        (bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ)) i F ∈ {y | ∀ s : ℂ, ‖s‖ < ϱ → y.line s ∈ 𝒟s Y'})
    (hD : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → (∀ y ∈ D₁ Y', y ∈ Y ∩ W) ∧ (∀ y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds →
        (fineRec hmw hC b).2 ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i)
    -- the backgrounds and the values of the uncut potentials there
    {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hBg : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ ω, A.AdmOn Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ ∧
      A.IsUncut Sb Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) ε η ∧ ∀ s : ℂ, ‖s‖ ≤ 1 →
        Nu Y' ((⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), outerDataAt S ω₀ A A' ω,
          outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω⟩ : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC)).line s) =
        A.uncutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω)
          (outerDataAt S ω₀ A A' ω + s • (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω))) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
      (fun ω => A.remainderTerm H' (fun Y' => A.changePot Sb comp Yc Y' (Ψ ω) (u ω) (outerVarAt S ω₀ A A' ω)
        (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω)) X)
      (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X),
        2 * (A.cutBound (-1) κ tO (A.cubes.linSize Y') + (A.cutBound ℓ₀ κ tO (A.cubes.linSize Y') + bu Y')) / ϱ) := by
  refine HasPart.congr (HasPart.splitPolymer S ω₀ A hb hGc hle hδ hg hgS hϑ hA hBw hs
    (fun Y' hY' hX' => A.isSplitPotential_chg hRX hγr hSb hle h1 h2 hκ hκM (hI Y' hY' hX') htO (h𝒟 Y' hY' hX') (hNu Y' hY' hX') hϱ) hD) (fun ω => ?_) le_rfl
  refine Finset.sum_congr rfl fun Y' hY' => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hY'
  obtain ⟨h5, h6, h7⟩ := hBg Y' h3 h4 ω
  refine (A.chgPot_background hγr hSb hle hε hη0 hη1 h5 h6 h7).trans ?_
  rw [sub_sub_cancel]

end Weights

end CoreLean.WilsonLoop

end
