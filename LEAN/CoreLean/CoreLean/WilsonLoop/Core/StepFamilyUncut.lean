module

public import CoreLean.WilsonLoop.Core.StepFamilySplit
public import CoreLean.WilsonLoop.Core.UncutMembers
public import CoreLean.WilsonLoop.Core.OuterFieldForms

@[expose] public section

/-!
# The terms of the change of the weights of a family of steps

Core, `lem:component-weight`(iv), (v), and `eq:new-boundary-term`: the terms `ℜ(X)` and `𝔚(X)` of the numbers `P(X)`, with the potentials of the uncut walks on the sets `uncutDom`.
The arguments near a representative with the bounds of a step lie in these sets, and so do the backgrounds.

* `StepBg.line_mem_uncutDom`: the data at a background, with the fields `φ + sδ`, lie in the set of the uncut potentials.
* `IsWeightHolo`: the terms of a domain are holomorphic in the outer field.
* `HasPart.uncutPolymers`: the terms `ℜ(X)` and `𝔚(X)` are parts on the set of the arguments, and are holomorphic in the outer field.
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

section Weights

variable {H' : CubeGrid (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))} {X : Finset H'.Idx} {Sb : Set (Bd (S ω₀).seqDom n)} {κc : Type*} {comp : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → κc}
  {Yc : κc → Set (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {R' α ε ϱ tO : ℝ} (hg' : C.eM + n ≤ C.mT + C.k)

/-- **The data at a background, with the fields `φ + sδ`, `|s| < ϱ`, lie in the set of the potential of the uncut walks.** -/
theorem StepBg.line_mem_uncutDom (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hle : G.carrier ≤ G.complexified)
    (hδ0 : 0 ≤ δ i) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    (hAd : StepAdm Yt Ys βd t n' γ₀ A Ysh R' j) (hR' : 1 ≤ R') (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hβ : 0 ≤ βd) (ht : 0 ≤ t) (hα : t ≤ α)
    (hSbw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), ∀ c : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC), key (S ω₀).seqDom n b = c.1 → c ∈ A.outerSet Sb)
    {Y' : Finset A.cubes.Idx} (hY' : IsReadable (S ω₀).seqDom Ysh (CoreLean.WilsonLoop.cubeSet A.cubes Y'))
    (hW : ∀ ι X', (A.outerω Sb ι).X ⊆ Yc X' → (A.outerω Sb ι).X ⊆ CoreLean.WilsonLoop.cubeSet A.cubes Y' →
      DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X ⊆ (ℓ.step σ (S ω₀).hLR).toDomainSeq.Ω n ∧ C.toTorus (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X) ⊆ Yt ∧
        C.toTorus (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X) ⊆ Ys ∧ ∀ z ∈ DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X, ∀ μ ν,
          LatticePaths.PlaqIn (RetainedSmallField.fineSet (S ω₀).seqDom Ys) μ ν (z.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0))
    (hε : 0 < ε) (hϱ : 0 ≤ ϱ) (htO : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) + ϱ * ((1 + θ) * (5 * (g⁻¹ * δ i))) < tO) (ω : Ωs) {s : ℂ} (hs : ‖s‖ < ϱ) :
    (⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), outerDataAt S ω₀ A A' ω, outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω⟩ : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC)).line s ∈ A.uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) hg' Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y' := by
  have h1 := (StepRep.eventually_uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) (A := A) (hg := hg') (Yc := Yc) (Sc := (S ω₀).castBonds (S ω₀).boundaryBonds) (ϑ := ϑ)
    (Tc := (S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region)) (hb.rep ω) (hb.outer ω) hle hAd hR' hBw hg hφ₂ hδ0 hθ hSbw hY' hβ ht hα hW hε hϱ htO).self_of_nhds s hs
  rw [RepArgs.ofCoords_coords (hb.rep ω).forms.1 (hb.rep ω).forms.2 (hb.rep ω).field_mem] at h1
  have k := HistoryTests.BoundaryChangeStep.splitArgs_ofBackground (S := S ω) (U := U ω) A (hA ω)
  rw [hgS ω, ← hϑ] at k
  exact Set.mem_of_eq_of_mem (congrArg (SplitArgs.line s) k).symm h1

variable (Sb comp Yc) in
/-- **The terms of `ℜ` and `𝔚` of a domain `Y'` are holomorphic in the outer field** (Core, the last clause of `thm:step-density`(iii)): at the configuration `U₀`, along every holomorphic family of outer
fields `f` and outer variables `a`. -/
def IsWeightHolo (U₀ : Config N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))) (Ψ₀ : A.outerI Sb → Quad (walkSeq (S ω₀).seqDom n mw hmw hC) N)
    (u₀ : A.outerI Sb → Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Y' : Finset A.cubes.Idx) : Prop :=
  ∀ {Pr : Type} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] (f a : Pr → SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) (l₀ : Pr),
    AnalyticAt ℂ f l₀ → AnalyticAt ℂ a l₀ →
      AnalyticAt ℂ (fun l => A.cutPot Sb comp Yc Y' ⟨U₀, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG U₀⟩ (f l) +
        A.uncutPot Sb comp Yc Y' ⟨U₀, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG U₀⟩ Ψ₀ u₀ (f l)) l₀ ∧
      AnalyticAt ℂ (fun l => A.changePot Sb comp Yc Y' Ψ₀ u₀ (a l) (f l - a l)) l₀

/-- **The terms `ℜ(X)` and `𝔚(X)` of the numbers `P(X)`** are parts on the set of the arguments. The hypotheses are: the supports of the walks lie in `Ω_n`, in the sets of the bounds,
and in the support of the term (`hW`); the potentials `Nu Y` are read through a splitting on the sets `uncutDom` (`hNu`), and their values at the backgrounds are the potentials of the
uncut walks (`hval`). The terms are holomorphic in the outer field (`IsWeightHolo`). -/
theorem HasPart.uncutPolymers (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hg : 0 < g) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hA : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    (hAd : StepAdm Yt Ys βd t n' γ₀ A Ysh R' j) (hR' : 1 ≤ R') (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hβ : 0 ≤ βd) (ht : 0 ≤ t) (hα : t ≤ α)
    (hSbw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), ∀ c : SequenceIndex.LBond (walkSeq (S ω₀).seqDom n mw hmw hC), key (S ω₀).seqDom n b = c.1 → c ∈ A.outerSet Sb)
    (hRX : 32 * (S ω₀).seqDom.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO (S ω₀).seqDom n) {ℓ₀ κ : ℝ}
    (h1 : ∀ c ∈ A.outerSet Sb, ∀ c' ∈ A.outerSet Sb, comp c' ≠ comp c → ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c'))
    (h2 : ∀ c ∈ A.outerSet Sb, ∀ x ∉ Yc (comp c), ℓ₀ < (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) x) (hκ : 0 ≤ κ)
    (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM)
    -- the sets
    (hYs : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → IsReadable (S ω₀).seqDom Ysh (CoreLean.WilsonLoop.cubeSet A.cubes Y'))
    (hW : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ ι X', (A.outerω Sb ι).X ⊆ Yc X' → (A.outerω Sb ι).X ⊆ CoreLean.WilsonLoop.cubeSet A.cubes Y' →
      (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X ⊆ (ℓ.step σ (S ω₀).hLR).toDomainSeq.Ω n ∧ C.toTorus (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X) ⊆ Yt ∧
        C.toTorus (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X) ⊆ Ys ∧ ∀ z ∈ DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X, ∀ μ ν,
          LatticePaths.PlaqIn (RetainedSmallField.fineSet (S ω₀).seqDom Ys) μ ν (z.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0)) ∧
      ∀ z ∈ DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.outerω Sb ι).X, z.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 ∈ Y ∩ W)
    (hI : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → ∀ μ x, x ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW →
      x + unit _ μ ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → IsInteriorBond (walkSeq (S ω₀).seqDom n mw hmw hC) ((Y ∩ W : Finset _) : Set _) μ x)
    (hD : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → (∀ y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds → (fineRec hmw hC b).2 ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i)
    -- the potentials of the uncut walks
    (hε : 0 < ε) (hϱ : 1 < ϱ) (htO0 : 0 ≤ tO) (htO : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) + ϱ * ((1 + θ) * (5 * (g⁻¹ * δ i))) < tO)
    {Nu : Finset A.cubes.Idx → SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC) → ℂ} {bu : Finset A.cubes.Idx → ℝ}
    (hcut : ∀ Y', A.uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) hg' Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y' ⊆ A.cutDom Sb Y' tO)
    (hNu : ∀ Y', IsSplitPotential (T := (walkSeq (S ω₀).seqDom n mw hmw hC)) G (Site.cast (ℓ.step σ (S ω₀).hLR).toDomainSeq.size_eq_N0 '' (DomainSeq.walkSupport ((ℓ.step σ (S ω₀).hLR).toDomainSeq) hg' (A.uncutSet Sb Yc Y') : Set (Site C.size)))
      (CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW) (A.uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) hg' Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y') (Nu Y') (bu Y'))
    {Ψ : Ωs → A.outerI Sb → Quad (walkSeq (S ω₀).seqDom n mw hmw hC) N} {u : Ωs → A.outerI Sb → Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hval : ∀ ω Y' φ ψ, (⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), φ, ψ⟩ : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC)) ∈ A.uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) hg' Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y' →
      Nu Y' ⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), φ, ψ⟩ = A.uncutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) φ)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hun : ∀ ω Y' φ ψ, (⟨U ω, 0, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω), φ, ψ⟩ : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC)) ∈ A.uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) hg' Sb Yc α βd (n' + ε) (γ₀ + ε) tO Y' →
      A.IsUncut Sb Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) ε' η) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
        (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
        (fun ω => A.remainderTerm H' (fun Y' => A.cutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω) +
          A.uncutPot Sb comp Yc Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) X)
        (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X), (A.cutBound ℓ₀ κ tO (A.cubes.linSize Y') + bu Y')) ∧
      HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
        (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
        (fun ω => A.remainderTerm H' (fun Y' => A.changePot Sb comp Yc Y' (Ψ ω) (u ω) (outerVarAt S ω₀ A A' ω) (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω)) X)
        (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes H' Y' = X),
          2 * (A.cutBound (-1) κ tO (A.cubes.linSize Y') + (A.cutBound ℓ₀ κ tO (A.cubes.linSize Y') + bu Y')) / ϱ) ∧
      ∀ ω, ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes H' Y' = X → IsWeightHolo S ω₀ A Sb comp Yc (U ω) (Ψ ω) (u ω) Y' := by
  have hϱ0 : 0 ≤ ϱ := zero_le_one.trans hϱ.le
  have hNu' := fun Y' hY' hX' => (hNu Y').mono_sets (D₁' := ((Y ∩ W : Finset _) : Set _)) (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ι, X', k1, k2, k3⟩ := exists_mem_walkSupport_of_mem_uncutSet hz
    exact (hW Y' hY' hX' ι X' k1 k2).2 z k3) subset_rfl
  have hmem := fun Y' hY' hX' ω s hs => StepBg.line_mem_uncutDom S ω₀ A hg' (Y' := Y') (Yc := Yc) hb hle hδ0 hg hgS hϑ hA hBw hAd hR' hφ₂ hθ hβ ht hα hSbw (hYs Y' hY' hX')
    (fun ι X' k1 k2 => (hW Y' hY' hX' ι X' k1 k2).1) hε hϱ0 htO ω (s := s) hs
  have hline0 : ∀ y : SplitArgs N (walkSeq (S ω₀).seqDom n mw hmw hC), y.line 0 = y := fun y => by
    unfold SplitArgs.line
    rw [zero_smul, add_zero]
  have hev := fun Y' hY' hX' F p (x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F)
      (hx : StepRep hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g i (𝒟 F p) F x) =>
    StepRep.eventually_uncutDom (D := ((ℓ.step σ (S ω₀).hLR).toDomainSeq)) (A := A) (hg := hg') (Yc := Yc) (Sc := (S ω₀).castBonds (S ω₀).boundaryBonds) (ϑ := ϑ)
      (Tc := (S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region)) hx hF hle hAd hR' hBw hg hφ₂ hδ0 hθ hSbw (hYs Y' hY' hX') hβ ht hα
      (fun ι X' k1 k2 => (hW Y' hY' hX' ι X' k1 k2).1) hε hϱ0 htO
  refine ⟨HasPart.remPolymer (D₁ := fun _ => ((Y ∩ W : Finset _) : Set _)) S ω₀ A hb hGc hle hδ hg hgS hϑ hA hBw hRX hγr hSb h1 h2 hκ hκM htO0 hI (fun Y' _ _ => hcut Y') hNu'
      (fun Y' hY' hX' F p x hF hx => (hev Y' hY' hX' F p x hF hx).mono fun z hz => Set.mem_of_eq_of_mem (hline0 _).symm (hz 0 (by rw [norm_zero]; linarith only [hϱ]))) (fun Y' hY' hX' => ⟨fun y hy => Finset.mem_coe.1 hy, hD Y' hY' hX'⟩) fun Y' hY' hX' ω => ?_,
    HasPart.chgPolymer (D₁ := fun _ => ((Y ∩ W : Finset _) : Set _)) S ω₀ A hb hGc hle hδ hg hgS hϑ hA hBw hRX hγr hSb h1 h2 hκ hκM htO0 hI (fun Y' _ _ => hcut Y') hNu' hϱ
      (fun Y' hY' hX' F p x hF hx => hev Y' hY' hX' F p x hF hx) (fun Y' hY' hX' => ⟨fun y hy => Finset.mem_coe.1 hy, hD Y' hY' hX'⟩) hε' hη0 hη1 fun Y' hY' hX' ω =>
      ⟨?_, hun ω Y' _ _ (Set.mem_of_eq_of_mem (hline0 _).symm (hmem Y' hY' hX' ω 0 (by rw [norm_zero]; linarith only [hϱ]))), fun s hs => ?_⟩, fun ω Y' hY' hX' Pr _ _ f a l₀ hf ha => ?_⟩
  · exact hval ω Y' _ _ (Set.mem_of_eq_of_mem (hline0 _).symm (hmem Y' hY' hX' ω 0 (by rw [norm_zero]; linarith only [hϱ])))
  · have k := (hcut Y' (hmem Y' hY' hX' ω 0 (by rw [norm_zero]; linarith only [hϱ]))).2.1
    rw [hline0] at k
    exact (SplitArgs.quad_background hG (T := (walkSeq (S ω₀).seqDom n mw hmw hC))).symm ▸ k
  · exact hval ω Y' _ _ (hmem Y' hY' hX' ω s (hs.trans_lt hϱ))
  · have k0 := Set.mem_of_eq_of_mem (hline0 _).symm (hmem Y' hY' hX' ω 0 (by rw [norm_zero]; linarith only [hϱ]))
    have k1 := (SplitArgs.quad_background hG (T := (walkSeq (S ω₀).seqDom n mw hmw hC))).symm ▸ (hcut Y' k0).2.1
    have k2 := hun ω Y' _ _ k0
    exact ⟨(A.cutPot_field_analyticAt hγr hSb k1 hf).fun_add (A.uncutPot_field_analyticAt hγr hSb hle hε' hη0 hη1 k2 hf),
      A.changePot_field_analyticAt hγr hSb hle hε' hη0 hη1 k1 k2 ha (hf.fun_sub ha)⟩

end Weights

end CoreLean.WilsonLoop

end
