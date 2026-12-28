module

public import CoreLean.WilsonLoop.Core.ComponentGeometry
public import CoreLean.WilsonLoop.Core.StepFamilyUncut
public import CoreLean.WilsonLoop.Core.StepTermSets
public import CoreLean.WilsonLoop.Core.StepUncutNums
public import CoreLean.WilsonLoop.Core.UncutFamily

@[expose] public section

/-!
# The terms of the change of the weights with the potentials of the uncut walks

Core (`BALABAN_CORE.tex`), `lem:component-weight`(iv), (v), and the proof of `thm:step-density`: the terms `ℜ(X)` and `𝔚(X)` of the numbers `P(X)` of a family of steps are parts of the
new boundary term. The potentials are those of `MinimiserConstants.exists_uncutFamily`, the components are those of the complement of `Λ`, and the constants are chosen before `γ`.

* `HistoryTests.BoundaryChangeStep.mem_outerSet`: the outer bonds of a step in the setting of the walks.
* `exists_uncutTerms`: **the terms `ℜ(X)` and `𝔚(X)` with their bounds.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep


/-- **The outer bonds of a step are outer bonds of the walks.** -/
theorem HistoryTests.BoundaryChangeStep.mem_outerSet {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ}
    {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)]
    (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (C.r (n + 1) hk).Idx} {b : Bd S.seqDom n} (hb : b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ))
    {c : SequenceIndex.LBond (walkSeq S.seqDom n mw hmw hC)} (hc : key S.seqDom n b = c.1) : c ∈ A.outerSet (S.innerSet Λ) := by
  refine ⟨b, ⟨?_, fun h => ?_⟩, hc⟩
  · rw [← S.bondsOf_unitBonds]
    exact σ.outerBonds_subset_stepUnitBonds Λ hb
  · exact Finset.disjoint_left.1 (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)) h hb

set_option quotPrecheck false in
set_option hygiene false in
local notation "DD" => (ℓ.step σ (S ω₀).hLR).toDomainSeq
set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => walkSeq (S ω₀).seqDom n mw hmw hC
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sb" => (S ω₀).innerSet Λ

/-- **The terms `ℜ(X)` and `𝔚(X)` of a family of steps** (Core, `lem:component-weight`(iv), (v)). The backgrounds are regular with the constant `α` and in the axial gauge on the supports
of the walks which stay in the neighbourhood of a component. The bounds are those of the cut walks and a multiple of `(α + n' + γ₀)t²` for the uncut walks. -/
theorem exists_uncutTerms {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (hL28 : 28 ≤ L) (hLo : Odd L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₀ C₀ C₁ C₂ C₃ c₁ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 1 ≤ C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c₁ ∧
    ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
      (Pb : BoundaryNumbers G C.toScales C.eM 27), C.L = L →
      Pb.r = r → Pb.eMc = eMc → Pb.𝔱 = TransportRule.mean C.toScales Pb.hr Pb.hG → Pb.M₁ = K.M₁ → Pb.a₀v = K.a₀v → Pb.a₁v = K.a₁v → K.eM₁ ≤ C.mT + C.k → eMc + 6 ≤ C.eM →
      10 * C.L ^ C.eM < C.L ^ C.mT →
    ∀ {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (S ω₀).seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) mw} {γ CD : ℝ}
      [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep hG rM F hj hmw hC (S ω₀).seqDom.collarDomain γ CD),
      (20 + 2 * F.RW) * C.L * C.L ^ mw ≤ C.L ^ (C.eM - 1) → 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ mw →
      0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < γ → 0 < F.β → 0 ≤ F.γr → 32 * C.L ≤ F.RX + 9 →
    ∀ {βd : ℝ}, F.β ≤ βd → βd < 1 →
    -- the numbers of the radii
    ∀ {α t n' γ₀ ε c c' : ℝ}, 0 < α → t ≤ α → 0 ≤ t → 0 ≤ n' → 0 ≤ γ₀ → 0 < ε →
      c = min (1 / (48 * Real.sqrt N)) (min (F.cGam' / (8 * (C.L : ℝ) ^ 4)) (γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) → c' = min F.cGam' γ / (64 * (C.L : ℝ) ^ 3) →
      (α ≤ c₀ ∧ ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * (C₁ * α)) ≤ c5' ∧
        2 * (C.L : ℝ) ^ 2 * B2' * ((2 * F.RW + 20) * C.L * (C.L : ℝ) ^ mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * (C₁ * α)) ≤ F.cGam' / 2 ∧
        64 * (C.L : ℝ) ^ 6 * (C₁ * α) ≤ γ ∧ C₁ * α ≤ 1 / (48 * Real.sqrt N) ∧ C₀ * α < c) →
      (2 * C.L * (n' + ε) ≤ c₀ ∧ C₂ * (2 * C.L * (n' + ε)) < c ∧ (C.L : ℝ) ^ 3 * α + (n' + ε) + (γ₀ + ε) < c' ∧ C₃ * (2 * C.L * (n' + ε)) ≤ 1) →
    -- the regions, the components, and the sets
    ∀ {Λ : Finset (C.r (n + 1) hk).Idx}, Λ ⊆ Cubes.shrink 1 (σ.region : Finset _) → Sb ⊆ bStarO (S ω₀).seqDom n → ∀ {m q : ℕ}, q + 2 ≤ C.M * C.R (n + 1) * C.L →
      q + 1 ≤ m * (C.M * C.L) →
    -- the backgrounds
    ∀ (hg' : C.eM + n ≤ C.mT + C.k) {Fg : Ωs → GField G C.size}, (∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' → (DD).walkSupport hg' (A.outerω Sb ι).X ⊆ (DD).Ω n ∧
        SupportField.restrict ((DD).walkSupport hg' (A.outerω Sb ι).X) (Fg ω) ∈ regularFields DD ((DD).walkSupport hg' (A.outerω Sb ι).X) Pb.hG α ∧
          ∀ x ∈ (DD).walkSupport hg' (A.outerω Sb ι).X, ∀ l < (DD).toDomSeq.sc x, Pb.𝔱.chainStep Pb.hr (Fg ω) l x = 1) →
    let Z : A.outerI Sb → Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ := fun ι =>
      cutAd ((DD).walkSupport hg' (A.outerω Sb ι).X) (1 : Site C.size → G.carrier) ((DD).pairForm 0)
    ∃ (𝒜 : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 (DD).toSeqDom))
      (w : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' →
        IsMovedMinimiser DD Pb ((DD).walkSupport hg' (A.outerω Sb ι).X) n hj (Fg ω) c₁ C₂ (𝒜 ω ι) (w ω ι)) ∧
      -- the sets, for this choice of the forms and of the transformations
      ∀ {j : ℕ} {P : Type*} {θ g φ₁ φ₂ ϑ R tO ϱ κ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P} {Y W : Finset (Site (SequenceAverages.N0 TT))}
      {Yt Ys Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 TT))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 TT))}
      {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 TT) → P → Set (RepArgs N (SequenceAverages.N0 TT) j)} {An : Finset (Site (SequenceAverages.N0 TT))}
      {Fl : Ωs → ScaleForms N (SequenceAverages.N0 TT)} {U : Ωs → Config N (SequenceAverages.N0 TT)} {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 TT)}
      {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG} {rr : ℝ} {X : Finset (C.pi (n + 1) hk).Idx},
      (S ω₀).TermSets A Λ rr m hg' X Y W Ysh Yt Ys (Bo i) (Rb i) → StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h →
      StepAdm Yt Ys βd t n' γ₀ A Ysh R j → 1 ≤ R → δ i ≤ 1 / 32 → 0 ≤ δ i → 0 < g → (∀ ω, (S ω).g = g) → ϑ = (H.ϑ n).toReal →
      (∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω)) → 0 ≤ φ₂ → 0 ≤ θ → 0 ≤ κ → 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (C.L : ℝ) ^ C.eM → 1 < ϱ → 0 ≤ tO →
      (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) + ϱ * ((1 + θ) * (5 * (g⁻¹ * δ i))) < tO → (∀ ω, U ω = (Fg ω).toConfig.cast (DD).size_eq_N0) →
      let UU : Ωs → A.outerI Sb → Config N (SequenceAverages.N0 (DD).toSeqDom) := fun ω ι =>
        AverageHolo.moveC ((DD).walkField Pb hj hg' (Fg ω) (A.outerω Sb ι).X) (PairConcrete.aC (DD).toSeqDom • 𝒜 ω ι (Z ι))
      let Ψ : Ωs → A.outerI Sb → Quad TT N := fun ω ι => ⟨UU ω ι, 0, 0, _root_.CoreLean.current (PairConcrete.aC (DD).toSeqDom) hG (UU ω ι)⟩
      let u : Ωs → A.outerI Sb → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun ω ι x =>
        ((DD).cStepTransport n hj (AverageHolo.moveC ((Fg ω).cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast (DD).size_eq_N0.symm))⁻¹ * w ω ι (Z ι) x
      let Bc : ℝ := 2 ^ 9 * (8 * ((C.L : ℝ) ^ C.eM) ^ 4) * (countND F.RW * F.outerC TT CD) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) * Real.exp (45 * (κ + 1))
      let bu : Finset A.cubes.Idx → ℝ := fun Y' => uncutCst C.L c c' C₀ C₂ C₃ Bc * (α + (n' + ε) + (γ₀ + ε)) * tO ^ 2 * Real.exp (-(κ * A.cubes.linSize Y'))
      HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
          (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.cutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y'
              ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω) +
            A.uncutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) X)
          (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = X), (A.cutBound q κ tO (A.cubes.linSize Y') + bu Y')) ∧
        HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
          (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.changePot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' (Ψ ω) (u ω) (outerVarAt S ω₀ A A' ω)
            (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω)) X)
          (∑ Y' ∈ (Cubes.domains A.cubes.num).filter (fun Y' => CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = X),
            2 * (A.cutBound (-1) κ tO (A.cubes.linSize Y') + (A.cutBound q κ tO (A.cubes.linSize Y') + bu Y')) / ϱ) ∧
        ∀ ω, ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = X →
          IsWeightHolo S ω₀ A Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) (U ω) (Ψ ω) (u ω) Y' := by
  have hle : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨c5', B2', m₁, hc5, hB2, H₁⟩ := MinimiserConstants.exists_uncutFamily (N := N) hr hG L hL28 hLo
  refine ⟨c5', B2', m₁, hc5, hB2, fun K hK => ?_⟩
  obtain ⟨eMc₀, HK⟩ := H₁ K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, HL⟩ := HK eMc heMc
  refine ⟨c₀, C₀, C₁, C₂, C₃, c₁, hc₀, hC₀, hC₁, hC₂, hC₃, hc₁, ?_⟩
  intro C H n hk eM₁ R₂ ℓ σ Ωs S ω₀ Pb hL p1 p2 p3 p4 p5 p6 heM₁ heM h10 rM F hj mw hmw hC γ CD _ A hsz h126 f1 f2 f3 f4 f5 hγ hβ hγr hRX βd hβd hβ1
    α t n' γ₀ ε c c' hα htα ht0 hn0 hγ0 hε hc hc' hr1 hr2 Λ hΛ1 hSb m q hq1 hq2 hg' Fg hFg Z
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hr1
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hcp : 0 < c := (mul_pos hC₀ hα).trans n5
  have hcp' : 0 < c' := by
    have h1 : 0 < (C.L : ℝ) ^ 3 * α := mul_pos (pow_pos (one_pos.trans_le hL1) 3) hα
    linarith only [h1, hr2.2.2.1, hn0, hγ0, hε]
  have hsm : 0 < n' + ε ∧ 0 ≤ γ₀ + ε ∧ 2 * C.L * (n' + ε) ≤ c₀ ∧ C₂ * (2 * C.L * (n' + ε)) < c ∧ (C.L : ℝ) ^ 3 * α + (n' + ε) + (γ₀ + ε) < c' ∧ C₃ * (2 * C.L * (n' + ε)) ≤ 1 :=
    ⟨by linarith only [hn0, hε], by linarith only [hγ0, hε], hr2⟩
  obtain ⟨hcut, Nu, hNu, hval⟩ := HL (S := C.toScales) hL (DD) Pb p1 p2 p3 p4 p5 p6 heM₁ (n := n) hj ((ℓ.step σ (S ω₀).hLR).Ω_of_lt (n + 2) (by omega)) heM h10
    (ΩD := (S ω₀).seqDom.collarDomain) A hsz h126 f1 f2 f3 f4 f5 hγ hβ βd hβd hβ1 hg' hα n0 n1 n2 n3 n4 c hc n5 c' hc' Sb hγr hSb ((S ω₀).bondComp (hmw := hmw) (hC := hC) Λ)
    ((S ω₀).compRegion (hmw := hmw) (hC := hC) m)
  choose 𝒜 w hmv hun using fun ω => hval (Fg ω) (hFg ω)
  refine ⟨𝒜, w, hmv, ?_⟩
  intro j P θ g φ₁ φ₂ ϑ R tO ϱ κ δ i free pa Y W Yt Ys Ysh Bo Rb Nb 𝒬 𝒟 An Fl U h A' rr X hTS hb hAd hR hδ hδ0 hg hgS hϑ hA hφ₂ hθ hκ hκM hϱ htO0 htO hU UU Ψ u Bc bu
  have hNu' := fun Y' => (hNu (n' + ε) (γ₀ + ε) hsm hRX κ hκ hκM tO htO0 Y').mono (𝒟' := A.uncutDom hg' Sb ((S ω₀).compRegion (hmw := hmw) (hC := hC) m) α βd (n' + ε) (γ₀ + ε) tO Y') subset_rfl
    (uncutBd_le (e := Real.exp (-(κ * A.cubes.linSize Y'))) hL1 hcp hcp' hC₀.le hC₂.le hC₃.le hα.le hsm.1.le hsm.2.1 (Real.exp_pos _).le)
  have hq := fun ω φ ψ => SplitArgs.quad_background (T := TT) hG (U := U ω) (φ := φ) (δ := ψ)
  have k := HasPart.uncutPolymers (An := An) (𝒬 := 𝒬) (free := free) S ω₀ A hg' hb G.isClosed_mats hle hδ hδ0 hg hgS hϑ hA hTS.outer hAd hR hφ₂ hθ (hβ.le.trans hβd) ht0 htα
    (fun b hb' c hc' => HistoryTests.BoundaryChangeStep.mem_outerSet A hb' hc') hRX hγr hSb (fun c h1 c' h2 h3 => (S ω₀).lt_dF_of_bondComp_ne hΛ1 h1 h2 h3 hq1)
    (fun c h1 x h2 => (S ω₀).lt_dF_of_notMem_compRegion hΛ1 h1 h2 hq2) hκ hκM hTS.cube_read (fun Y' h1 h2 => hTS.uncut Y' h1 h2 Sb) hTS.cube_inner hTS.cube_mem hε hϱ htO0 htO
    (hcut · _ _ _) hNu' (fun ω Y' φ ψ hy => ((hun ω (n' + ε) (γ₀ + ε) tO hsm Y' _ hy (hU ω)).1).trans (congrArg (fun q => A.uncutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' q (Ψ ω) (u ω) φ) (hq ω φ ψ)))
    (ε' := 2 / (c' / ((C.L : ℝ) ^ 3 * α + (n' + ε) + (γ₀ + ε))) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * C.L * (n' + ε))))) (η := C₃ * (2 * C.L * (n' + ε)))
    (by have h1 := hsm.1; have h2 := hsm.2.1; positivity) (mul_nonneg hC₃.le (by have h1 := hsm.1; positivity)) hsm.2.2.2.2.2
    fun ω Y' φ ψ hy => hq ω φ ψ ▸ (hun ω (n' + ε) (γ₀ + ε) tO hsm Y' _ hy (hU ω)).2
  exact ⟨k.1.congr (fun ω => rfl) (Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).le,
    k.2.1.congr (fun ω => rfl) (Finset.sum_congr (Finset.ext fun Y' => by simp only [Finset.mem_filter]) fun _ _ => rfl).le, k.2.2⟩

end CoreLean.WilsonLoop

end
