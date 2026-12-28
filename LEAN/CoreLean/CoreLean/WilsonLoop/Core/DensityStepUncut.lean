module

public import CoreLean.WilsonLoop.Core.StepWeightTerms
public import CoreLean.WilsonLoop.Core.DensityStepTerms

@[expose] public section

/-!
# The terms of the weights of a step on the sets of a density

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the remainder `ℜ` and the change `𝔚` of the weights are sums of terms of the domains `X`, which are parts of the new boundary term.

* `PartsNums.stepAdm`: the arguments are admissible for the walks.
* `exists_uncutParts`: **the terms of `ℜ` and `𝔚` for all domains `X`.**
-/

universe u v

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

set_option quotPrecheck false in
set_option hygiene false in
local notation "DD" => (ℓ.step σ (S ω₀).hLR).toDomainSeq
set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => walkSeq (S ω₀).seqDom n 𝔫.mw hmw hC
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sb" => (S ω₀).innerSet Λ

/-- **The arguments of the parts of a step are admissible for the walks**, with the numbers `PartsNums`. -/
theorem PartsNums.stepAdm {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L) {𝔫 : FluctNums} {N' d eM : ℕ}
    {cA CA Cr κ E₀ K₁ K₂ cR Crr cJ Kj c₂ β τ η ε' g ϑ E t₀ n' γ₀ θ δ y εf R : ℝ} {Rn : ℕ} {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    (Pn : PartsNums 𝔫 N' d C.L eM cA CA Cr κ E₀ K₁ K₂ cR Crr cJ Kj ((2 * 𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝔫.mw + 2 * (C.L : ℝ) ^ admExp hG R₀ hR₀) (admRad hG R₀ hR₀) (admDer hG R₀ hR₀) c₂ β τ η ε' g ϑ E t₀ n' γ₀ θ δ y εf R Rn)
    (S : H.BoundaryChangeStep eM₁ R₂ σ) {hj : n + 1 ≤ S.seqDom.k} {hmw : 𝔫.mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) 𝔫.mw} [Fact (S.seqDom.IsWide S.seqDom.collarDomain)]
    (A : ActStep hG 𝔫.rM 𝔫.F hj hmw hC S.seqDom.collarDomain 𝔫.γ 𝔫.CD) (hLR : C.L = R₀.L) (hMT : 10 * C.L ^ C.eM < C.L ^ C.mT) (hm₁ : 6 * C.L * (21 * C.L) * C.L ^ admExp hG R₀ hR₀ ≤ C.L ^ 𝔫.mw)
    (hMw : (24 + 2 * 𝔫.F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM) (hcG' : 0 < 𝔫.F.cGam') (hcG : 𝔫.F.cGam' ≤ 𝔫.F.cGam) (hcE : 𝔫.F.cGam ≤ 𝔫.F.cE) (hcu : 𝔫.F.cE ≤ 𝔫.F.ccube) (hc48 : 𝔫.F.ccube ≤ 1 / 48)
    (hγF : 0 < 𝔫.γ) (hβF : 0 < 𝔫.F.β) {βd : ℝ} (hβd : 𝔫.F.β ≤ βd) (hβ1 : βd < 1) (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) :
    StepAdm (S.fieldZone k X) (S.formZone k X) βd t₀ n' γ₀ A (S.boundZone k X) R (n + 1) := by
  have hΩ2 : S.seqDom.Ω (n + 2) = ∅ := by
    change C.toScales.toTorus ((ℓ.step σ S.hLR).Ω (n + 2)) = ∅
    rw [(ℓ.step σ S.hLR).Ω_of_lt (n + 2) (Nat.lt_succ_self _)]
    exact Scales.toTorus_empty
  exact (exists_stepAdm G hG G.isClosed_mats G.isConnected_carrier R₀ hR₀).choose_spec.choose_spec.choose_spec.2.2 A hLR hΩ2 hMT hm₁ hcG' hcG hcE hcu hc48 hγF hβF hβd hβ1
    (isCubeUnion_readZone (S := S.seqDom) hk.le _) ((ℓ.step σ S.hLR).isWalkSupport_support (Nat.succ_pos n) hk.le hMw) Pn.adm₁ (zero_le_one.trans Pn.R_ge) Pn.adm₂ Pn.adm₃ (n + 1)

/-- **The terms of the weights `ℜ`, `𝔚` of a step as parts on the sets of a density**, for all domains `X` with one choice of the forms `𝒜` and of the transformations `w` of the uncut walks;
they are holomorphic in the outer field. -/
theorem exists_uncutParts {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc e : ℕ} {C₂ c₁ : ℝ}
    {Dt : ThresholdData} {𝔫 : FluctNums} {κ K₂ Cr cR β ch c₂ γ : ℝ} {hγ : 0 < γ} (HW : UncutTermsHold.{u, v} hG K eMc C₂ c₁ Dt 𝔫.F e 𝔫.mw 𝔫.γ 𝔫.CD κ K₂ Cr cR β ch c₂ γ hγ) {s : StepNumbers} {C : CubeSystem}
    (hs : s.IsAdmissible { Dt with γ := γ, γ_pos := hγ } C) (hCL : C.L = L) (heC : C.eM = e)
    {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Ωs : Type u} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
    {hj : n + 1 ≤ (S ω₀).seqDom.k} {hmw : 𝔫.mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) 𝔫.mw}
    [Fact ((S ω₀).seqDom.IsWide (S ω₀).seqDom.collarDomain)] (A : ActStep hG 𝔫.rM 𝔫.F hj hmw hC (S ω₀).seqDom.collarDomain 𝔫.γ 𝔫.CD) {βd : ℝ} (hβd : 𝔫.F.β ≤ βd) (hβ1 : βd < 1)
    -- the minimisers
    (Pb : BoundaryNumbers G C.toScales C.eM 27) (hPr : Pb.r = r) (hPe : Pb.eMc = eMc) (hPt : Pb.𝔱 = TransportRule.mean C.toScales Pb.hr Pb.hG) (hPM : Pb.M₁ = K.M₁) (hP₀ : Pb.a₀v = K.a₀v) (hP₁ : Pb.a₁v = K.a₁v)
    (hKe : K.eM₁ ≤ C.mT + C.k) (hMT : 10 * C.L ^ C.eM < C.L ^ C.mT)
    -- the numbers of the arguments
    {t₀ n' γ₀ E R θ g φ₁ ϑ rr : ℝ} {δ : Fin (n + 1) → ℝ} (ht₀ : 0 < t₀) (hn' : 0 ≤ n') (hγ₀ : 0 ≤ γ₀) (hE : E = s.ϑ n / s.g n) (hsm : (1 + E ^ 2) * (t₀ + n' + γ₀) ≤ c₂) (hR : 1 ≤ R)
    (hδe : δ (Fin.last n) = 2 * s.bdFieldRadius C.k ch (n + 1)) (hδ : δ (Fin.last n) ≤ 1 / 32) (hδ0 : 0 ≤ δ (Fin.last n)) (hg : g = s.g n) (hgS : ∀ ω, (S ω).g = g) (hϑ : ϑ = (H.ϑ n).toReal) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    -- the regions and the ranges
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) (hSb : Sb ⊆ bStarO (S ω₀).seqDom n) {m q tt : ℕ}
    (hq2 : q + 2 ≤ C.M * C.R (n + 1) * C.L) (hq1 : q + 1 ≤ m * (C.M * C.L)) (hqe : Real.exp (-(𝔫.F.δI / 16 * q)) ≤ Cr * Real.exp (-(cR * C.R (n + 1)))) (hCr : Real.exp (-(𝔫.F.δI / 16 * (-1))) ≤ Cr)
    (hrt : rr + diamC (walkSeq (S ω₀).seqDom n 𝔫.mw hmw hC) 𝔫.F.RW ≤ tt) (htt1 : 1 ≤ tt) (htt : tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1)) (hg' : C.eM + n ≤ C.mT + C.k)
    (hMw : (24 + 2 * 𝔫.F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM) {Sbb : ℕ → Set (Fin 4 × Site C.size)} (hSbb : Sbb (n + 1) = (ℓ.step σ (S ω₀).hLR).boundaryBonds (n + 1))
    -- the backgrounds
    {Fg : Ωs → GField G C.size} (hreg : ∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' → (DD).walkSupport hg' (A.outerω Sb ι).X ⊆ (DD).Ω n ∧
        SupportField.restrict ((DD).walkSupport hg' (A.outerω Sb ι).X) (Fg ω) ∈ regularFields DD ((DD).walkSupport hg' (A.outerω Sb ι).X) Pb.hG t₀ ∧
          ∀ x ∈ (DD).walkSupport hg' (A.outerω Sb ι).X, ∀ l < (DD).toDomSeq.sc x, Pb.𝔱.chainStep Pb.hr (Fg ω) l x = 1)
    -- the arguments
    {P : Type v} {pa : Ωs → P} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (S ω₀).seqDom))}
    {𝒟 : (X : Finset (C.pi (n + 1) hk).Idx) → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (RepArgs N (SequenceAverages.N0 (S ω₀).seqDom) (n + 1))}
    {An : Finset (C.pi (n + 1) hk).Idx → Finset (Site (SequenceAverages.N0 (S ω₀).seqDom))} {free : Finset (C.pi (n + 1) hk).Idx → Prop} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom)}
    {U : Ωs → Config N (SequenceAverages.N0 (S ω₀).seqDom)} {h : Ωs → Fin (n + 1) → Form1 N (SequenceAverages.N0 (S ω₀).seqDom)} {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}
    (hBg : ∀ X, StepBg hG (S ω₀).seqDom ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ ((S ω₀).outerRecs Λ hmw hC) δ g φ₁ (K₂ * E) (Fin.last n) Nb (𝒟 X) Fl pa U h)
    (hAd : ∀ X, StepAdm ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ A ((S ω₀).boundZone (C.R (n + 1) / 8 + 1) X) R (n + 1))
    (hOa : ∀ ω, (S ω).OuterArgs Λ hmw hC (Fin.last n) (Fl ω) (h ω) (A' ω)) (hU : ∀ ω, U ω = (Fg ω).toConfig.cast (DD).size_eq_N0) :
    ∃ (𝒜 : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 (DD).toSeqDom))
      (w : Ωs → A.outerI Sb → (Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      let Z : A.outerI Sb → Fin 4 → Site (nn C.blockRadius C.mT C.k 0) → Matrix (Fin N) (Fin N) ℂ := fun ι => cutAd ((DD).walkSupport hg' (A.outerω Sb ι).X) (1 : Site C.size → G.carrier) ((DD).pairForm 0)
      let UU : Ωs → A.outerI Sb → Config N (SequenceAverages.N0 (DD).toSeqDom) := fun ω ι =>
        AverageHolo.moveC ((DD).walkField Pb hj hg' (Fg ω) (A.outerω Sb ι).X) (PairConcrete.aC (DD).toSeqDom • 𝒜 ω ι (Z ι))
      let Ψ : Ωs → A.outerI Sb → Quad TT N := fun ω ι => ⟨UU ω ι, 0, 0, _root_.CoreLean.current (PairConcrete.aC (DD).toSeqDom) hG (UU ω ι)⟩
      let u : Ωs → A.outerI Sb → Site (SequenceAverages.N0 (DD).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ := fun ω ι x =>
        ((DD).cStepTransport n hj (AverageHolo.moveC ((Fg ω).cast C.toScales.size_eq_nn).toConfig (Z ι)) (x.cast (DD).size_eq_N0.symm))⁻¹ * w ω ι (Z ι) x
      (∀ ω ι X', (A.outerω Sb ι).X ⊆ (S ω₀).compRegion (hmw := hmw) (hC := hC) m X' → IsMovedMinimiser DD Pb ((DD).walkSupport hg' (A.outerω Sb ι).X) n hj (Fg ω) c₁ C₂ (𝒜 ω ι) (w ω ι)) ∧
      ∀ (𝒬 : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X))) (X : Finset (C.pi (n + 1) hk).Idx), IsConn X →
        HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sbb (C.R (n + 1) / 8 + 1) X) (An X) (stepSet hG (S ω₀).seqDom (Y := (S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ
          ((S ω₀).outerRecs Λ hmw hC) δ g φ₁ (K₂ * E) (Fin.last n) Nb (𝒬 X) (𝒟 X)) Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (U ω), 1, h ω)) (free X)
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.cutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (outerDataAt S ω₀ A A' ω) +
            A.uncutPot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' ⟨U ω, 0, 0, _root_.CoreLean.current (aC TT) hG (U ω)⟩ (Ψ ω) (u ω) (outerDataAt S ω₀ A A' ω)) X) (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) ∧
        HasPart G (S ω₀).labelSites ((S ω₀).readRecs Sbb (C.R (n + 1) / 8 + 1) X) (An X) (stepSet hG (S ω₀).seqDom (Y := (S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (S ω₀).labelSites ((S ω₀).fieldZone (C.R (n + 1) / 8 + 1) X) ((S ω₀).formZone (C.R (n + 1) / 8 + 1) X) βd t₀ n' γ₀ θ
          ((S ω₀).outerRecs Λ hmw hC) δ g φ₁ (K₂ * E) (Fin.last n) Nb (𝒬 X) (𝒟 X)) Fl pa (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG ((S ω₀).termSites (C.R (n + 1) / 8 + 1) X) (U ω), 1, h ω)) (free X)
          (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (fun Y' => A.changePot Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) Y' (Ψ ω) (u ω) (outerVarAt S ω₀ A A' ω) (outerDataAt S ω₀ A A' ω - outerVarAt S ω₀ A A' ω)) X) (β * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X))) ∧
        ∀ ω, ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid (S ω₀).seqDom hj) Y' = X →
          IsWeightHolo S ω₀ A Sb ((S ω₀).bondComp Λ) ((S ω₀).compRegion m) (U ω) (Ψ ω) (u ω) Y' := by
  obtain ⟨𝒜, w, h1, h2⟩ := HW hs hCL heC S ω₀ Pb hPr hPe hPt hPM hP₀ hP₁ hKe hMT A hβd hβ1 ht₀ le_rfl ht₀.le hn' hγ₀ hE hsm hΛ1 hSb hq2 hq1 hqe hCr hg' hreg
  refine ⟨𝒜, w, h1, fun 𝒬 X hX => ?_⟩
  exact h2 hX ((S ω₀).termSets A hΛc hΛ1 hnew hrt htt1 htt hm hg' hMw hL6 hM2 hSbb X) (hBg X) (hAd X) hR hδe hδ hδ0 hg hgS hϑ hOa hθ hθ1 hU

end CoreLean.WilsonLoop

end
