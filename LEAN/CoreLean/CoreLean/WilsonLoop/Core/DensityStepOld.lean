module

public import CoreLean.WilsonLoop.Core.DensityPartsNums
public import CoreLean.WilsonLoop.Core.DensityStepNew
public import CoreLean.WilsonLoop.Core.DensityStepGood

@[expose] public section

/-!
# The old terms of a density in a step

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`: the old boundary and relic terms, the old `𝐑`-terms, and the coupling weights are the potentials `V₀` of a step, and they are defined
near the joined pairs. The margins of the rotations of the old terms are chosen once, before the domains `X`; the potentials and the domains use the same choice.

* `exists_oldPotentials`: **the choice of the margins, the potentials, and the domain of the old terms.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair
open Cubes CubeGrid Blocks

open GaugeGroup GaugeGroup.LieSpace WalkFamilies.ActStep Contracted Contracted.Grid GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => t.label.step σ S.hLR
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (t.label.step σ S.hLR).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "ρc" => BoundaryRadii.mk c.rotationRadius 1 c.boundaryFieldRadius
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk σ S.hLR).boundaryBonds
set_option quotPrecheck false in
set_option hygiene false in
local notation "adn" => fun X => (ℓn).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites (enlargeIter 0 X)) fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)
set_option quotPrecheck false in
set_option hygiene false in
local notation "AN" => (((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN))
set_option quotPrecheck false in
set_option hygiene false in
local notation "DN" => (t.label.step σ S.hLR).toDomainSeq
set_option quotPrecheck false in
set_option hygiene false in
local notation "ΩB" => (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN))
set_option quotPrecheck false in
set_option hygiene false in
local notation "OT" => fun i => t.oldTerm c DN (Nat.le_of_succ_le hj) (lam i) ΩB i

/-- **The old terms of a density in a step**: one choice of the margins `λ_i ∈ {7/8, 1}` for which the old terms have the shape of `def:other-terms`, the potentials `V₀` of the step are the parts
`StepParts` for all domains `X`, and the old terms are defined near the joined pairs. -/
theorem exists_oldPotentials {R₀ : SeqDom} {m₁ : ℕ} {Dt : ThresholdData} {𝔫 : FluctNums} {F : WalkNums} {κp c₁₂ C₁₉ K₁ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ : ℝ} {hγ : 0 < γ}
    (HV : StepPartsHold G R₀ 𝔫.rM m₁ Dt F C.eM 𝔫.mw 𝔫.γ κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ hγ) {s : StepNumbers} (hs : s.IsAdmissible { Dt with γ := γ, γ_pos := hγ } C)
    -- the step
    (S : H.BoundaryChangeStep eM₁ R₂ σ) {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ}
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW S.seqDom.collarDomain)
    (hLR : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ) (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {ρr : RefNumbers} {α₀ α₁ E₀ εf : ℝ} {𝒞 : StepCouplings ρr (hst.toStepGeometry hLR Q hQ OD hNt) α₀ α₁ E₀}
    {hj : n < S.seqDom.k} {hmw' : 𝔫.mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) 𝔫.mw} {Bv a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG 𝔫.rM F (S := (hst.toStepGeometry hLR Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hLR Q hQ OD hNt).ΩD
      (hst.toStepGeometry hLR Q hQ OD hNt).Q (hst.toStepGeometry hLR Q hQ OD hNt).D.U 𝔫.γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Λ₀ : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hΛc : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hnew : σ.newΛ = Λ) (hSb : S.innerSet Λ ⊆ bStarO S.seqDom n)
    -- the density and the block sizes
    (h : t.IsDensityTerm c Dc Sp) (hcnt : t.HasCountableBoundaryTerms) {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    (hR24' : ∀ i ≤ n + 1, 24 ≤ C.R i) (hMw : (24 + 2 * F.RW) * C.L ^ 𝔫.mw * C.L ≤ C.L ^ C.eM) (hm₁ : 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ 𝔫.mw) (hMT : 10 * C.L ^ C.eM < C.L ^ C.mT)
    {m₂ R₁' : ℕ} {CS δ₀ : ℝ} (hsz : StepSizes S.seqDom n 𝔫.mw hmw' hC (F.δ / 4) m₂ R₁' CS δ₀) (hSq : MoveSeq (hS R₀) (oldSeq S.seqDom n)) (hmw3 : 3 ≤ 𝔫.mw)
    (hLω : (C.L : ℝ) ^ 12 * layerOmega S.seqDom 𝔫.mw F ≤ 1 / 2)
    (hκc : κ ≤ c.κ) (hκ7 : 5 * (kappaC + 7) ≤ c.κ) (hκp : 2 ^ 10 * c.κ ≤ κp) (hβQ1 : Q.βd < 1) (hB : c.B₀ = B₀) (hϱ : ∀ i ≤ n, 0 ≤ c.ϱ i ∧ c.ϱ i ≤ s.ĝ i ^ κ₀)
    (hdep : c.collection.depthConstant { Dt with γ := γ, γ_pos := hγ } C f cρ ≤ KD) (hρ₀ : ∀ i ≤ n, c.collection.ρ₀ i = s.α₀ i / f) (hρ₁ : ∀ i ≤ n, c.collection.ρ₁ i = s.α₁ i / f)
    (hρ₂ : ∀ i ≤ n, c.collection.ρ₂ i = cρ * c.collection.ρ₀ i) (hβc : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k))
    {c₀ C₀ r : ℝ} (Km : MoveConst G (hS R₀) c₀ C₀) (hr : G.IsLogRadius r) (hc₀ : c₀ ≤ 1 / 2) (hcr : 2 * c₀ ≤ r)
    -- the numbers of the step
    {E y θ t₀ ν₁ γr₀ ε ts tsf : ℝ} {Kb : ℕ → ℝ} (hg : 𝒞.g = s.g n) (hE : E = s.ϑ n / s.g n) (hδ0 : 0 ≤ c.boundaryFieldRadius (n + 1)) (hδ : 2 * c.boundaryFieldRadius (n + 1) ≤ 1 / 32)
    (hφ : 0 ≤ K₂ * E) (hθ : 0 ≤ θ) (hy : y = (1 + θ) * (K₂ * E + 5 * (𝒞.g⁻¹ * (2 * c.boundaryFieldRadius (n + 1))))) (hy2 : y ≤ 2 * K₂ * E + 1) (hεf : (8 / 3 + 2 * K₂) * s.ϑ n ≤ εf)
    (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ 2 * ν₁ + ε) (hγ₀' : 0 ≤ γr₀ + ε) (hc₂ : t₀ + (2 * ν₁ + ε) + (γr₀ + ε) ≤ c₂) (hct : ct * s.α₀ n ≤ tsf) (hKb0 : ∀ m, 0 ≤ Kb m) (hKb2 : ∀ i, Kb i ≤ 2 * c.B₀ * relicCount C s.ĝ i)
    -- the domain of the old terms
    {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M)
    (hMM : (C.L + 9) * C.M₂ ≤ C.M) (hM1 : 1 ≤ C.eM)
    -- the clause of the density
    {Q₀ : PairSetting S.P.hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τr : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    (hdef : t.IsDefinedOnMoves c D₀ hn₀ Q₀ ρ 𝓡 Da θmv τr 𝔉)
    (hcls : t.ContainsEvalFamilies c Sp (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) Q₀ ρ 𝓡) (hle : G.carrier ≤ G.complexified)
    -- the numbers
    (Pm : StepMoveNums c n c₀ C₀ ts (nearFactor S.seqDom n F (4 * Label.reach C n)) θmv) (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n)
    (hbig : 2 * (C.L ^ n + 2) < SequenceAverages.N0 S.seqDom) (hρ : ρ.IsValid N C.L) (hts2 : ts ≤ ρ.ρ₂ n) (hrb : ∀ i ≤ n, ∀ l, (l = 7 / 8 ∨ l = 1) → (⟨c.rotationRadius, l, c.boundaryFieldRadius⟩ : BoundaryRadii).IsValid i)
    (hτ : ∀ l ≤ n + 1, τr l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁) (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γr₀) (hν1 : ν₁ < 1 / 1024)  (htc : (C.L : ℝ) ^ 2 * t₀ ≤ c₀)
    (hνc : 2 * ν₁ < c₀) (hRM' : 2 * (C.L : ℝ) ≤ (((oldSeq S.seqDom n).R * C.L ^ C.eM : ℕ) : ℝ))
    (hgauge : ∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
      IsRegularIn S.P.hG S.seqDom τr (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 S.seqDom.Ω (t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) U →
        LayerGauges S.seqDom G Q₀.Br S.seqDom.Ω (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 (C.toScales.toTorus (t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ∩ t.label.support)) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the `𝐑`-terms of the density
    (hR24 : ∀ j ≤ n, 24 ≤ C.R j)
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q₀ ρ 𝓡)
    (hgaugeR : ∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) (U : Config N (SequenceAverages.N0 S.seqDom)), i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) →
      (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn S.P.hG S.seqDom τr i.1 S.seqDom.Ω
        (extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
          latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
        LayerGauges S.seqDom G Q₀.Br S.seqDom.Ω i.1 i.dom (fun l => ρ.θ * ρ.ρ₀ l) U)
    (hts0 : 0 ≤ tsf) (htsf : tsf < ts) (hKb : ∀ r ∈ t.label.relics, c.B₀ * Sp.relicNumber r < Kb r.1)
    -- the classes of the second family
    {𝒜r : Finset (C.pi (n + 1) hk).Idx → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    (hAr : ∀ X, ∀ Y : Finset (scaleGrid S.seqDom n).Idx, coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx) → ReadsClass (hst.toStepGeometry hLR Q hQ OD hNt) 𝒞.T (gset S.seqDom n Y) (𝒜r X))
    (hgoodA : ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)}, fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ {p : t.Pending} {P : PairData D₀.toSeqDom N}
        {Ff : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q₀ ρ 𝓡 .large) (P, Ff) → P.IsSeparated → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
        P.X = C.toScales.toTorus (S.termSet (C.R (n + 1) / 8 + 1) X) → IsRegularIn S.P.hG S.seqDom τr P.j P.Ω (S.newMargin (C.R (n + 1) / 8 + 1) X) P.U →
      ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)},
      (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
        (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
      (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q₀ (𝒜r X) (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γr₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P Ff)
    (hQQ : Q.βd = Q₀.βd) (hFβ : F.β = Q₀.βd) :
    ∃ lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ,
      (∀ i ∈ TermAction.bdSet t.label DN (Nat.le_of_succ_le hj), (lam i = 7 / 8 ∨ lam i = 1) ∧
        (OT i).B.HasShapeAt G (OT i).X ΩB ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (OT i).geo (OT i).Sd (OT i).ad (OT i).An) ∧
      (∀ X ∈ (ℓn).boundaryDomains (Fin.last n), StepParts (𝔫.withThreshold εf) 𝒞 O Λ₀ (fun Y => coarseSet S.seqDom hj Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (fun Fl Y x => x.cutOuterFd S.P.hG hmw' hC 𝒞.g (H.ϑ n).toReal {b | b ∈ S.castBonds S.boundaryBonds} (S.castBonds ↑(C.fluctTestBonds hk σ.region))
      (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) (S₀ S.seqDom n (bStarO S.seqDom n) Y) (Fin.last n) Fl)
    (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).onPairs i.2) h.rIdx_reads
    (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
    (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) (S.oldBoundaryTerm (hj := hj) S.P.hG h hL hRn hΩ lam ΩB) (S.innerSet Λ) (S.termSites (C.R (n + 1) / 8 + 1) X) ((S.termSites (C.R (n + 1) / 8 + 1) X) ∩ S.labelSites) (S.readRecs Sbn (C.R (n + 1) / 8 + 1) X) AN (boundedArgs S.P.hG S.seqDom (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) Q₀.βd t₀ (2 * ν₁ + ε) (γr₀ + ε) θ (S.outerRecs Λ hmw' hC) (fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) 𝒞.g (K₁ * E) (K₂ * E) (Fin.last n) (S.nearRecs Λ hmw' hC) (S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam ΩB X c₀ t₀ Q₀.βd tsf (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb (𝒜r X))) t₀ (2 * ν₁ + ε) (γr₀ + ε) (5 / 3 * E) y τ) ∧
      (∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)}, fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ {p : t.Pending} {P : PairData D₀.toSeqDom N}
        {Ff : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q₀ ρ 𝓡 .large) (P, Ff) → P.IsSeparated → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
        P.X = C.toScales.toTorus (S.termSet (C.R (n + 1) / 8 + 1) X) → IsRegularIn S.P.hG S.seqDom τr P.j P.Ω (S.newMargin (C.R (n + 1) / 8 + 1) X) P.U →
      ∀ {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)},
      (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
        (∃ A ∈ (ℓn).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast eN) ∈ Rb l) →
      (∀ l, Rb l ⊆ Sb (l + 1)) → (∀ r ∈ ad, (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X) →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q₀ ((fun X => S.oldTermsDomain (hj := hj) S.P.hG h hL hRn hΩ lam ΩB X c₀ t₀ Q₀.βd tsf (nearFactor S.seqDom n F (4 * Label.reach C n)) Kb (𝒜r X)) X fl p) (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γr₀
        (fun l => ((ℓn).rotationLayers (n + 1) hk l).image (Site.cast eN)) ρc Sb ad P Ff) := by
  have hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast eN ∈ ΩB l ↔ x ∈ (DN).Ω l := fun l hl x => by
    have h1 : (ℓn).rotationLayers (n + 1) hk l = (ℓn).Ω l := ite_eq_left hl
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hx
      rw [h1] at hz
      have h2 : z = x := by
        have h3 := congrArg (Site.cast (eN).symm) hzx
        rwa [Site.cast_cast_symm, Site.cast_cast_symm] at h3
      exact h2 ▸ hz
    · exact fun hx => Finset.mem_image_of_mem _ (h1.symm ▸ hx)
  obtain ⟨lam, hlam, hgood⟩ := HistoryTests.BoundaryChangeStep.exists_isGoodAt_oldTermsDomain (S := S) (hj := hj) (hn₀ := hn₀) h hL33 hM8 hMM hM1 (hL := hL) (hR := hRn) (hΩ := hΩ) hdef hcls hle hΩb Pm hDa Km hSq hbig hρ hts2 hrb
    hτ hν hγ₀ hν1 ht₀ htc hνc hRM' hgauge hR24 hdefR hgaugeR hts0 htsf hKb
  refine ⟨lam, hlam, fun X hX => ?_, ?_⟩
  · have hAn : ∀ q ∈ (ℓn).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (ℓn).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support → y.cast eN ∈ AN :=
      fun q hq y hy _ _ => Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨q, hq, hy⟩)
    have k := HV hs hLR rfl hst hLR Q hQ OD hNt (𝔫 := 𝔫.withThreshold εf) (𝒞 := 𝒞) (O := O) (Λ₀ := Λ₀) (Sb := S.innerSet Λ) (Tc := S.castBonds ↑(C.fluctTestBonds hk σ.region)) (Bw := bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ))
      (Bo := S.outerRecs Λ hmw' hC) (Rb := S.readRecs Sbn (C.R (n + 1) / 8 + 1) X) (An := AN) (Nb := S.nearRecs Λ hmw' hC) (δ := fun l : Fin (n + 1) => 2 * c.boundaryFieldRadius (l + 1)) (θ := θ) (φ₁ := K₁ * E) (φ₂ := K₂ * E)
      (ϑ := (H.ϑ n).toReal) (X := X) (𝒜r := 𝒜r X) (hAr X) h hcnt (hL := hL) (hRn := hRn) (hΩ := hΩ) (lam := lam) (Ωb := ΩB) (fun i hi => (hlam i hi).2) (fun l μ x hb hA => HistoryTests.BoundaryChangeStep.mem_readRecs_of_old l μ x hb hA) hAn hΛc hnew
      (Sbb := Sbn) (Label.Formation.boundaryBonds_step_self t.formation hk σ S.hLR) subset_rfl hSb (fun b hb => ⟨rfl, b, hb, rfl⟩) hM8 hR24' hMw hm₁ hMT hsz hSq hmw3 hLω hκc hκ7 hκp (hFβ.trans hQQ.symm).le hβQ1 hB hϱ hdep hρ₀ hρ₁
      hρ₂ hβc hζ (αm := t₀) Km hr hc₀ hcr hg hE (mul_nonneg zero_le_two hδ0) hδ hφ hθ (by rw [← hg]; exact hy ▸ hy2) hεf ht₀ hn' hγ₀' hc₂ hct hKb0 hKb2
    rw [hQQ, hFβ] at k
    rw [hy]
    exact k.1
  · intro X fl hfl hfl' p P Ff hP hsep hPj hPΩ hPX hreg Rb Sb ad hRb hRS had
    exact hgood hfl hfl' hP hsep hPj hPΩ hPX hreg (An := Finset.univ) hRb (fun _ _ _ _ _ _ => Finset.mem_univ _) hRS had le_rfl (hgoodA hfl hfl' (p := p) hP hsep hPj hPΩ hPX hreg hRb hRS had)

end CoreLean.WilsonLoop

end
