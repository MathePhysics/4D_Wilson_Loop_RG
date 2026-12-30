module

public import CoreLean.WilsonLoop.Core.DensityStepFamily
public import CoreLean.WilsonLoop.Core.DensityStepPairs

@[expose] public section

/-!
# The new boundary family of a step is defined at the joined pairs

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii): the family of the new boundary terms (`exists_stepFamily`) is defined at the pairs over the real critical pairs, with every admissible
rotation and boundary field. This is the clause `IsDefinedOnMoves` of the density at the last scale.

* `HasPart.mono_set`: a part on a smaller set of arguments.
* `HistoryTests.BoundaryChangeStep.isDefined_stepFamily`: **the new family is defined at the joined pairs.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- **A part on a set of arguments is a part on every smaller set.** -/
theorem HasPart.mono_set {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W A : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {𝒜 𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y)}
    {Ω : Type*} {F : Ω → ScaleForms N n} {p : Ω → P} {t : Ω → BdArgs N n j Y} {free : Prop} {z : Ω → ℂ} {b : ℝ} (h : HasPart G W Rb A 𝒜 F p t free z b) (hs : ∀ F p, 𝒜' F p ⊆ 𝒜 F p) :
    HasPart G W Rb A 𝒜' F p t free z b := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨Dat, val, h1, fun F p => (hs F p).trans (h2 F p), h3, h4⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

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
local notation "BBn" => (ℓn).partsFamily G (Fin.last n) ρc Sbn k (fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) Dat val

/-- **The new boundary family is defined at the joined pairs** (Core, `thm:step-density`(iii)). The family is that of `exists_stepFamily` for the sets `newArgs`; the class `𝔉` of the fluctuation
fields consists of fields with the bounds of the outer variable of the step. -/
theorem isDefined_stepFamily {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) (h28 : 28 ≤ C.L) (hM1 : 1 ≤ C.eM)
    (hR24 : ∀ j ≤ n + 1, 24 ≤ C.R j) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified) {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)}
    (hρ : ρ.IsValid N C.L) (hρ₂ : 0 < ρ.ρ₂ n) (hRM : 3 * (C.L : ℝ) ≤ ((S.seqDom.R * C.L ^ C.eM : ℕ) : ℝ)) {τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    -- the `𝐑`-terms and the gauges
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q ρ 𝓡)
    {R : RTermFamily N (C.pi (n + 1) hk)} {𝔘R : (X : Finset (C.pi (n + 1) hk).Idx) → Set (PairOn N (R.sites X))} {ρR : CubeGrid C.size} {ϱ κR : ℝ} (hRb : R.IsBounded G 𝔘R ρR ϱ κR)
    (hRo : R.HasOpenDomains G) (hw : R.width = 0) (hnew : ∃ r, (R.castGrid D₀.size_eq_N0 (stepGrid D₀.toSeqDom hk) rfl).IsDefinedOnJoined (hj := hk) r Q ρ 𝓡 .large)
    {𝔘o : (i : Fin n) → (X : Finset (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).Idx) → Set (PairOn N ((t.rFamily i).sites X))} {ρo : Fin n → CubeGrid C.size} {ϱo : Fin n → ℝ} {κo : ℝ}
    (ho : ∀ i, (t.rFamily i).IsBounded G (𝔘o i) (ρo i) (ϱo i) κo) (hoo : ∀ i, (t.rFamily i).HasOpenDomains G)
    (hgaugeA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
      (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
        latSupport S.seqDom (Site.cast eN '' (t.label.supportPlus : Set (Site C.size)))) U →
      LayerGauges S.seqDom G Q.Br S.seqDom.Ω j (C.toScales.toTorus A) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the numbers of the arguments
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : σ.newΛ = Λ) {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {k : ℕ} {θ θ' t₀ ν₁ γ₀ ε g φ₁ φ₂ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < θ') (hε : 0 < ε) (hθr : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → c.rotationRadius m ≤ θ) (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁)
    (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (hν1 : ν₁ < 1 / 1024) {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    (h𝔉 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → StepOuter G g φ₁ φ₂ (Fin.last n) (S.outerRecs Λ hmw hC (Fin.last n)) Nb (cutForms (n + 1) fl))
    {𝒟 : Finset (C.pi (n + 1) hk).Idx → ScaleForms N (SequenceAverages.N0 S.seqDom) → t.Pending → Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}
    -- the family
    {A₀ A₁ : ℕ → ℝ} {B₀ κ : ℝ}
    {Dat : (X : Finset (C.pi (n + 1) hk).Idx) → Unit → ScaleForms N C.size → t.Pending → Set (BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X))}
    {val : (X : Finset (C.pi (n + 1) hk).Idx) → Unit → ScaleForms N C.size → t.Pending → BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X) → ℂ}
    {𝒟s : Set (Finset (C.pi (n + 1) hk).Idx)}
    (k1 : (BBn).IsBounded G 𝒟s (fun X ↦ Sp.layerPairsIn (n + 1) (ℓn).Ω A₀ A₁ (ℓn).support ((BBn).support X)) ((ℓn).rotationLayers (n + 1) hk) ρc
      ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn) B₀ κ)
    (k3 : (BBn).HasOpenDomains G 𝒟s ((ℓn).rotationLayers (n + 1) hk) ρc ((ℓn).boundaryGeometry (n + 1) hk) Sbn (adn))
    (k5 : (BBn).ReadsOn 𝒟s (ℓn).support)
    (k6 : (BBn).ReadsRotatedFields G 𝒟s (fun X => ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors))
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ 𝒟s) (hXc : Cubes.IsConn X)
    (k9 : ∀ F p (s : BdArgs N C.size (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X)), s.2.1 ∈ (adn) X →
      IsRotation G ((ℓn).rotationLayers (n + 1) hk) ρc (n + 1) ((ℓn).boundarySupport (n + 1) hk 0 k X) s.2.1 →
      IsBoundaryField G ρc (n + 1) (((ℓn).boundaryGeometry (n + 1) hk).boundaryBondsIn Sbn ((ℓn).boundarySupport (n + 1) hk 0 k X)) s.2.2 →
      (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ (adn) X → (s.gauge u).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sbn 0 k X) ∈
        S.newArgs hG Λ hmw hC k R (c.collection.depth C) (fun i => t.rFamily i) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) F) p) →
      (∀ u : Site C.size → GLN, (∀ x, u x ∈ G.carrier) → u * s.2.1 ∈ (adn) X → (s.conj.gauge u).normal (ℓn).support (BoundaryFamily.readBonds ((ℓn).boundaryGeometry (n + 1) hk) Sbn 0 k X) ∈
        S.newArgs hG Λ hmw hC k R (c.collection.depth C) (fun i => t.rFamily i) Q.βd t₀ (2 * ν₁ + ε) (γ₀ + ε) θ' (fun l => 2 * c.boundaryFieldRadius (l + 1)) g φ₁ φ₂ Nb 𝒟 X (cutForms (n + 1) (conjForms F)) p) →
          s ∈ (BBn).domain X F p)
    -- the arguments of the potentials near the joined pairs
    (h𝒟 : ∀ fl ∈ 𝔉, (∀ l μ x, fl l μ x ∈ G.lie) → ∀ p {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F) → P.j = n + 1 →
      (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) → P.X = C.toScales.toTorus (S.termSet k X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U →
      IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
        (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (𝒟 X (cutForms (n + 1) fl) p) (S.termSites k X) S.labelSites (S.readRecs Sbn k X) (S.fieldZone k X) (S.formZone k X) t₀ ν₁ γ₀
        ((t.newFamilyData σ S.hLR (BBn) X).lay (ℓn).toDomainSeq) ρc
        ((((ℓn).boundaryGeometry (n + 1) hk).castGrid eN (stepGrid S.seqDom hj) rfl).boundaryBondsIn ((t.newFamilyData σ S.hLR (BBn) X).bds (ℓn).toDomainSeq) (S.termSites k X))
        {r | (fun x : Site C.size => r (x.cast eN)) ∈ (adn) X} P F) (s₀ : PairSize) :
    (t.newFamilyData σ S.hLR (BBn) X).IsDefinedOver D₀ c Q ρ 𝓡 τ 𝔉 (ℓn).Ω 1 s₀ := by
  -- the sites of the terms lie in the support of the label
  have hΛW : ∀ X : Finset (C.pi (n + 1) hk).Idx, (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).innerΛ (n + 1) hk → R.sites X ⊆ (ℓn).support := fun X hX => by
    have e : R.sites X = (C.pi (n + 1) hk).unionSites X := congrArg (fun w => (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter w X)) hw
    exact e.subset.trans ((ℓn).unionSites_enlargeIter_subset_support (w := 0) (Nat.succ_pos n) le_rfl hk (hR24 _ le_rfl) hX (Nat.zero_le 3))
  have hoW : ∀ i : Fin n, ((i : ℕ) + 1) + c.collection.depth C (i + 1) = n + 1 → ∀ X' ∈ Cubes.domains (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).num,
      (C.pi (i + 1) (Nat.succ_le_of_lt (i.2.trans hk))).unionSites X' ⊆ (ℓn).innerΛ (i + 1) (Nat.succ_le_of_lt (i.2.trans hk)) →
        (t.rFamily i).sites X' ⊆ (C.pi (n + 1) hk).unionSites X → (t.rFamily i).sites X' ⊆ (ℓn).support := fun i _ X' _ h1 _ =>
    (ℓn).unionSites_enlargeIter_subset_support (Nat.succ_pos _) (Nat.succ_le_succ i.2.le) _ (hR24 _ (Nat.succ_le_succ i.2.le)) h1
      ((ho i).width_eq.elim (fun h => h.trans_le (Nat.zero_le 3)) fun h => h.le)
  exact isDefined_newFamilyData (hj := hj) hle hρ k1.toIsBoundaryShape k3 hX k6 k5 rfl rfl rfl
    ((termPairSet_newTermPairs (Cubes.mem_domains.2 hXc) hRb hRo (hΛW X) ho hoo hoW).inter TermPairSet.univ) (𝒬s := univ) TermPairSet.univ rfl k9
    (fun hP hPj hPΩ hPX hreg => ⟨⟨mem_newTermPairs_of_joined h hj h28 hM1 hR24 hle hρ hρ₂ hRM hdefR hw hnew hgaugeA hXc id (hP.large hρ (isSeparated_of_seqDom hj hPj hPΩ hRM)) hPj hPΩ hPX hreg, mem_univ _⟩, mem_univ _⟩)
    hΛ hθ hθr hτ hν hγ₀ hν1 (𝒟 := fun fl p => 𝒟 X (cutForms (n + 1) fl) p)
    (fun fl hfl hlie p a ha hq => mem_stepSet hGc hε hθ hθ' (h𝔉 fl hfl hlie) ha hq)
    fun fl hfl hlie p _ _ hP hPj hPΩ hPX hreg => h𝒟 fl hfl hlie p (hP.large hρ (isSeparated_of_seqDom hj hPj hPΩ hRM)) hPj hPΩ hPX hreg

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
