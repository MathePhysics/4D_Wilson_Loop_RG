module

public import CoreLean.WilsonLoop.Core.DensityStepGood
public import CoreLean.WilsonLoop.Core.LayerPairRead

@[expose] public section

/-!
# The arguments of a new boundary term in the space of pairs of several scales

Core (`BALABAN_CORE.tex`), `lem:layer-pair`, `lem:layer-gauge-condition`, and `thm:step-density`(iii): near the representatives of a joined pair at the last scale `n + 1` of a step the pairs of
the arguments lie in the space of pairs of several scales for the sequence of domains of the new label. The gauges on the cubes of the layers follow from the regularity of the gauge field on the
support of the new term with its margin.

* `HistoryTests.BoundaryChangeStep.exists_newGauges`: **the gauges on the cubes of the layers of the new label.**
* `HistoryTests.BoundaryChangeStep.isGoodAt_newLayerRead`: **the condition of the space of several scales at the joined pairs.**
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => t.label.step σ S.hLR
/-- **The gauges on the cubes of the layers of the new label over the support of a new term** (`lem:layer-gauge-condition`): the constants depend on the group, `L`, and the numbers `m₁`, `R₁`
of the box theorem only. -/
theorem exists_newGauges (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL28 : 28 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cg Cg : ℝ, 0 < cg ∧ 0 ≤ Cg ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk}
      (S : H.BoundaryChangeStep eM₁ R₂ σ), n + 1 ≤ S.seqDom.k → C.L = L → m₁ ≤ C.eM → C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM → 1 ≤ C.k →
      ∀ {τ r : ℕ → ℝ} {Br : ℝ}, (∀ l ≤ n + 1, 0 ≤ τ l) → (∀ l ≤ n + 1, (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ cg) → (∀ l ≤ n + 1, Cg * τ (l - 1) ≤ Br * r l) →
      ∀ (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
        IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) U → LayerGauges S.seqDom G Br S.seqDom.Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) r U := by
  obtain ⟨cg, Cg, hcg, hCg, H₀⟩ := Label.exists_layerGauges_of_margin (N := N) (R₀ := 27) hG hL28 hOdd hSize hBox
  refine ⟨cg, Cg, hcg, hCg, ?_⟩
  intro C H n hk eM₁ R₂ t σ S hj hCL hm hRM hk1 τ r Br hτ hbud hr k X U hU hreg
  exact H₀ (t.label.step σ S.hLR) (t.label.step σ S.hLR).toDomainSeq hCL hm hRM hk1 le_rfl hj ((t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 k X) (fun _ _ => rfl) hU hreg hτ hbud hr

/-- **The pairs of the arguments near the joined pairs of a new term lie in the space of several scales** of the new label (Core, `prop:chain-membership`(ii) with `thm:step-density`(iii)). The
sequence of the pair agrees with that of the new label up to the scale `n + 1` only; the cubes of the class of the index `n` also depend on the next domain, which is empty for the new label, and the
gauges on them follow from the regularity of the gauge field. -/
theorem isGoodAt_newLayerRead {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} (h28 : 28 ≤ C.L) (hle : G.carrier ≤ G.complexified) {hG : G.LieInput}
    {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} (hρ : ρ.IsValid N C.L) {Pd : PairSpaceParams N C G} (hQβ : Q.βd = Pd.βd) (hQB : Q.Br = Pd.Br)
    {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {τ A₀ A₁ : ℕ → ℝ}
    (hgauge : ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ (n + 1) S.seqDom.Ω (S.newMargin k X) U →
      LayerGauges S.seqDom G Q.Br S.seqDom.Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) (fun l => ρ.gaugeFactor .large * ρ.ρ₀ l) U)
    (hα₀ : ∀ l ≤ n + 1, ρ.factor .large (n + 1) l * ρ.ρ₀ l < layerFactor Pd.β (n + 1) l * A₀ l) (hα₁ : ∀ l ≤ n + 1, ρ.factor .large (n + 1) l * ρ.ρ₁ l < layerFactor Pd.β (n + 1) l * A₁ l)
    (hα₂ : ∀ l ≤ n + 1, ρ.gaugeFactor .large * ρ.ρ₀ l ≤ A₀ l) {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom} (hP : JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F)) (hPj : P.j = n + 1)
    (hΩ : ∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) (hPX : P.X = C.toScales.toTorus (S.termSet k X)) (hreg : IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin k X) P.U)
    {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} {t₀ ν₁ γ₀ : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
    {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → GLN)} :
    IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
      (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (layerRead (ℓn).toDomainSeq Pd (ℓn).Ω (n + 1) (S.termSet k X) A₀ A₁) (S.termSites k X) S.labelSites Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  obtain ⟨⟨r, tw, R, hF, hB⟩, hE⟩ := hP.mem
  obtain ⟨j, Ω, X', Ub, J, U⟩ := P
  dsimp only at hPj hΩ hPX hreg hE
  subst hPj hPX
  have h0 : S.seqDom.Ω 0 = Set.univ := S.seqDom.Ω_zero
  have hanti : ∀ i < n + 1, Ω (i + 1) ⊆ Ω i := fun i hi => by
    rw [hΩ (i + 1) hi, hΩ i hi.le]
    exact S.seqDom.Ω_succ i
  have hsub : ∀ i ≤ n + 1, S.seqDom.Ω i ⊆ Ω i := fun i hi => (hΩ i hi).ge
  have hz : Ω 0 = Set.univ := (hΩ 0 (Nat.zero_le _)).trans h0
  have hb : IsBelow (⟨n + 1, Ω, C.toScales.toTorus (S.termSet k X), Ub, J, U⟩ : PairData D₀.toSeqDom N) (n + 1) S.seqDom.Ω (C.toScales.toTorus (S.termSet k X)) :=
    ⟨le_rfl, h0, fun i _ => S.seqDom.Ω_succ i, hsub, subset_rfl⟩
  have hs : lowerSize (n + 1) (n + 1) PairSize.large = PairSize.large := ite_eq_right (lt_irrefl _)
  have key : ∀ {Ub : Config N (SequenceAverages.N0 D₀.toSeqDom)} {J A' : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} {K : Form2 N (SequenceAverages.N0 D₀.toSeqDom)}
      {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)} {q : Form1 N (SequenceAverages.N0 D₀.toSeqDom)},
      ExplicitConditions D₀.toSeqDom G Q.βd Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) (ρ.factor .large (n + 1)) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J U A' K ψ q →
        ExplicitConditions D₀.toSeqDom G Q.βd S.seqDom.Ω (n + 1) (C.toScales.toTorus (S.termSet k X)) (ρ.factor .large (n + 1)) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J U A' K ψ q := fun hq => by
    have h1 := hq.restrict_scale h28 Q.βd_pos.le hρ le_rfl hz hanti hsub subset_rfl
    rwa [hs] at h1
  obtain ⟨-, A', K, ψ, q, hq⟩ := hF.explicit
  obtain ⟨K', ψ', q', hq'⟩ := hF.base
  have hg := hgauge U hE.real_mem (hreg.mono le_rfl hsub subset_rfl)
  have hB' : r.HasBaseForm Q.βd ρ .large hG ((⟨n + 1, S.seqDom.Ω, C.toScales.toTorus (S.termSet k X), Ub, J, U⟩ : PairData D₀.toSeqDom N), F) := by
    have h1 := hB.scale (r' := r) (p' := ((⟨n + 1, S.seqDom.Ω, C.toScales.toTorus (S.termSet k X), Ub, J, U⟩ : PairData D₀.toSeqDom N), F)) Q.βd_pos.le h28 hρ hz hanti le_rfl hsub subset_rfl rfl rfl rfl
    rwa [hs] at h1
  have hP' : ((⟨n + 1, S.seqDom.Ω, C.toScales.toTorus (S.termSet k X), Ub, J, U⟩ : PairData D₀.toSeqDom N), F) ∈ formedSet Q ρ 𝓡 .large :=
    ⟨⟨r, tw, _, ⟨hF.formed.restrict hb, ⟨⟨hg.box_class, hg.box_top⟩, A', K, ψ, q, key hq⟩, K', ψ', q', key hq'⟩, hB'⟩, key hE⟩
  have H := isGoodAt_layerRead (D := (ℓn).toDomainSeq) (P := Pd) (Ωs := (ℓn).Ω) (Y' := S.termSites k X) (W := S.labelSites) (Rb := Rb) (Yt := Yt) (Ys := Ys) (t₀ := t₀) (ν₁ := ν₁) (γ₀ := γ₀)
    (Ωb := Ωb) (rb := rb) (Sb := Sb) (ad := ad) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
    (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hle hρ hP' hk hQβ hQB (fun l x => (DomainSeq.ef_mem_toSeqDom_Ω (ℓn).toDomainSeq).trans (by rw [Site.cast_cast_symm]; exact Iff.rfl)) subset_rfl
    (Finset.image_subset_iff.2 fun x hx => Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.1 hx).1, Finset.mem_image_of_mem _ (Finset.mem_inter.1 hx).2⟩) hα₀ hα₁ hα₂
  exact fun r h hr hrot => H r h hr hrot

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop
