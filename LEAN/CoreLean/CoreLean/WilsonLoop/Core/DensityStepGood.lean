module

public import CoreLean.WilsonLoop.Core.DensityStepParts

@[expose] public section

/-!
# The arguments of the joined pairs of a new boundary term lie in the domains of the old terms

Core, `cor:boundary-membership` and `prop:r-potentials-pairs`(i) for the old terms of a density: near the arguments of the joined pairs of a new boundary term, the old boundary and relic terms and the
old `𝐑`-terms which are collected into it are defined.

* `HistoryTests.BoundaryChangeStep.exists_stepGauges`: the gauges on the cubes of the layers for all old terms, from the regularity of the gauge field on their margins (`lem:layer-gauge-condition`).
* `HistoryTests.BoundaryChangeStep.exists_isGoodAt_oldTermsDomain`: the old terms are defined near the arguments.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

namespace HistoryTests.BoundaryChangeStep

/-- **The gauges on the cubes of the layers for the old terms of a step** (`lem:layer-gauge-condition`): the constants depend on the group, `L`, and the numbers `m₁`, `R₁` of the box theorem only. -/
theorem exists_stepGauges (hG : G.LieInput) {L m₁ R₁ : ℕ} (hL28 : 28 ≤ L) (hOdd : Odd L) (hSize : 2 ≤ R₁ * L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG L m₁ R₁) :
    ∃ cg Cg : ℝ, 0 < cg ∧ 0 ≤ Cg ∧ ∀ {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk}
      (S : H.BoundaryChangeStep eM₁ R₂ σ) (hj : n + 1 ≤ S.seqDom.k), C.L = L → m₁ ≤ C.eM → C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM → 1 ≤ C.k → (∀ j ≤ n, 24 ≤ C.R j) →
      ∀ {τ r : ℕ → ℝ} {Br : ℝ}, (∀ l ≤ n, 0 ≤ τ l) → (∀ l ≤ n, (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ cg) → (∀ l ≤ n, Cg * τ (l - 1) ≤ Br * r l) →
      (∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
        IsRegularIn hG S.seqDom τ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 S.seqDom.Ω (t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1
            (C.toScales.toTorus (t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ∩ t.label.support)) r U) ∧
      (∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) (U : Config N (SequenceAverages.N0 S.seqDom)), i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) →
        (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ i.1 S.seqDom.Ω
          (extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
            latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω i.1 i.dom r U) ∧
      ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
          (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
            latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
          LayerGauges S.seqDom G Br S.seqDom.Ω j (C.toScales.toTorus A) r U := by
  obtain ⟨cg, Cg, hcg, hCg, H₀⟩ := Label.exists_layerGauges_of_margin (N := N) (R₀ := 27) hG hL28 hOdd hSize hBox
  refine ⟨cg, Cg, hcg, hCg, ?_⟩
  intro C H n hk eM₁ R₂ t σ S hj hCL hm hRM hk1 hR τ r Br hτ hbud hr
  have hΩt : ∀ l ≤ n, S.seqDom.Ω l = C.toScales.toTorus (t.label.Ω l) := fun l hl => congrArg C.toScales.toTorus (Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl)))
  have hA : ∀ j ≤ n, ∀ A ⊆ t.label.support, ∀ U : Config N (SequenceAverages.N0 S.seqDom), (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ j S.seqDom.Ω
      (extSet S.seqDom (C.toScales.toTorus A) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k j)) ∩
        latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
      LayerGauges S.seqDom G Br S.seqDom.Ω j (C.toScales.toTorus A) r U := by
    intro j hjn A hAW U hU hreg
    have h1 := H₀ t.label (t.label.step σ S.hLR).toDomainSeq hCL hm hRM hk1 hjn (hjn.trans (Nat.le_of_succ_le hj)) A
      (fun l hl => hΩt l (hl.trans hjn)) hU hreg (fun l hl => hτ l (hl.trans hjn)) (fun l hl => hbud l (hl.trans hjn)) (fun l hl => hr l (hl.trans hjn))
    exact (congrArg C.toScales.toTorus (Finset.inter_eq_left.2 hAW)) ▸ h1
  refine ⟨fun i U hU hreg => ?_, fun i U hir hU hreg => ?_, hA⟩
  · have hi : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
    exact H₀ t.label (t.label.step σ S.hLR).toDomainSeq hCL hm hRM hk1 hi (hi.trans (Nat.le_of_succ_le hj)) (t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)
      (fun l hl => hΩt l (hl.trans hi)) hU hreg (fun l hl => hτ l (hl.trans hi)) (fun l hl => hbud l (hl.trans hi)) (fun l hl => hr l (hl.trans hi))
  · have hi : (i.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 i.1.2
    exact (CoreTerm.dom_eq_toTorus i).symm ▸ hA i.1 hi _ (CoreTerm.rSites_subset_support hir (hR i.1 hi)) U hU hreg

/-- **The old terms collected into a new term are defined near the arguments of the joined pairs of the new term**, with margins `lam` of the rotations of the boundary terms which depend on the
term only: the boundary and relic terms, and the `𝐑`-terms. -/
theorem exists_isGoodAt_oldTermsDomain {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M)
    (hMM : (C.L + 9) * C.M₂ ≤ C.M) (hM1 : 1 ≤ C.eM) {hL : 15 ≤ C.L} {hR : 11 ≤ C.R (n + 1)} {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    -- the clause of the density
    {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    (hdef : t.IsDefinedOnMoves c D₀ hn₀ Q ρ 𝓡 Da θmv τ 𝔉)
    (hcls : t.ContainsEvalFamilies c Sp (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) Q ρ 𝓡) (hle : G.carrier ≤ G.complexified)
    {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ Ωb l ↔ x ∈ (t.label.step σ S.hLR).toDomainSeq.Ω l)
    -- the numbers
    {c₀ C₀ ts E : ℝ} (Pn : StepMoveNums c n c₀ C₀ ts E θmv) (hDa : (Da + 3) * C.L ^ n ≤ 3 * Label.reach C n) {h₀ : ℕ} (Km : MoveConst G h₀ c₀ C₀) (hSq : MoveSeq h₀ (oldSeq S.seqDom n))
    (hbig : 2 * (C.L ^ n + 2) < SequenceAverages.N0 S.seqDom) (hρ : ρ.IsValid N C.L) (hts2 : ts ≤ ρ.ρ₂ n) (hrb : ∀ i ≤ n, ∀ l, (l = 7 / 8 ∨ l = 1) → (⟨c.rotationRadius, l, c.boundaryFieldRadius⟩ : BoundaryRadii).IsValid i)
    {t₀ ν₁ γ₀ : ℝ} (hτ : ∀ l ≤ n + 1, τ l ≤ t₀) (hν : ∀ l ≤ n + 1, ρ.ρ₁ l ≤ ν₁) (hγ₀ : ∀ l ≤ n + 1, ρ.ρ₀ l / ρ.CJ ≤ γ₀) (hν1 : ν₁ < 1 / 1024) (ht₀ : 0 ≤ t₀) (htc : (C.L : ℝ) ^ 2 * t₀ ≤ c₀)
    (hνc : 2 * ν₁ < c₀) (hRM : 2 * (C.L : ℝ) ≤ (((oldSeq S.seqDom n).R * C.L ^ C.eM : ℕ) : ℝ))
    (hgauge : ∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) (U : Config N (SequenceAverages.N0 S.seqDom)), (∀ μ x, U μ x ∈ G.carrier) →
      IsRegularIn hG S.seqDom τ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 S.seqDom.Ω (t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) U →
        LayerGauges S.seqDom G Q.Br S.seqDom.Ω (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 (C.toScales.toTorus (t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ∩ t.label.support)) (fun l => ρ.θ * ρ.ρ₀ l) U)
    -- the `𝐑`-terms of the density
    (hR24 : ∀ j ≤ n, 24 ≤ C.R j)
    (hdefR : ∀ i : FinerIdx (S := D₀.toSeqDom) hn₀, 1 ≤ (i.1 : ℕ) → ∃ r, (t.action.rFam D₀ hn₀ i).IsDefinedOnJoined (hj := (Nat.lt_succ_iff.1 i.1.2).trans hn₀) r Q ρ 𝓡)
    (hgaugeR : ∀ (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj)) (U : Config N (SequenceAverages.N0 S.seqDom)), i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) →
      (∀ μ x, U μ x ∈ G.carrier) → IsRegularIn hG S.seqDom τ i.1 S.seqDom.Ω
        (extSet S.seqDom (C.toScales.toTorus (CoreTerm.rSites (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)) (24 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM * sp S.seqDom.L S.seqDom.k i.1)) ∩
          latSupport S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
        LayerGauges S.seqDom G Q.Br S.seqDom.Ω i.1 i.dom (fun l => ρ.θ * ρ.ρ₀ l) U)
    {tsf : ℝ} (hts0 : 0 ≤ tsf) (htsf : tsf < ts) {Kb : ℕ → ℝ} (hKb : ∀ r ∈ t.label.relics, c.B₀ * Sp.relicNumber r < Kb r.1) :
    ∃ lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ,
      (∀ i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj), (lam i = 7 / 8 ∨ lam i = 1) ∧
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).X Ωb ⟨c.rotationRadius, lam i, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).geo (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).ad (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).An) ∧
      ∀ {X : Finset (C.pi (n + 1) hk).Idx} {fl : ScaleForms N (SequenceAverages.N0 S.seqDom)}, fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ {p : t.Pending}
        {P : PairData D₀.toSeqDom N} {F : BaseForms N D₀.toSeqDom}, JoinedToReal G (formedSet Q ρ 𝓡 .large) (P, F) → P.IsSeparated → P.j = n + 1 → (∀ l ≤ n + 1, P.Ω l = S.seqDom.Ω l) →
        P.X = C.toScales.toTorus (S.termSet (C.R (n + 1) / 8 + 1) X) → IsRegularIn hG S.seqDom τ P.j P.Ω (S.newMargin (C.R (n + 1) / 8 + 1) X) P.U →
        ∀ {An : Finset (Site (SequenceAverages.N0 S.seqDom))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
          {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))} {ad : Set (Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {lam' : ℝ},
        (∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
          (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) → (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l) →
        (∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support → y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An) →
        (∀ l, Rb l ⊆ Sb (l + 1)) →
        (∀ r ∈ ad, (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ (t.label.step σ S.hLR).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites X)
          fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) → lam' ≤ 1 →
        -- the classes of the second family
        ∀ {𝒜r : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1))}, IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
          (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q 𝒜r (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X)
          (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F →
        IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
          (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.oldTermsDomain (hj := hj) hG h hL hR hΩ lam Ωb X c₀ t₀ Q.βd tsf E Kb 𝒜r fl p) (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X)
          (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := by
  obtain ⟨lam, h1, h2⟩ := exists_isGoodAt_oldDomain (hj := hj) (hL := hL) (hR := hR) (hΩ := hΩ) h hL33 hM8 hMM hM1 hdef hcls hle hΩb Pn hDa Km hSq hbig hρ hts2 hrb hτ hν hγ₀ hν1 ht₀ htc hνc hRM hgauge
    hts0 htsf hKb
  refine ⟨lam, h1, ?_⟩
  intro X fl hfl hfl' p P F hP hsep hPj hPΩ hPX hreg An Rb Sb ad lam' hRb hAn hRS had hlam' 𝒜r hA
  have k := h2 hfl hfl' (p := p) hP hsep hPj hPΩ hPX hreg hRb hAn hRS had hlam'
  have k' := isGoodAt_rDomain (S := S) (hj := hj) h ((by norm_num : 28 ≤ 33).trans hL33) hM1 hR24 hdefR hle hbig hρ hts2 htsf hgaugeR hP hsep hPj hPΩ hPX hreg (t₀ := t₀) (ν₁ := ν₁) (γ₀ := γ₀)
    (Yt := S.fieldZone (C.R (n + 1) / 8 + 1) X) (Ys := S.formZone (C.R (n + 1) / 8 + 1) X) (Rb := Rb) (Ωb := Ωb) (rb := ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩) (Sb := Sb) (ad := ad)
  exact IsGoodAt.inter (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
    (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) (IsGoodAt.inter (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
    (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) k k') hA

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
