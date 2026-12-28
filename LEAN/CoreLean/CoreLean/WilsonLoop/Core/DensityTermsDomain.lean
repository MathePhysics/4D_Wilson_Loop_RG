module

public import CoreLean.WilsonLoop.Core.DensityTermZones

@[expose] public section

/-!
# All old terms collected into a new term are defined near the arguments of a joined pair

Core, `thm:step-density`(iii) with `prop:boundary-potentials-pairs`. The set `oldDomain` of the arguments at which the old boundary and relic terms with `X̂^{∼3} ⊂ X` are defined, and the relic terms
have the bound `K_b`, is the set at which the potential of the old terms is formed (`IsDensityTerm.isArgPotential`). The arguments near the representatives of a joined pair on `X^♮ ∩ W`, whose gauge field
is regular on the margin of `X^♮`, lie in it.

* `HistoryTests.BoundaryChangeStep.oldIn`: the indices of the old terms.
* `HistoryTests.BoundaryChangeStep.oldDomain`: the set of the arguments.
* `HistoryTests.BoundaryChangeStep.exists_isGoodAt_oldDomain`: the theorem.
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

variable (S hj) in
/-- **The old terms which are collected into the domain `X`.** -/
def oldIn (X : Finset (C.pi (n + 1) hk).Idx) : Finset (FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) :=
  (TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)).filter fun i =>
    CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)

theorem oldTerm_scale_le {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) :
    (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).j ≤ n + 1 := (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans (Nat.le_succ n)

/-- **The set of the arguments at which the old terms of `X` are defined** with the forms with numbers less than `t_*`, and the relic terms have the bound `K_b`. -/
def oldDomain (hG : G.LieInput) (h : t.IsDensityTerm c Dc Sp) (hL : 15 ≤ C.L) (hR : 11 ≤ C.R (n + 1)) (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n))
    (lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))) (fl : ScaleForms N (SequenceAverages.N0 S.seqDom))
    (p : t.Pending) (X : Finset (C.pi (n + 1) hk).Idx) (c₀ α β ts E : ℝ) (Kb : ℕ → ℝ) : Set (RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) :=
  {x | (∀ i ∈ S.oldIn hj X, (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).IsRead hG (oldTerm_scale_le (hj := hj) i) c₀ α fl p (h.bdTerm hj hL hR hΩ i).dom (h.bdTerm hj hL hR hΩ i).inner β ts E x) ∧
    ∀ r, .inr r ∈ S.oldIn hj X → (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam (.inr r)) Ωb (.inr r)).IsLe hG (oldTerm_scale_le (hj := hj) (.inr r)) fl p (h.bdTerm hj hL hR hΩ (.inr r)).dom (h.bdTerm hj hL hR hΩ (.inr r)).inner β ts E (Kb r.1.1) x}

/-- **The class of the families of the relic terms contains the families of the constructions** (`EvalFamilyIn`): the condition on the class of the density under which a step uses the variation of its relic
terms. -/
def _root_.CoreLean.WilsonLoop.CoreTerm.ContainsEvalFamilies {R₀ R₁ : ℕ} [NeZero R₀] [NeZero R₁] (t : CoreTerm C G n) (c : DensityConstants C G) (Sp : DensitySpaces N C) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀)
    (hn : n ≤ D.toSeqDom.k) {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) : Prop :=
  ∀ (lam : ℝ) (Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))) (r : {r // r ∈ t.label.relics}) (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)) (p : t.Pending)
    (φ : PolydiscFamily (PairOn N ((t.oldTerm c D hn lam Ωb (.inr r)).B.support (t.oldTerm c D hn lam Ωb (.inr r)).X) × (Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
      (Fin (t.oldTerm c D hn lam Ωb (.inr r)).j → Form1 N (SequenceAverages.N0 D.toSeqDom)))),
    EvalFamilyIn Q ρ 𝓡 (t.oldTerm c D hn lam Ωb (.inr r)).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn (.inr r) ∩ t.label.support))
      ((t.oldTerm c D hn lam Ωb (.inr r)).B.support (t.oldTerm c D hn lam Ωb (.inr r)).X) ((t.oldTerm c D hn lam Ωb (.inr r)).B.domain (t.oldTerm c D hn lam Ωb (.inr r)).X fl p) φ →
    (φ.map (pullArgs D.size_eq_N0 fun x hx => (((t.relicTerm r.1 r.2).term.cut t.label.support).castGrid_support D.size_eq_N0
        (FinerIdx.grid (S := D.toSeqDom) hn (t.action.relicIdx t.label D hn r).1) rfl (TermAction.sameCubes_grid D hn (t.action.relicIdx t.label D hn r)) x).2 hx)).map
          (BdArgs.cut (X := (t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})) ∈
            Sp.relicFamiliesIn r.1.1 t.label.support ((t.relicTerm r.1 r.2).term.support {(t.relicTerm r.1 r.2).cube})

/-- **The old terms collected into a new term are defined near the arguments of the joined pairs of the new term**, with margins `lam` of their rotations which depend on the term only. -/
theorem exists_isGoodAt_oldDomain {R₁ : ℕ} [NeZero R₁] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn₀ : n ≤ D₀.toSeqDom.k} (h : t.IsDensityTerm c Dc Sp) (hL33 : 33 ≤ C.L) (hM8 : 8 ≤ C.M)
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
        IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ) (h2 := D₀.toSeqDom.Ω_top)
          (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q (S.oldDomain (hj := hj) hG h hL hR hΩ lam Ωb fl p X c₀ t₀ Q.βd tsf E Kb) (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X)
          (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := by
  have hT : oldSeq S.seqDom n = t.label.toDomainSeq.toSeqDom := S.oldSeq_seqDom_eq
  have hD : ∀ l ≤ n, (t.label.step σ S.hLR).toDomainSeq.Ω l = t.label.Ω l := fun l hl => Label.step_Ω_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hl))
  have hΛ : ∀ l (hl : l ≤ n), (t.label.step σ S.hLR).toDomainSeq.Ω (l + 1) ⊆ t.label.innerΛ l (hl.trans t.label.ord_le) := fun l hl => Label.step_Ω_succ_subset_innerΛ t.formation.isNested σ S.hLR hl
  -- the margins
  have hex : ∀ i, ∃ l : ℝ, i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) → (l = 7 / 8 ∨ l = 1) ∧
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).B.HasShapeAt G (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).X Ωb ⟨c.rotationRadius, l, c.boundaryFieldRadius⟩ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).geo (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).Sd (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).ad (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) l Ωb i).An ∧
        ∀ (fl : ScaleForms N (SequenceAverages.N0 S.seqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : t.Pending), t.IsDefinedOver c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) Q ρ 𝓡 Da θmv τ l Ωb i fl p := fun i => by
    by_cases hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)
    · obtain ⟨l, h1, h2, h3⟩ := hdef.of_layers hle hD hΛ hΩb hi
      exact ⟨l, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' hi⟩
  choose lam hlam using hex
  refine ⟨lam, fun i hi => ⟨(hlam i hi).1, (hlam i hi).2.1⟩, ?_⟩
  intro X fl hf𝔉 hfl p P F hP hsep hPj hPΩ hPX hregP An Rb Sb ad lam' hRb hAn hRbS had hlam'
  have hU : ∀ μ x, P.U μ x ∈ G.carrier := (ExplicitConditions.of_setDomains (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) hP.mem.2).real_mem
  have hRd : IsReadBy S.seqDom ρ τ P.j P.Ω P.X (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ := by
    rw [hPj, hPX]
    exact isReadBy_termZones hPΩ hτ hν hγ₀ hν1
  have hregt : IsRegularIn hG S.seqDom τ P.j P.Ω (S.fieldZone (C.R (n + 1) / 8 + 1) X) P.U := hregP.mono le_rfl (fun _ _ => subset_rfl) fieldZone_subset
  obtain ⟨ts₁, hts₁, hts₂⟩ := exists_between htsf
  have hjn : ∀ i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}, ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n := fun i => Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  have hregi : ∀ i ∈ S.oldIn hj X, IsRegularIn hG S.seqDom τ (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 S.seqDom.Ω (t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) P.U := fun i hi => by
    obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
    exact hregP.mono (by rw [hPj]; exact (hjn i).trans (Nat.le_succ n)) (fun l hl => (hPΩ l ((hl.trans (hjn i)).trans (Nat.le_succ n))).ge) (marginZone_subset h hib subset_rfl hiX hL33 hM8)
  have hsites : ∀ i ∈ S.oldIn hj X, ∀ x : Site C.size, (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 : Site (SequenceAverages.N0 S.seqDom)) ∈ blockSet (oldSeq S.seqDom n) (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).𝔅 → x ∈ S.termSet (C.R (n + 1) / 8 + 1) X := fun i hi x hx =>
    oldTerm_site_mem_termSet h (Finset.mem_filter.1 hi).1 subset_rfl (Finset.mem_filter.1 hi).2 hL33 hM8 hx
  have hin : ∀ i ∈ S.oldIn hj X, (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).IsInside (oldTerm_scale_le (hj := hj) i) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) (S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites) Rb An := fun i hi => by
    obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
    refine oldTerm_isInside h hL33 hM8 hT hib (hlam i hib).2.1.anchors_subset subset_rfl hiX (fun x h1 h2 => ?_) hRb hAn
    have h3 : x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ S.termSites (C.R (n + 1) / 8 + 1) X ∩ S.labelSites := Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ (by
      rw [Label.step_support σ S.hLR (CoreTerm.one_le_of_mem_bdSet hib)]; exact h2)⟩
    exact ⟨h3, h3⟩
  -- every old term is defined
  have hread : ∀ ts' < ts, ∀ i ∈ S.oldIn hj X, IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).IsRead hG (oldTerm_scale_le (hj := hj) i) c₀ t₀ fl p (h.bdTerm hj hL hR hΩ i).dom (h.bdTerm hj hL hR hΩ i).inner Q.βd ts' E x}
      (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := fun ts' hts' i hi => by
    obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
    obtain ⟨k1, k2, k3⟩ := hlam i hib
    exact h.oldTerm_isGoodAt (hn1 := hj) hMM hT hib hΩb k1 k2 Pn hDa Km hSq hle hbig ((by norm_num : 28 ≤ 33).trans hL33) hM1 hρ hts2 (k3 fl hf𝔉 hfl p) hP hsep hPj (fun l hl => hPΩ l (hl.trans (Nat.le_succ n)))
      hPX (hsites i hi) (hgauge i P.U hU (hregi i hi)) ⟨(hregi i hi).plaq, (hregi i hi).current⟩ hRd hregt ht₀ htc hνc hRM toTorus_termSet_subset formZone_subset_fieldZone
      (fun q hq hq1 x hx hd => oldTerm_block_fieldZone h hib subset_rfl hiX hL33 hM8 hq hq1 hx hd) (hin i hi) hRbS (fun r hr => oldTerm_anchorRotations h hib subset_rfl hiX k1 (had r hr)) hlam' hts'
  -- every relic term has its bound
  have hrel : ∀ r, .inr r ∈ S.oldIn hj X → IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam (.inr r)) Ωb (.inr r)).IsLe hG (oldTerm_scale_le (hj := hj) (.inr r)) fl p (h.bdTerm hj hL hR hΩ (.inr r)).dom (h.bdTerm hj hL hR hΩ (.inr r)).inner Q.βd tsf E (Kb r.1.1) x}
      (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := fun r hi => by
    obtain ⟨hib, hiX⟩ := Finset.mem_filter.1 hi
    obtain ⟨k1, k2, k3⟩ := hlam _ hib
    have hg := hgauge _ P.U hU (hregi _ hi)
    have M := h.movePair (hn1 := hj) (hL := hL) (hR := hR) (hΩ := hΩ) (c := c) (lam := lam (.inr r)) (Ωb := Ωb) hib hle ((by norm_num : 28 ≤ 33).trans hL33) hM1 (Q := Q) hρ hts2 Pn.E_pos ⟨F, hP⟩ hsep hPj
      (fun l hl => hPΩ l (hl.trans (Nat.le_succ n))) hPX (hsites _ hi) ⟨hg.box_class, hg.box_top⟩
    have hreal := h.oldTerm_realPoint (hn1 := hj) hib k1 rfl (hrb _ (hjn _) _ k1) Pn (hts0.trans_lt htsf) hDa (k3 fl hf𝔉 hfl p) M ⟨(hregi _ hi).plaq, (hregi _ hi).current⟩
    exact h.oldTerm_isGoodAt_isLe (hn1 := hj) hib k2 Km hSq hbig M hreal (h.oldTerm_variesBy (hn := (Nat.le_of_succ_le hj)) (lam (.inr r)) Ωb r) (fun φ hφ => hcls _ _ r fl p φ hφ) (hKb r.1 r.2) (hin _ hi)
      (by rw [hPX]; exact h.bdTerm_dom_subset (hn1 := hj) hib (hsites _ hi)) hts₂.le hts₁ (hread ts₁ hts₂ _ hi)
  have hboth : ∀ i ∈ S.oldIn hj X, IsGoodAt (S := S.seqDom) (R' := D₀.toSeqDom.R) (hR' := D₀.toSeqDom.one_le_R) (Ω' := D₀.toSeqDom.Ω) (h0 := D₀.toSeqDom.Ω_zero) (h1 := D₀.toSeqDom.Ω_succ)
      (h2 := D₀.toSeqDom.Ω_top) (h3 := D₀.toSeqDom.cubes) (h4 := D₀.toSeqDom.sep) Q {x | (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).IsRead hG (oldTerm_scale_le (hj := hj) i) c₀ t₀ fl p (h.bdTerm hj hL hR hΩ i).dom (h.bdTerm hj hL hR hΩ i).inner Q.βd tsf E x ∧ ∀ r, i = .inr r →
        (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam (.inr r)) Ωb (.inr r)).IsLe hG (oldTerm_scale_le (hj := hj) (.inr r)) fl p (h.bdTerm hj hL hR hΩ (.inr r)).dom (h.bdTerm hj hL hR hΩ (.inr r)).inner Q.βd tsf E (Kb r.1.1) x}
      (S.termSites (C.R (n + 1) / 8 + 1) X) S.labelSites Rb (S.fieldZone (C.R (n + 1) / 8 + 1) X) (S.formZone (C.R (n + 1) / 8 + 1) X) t₀ ν₁ γ₀ Ωb ⟨c.rotationRadius, lam', c.boundaryFieldRadius⟩ Sb ad P F := fun i hi => by
    rcases i with i | r
    · exact (hread tsf htsf _ hi).mono fun x hx => ⟨hx, fun r hr => absurd hr Sum.inl_ne_inr⟩
    · exact ((hread tsf htsf _ hi).inter (hrel r hi)).mono fun x hx => ⟨hx.1, fun r' hr => by obtain rfl := Sum.inr.inj hr; exact hx.2⟩
  exact (IsGoodAt.forall (S.oldIn hj X) hboth).mono fun x hx => ⟨fun i hi => (hx i hi).1, fun r hi => (hx _ hi).2 r rfl⟩

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
