module

public import CoreLean.WilsonLoop.Core.DensityTermIn
public import CoreLean.WilsonLoop.Core.JoinedGood

@[expose] public section

/-!
# The boundary and relic terms of a density are defined at the pairs which the later steps form

Core, `def:other-terms`: "a term which a step or an operation creates is defined at a pair when every pair which the construction forms over it lies in the domain of the term which is read
there", and, for the terms which depend on the pending variables of a relic region, "at the pairs which satisfy the anchor condition of the region". The clause is carried by the induction on
the steps, and it does not depend on the later labels, since a step does not change the domains `Ω_l`, `l ≤ n`.

* `PairData.HasRoom.mono`: the room of a pair on a smaller set.
* `BoundaryFamily.onRotations_onRotations`: the rotations for finer layers.
* `CoreTerm.marginZone`: the set on which the gauge field of the pairs is regular, a neighbourhood of the support of the term in the set `W⁺` of the label.
* `CoreTerm.IsDefinedOnMoves`: the clause, with the margin of the rotations for which the term has its properties.
* `CoreTerm.IsDefinedOnMoves.of_layers`: the clause for the layers of a later label.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The room of a pair is asked on a set of sites, and it holds on the smaller sets. -/
theorem PairData.HasRoom.mono {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {n : ℕ} {b : ℝ} {Zs Zs' : Set (Tor (ellT S.L S.mT))} {P : PairData S N}
    (h : P.HasRoom Q ρ n b Zs) (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i) (hZ : P.X ∩ Zs' ⊆ P.X ∩ Zs) : P.HasRoom Q ρ n b Zs' := by
  obtain ⟨A', K, ψ, p, hE⟩ := h
  have key : ∀ u : ℕ → ℝ, LayerLe P.Ω P.Ω P.j P.j (P.X ∩ Zs') u u := fun u x _ l m hl hm => by
    obtain rfl : l = m := le_antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm) (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun _ _ _ _ h => h⟩
  exact ⟨A', K, ψ, p, hE.restrict Q.βd_pos.le h0 hZ (key _) (key _) (key _)⟩

omit [NeZero N] in
/-- **The rotations for finer layers**: a rotation for the sets `Ω'` is one for the sets `Ω`. -/
theorem BoundaryFamily.onRotations_onRotations {n j : ℕ} [NeZero n] {Par : Type*} {π : CubeGrid n} (B : BoundaryFamily N π j Par) {Ω Ω' : ℕ → Finset (Site n)} (ρ : BoundaryRadii)
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → Ω i ⊆ Ω' i ∧ Ω' (i + 1) ⊆ Ω (i + 1)) : (B.onRotations G Ω ρ).onRotations G Ω' ρ = B.onRotations G Ω' ρ := by
  have e : (fun X F p => ((B.onRotations G Ω ρ).onRotations G Ω' ρ).domain X F p) = fun X F p => (B.onRotations G Ω' ρ).domain X F p :=
    funext fun X => funext fun F => funext fun p => Set.ext fun t => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, IsRotation.of_layers h.2 hΩ⟩, h.2⟩⟩
  exact congrArg (fun d => ({ B with domain := d } : BoundaryFamily N π j Par)) e

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {R₀ R₁ : ℕ} [NeZero R₀] [NeZero R₁]

namespace CoreTerm

/-- The layers of the rotations of the term of the index `i`, for the label of the density. -/
def ownLayers (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) (l : ℕ) :
    Finset (Site (SequenceAverages.N0 D.toSeqDom)) :=
  (t.label.rotationLayers (t.action.bdIdx t.label D hn i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2).trans hn) l).image (Site.cast D.size_eq_N0)

/-- **The support of the term of the index `i` with its margin**: the points of `W⁺` within the distance `24Ma_j` of the support `X^♮` of the term, `j` its scale. The pairs are given on
`X^♮ ∩ W`, and their gauge fields are regular on this set, which contains the cubes with a side of at most `20Ma_l`, `l ≤ j`, which meet `X^♮ ∩ W`, with a margin
(`cor:support-argument-admissible`, `lem:layer-gauge-condition`). -/
def marginZone (t : CoreTerm C G n) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) :
    Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) :=
  extSet D.toSeqDom (C.toScales.toTorus (t.oldSupport D hn i)) (24 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k (t.action.bdIdx t.label D hn i).1)) ∩
    WalkFamilies.latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))

/-- **The term of the index `i` is defined at the moved pairs** for the margin `lam` of the rotations (Core, `def:other-terms`): the term has the properties of a
boundary term, and its domain contains the pairs on `X^♮ ∩ W` with the domains `Ω_l`, `l ≤ j`, of the label which arise by a move, are joined to real pairs, have the room near the anchors,
and a gauge field which is regular on the margin (`marginZone`) with the constants `τ_l`, and whose field of the move satisfies the anchor condition of the regions of the term, with every admissible rotation and every boundary field, at the fluctuation fields of a class `𝔉`: a term which a step creates is defined where
the outer field of the step is small (`thm:step-density`(iii), `StepOuter`), and not at every fluctuation field. The set of the pairs is that of the scales
`n' ≥ n` of the later steps. The pairs are those over a fixed sequence `D₀`; the sequence `D` enters through the size of the lattice only (`IsDefinedAt.of_seq`). -/
def IsDefinedAt (t : CoreTerm C G n) (c : DensityConstants C G) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (hn : n ≤ D.toSeqDom.k) {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁}
    {hG : G.LieInput} (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (Da : ℕ) (θmv τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics})
    (lam : ℝ) : Prop :=
    (t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.HasShapeAt G (t.oldTerm c D hn lam (t.ownLayers D hn i) i).X (t.ownLayers D hn i) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D hn lam (t.ownLayers D hn i) i).geo (t.oldTerm c D hn lam (t.ownLayers D hn i) i).Sd (t.oldTerm c D hn lam (t.ownLayers D hn i) i).ad
      (t.oldTerm c D hn lam (t.ownLayers D hn i) i).An ∧
    ∀ (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : t.Pending) (n' : ℕ), n ≤ n' → ∀ (P : PairData D₀.toSeqDom N)
      (Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))), (∀ l ≤ (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j, Ω l = C.toScales.toTorus (t.label.Ω l)) →
      ∀ 𝔄 : Form1 N (SequenceAverages.N0 D.toSeqDom),
        PairData.IsJoined Q ρ 𝓡 .strict (P.move hG (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0) →
        (P.move hG (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).HasRoom Q ρ n' (ρ.θ * ρ.β / 8)
          {z | ∃ q ∈ t.oldRegions D hn i, z ∈ anchorSites D Da q} →
        (∀ q ∈ t.oldRegions D hn i, AnchorMove D₀.toSeqDom q.1 (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) (anchorSites D Da q) P.U 𝔄 (θmv q.1 * 4⁻¹ ^ (n' - q.1))) →
        IsRegularIn hG D₀.toSeqDom τ (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j Ω (t.marginZone D hn i) P.U →
        ∀ (r : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j → Form1 N (SequenceAverages.N0 D.toSeqDom)),
          IsRotation G (t.ownLayers D hn i) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j
            ((t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.support (t.oldTerm c D hn lam (t.ownLayers D hn i) i).X) r → r ∈ (t.oldTerm c D hn lam (t.ownLayers D hn i) i).ad →
          IsBoundaryField G ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j
            ((t.oldTerm c D hn lam (t.ownLayers D hn i) i).geo.boundaryBondsIn (t.oldTerm c D hn lam (t.ownLayers D hn i) i).Sd
              ((t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.support (t.oldTerm c D hn lam (t.ownLayers D hn i) i).X)) h →
          (pairRestrict ((t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.support (t.oldTerm c D hn lam (t.ownLayers D hn i) i).X)
            ((P.move hG (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).Ub,
              (P.move hG (t.oldTerm c D hn lam (t.ownLayers D hn i) i).j Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).J), r, h) ∈
            (t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.domain (t.oldTerm c D hn lam (t.ownLayers D hn i) i).X fl p

/-- **The boundary and relic terms of a density are defined at the moved pairs**, each for one of the two margins of the rotations. -/
def IsDefinedOnMoves (t : CoreTerm C G n) (c : DensityConstants C G) (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁) (hn : n ≤ D₀.toSeqDom.k) {hG : G.LieInput}
    (Q : PairSetting hG D₀.toSeqDom) (ρ : StepRadii) (𝓡 : Set (Root D₀.toSeqDom N)) (Da : ℕ) (θmv τ : ℕ → ℝ) (𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))) : Prop :=
  ∀ i ∈ TermAction.bdSet t.label D₀ hn, ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧ t.IsDefinedAt c D₀ hn Q ρ 𝓡 Da θmv τ 𝔉 i lam

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₁} {hn : n ≤ D.toSeqDom.k}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The layers of a later label are finer than those of the terms**: its domains `Ω_l`, `l ≤ n`, are those of the label, and `Ω_{l+1} ⊆ Λ_l^{∼-1}`. -/
theorem ownLayers_fine (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l) (hΛ : ∀ l (hl : l ≤ n), D.Ω (l + 1) ⊆ t.label.innerΛ l (hl.trans t.label.ord_le))
    {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))} (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ Ωb l ↔ x ∈ D.Ω l)
    (i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}) (l : ℕ) (_ : 1 ≤ l) (l2 : l ≤ (t.action.bdIdx t.label D hn i).1) :
    t.ownLayers D hn i l ⊆ Ωb l ∧ Ωb (l + 1) ⊆ t.ownLayers D hn i (l + 1) := by
  have hm : ((t.action.bdIdx t.label D hn i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hx' : x ∈ t.label.Ω l := by rwa [Label.rotationLayers, ite_eq_left l2] at hx
    exact (hΩb l (by omega) x).2 (hD l (l2.trans hm) ▸ hx')
  · intro y hy
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    have hx := (hΩb (l + 1) (by omega) x).1 hy
    refine Finset.mem_image_of_mem _ ?_
    unfold Label.rotationLayers
    split_ifs with hl
    · exact hD (l + 1) (hl.trans hm) ▸ hx
    · obtain e : l = (t.action.bdIdx t.label D hn i).1 := by omega
      have h1 := hΛ l (l2.trans hm) hx
      subst e
      exact h1

/-- **The clause for one index does not depend on the sequence `D`** which writes the size of the lattice. -/
theorem IsDefinedAt.of_seq {hn₀ : n ≤ D₀.toSeqDom.k} {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    {i : FinerIdx (S := D₀.toSeqDom) hn₀ ⊕ {r // r ∈ t.label.relics}} {lam : ℝ} (h : t.IsDefinedAt c D₀ hn₀ Q ρ 𝓡 Da θmv τ 𝔉 i lam) : t.IsDefinedAt c D hn Q ρ 𝓡 Da θmv τ 𝔉 i lam := by
  rcases i with i | i <;> exact h

/-- **The clause for the layers of a later label** `D`: the hypotheses of `OldTerm.isGoodAt` on the shape and on the domain of the term. The pairs are those over the fixed sequence `D₀`. -/
theorem IsDefinedOnMoves.of_layers {hn₀ : n ≤ D₀.toSeqDom.k} {hG : G.LieInput} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {𝓡 : Set (Root D₀.toSeqDom N)} {Da : ℕ} {θmv τ : ℕ → ℝ} {𝔉 : Set (ScaleForms N (SequenceAverages.N0 D₀.toSeqDom))}
    (h : t.IsDefinedOnMoves c D₀ hn₀ Q ρ 𝓡 Da θmv τ 𝔉) (hle : G.carrier ≤ G.complexified) (hD : ∀ l ≤ n, D.Ω l = t.label.Ω l)
    (hΛ : ∀ l (hl : l ≤ n), D.Ω (l + 1) ⊆ t.label.innerΛ l (hl.trans t.label.ord_le)) {Ωb : ℕ → Finset (Site (SequenceAverages.N0 D.toSeqDom))}
    (hΩb : ∀ l ≤ n + 1, ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ Ωb l ↔ x ∈ D.Ω l) {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}}
    (hi : i ∈ TermAction.bdSet t.label D hn) :
    ∃ lam : ℝ, (lam = 7 / 8 ∨ lam = 1) ∧ (t.oldTerm c D hn lam Ωb i).B.HasShapeAt G (t.oldTerm c D hn lam Ωb i).X Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩
      (t.oldTerm c D hn lam Ωb i).geo (t.oldTerm c D hn lam Ωb i).Sd (t.oldTerm c D hn lam Ωb i).ad (t.oldTerm c D hn lam Ωb i).An ∧
      ∀ (fl : ScaleForms N (SequenceAverages.N0 D.toSeqDom)), fl ∈ 𝔉 → (∀ l μ x, fl l μ x ∈ G.lie) → ∀ (p : t.Pending) (P : PairData D₀.toSeqDom N) {Zs : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))},
        (∀ q ∈ t.oldRegions D hn i, anchorSites D Da q ∩ C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support) ⊆ Zs) → ∀ 𝔄 : Form1 N (SequenceAverages.N0 D.toSeqDom),
        PairData.IsJoined Q ρ 𝓡 .strict (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0) →
        (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs →
        (∀ q : {q // q ∈ t.oldRegions D hn i}, AnchorMove D₀.toSeqDom q.1.1 (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) (anchorSites D Da q.1) P.U 𝔄
          (θmv q.1.1 * 4⁻¹ ^ (n - q.1.1))) →
        IsRegularIn hG D₀.toSeqDom τ (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (t.marginZone D hn i) P.U →
        ∀ (r : Site (SequenceAverages.N0 (oldSeq D.toSeqDom n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Fin (t.oldTerm c D hn lam Ωb i).j → Form1 N (SequenceAverages.N0 (oldSeq D.toSeqDom n))),
          IsRotation G Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam Ωb i).j ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X) r →
          (∀ q : {q // q ∈ t.oldRegions D hn i}, ∀ y ∈ t.oldAnchors D q.1,
            AnchorBound (r y) (lam * (C.anchorConst * c.collection.ρ₂ q.1.1) * 2⁻¹ ^ ((t.oldTerm c D hn lam Ωb i).j - q.1.1))) →
          IsBoundaryField G ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ (t.oldTerm c D hn lam Ωb i).j
            ((t.oldTerm c D hn lam Ωb i).geo.boundaryBondsIn (t.oldTerm c D hn lam Ωb i).Sd ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X)) h →
          (pairRestrict ((t.oldTerm c D hn lam Ωb i).B.support (t.oldTerm c D hn lam Ωb i).X)
            ((P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).Ub,
              (P.move hG (t.oldTerm c D hn lam Ωb i).j D.toSeqDom.Ω (C.toScales.toTorus (t.oldSupport D hn i ∩ t.label.support)) 𝔄 0).J), r, h) ∈
            (t.oldTerm c D hn lam Ωb i).B.domain (t.oldTerm c D hn lam Ωb i).X fl p := by
  obtain ⟨lam, hlam, h0⟩ := h i hi
  obtain ⟨hS, hd⟩ := h0.of_seq (D := D) (hn := hn)
  have hfine := ownLayers_fine (hn := hn) hD hΛ hΩb i
  have e : (t.oldTerm c D hn lam (t.ownLayers D hn i) i).B.onRotations G Ωb ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ = (t.oldTerm c D hn lam Ωb i).B :=
    BoundaryFamily.onRotations_onRotations ((t.action.cut t.label.support).bdFam t.label D hn i) ⟨c.rotationRadius, lam, c.boundaryFieldRadius⟩ hfine
  have hm : ((t.action.bdIdx t.label D hn i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label D hn i).1.2
  refine ⟨lam, hlam, ?_, ?_⟩
  · have h1 := BoundaryFamily.HasShapeAt.onRotations (B := (t.oldTerm c D hn lam (t.ownLayers D hn i) i).B) (Ω' := Ωb) hS hle hfine
    rw [e] at h1
    exact h1
  · intro fl hf𝔉 hfl p P Zs hZ 𝔄 hJ hroom ham hreg r h' hr hra hh
    have h1 := hd fl hf𝔉 hfl p n le_rfl P D.toSeqDom.Ω (fun l hl => congrArg C.toScales.toTorus (hD l (hl.trans hm))) 𝔄 hJ
      (hroom.mono D.toSeqDom.Ω_zero (fun l _ => D.toSeqDom.Ω_succ l) fun z hz => ⟨hz.1, by obtain ⟨q, hq, hz'⟩ := hz.2; exact hZ q hq ⟨hz', hz.1⟩⟩) (fun q hq => ham ⟨q, hq⟩) hreg r h'
      (IsRotation.of_layers hr hfine) (fun q hq y hy hyW => hra ⟨q, hq⟩ _ (Finset.mem_image_of_mem _ (Finset.mem_inter.2 ⟨hy, hyW⟩))) hh
    exact ⟨h1.1, hr⟩

end CoreTerm

end CoreLean.WilsonLoop

end
