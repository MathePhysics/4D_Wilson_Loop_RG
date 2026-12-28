module

public import CoreLean.WilsonLoop.Core.TermActionCut
public import CoreLean.WilsonLoop.Core.BoundaryTermsLink
public import CoreLean.WilsonLoop.Core.BoundaryIdentity

@[expose] public section

/-!
# The properties of one term of a family of boundary terms

Core, `def:other-terms`(ii), (iii), with `def:label`. A step reads the boundary terms and the relic terms of the earlier scales one by one, each on the support of the label and on the
lattice of its sequence.

* `BoundaryFamily.HasShapeAt`: the properties of `def:other-terms` for the term of one domain `X`, with the set of its rotations and the anchors of the relic regions.
* `BoundaryFamily.HasShapeAt.mono`: fewer rotations.
* `BoundaryFamily.IsBoundaryShape.hasShapeAt_cut`: the term on the support of its label.
* `BoundaryFamily.onRotations`, `BoundaryFamily.HasShapeAt.onRotations`: the family at the rotations of a term for other layers.
* `BoundaryFamily.HasShapeAt.castGrid`, `BoundaryFamily.VariesBy.castGrid`: on a lattice whose size is written differently.
-/

open Set Filter

open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Cubes Blocks

variable {N n n' : ℕ} [NeZero n] [NeZero n'] {G : GaugeGroup N} {j : ℕ} {P : Type*}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero n] in
/-- The bound of the rotations on larger layers `Ω_i`, `i ≤ j`, outside smaller sets `Ω_{i+1}`. -/
theorem IsRotation.of_layers {Ω Ω' : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {Y : Finset (Site n)} {r : Site n → GLN} (h : IsRotation G Ω' ρ j Y r)
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → Ω i ⊆ Ω' i ∧ Ω' (i + 1) ⊆ Ω (i + 1)) : IsRotation G Ω ρ j Y r := fun x hx =>
  ⟨(h x hx).1, fun i h1 h2 h3 h4 => (h x hx).2 i h1 h2 (h3.imp_left fun h => (hΩ i h1 h2).1 h) fun h5 => h4 ((hΩ i h1 h2).2 h5)⟩

namespace BoundaryFamily

variable (G) in
/-- **A family at the rotations of a term** for the sets `Ω_i` of the layers and the radii `ρ`. -/
def onRotations {π : CubeGrid n} (B : BoundaryFamily N π j P) (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) : BoundaryFamily N π j P :=
  { B with domain := fun X F p => B.domain X F p ∩ {t | IsRotation G Ω ρ j (B.support X) t.2.1} }

/-- **The properties of the term of a domain `X`** (`def:other-terms`(ii), (iii)): it belongs to a family with the shape of boundary terms, with open domains, whose terms are functions of
the rotated fluctuation fields and of the rotation at the anchors `An`; the domain of the term is invariant under the gauge transformations which lead to a rotation of the set `ad`; and
the term reads the second entry at the interior bonds only. -/
structure HasShapeAt (G : GaugeGroup N) {π : CubeGrid n} (B : BoundaryFamily N π j P) (X : Finset π.Idx) (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (geo : BoundaryGeometry π)
    (S : ℕ → Set (Fin 4 × Site n)) (ad : Set (Site n → GLN)) (An : Finset (Site n)) : Prop where
  shape : ∃ (𝒟 : Set (Finset π.Idx)) (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (adm : Finset π.Idx → Set (Site n → GLN)) (anchors : Finset π.Idx → Finset (Site n)),
    B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm ∧ B.HasOpenDomains G 𝒟 Ω ρ geo S adm ∧ X ∈ 𝒟 ∧ B.ReadsRotatedFields G 𝒟 anchors ∧ anchors X = An ∧ adm X = ad
  inner : ∀ F p, ∀ q q' : PairOn N (B.support X), ∀ r h, q.U = q'.U → (∀ b, b.1 ∈ innerBondsIn (B.support X) → q.J b = q'.J b) →
    ((q, r, h) ∈ B.domain X F p ↔ (q', r, h) ∈ B.domain X F p) ∧ B X q F p r h = B X q' F p r h
  anchors_subset : An ⊆ B.support X

variable {π : CubeGrid n} {B : BoundaryFamily N π j P} {X : Finset π.Idx} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
  {S : ℕ → Set (Fin 4 × Site n)} {An : Finset (Site n)}

/-- The properties hold for a smaller set of rotations. -/
theorem HasShapeAt.mono {ad ad' : Set (Site n → GLN)} (h : B.HasShapeAt G X Ω ρ geo S ad An) (had : ad' ⊆ ad) : B.HasShapeAt G X Ω ρ geo S ad' An := by
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, hO, hX, hR, hA, rfl⟩ := h.shape
  refine ⟨⟨{X}, 𝔘, fun _ => ad', anchors, ?_, ?_, rfl, ?_, hA, rfl⟩, h.inner, h.anchors_subset⟩
  · have hD : ∀ Y ∈ ({X} : Set (Finset π.Idx)), Y ∈ 𝒟 := fun Y hY => (Set.mem_singleton_iff.1 hY) ▸ hX
    exact ⟨hB.width_eq, hB.range_le, hB.radii_valid, fun Y hY => hB.support_eq Y (hD Y hY), fun Y hY => hB.domain_subset Y (hD Y hY), fun Y hY => hB.domain_admissible Y (hD Y hY),
      fun Y hY F p t ht u hu hur => hB.gauge_mem Y (hD Y hY) F p t ht u hu (by obtain rfl := Set.mem_singleton_iff.1 hY; exact had hur),
      fun Y hY => hB.holomorphicAlong Y (hD Y hY), fun Y hY => hB.gauge_invariant Y (hD Y hY), fun Y hY => hB.rotation_local Y (hD Y hY),
      fun Y hY => hB.boundary_local Y (hD Y hY), fun Y hY => hB.boundary_reach Y (hD Y hY), fun Y hY => hB.scale_local Y (hD Y hY)⟩
  · intro Y hY F p t ht hc
    obtain rfl := Set.mem_singleton_iff.1 hY
    exact (hO Y hX F p t ht hc).mono fun a ha t' ht' hc' hC => ha t' ht' hc' ⟨had hC.1, hC.2⟩
  · intro Y hY
    obtain rfl := Set.mem_singleton_iff.1 hY
    exact hR Y hX

/-- **A term at the rotations for other layers**: the sets `Ω'_i` of the layers `i ≤ j` are larger, and the sets `Ω'_{i+1}` which end a layer are smaller. -/
theorem HasShapeAt.onRotations {ad : Set (Site n → GLN)} (h : B.HasShapeAt G X Ω ρ geo S ad An) (hle : G.carrier ≤ G.complexified) {Ω' : ℕ → Finset (Site n)}
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → Ω i ⊆ Ω' i ∧ Ω' (i + 1) ⊆ Ω (i + 1)) : (B.onRotations G Ω' ρ).HasShapeAt G X Ω' ρ geo S ad An := by
  obtain ⟨𝒟, 𝔘, adm, anchors, hB, hO, hX, hR, hA, had⟩ := h.shape
  refine ⟨⟨𝒟, 𝔘, adm, anchors, ?_, ?_, hX, ?_, hA, had⟩, fun F p q q' r h' hU hJ => ⟨and_congr_left' (h.inner F p q q' r h' hU hJ).1, (h.inner F p q q' r h' hU hJ).2⟩, h.anchors_subset⟩
  · refine ⟨hB.width_eq, hB.range_le, hB.radii_valid, hB.support_eq, fun Y hY F p t ht => hB.domain_subset Y hY F p t ht.1,
      fun Y hY F p t ht => ⟨ht.2, (hB.domain_admissible Y hY F p t ht.1).2⟩, fun Y hY F p t ht u hu hur => ⟨hB.gauge_mem Y hY F p t ht.1 u hu hur, ht.2.gauge hle hu⟩, ?_,
      fun Y hY F p t ht hr u hu hur => hB.gauge_invariant Y hY F p t ht.1 hr u hu hur.1, fun Y hY F p q h' r r' hr => ?_, fun Y hY F p q r h' h'' hh => ?_,
      fun Y hY F p q r h' h'' h1 h2 => hB.boundary_reach Y hY F p q r h' h'' h1.1 h2.1, fun Y hY F F' hF p => ?_⟩
    · exact fun Y hY F p => (hB.holomorphicAlong Y hY F p).mono fun t ht => ⟨ht.1.1, ht.2⟩
    · obtain ⟨k1, k2⟩ := hB.rotation_local Y hY F p q h' r r' hr
      have k3 : ∀ {r r' : Site n → GLN}, (∀ x ∈ B.support Y, r x = r' x) → IsRotation G Ω' ρ j (B.support Y) r → IsRotation G Ω' ρ j (B.support Y) r' := fun hr h x hx => by
        rw [← hr x hx]
        exact h x hx
      exact ⟨and_congr k1 ⟨k3 hr, k3 fun x hx => (hr x hx).symm⟩, k2⟩
    · obtain ⟨k1, k2⟩ := hB.boundary_local Y hY F p q r h' h'' hh
      exact ⟨and_congr_left' k1, k2⟩
    · obtain ⟨k1, k2⟩ := hB.scale_local Y hY F F' hF p
      exact ⟨Set.ext fun t => and_congr_left' (Set.ext_iff.1 k1 t), k2⟩
  · intro Y hY F p t ht hc
    exact (hO Y hY F p t ht.1 hc).mono fun a ha t' ht' hc' hC => ⟨ha t' ht' hc' ⟨hC.1, hC.2.1.of_layers hΩ, hC.2.2⟩, hC.2.1⟩
  · exact fun Y hY F p q r s h' hs h1 h2 hF ha => hR Y hY F p q r s h' hs h1.1 h2.1 hF ha

/-- The variation of a term at fewer rotations. -/
theorem VariesBy.onRotations {𝒜 : Set (PolydiscFamily (PairOn N (B.support X) × (Site n → GLN) × (Fin j → Form1 N n)))} {b : ℝ} (h : B.VariesBy X 𝒜 b)
    (Ω' : ℕ → Finset (Site n)) (ρ' : BoundaryRadii) : (B.onRotations G Ω' ρ').VariesBy X 𝒜 b := fun F p φ hφ hol hm => h F p φ hφ hol fun _ hz => (hm hz).1

/-- **A term on the support `W` of its label.** -/
theorem IsBoundaryShape.hasShapeAt_cut {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {adm : Finset π.Idx → Set (Site n → GLN)}
    {anchors : Finset π.Idx → Finset (Site n)} {W : Finset (Site n)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo S adm) (hO : B.HasOpenDomains G 𝒟 Ω ρ geo S adm) (hX : X ∈ 𝒟)
    (hF : B.ReadsRotatedFields G 𝒟 anchors) (hA : anchors X ⊆ B.support X) (hR : B.ReadsOn 𝒟 W)
    (hS : ∀ i, 1 ≤ i → i ≤ j → ∀ b ∈ S i, b.2 ∈ W ∧ b.2 + geo.bondLength i • unit n b.1 ∈ W) :
    (B.cut W).HasShapeAt G X Ω ρ (geo.cut W) S (cutRot W ⁻¹' adm X) (anchors X ∩ W) :=
  ⟨⟨𝒟, _, _, _, hB.cut hR hS, hO.cut hB.radii_valid hS, hX, hF.cut, rfl, rfl⟩, fun F p q q' r h hU hJ => hR.inner_cut hX F p q q' r h hU hJ, Finset.inter_subset_inter_right hA⟩

/-- **A term on a lattice whose size is written differently.** -/
theorem HasShapeAt.castGrid {ad : Set (Site n → GLN)} (h : B.HasShapeAt G X Ω ρ geo S ad An) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx} (hX : SameCubes e π' X X')
    {Ω' : ℕ → Finset (Site n')} (hΩ : ∀ i x, x.cast e ∈ Ω' i ↔ x ∈ Ω i) {S' : ℕ → Set (Fin 4 × Site n')} (hS : ∀ i μ x, (μ, x.cast e) ∈ S' i ↔ (μ, x) ∈ S i)
    {ad' : Set (Site n' → GLN)} (had : ∀ r, r ∈ ad' ↔ (fun x : Site n => r (x.cast e)) ∈ ad) {An' : Finset (Site n')} (hAn : ∀ x, x.cast e ∈ An' ↔ x ∈ An) :
    (B.castGrid e π' hs).HasShapeAt G X' Ω' ρ (geo.castGrid e π' hs) S' ad' An' := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  obtain rfl : Ω' = Ω := funext fun i => Finset.ext fun x => hΩ i x
  obtain rfl : S' = S := funext fun i => Set.ext fun b => hS i b.1 b.2
  obtain rfl : ad' = ad := Set.ext fun r => had r
  obtain rfl : An' = An := Finset.ext fun x => hAn x
  exact h

/-- **The variation of a term** on a lattice whose size is written differently, along the families whose pull-back is in the class. -/
theorem VariesBy.castGrid {𝒜 : Set (PolydiscFamily (PairOn N (B.support X) × (Site n → GLN) × (Fin j → Form1 N n)))} {b : ℝ} (h : B.VariesBy X 𝒜 b) (e : n = n') (π' : CubeGrid n')
    (hs : π'.side = π.side) {X' : Finset π'.Idx} (hX : SameCubes e π' X X') :
    (B.castGrid e π' hs).VariesBy X' {φ | φ.map (pullArgs e fun x hx => (B.castGrid_support e π' hs hX x).2 hx) ∈ 𝒜} b := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  exact h

/-- The bound of a term on a lattice whose size is written differently. -/
theorem castGrid_norm_le {b : ℝ} (h : ∀ F p, ∀ t ∈ B.domain X F p, ‖B X t.1 F p t.2.1 t.2.2‖ ≤ b) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {X' : Finset π'.Idx}
    (hX : SameCubes e π' X X') : ∀ F p, ∀ t ∈ (B.castGrid e π' hs).domain X' F p, ‖B.castGrid e π' hs X' t.1 F p t.2.1 t.2.2‖ ≤ b := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl := hX.eq
  exact h

omit [NeZero n] in
/-- The sets of bonds of the boundary fields on a lattice whose size is written differently. -/
theorem castGrid_boundaryBondsIn (geo : BoundaryGeometry π) (e : n = n') (π' : CubeGrid n') (hs : π'.side = π.side) {S' : ℕ → Set (Fin 4 × Site n')}
    (hS : ∀ i μ x, (μ, x.cast e) ∈ S' i ↔ (μ, x) ∈ S i) {Y : Finset (Site n)} {Y' : Finset (Site n')} (hY : ∀ x, x.cast e ∈ Y' ↔ x ∈ Y) (i : ℕ) (μ : Fin 4) (x : Site n) :
    (μ, x.cast e) ∈ (geo.castGrid e π' hs).boundaryBondsIn S' Y' i ↔ (μ, x) ∈ geo.boundaryBondsIn S Y i := by
  subst e
  obtain rfl := CubeGrid.eq_of_side hs
  obtain rfl : S' = S := funext fun i => Set.ext fun b => hS i b.1 b.2
  obtain rfl : Y' = Y := Finset.ext fun x => hY x
  exact Iff.rfl

end BoundaryFamily

section Seq

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {B : BoundaryFamily N π j P} {X : Finset π.Idx} {Ω : ℕ → Finset (Site (SequenceAverages.N0 S))} {ρ : BoundaryRadii}
  {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}

/-- The term reads the second entry at the interior bonds of its support, in the notation of a sequence. -/
theorem BoundaryFamily.HasShapeAt.interiorLocal {ad : Set (Site (SequenceAverages.N0 S) → GLN)} (h : B.HasShapeAt G X Ω ρ geo Sb ad An) : B.InteriorLocal X := fun F p q q' r h' hU hJ =>
  h.inner F p q q' r h' hU fun b hb => hJ b (isInteriorBond_of_mem hb)

end Seq

end CoreLean.WilsonLoop

end
