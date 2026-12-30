module

public import CoreLean.WilsonLoop.Core.AssignedTermSum

/-!
# The reserve for a term with no outer parameters

Core, `cor:assigned-terms`(iii), `prop:r-local-terms`(iii). If the term is small
in linear size and a component is admitted, all of its short reading range fits
in that component's body. No second component can be admitted. This gives the
reserve without any counting of choices of inner cubes.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop.StepFrame

open Cubes CubeGrid Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {X B S : Finset (C.pi n ℓ.ord_le).Idx}

/-- Two coarse layers contain the `2 R` fine layers. -/
theorem assigned_body_layers (X : Finset (C.pi n ℓ.ord_le).Idx) :
    (C.pi n ℓ.ord_le).unionSites (enlargeIter (2 * C.R n) X) ⊆ ℓ.bodyDomain X 0 := by
  rw [two_mul, ← enlargeIter_enlargeIter]
  refine (assigned_componentNbhd (ℓ := ℓ) _).trans ?_
  refine Subset.trans ?_ componentNbhd_two_subset_bodyDomain
  unfold componentNbhd
  rw [show 2 = 1 + 1 by rfl, ← enlargeSites_enlargeSites]
  exact enlargeSites_mono _ _ (assigned_componentNbhd (ℓ := ℓ) X)

/-- A point within the distance of `lem:piece-domain`(ii) puts the short range
inside the body when the linear size is less than `R - 8`. -/
theorem assigned_short_range (hR : 180 ≤ C.R n) (hb : IsConn B)
    (hd : (C.pi n ℓ.ord_le).linSize B < (C.R n : ℝ) - 8)
    (hn : ∃ c ∈ X, ∃ y ∈ B, Near (C.R n / 4 + 17) c y) :
    (C.pi n ℓ.ord_le).unionSites (enlargeIter (C.R n / 8 + 6) B) ⊆ ℓ.bodyDomain X 0 := by
  obtain ⟨c, hc, y, hy, hcy⟩ := hn
  refine Subset.trans (unionSites_mono ?_) (assigned_body_layers X)
  intro z hz
  obtain ⟨b, hb', hbz⟩ := mem_enlargeIter.1 hz
  have hyb : Near (C.R n) y b := near_iff.2 fun μ ↦ by
    have hh := cd_le_linSize (g := C.pi n ℓ.ord_le) hb hy hb' μ
    exact_mod_cast (show (Blocks.cd (y μ - b μ) : ℝ) ≤ C.R n by linarith only [hh, hd])
  exact mem_enlargeIter.2 ⟨c, hc, ((hcy.trans hyb).trans hbz).mono (by omega)⟩

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {t : FormedTerm C G n}
  {ρ : t.1.label.RChoice} {P : OperationParams}
  {B S : Finset (C.pi n t.1.label.ord_le).Idx}

/-- For a zero triple there is no charge from the parameters. The lower bound
on the domain of the term follows from disjointness of the bodies and the short
range. It applies in particular with `S = ∅`. -/
theorem linSize_assigned_empty (hR : 180 ≤ C.R n)
    (h𝒳 : t.1.label.AreSmallOld P ρ.treated)
    (hg : PieceGeometry (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
      B S (C.R n))
    (hs : S ⊆ enlargeIter (C.R n / 8 + 6) B)
    (ha : AssignedAt ρ (.piece B S (fun _ ↦ ∅)))
    (ho : ∀ X, ¬(AssignedIndex.piece B S (fun _ ↦ ∅)).original
      (fun X : ρ.treated ↦ X.val) ⊆ assignedBodies ρ X) :
    (C.R n : ℝ) - 8 ≤ (C.pi n t.1.label.ord_le).linSize B := by
  by_contra! hd
  let g := C.pi n t.1.label.ord_le
  let F := fun X : ρ.treated ↦ X.val
  let D := pieceDomain F (B ∪ S) (fun _ ↦ ∅) 3
  have short (X : ρ.treated) (hX : (X.val ∩ D).Nonempty) :
      g.unionSites (enlargeIter (C.R n / 8 + 6) B) ⊆ t.1.label.bodyDomain X.val 0 := by
    apply assigned_short_range hR hg.isConn_term hd
    obtain ⟨c, hc, y, hy, hn⟩ := hg.exists_near_component le_rfl hX
    exact ⟨c, hc, y, hy.resolve_right (by simp), hn⟩
  obtain ⟨X, hx⟩ := ha (fun _ _ ↦ rfl)
  have hsub := short X hx
  have hunique (Z : ρ.treated) (hz : (Z.val ∩ D).Nonempty) : Z = X := by
    apply Subtype.ext
    by_contra hn
    obtain ⟨z, hz'⟩ := (unionSites_nonempty (g := g)).2
      (hg.isConn_term.nonempty.mono (subset_enlargeIter (C.R n / 8 + 6) B))
    exact disjoint_left.1 (h𝒳.disjoint_bodies Z.property X.property hn) (short Z hz hz') (hsub hz')
  have hinner : g.unionSites (enlargeIter 3 X.val) ⊆ t.1.label.bodyDomain X.val 0 :=
    (unionSites_mono (enlargeIter_mono_left (by omega : 3 ≤ 2 * C.R n) _)).trans
      (assigned_body_layers _)
  apply ho X
  intro c hc
  refine mem_inner.2 fun z hz ↦ ?_
  rw [mem_sites] at hz
  rcases mem_indexDomain.1 hc with h | ⟨_, _, h⟩ | ⟨Z, hm, hz'⟩
  · exact hsub (mem_unionSites.2 (hz.symm ▸ (union_subset (subset_enlargeIter _ _) hs h)))
  · exact (notMem_empty _ h).elim
  · obtain rfl := hunique Z hm
    exact hinner (mem_unionSites.2 (hz.symm ▸ hz'))

/-- For (K3) a set which meets a treated component but leaves its body has the
same reserve. -/
theorem linSize_assigned_pair (hR : 180 ≤ C.R n) (hb : IsConn B)
    (hm : ∃ X : ρ.treated, (X.val ∩ B).Nonempty)
    (ho : ∀ X : ρ.treated, ¬B ⊆ assignedBodies ρ X) :
    (C.R n : ℝ) - 8 ≤ (C.pi n t.1.label.ord_le).linSize B := by
  by_contra! hd
  obtain ⟨X, c, hc⟩ := hm
  obtain ⟨hx, hb'⟩ := mem_inter.1 hc
  have hs := assigned_short_range (ℓ := t.1.label) hR hb hd
    (X := X.val) ⟨c, hx, c, hb', near_refl _ _⟩
  apply ho X
  rw [← inner_unionSites B]
  exact inner_mono ((unionSites_mono (subset_enlargeIter _ _)).trans hs)

end CoreLean.WilsonLoop.StepFrame

end
