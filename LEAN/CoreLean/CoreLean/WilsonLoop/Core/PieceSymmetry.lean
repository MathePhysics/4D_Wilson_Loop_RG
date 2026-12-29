module

public import CoreLean.WilsonLoop.Core.LatticeTransport
public import CoreLean.WilsonLoop.Core.PieceLinking
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsInIso

/-!
# The linkings of a piece under the symmetries of the torus — `lem:piece-domain`(iv)

An isometry of the torus which preserves the grid of `π_n` acts on the cubes of the grid as a
symmetry of their lattice (`LatticeSymm`).  If it carries the components, their inner sets, the set
of the term, the extra part and the parameters of one piece to those of another, it carries the
minimising choices and the linkings of the first to those of the second (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:piece-domain`(iv)): all these are defined by the
grid and the sets alone.

## Main statements

* `LatticeSymm.wallIso`: a symmetry as an automorphism of the graph of the walls.
* `Cubes.pieceDomain_image_site`, `Cubes.indexDomain_image_site`: the domains of a piece are
  carried along.
* `Cubes.isMinimalJoin_image_site_iff`: the minimising choices are carried along.
* `Cubes.image_mem_pieceLinkings_iff`: the linkings are carried along.

## References

* Core, `lem:piece-domain`(iv).
-/

@[expose] public section

open Finset

namespace CoreLean.ParamExp

/-- The number `m°` is carried along by an isomorphism of the graph. -/
theorem joinNumber_image {V V' : Type*} [DecidableEq V] [DecidableEq V'] {Γ : SimpleGraph V}
    {Γ' : SimpleGraph V'} (e : Γ ≃g Γ') (A N σ : Finset V) :
    joinNumber Γ' (A.image e) (N.image e) (σ.image e) = joinNumber Γ A N σ := by
  have hsub : ∀ {B D : Finset V}, B.image e ⊆ D.image e ↔ B ⊆ D :=
    image_subset_image_iff e.injective
  rw [joinNumber, joinNumber]
  congr 1
  ext n
  constructor
  · rintro ⟨T, hT, hσ, rfl⟩
    obtain ⟨T, -, rfl⟩ := subset_image_iff.1 hT
    rw [← image_union, SimpleGraph.touchingPart_image, hsub] at hσ
    exact ⟨T, hsub.1 hT, hσ, (card_image_of_injective _ e.injective).symm⟩
  · rintro ⟨T, hT, hσ, rfl⟩
    refine ⟨T.image e, hsub.2 hT, ?_, card_image_of_injective _ e.injective⟩
    rwa [← image_union, SimpleGraph.touchingPart_image, hsub]

end CoreLean.ParamExp

namespace CoreLean.WilsonLoop

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- A symmetry carries cubes with a common wall to cubes with a common wall. -/
theorem LatticeSymm.wallGraph_adj_site (h : LatticeSymm m) {a b : Fin 4 → ZMod m}
    (hab : (wallGraph (ZMod m)).Adj a b) : (wallGraph (ZMod m)).Adj (h.site a) (h.site b) := by
  obtain ⟨hne, ⟨μ, t⟩, rfl⟩ := hab
  refine ⟨h.siteEquiv.injective.ne hne, ?_⟩
  -- the sign of the axis `μ` decides which neighbour the image is
  have hadd := h.site_add_unit a μ
  have hsub := h.site_sub_unit a μ
  rw [LatticeSymm.eps] at hadd hsub
  cases hs : h.sign μ <;> cases t <;>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add] at hadd hsub
  · exact ⟨⟨h.perm μ, true⟩, by simpa [wallNbr, unit] using hsub⟩
  · exact ⟨⟨h.perm μ, false⟩, by simpa [wallNbr, unit, sub_eq_add_neg] using hadd⟩
  · exact ⟨⟨h.perm μ, false⟩, by simpa [wallNbr, unit] using hsub⟩
  · exact ⟨⟨h.perm μ, true⟩, by simpa [wallNbr, unit] using hadd⟩

/-- **A symmetry of the lattice of the cubes as an automorphism of the graph of the walls.** -/
def LatticeSymm.wallIso (h : LatticeSymm m) : wallGraph (ZMod m) ≃g wallGraph (ZMod m) where
  toEquiv := h.siteEquiv
  map_rel_iff' {a b} := by
    refine ⟨fun hab ↦ ?_, h.wallGraph_adj_site⟩
    simpa [LatticeSymm.site_inv] using h⁻¹.wallGraph_adj_site hab

namespace Cubes

variable (h : LatticeSymm m) {κ : Type*} [Fintype κ] {X J A : κ → Finset (Fin 4 → ZMod m)}
  {B D P₀ S : Finset (Fin 4 → ZMod m)} {σ T : ℕ → Finset (Fin 4 → ZMod m)} {i r R : ℕ}

omit [NeZero m] in
theorem meetingUnion_image_site :
    meetingUnion (fun k ↦ (X k).image h.site) (fun k ↦ (A k).image h.site) (B.image h.site) =
      (meetingUnion X A B).image h.site := by
  have hinj : Function.Injective h.site := h.siteEquiv.injective
  ext c
  obtain ⟨c, rfl⟩ := h.siteEquiv.surjective c
  simp only [LatticeSymm.siteEquiv_apply, LatticeSymm.site_mem_image_site, mem_meetingUnion,
    ← image_inter _ _ hinj, image_nonempty]

/-- The domains of a piece are carried along by a symmetry. -/
theorem pieceDomain_image_site :
    pieceDomain (fun k ↦ (X k).image h.site) (D.image h.site) (fun i ↦ (σ i).image h.site) i =
      (pieceDomain X D σ i).image h.site := by
  induction i with
  | zero =>
    simp only [pieceDomain_zero, pieceBase, enlarge_image_site, image_union,
      meetingUnion_image_site]
  | succ i ih =>
    simp only [pieceDomain_succ, ih, ← image_union, enlarge_image_site, enlargeIter_image_site,
      meetingUnion_image_site h (X := fun k ↦ enlargeIter 3 (X k))
        (A := fun k ↦ enlarge (enlargeIter 3 (X k)))]

/-- The index domain of a piece is carried along by a symmetry. -/
theorem indexDomain_image_site :
    indexDomain (fun k ↦ (X k).image h.site) (D.image h.site) (fun i ↦ (σ i).image h.site) r =
      (indexDomain X D σ r).image h.site := by
  simp only [indexDomain, pieceDomain_image_site, enlargeIter_image_site, image_union,
    meetingUnion_image_site h (A := fun k ↦ enlargeIter 3 (X k)), biUnion_image]

theorem innerCubes_image_site :
    innerCubes (fun k ↦ (X k).image h.site) = (innerCubes X).image h.site := by
  simp only [innerCubes, enlargeIter_image_site, biUnion_image]

theorem besideSources_image_site :
    besideSources (fun k ↦ (J k).image h.site) = (besideSources J).image h.site := by
  ext c
  obtain ⟨c, rfl⟩ := h.siteEquiv.surjective c
  have hinj : ∀ d, h.site c = h.site d ↔ c = d := fun d ↦ h.siteEquiv.injective.eq_iff
  have hadj : ∀ d, (wallGraph (ZMod m)).Adj (h.site c) (h.site d) ↔
      (wallGraph (ZMod m)).Adj c d := fun d ↦ h.wallIso.map_rel_iff
  simp only [LatticeSymm.siteEquiv_apply, LatticeSymm.site_mem_image_site, mem_besideSources,
    exists_mem_image, hinj, hadj]

omit [NeZero m] in
theorem components_image_site :
    components (B.image h.site) = (components B).image (Finset.image h.site) := by
  rw [components_eq_parts_componentsIn, components_eq_parts_componentsIn]
  exact SimpleGraph.parts_componentsIn_image h.wallIso

omit [NeZero m] in
theorem touchingPart_image_site :
    (wallGraph (ZMod m)).touchingPart (B.image h.site) (D.image h.site) =
      ((wallGraph (ZMod m)).touchingPart B D).image h.site :=
  SimpleGraph.touchingPart_image h.wallIso

omit [NeZero m] in
theorem joinNumber_image_site {N : Finset (Fin 4 → ZMod m)} :
    ParamExp.joinNumber (wallGraph (ZMod m)) (D.image h.site) (N.image h.site) (B.image h.site) =
      ParamExp.joinNumber (wallGraph (ZMod m)) D N B :=
  ParamExp.joinNumber_image h.wallIso D N B

/-- **The minimising choices are carried along by a symmetry** (Core, `lem:piece-domain`(iv)). -/
theorem isMinimalJoin_image_site_iff {σ T : Finset (Fin 4 → ZMod m)} :
    IsMinimalJoin (fun k ↦ (X k).image h.site) (fun k ↦ (J k).image h.site) (σ.image h.site)
      (T.image h.site) ↔ IsMinimalJoin X J σ T := by
  have hinj : Function.Injective h.site := h.siteEquiv.injective
  have hcard : #(T.image h.site) = #T := card_image_of_injective _ hinj
  constructor <;> intro hT <;> refine ⟨?_, ?_, ?_⟩
  · simpa only [innerCubes_image_site, image_subset_image_iff hinj] using hT.subset
  · simpa only [← image_union, besideSources_image_site, touchingPart_image_site,
      image_subset_image_iff hinj] using hT.joins
  · simpa only [hcard, besideSources_image_site, innerCubes_image_site, joinNumber_image_site]
      using hT.card_eq
  · simpa only [innerCubes_image_site, image_subset_image_iff hinj] using hT.subset
  · simpa only [← image_union, besideSources_image_site, touchingPart_image_site,
      image_subset_image_iff hinj] using hT.joins
  · simpa only [hcard, besideSources_image_site, innerCubes_image_site, joinNumber_image_site]
      using hT.card_eq

omit [NeZero m] in
/-- The set `𝒩` of a piece is carried along by a symmetry. -/
theorem pieceMembers_image_site :
    pieceMembers (P₀.image h.site) (fun i ↦ (σ i).image h.site) (fun i ↦ (T i).image h.site) r =
      (pieceMembers P₀ σ T r).image (Finset.image h.site) := by
  simp only [pieceMembers, ← image_union, components_image_site, image_insert, biUnion_image]

/-- **The linkings are carried along by a symmetry** (Core, `lem:piece-domain`(iv)). -/
theorem image_mem_pieceLinkings_iff {Λ : Finset (Finset (Fin 4 → ZMod m))} :
    Λ.image (Finset.image h.site) ∈ pieceLinkings (fun k ↦ (X k).image h.site) (P₀.image h.site)
        (S.image h.site) (fun i ↦ (σ i).image h.site) (fun i ↦ (T i).image h.site) r R ↔
      Λ ∈ pieceLinkings X P₀ S σ T r R := by
  rw [pieceLinkings, pieceLinkings, ← image_union, indexDomain_image_site, enlargeIter_image_site,
    pieceMembers_image_site]
  have key := SimpleGraph.map_mem_linkings_iff h.wallIso
    (W := enlargeIter 3 (indexDomain X (P₀ ∪ S) σ r)) (n := 416 * R + 120)
    (𝒩 := pieceMembers P₀ σ T r) (Λ := Λ)
  have hmap : ∀ B : Finset (Fin 4 → ZMod m), B.map h.wallIso.toEmbedding.toEmbedding =
      B.image h.site := fun B ↦ map_eq_image _ _
  have hfun : ((mapEmbedding h.wallIso.toEmbedding.toEmbedding).toEmbedding :
      Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)) = Finset.image h.site := funext hmap
  rw [hmap, map_eq_image, map_eq_image, hfun] at key
  exact key

end Cubes

end CoreLean.WilsonLoop
