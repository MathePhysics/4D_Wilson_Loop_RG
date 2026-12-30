module

public import CoreLean.WilsonLoop.Core.PieceSymmetry

/-!
# The shares of a piece

Core, `cor:assigned-terms`(i), (iv), `def:left-behind`, `def:wilson-part`.
The three choices of inner sets are made together. Only then is the average over
linkings taken. The number of linkings may depend on the choice of inner sets.
-/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop.Cubes

section Mean

variable {ι α β : Type*} {I : Finset ι} {D : Finset α} {f : ι → α → ℝ}

/-- Equal division of a share at one stage of the assignment. -/
def assignedMean (I : Finset ι) (f : ι → α → ℝ) (Y : α) : ℝ :=
  (∑ i ∈ I, f i Y) / #I

theorem assignedMean_nonneg (h : ∀ i ∈ I, ∀ Y, 0 ≤ f i Y) (Y : α) :
    0 ≤ assignedMean I f Y :=
  div_nonneg (sum_nonneg fun i hi ↦ h i hi Y) (Nat.cast_nonneg _)

theorem exists_of_assignedMean_ne_zero {Y : α} (h : assignedMean I f Y ≠ 0) :
    ∃ i ∈ I, f i Y ≠ 0 := by
  by_contra! he
  exact h (by rw [assignedMean, sum_eq_zero he, zero_div])

theorem sum_assignedMean (hne : I.Nonempty) (h : ∀ i ∈ I, ∑ Y ∈ D, f i Y = 1) :
    ∑ Y ∈ D, assignedMean I f Y = 1 := by
  have hp : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
  rw [show assignedMean I f = fun Y ↦ (∑ i ∈ I, f i Y) / #I from rfl,
    ← sum_div, sum_comm, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one, div_self hp.ne']

theorem assignedMean_equiv {I' : Finset β} {f' : β → α → ℝ} {Y Y' : α}
    (e : ι ≃ β) (h : ∀ i, i ∈ I ↔ e i ∈ I') (he : ∀ i ∈ I, f i Y = f' (e i) Y') :
    assignedMean I f Y = assignedMean I' f' Y' := by
  rw [assignedMean, assignedMean, sum_equiv e h (g := fun i ↦ f' i Y') he, card_equiv e h]

end Mean

variable {m : ℕ} [NeZero m]


/-- The undivided share of the subtraction at the pair, (K1) or (K3).
The function to which it is applied has value `-T`. -/
def assignedPair (P Y : (Finset (Fin 4 → ZMod m))) : ℝ := if P = Y then 1 else 0

omit [NeZero m] in
theorem sum_assignedPair {P : (Finset (Fin 4 → ZMod m))} {D : Finset (Finset (Fin 4 → ZMod m))} (hP : P ∈ D) :
    ∑ Y ∈ D, assignedPair P Y = 1 := by simp [assignedPair, hP]

/-- Extend the triple of inner sets by the empty set beyond the three expansions. -/
def assignedTriple (T : Fin 3 → (Finset (Fin 4 → ZMod m))) (i : ℕ) : (Finset (Fin 4 → ZMod m)) := if h : i < 3 then T ⟨i, h⟩ else ∅

/-- The minimising choices for the three expansions, with inner cubes `N` and target
`A = besideSources J`. In a body expansion the distinguished inner set is the body. -/
def assignedJoins (N A : (Finset (Fin 4 → ZMod m))) (σ : ℕ → (Finset (Fin 4 → ZMod m))) : Finset (Fin 3 → (Finset (Fin 4 → ZMod m))) :=
  univ.filter fun T ↦ ∀ i : Fin 3, T i ⊆ N ∧
    σ i ⊆ (wallGraph (ZMod m)).touchingPart (σ i ∪ T i) A ∧
    #(T i) = ParamExp.joinNumber (wallGraph (ZMod m)) A N (σ i)

/-- Share on `Y` of a piece with set `P`, index domain `D` and outer sets `σ`.
For a body expansion `P` consists of the marked cube. -/
def assignedPiece (N A P D : (Finset (Fin 4 → ZMod m))) (σ : ℕ → (Finset (Fin 4 → ZMod m))) (R : ℕ) : (Finset (Fin 4 → ZMod m)) → ℝ :=
  assignedMean (assignedJoins N A σ) fun T ↦
    let M := pieceMembers P σ (assignedTriple T) 3
    assignedMean ((wallGraph (ZMod m)).linkings (enlargeIter 3 D) (416 * R + 120) M)
      fun Λ ↦ assignedPair (SimpleGraph.linkedUnion M Λ)

/-- The first division of a body expansion is among all marks in the component `X`. -/
def assignedBody (N A X D : (Finset (Fin 4 → ZMod m))) (σ : ℕ → (Finset (Fin 4 → ZMod m))) (R : ℕ) : (Finset (Fin 4 → ZMod m)) → ℝ :=
  assignedMean X fun x ↦ assignedPiece N A {x} D σ R

variable {N A P D Y : (Finset (Fin 4 → ZMod m))} {σ : ℕ → (Finset (Fin 4 → ZMod m))} {R : ℕ}

theorem assignedPiece_nonneg (Y : (Finset (Fin 4 → ZMod m))) : 0 ≤ assignedPiece N A P D σ R Y := by
  refine assignedMean_nonneg (fun _ _ ↦ ?_) Y
  refine assignedMean_nonneg fun _ _ _ ↦ ?_
  unfold assignedPair
  split <;> norm_num

theorem exists_of_assignedPiece_ne_zero (h : assignedPiece N A P D σ R Y ≠ 0) :
    ∃ T ∈ assignedJoins N A σ,
      ∃ Λ ∈ (wallGraph (ZMod m)).linkings (enlargeIter 3 D) (416 * R + 120)
        (pieceMembers P σ (assignedTriple T) 3),
        SimpleGraph.linkedUnion (pieceMembers P σ (assignedTriple T) 3) Λ = Y := by
  obtain ⟨T, hT, h'⟩ := exists_of_assignedMean_ne_zero h
  obtain ⟨Λ, hΛ, he⟩ := exists_of_assignedMean_ne_zero h'
  exact ⟨T, hT, Λ, hΛ, by simpa [assignedPair] using he⟩

/-- The mass of all shares is one, also for a marked piece. -/
theorem sum_assignedPiece {𝒟 : Finset (Finset (Fin 4 → ZMod m))} (hne : (assignedJoins N A σ).Nonempty)
    (hl : ∀ T ∈ assignedJoins N A σ, let M := pieceMembers P σ (assignedTriple T) 3
      let L := (wallGraph (ZMod m)).linkings (enlargeIter 3 D) (416 * R + 120) M
      L.Nonempty ∧ ∀ Λ ∈ L, SimpleGraph.linkedUnion M Λ ∈ 𝒟) :
    ∑ Y ∈ 𝒟, assignedPiece N A P D σ R Y = 1 :=
  sum_assignedMean hne fun T hT ↦ sum_assignedMean (hl T hT).1 fun Λ hΛ ↦
    sum_assignedPair ((hl T hT).2 Λ hΛ)

variable {κ : Type*} [Fintype κ] {X J : κ → (Finset (Fin 4 → ZMod m))} {S : (Finset (Fin 4 → ZMod m))}

theorem mem_assignedJoins {T : Fin 3 → (Finset (Fin 4 → ZMod m))} :
    T ∈ assignedJoins (innerCubes X) (besideSources J) σ ↔
      ∀ i < 3, IsMinimalJoin X J (σ i) (assignedTriple T i) := by
  rw [assignedJoins, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro h i hi
    rw [assignedTriple, dite_eq_left hi]
    exact ⟨(h ⟨i, hi⟩).1, (h ⟨i, hi⟩).2.1, (h ⟨i, hi⟩).2.2⟩
  · intro h i
    have hi := h i i.isLt
    rw [assignedTriple, dite_eq_left i.isLt] at hi
    exact ⟨hi.subset, hi.joins, hi.card_eq⟩

/-- The coefficient of a piece of an ordinary term, including an action or relic term. -/
def assignedShare (X J : κ → (Finset (Fin 4 → ZMod m))) (P S : (Finset (Fin 4 → ZMod m))) (σ : ℕ → (Finset (Fin 4 → ZMod m))) (R : ℕ) : (Finset (Fin 4 → ZMod m)) → ℝ :=
  assignedPiece (innerCubes X) (besideSources J) P (indexDomain X (P ∪ S) σ 3) σ R

/-- **The shares add up to one** (Core, `cor:assigned-terms`(i)). -/
theorem PieceGeometry.sum_assignedShare (h : PieceGeometry X J P S R)
    (hc : ((nearGraph m 3).induce (indexDomain X (P ∪ S) σ 3 : Set (Fin 4 → ZMod m))).Connected)
    (ht : ∃ T : ℕ → (Finset (Fin 4 → ZMod m)), ∀ i < 3, IsMinimalJoin X J (σ i) (T i)) :
    ∑ Y ∈ domains m, assignedShare X J P S σ R Y = 1 := by
  apply sum_assignedPiece
  · obtain ⟨T, hT⟩ := ht
    exact ⟨fun i ↦ T i, mem_assignedJoins.2 fun i hi ↦ by
      rw [assignedTriple, dite_eq_left hi]
      exact hT i hi⟩
  · intro T hT
    have hm := mem_assignedJoins.1 hT
    exact ⟨(h.pieceLinkings_nonempty_and_card_le hm hc).1,
      fun Λ hΛ ↦ mem_domains.2 (h.linkedUnion_spec hm hΛ).1⟩

theorem exists_of_assignedShare_ne_zero (hy : assignedShare X J P S σ R Y ≠ 0) :
    ∃ T : ℕ → (Finset (Fin 4 → ZMod m)), (∀ i < 3, IsMinimalJoin X J (σ i) (T i)) ∧
      ∃ Λ ∈ pieceLinkings X P S σ T 3 R, SimpleGraph.linkedUnion (pieceMembers P σ T 3) Λ = Y := by
  obtain ⟨T, ht, Λ, hl, he⟩ := exists_of_assignedPiece_ne_zero hy
  exact ⟨assignedTriple T, mem_assignedJoins.1 ht, Λ, hl, he⟩

section Symmetry

variable (h : LatticeSymm m)

omit [NeZero m] in
theorem assignedPair_image_site :
    assignedPair (P.image h.site) (Y.image h.site) = assignedPair P Y := by
  have hinj : Function.Injective h.site := h.siteEquiv.injective
  simp only [assignedPair, image_inj hinj]

/-- The two divisions are preserved separately, including for the modified inner sets
in a body expansion (Core, `cor:assigned-terms`(iv)). -/
theorem assignedPiece_image_site :
    assignedPiece (N.image h.site) (A.image h.site) (P.image h.site) (D.image h.site)
      (fun i ↦ (σ i).image h.site) R (Y.image h.site) = assignedPiece N A P D σ R Y := by
  have hinj : Function.Injective h.site := h.siteEquiv.injective
  let e := h.siteEquiv.finsetCongr
  have he : ∀ B, e B = B.image h.site := fun B ↦ map_eq_image _ _
  let E := Equiv.arrowCongr (Equiv.refl (Fin 3)) e
  have he' (T : Fin 3 → Finset (Fin 4 → ZMod m)) (i : Fin 3) :
      E T i = (T i).image h.site := he _
  symm
  refine assignedMean_equiv E (fun T ↦ ?_) fun T _ ↦ ?_
  · simp only [assignedJoins, mem_filter, mem_univ, true_and, he', ← image_union,
      touchingPart_image_site, image_subset_image_iff hinj, card_image_of_injective _ hinj,
      joinNumber_image_site]
  have het : assignedTriple (E T) = fun i ↦ (assignedTriple T i).image h.site := by
    funext i
    unfold assignedTriple
    split <;> simp only [he', image_empty]
  rw [het, pieceMembers_image_site, enlargeIter_image_site]
  let M := pieceMembers P σ (assignedTriple T) 3
  have he₂ : ∀ B, e.finsetCongr B = B.image (Finset.image h.site) := fun B ↦ by
    rw [Equiv.finsetCongr_apply, map_eq_image]
    exact congrArg (fun f ↦ B.image f) (funext he)
  refine assignedMean_equiv e.finsetCongr (fun Λ ↦ ?_) fun Λ _ ↦ ?_
  · rw [← he₂, ← he]
    exact (SimpleGraph.map_mem_linkings_iff h.wallIso (𝒩 := M) (Λ := Λ)
      (W := enlargeIter 3 D) (n := 416 * R + 120)).symm
  · rw [← he₂]
    have hu : SimpleGraph.linkedUnion (e.finsetCongr M) (e.finsetCongr Λ) =
        e (SimpleGraph.linkedUnion M Λ) := SimpleGraph.linkedUnion_map h.wallIso
    rw [hu, he, assignedPair_image_site]

theorem assignedBody_image_site :
    assignedBody (N.image h.site) (A.image h.site) (P.image h.site) (D.image h.site)
      (fun i ↦ (σ i).image h.site) R (Y.image h.site) = assignedBody N A P D σ R Y := by
  symm
  refine assignedMean_equiv h.siteEquiv (fun i ↦ ?_) fun i _ ↦ ?_
  · constructor
    · exact fun hi ↦ mem_image_of_mem h.site hi
    · intro hi
      obtain ⟨a, ha, he⟩ := mem_image.1 hi
      exact h.siteEquiv.injective he ▸ ha
  · simpa only [image_singleton, show h.siteEquiv i = h.site i from rfl] using
      (assignedPiece_image_site (P := {i}) (N := N) (A := A) (D := D) (R := R)
        (σ := σ) (Y := Y) h).symm

theorem assignedShare_image_site :
    assignedShare (fun k ↦ (X k).image h.site) (fun k ↦ (J k).image h.site)
      (P.image h.site) (S.image h.site) (fun i ↦ (σ i).image h.site) R (Y.image h.site) =
      assignedShare X J P S σ R Y := by
  rw [assignedShare, innerCubes_image_site, besideSources_image_site, ← image_union,
    indexDomain_image_site, assignedPiece_image_site]
  rfl

end Symmetry

end CoreLean.WilsonLoop.Cubes

end
