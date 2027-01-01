module

public import CoreLean.WilsonLoop.Core.FamilyInsertions
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Sum

/-!
# Contraction along the intervals of a family of arcs

A family `𝓕` of arcs *tiles* a family `𝓘` of disjoint arcs, the intervals, if its arcs are
disjoint, have the same places, and no interval begins inside an arc of `𝓕`. Each interval is then
the concatenation of the arcs of `𝓕` in it, also if it is a whole loop. Operators at the arcs of
`𝓕` are multiplied, in the order of the loop, along each interval. This extends by multilinearity
to a map of tensors, the *contraction* along the intervals ([WL] `sec:dressed-loops`(b),
`def:groups-of-step`), which does not increase the projective norm.

## Main definitions

* `CyclicArc.IsTiling`: the arcs of `𝓕` tile the intervals of `𝓘`.
* `CyclicArc.arcsIn`: the arcs of `𝓕` which begin in an interval, in its order.
* `CyclicArc.orderedProd`: the ordered product of the operators at these arcs.
* `CyclicArc.IsTiling.contraction`: the contraction, a linear map of the tensors over `𝓕`.
* `CyclicArc.factorArc`, `CyclicArc.IsTiling.contractFactors`: the contraction of three tensors, of
  which the last two are tensor products over owners of several arcs.

## Main statements

* `CyclicArc.IsTiling.flatMap_toList_arcsIn`: an interval is the concatenation of its arcs.
* `CyclicArc.IsTiling.orderedProd_transport`: the ordered product of the transports along the arcs
  is the transport along the interval.
* `CyclicArc.IsTiling.contraction_tprod`, `CyclicArc.IsTiling.contractFactors_tprod`: the
  contraction of elementary tensors is the tensor of the ordered products.
* `CyclicArc.IsTiling.norm_contraction_le`, `CyclicArc.IsTiling.norm_contractFactors_le`: **a
  contraction does not increase the product of the norms** ([WL] `eq:group-sup`).

## Implementation notes

The operators are given at all arcs, `B : ∀ J, 𝒜 J.1`, as in `IsArcFamily.word_tprod`. No unit
enters the ordered products, and no norm of a unit enters the bounds, since an interval contains
an arc.

## References

[WL] `sec:dressed-loops`(b), `eq:projective-norm`, `def:groups-of-step`, `eq:group-sup`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop.CyclicArc

/-! ### The arcs in an interval -/

section Tiling

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ}

/-- **The arcs of `𝓕` tile the intervals of `𝓘`** ([WL] `def:groups-of-step`): both families are
disjoint, they have the same places, and an interval which begins in an arc of `𝓕` begins at its
head. The last condition excludes an arc across the cut of an interval which is a whole loop. -/
structure IsTiling (𝓕 𝓘 : Finset (Σ c, CyclicArc (P c))) : Prop where
  /-- The arcs are disjoint. -/
  isDisjointArcs : IsDisjointArcs 𝓕
  /-- The intervals are disjoint. -/
  isDisjointArcs_intervals : IsDisjointArcs 𝓘
  /-- The arcs cover the places of the intervals. -/
  biUnion_places : 𝓕.biUnion places = 𝓘.biUnion places
  /-- No interval begins inside an arc. -/
  head_eq : ∀ I ∈ 𝓘, ∀ J ∈ 𝓕, head I ∈ places J → head J = head I

variable (𝓕 : Finset (Σ c, CyclicArc (P c))) {𝓘 : Finset (Σ c, CyclicArc (P c))}

/-- **The arcs of `𝓕` which begin in an interval**, in the order of the interval. -/
def arcsIn (I : Σ c, CyclicArc (P c)) : List (CyclicArc (P I.1)) :=
  (I.2.toList.map (collapsedToken 𝓕 I.1)).filterMap Sum.getRight?

/-- **The ordered product along an interval** of the operators at the arcs which begin in it
([WL] `sec:dressed-loops`(b)). -/
def orderedProd {𝒳 : κ → Type*} [∀ c, Monoid (𝒳 c)] (B : ∀ J : Σ c, CyclicArc (P c), 𝒳 J.1)
    (I : Σ c, CyclicArc (P c)) : 𝒳 I.1 :=
  ((arcsIn 𝓕 I).map fun a ↦ B ⟨I.1, a⟩).prod

omit [DecidableEq κ] in
/-- Each arc is listed once in an interval. -/
theorem nodup_arcsIn (I : Σ c, CyclicArc (P c)) : (arcsIn 𝓕 I).Nodup :=
  (nodup_toList.map collapsedToken_injective).filterMap fun x x' _ hx hx' ↦ by
    cases x <;> cases x' <;> simp_all

variable {𝓕}

omit [DecidableEq κ] in
/-- The arcs in an interval are the arcs of `𝓕` which begin at one of its positions. -/
theorem IsDisjointArcs.mem_arcsIn (h : IsDisjointArcs 𝓕) {I : Σ c, CyclicArc (P c)}
    {a : CyclicArc (P I.1)} : a ∈ arcsIn 𝓕 I ↔ ⟨I.1, a⟩ ∈ 𝓕 ∧ a.start ∈ I.2.positions := by
  simp only [arcsIn, List.mem_filterMap, List.mem_map, mem_toList]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, ht⟩
    rcases collapsedToken_cases (𝓘 := 𝓕) p with ⟨b, hb, hb𝓕, rfl⟩ | ⟨hb, -⟩ <;> rw [hb] at ht
    · obtain rfl := Option.some.inj ht
      exact ⟨hb𝓕, hp⟩
    · cases ht
  · exact fun ⟨ha, hs⟩ ↦ ⟨_, ⟨_, hs, h.collapsedToken_start ha⟩, rfl⟩

/-- On covered positions the tokens which are arcs stand at the leading positions. -/
private theorem flatMap_filterMap_getRight? {c : κ} (l : List (Fin (P c)))
    (hl : ∀ p ∈ l, (⟨c, p⟩ : Σ c, Fin (P c)) ∈ 𝓕.biUnion places) :
    ((l.map (collapsedToken 𝓕 c)).filterMap Sum.getRight?).flatMap toList =
      (l.filter fun p ↦ IsHead 𝓕 ⟨c, p⟩).flatMap fun p ↦ (leadArc 𝓕 c p).toList := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have ih := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    rcases collapsedToken_cases (𝓘 := 𝓕) p with ⟨a, ha, ha𝓕, rfl⟩ | ⟨ha, hfree⟩
    · have hH : IsHead 𝓕 ⟨c, a.start⟩ := isHead_head ha𝓕
      simpa [ha, hH, leadArc] using ih
    · have hH : ¬IsHead 𝓕 ⟨c, p⟩ := by
        rintro (h | ⟨⟨c', a⟩, ha', he⟩)
        · exact h (hl p List.mem_cons_self)
        · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
          exact hfree a ha' (eq_of_heq he)
      rw [List.map_cons, ha, List.filterMap_cons_none rfl,
        List.filter_cons_of_neg (by simpa using hH)]
      exact ih

namespace IsTiling

variable (h : IsTiling 𝓕 𝓘) {I : Σ c, CyclicArc (P c)}
include h

/-- An arc which begins at the `j`-th position of an interval ends in the interval. -/
theorem add_len_le (hI : I ∈ 𝓘) {a : CyclicArc (P I.1)} (ha : ⟨I.1, a⟩ ∈ 𝓕) {j : ℕ}
    (hj : j < I.2.len) (hs : a.start = I.2.pos j) : j + a.len ≤ I.2.len := by
  by_contra! hlt
  have hpos : a.pos (I.2.len - j) = I.2.pos I.2.len := Fin.ext <| by
    simp only [pos, hs, Nat.mod_add_mod]
    congr 1
    omega
  have hq : (⟨I.1, I.2.pos I.2.len⟩ : Σ c, Fin (P c)) ∈ places ⟨I.1, a⟩ :=
    mem_places_mk.2 (hpos ▸ pos_mem_positions (by omega))
  have hhead := h.isDisjointArcs_intervals.isHead_pos_len_leadArc (isHead_head hI)
  rw [h.isDisjointArcs_intervals.leadArc_start hI] at hhead
  obtain hn | ⟨I', hI', he⟩ := hhead
  · exact hn (h.biUnion_places ▸ mem_biUnion.2 ⟨_, ha, hq⟩)
  have := h.head_eq I' hI' _ ha (he ▸ hq)
  rw [he, head_mk, Sigma.mk.inj_iff] at this
  have hinj := injOn_pos (a := a) (mem_range.2 (by omega : 0 < a.len))
    (mem_range.2 (by omega : I.2.len - j < a.len))
    (by rw [pos_zero, hpos]; exact eq_of_heq this.2)
  omega

/-- **An interval is the concatenation of the arcs in it** ([WL] `def:groups-of-step`): each arc is
contracted once, in the order of the interval, and no position is left out. -/
theorem flatMap_toList_arcsIn (hI : I ∈ 𝓘) : (arcsIn 𝓕 I).flatMap toList = I.2.toList := by
  have hcov (p : Fin (P I.1)) (hp : p ∈ I.2.positions) :
      (⟨I.1, p⟩ : Σ c, Fin (P c)) ∈ 𝓕.biUnion places :=
    h.biUnion_places ▸ mem_biUnion.2 ⟨I, hI, mem_places_mk.2 hp⟩
  rw [arcsIn, flatMap_filterMap_getRight? _ fun p hp ↦ hcov p (mem_toList.1 hp)]
  have hlen := h.isDisjointArcs_intervals.len_pos I hI
  refine List.flatMap_filter_eq_self ?_ fun j hj hjh ↦ ?_
  · intro p hp
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using hlen)] at hp
    obtain rfl := Option.some.inj hp
    obtain ⟨J, hJ, hIJ⟩ := mem_biUnion.1 (hcov _ (start_mem_positions hlen))
    have hhead : IsHead 𝓕 (head I) := h.head_eq I hI J hJ hIJ ▸ isHead_head hJ
    rw [getElem_toList, pos_zero]
    exact decide_eq_true hhead
  have hj' : j < I.2.len := by simpa using hj
  rw [getElem_toList] at hjh ⊢
  have hH : IsHead 𝓕 ⟨I.1, I.2.pos j⟩ := of_decide_eq_true hjh
  obtain ⟨a, ha, ha𝓕, hs⟩ : ∃ a, leadArc 𝓕 I.1 (I.2.pos j) = a ∧ ⟨I.1, a⟩ ∈ 𝓕 ∧
      a.start = I.2.pos j := by
    obtain hn | ⟨⟨c, a⟩, ha, he⟩ := hH
    · exact absurd (hcov _ (pos_mem_positions hj')) hn
    · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      have he : a.start = I.2.pos j := eq_of_heq he
      exact ⟨a, he ▸ h.isDisjointArcs.leadArc_start ha, ha, he⟩
  have hle := h.add_len_le hI ha𝓕 hj' hs
  have hpos (i : ℕ) : a.pos i = I.2.pos (j + i) := Fin.ext <| by
    simp only [pos, hs, Nat.mod_add_mod, add_assoc]
  refine ⟨?_, h.isDisjointArcs.filter_toList_leadArc hH, fun q hq ↦ ?_⟩
  · rw [ha]
    refine List.prefix_iff_getElem.2 ⟨by simp; omega, fun i hi ↦ ?_⟩
    rw [getElem_toList, List.getElem_drop, getElem_toList, hpos]
  · rw [ha, length_toList, List.head?_drop] at hq
    have hnext := h.isDisjointArcs.isHead_pos_len_leadArc hH
    rw [ha, hpos] at hnext
    rcases Nat.lt_or_ge (j + a.len) I.2.len with hlt | hge
    · rw [List.getElem?_eq_getElem (by simpa using hlt), Option.mem_some_iff,
        getElem_toList] at hq
      exact hq ▸ decide_eq_true hnext
    · rw [List.getElem?_eq_none (by simpa using hge)] at hq
      cases hq

/-- An interval contains an arc. -/
theorem length_arcsIn_pos (hI : I ∈ 𝓘) : 0 < (arcsIn 𝓕 I).length := by
  refine List.length_pos_iff.2 fun h0 ↦ ?_
  have := congrArg List.length (h.flatMap_toList_arcsIn hI)
  rw [h0, List.flatMap_nil, List.length_nil, length_toList] at this
  exact (h.isDisjointArcs_intervals.len_pos I hI).ne this

/-- **The arcs in the intervals are the arcs of `𝓕`**, each in one interval. -/
def arcsInEquiv : 𝓕 ≃ Σ I : 𝓘, Fin (arcsIn 𝓕 I.1).length :=
  .symm <| .ofBijective
    (fun i ↦ ⟨⟨i.1.1.1, (arcsIn 𝓕 i.1.1)[i.2]⟩,
      (h.isDisjointArcs.mem_arcsIn.1 (List.getElem_mem _)).1⟩) <| by
    constructor
    · rintro ⟨⟨I, hI⟩, i⟩ ⟨⟨I', hI'⟩, i'⟩ he
      have he := congrArg Subtype.val he
      have hp := mem_places_mk.2 (h.isDisjointArcs.mem_arcsIn.1
        (List.getElem_mem (l := arcsIn 𝓕 I) i.2)).2
      have hp' := mem_places_mk.2 (h.isDisjointArcs.mem_arcsIn.1
        (List.getElem_mem (l := arcsIn 𝓕 I') i'.2)).2
      have hh : (⟨I.1, ((arcsIn 𝓕 I)[i]).start⟩ : Σ c, Fin (P c)) =
        ⟨I'.1, ((arcsIn 𝓕 I')[i']).start⟩ := congrArg head he
      obtain rfl : I = I' := h.isDisjointArcs_intervals.eq_of_mem_places hI hI' hp (hh ▸ hp')
      have hi := (nodup_arcsIn 𝓕 I).getElem_inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 he).2)
      obtain rfl : i = i' := Fin.ext hi
      rfl
    · rintro ⟨J, hJ⟩
      have hp := head_mem_places (h.isDisjointArcs.len_pos J hJ)
      obtain ⟨I, hI, hpI⟩ := mem_biUnion.1 (h.biUnion_places ▸ mem_biUnion.2 ⟨J, hJ, hp⟩)
      obtain ⟨c, a⟩ := J
      obtain ⟨c', b⟩ := I
      obtain rfl : c = c' := fst_eq_of_mem_places hpI
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem
        ((h.isDisjointArcs.mem_arcsIn (I := ⟨c, b⟩)).2 ⟨hJ, mem_places_mk.1 hpI⟩)
      exact ⟨⟨⟨⟨c, b⟩, hI⟩, ⟨i, hi⟩⟩, Subtype.ext (congrArg (Sigma.mk c) he)⟩

end IsTiling

/-- **The ordered product of the transports along the arcs is the transport along the interval**
([WL] `def:groups-of-step`): with the transports in place of all the factors, the contraction
restores the transport which it had replaced. -/
theorem IsTiling.orderedProd_transport {β : Type*} {γ : κ → List β} {𝒳 : κ → Type*}
    [∀ c, Monoid (𝒳 c)] {𝓕 𝓘 : Finset (Σ c, CyclicArc (γ c).length)} (h : IsTiling 𝓕 𝓘)
    (u : ∀ c, β → 𝒳 c) {I : Σ c, CyclicArc (γ c).length} (hI : I ∈ 𝓘) :
    orderedProd 𝓕 (fun J ↦ ((elems (γ J.1) J.2).map (u J.1)).prod) I =
      ((elems (γ I.1) I.2).map (u I.1)).prod := by
  rw [elems_eq_map_get, ← h.flatMap_toList_arcsIn hI, orderedProd]
  simp only [elems_eq_map_get]
  induction arcsIn 𝓕 I with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
      List.map_append, List.prod_append]

end Tiling

/-! ### The contraction -/

section Contraction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [DecidableEq κ] {P : κ → ℕ}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {𝓕 𝓘 : Finset (Σ c, CyclicArc (P c))}

variable (𝕜 𝒜 𝓕 𝓘) in
/-- The tensor of the ordered products over the intervals, as a multilinear map of the operators at
the slots of the intervals. -/
def orderedProdMultilinear :
    ContinuousMultilinearMap 𝕜 (fun i : Σ I : 𝓘, Fin (arcsIn 𝓕 I.1).length ↦ 𝒜 i.1.1.1)
      (⨂[𝕜] I : 𝓘, 𝒜 I.1.1) :=
  (tprodL 𝕜).compContinuousMultilinearMap fun I : 𝓘 ↦
    ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 (arcsIn 𝓕 I.1).length (𝒜 I.1.1)

variable (𝕜 𝒜) in
/-- **The contraction along the intervals** ([WL] `sec:dressed-loops`(b), `def:groups-of-step`):
the linear map of the tensors over the arcs which multiplies the operators at the arcs in each
interval, in its order (`contraction_tprod`). -/
def IsTiling.contraction (h : IsTiling 𝓕 𝓘) :
    (⨂[𝕜] J : 𝓕, 𝒜 J.1.1) →L[𝕜] ⨂[𝕜] I : 𝓘, 𝒜 I.1.1 :=
  (liftIsometry 𝕜 _ _ (orderedProdMultilinear 𝕜 𝒜 𝓕 𝓘)).comp
    (reindexOverIsometry 𝕜 (fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1) (f := fun J : 𝓕 ↦ J.1)
      (g := fun i ↦ ⟨i.1.1.1, (arcsIn 𝓕 i.1.1)[i.2]⟩) h.arcsInEquiv
      fun J ↦ congrArg Subtype.val (h.arcsInEquiv.symm_apply_apply J)
      : (⨂[𝕜] J : 𝓕, 𝒜 J.1.1) →L[𝕜] _)

/-- **The contraction of an elementary tensor** is the tensor of the ordered products along the
intervals ([WL] `sec:dressed-loops`(b)). -/
@[simp]
theorem IsTiling.contraction_tprod (h : IsTiling 𝓕 𝓘) (B : ∀ J : Σ c, CyclicArc (P c), 𝒜 J.1) :
    h.contraction 𝕜 𝒜 (⨂ₜ[𝕜] J : 𝓕, B J) = ⨂ₜ[𝕜] I : 𝓘, orderedProd 𝓕 B I := by
  have hr := reindexOver_tprod (R := 𝕜) (s := fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1)
    (f := fun J : 𝓕 ↦ J.1) (g := fun i ↦ ⟨i.1.1.1, (arcsIn 𝓕 i.1.1)[i.2]⟩) h.arcsInEquiv
    (fun J ↦ congrArg Subtype.val (h.arcsInEquiv.symm_apply_apply J)) B
  refine (congrArg (liftIsometry 𝕜 _ _ (orderedProdMultilinear 𝕜 𝒜 𝓕 𝓘)) hr).trans ?_
  rw [liftIsometry_apply_apply, lift.tprod]
  refine congrArg (PiTensorProduct.tprod 𝕜) (funext fun I ↦ ?_)
  refine (ContinuousMultilinearMap.mkPiAlgebraFin_apply _).trans ?_
  exact congrArg List.prod
    (List.ofFn_getElem_eq_map (β := 𝒜 I.1.1) (arcsIn 𝓕 I.1) fun a ↦ B ⟨I.1.1, a⟩)

/-- **The contraction does not increase the projective norm** ([WL] `eq:group-sup`). -/
theorem IsTiling.norm_contraction_le (h : IsTiling 𝓕 𝓘) (t : ⨂[𝕜] J : 𝓕, 𝒜 J.1.1) :
    ‖h.contraction 𝕜 𝒜 t‖ ≤ ‖t‖ := by
  have hT : ‖orderedProdMultilinear 𝕜 𝒜 𝓕 𝓘‖ ≤ 1 := by
    refine (ContinuousMultilinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (opNorm_tprodL_le 𝕜 _)
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun I _ ↦
      ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (h.length_arcsIn_pos I.2)
  refine ((liftIsometry 𝕜 _ _ (orderedProdMultilinear 𝕜 𝒜 𝓕 𝓘)).le_of_opNorm_le
    ((LinearIsometryEquiv.norm_map _ _).trans_le hT) _).trans_eq ?_
  rw [one_mul]
  exact LinearIsometryEquiv.norm_map _ _

end Contraction

/-! ### The contraction of the tensors of several owners -/

section Factors

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [DecidableEq κ] {P : κ → ℕ}
  {α β : Type*} (S : Finset (Σ c, CyclicArc (P c)))
  (U : Finset α) (u : α → Finset (Σ c, CyclicArc (P c)))
  (V : Finset β) (v : β → Finset (Σ c, CyclicArc (P c)))

/-- **The arcs of the factors of a contraction** ([WL] `def:groups-of-step`): single arcs `S` (the
transports) and the arcs of two families of owners (the untouched members with their intervals
and the marked polymers with their pieces). -/
def factorArc : S ⊕ (Σ a : U, u a) ⊕ (Σ b : V, v b) → Σ c, CyclicArc (P c) :=
  Sum.elim (·.1) (Sum.elim (·.2.1) (·.2.1))

variable {S U u V v} {𝓘 : Finset (Σ c, CyclicArc (P c))}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  (h : IsTiling (univ.image (factorArc S U u V v)) 𝓘) (hinj : (factorArc S U u V v).Injective)

/-- The slots of the factors are their arcs. -/
def factorArcEquiv (hinj : (factorArc S U u V v).Injective) :
    S ⊕ (Σ a : U, u a) ⊕ (Σ b : V, v b) ≃ (univ.image (factorArc S U u V v) : Finset _) :=
  .ofBijective (fun i ↦ ⟨factorArc S U u V v i, mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun _ _ he ↦ hinj congr($he.1), fun J ↦ by
      obtain ⟨i, -, hi⟩ := mem_image.1 J.2
      exact ⟨i, Subtype.ext hi⟩⟩

variable (𝕜 𝒜 S U u V v) in
/-- The tensors of the two families of owners joined to one tensor over their arcs. -/
def joinOwners :
    (⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) ⊗[𝕜] (⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) →ₗ[𝕜]
      ⨂[𝕜] i, 𝒜 (factorArc S U u V v (.inr i)).1 :=
  (tmulEquivDep 𝕜 fun i ↦ 𝒜 (factorArc S U u V v (.inr i)).1).toLinearMap ∘ₗ
    TensorProduct.map (sigmaCurryEquiv 𝕜 fun (a : U) (J : u a) ↦ 𝒜 J.1.1).symm.toLinearMap
      (sigmaCurryEquiv 𝕜 fun (b : V) (J : v b) ↦ 𝒜 J.1.1).symm.toLinearMap

variable (𝕜 𝒜) in
/-- The tensors of the owners joined to one tensor over all the arcs. -/
def joinFactors (hinj : (factorArc S U u V v).Injective) :
    (⨂[𝕜] J : S, 𝒜 J.1.1) ⊗[𝕜] ((⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) ⊗[𝕜]
      (⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1)) →ₗ[𝕜]
      ⨂[𝕜] J : (univ.image (factorArc S U u V v) : Finset _), 𝒜 J.1.1 :=
  (reindexOver 𝕜 (fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1) (f := factorArc S U u V v)
      (g := fun J : (univ.image (factorArc S U u V v) : Finset _) ↦ J.1)
      (factorArcEquiv hinj) fun _ ↦ rfl).toLinearMap ∘ₗ
    (tmulEquivDep 𝕜 fun i ↦ 𝒜 (factorArc S U u V v i).1).toLinearMap ∘ₗ
    TensorProduct.map .id (joinOwners 𝕜 S U u V v 𝒜)

variable (𝕜 𝒜) in
/-- **The contraction of the tensors of the owners along the intervals** ([WL]
`def:groups-of-step`), a trilinear map. On elementary tensors it is the tensor of the ordered
products (`contractFactors_tprod`). -/
def IsTiling.contractFactors :
    (⨂[𝕜] J : S, 𝒜 J.1.1) →ₗ[𝕜] (⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) →ₗ[𝕜]
      (⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) →ₗ[𝕜] ⨂[𝕜] I : 𝓘, 𝒜 I.1.1 :=
  TensorProduct.lcurry (.id 𝕜) _ _ _ ∘ₗ
    TensorProduct.curry ((h.contraction 𝕜 𝒜).toLinearMap ∘ₗ joinFactors 𝕜 𝒜 hinj)

/-- The contraction of the tensors of the owners is that of the joined tensor. -/
theorem IsTiling.contractFactors_apply (y : ⨂[𝕜] J : S, 𝒜 J.1.1)
    (z : ⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) (m : ⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) :
    h.contractFactors 𝕜 𝒜 hinj y z m =
      h.contraction 𝕜 𝒜 (joinFactors 𝕜 𝒜 hinj (y ⊗ₜ (z ⊗ₜ m))) :=
  rfl

omit [DecidableEq κ] in
theorem joinOwners_tprod (B : ∀ J : Σ c, CyclicArc (P c), 𝒜 J.1) :
    joinOwners 𝕜 S U u V v 𝒜
      ((⨂ₜ[𝕜] a : U, ⨂ₜ[𝕜] J : u a, B J) ⊗ₜ (⨂ₜ[𝕜] b : V, ⨂ₜ[𝕜] J : v b, B J)) =
      ⨂ₜ[𝕜] i, B (factorArc S U u V v (.inr i)) := by
  refine (congrArg₂ (fun z m ↦ tmulEquivDep 𝕜 (fun i ↦ 𝒜 (factorArc S U u V v (.inr i)).1)
      (z ⊗ₜ m))
    (sigmaCurryEquiv_symm_tprod_tprod (M := fun (a : U) (J : u a) ↦ 𝒜 J.1.1) fun _ J ↦ B J.1)
    (sigmaCurryEquiv_symm_tprod_tprod (M := fun (b : V) (J : v b) ↦ 𝒜 J.1.1)
      fun _ J ↦ B J.1)).trans ?_
  refine (tmulEquivDep_apply 𝕜 (fun i ↦ 𝒜 (factorArc S U u V v (.inr i)).1)
    (fun J : Σ a : U, u a ↦ B J.2.1) (fun J : Σ b : V, v b ↦ B J.2.1)).trans ?_
  exact congrArg (PiTensorProduct.tprod 𝕜) (funext fun i ↦ by cases i <;> rfl)

omit [DecidableEq κ] in
theorem norm_joinOwners_le (z : ⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1)
    (m : ⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) :
    ‖joinOwners 𝕜 S U u V v 𝒜 (z ⊗ₜ m)‖ ≤ ‖z‖ * ‖m‖ := by
  refine (norm_tmulEquivDep_tmul_le (fun i ↦ 𝒜 (factorArc S U u V v (.inr i)).1) _ _).trans_eq ?_
  exact congrArg₂ (· * ·)
    (norm_sigmaCurryEquiv_symm (M := fun (a : U) (J : u a) ↦ 𝒜 J.1.1) z)
    (norm_sigmaCurryEquiv_symm (M := fun (b : V) (J : v b) ↦ 𝒜 J.1.1) m)

/-- Elementary tensors of the owners join to the elementary tensor over all the arcs. -/
theorem joinFactors_tprod (B : ∀ J : Σ c, CyclicArc (P c), 𝒜 J.1) :
    joinFactors 𝕜 𝒜 hinj ((⨂ₜ[𝕜] J : S, B J) ⊗ₜ
      ((⨂ₜ[𝕜] a : U, ⨂ₜ[𝕜] J : u a, B J) ⊗ₜ (⨂ₜ[𝕜] b : V, ⨂ₜ[𝕜] J : v b, B J))) =
      ⨂ₜ[𝕜] J : (univ.image (factorArc S U u V v) : Finset _), B J := by
  have hS : tmulEquivDep 𝕜 (fun i ↦ 𝒜 (factorArc S U u V v i).1)
      ((⨂ₜ[𝕜] J : S, B J) ⊗ₜ (⨂ₜ[𝕜] i, B (factorArc S U u V v (.inr i)))) =
        ⨂ₜ[𝕜] i, B (factorArc S U u V v i) :=
    (tmulEquivDep_apply 𝕜 (fun i ↦ 𝒜 (factorArc S U u V v i).1) (fun J : S ↦ B J.1)
      fun i ↦ B (factorArc S U u V v (.inr i))).trans
      (congrArg (PiTensorProduct.tprod 𝕜) (funext fun i ↦ by cases i <;> rfl))
  refine (congrArg (fun t ↦ reindexOver 𝕜 (fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1)
    (f := factorArc S U u V v) (g := fun J : (univ.image (factorArc S U u V v) : Finset _) ↦ J.1)
    (factorArcEquiv hinj) (fun _ ↦ rfl) (tmulEquivDep 𝕜 (fun i ↦ 𝒜 (factorArc S U u V v i).1)
      ((⨂ₜ[𝕜] J : S, B J) ⊗ₜ t))) (joinOwners_tprod B)).trans ?_
  refine (congrArg _ hS).trans ?_
  exact reindexOver_tprod (s := fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1) (f := factorArc S U u V v)
    (g := fun J : (univ.image (factorArc S U u V v) : Finset _) ↦ J.1)
    (factorArcEquiv hinj) (fun _ ↦ rfl) B

/-- Joining the tensors of the owners does not increase the product of the norms. -/
theorem norm_joinFactors_le (y : ⨂[𝕜] J : S, 𝒜 J.1.1)
    (z : ⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) (m : ⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) :
    ‖joinFactors 𝕜 𝒜 hinj (y ⊗ₜ (z ⊗ₜ m))‖ ≤ ‖y‖ * ‖z‖ * ‖m‖ := by
  refine (norm_reindexOver (s := fun J : Σ c, CyclicArc (P c) ↦ 𝒜 J.1) (f := factorArc S U u V v)
    (g := fun J : (univ.image (factorArc S U u V v) : Finset _) ↦ J.1)
    (factorArcEquiv hinj) (fun _ ↦ rfl) _).trans_le ?_
  refine (norm_tmulEquivDep_tmul_le (fun i ↦ 𝒜 (factorArc S U u V v i).1) y _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_joinOwners_le z m) (norm_nonneg y)

/-- **The contraction of elementary tensors** ([WL] `def:groups-of-step`): for operators `B J` at
the arcs of the factors, the tensor of their ordered products along the intervals. -/
theorem IsTiling.contractFactors_tprod (B : ∀ J : Σ c, CyclicArc (P c), 𝒜 J.1) :
    h.contractFactors 𝕜 𝒜 hinj (⨂ₜ[𝕜] J : S, B J) (⨂ₜ[𝕜] a : U, ⨂ₜ[𝕜] J : u a, B J)
      (⨂ₜ[𝕜] b : V, ⨂ₜ[𝕜] J : v b, B J) =
      ⨂ₜ[𝕜] I : 𝓘, orderedProd (univ.image (factorArc S U u V v)) B I := by
  rw [contractFactors_apply, joinFactors_tprod, contraction_tprod]

/-- **A contraction of tensors does not increase the product of the norms** ([WL]
`eq:group-sup`, `sec:dressed-loops`(b)), in the projective norms (`eq:projective-norm`). -/
theorem IsTiling.norm_contractFactors_le (y : ⨂[𝕜] J : S, 𝒜 J.1.1)
    (z : ⨂[𝕜] a : U, ⨂[𝕜] J : u a, 𝒜 J.1.1) (m : ⨂[𝕜] b : V, ⨂[𝕜] J : v b, 𝒜 J.1.1) :
    ‖h.contractFactors 𝕜 𝒜 hinj y z m‖ ≤ ‖y‖ * ‖z‖ * ‖m‖ :=
  (h.norm_contraction_le _).trans (norm_joinFactors_le hinj y z m)

end Factors

end CoreLean.WilsonLoop.CyclicArc
