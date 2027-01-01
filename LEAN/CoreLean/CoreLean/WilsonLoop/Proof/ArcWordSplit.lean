module

public import CoreLean.WilsonLoop.Core.ArcContraction

/-!
# Refinement and multilinear expansion of a family word

## Main definitions

* `transportTensor` assigns to each interval the ordered transport of its bonds.

## Main statements

* `IsArcFamily.isTiling_biUnion` combines the tilings of disjoint members.
* `IsArcFamily.word_orderedProd` refines intervals into tiles and restores the gaps.
* `transportTensor_eq_tprod_of_eq` evaluates the tensor from operators on its intervals.
* `IsArcFamily.word_eq_of_transportTensor` removes members carrying transport tensors.
* `IsArcFamily.word_smul_transportTensor_add` expands a word over all subfamilies.

## Implementation notes

The collapsed loops may have different first positions. Read the retained factors from
each coarse interval in turn, then use cyclicity of the trace to move the cut.

## References

[WL] `sec:dressed-loops`, `prop:regrouping`, `eq:multilinear-split`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped TensorProduct

namespace CoreLean.WilsonLoop

open CyclicArc

section Refinement

variable {κ : Type*} [DecidableEq κ] {β : Type*} {γ : κ → List β}
  {𝓘 𝓣 𝓢 : Finset (Σ c, CyclicArc (γ c).length)}
  {M : κ → Type*} [∀ c, Monoid (M c)]

/-- A tile of [WL] `prop:regrouping` contributes its operator if retained and the
ordered product of its bonds otherwise. -/
private theorem prod_filter_heads_tile (hT : IsDisjointArcs 𝓣) (hsub : 𝓢 ⊆ 𝓣)
    (u : ∀ c, β → M c) (B : ∀ J : Σ c, CyclicArc (γ c).length, M J.1)
    (hB : ∀ J ∈ 𝓣, J ∉ 𝓢 → B J = ((elems (γ J.1) J.2).map (u J.1)).prod)
    {c : κ} {a : CyclicArc (γ c).length} (ha : ⟨c, a⟩ ∈ 𝓣) :
    ((a.toList.filter fun p ↦ IsHead 𝓢 ⟨c, p⟩).map fun p ↦
      (collapsedToken 𝓢 c p).elim (fun q ↦ u c ((γ c).get q)) fun b ↦ B ⟨c, b⟩).prod =
        B ⟨c, a⟩ := by
  have hS := hT.mono hsub
  by_cases hs : (⟨c, a⟩ : Σ c, CyclicArc (γ c).length) ∈ 𝓢
  · have hf := hS.filter_toList_leadArc (p := a.start) (isHead_head hs)
    rw [hS.leadArc_start hs] at hf
    simp [hf, hS.collapsedToken_start hs]
  have hfree (p) (hp : p ∈ a.toList) :
      (⟨c, p⟩ : Σ c, Fin (γ c).length) ∉ 𝓢.biUnion places := by
    intro h
    obtain ⟨J, hJ, hpJ⟩ := mem_biUnion.1 h
    exact hs ((hT.eq_of_mem_places (hsub hJ) ha hpJ (mem_places_mk.2 (mem_toList.1 hp))) ▸ hJ)
  have hf : a.toList.filter (fun p ↦ IsHead 𝓢 ⟨c, p⟩) = a.toList :=
    List.filter_eq_self.2 fun p hp ↦ decide_eq_true (Or.inl (hfree p hp))
  rw [hf, hB _ ha hs, elems_eq_map_get, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp ↦ ?_)
  rw [hS.collapsedToken_of_notMem (hfree p hp)]
  rfl

/-- Refinement on one loop in [WL] `prop:regrouping`. Cyclicity compares the two cuts. -/
private theorem trace_prod_orderedProd (hT : IsTiling 𝓣 𝓘) (hsub : 𝓢 ⊆ 𝓣)
    (u : ∀ c, β → M c) (B : ∀ J : Σ c, CyclicArc (γ c).length, M J.1)
    (hB : ∀ J ∈ 𝓣, J ∉ 𝓢 → B J = ((elems (γ J.1) J.2).map (u J.1)).prod)
    (c : κ) {α : Type*} (τ : M c → α) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
    τ (List.ofFn fun i ↦ collapsedFactor 𝓘 u (orderedProd 𝓣 B) ⟨c, i⟩).prod =
      τ (List.ofFn fun i ↦ collapsedFactor 𝓢 u B ⟨c, i⟩).prod := by
  let f (p : Fin (γ c).length) := (collapsedToken 𝓢 c p).elim
    (fun q ↦ u c ((γ c).get q)) fun b ↦ B ⟨c, b⟩
  let read (l : List (Fin (γ c).length)) := ((l.filter fun p ↦ IsHead 𝓢 ⟨c, p⟩).map f).prod
  have hflat {ι : Type} (l : List ι) (g : ι → List (Fin (γ c).length)) :
      read (l.flatMap g) = (l.map fun i ↦ read (g i)).prod := by
    simp only [read, List.flatMap_def, List.filter_flatten, List.map_flatten, List.prod_flatten,
      List.map_map, Function.comp_def]
  have hI := hT.isDisjointArcs_intervals
  have hS := hT.isDisjointArcs.mono hsub
  have hinterval (a : CyclicArc (γ c).length) (ha : ⟨c, a⟩ ∈ 𝓘) :
      read a.toList = orderedProd 𝓣 B ⟨c, a⟩ := by
    have hconcat : (arcsIn 𝓣 ⟨c, a⟩).flatMap CyclicArc.toList = a.toList :=
      hT.flatMap_toList_arcsIn ha
    rw [← hconcat, hflat, orderedProd]
    refine congrArg List.prod (List.map_congr_left fun b hb ↦ ?_)
    exact prod_filter_heads_tile hT.isDisjointArcs hsub u B hB
      (hT.isDisjointArcs.mem_arcsIn.mp hb).1
  have hfactor (p : Fin (γ c).length) (hp : p ∈ heads 𝓘 c) :
      read (leadArc 𝓘 c p).toList = (collapsedToken 𝓘 c p).elim
        (fun q ↦ u c ((γ c).get q)) fun a ↦ orderedProd 𝓣 B ⟨c, a⟩ := by
    rcases mem_heads.1 hp with hfree | ⟨⟨d, a⟩, ha, he⟩
    · have hs : (⟨c, p⟩ : Σ c, Fin (γ c).length) ∉ 𝓢.biUnion places := by
        rw [← hT.biUnion_places] at hfree
        exact fun h ↦ hfree (biUnion_subset_biUnion_of_subset_left places hsub h)
      rw [← elim_collapsedToken, hI.collapsedToken_of_notMem hfree]
      have hp' : IsHead 𝓢 ⟨c, p⟩ := Or.inl hs
      simp [read, hp', f, hS.collapsedToken_of_notMem hs]
    · rw [head_mk, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      obtain rfl := eq_of_heq he
      rw [hI.leadArc_start ha, hI.collapsedToken_start ha]
      exact hinterval a ha
  let l := List.finRange (γ c).length
  calc
    _ = τ (read (l.rotate (firstHead 𝓘 c))) := by
      unfold l
      rw [← hI.flatMap_toList_leadArc_heads, hflat, List.map_congr_left hfactor,
        ← List.ofFn_getElem_eq_map]
      rfl
    _ = τ (read l) := by
      have hle : firstHead 𝓘 c ≤ l.length := firstHead_le.trans_eq (List.length_finRange ..).symm
      rw [List.rotate_eq_drop_append_take hle]
      conv_rhs => rw [← List.take_append_drop (firstHead 𝓘 c) l]
      simp only [read, List.filter_append, List.map_append, List.prod_append]
      exact hτ _ _
    _ = _ := by
      change τ ((heads 𝓢 c).map f).prod = _
      rw [← List.ofFn_getElem_eq_map]
      rfl

end Refinement

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {β : Type*} {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {Q Q' : Type*}
  {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {ints' : Q' → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 D : Finset Q} {𝔅' : Finset Q'}

/-- **Refinement of a family word** ([WL] `prop:regrouping`). Fill each interval with
the ordered product of its tiles. The tiles carrying ordinary transports can be absorbed
into gaps, leaving the elementary word of the retained family. Each continuous linear
functional `τ c` may be arbitrary subject to the cyclicity condition `hτ`. -/
theorem IsArcFamily.word_orderedProd (h : IsArcFamily ints 𝔅) (h' : IsArcFamily ints' 𝔅')
    {𝓣 : Finset (Σ c, CyclicArc (γ c).length)} (hT : IsTiling 𝓣 (𝔅.biUnion ints))
    (hsub : 𝔅'.biUnion ints' ⊆ 𝓣) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hτ : ∀ c x y, τ c (x * y) = τ c (y * x))
    (u : ∀ c, β → 𝒜 c) (B : ∀ J : Σ c, CyclicArc (γ c).length, 𝒜 J.1)
    (hB : ∀ J ∈ 𝓣, J ∉ 𝔅'.biUnion ints' → B J = ((elems (γ J.1) J.2).map (u J.1)).prod) :
    h.word τ u (fun W ↦ ⨂ₜ[𝕜] I : ints W, orderedProd 𝓣 B I.1) =
      h'.word τ u (fun W ↦ ⨂ₜ[𝕜] I : ints' W, B I.1) := by
  rw [h.word_tprod, h'.word_tprod, ← h.isDisjointArcs.loopsWord_one_collapsedFactor,
    ← h'.isDisjointArcs.loopsWord_one_collapsedFactor]
  simp only [loopsWord_apply, loopWord_apply, Pi.one_apply, one_mul, mul_one]
  exact prod_congr rfl fun c _ ↦ trace_prod_orderedProd hT hsub u B hB c (τ c) (hτ c)

section FamilyTiling

variable {κ Q : Type*} [DecidableEq κ] {P : κ → ℕ}
  {ints tiles : Q → Finset (Σ c, CyclicArc (P c))} {s : Finset Q}

/-- In [WL] `prop:regrouping`, tilings of the individual members of an arc family
combine to tile the union of their intervals. -/
theorem IsArcFamily.isTiling_biUnion (h : IsArcFamily ints s)
    (ht : ∀ W ∈ s, IsTiling (tiles W) (ints W)) :
    IsTiling (s.biUnion tiles) (s.biUnion ints) := by
  have uniq {W V : Q} (hw : W ∈ s) (hv : V ∈ s) {p}
      (hp : p ∈ (ints W).biUnion places) (hq : p ∈ (ints V).biUnion places) : W = V := by
    obtain ⟨I, hi, hi'⟩ := mem_biUnion.1 hp
    obtain ⟨J, hj, hj'⟩ := mem_biUnion.1 hq
    exact (h.eq_of_not_disjoint hw hv hi hj (not_disjoint_iff.2 ⟨p, hi', hj'⟩)).1
  have cover {W : Q} (hw : W ∈ s) {J p} (hj : J ∈ tiles W) (hp : p ∈ places J) :
      p ∈ (ints W).biUnion places := by
    rw [← (ht W hw).biUnion_places]
    exact mem_biUnion.2 ⟨J, hj, hp⟩
  refine ⟨⟨?_, ?_⟩, h.isDisjointArcs, ?_, ?_⟩
  · intro J hj
    obtain ⟨W, hw, hj⟩ := mem_biUnion.1 hj
    exact (ht W hw).isDisjointArcs.len_pos J hj
  · intro I hi J hj hne
    obtain ⟨W, hw, hi⟩ := mem_biUnion.1 (mem_coe.1 hi)
    obtain ⟨V, hv, hj⟩ := mem_biUnion.1 (mem_coe.1 hj)
    refine disjoint_left.2 fun p hp hq ↦ hne ?_
    obtain rfl := uniq hw hv (cover hw hi hp) (cover hv hj hq)
    exact (ht W hw).isDisjointArcs.eq_of_mem_places hi hj hp hq
  · rw [biUnion_biUnion, biUnion_biUnion]
    exact biUnion_congr rfl fun W hw ↦ (ht W hw).biUnion_places
  · intro I hi J hj hp
    obtain ⟨W, hw, hi⟩ := mem_biUnion.1 hi
    obtain ⟨V, hv, hj⟩ := mem_biUnion.1 hj
    have hpos := (ht W hw).isDisjointArcs_intervals.len_pos I hi
    obtain rfl := uniq hw hv (mem_biUnion.2 ⟨I, hi, head_mem_places hpos⟩) (cover hv hj hp)
    exact (ht W hw).head_eq I hi J hj hp

/-- Enlarging a tiling by disjoint arcs leaves the ordered product on each of
the original intervals unchanged ([WL] `prop:regrouping`). -/
theorem CyclicArc.IsTiling.orderedProd_of_subset {𝓣 𝓢 𝓘 : Finset (Σ c, CyclicArc (P c))}
    (h : IsTiling 𝓣 𝓘) (hs : 𝓣 ⊆ 𝓢) (hd : IsDisjointArcs 𝓢)
    {M : κ → Type*} [∀ c, Monoid (M c)] (B : ∀ J : Σ c, CyclicArc (P c), M J.1)
    {I : Σ c, CyclicArc (P c)} (hI : I ∈ 𝓘) :
    orderedProd 𝓢 B I = orderedProd 𝓣 B I := by
  obtain ⟨c, a⟩ := I
  have he (p) (hp : p ∈ a.toList) : collapsedToken 𝓢 c p = collapsedToken 𝓣 c p := by
    rcases collapsedToken_cases (𝓘 := 𝓢) p with ⟨b, hb, hbS, rfl⟩ | ⟨hb, hf⟩
    · have hc : (⟨c, b.start⟩ : Σ c, Fin (P c)) ∈ 𝓣.biUnion places := by
        rw [h.biUnion_places]
        exact mem_biUnion.2 ⟨_, hI, mem_places_mk.2 (mem_toList.1 hp)⟩
      obtain ⟨J, hj, hpj⟩ := mem_biUnion.1 hc
      obtain rfl := hd.eq_of_mem_places (hs hj) hbS hpj (head_mem_places (hd.len_pos _ hbS))
      exact hb.trans (h.isDisjointArcs.collapsedToken_start hj).symm
    · rcases collapsedToken_cases (𝓘 := 𝓣) p with ⟨b, -, ht, he⟩ | ⟨ht, -⟩
      · exact (hf b (hs ht) he).elim
      exact hb.trans ht.symm
  unfold orderedProd arcsIn
  rw [List.map_congr_left he]

/-- Read elementary inputs of a family as a single assignment to arcs, with
a prescribed value in the gaps ([WL] `prop:regrouping`, `eq:multilinear-split`). -/
theorem IsArcFamily.exists_intervalOperators (h : IsArcFamily ints s) {M : κ → Type*}
    (m : ∀ W : s, ∀ I : ints W, M I.1.1) (g : ∀ J : Σ c, CyclicArc (P c), M J.1) :
    ∃ B : ∀ J : Σ c, CyclicArc (P c), M J.1,
      (∀ (W : s) (I : ints W), B I.1 = m W I) ∧ (∀ J ∉ s.biUnion ints, B J = g J) := by
  classical
  let B (J : Σ c, CyclicArc (P c)) : M J.1 :=
    if hJ : ∃ W : s, J ∈ ints W then m hJ.choose ⟨J, hJ.choose_spec⟩
    else g J
  have hkeep (W : s) (I : ints W) : B I.1 = m W I := by
    obtain ⟨J, hJ⟩ := I
    have hw : ∃ V : s, J ∈ ints V := ⟨W, hJ⟩
    have he : hw.choose = W := Subtype.ext <|
      h.pairwiseDisjoint_ints.elim_finset hw.choose.2 W.2 J hw.choose_spec hJ
    obtain rfl := he
    exact dite_eq_left hw
  have hdrop (J) (hJ : J ∉ s.biUnion ints) :
      B J = g J :=
    dite_eq_right fun ⟨W, hW⟩ ↦ hJ (mem_biUnion.2 ⟨W, W.2, hW⟩)
  exact ⟨B, hkeep, hdrop⟩

end FamilyTiling

section SelfTiling

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} {𝓘 : Finset (Σ c, CyclicArc (P c))}

/-- In [WL] `eq:multilinear-split` the original intervals tile themselves. -/
private theorem isTiling_self (h : IsDisjointArcs 𝓘) : IsTiling 𝓘 𝓘 := by
  refine ⟨h, h, rfl, fun I hI J hJ hx ↦ ?_⟩
  exact (h.isHead_iff hJ hx).1 (isHead_head hI)

omit [DecidableEq κ] in
/-- Contracting an interval in the tiling by the intervals themselves returns its
operator ([WL] `eq:multilinear-split`). -/
private theorem orderedProd_self (h : IsDisjointArcs 𝓘) {M : κ → Type*} [∀ c, Monoid (M c)]
    (B : ∀ J : Σ c, CyclicArc (P c), M J.1) {I : Σ c, CyclicArc (P c)} (hI : I ∈ 𝓘) :
    orderedProd 𝓘 B I = B I := by
  obtain ⟨c, a⟩ := I
  have hsingle : arcsIn 𝓘 ⟨c, a⟩ = [a] := by
    by_contra hne
    rcases ((nodup_arcsIn 𝓘 ⟨c, a⟩).ne_singleton_iff a).1 hne with he | ⟨b, hb, hba⟩
    · exact List.ne_nil_of_mem
        ((h.mem_arcsIn (I := ⟨c, a⟩) (a := a)).2
          ⟨hI, start_mem_positions (h.len_pos _ hI)⟩) he
    obtain ⟨hb, hs⟩ := (h.mem_arcsIn (I := ⟨c, a⟩)).1 hb
    have he := h.eq_of_mem_places hb hI (head_mem_places (h.len_pos _ hb)) (mem_places_mk.2 hs)
    exact hba (eq_of_heq (Sigma.mk.inj he).2)
  simp [orderedProd, hsingle]

end SelfTiling

/-- The tensor of the ordered bond transports along the intervals of one member
([WL] `eq:multilinear-split`). -/
noncomputable def transportTensor (𝕜 : Type*) [NontriviallyNormedField 𝕜] {κ : Type*} {β : Type*}
    {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
    (u : ∀ c, β → 𝒜 c) (S : Finset (Σ c, CyclicArc (γ c).length)) : ⨂[𝕜] I : S, 𝒜 I.1.1 :=
  ⨂ₜ[𝕜] I : S, ((elems (γ I.1.1) I.1.2).map (u I.1.1)).prod

variable (𝕜) in
omit [Fintype κ] [DecidableEq κ] in
/-- Evaluate the transport tensor with any operators that agree with the ordered
transports on its intervals ([WL] `eq:multilinear-split`, `prop:regrouping`). -/
theorem transportTensor_eq_tprod_of_eq (u : ∀ c, β → 𝒜 c)
    (S : Finset (Σ c, CyclicArc (γ c).length)) (B : ∀ J : Σ c, CyclicArc (γ c).length, 𝒜 J.1)
    (hB : ∀ I : S, B I = ((elems (γ I.1.1) I.1.2).map (u I.1.1)).prod) :
    transportTensor 𝕜 u S = ⨂ₜ[𝕜] I : S, B I :=
  congrArg (PiTensorProduct.tprod 𝕜) (funext hB).symm

variable (𝕜) in
omit [Fintype κ] [DecidableEq κ] in
/-- The transport tensor has projective norm at most one when all path transports
are contractions, in particular for unitary transports ([WL] `eq:multilinear-split`,
`lem:word-norm`). -/
theorem norm_transportTensor_le_one {u : ∀ c, β → 𝒜 c}
    (hu : ∀ c (l : List β), ‖(l.map (u c)).prod‖ ≤ 1)
    (S : Finset (Σ c, CyclicArc (γ c).length)) :
    ‖transportTensor 𝕜 u S‖ ≤ 1 := by
  refine (projectiveSeminorm_tprod_le (𝕜 := 𝕜) _).trans ?_
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hu _ _

variable [DecidableEq Q] in
/-- Fix the transport tensors off the subfamily and evaluate the word at elementary
tensors on it ([WL] `eq:multilinear-split`). -/
private theorem word_fill_tprod (h : IsArcFamily ints 𝔅) (hD : D ⊆ 𝔅)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hτ : ∀ c x y, τ c (x * y) = τ c (y * x)) (u : ∀ c, β → 𝒜 c)
    (m : ∀ W : D, ∀ I : ints W, 𝒜 I.1.1) :
    h.word τ u (fun W ↦ if hW : W.1 ∈ D then tprod 𝕜 (m ⟨W, hW⟩)
      else transportTensor 𝕜 u (ints W)) =
        (h.mono hD).word τ u (fun W ↦ tprod 𝕜 (m W)) := by
  classical
  obtain ⟨B, hkeep, hdrop⟩ := (h.mono hD).exists_intervalOperators (M := 𝒜) m
    fun J ↦ ((elems (γ J.1) J.2).map (u J.1)).prod
  have hsub := biUnion_subset_biUnion_of_subset_left ints hD
  refine Eq.trans ?_ ((h.word_orderedProd (h.mono hD) (isTiling_self h.isDisjointArcs)
    hsub τ hτ u B (fun J _ ↦ hdrop J)).trans ?_)
  · refine congrArg (h.word τ u) (funext fun W ↦ ?_)
    have he (I : ints W) : orderedProd (𝔅.biUnion ints) B I.1 = B I.1 :=
      orderedProd_self h.isDisjointArcs B (mem_biUnion.2 ⟨W, W.2, I.2⟩)
    simp only [he]
    split_ifs with hW
    · exact congrArg (PiTensorProduct.tprod 𝕜) (funext fun I ↦ (hkeep ⟨W, hW⟩ I).symm)
    refine transportTensor_eq_tprod_of_eq 𝕜 u (ints W) B fun I ↦ hdrop I.1 ?_
    intro hI
    obtain ⟨V, hV, hIV⟩ := mem_biUnion.1 hI
    have he := h.pairwiseDisjoint_ints.elim_finset (hD hV) W.2 I.1 hIV I.2
    exact hW (he ▸ hV)
  · exact congrArg ((h.mono hD).word τ u) (funext fun W ↦
      congrArg (PiTensorProduct.tprod 𝕜) (funext (hkeep W)))

/-- **Removal of transport tensors** ([WL] `eq:multilinear-split`). When every member
outside `D` carries the transport tensor, the word equals the word on `D` with its
original insertions, including when those insertions are arbitrary tensors. The continuous
linear functionals `τ c` need only satisfy cyclicity `hτ`. -/
theorem IsArcFamily.word_eq_of_transportTensor (h : IsArcFamily ints 𝔅) (hD : D ⊆ 𝔅)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hτ : ∀ c x y, τ c (x * y) = τ c (y * x)) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ W : Q, ⨂[𝕜] I : ints W, 𝒜 I.1.1)
    (hY : ∀ W ∈ 𝔅, W ∉ D → Y W = transportTensor 𝕜 u (ints W)) :
    h.word τ u (fun W ↦ Y W) = (h.mono hD).word τ u (fun W ↦ Y W) := by
  classical
  -- Restrict to the slots indexed by D, then identify the nested subtype with D.
  let e : D ≃ {W : 𝔅 // W.1 ∈ D} :=
    (Equiv.subtypeSubtypeEquivSubtype (fun hW ↦ hD hW)).symm
  let w := (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id 𝕜)
    (fun W : D ↦ ⨂[𝕜] I : ints W, 𝒜 I.1.1) 𝕜 e).symm
      ((h.word τ u).toMultilinearMap.domDomRestrict (fun W ↦ W.1 ∈ D)
        (fun W ↦ transportTensor 𝕜 u (ints W.1)))
  have hw : w = ((h.mono hD).word τ u).toMultilinearMap :=
    multilinearMap_ext fun m ↦ word_fill_tprod h hD τ hτ u m
  refine Eq.trans ?_ (congr($hw fun W ↦ Y W))
  refine congrArg (h.word τ u) (funext fun W ↦ ?_)
  change Y W = if W.1 ∈ D then Y W else transportTensor 𝕜 u (ints W)
  split_ifs with hW
  · rfl
  · exact hY W W.2 hW

variable [DecidableEq Q] in
/-- **Multilinear split of the word** ([WL] `eq:multilinear-split`). Choose the
insertion `Y` on `D` and the scalar multiple of transport on its complement. The
coefficient is the product of the scalars on that complement. This holds for any continuous
linear functionals `τ c` satisfying cyclicity `hτ`. -/
theorem IsArcFamily.word_smul_transportTensor_add (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hτ : ∀ c x y, τ c (x * y) = τ c (y * x)) (u : ∀ c, β → 𝒜 c)
    (c : Q → 𝕜) (Y : ∀ W : Q, ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    h.word τ u (fun W ↦ c W • transportTensor 𝕜 u (ints W) + Y W) =
      ∑ D : {D // D ∈ 𝔅.powerset}, (∏ W ∈ 𝔅 \ D.1, c W) *
        (h.mono (mem_powerset.1 D.2)).word τ u (fun W ↦ Y W) := by
  -- The multilinear expansion indexes subsets of the subtype of family members.
  let e : {D // D ∈ 𝔅.powerset} ≃ Finset 𝔅 :=
    { toFun D := D.1.subtype (· ∈ 𝔅)
      invFun s := ⟨s.map (Function.Embedding.subtype _),
        mem_powerset.2 fun _ hW ↦ s.property_of_mem_map_subtype hW⟩
      left_inv D := Subtype.ext (subtype_map_of_mem fun _ hW ↦ mem_powerset.1 D.2 hW)
      right_inv s := map_injective (Function.Embedding.subtype _)
        (subtype_map_of_mem fun _ hW ↦ s.property_of_mem_map_subtype hW) }
  let T (W : Q) := transportTensor 𝕜 u (ints W)
  change h.word τ u ((fun W : 𝔅 ↦ c W • T W) + (fun W : 𝔅 ↦ Y W)) = _
  rw [add_comm, ContinuousMultilinearMap.map_add_univ]
  symm
  refine Fintype.sum_equiv e _ _ fun D ↦ ?_
  let Z := D.1.piecewise Y T
  have hZ : h.word τ u (fun W ↦ Z W) = (h.mono (mem_powerset.1 D.2)).word τ u (fun W ↦ Y W) := by
    rw [h.word_eq_of_transportTensor (mem_powerset.1 D.2) τ hτ u Z
      (fun _ _ hW ↦ D.1.piecewise_eq_of_notMem Y T hW)]
    exact congrArg ((h.mono (mem_powerset.1 D.2)).word τ u)
      (funext fun W ↦ D.1.piecewise_eq_of_mem Y T W.2)
  rw [← hZ, sdiff_eq_filter, prod_filter,
    ← prod_coe_sort 𝔅 (fun W ↦ if W ∉ D.1 then c W else 1), ← smul_eq_mul,
    ← ContinuousMultilinearMap.map_smul_univ]
  refine congrArg (h.word τ u) (funext fun W ↦ ?_)
  have he : W ∈ e D ↔ W.1 ∈ D.1 := mem_subtype
  by_cases hW : W.1 ∈ D.1 <;> simp [piecewise, he, Z, hW]

end CoreLean.WilsonLoop
