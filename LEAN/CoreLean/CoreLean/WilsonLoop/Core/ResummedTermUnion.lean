module

public import CoreLean.WilsonLoop.Core.FluctuationActivities

/-!
# The integrand of a union of separated parts — `lem:fluctuation-identity`(iii)

The proof of the Core's `lem:fluctuation-identity`(iii)
(`Continuum Limit Drafts/BALABAN_CORE.tex`) splits a union `Z₀` of cubes into the parts `Z₀ⁱ` in
the linked classes of `Z`: "a domain `Y ∈ 𝐃` is connected and lies in one `Z₀ⁱ`, a bond of `P`
has both ends in one `Z₀ⁱ`, and a set `D_G ⊂ Z₀` lies in one linked class.  So the pairs
`(𝐃, P)` with `Z₀(𝐃, P) = Z₀` are the unions of the pairs `(𝐃ᵢ, Pᵢ)` with `Z₀(𝐃ᵢ, Pᵢ) = Z₀ⁱ` for
the data with the marked factors of `𝔊(Cⁱ)`, and `𝖥(Z₀; A) = ⊗ᵢ 𝖥_{𝔊(Cⁱ)}(Z₀ⁱ; A)`, since
`𝒳 = ⊗ᵢ 𝒳_{𝔊(Cⁱ)}` and the other factors are products over the bonds and the domains.  The set
`S₀(Z₀)` is the disjoint union of the sets `S₀(Z₀ⁱ)`."

This file proves these statements for two parts and a continuous bilinear map `J` in the place of
`⊗`, on any type of cubes.

## Main definitions

* `FluctuationGeometry.IsSeparated K Z₁ Z₂`: `Z₁` and `Z₂` are disjoint, and every domain and
  every bond with its cubes in `Z₁ ∪ Z₂` has them in one of the two.

## Main statements

* `FluctuationGeometry.IsSeparated.bondsIn_union`, `FluctuationGeometry.IsProper.disjoint_bondsIn`:
  `S₀(Z₁ ∪ Z₂)` is the disjoint union of `S₀(Z₁)` and `S₀(Z₂)`.
* `FluctuationGeometry.IsSeparated.pairSum_union`: **the pairs `(𝐃, P)` with
  `Z₀(𝐃, P) = Z₁ ∪ Z₂` are the unions of the pairs of the two parts**, as an identity of sums.
* `FluctuationData.pairTerm_union`: the term of a union of pairs is `J` of the terms.
* `FluctuationData.resummedTerm_union`: **`𝖥(Z₁ ∪ Z₂; A) = J(𝖥₁(Z₁; A), 𝖥₂(Z₂; A))`**.

## Implementation notes

* **The marks of the two parts** are given by an equivalence `e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊`, with the sets
  `D_G` of the marks of `𝔊₁` in `Z₁` and those of `𝔊₂` in `Z₂`; the data of the parts are
  `D.comapMarks (e ∘ Sum.inl)` and `D.comapMarks (e ∘ Sum.inr)`.  The Core's subsets
  `𝔊(Cⁱ) ⊆ 𝔊` are the case of a subset and its complement (`Equiv.Set.sumCompl`); the equivalence
  lets the statement be applied again to the data of a part, without subsets of subsets.
* **The tensor product** of the Core is a continuous bilinear `J` with
  `m x = J (m₁ x|𝔊₁) (m₂ x|𝔊₂)`: the product `⊗_C` over all the classes is obtained by applying the
  statement repeatedly, and no tensor product of a family of spaces is formed.
* **`IsSeparated` has no clause on the marks**: where the marks enter, they are split by `e`.

## References

* Core, `lem:fluctuation-identity`(iii), `def:fluctuation-activities`(ii), `eq:mayer-resummed`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Separated parts -/

namespace FluctuationGeometry

variable {T ι 𝔊 Q : Type*} [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)

/-- **Separated parts** of the cube geometry (Core, the proof of `lem:fluctuation-identity`(iii):
"a domain `Y ∈ 𝐃` is connected and lies in one `Z₀ⁱ`, a bond of `P` has both ends in one
`Z₀ⁱ`"): `Z₁` and `Z₂` are disjoint, and every domain and every bond whose cubes lie in
`Z₁ ∪ Z₂` has them in `Z₁` or in `Z₂`.  For the Core's grids, unions of cubes whose centres
`Z'₁`, `Z'₂` lie in unions of cubes of the coarser grid which share no cube and no wall are
separated (`FluctuationGeometry.IsConnected.isSeparated`, `Core/ActivityPairUnion.lean`). -/
structure IsSeparated (Z₁ Z₂ : Finset Q) : Prop where
  /-- The two parts have no cube in common. -/
  disjoint : Disjoint Z₁ Z₂
  /-- A domain in `Z₁ ∪ Z₂` lies in one of the parts. -/
  domainCubes_subset : ∀ y, K.domainCubes y ⊆ Z₁ ∪ Z₂ →
    K.domainCubes y ⊆ Z₁ ∨ K.domainCubes y ⊆ Z₂
  /-- A bond with both ends in `Z₁ ∪ Z₂` has them in one of the parts. -/
  endCubes_subset : ∀ b, K.endCubes b ⊆ Z₁ ∪ Z₂ → K.endCubes b ⊆ Z₁ ∨ K.endCubes b ⊆ Z₂

variable {K} {Z₁ Z₂ A B : Finset Q}

namespace IsSeparated

/-- Separation is symmetric. -/
protected theorem symm (h : K.IsSeparated Z₁ Z₂) : K.IsSeparated Z₂ Z₁ :=
  ⟨h.disjoint.symm, fun y hy ↦ (h.domainCubes_subset y (union_comm Z₁ Z₂ ▸ hy)).symm,
    fun b hb ↦ (h.endCubes_subset b (union_comm Z₁ Z₂ ▸ hb)).symm⟩

/-- A union of cubes in `A ∪ B` which lies in the part `Z₁` lies in `A`, for `B` in the other
part. -/
theorem subset_left {X : Finset Q} (h : K.IsSeparated Z₁ Z₂) (hB : B ⊆ Z₂) (hX : X ⊆ A ∪ B)
    (hXZ : X ⊆ Z₁) : X ⊆ A :=
  (h.disjoint.mono hXZ hB).left_le_of_le_sup_right hX

/-- **Subsets of separated parts are separated.** -/
theorem mono (h : K.IsSeparated Z₁ Z₂) (hA : A ⊆ Z₁) (hB : B ⊆ Z₂) : K.IsSeparated A B where
  disjoint := h.disjoint.mono hA hB
  domainCubes_subset y hy :=
    (h.domainCubes_subset y (hy.trans (union_subset_union hA hB))).imp (h.subset_left hB hy)
      (h.symm.subset_left hA (union_comm A B ▸ hy))
  endCubes_subset b hb :=
    (h.endCubes_subset b (hb.trans (union_subset_union hA hB))).imp (h.subset_left hB hb)
      (h.symm.subset_left hA (union_comm A B ▸ hb))

/-- Separation does not read the marks. -/
theorem comapMarks {𝔊' : Type*} (h : K.IsSeparated Z₁ Z₂) (f : 𝔊' → 𝔊) :
    (K.comapMarks f).IsSeparated Z₁ Z₂ :=
  ⟨h.disjoint, h.domainCubes_subset, h.endCubes_subset⟩

/-- **`S₀(Z₁ ∪ Z₂) = S₀(Z₁) ∪ S₀(Z₂)`** for separated parts (Core, the proof of
`lem:fluctuation-identity`(iii): "the set `S₀(Z₀)` is the disjoint union of the sets
`S₀(Z₀ⁱ)`"; the union is disjoint by `IsProper.disjoint_bondsIn`). -/
theorem bondsIn_union [Fintype T] [DecidableEq T] (h : K.IsSeparated Z₁ Z₂) :
    K.bondsIn (Z₁ ∪ Z₂) = K.bondsIn Z₁ ∪ K.bondsIn Z₂ := by
  ext b
  simp only [mem_bondsIn, mem_union]
  exact ⟨h.endCubes_subset b, fun hb ↦ hb.elim (fun hb ↦ hb.trans subset_union_left)
    fun hb ↦ hb.trans subset_union_right⟩

end IsSeparated

/-- **The bonds in disjoint unions of cubes are disjoint**, every bond having its ends in
cubes. -/
theorem IsProper.disjoint_bondsIn [Fintype T] (hK : K.IsProper) (h : Disjoint Z₁ Z₂) :
    Disjoint (K.bondsIn Z₁) (K.bondsIn Z₂) :=
  disjoint_left.2 fun b hb₁ hb₂ ↦ by
    obtain ⟨c, hc⟩ := hK.endCubes_nonempty b
    exact disjoint_left.1 h (mem_bondsIn.1 hb₁ hc) (mem_bondsIn.1 hb₂ hc)

/-! ### Families of unions of cubes in two disjoint parts -/

section Families

variable {α : Type*} [DecidableEq α] {c : α → Finset Q} {s s₁ s₂ : Finset α}

omit [DecidableEq Q] [DecidableEq α] in
/-- Members with nonempty cubes in two disjoint parts are distinct. -/
private theorem disjoint_of_forall_subset (hc : ∀ x, (c x).Nonempty) (hd : Disjoint Z₁ Z₂)
    (h₁ : ∀ x ∈ s₁, c x ⊆ Z₁) (h₂ : ∀ x ∈ s₂, c x ⊆ Z₂) : Disjoint s₁ s₂ :=
  disjoint_left.2 fun x hx₁ hx₂ ↦ by
    obtain ⟨q, hq⟩ := hc x
    exact disjoint_left.1 hd (h₁ x hx₁ hq) (h₂ x hx₂ hq)

/-- The members of `s₁ ∪ s₂` in the part `Z₁` are those of `s₁`, for `s₁` in `Z₁` and `s₂` in the
disjoint part `Z₂`, the cubes of the members being nonempty. -/
private theorem filter_union_of_forall_subset (hc : ∀ x, (c x).Nonempty) (hd : Disjoint Z₁ Z₂)
    (h₁ : ∀ x ∈ s₁, c x ⊆ Z₁) (h₂ : ∀ x ∈ s₂, c x ⊆ Z₂) :
    {x ∈ s₁ ∪ s₂ | c x ⊆ Z₁} = s₁ := by
  ext x
  simp only [mem_filter, mem_union]
  refine ⟨fun ⟨hx, hxZ⟩ ↦ hx.resolve_right fun hx₂ ↦ ?_, fun hx ↦ ⟨Or.inl hx, h₁ x hx⟩⟩
  obtain ⟨q, hq⟩ := hc x
  exact disjoint_left.1 hd (hxZ hq) (h₂ x hx₂ hq)

/-- A family whose members lie in one of two parts is the union of its members in each. -/
private theorem filter_union_filter_of_forall (h : ∀ x ∈ s, c x ⊆ Z₁ ∨ c x ⊆ Z₂) :
    {x ∈ s | c x ⊆ Z₁} ∪ {x ∈ s | c x ⊆ Z₂} = s := by
  rw [filter_union_right]
  exact filter_eq_self.2 h

end Families

/-! ### The sets `Y₀(𝐃)` and `Z₀(𝐃, P)` of a splitting of the marks -/

/-- A pair `(𝐃, P)` of domains and of bonds in a part `Z₁` which contains the marked sets has
`Z₀(𝐃, P) ⊆ Z₁`. -/
theorem pairUnion_subset [Fintype 𝔊] {𝒟 : Finset ι} {P : Finset T}
    (hG : ∀ x, K.markedCubes x ⊆ Z₁) (h𝒟 : ∀ y ∈ 𝒟, K.domainCubes y ⊆ Z₁)
    (hP : ∀ b ∈ P, K.endCubes b ⊆ Z₁) : K.pairUnion 𝒟 P ⊆ Z₁ :=
  union_subset (union_subset (biUnion_subset.2 h𝒟) (biUnion_subset.2 fun x _ ↦ hG x))
    (biUnion_subset.2 hP)

section Split

variable [Fintype 𝔊] {𝔊₁ 𝔊₂ : Type*} [Fintype 𝔊₁] [Fintype 𝔊₂] (e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊)
  [DecidableEq ι] [DecidableEq T]

omit [DecidableEq T] in
/-- **`Y₀(𝐃₁ ∪ 𝐃₂) = Y₀(𝐃₁) ∪ Y₀(𝐃₂)`**, with `D^# = D^#(𝔊₁) ∪ D^#(𝔊₂)` for a splitting
`𝔊 ≃ 𝔊₁ ⊕ 𝔊₂` of the marks. -/
theorem baseUnion_union (K : FluctuationGeometry T ι 𝔊 Q) (𝒟₁ 𝒟₂ : Finset ι) :
    K.baseUnion (𝒟₁ ∪ 𝒟₂) =
      (K.comapMarks (e ∘ Sum.inl)).baseUnion 𝒟₁ ∪ (K.comapMarks (e ∘ Sum.inr)).baseUnion 𝒟₂ := by
  ext q
  simp only [mem_baseUnion, mem_union, e.surjective.exists, Sum.exists, comapMarks_markedCubes,
    Function.comp_apply, comapMarks_domainCubes]
  constructor
  · rintro (⟨y, hy | hy, hq⟩ | hq | hq)
    exacts [Or.inl (Or.inl ⟨y, hy, hq⟩), Or.inr (Or.inl ⟨y, hy, hq⟩), Or.inl (Or.inr hq),
      Or.inr (Or.inr hq)]
  · rintro ((⟨y, hy, hq⟩ | hq) | ⟨y, hy, hq⟩ | hq)
    exacts [Or.inl ⟨y, Or.inl hy, hq⟩, Or.inr (Or.inl hq), Or.inl ⟨y, Or.inr hy, hq⟩,
      Or.inr (Or.inr hq)]

/-- **`Z₀(𝐃₁ ∪ 𝐃₂, P₁ ∪ P₂) = Z₀(𝐃₁, P₁) ∪ Z₀(𝐃₂, P₂)`**, for a splitting of the marks. -/
theorem pairUnion_union (K : FluctuationGeometry T ι 𝔊 Q) (𝒟₁ 𝒟₂ : Finset ι)
    (B₁ B₂ : Finset T) :
    K.pairUnion (𝒟₁ ∪ 𝒟₂) (B₁ ∪ B₂) =
      (K.comapMarks (e ∘ Sum.inl)).pairUnion 𝒟₁ B₁ ∪
        (K.comapMarks (e ∘ Sum.inr)).pairUnion 𝒟₂ B₂ := by
  rw [pairUnion, baseUnion_union e, union_biUnion, pairUnion, pairUnion, union_union_union_comm]
  rfl

variable {e} [Fintype T] [Fintype ι]

/-- **The pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₁ ∪ Z₂` are the unions of the pairs of the two parts**
(Core, the proof of `lem:fluctuation-identity`(iii): "the pairs `(𝐃, P)` with `Z₀(𝐃, P) = Z₀` are
the unions of the pairs `(𝐃ᵢ, Pᵢ)` with `Z₀(𝐃ᵢ, Pᵢ) = Z₀ⁱ` for the data with the marked factors of
`𝔊(Cⁱ)`"), as an identity of sums over the pairs (`pairSum`): for separated parts of a proper
geometry and a splitting of the marks with the marked sets of `𝔊₁` in `Z₁` and those of `𝔊₂` in
`Z₂`, the map `((𝐃₁, P₁), (𝐃₂, P₂)) ↦ (𝐃₁ ∪ 𝐃₂, P₁ ∪ P₂)` is a bijection from the pairs of pairs of
the parts onto the pairs of `Z₁ ∪ Z₂`. -/
theorem IsSeparated.pairSum_union (hK : K.IsProper) (hZ : K.IsSeparated Z₁ Z₂)
    (h₁ : ∀ i, K.markedCubes (e (.inl i)) ⊆ Z₁) (h₂ : ∀ j, K.markedCubes (e (.inr j)) ⊆ Z₂)
    {M : Type*} [AddCommMonoid M] (f : Finset ι → Finset T → M) :
    K.pairSum f (Z₁ ∪ Z₂) =
      (K.comapMarks (e ∘ Sum.inl)).pairSum (fun 𝒟₁ B₁ ↦
        (K.comapMarks (e ∘ Sum.inr)).pairSum (fun 𝒟₂ B₂ ↦ f (𝒟₁ ∪ 𝒟₂) (B₁ ∪ B₂)) Z₂) Z₁ := by
  simp only [pairSum_def]
  set K₁ := K.comapMarks (e ∘ Sum.inl)
  set K₂ := K.comapMarks (e ∘ Sum.inr)
  have hd := hZ.disjoint
  -- the cubes of the domains and of the bonds of a pair of a part lie in the part
  have hsub₁ : ∀ {p : Finset ι × Finset T}, K₁.pairUnion p.1 p.2 = Z₁ →
      (∀ y ∈ p.1, K.domainCubes y ⊆ Z₁) ∧ ∀ b ∈ p.2, K.endCubes b ⊆ Z₁ := fun hp ↦
    ⟨fun y hy ↦ hp ▸ (K₁.domainCubes_subset_baseUnion hy).trans (K₁.baseUnion_subset_pairUnion _ _),
      fun b hb ↦ hp ▸ K₁.endCubes_subset_pairUnion hb⟩
  have hsub₂ : ∀ {p : Finset ι × Finset T}, K₂.pairUnion p.1 p.2 = Z₂ →
      (∀ y ∈ p.1, K.domainCubes y ⊆ Z₂) ∧ ∀ b ∈ p.2, K.endCubes b ⊆ Z₂ := fun hp ↦
    ⟨fun y hy ↦ hp ▸ (K₂.domainCubes_subset_baseUnion hy).trans (K₂.baseUnion_subset_pairUnion _ _),
      fun b hb ↦ hp ▸ K₂.endCubes_subset_pairUnion hb⟩
  rw [← sum_product']
  symm
  refine sum_nbij' (fun q ↦ (q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2))
    (fun p ↦ (({y ∈ p.1 | K.domainCubes y ⊆ Z₁}, {b ∈ p.2 | K.endCubes b ⊆ Z₁}),
      ({y ∈ p.1 | K.domainCubes y ⊆ Z₂}, {b ∈ p.2 | K.endCubes b ⊆ Z₂})))
    ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · -- a union of pairs of the parts is a pair of the union
    rintro ⟨p₁, p₂⟩ hq
    simp only [mem_product, mem_pairsOf] at hq ⊢
    obtain ⟨⟨hB₁, hp₁⟩, hB₂, hp₂⟩ := hq
    refine ⟨union_subset (fun b hb ↦ ?_) fun b hb ↦ ?_, by rw [pairUnion_union e, hp₁, hp₂]⟩
    · have hb' := mem_outerBonds.1 (hB₁ hb)
      rw [mem_outerBonds, baseUnion_union e]
      exact fun h ↦ hb' (hZ.subset_left (hp₂ ▸ K₂.baseUnion_subset_pairUnion _ _) h
        ((hsub₁ hp₁).2 b hb))
    · have hb' := mem_outerBonds.1 (hB₂ hb)
      rw [mem_outerBonds, baseUnion_union e, union_comm]
      exact fun h ↦ hb' (hZ.symm.subset_left (hp₁ ▸ K₁.baseUnion_subset_pairUnion _ _) h
        ((hsub₂ hp₂).2 b hb))
  · -- the parts of a pair of the union are pairs of the parts
    rintro ⟨𝒟, P⟩ hp
    simp only [mem_pairsOf] at hp
    obtain ⟨hB, hp⟩ := hp
    have h𝒟 : ∀ y ∈ 𝒟, K.domainCubes y ⊆ Z₁ ∨ K.domainCubes y ⊆ Z₂ := fun y hy ↦
      hZ.domainCubes_subset y (hp ▸ (K.domainCubes_subset_baseUnion hy).trans
        (K.baseUnion_subset_pairUnion _ _))
    have hP : ∀ b ∈ P, K.endCubes b ⊆ Z₁ ∨ K.endCubes b ⊆ Z₂ := fun b hb ↦
      hZ.endCubes_subset b (hp ▸ K.endCubes_subset_pairUnion hb)
    have hu := pairUnion_union e K {y ∈ 𝒟 | K.domainCubes y ⊆ Z₁} {y ∈ 𝒟 | K.domainCubes y ⊆ Z₂}
      {b ∈ P | K.endCubes b ⊆ Z₁} {b ∈ P | K.endCubes b ⊆ Z₂}
    rw [filter_union_filter_of_forall h𝒟, filter_union_filter_of_forall hP, hp] at hu
    have hs₁ : K₁.pairUnion {y ∈ 𝒟 | K.domainCubes y ⊆ Z₁} {b ∈ P | K.endCubes b ⊆ Z₁} ⊆ Z₁ :=
      pairUnion_subset (K := K₁) h₁ (fun y hy ↦ (mem_filter.1 hy).2) fun b hb ↦ (mem_filter.1 hb).2
    have hs₂ : K₂.pairUnion {y ∈ 𝒟 | K.domainCubes y ⊆ Z₂} {b ∈ P | K.endCubes b ⊆ Z₂} ⊆ Z₂ :=
      pairUnion_subset (K := K₂) h₂ (fun y hy ↦ (mem_filter.1 hy).2) fun b hb ↦ (mem_filter.1 hb).2
    have hout : ∀ b ∈ P, ∀ X : Finset Q, X ⊆ K.baseUnion 𝒟 → ¬K.endCubes b ⊆ X :=
      fun b hb X h hb' ↦ mem_outerBonds.1 (hB hb) (hb'.trans h)
    have hbase : K.baseUnion 𝒟 = K₁.baseUnion {y ∈ 𝒟 | K.domainCubes y ⊆ Z₁} ∪
        K₂.baseUnion {y ∈ 𝒟 | K.domainCubes y ⊆ Z₂} := by
      rw [← baseUnion_union e, filter_union_filter_of_forall h𝒟]
    simp only [mem_product, mem_pairsOf]
    exact ⟨⟨fun b hb ↦ mem_outerBonds.2 (hout b (mem_filter.1 hb).1 _ (hbase ▸ subset_union_left)),
        hs₁.antisymm fun q hq ↦ (mem_union.1 (hu ▸ mem_union_left Z₂ hq)).resolve_right
          fun hq₂ ↦ disjoint_left.1 hd hq (hs₂ hq₂)⟩,
      fun b hb ↦ mem_outerBonds.2 (hout b (mem_filter.1 hb).1 _ (hbase ▸ subset_union_right)),
        hs₂.antisymm fun q hq ↦ (mem_union.1 (hu ▸ mem_union_right Z₁ hq)).resolve_left
          fun hq₁ ↦ disjoint_right.1 hd hq (hs₁ hq₁)⟩
  · -- the parts of a union of pairs of the parts are the pairs
    rintro ⟨p₁, p₂⟩ hq
    simp only [mem_product, mem_pairsOf] at hq
    obtain ⟨⟨-, hp₁⟩, -, hp₂⟩ := hq
    obtain ⟨hy₁, hb₁⟩ := hsub₁ hp₁
    obtain ⟨hy₂, hb₂⟩ := hsub₂ hp₂
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact filter_union_of_forall_subset hK.domainCubes_nonempty hd hy₁ hy₂
    · exact filter_union_of_forall_subset hK.endCubes_nonempty hd hb₁ hb₂
    · simpa only [union_comm p₁.1] using
        filter_union_of_forall_subset hK.domainCubes_nonempty hd.symm hy₂ hy₁
    · simpa only [union_comm p₁.2] using
        filter_union_of_forall_subset hK.endCubes_nonempty hd.symm hb₂ hb₁
  · -- a pair of the union is the union of its parts
    rintro ⟨𝒟, P⟩ hp
    simp only [mem_pairsOf] at hp
    obtain ⟨-, hp⟩ := hp
    exact Prod.ext (filter_union_filter_of_forall fun y hy ↦ hZ.domainCubes_subset y
        (hp ▸ (K.domainCubes_subset_baseUnion hy).trans (K.baseUnion_subset_pairUnion _ _)))
      (filter_union_filter_of_forall fun b hb ↦ hZ.endCubes_subset b
        (hp ▸ K.endCubes_subset_pairUnion hb))

end Split

end FluctuationGeometry

/-! ### The integrand of a union of separated parts -/

namespace FluctuationData

variable {T F P ι 𝔊 Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype 𝔊] [DecidableEq Q]
  [DecidableEq T] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  {𝔊₁ 𝔊₂ : Type*} [Fintype 𝔊₁] [Fintype 𝔊₂] {e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊} {E₁ E₂ E' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {D : FluctuationData T F P ι 𝔊 E}
  {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'}
  {m₁ : ContinuousMultilinearMap ℂ (fun i : 𝔊₁ ↦ E (e (.inl i))) E₁}
  {m₂ : ContinuousMultilinearMap ℂ (fun j : 𝔊₂ ↦ E (e (.inr j))) E₂} {J : E₁ →L[ℂ] E₂ →L[ℂ] E'}
  {Z₁ Z₂ : Finset Q}

/-- **The term of a union of pairs of separated parts** (Core, the proof of
`lem:fluctuation-identity`(iii): "`𝒳 = ⊗ᵢ 𝒳_{𝔊(Cⁱ)}` and the other factors are products over the
bonds and the domains"): for pairs `(𝐃₁, P₁)` in `Z₁` and `(𝐃₂, P₂)` in `Z₂`, the term of
`(𝐃₁ ∪ 𝐃₂, P₁ ∪ P₂)` in `eq:mayer-resummed` is `J` of the terms of the two pairs for the data
with the marked factors of each part. -/
theorem pairTerm_union [DecidableEq ι] (hK : K.IsProper) (hZ : K.IsSeparated Z₁ Z₂)
    (hm : ∀ x, m x = J (m₁ fun i ↦ x (e (.inl i))) (m₂ fun j ↦ x (e (.inr j)))) (l : P)
    {𝒟₁ 𝒟₂ : Finset ι} {B₁ B₂ : Finset T}
    (hp₁ : (K.comapMarks (e ∘ Sum.inl)).pairUnion 𝒟₁ B₁ ⊆ Z₁)
    (hp₂ : (K.comapMarks (e ∘ Sum.inr)).pairUnion 𝒟₂ B₂ ⊆ Z₂) (A : T → F) :
    D.pairTerm K m l (𝒟₁ ∪ 𝒟₂) (B₁ ∪ B₂) A =
      J ((D.comapMarks (e ∘ Sum.inl)).pairTerm (K.comapMarks (e ∘ Sum.inl)) m₁ l 𝒟₁ B₁ A)
        ((D.comapMarks (e ∘ Sum.inr)).pairTerm (K.comapMarks (e ∘ Sum.inr)) m₂ l 𝒟₂ B₂ A) := by
  set K₁ := K.comapMarks (e ∘ Sum.inl)
  set K₂ := K.comapMarks (e ∘ Sum.inr)
  have hd := hZ.disjoint
  have hb₁ := (K₁.baseUnion_subset_pairUnion 𝒟₁ B₁).trans hp₁
  have hb₂ := (K₂.baseUnion_subset_pairUnion 𝒟₂ B₂).trans hp₂
  have h𝒟 : Disjoint 𝒟₁ 𝒟₂ := FluctuationGeometry.disjoint_of_forall_subset
    hK.domainCubes_nonempty hd (fun y hy ↦ (K₁.domainCubes_subset_baseUnion hy).trans hb₁)
    fun y hy ↦ (K₂.domainCubes_subset_baseUnion hy).trans hb₂
  have hB : Disjoint B₁ B₂ := FluctuationGeometry.disjoint_of_forall_subset
    hK.endCubes_nonempty hd (fun b hb ↦ (K₁.endCubes_subset_pairUnion hb).trans hp₁)
    fun b hb ↦ (K₂.endCubes_subset_pairUnion hb).trans hp₂
  have hS : K.bondsIn (K.baseUnion (𝒟₁ ∪ 𝒟₂)) =
      K.bondsIn (K₁.baseUnion 𝒟₁) ∪ K.bondsIn (K₂.baseUnion 𝒟₂) := by
    rw [FluctuationGeometry.baseUnion_union e]
    exact (hZ.mono hb₁ hb₂).bondsIn_union
  have hSd : Disjoint (K.bondsIn (K₁.baseUnion 𝒟₁)) (K.bondsIn (K₂.baseUnion 𝒟₂)) :=
    hK.disjoint_bondsIn (hd.mono hb₁ hb₂)
  have hχ : D.cutoffFactor K (𝒟₁ ∪ 𝒟₂) (B₁ ∪ B₂) A =
      (D.comapMarks (e ∘ Sum.inl)).cutoffFactor K₁ 𝒟₁ B₁ A *
        (D.comapMarks (e ∘ Sum.inr)).cutoffFactor K₂ 𝒟₂ B₂ A := by
    simp only [cutoffFactor, hS, prod_union hSd, prod_union hB, card_union_of_disjoint hB, pow_add]
    simp only [comapMarks_cutoff, show K₁.bondsIn = K.bondsIn from rfl,
      show K₂.bondsIn = K.bondsIn from rfl]
    ring
  have hM : D.mayerTerm l (𝒟₁ ∪ 𝒟₂) A = (D.comapMarks (e ∘ Sum.inl)).mayerTerm l 𝒟₁ A *
      (D.comapMarks (e ∘ Sum.inr)).mayerTerm l 𝒟₂ A := by
    simp only [mayerTerm_eq_prod, prod_union h𝒟, comapMarks_potential]
  rw [pairTerm_def, pairTerm_def, pairTerm_def, hχ, hM, hm]
  simp only [map_smul, _root_.smul_apply, smul_smul, comapMarks_marked,
    Function.comp_apply]
  congr 1
  push_cast
  ring

variable [Fintype ι]

/-- **`𝖥(Z₁ ∪ Z₂; A) = J(𝖥₁(Z₁; A), 𝖥₂(Z₂; A))`** (Core, the proof of
`lem:fluctuation-identity`(iii): "`𝖥(Z₀; A) = ⊗ᵢ 𝖥_{𝔊(Cⁱ)}(Z₀ⁱ; A)`, with the functions
`eq:mayer-resummed` of this data"): for separated parts `Z₁`, `Z₂` of a proper geometry, a
splitting `𝔊 ≃ 𝔊₁ ⊕ 𝔊₂` of the marks with the sets `D_G` of the marks of `𝔊₁` in `Z₁` and those of
`𝔊₂` in `Z₂`, and `𝒳 = J(𝒳₁, 𝒳₂)` (`m x = J (m₁ x|𝔊₁) (m₂ x|𝔊₂)`), the function `𝖥` of the union
is `J` of the functions `𝖥` of the parts for the data with the marked factors of `𝔊₁` and of
`𝔊₂`, at every field. -/
theorem resummedTerm_union (hK : K.IsProper) (hZ : K.IsSeparated Z₁ Z₂)
    (h₁ : ∀ i, K.markedCubes (e (.inl i)) ⊆ Z₁) (h₂ : ∀ j, K.markedCubes (e (.inr j)) ⊆ Z₂)
    (hm : ∀ x, m x = J (m₁ fun i ↦ x (e (.inl i))) (m₂ fun j ↦ x (e (.inr j)))) (l : P)
    (A : T → F) :
    D.resummedTerm K m l (Z₁ ∪ Z₂) A =
      J ((D.comapMarks (e ∘ Sum.inl)).resummedTerm (K.comapMarks (e ∘ Sum.inl)) m₁ l Z₁ A)
        ((D.comapMarks (e ∘ Sum.inr)).resummedTerm (K.comapMarks (e ∘ Sum.inr)) m₂ l Z₂ A) := by
  classical
  rw [resummedTerm, hZ.pairSum_union hK h₁ h₂, resummedTerm, ← J.flip_apply,
    FluctuationGeometry.map_pairSum]
  refine FluctuationGeometry.pairSum_congr fun 𝒟₁ B₁ _ hp₁ ↦ ?_
  rw [J.flip_apply, resummedTerm, FluctuationGeometry.map_pairSum]
  exact FluctuationGeometry.pairSum_congr fun 𝒟₂ B₂ _ hp₂ ↦
    pairTerm_union hK hZ hm l hp₁.subset hp₂.subset A

end FluctuationData

end CoreLean.WilsonLoop
