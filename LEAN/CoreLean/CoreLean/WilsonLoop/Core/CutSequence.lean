module

public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth

/-!
# Sequences of domains made minimal on two sides of a surface

The cut sequence of the chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:chain-sequences`(ii), `eq:cut-sequence`) is "the old sequence made minimal on the two sides of
the surface `∂𝒲₂`": up to an order `p`, its domains are `Ω_i ∩ (Ω_i(A) ∪ Ω_i(B))`, with the domains
`Ω_i(A)`, `Ω_i(B)` of the minimal sequences of two sets (`def:minimal-sequence`), and above `p`
they are those of the sequence.  This file builds it from two general operations on sequences of
domains, the union and the splice, and proves that it is a sequence of domains with the block
size `M_c` and the separation `27` when the domains above `p` lie deep in `A` (the proof of
`lem:chain-sequences`(i)).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.union`: the union `Ω_j ∪ Ω'_j` of two sequences of domains.
* `CoreLean.WilsonLoop.DomainSeq.splice`: a sequence up to an order `p`, another one above `p`.
* `CoreLean.WilsonLoop.cutΩ`: the domains `Ω_i ∩ (Ω_i(A) ∪ Ω_i(B))`, `i ≤ p`, and `Ω_i`, `i > p`.
* `CoreLean.WilsonLoop.DomainSeq.cutSeq`: the same as a sequence of domains with the block size
  `M_c` and the separation `27`: the intersection of the sequence with the union of the minimal
  sequences of `A` and `B` of the order `p`, spliced at `p` with the sequence itself.

## Main statements

* `CoreLean.WilsonLoop.cutΩ_empty`, `CoreLean.WilsonLoop.DomainSeq.cutSeq_empty_Ω`: made minimal on
  one set `A`, the domains are `Ω_i ∩ Ω_{min(i,p)}(A)`.
* `CoreLean.WilsonLoop.mem_cutΩ_of_distGE`: a point of `Ω_i`, `i ≤ p`, at the distance
  `ρ_p = 2 (27 + L) M_c a_{p-1}` (`Scales.minimalDepthBound`) from `Aᶜ` or from `Bᶜ` lies in the
  cut domain (the remark after `def:minimal-sequence`; `lem:chain-sequences`(ii)).
* `CoreLean.WilsonLoop.DomainSeq.distGE_compl_cutΩ_self`: the separation at the order `p`, the
  one place where the cut domains are not those of the two operations.
* `CoreLean.WilsonLoop.cutΩ_inter_left`, `cutΩ_inter_right`: for disjoint `A`, `B`, the part of
  the cut domains in `A` is that of the domains made minimal on `A` alone.

## Implementation notes

* `cutΩ` is defined for any family `Ω` of sets, so that the cut domains of a family which is a
  sequence of domains only under hypotheses are defined without them; `cutSeq` takes a
  `DomainSeq`.
* The hypothesis on the domains above `p` is that `Ω_{p+1}` lies at the distance
  `ρ_p + 27 M_c a_p + 1` from `Aᶜ` (in the chain, `Ω''_{h+1}` lies at the distance
  `M R_{h+1} a_{h+1}` from `∂𝒲₂`, on the side `A = 𝒴`).  The roles of `A` and `B` are not
  symmetric there; with `B = ∅` the construction is the outer part of the cut sequence.
* `DomainSeq.union` and `DomainSeq.splice` belong next to `DomainSeq.inter` (`Core/Sequence.lean`);
  they are here because about a thousand modules import that file.

## References

* Core, `def:chain-sequences`, `eq:cut-sequence`, `lem:chain-sequences` and its proof,
  `def:minimal-sequence` and the remark after it.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R R₂ : ℕ}

/-! ### Union and splice of sequences of domains -/

/-- **The union of two sequences of domains** `Ω_j ∪ Ω'_j`, with the same block size and
separation: the complement of the union is the intersection of the complements, so that each
`Ω_{j+1}`, `Ω'_{j+1}` is separated from it by its own sequence. -/
def union (D₁ D₂ : DomainSeq S e he R) : DomainSeq S e he R where
  Ω j := D₁.Ω j ∪ D₂.Ω j
  Ω_zero := by rw [D₁.Ω_zero, D₂.Ω_zero, union_self]
  Ω_succ_subset j := union_subset_union (D₁.Ω_succ_subset j) (D₂.Ω_succ_subset j)
  Ω_eq_empty j hj := by rw [D₁.Ω_eq_empty j hj, D₂.Ω_eq_empty j hj, union_self]
  isUnion j hj := (D₁.isUnion j hj).union (D₂.isUnion j hj)
  sep j hj hjk := by
    intro x hx y hy
    rw [compl_union, mem_inter] at hx
    rcases mem_union.1 hy with hy | hy
    exacts [D₁.sep j hj hjk x hx.1 y hy, D₂.sep j hj hjk x hx.2 y hy]

@[simp]
theorem union_Ω (D₁ D₂ : DomainSeq S e he R) (j : ℕ) : (D₁.union D₂).Ω j = D₁.Ω j ∪ D₂.Ω j :=
  rfl

/-- **A sequence of domains up to an order `p`, another one above `p`**: a sequence of domains
with the separation `R ≤ R₂` if the domain `Ω'_{p+1}` of the second lies in the domain `Ω_p` of
the first and at a distance greater than `R M a_p` from its complement. -/
def splice (D₁ : DomainSeq S e he R) (D₂ : DomainSeq S e he R₂) (hR : R ≤ R₂) (p : ℕ)
    (hsub : D₂.Ω (p + 1) ⊆ D₁.Ω p)
    (hsep : DistGE (R * S.L ^ e * S.L ^ p + 1) (D₁.Ω p)ᶜ (D₂.Ω (p + 1))) :
    DomainSeq S e he R where
  Ω i := if i ≤ p then D₁.Ω i else D₂.Ω i
  Ω_zero := by simp [D₁.Ω_zero]
  Ω_succ_subset i := by
    rcases lt_trichotomy i p with h | rfl | h
    · simp only [show i + 1 ≤ p by omega, h.le, ↓reduceIte]
      exact D₁.Ω_succ_subset i
    · simp only [show ¬i + 1 ≤ i by omega, le_refl, ↓reduceIte]
      exact hsub
    · simp only [show ¬i + 1 ≤ p by omega, show ¬i ≤ p by omega, ↓reduceIte]
      exact D₂.Ω_succ_subset i
  Ω_eq_empty i hi := by
    split_ifs
    exacts [D₁.Ω_eq_empty i hi, D₂.Ω_eq_empty i hi]
  isUnion i hi := by
    split_ifs
    exacts [D₁.isUnion i hi, D₂.isUnion i hi]
  sep i hi hik := by
    rcases lt_trichotomy i p with h | rfl | h
    · simp only [show i + 1 ≤ p by omega, h.le, ↓reduceIte]
      exact D₁.sep i hi hik
    · simp only [show ¬i + 1 ≤ i by omega, le_refl, ↓reduceIte]
      exact hsep
    · simp only [show ¬i + 1 ≤ p by omega, show ¬i ≤ p by omega, ↓reduceIte]
      exact (D₂.sep i hi hik).mono (by gcongr) Subset.rfl Subset.rfl

section Splice

variable {D₁ : DomainSeq S e he R} {D₂ : DomainSeq S e he R₂} {hR : R ≤ R₂} {p : ℕ}
  {hsub : D₂.Ω (p + 1) ⊆ D₁.Ω p}
  {hsep : DistGE (R * S.L ^ e * S.L ^ p + 1) (D₁.Ω p)ᶜ (D₂.Ω (p + 1))}

theorem splice_Ω_of_le {i : ℕ} (hi : i ≤ p) : (D₁.splice D₂ hR p hsub hsep).Ω i = D₁.Ω i :=
  ite_eq_left hi

theorem splice_Ω_of_gt {i : ℕ} (hi : p < i) : (D₁.splice D₂ hR p hsub hsep).Ω i = D₂.Ω i :=
  ite_eq_right (by omega)

end Splice

end DomainSeq

variable {S : Scales} {eMc M₁ : ℕ}

/-! ### The cut domains -/

variable (S eMc M₁) in
/-- **The domains made minimal on two sets** (Core, `def:chain-sequences`(ii),
`eq:cut-sequence`): `Ω_i ∩ (Ω_i(A) ∪ Ω_i(B))` for `i ≤ p`, with the domains of the minimal
sequences of `A` and `B` (block size `M_c = L^{eMc}`, first distance `M₁`), and `Ω_i` for
`i > p`. -/
noncomputable def cutΩ (Ω : ℕ → Finset (Site S.size)) (A B : Finset (Site S.size)) (p i : ℕ) :
    Finset (Site S.size) :=
  if i ≤ p then Ω i ∩ (minimalDomain S eMc M₁ A i ∪ minimalDomain S eMc M₁ B i) else Ω i

variable {Ω : ℕ → Finset (Site S.size)} {A B : Finset (Site S.size)} {p : ℕ}

theorem cutΩ_of_le {i : ℕ} (hi : i ≤ p) :
    cutΩ S eMc M₁ Ω A B p i = Ω i ∩ (minimalDomain S eMc M₁ A i ∪ minimalDomain S eMc M₁ B i) :=
  ite_eq_left hi

theorem cutΩ_of_gt {i : ℕ} (hi : p < i) : cutΩ S eMc M₁ Ω A B p i = Ω i :=
  ite_eq_right (by omega)

/-- The two sets play the same role in the cut domains. -/
theorem cutΩ_comm : cutΩ S eMc M₁ Ω A B p = cutΩ S eMc M₁ Ω B A p := by
  funext i
  unfold cutΩ
  rw [union_comm]

/-- The cut domains lie in the domains. -/
theorem cutΩ_subset (i : ℕ) : cutΩ S eMc M₁ Ω A B p i ⊆ Ω i := by
  unfold cutΩ
  split_ifs
  exacts [inter_subset_left, Subset.rfl]

theorem cutΩ_zero (h : Ω 0 = univ) : cutΩ S eMc M₁ Ω A B p 0 = univ := by
  simp [cutΩ_of_le (Nat.zero_le _), h]

/-- **The part of the cut domains in `A`** is the part in `A` of the domains made minimal on `A`
alone, for disjoint `A` and `B` and `i ≥ 1`: `Ω_i(B) ⊂ B` misses `A`. -/
theorem cutΩ_inter_left (hAB : Disjoint A B) {i : ℕ} (hi : 1 ≤ i) :
    cutΩ S eMc M₁ Ω A B p i ∩ A = cutΩ S eMc M₁ Ω A ∅ p i ∩ A := by
  rcases le_or_gt i p with h | h
  · rw [cutΩ_of_le h, cutΩ_of_le h, minimalDomain_empty hi, union_empty]
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨⟨hx, hxA | hxB⟩, hA⟩
      · exact ⟨⟨hx, hxA⟩, hA⟩
      · exact absurd hA (disjoint_right.1 hAB (minimalDomain_subset hi hxB))
    · rintro ⟨⟨hx, hxA⟩, hA⟩
      exact ⟨⟨hx, .inl hxA⟩, hA⟩
  · rw [cutΩ_of_gt h, cutΩ_of_gt h]

/-- **The part of the cut domains in `B`** is the part in `B` of the domains made minimal on `B`
alone, for disjoint `A` and `B` and `i ≥ 1`. -/
theorem cutΩ_inter_right (hAB : Disjoint A B) {i : ℕ} (hi : 1 ≤ i) :
    cutΩ S eMc M₁ Ω A B p i ∩ B = cutΩ S eMc M₁ Ω ∅ B p i ∩ B := by
  rw [cutΩ_comm, cutΩ_inter_left hAB.symm hi, cutΩ_comm]

/-- **The domains made minimal on one set** (Core, `eq:hole-sequence`; the sequence of
`lem:join-plaquettes`): with `B = ∅`, if the domains above `p` lie in `Ω_p(A)`, the cut domains
are `Ω_i ∩ Ω_{min(i,p)}(A)` (`DomainSeq.joinSeq`). -/
theorem cutΩ_empty (h : ∀ i, p < i → Ω i ⊆ minimalDomain S eMc M₁ A p) (i : ℕ) :
    cutΩ S eMc M₁ Ω A ∅ p i = Ω i ∩ minimalDomain S eMc M₁ A (min i p) := by
  rcases le_or_gt i p with hi | hi
  · rw [cutΩ_of_le hi, min_eq_left hi]
    obtain _ | i := i
    · simp
    · rw [minimalDomain_empty (Nat.succ_pos i), union_empty]
  · rw [cutΩ_of_gt hi, min_eq_right hi.le, eq_comm, inter_eq_left]
    exact h i hi

/-- The domains made minimal on `A` alone lie in `A` from the order `1` on, if the domains
above `p` do. -/
theorem cutΩ_empty_subset (h : ∀ i, p < i → Ω i ⊆ A) {i : ℕ} (hi : 1 ≤ i) :
    cutΩ S eMc M₁ Ω A ∅ p i ⊆ A := by
  rcases le_or_gt i p with hip | hip
  · rw [cutΩ_of_le hip, minimalDomain_empty hi, union_empty]
    exact inter_subset_right.trans (minimalDomain_subset hi)
  · rw [cutΩ_of_gt hip]
    exact h i hip

/-- **The points far from the two complements lie in the cut domains** (the remark after
`def:minimal-sequence`; Core, `lem:chain-sequences`(ii)): for `i ≤ p` and `M₁ ≤ M_c`, a point of
`Ω_i` at the distance `ρ_p = 2 (27 + L) M_c a_{p-1}` from `Aᶜ` or from `Bᶜ` lies in the cut
domain. -/
theorem mem_cutΩ_of_distGE (hM₁ : M₁ ≤ S.L ^ eMc) (hfit : eMc + p ≤ S.mT + S.k) {i : ℕ}
    (hi : i ≤ p) {x : Site S.size} (hx : x ∈ Ω i)
    (hd : DistGE (S.minimalDepthBound eMc p) Aᶜ {x} ∨
      DistGE (S.minimalDepthBound eMc p) Bᶜ {x}) :
    x ∈ cutΩ S eMc M₁ Ω A B p i := by
  have hD := S.minimalDepthBound_mono (eMc := eMc) hi
  have hfit' : eMc + i ≤ S.mT + S.k := by omega
  rw [cutΩ_of_le hi]
  refine mem_inter.2 ⟨hx, ?_⟩
  rcases hd with hd | hd
  · exact mem_union_left _ (subset_minimalDomain_of_distGE_two_mul hM₁ hfit'
      (hd.mono hD Subset.rfl Subset.rfl) (mem_singleton_self x))
  · exact mem_union_right _ (subset_minimalDomain_of_distGE_two_mul hM₁ hfit'
      (hd.mono hD Subset.rfl Subset.rfl) (mem_singleton_self x))

/-! ### The cut sequence -/

namespace DomainSeq

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- `Ω_{p+1}` lies in the cut domain of the order `p`, if it lies at the distance `ρ_p` from
`Aᶜ`: then `Ω_{p+1} ⊂ Ω_p(A)`. -/
theorem subset_cutΩ_self (hM₁ : M₁ ≤ S.L ^ eMc) (heMc : eMc ≤ e) (hp : p ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc p) Aᶜ (D.Ω (p + 1))) :
    D.Ω (p + 1) ⊆ cutΩ S eMc M₁ D.Ω A B p p := by
  rw [cutΩ_of_le le_rfl]
  exact subset_inter (D.Ω_succ_subset _)
    ((subset_minimalDomain_of_distGE_two_mul hM₁ (by omega) hA).trans subset_union_left)

/-- **The separation at the order `p`** (Core, the proof of `lem:chain-sequences`(i), the case
`i = h`): if the separation `R M` of the sequence is at least `27 M_c` and `Ω_{p+1}` lies at the
distance `ρ_p + 27 M_c a_p + 1` from `Aᶜ`, then every point within `27 M_c a_p` of `Ω_{p+1}` is at
the distance `ρ_p` from `Aᶜ`, hence in `Ω_p(A)`, and `Ω_{p+1}` is at a distance greater than
`27 M_c a_p` from the complement of the cut domain of the order `p`. -/
theorem distGE_compl_cutΩ_self (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hM₁ : M₁ ≤ S.L ^ eMc)
    (heMc : eMc ≤ e) (hp : p ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc p + (27 * S.L ^ eMc * S.L ^ p + 1)) Aᶜ (D.Ω (p + 1))) :
    DistGE (27 * S.L ^ eMc * S.L ^ p + 1) (cutΩ S eMc M₁ D.Ω A B p p)ᶜ (D.Ω (p + 1)) := by
  intro x hx y hy
  rw [mem_compl, cutΩ_of_le le_rfl] at hx
  by_cases hxO : x ∈ D.Ω p
  · have hxA : x ∉ minimalDomain S eMc M₁ A p := fun h' ↦
      hx (mem_inter.2 ⟨hxO, mem_union_left _ h'⟩)
    exact DistGE.compl_of_forall_distGE_mem
      (fun w hw ↦ subset_minimalDomain_of_distGE_two_mul hM₁ (by omega) hw
        (mem_singleton_self w)) hA x (mem_compl.2 hxA) y hy
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
      subst h0; exact hxO (D.Ω_zero ▸ mem_univ x)
    have hpk : p < S.k := lt_of_le_of_ne hp fun hk ↦ by
      subst hk; rw [D.Ω_eq_empty _ (Nat.lt_add_one _)] at hy; exact notMem_empty _ hy
    refine (D.sep p hp1 hpk).mono ?_ Subset.rfl Subset.rfl x (mem_compl.2 hxO) y hy
    have := Nat.mul_le_mul_right (S.L ^ p) hR
    omega

/-- **The sequence made minimal on two sets** (Core, `def:chain-sequences`(ii), and
`lem:chain-sequences`(i) for the cut sequence): a sequence of domains with the block size
`M_c ≤ M` and the separation `27`, if the separation `R M` of the sequence is at least `27 M_c`,
`M₁ ≤ M_c`, and `Ω_{p+1}` lies at the distance `ρ_p + 27 M_c a_p + 1` from `Aᶜ`.  It is the
intersection of the sequence with the union of the minimal sequences of `A` and `B` of the order
`p`, spliced at `p` with the sequence regarded with the block size `M_c` (`DomainSeq.reblock`); its
domains are `cutΩ` (`cutSeq_Ω`). -/
noncomputable def cutSeq (M₁ : ℕ) (A B : Finset (Site S.size)) (p : ℕ)
    (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hM₁ : M₁ ≤ S.L ^ eMc) (heMc : eMc ≤ e) (hp : p ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc p + (27 * S.L ^ eMc * S.L ^ p + 1)) Aᶜ (D.Ω (p + 1))) :
    DomainSeq S eMc (heMc.trans he) 27 :=
  letI I := D.inter ((minimalSeq S eMc M₁ A (heMc.trans he) p hp).union
    (minimalSeq S eMc M₁ B (heMc.trans he) p hp)) (heMc.trans he) heMc le_rfl hR le_rfl
  have hI : I.Ω p = cutΩ S eMc M₁ D.Ω A B p p := by
    simp [I, cutΩ_of_le le_rfl, minimalSeq_Ω_of_le le_rfl]
  have h27 : 27 ≤ R * S.L ^ (e - eMc) := by
    have h := hR
    rw [← reblock_mul_pow S heMc] at h
    exact Nat.le_of_mul_le_mul_right h (pow_pos S.L_pos _)
  (I.splice (D.reblock eMc heMc) h27 p
      (hI ▸ D.subset_cutΩ_self hM₁ heMc hp (hA.mono (Nat.le_add_right _ _) Subset.rfl Subset.rfl))
      (hI ▸ D.distGE_compl_cutΩ_self hR hM₁ heMc hp hA)).copy (cutΩ S eMc M₁ D.Ω A B p)
    (funext fun i ↦ by
      rcases le_or_gt i p with h | h
      · rw [splice_Ω_of_le h, cutΩ_of_le h]
        simp [I, minimalSeq_Ω_of_le h]
      · rw [splice_Ω_of_gt h, cutΩ_of_gt h, reblock_Ω])

@[simp]
theorem cutSeq_Ω (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hM₁ : M₁ ≤ S.L ^ eMc) (heMc : eMc ≤ e)
    (hp : p ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc p + (27 * S.L ^ eMc * S.L ^ p + 1)) Aᶜ (D.Ω (p + 1))) :
    (D.cutSeq M₁ A B p hR hM₁ heMc hp hA).Ω = cutΩ S eMc M₁ D.Ω A B p :=
  rfl

/-- **The cut sequence on one set** (Core, `eq:hole-sequence`): made minimal on `A` alone, the
domains are `Ω_i ∩ Ω_{min(i,p)}(A)`, `Ω_{p+1}` lying in `Ω_p(A)` (`subset_cutΩ_self`).  For
`p ≥ 1` it is the sequence of `lem:join-plaquettes` (`DomainSeq.cutSeq_empty_eq_joinSeq`). -/
theorem cutSeq_empty_Ω (hR : 27 * S.L ^ eMc ≤ R * S.L ^ e) (hM₁ : M₁ ≤ S.L ^ eMc)
    (heMc : eMc ≤ e) (hp : p ≤ S.k)
    (hA : DistGE (S.minimalDepthBound eMc p + (27 * S.L ^ eMc * S.L ^ p + 1)) Aᶜ (D.Ω (p + 1)))
    (i : ℕ) :
    (D.cutSeq M₁ A ∅ p hR hM₁ heMc hp hA).Ω i = D.Ω i ∩ minimalDomain S eMc M₁ A (min i p) :=
  cutΩ_empty (fun _ hi ↦ (D.Ω_anti hi).trans (subset_minimalDomain_of_distGE_two_mul hM₁
    (by omega) (hA.mono (Nat.le_add_right _ _) Subset.rfl Subset.rfl))) i

end DomainSeq

end WilsonLoop

end CoreLean
