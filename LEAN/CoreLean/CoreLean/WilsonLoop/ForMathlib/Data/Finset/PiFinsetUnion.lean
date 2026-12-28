module

public import Mathlib.Data.Finset.Pi

/-!
# Functions on a union of finite sets

`Equiv.piFinsetUnion` glues a function on `s` and a function on `t`, for disjoint `s` and `t`, into
a function on `s ∪ t`; its inverse is the pair of the restrictions
(`Equiv.piFinsetUnion_symm_apply`).  Along an equation `A = P ∪ I` it is
`Equiv.piFinsetUnionSplit`, and `Function.piFinsetUnionSkew` replaces the values on `I` by values
on another set `O`, computed from the values on `P` and on `I`, and keeps those on `P`: the map of
a step of a chain of changes of variables on finitely many variables
(`MeasureTheory.Measure.isChangeOfVariables_piFinsetUnionSkew`).

## Main definitions

* `Equiv.piFinsetUnionSplit`: a function on `A = P ∪ I` as the pair of its restrictions to `P` and
  to `I`.
* `Function.piFinsetUnionSkew`: the values on `I` replaced by values on `O`.

## Main statements

* `Equiv.piFinsetUnion_symm_apply`: the inverse of `Equiv.piFinsetUnion`.
* `Function.injOn_piFinsetUnionSkew`: the map is injective where the replacements are.
* `Function.piFinsetUnionSkew_piFinsetUnionSplit_symm_of_eq`: a function on `P ∪ O` is the
  image of its values on `P` glued to any values on `I` which the replacement sends to its values
  on `O`.

A Mathlib candidate, next to `Equiv.piFinsetUnion_left` and `Equiv.piFinsetUnion_right` in
`Mathlib/Data/Finset/Basic.lean` (it needs `Finset.restrict₂`, from `Mathlib/Data/Finset/Pi.lean`).
-/

@[expose] public section

namespace Equiv

variable {ι : Type*} [DecidableEq ι] (α : ι → Type*) {s t : Finset ι}

/-- The inverse of `Equiv.piFinsetUnion` is the pair of the restrictions. -/
@[simp]
theorem piFinsetUnion_symm_apply (h : Disjoint s t) (v : (i : ↥(s ∪ t)) → α i) :
    (piFinsetUnion α h).symm v =
      (Finset.restrict₂ Finset.subset_union_left v,
        Finset.restrict₂ Finset.subset_union_right v) := by
  rw [symm_apply_eq]
  ext ⟨i, hi⟩
  rcases Finset.mem_union.1 hi with h' | h'
  · rw [piFinsetUnion_left _ _ h']; rfl
  · rw [piFinsetUnion_right _ _ h']; rfl

variable {α} {A P I : Finset ι}

/-- **A function on `A = P ∪ I` as the pair of its restrictions to `P` and to `I`**, for disjoint
`P` and `I`: `(Equiv.piFinsetUnion α hPI).symm` along `A = P ∪ I` (`piFinsetUnionSplit_eq`). -/
def piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ((i : ↥A) → α i) ≃ ((i : ↥P) → α i) × ((i : ↥I) → α i) where
  toFun v := (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
    Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v)
  invFun q i := if h : (i : ι) ∈ P then q.1 ⟨i.1, h⟩ else
    q.2 ⟨i.1, (Finset.mem_union.1 (hA.le i.2)).resolve_left h⟩
  left_inv v := by
    funext i
    by_cases h : i.1 ∈ P <;> simp [h, Finset.restrict₂]
  right_inv q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [Finset.restrict₂, i.2]
    · simp [Finset.restrict₂, Finset.disjoint_right.1 hPI i.2]

@[simp]
theorem piFinsetUnionSplit_apply (hA : A = P ∪ I) (hPI : Disjoint P I) (v : (i : ↥A) → α i) :
    piFinsetUnionSplit hA hPI v = (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
      Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) :=
  rfl

theorem piFinsetUnionSplit_symm_apply_of_mem_left (hA : A = P ∪ I) (hPI : Disjoint P I)
    (q : ((i : ↥P) → α i) × ((i : ↥I) → α i)) {i : ι} (hi : i ∈ P) (hiA : i ∈ A) :
    (piFinsetUnionSplit hA hPI).symm q ⟨i, hiA⟩ = q.1 ⟨i, hi⟩ :=
  dite_eq_left hi

theorem piFinsetUnionSplit_symm_apply_of_mem_right (hA : A = P ∪ I) (hPI : Disjoint P I)
    (q : ((i : ↥P) → α i) × ((i : ↥I) → α i)) {i : ι} (hi : i ∈ I) (hiA : i ∈ A) :
    (piFinsetUnionSplit hA hPI).symm q ⟨i, hiA⟩ = q.2 ⟨i, hi⟩ :=
  dite_eq_right (Finset.disjoint_right.1 hPI hi)

theorem piFinsetUnionSplit_eq (hPI : Disjoint P I) :
    (piFinsetUnionSplit rfl hPI : ((i : ↥(P ∪ I)) → α i) ≃ _) = (piFinsetUnion α hPI).symm :=
  Equiv.ext fun v ↦ (piFinsetUnion_symm_apply α hPI v).symm

end Equiv

namespace Function

open Equiv

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} {A A' P I O : Finset ι}

/-- **Some of finitely many values replaced by others**: a function on `A = P ∪ I` becomes a
function on `A' = P ∪ O`; the values on `P` are kept, and those on `O` are `ψ p x`, `p` and `x` the
values on `P` and on `I`.  It is the map of a step of a chain of changes of variables on finitely
many variables (`MeasureTheory.Measure.isChangeOfVariables_piFinsetUnionSkew`). -/
def piFinsetUnionSkew (hA : A = P ∪ I) (hA' : A' = P ∪ O) (hPI : Disjoint P I)
    (hPO : Disjoint P O) (ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i) :
    ((i : ↥A) → α i) → (i : ↥A') → α i :=
  (piFinsetUnionSplit hA' hPO).symm ∘ (fun q ↦ (q.1, ψ q.1 q.2)) ∘ piFinsetUnionSplit hA hPI

variable {hA : A = P ∪ I} {hA' : A' = P ∪ O} {hPI : Disjoint P I} {hPO : Disjoint P O}
  {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}

theorem piFinsetUnionSkew_apply_of_mem_left (v : (i : ↥A) → α i) {i : ι} (hi : i ∈ P)
    (hiA : i ∈ A) (hiA' : i ∈ A') :
    piFinsetUnionSkew hA hA' hPI hPO ψ v ⟨i, hiA'⟩ = v ⟨i, hiA⟩ :=
  piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hi _

theorem piFinsetUnionSkew_apply_of_mem_right (v : (i : ↥A) → α i) {i : ι} (hi : i ∈ O)
    (hiA' : i ∈ A') :
    piFinsetUnionSkew hA hA' hPI hPO ψ v ⟨i, hiA'⟩ =
      ψ (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v)
        (Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ⟨i, hi⟩ :=
  piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hi _

/-- **The replacement at the values `p` on `P` and `x` on `I`** gives the values `p` on `P` and
`ψ p x` on `O`. -/
theorem piFinsetUnionSkew_piFinsetUnionSplit_symm (q : ((i : ↥P) → α i) × ((i : ↥I) → α i)) :
    piFinsetUnionSkew hA hA' hPI hPO ψ ((piFinsetUnionSplit hA hPI).symm q) =
      (piFinsetUnionSplit hA' hPO).symm (q.1, ψ q.1 q.2) := by
  simp only [piFinsetUnionSkew, comp_apply, apply_symm_apply]

/-- **A function on `A'` is the replacement of a function on `A`** if its values on `O` are those
of `ψ` at its values on `P` and some values `x` on `I`: of the function with these values on `P`
and `x` on `I`. -/
theorem piFinsetUnionSkew_piFinsetUnionSplit_symm_of_eq (v : (i : ↥A') → α i)
    (x : (i : ↥I) → α i)
    (h : ψ (piFinsetUnionSplit hA' hPO v).1 x = (piFinsetUnionSplit hA' hPO v).2) :
    piFinsetUnionSkew hA hA' hPI hPO ψ
      ((piFinsetUnionSplit hA hPI).symm ((piFinsetUnionSplit hA' hPO v).1, x)) = v := by
  rw [piFinsetUnionSkew_piFinsetUnionSplit_symm, h, Prod.mk.eta, symm_apply_apply]

/-- **The replacement is injective where the replacements are**: on the preimage of `D` under the
split, if the maps `ψ p` are injective on the sections of `D`. -/
theorem injOn_piFinsetUnionSkew {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))}
    (hinj : ∀ p, Set.InjOn (ψ p) (Prod.mk p ⁻¹' D)) :
    Set.InjOn (piFinsetUnionSkew hA hA' hPI hPO ψ) (piFinsetUnionSplit hA hPI ⁻¹' D) := by
  intro v hv w hw h
  have h' := congrArg (piFinsetUnionSplit hA' hPO) h
  simp only [piFinsetUnionSkew, comp_apply, apply_symm_apply, Prod.mk.injEq] at h'
  refine (piFinsetUnionSplit hA hPI).injective (Prod.ext h'.1 ?_)
  have hv' : (piFinsetUnionSplit hA hPI v).2 ∈ Prod.mk (piFinsetUnionSplit hA hPI v).1 ⁻¹' D := hv
  have hw' : (piFinsetUnionSplit hA hPI w).2 ∈ Prod.mk (piFinsetUnionSplit hA hPI v).1 ⁻¹' D := by
    rw [Set.mem_preimage, h'.1]; exact hw
  exact hinj _ hv' hw' (by rw [h'.2, h'.1])

end Function
