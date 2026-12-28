module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Chains of maps

A chain of maps `f m : X (m + 1) → X m` has the composites `Φ m = f m ∘ ⋯ ∘ f (N - 1) : X N → X m`,
`m ≤ N` (`Function.chainComp`).  Given domains `D m ⊆ X (m + 1)` of the steps, the points of `X N`
whose images pass through the domains of the steps `m, …, N - 1` form the domain of the chain from
`m` (`Function.chainDomain`); on it the composite is injective if the steps are injective on their
domains (`Function.injOn_chain`).  These are the chains of changes of variables of
`MeasureTheory.Measure.isChangeOfVariables_chain`.

## Main definitions

* `Function.chainComp`: the composites of a chain of maps.
* `Function.chainDomain`: the points whose images pass through the domains of the steps.

## Main statements

* `Function.chainComp_self`, `Function.chainComp_of_lt`: the recursion of the composites.
* `Function.chainDomain_of_lt`: the recursion of the domains.
* `Function.injOn_chain`: a chain of injective maps is injective on its domain.
* `Function.apply_mem_of_mem_chainDomain`: sets which the steps pull back on their domains hold
  along the chain.
* `Function.subset_image_chainDomain`: sets which every step reaches from points of its domain
  in the next set lie in the image of the domain of the chain.
-/

@[expose] public section

open Set

namespace Function

variable {X : ℕ → Type*} {N : ℕ} {f : ∀ m, X (m + 1) → X m} {D : ∀ m, Set (X (m + 1))}
  {Φ : ∀ m, X N → X m}

/-- **The composites of a chain of maps** `f m : X (m + 1) → X m`: the identity of `X N` at `N`,
and `f m ∘ chainComp f N (m + 1)` below `N` (`chainComp_self`, `chainComp_of_lt`); a constant above
`N`, where there is no composite. -/
def chainComp [∀ m, Inhabited (X m)] (f : ∀ m, X (m + 1) → X m) (N m : ℕ) : X N → X m :=
  if _h : m < N then f m ∘ chainComp f N (m + 1)
  else if h' : m = N then cast (congrArg X h'.symm) else fun _ ↦ default
termination_by N - m

@[simp]
theorem chainComp_self [∀ m, Inhabited (X m)] (f : ∀ m, X (m + 1) → X m) (N : ℕ) :
    chainComp f N N = id := by
  rw [chainComp, dite_eq_right (lt_irrefl N), dite_eq_left rfl]
  rfl

theorem chainComp_of_lt [∀ m, Inhabited (X m)] (f : ∀ m, X (m + 1) → X m) {N m : ℕ}
    (h : m < N) : chainComp f N m = f m ∘ chainComp f N (m + 1) := by
  rw [chainComp, dite_eq_left h]

/-- **The domain of a chain from `m`**: the points `x` with `Φ (k + 1) x ∈ D k` for `m ≤ k < N`,
whose images pass through the domains of the steps `m, …, N - 1`. -/
def chainDomain (Φ : ∀ m, X N → X m) (D : ∀ m, Set (X (m + 1))) (m : ℕ) : Set (X N) :=
  {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k}

@[simp]
theorem mem_chainDomain {m : ℕ} {x : X N} :
    x ∈ chainDomain Φ D m ↔ ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k :=
  Iff.rfl

@[simp]
theorem chainDomain_self : chainDomain Φ D N = univ := by
  simp [chainDomain]

theorem chainDomain_of_lt {m : ℕ} (hm : m < N) :
    chainDomain Φ D m = Φ (m + 1) ⁻¹' D m ∩ chainDomain Φ D (m + 1) := by
  ext x
  simp only [mem_chainDomain, mem_inter_iff, mem_preimage, Finset.mem_Ico]
  refine ⟨fun h ↦ ⟨h m ⟨le_rfl, hm⟩, fun k hk ↦ h k ⟨by omega, hk.2⟩⟩, fun h k hk ↦ ?_⟩
  rcases hk.1.eq_or_lt with rfl | hlt
  · exact h.1
  · exact h.2 k ⟨hlt, hk.2⟩

/-- **A chain of injective maps is injective** on its domain. -/
theorem injOn_chain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hinj : ∀ m < N, InjOn (f m) (D m)) {m : ℕ} (hm : m ≤ N) :
    InjOn (Φ m) (chainDomain Φ D m) := by
  induction hm using Nat.decreasingInduction with
  | self => rw [hΦN]; exact injective_id.injOn
  | of_succ m hmN ih =>
    rw [chainDomain_of_lt hmN, hΦ m hmN]
    intro x hx y hy h
    exact ih hx.2 hy.2 (hinj m hmN hx.1 hy.1 h)

/-- **A family of sets lifted along the chain lies in the images of the domains**: if every point
of `A m`, `m < N`, is the image under the step `f m` of a point of its domain `D m` which lies in
`A (m + 1)`, then every point of `A m`, `m ≤ N`, is the image under the composite `Φ m` of a point
of the domain of the chain from `m`. -/
theorem subset_image_chainDomain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    {A : ∀ m, Set (X m)} (hA : ∀ m < N, ∀ y ∈ A m, ∃ x ∈ D m ∩ A (m + 1), f m x = y) {m : ℕ}
    (hm : m ≤ N) : A m ⊆ Φ m '' chainDomain Φ D m := by
  induction hm using Nat.decreasingInduction with
  | self => rw [hΦN, chainDomain_self, image_id]; exact subset_univ _
  | of_succ m hmN ih =>
    intro y hy
    obtain ⟨x, ⟨hxD, hxA⟩, rfl⟩ := hA m hmN y hy
    obtain ⟨z, hz, rfl⟩ := ih hxA
    refine ⟨z, ?_, by rw [hΦ m hmN, comp_apply]⟩
    rw [chainDomain_of_lt hmN]
    exact ⟨hxD, hz⟩

/-- **A family of sets which the steps pull back holds along the chain**: if a point of the domain
`D m` of the step `m < N` lies in `A (m + 1)` whenever its image under `f m` lies in `A m`, then a
point of the domain of the chain from `k` whose image under `Φ k` lies in `A k` has its images under
`Φ m` in `A m`, `k ≤ m ≤ N`. -/
theorem apply_mem_of_mem_chainDomain (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1)) {A : ∀ m, Set (X m)}
    (hA : ∀ m < N, ∀ x ∈ D m, f m x ∈ A m → x ∈ A (m + 1)) {k : ℕ} {x : X N}
    (hx : x ∈ chainDomain Φ D k) (hk : Φ k x ∈ A k) {m : ℕ} (hkm : k ≤ m) (hm : m ≤ N) :
    Φ m x ∈ A m := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ m hkm ih =>
    have hmN : m < N := by omega
    refine hA m hmN _ (hx m (Finset.mem_Ico.2 ⟨hkm, hmN⟩)) ?_
    rw [← comp_apply (f := f m), ← hΦ m hmN]
    exact ih hmN.le

end Function
