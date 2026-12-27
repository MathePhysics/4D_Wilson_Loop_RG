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

end Function
