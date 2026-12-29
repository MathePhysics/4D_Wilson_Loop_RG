module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Finset.Update
public import Mathlib.Logic.Function.DependsOn

/-!
# Functions which depend on some of the variables: updates and piecewise points

Mathlib's `DependsOn f s` says that `f : (Π i, α i) → β` reads only the variables of `s`.  This
file adds what follows from it at the points which change some of the variables:

* `DependsOn.apply_update_of_notMem`: changing a variable outside `s` does not change `f`;
  `DependsOn.update_diff`: `x ↦ f (update x i y)` reads only `s \ {i}` (the `Set` version of
  Mathlib's `DependsOn.update`, which takes a `Finset`);
* `DependsOn.apply_piecewise`: `f (t.piecewise x y) = f y` when `t` is disjoint from `s`;
  `dependsOn_piecewise`, `dependsOn_comp_piecewise`: `x ↦ t.piecewise x y`, and any function of
  it, reads only `t`;
* `dependsOn_apply`: the value at `i` reads only `i`; `DependsOn.precomp`: a function which
  reads only `s` of a pointwise function of the variables;
* `DependsOn.comp`, `DependsOn.comp₂`: functions of functions which read only `s`;
  `DependsOn.mul`, `DependsOn.add`, `dependsOn_finsetProd`, `dependsOn_finsetSum`: products and
  sums; `dependsOn_pi`: a family of such functions; `DependsOn.ite`: definitions by cases.

They serve the expansion in parameters of the Balaban Core (`lem:parameter-expansion`,
`lem:fluctuation-identity`(iii)), whose factors read only the parameters of their classes.

A Mathlib candidate, for `Mathlib/Logic/Function/DependsOn.lean`.
-/

@[expose] public section

open Function Set

variable {ι : Type*} {α : ι → Type*} {β γ δ : Type*} {f : (Π i, α i) → β} {s : Set ι}

/-- **The value at `i` reads only `i`.** -/
theorem dependsOn_apply (i : ι) : DependsOn (fun x : Π i, α i ↦ x i) {i} :=
  fun _ _ h ↦ h i rfl

/-- **A function which reads only `s`, of a pointwise function of the variables, reads only
`s`.** -/
theorem DependsOn.precomp {α' : ι → Type*} (hf : DependsOn f s) (g : ∀ i, α' i → α i) :
    DependsOn (fun x ↦ f fun i ↦ g i (x i)) s :=
  fun _ _ h ↦ hf fun i hi ↦ congrArg (g i) (h i hi)

/-- A function of a function which reads only `s` reads only `s`. -/
theorem DependsOn.comp (hf : DependsOn f s) (k : β → γ) : DependsOn (fun x ↦ k (f x)) s :=
  fun _ _ h ↦ congrArg k (hf h)

/-- A function of two functions which read only `s` reads only `s`. -/
theorem DependsOn.comp₂ {g : (Π i, α i) → γ} (hf : DependsOn f s) (hg : DependsOn g s)
    (op : β → γ → δ) : DependsOn (fun x ↦ op (f x) (g x)) s :=
  fun _ _ h ↦ congrArg₂ op (hf h) (hg h)

/-- A product of two functions which read only `s` reads only `s`. -/
@[to_additive /-- A sum of two functions which read only `s` reads only `s`. -/]
theorem DependsOn.mul [Mul β] {g : (Π i, α i) → β} (hf : DependsOn f s) (hg : DependsOn g s) :
    DependsOn (fun x ↦ f x * g x) s :=
  hf.comp₂ hg (· * ·)

/-- A finite product of functions which read only `s` reads only `s`. -/
@[to_additive /-- A finite sum of functions which read only `s` reads only `s`. -/]
theorem dependsOn_finsetProd [CommMonoid β] {κ : Type*} (t : Finset κ)
    {f : κ → (Π i, α i) → β} (hf : ∀ k ∈ t, DependsOn (f k) s) :
    DependsOn (fun x ↦ ∏ k ∈ t, f k x) s :=
  fun _ _ h ↦ Finset.prod_congr rfl fun k hk ↦ hf k hk h

/-- **A family of functions which read only `s`, as one function with values in the functions on
the parameters, reads only `s`**; so does every function of the family, an integral over the
parameter for instance (`DependsOn.comp`). -/
theorem dependsOn_pi {κ : Type*} {f : κ → (Π i, α i) → β} (hf : ∀ k, DependsOn (f k) s) :
    DependsOn (fun x k ↦ f k x) s :=
  fun _ _ h ↦ funext fun k ↦ hf k h

/-- **A function defined by cases on a condition, all of which read only `s`, reads only `s`.** -/
theorem DependsOn.ite {p : (Π i, α i) → Prop} [DecidablePred p] {g : (Π i, α i) → β}
    (hp : DependsOn p s) (hf : DependsOn f s) (hg : DependsOn g s) :
    DependsOn (fun x ↦ if p x then f x else g x) s := by
  intro x y h
  have hpxy : p x ↔ p y := Iff.of_eq (hp h)
  by_cases hx : p x
  · simp only [hx, hpxy.1 hx, ite_true, hf h]
  · simp only [hx, mt hpxy.2 hx, ite_false, hg h]

section Update

variable [DecidableEq ι]

/-- **Changing a variable which `f` does not read does not change `f`.** -/
theorem DependsOn.apply_update_of_notMem (hf : DependsOn f s) {i : ι} (hi : i ∉ s)
    (x : Π i, α i) (y : α i) : f (Function.update x i y) = f x :=
  hf fun _ hj ↦ update_of_ne (by rintro rfl; exact hi hj) _ _

/-- If one replaces the variable `i`, then `f` no longer depends on it: the `Set` version of
`DependsOn.update`. -/
theorem DependsOn.update_diff (hf : DependsOn f s) (i : ι) (y : α i) :
    DependsOn (fun x ↦ f (Function.update x i y)) (s \ {i}) := by
  simp_rw [update_eq_updateFinset]
  simpa using hf.updateFinset (t := {i}) _

end Update

section Piecewise

variable {t : Finset ι} [∀ j, Decidable (j ∈ t)]

/-- **At a point which takes the values of `y` on `s`, `f` takes the value at `y`**: if `t` is
disjoint from `s`, then `f (t.piecewise x y) = f y`. -/
theorem DependsOn.apply_piecewise (hf : DependsOn f s) (ht : Disjoint s ↑t) (x y : Π i, α i) :
    f (t.piecewise x y) = f y :=
  hf fun _ hi ↦ Finset.piecewise_eq_of_notMem _ _ _ fun hit ↦ ht.ne_of_mem hi hit rfl

/-- **`x ↦ t.piecewise x y` reads only the variables of `t`.** -/
theorem dependsOn_piecewise (y : Π i, α i) : DependsOn (fun x : Π i, α i ↦ t.piecewise x y) ↑t :=
  fun x x' h ↦ funext fun i ↦ by by_cases hi : i ∈ t <;> simp [hi, h i]

/-- `x ↦ k (t.piecewise x y)` reads only the variables of `t`. -/
theorem dependsOn_comp_piecewise (k : (Π i, α i) → β) (y : Π i, α i) :
    DependsOn (fun x ↦ k (t.piecewise x y)) ↑t :=
  (dependsOn_piecewise y).comp k

end Piecewise
