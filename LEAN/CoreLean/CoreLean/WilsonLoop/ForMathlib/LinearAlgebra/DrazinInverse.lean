import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Module

/-!
# The Drazin inverse of an endomorphism

An endomorphism `f` of a finite-dimensional vector space splits the space into its *Fitting kernel*
`⨆ n, ker fⁿ`, on which it is nilpotent, and its *Fitting range* `⨅ n, ran fⁿ`, on which it is
invertible (`LinearMap.isCompl_iSup_ker_pow_iInf_range_pow`).  Its **Drazin inverse** `fᴰ` is the
inverse of `f` on the Fitting range and zero on the Fitting kernel.  It is a purely algebraic
generalised inverse which depends on `f` alone: unlike the Moore–Penrose inverse, it involves no
inner product, so that it suits operators which are symmetric for a bilinear rather than a
sesquilinear form, such as the complexifications of real symmetric operators at complex
parameters.

Its characteristic property for the applications is that it inverts `f` on every invariant
subspace on which `f` is injective (`Module.End.drazinInverse_apply_of_mem`): an operator which
is block-diagonal and invertible on one block has a Drazin inverse which is the inverse on that
block, whatever happens on the other blocks.

## Main definitions

* `Module.End.fittingKer f`, `Module.End.fittingRange f`: `⨆ n, ker fⁿ` and `⨅ n, ran fⁿ`.
* `Module.End.drazinInverse f`: the Drazin inverse `fᴰ`.

## Main statements

* `Module.End.drazinInverse_apply_of_mem`: on an `f`-invariant subspace on which `f` is
  injective, `fᴰ` is the inverse of `f`.
* `Module.End.drazinInverse_of_isUnit`: `fᴰ = f⁻¹` for an invertible `f`.
* `Module.End.commute_drazinInverse`: `f fᴰ = fᴰ f`, and `Commute.drazinInverse_right`:
  an endomorphism commuting with `f` commutes with `fᴰ`.
* `Module.End.drazinInverse_mul_self`: `fᴰ f` is the projection onto the Fitting range along the
  Fitting kernel, and `Module.End.drazinInverse_mul_self_mul_drazinInverse`: `fᴰ f fᴰ = fᴰ`.
* `Module.End.self_mul_drazinInverse_mul_self_of_disjoint`: `f fᴰ f = f` where
  `ker f ⊓ ran f = ⊥` (`fᴰ` is then the group inverse of `f`).
-/

open Submodule LinearMap

noncomputable section

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (f : Module.End K V)

/-! ### The Fitting kernel and range -/

/-- **The Fitting kernel** `⨆ n, ker fⁿ`, the generalised eigenspace of `0`
(`Module.End.maxGenEigenspace f 0`). -/
def fittingKer : Submodule K V :=
  ⨆ n : ℕ, ker (f ^ n)

/-- **The Fitting range** `⨅ n, ran fⁿ`. -/
def fittingRange : Submodule K V :=
  ⨅ n : ℕ, range (f ^ n)

variable {f}

theorem mem_fittingKer {x : V} : x ∈ f.fittingKer ↔ ∃ n : ℕ, (f ^ n) x = 0 := by
  rw [fittingKer, mem_iSup_of_directed (fun n : ℕ ↦ ker (f ^ n))
    (Monotone.directed_le fun _ _ h ↦ f.iterateKer.monotone h)]
  rfl

theorem mem_fittingRange {x : V} : x ∈ f.fittingRange ↔ ∀ n : ℕ, x ∈ range (f ^ n) :=
  mem_iInf _

variable (f)

theorem ker_le_fittingKer : ker f ≤ f.fittingKer :=
  fun x hx ↦ mem_fittingKer.2 ⟨1, by simpa using hx⟩

theorem fittingRange_le_range : f.fittingRange ≤ range f :=
  fun _ hx ↦ by simpa using mem_fittingRange.1 hx 1

variable {f}

theorem apply_mem_fittingKer {x : V} (hx : x ∈ f.fittingKer) : f x ∈ f.fittingKer := by
  obtain ⟨n, hn⟩ := mem_fittingKer.1 hx
  exact mem_fittingKer.2 ⟨n, by
    have h := LinearMap.congr_fun (Commute.self_pow f n).eq x
    simp only [mul_apply_eq_comp] at h
    rw [← h, hn, map_zero]⟩

theorem apply_mem_fittingRange {x : V} (hx : x ∈ f.fittingRange) : f x ∈ f.fittingRange := by
  refine mem_fittingRange.2 fun n ↦ ?_
  obtain ⟨y, rfl⟩ := mem_fittingRange.1 hx n
  exact ⟨f y, LinearMap.congr_fun (Commute.self_pow f n).eq.symm y⟩

/-- An endomorphism commuting with `f` preserves its Fitting kernel. -/
theorem _root_.Commute.apply_mem_fittingKer {g : Module.End K V} (h : Commute g f) {x : V}
    (hx : x ∈ f.fittingKer) : g x ∈ f.fittingKer := by
  obtain ⟨n, hn⟩ := mem_fittingKer.1 hx
  exact mem_fittingKer.2 ⟨n, by
    have h := LinearMap.congr_fun (h.pow_right n).eq x
    simp only [mul_apply_eq_comp] at h
    rw [← h, hn, map_zero]⟩

/-- An endomorphism commuting with `f` preserves its Fitting range. -/
theorem _root_.Commute.apply_mem_fittingRange {g : Module.End K V} (h : Commute g f) {x : V}
    (hx : x ∈ f.fittingRange) : g x ∈ f.fittingRange := by
  refine mem_fittingRange.2 fun n ↦ ?_
  obtain ⟨y, rfl⟩ := mem_fittingRange.1 hx n
  exact ⟨g y, LinearMap.congr_fun (h.pow_right n).eq.symm y⟩

/-- **An invariant subspace which `f` maps onto itself lies in the Fitting range.** -/
theorem le_fittingRange {p : Submodule K V} (hp : ∀ x ∈ p, ∃ y ∈ p, f y = x) :
    p ≤ f.fittingRange := by
  have h (n : ℕ) : ∀ x ∈ p, x ∈ range (f ^ n) := by
    induction n with
    | zero => exact fun x _ ↦ ⟨x, by simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hp x hx
      obtain ⟨z, rfl⟩ := ih y hy
      exact ⟨z, by rw [pow_succ', mul_apply_eq_comp]⟩
  exact fun x hx ↦ mem_fittingRange.2 fun n ↦ h n x hx

/-- **Index at most one**: where `ker f ⊓ ran f = ⊥`, the Fitting kernel is the kernel. -/
theorem fittingKer_eq_ker_of_disjoint (h : Disjoint (ker f) (range f)) : f.fittingKer = ker f := by
  have key (n : ℕ) : ∀ x, (f ^ n) x = 0 → f x = 0 := by
    induction n with
    | zero => intro x hx; simp_all
    | succ n ih =>
      intro x hx
      have hfx : f x ∈ ker f := ih (f x) (by rwa [← mul_apply_eq_comp, ← pow_succ])
      exact (mem_bot K).1 (h.le_bot ⟨hfx, mem_range_self f x⟩)
  refine le_antisymm (fun x hx ↦ ?_) (ker_le_fittingKer f)
  obtain ⟨n, hn⟩ := mem_fittingKer.1 hx
  exact key n x hn

variable [FiniteDimensional K V]

variable (f) in
/-- **The Fitting decomposition** `V = (⨆ n, ker fⁿ) ⊕ (⨅ n, ran fⁿ)`. -/
theorem isCompl_fittingKer_fittingRange : IsCompl f.fittingKer f.fittingRange :=
  f.isCompl_iSup_ker_pow_iInf_range_pow

/-! ### The Drazin inverse -/

variable (f) in
/-- The restriction of `f` to its Fitting range, an automorphism of it. -/
def fittingRangeEquiv : f.fittingRange ≃ₗ[K] f.fittingRange :=
  LinearEquiv.ofInjectiveEndo (f.restrict fun _ ↦ apply_mem_fittingRange) <| by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext <| (isCompl_fittingKer_fittingRange f).disjoint.le_bot
      ⟨ker_le_fittingKer f (by simpa using congrArg Subtype.val hx), x.2⟩

variable (f) in
/-- **The Drazin inverse** `fᴰ` of an endomorphism of a finite-dimensional space: the inverse of
`f` on its Fitting range `⨅ n, ran fⁿ`, and zero on its Fitting kernel `⨆ n, ker fⁿ`. -/
def drazinInverse : Module.End K V :=
  f.fittingRange.subtype ∘ₗ (f.fittingRangeEquiv.symm : f.fittingRange →ₗ[K] f.fittingRange) ∘ₗ
    f.fittingRange.projectionOnto f.fittingKer (isCompl_fittingKer_fittingRange f).symm

variable (f) in
theorem drazinInverse_apply_mem (y : V) : f.drazinInverse y ∈ f.fittingRange :=
  Submodule.coe_mem _

theorem drazinInverse_apply_of_mem_fittingKer {y : V} (hy : y ∈ f.fittingKer) :
    f.drazinInverse y = 0 := by
  simp [drazinInverse, projectionOnto_apply_eq_zero_iff, hy]

/-- `f fᴰ y = y` on the Fitting range. -/
theorem apply_drazinInverse_apply_of_mem {y : V} (hy : y ∈ f.fittingRange) :
    f (f.drazinInverse y) = y := by
  have h := f.fittingRangeEquiv.apply_symm_apply ⟨y, hy⟩
  simp only [drazinInverse, LinearMap.comp_apply, LinearEquiv.coe_coe,
    projectionOnto_apply_of_mem_left _ hy, Submodule.subtype_apply]
  exact congrArg Subtype.val h

/-- `fᴰ f x = x` on the Fitting range. -/
theorem drazinInverse_apply_apply_of_mem {x : V} (hx : x ∈ f.fittingRange) :
    f.drazinInverse (f x) = x := by
  have h := f.fittingRangeEquiv.symm_apply_apply ⟨x, hx⟩
  simp only [drazinInverse, LinearMap.comp_apply, LinearEquiv.coe_coe,
    projectionOnto_apply_of_mem_left _ (apply_mem_fittingRange hx), Submodule.subtype_apply]
  exact congrArg Subtype.val h

/-- **The Drazin inverse is the inverse on every invariant subspace on which `f` is
injective**: for such a subspace `p` and `y ∈ p`, `fᴰ y` is the vector of `p` which `f` maps to
`y`. -/
theorem drazinInverse_apply_of_mem {p : Submodule K V} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) {y : V} (hy : y ∈ p) :
    f.drazinInverse y ∈ p ∧ f (f.drazinInverse y) = y := by
  set g : Module.End K p := f.restrict hp
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext <| hinj.le_bot ⟨x.2, by simpa [g] using congrArg Subtype.val hx⟩
  have hsurj (x : V) (hx : x ∈ p) : ∃ z ∈ p, f z = x := by
    obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hg) ⟨x, hx⟩
    exact ⟨z, z.2, by simpa [g] using congrArg Subtype.val hz⟩
  obtain ⟨z, hz, rfl⟩ := hsurj y hy
  rw [drazinInverse_apply_apply_of_mem (le_fittingRange hsurj hz)]
  exact ⟨hz, rfl⟩

variable (f) in
/-- **`fᴰ = f⁻¹`** for an invertible `f`. -/
theorem drazinInverse_of_isUnit (hf : IsUnit f) : f.drazinInverse = Ring.inverse f := by
  have hinj : Function.Injective f := ((Module.End.isUnit_iff f).1 hf).1
  refine LinearMap.ext fun y ↦ hinj ?_
  rw [(drazinInverse_apply_of_mem (p := ⊤) (fun _ _ ↦ mem_top)
    (by rw [ker_eq_bot.2 hinj]; exact disjoint_bot_right) mem_top).2, ← mul_apply_eq_comp,
    Ring.mul_inverse_cancel f hf, one_apply_eq_self]

/-- Every vector is the sum of one of the Fitting kernel and one of the Fitting range. -/
theorem exists_add_fittingKer_fittingRange (y : V) :
    ∃ k ∈ f.fittingKer, ∃ r ∈ f.fittingRange, k + r = y :=
  mem_sup.1 ((isCompl_fittingKer_fittingRange f).codisjoint.eq_top ▸ mem_top)

/-- An endomorphism which commutes with `f` commutes with its Drazin inverse. -/
theorem _root_.Commute.drazinInverse_right {g : Module.End K V} (h : Commute g f) :
    Commute g f.drazinInverse := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ f.fittingRange, f s = r :=
    ⟨f.drazinInverse r, drazinInverse_apply_mem f r, apply_drazinInverse_apply_of_mem hr⟩
  have hgs : g (f s) = f (g s) := LinearMap.congr_fun h.eq s
  simp only [mul_apply_eq_comp, map_add, drazinInverse_apply_of_mem_fittingKer hk,
    drazinInverse_apply_of_mem_fittingKer (h.apply_mem_fittingKer hk), map_zero, zero_add,
    drazinInverse_apply_apply_of_mem hs, hgs,
    drazinInverse_apply_apply_of_mem (h.apply_mem_fittingRange hs)]

variable (f) in
/-- **`f` and its Drazin inverse commute.** -/
theorem commute_drazinInverse : Commute f f.drazinInverse :=
  (Commute.refl f).drazinInverse_right

variable (f) in
/-- **`fᴰ f` is the projection onto the Fitting range along the Fitting kernel.** -/
theorem drazinInverse_mul_self :
    f.drazinInverse * f =
      f.fittingRange.projection f.fittingKer (isCompl_fittingKer_fittingRange f).symm := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  simp only [mul_apply_eq_comp, map_add,
    drazinInverse_apply_of_mem_fittingKer (apply_mem_fittingKer hk),
    drazinInverse_apply_apply_of_mem hr, zero_add,
    projection_apply_of_mem_left _ hr, projection_apply_of_mem_right _ hk]

variable (f) in
/-- **`fᴰ f fᴰ = fᴰ`.** -/
theorem drazinInverse_mul_self_mul_drazinInverse :
    f.drazinInverse * f * f.drazinInverse = f.drazinInverse := by
  refine LinearMap.ext fun y ↦ ?_
  rw [mul_apply_eq_comp, drazinInverse_mul_self, projection_apply_of_mem_left _
    (drazinInverse_apply_mem f y)]

/-- **`f fᴰ f = f` at index at most one**, that is where `ker f ⊓ ran f = ⊥`: `fᴰ` is then the
group inverse of `f`. -/
theorem self_mul_drazinInverse_mul_self_of_disjoint (h : Disjoint (ker f) (range f)) :
    f * f.drazinInverse * f = f := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  rw [fittingKer_eq_ker_of_disjoint h] at hk
  simp only [mul_apply_eq_comp, map_add, mem_ker.1 hk, map_zero, zero_add,
    drazinInverse_apply_apply_of_mem hr]

/-- **`fᴰ` inverts `f` on its range at index at most one.** -/
theorem apply_drazinInverse_apply_of_disjoint (h : Disjoint (ker f) (range f)) {y : V}
    (hy : y ∈ range f) : f (f.drazinInverse y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact LinearMap.congr_fun (self_mul_drazinInverse_mul_self_of_disjoint h) x

end Module.End
