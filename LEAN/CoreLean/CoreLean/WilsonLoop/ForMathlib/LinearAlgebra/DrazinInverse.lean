module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Artinian.Module

/-!
# The Drazin inverse of an endomorphism

An endomorphism `f` of a module which is both Artinian and Noetherian (a finite-dimensional vector
space, say) splits the module into its *Fitting kernel* `⨆ n, ker fⁿ`, on which it is nilpotent,
and its *Fitting range* `⨅ n, ran fⁿ`, on which it is invertible
(`LinearMap.isCompl_iSup_ker_pow_iInf_range_pow`).  Its **Drazin inverse** `fᴰ` is the inverse of
`f` on the Fitting range and zero on the Fitting kernel.  It is the unique `g` with
`g f g = g`, `f g = g f` and `f^(k+1) g = f^k` for some `k` (`eq_drazinInverse_iff`), so that it
is a purely algebraic generalised inverse which depends on `f` alone, is carried along by every
isomorphism of endomorphism rings (`map_drazinInverse`, `drazinInverse_conj`), and commutes with
every linear map intertwining two endomorphisms (`drazinInverse_comp_of_comp_eq`).  Unlike the
Moore–Penrose inverse it involves no inner product, so that it suits operators which are symmetric
for a bilinear rather than a sesquilinear form, such as the complexifications of real symmetric
operators at complex parameters.

Its characteristic property for the applications is that it inverts `f` on every invariant
subspace on which `f` is injective (`Module.End.apply_drazinInverse_apply_of_mem`): an operator
which is block-diagonal and invertible on one block has a Drazin inverse which is the inverse on
that block, whatever happens on the other blocks.

Over a commutative ring the Fitting kernel and range are Mathlib's maximal generalised eigenspace
and eigenrange of `0` (`fittingKer_eq_maxGenEigenspace_zero`,
`fittingRange_eq_genEigenrange_zero_top`); they are defined here over any semiring, where the
generalised eigenspaces are not.

## Main definitions

* `Module.End.fittingKer f`, `Module.End.fittingRange f`: `⨆ n, ker fⁿ` and `⨅ n, ran fⁿ`.
* `Module.End.drazinInverse f`: the Drazin inverse `fᴰ`.

## Main statements

* `Module.End.apply_drazinInverse_apply_of_mem`, `drazinInverse_apply_mem_of_mem`: on an
  `f`-invariant subspace on which `f` is injective, `fᴰ` is the inverse of `f`.
* `Module.End.eq_drazinInverse_iff`: `fᴰ` is the unique `g` with `g f g = g`, `f g = g f` and
  `f^(k+1) g = f^k` for some `k`; `Module.End.map_drazinInverse`, `drazinInverse_conj`,
  `drazinInverse_restrictScalars`: it is carried along by multiplicative maps of endomorphism
  rings, such as isomorphisms and the restriction of scalars.
* `Module.End.drazinInverse_comp_of_comp_eq`: **the Drazin inverse is natural**, `fᴰ g = g f₂ᴰ`
  for every linear map `g` with `f g = g f₂`; in particular the Drazin inverse of the restriction
  of `f` to an invariant submodule is the restriction of `fᴰ`.
* `Module.End.ker_drazinInverse`, `range_drazinInverse`: `ker fᴰ` and `ran fᴰ` are the Fitting
  kernel and range.
* `Module.End.drazinInverse_smul`: `(c f)ᴰ = c⁻¹ fᴰ`.
* `Module.End.drazinInverse_of_isUnit`: `fᴰ = f⁻¹` for an invertible `f`, and
  `Module.End.drazinInverse_eq_zero_iff`: `fᴰ = 0` exactly for a nilpotent `f`.
* `Module.End.commute_drazinInverse`: `f fᴰ = fᴰ f`, and `Commute.drazinInverse_right`:
  an endomorphism commuting with `f` commutes with `fᴰ`.
* `Module.End.drazinInverse_mul_self`: `fᴰ f` is the projection onto the Fitting range along the
  Fitting kernel, and `Module.End.drazinInverse_mul_self_mul_drazinInverse`: `fᴰ f fᴰ = fᴰ`.
* `Module.End.self_mul_drazinInverse_mul_self_of_disjoint`: `f fᴰ f = f` where
  `ker f ⊓ ran f = ⊥` (`fᴰ` is then the group inverse of `f`).
-/

@[expose] public section

open Submodule LinearMap

noncomputable section

/-! ### The uniqueness of Drazin inverses in a monoid -/

section Monoid

variable {A : Type*} [Monoid A] {f g h : A} {k m : ℕ}

private theorem pow_succ_mul_eq_pow_of_le (hg : f ^ (k + 1) * g = f ^ k) (hkm : k ≤ m) :
    f ^ (m + 1) * g = f ^ m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [show k + n + 1 = n + (k + 1) by omega, pow_add, mul_assoc, hg, ← pow_add, add_comm]

private theorem eq_pow_succ_mul_pow (hg : g * f * g = g) (hgf : Commute f g)
    (hgm : f ^ (m + 1) * g = f ^ m) : g = g ^ (m + 1) * f ^ m := by
  have hp : IsIdempotentElem (g * f) := by rw [IsIdempotentElem, ← mul_assoc, hg]
  calc g = (g * f) ^ (m + 1) * g := by rw [hp.pow_succ_eq, hg]
    _ = g ^ (m + 1) * f ^ m := by rw [hgf.symm.mul_pow, mul_assoc, hgm]

/-- **Drazin inverses are unique** (Drazin 1958): two elements `g`, `h` of a monoid with
`g f g = g`, `f g = g f`, `f^(m+1) g = f^m`, and the same for `h`, are equal. -/
private theorem drazin_unique (hg : g * f * g = g) (hgf : Commute f g)
    (hgm : f ^ (m + 1) * g = f ^ m) (hh : h * f * h = h) (hhf : Commute f h)
    (hhm : f ^ (m + 1) * h = f ^ m) : g = h := by
  have hp : IsIdempotentElem (g * f) := by rw [IsIdempotentElem, ← mul_assoc, hg]
  have hq : IsIdempotentElem (f * h) := by rw [IsIdempotentElem, mul_assoc, ← mul_assoc h, hh]
  calc g = g ^ (m + 1) * f ^ m := eq_pow_succ_mul_pow hg hgf hgm
    _ = (g * f) ^ (m + 1) * h := by rw [← hhm, hgf.symm.mul_pow, mul_assoc]
    _ = g * (f * h) ^ (m + 1) := by rw [hp.pow_succ_eq, hq.pow_succ_eq, mul_assoc]
    _ = g * f ^ (m + 1) * h ^ (m + 1) := by rw [hhf.mul_pow, mul_assoc]
    _ = f ^ m * h ^ (m + 1) := by rw [← (hgf.pow_left (m + 1)).eq, hgm]
    _ = h := by rw [(hhf.pow_pow m (m + 1)).eq, ← eq_pow_succ_mul_pow hh hhf hhm]

end Monoid

namespace Module.End

/-! ### The Fitting kernel and range -/

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (f : Module.End R M)

/-- **The Fitting kernel** `⨆ n, ker fⁿ`; over a commutative ring it is the maximal generalised
eigenspace of `0` (`fittingKer_eq_maxGenEigenspace_zero`). -/
def fittingKer : Submodule R M :=
  ⨆ n : ℕ, ker (f ^ n)

/-- **The Fitting range** `⨅ n, ran fⁿ`; over a commutative ring it is the maximal generalised
eigenrange of `0` (`fittingRange_eq_genEigenrange_zero_top`). -/
def fittingRange : Submodule R M :=
  ⨅ n : ℕ, range (f ^ n)

variable {f}

theorem mem_fittingKer {x : M} : x ∈ f.fittingKer ↔ ∃ n : ℕ, (f ^ n) x = 0 := by
  rw [fittingKer, mem_iSup_of_directed (fun n : ℕ ↦ ker (f ^ n))
    (Monotone.directed_le fun _ _ h ↦ f.iterateKer.monotone h)]
  rfl

theorem mem_fittingRange {x : M} : x ∈ f.fittingRange ↔ ∀ n : ℕ, x ∈ range (f ^ n) :=
  mem_iInf _

variable (f)

theorem ker_pow_le_fittingKer (n : ℕ) : ker (f ^ n) ≤ f.fittingKer :=
  le_iSup (fun n : ℕ ↦ ker (f ^ n)) n

theorem ker_le_fittingKer : ker f ≤ f.fittingKer :=
  pow_one f ▸ ker_pow_le_fittingKer f 1

theorem fittingRange_le_range : f.fittingRange ≤ range f :=
  fun _ hx ↦ by simpa using mem_fittingRange.1 hx 1

variable {f}

section Intertwining

variable {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂] {f₂ : Module.End R M₂}
  {g : M₂ →ₗ[R] M}

/-- **An intertwiner maps the Fitting kernel into the Fitting kernel**: if `f g = g f₂`, then `g`
maps the Fitting kernel of `f₂` into that of `f`. -/
theorem apply_mem_fittingKer_of_comp_eq (h : f ∘ₗ g = g ∘ₗ f₂) {x : M₂}
    (hx : x ∈ f₂.fittingKer) : g x ∈ f.fittingKer := by
  obtain ⟨n, hn⟩ := mem_fittingKer.1 hx
  exact mem_fittingKer.2
    ⟨n, by rw [← comp_apply, commute_pow_left_of_commute h, comp_apply, hn, map_zero]⟩

/-- **An intertwiner maps the Fitting range into the Fitting range**: if `f g = g f₂`, then `g`
maps the Fitting range of `f₂` into that of `f`. -/
theorem apply_mem_fittingRange_of_comp_eq (h : f ∘ₗ g = g ∘ₗ f₂) {x : M₂}
    (hx : x ∈ f₂.fittingRange) : g x ∈ f.fittingRange := by
  refine mem_fittingRange.2 fun n ↦ ?_
  obtain ⟨y, rfl⟩ := mem_fittingRange.1 hx n
  exact ⟨g y, by rw [← comp_apply, commute_pow_left_of_commute h, comp_apply]⟩

end Intertwining

/-- An endomorphism commuting with `f` preserves its Fitting kernel (over a commutative ring, an
instance of `Module.End.mapsTo_genEigenspace_of_comm`). -/
theorem _root_.Commute.apply_mem_fittingKer {g : Module.End R M} (h : Commute g f) {x : M}
    (hx : x ∈ f.fittingKer) : g x ∈ f.fittingKer :=
  apply_mem_fittingKer_of_comp_eq h.eq.symm hx

/-- An endomorphism commuting with `f` preserves its Fitting range. -/
theorem _root_.Commute.apply_mem_fittingRange {g : Module.End R M} (h : Commute g f) {x : M}
    (hx : x ∈ f.fittingRange) : g x ∈ f.fittingRange :=
  apply_mem_fittingRange_of_comp_eq h.eq.symm hx

theorem apply_mem_fittingKer {x : M} (hx : x ∈ f.fittingKer) : f x ∈ f.fittingKer :=
  (Commute.refl f).apply_mem_fittingKer hx

theorem apply_mem_fittingRange {x : M} (hx : x ∈ f.fittingRange) : f x ∈ f.fittingRange :=
  (Commute.refl f).apply_mem_fittingRange hx

/-- **A subspace which `f` maps onto a space containing it lies in the Fitting range.** -/
theorem le_fittingRange {p : Submodule R M} (hp : p ≤ p.map f) : p ≤ f.fittingRange := by
  have h (n : ℕ) : p ≤ p.map (f ^ n) := by
    induction n with
    | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact hp.trans (Submodule.map_mono ih)
  exact le_iInf fun n ↦ (h n).trans LinearMap.map_le_range

/-- **Index at most one**: where `ker f ⊓ ran f = ⊥`, the Fitting kernel is the kernel. -/
theorem fittingKer_eq_ker_of_disjoint (h : Disjoint (ker f) (range f)) : f.fittingKer = ker f := by
  have key (n : ℕ) : ∀ x, (f ^ n) x = 0 → f x = 0 := by
    induction n with
    | zero => intro x hx; simp_all
    | succ n ih =>
      intro x hx
      have hfx : f x ∈ ker f := ih (f x) (by rwa [← mul_apply_eq_comp, ← pow_succ])
      exact (mem_bot R).1 (h.le_bot ⟨hfx, mem_range_self f x⟩)
  refine le_antisymm (fun x hx ↦ ?_) (ker_le_fittingKer f)
  obtain ⟨n, hn⟩ := mem_fittingKer.1 hx
  exact key n x hn

variable (f) in
/-- The Fitting kernel is the kernel of a power of `f`. -/
theorem exists_fittingKer_eq_ker_pow [IsNoetherian R M] : ∃ k : ℕ, f.fittingKer = ker (f ^ k) :=
  (LinearMap.eventually_iSup_ker_pow_eq f).exists

end Semiring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (f : Module.End R M)

/-- The Fitting kernel is the maximal generalised eigenspace of `0`. -/
theorem fittingKer_eq_maxGenEigenspace_zero : f.fittingKer = f.maxGenEigenspace 0 := by
  ext x
  simp [mem_fittingKer]

/-- The Fitting range is the maximal generalised eigenrange of `0`. -/
theorem fittingRange_eq_genEigenrange_zero_top : f.fittingRange = f.genEigenrange 0 ⊤ := by
  simp [fittingRange, genEigenrange]

end CommRing

/-! ### The Drazin inverse -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M]
  (f : Module.End R M)

/-- **The Fitting decomposition** `M = (⨆ n, ker fⁿ) ⊕ (⨅ n, ran fⁿ)`. -/
theorem isCompl_fittingKer_fittingRange : IsCompl f.fittingKer f.fittingRange :=
  f.isCompl_iSup_ker_pow_iInf_range_pow

/-- The restriction of `f` to its Fitting range, an automorphism of it. -/
def fittingRangeEquiv : f.fittingRange ≃ₗ[R] f.fittingRange :=
  LinearEquiv.ofBijective (f.restrict fun _ ↦ apply_mem_fittingRange) <|
    IsArtinian.bijective_of_injective_endomorphism _ <| by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      exact Subtype.ext <| (isCompl_fittingKer_fittingRange f).disjoint.le_bot
        ⟨ker_le_fittingKer f (by simpa using congrArg Subtype.val hx), x.2⟩

/-- **The Drazin inverse** `fᴰ` of an endomorphism of an Artinian and Noetherian module: the
inverse of `f` on its Fitting range `⨅ n, ran fⁿ`, and zero on its Fitting kernel
`⨆ n, ker fⁿ`. -/
def drazinInverse : Module.End R M :=
  f.fittingRange.subtype ∘ₗ (f.fittingRangeEquiv.symm : f.fittingRange →ₗ[R] f.fittingRange) ∘ₗ
    f.fittingRange.projectionOnto f.fittingKer (isCompl_fittingKer_fittingRange f).symm

theorem drazinInverse_apply_mem (y : M) : f.drazinInverse y ∈ f.fittingRange :=
  Submodule.coe_mem _

variable {f}

theorem drazinInverse_apply_of_mem_fittingKer {y : M} (hy : y ∈ f.fittingKer) :
    f.drazinInverse y = 0 := by
  simp [drazinInverse, projectionOnto_apply_eq_zero_iff, hy]

/-- `f fᴰ y = y` on the Fitting range. -/
theorem apply_drazinInverse_apply_of_mem_fittingRange {y : M} (hy : y ∈ f.fittingRange) :
    f (f.drazinInverse y) = y := by
  have h := f.fittingRangeEquiv.apply_symm_apply ⟨y, hy⟩
  simp only [drazinInverse, LinearMap.comp_apply, LinearEquiv.coe_coe,
    projectionOnto_apply_of_mem_left _ hy, Submodule.subtype_apply]
  exact congrArg Subtype.val h

/-- `fᴰ f x = x` on the Fitting range. -/
theorem drazinInverse_apply_apply_of_mem_fittingRange {x : M} (hx : x ∈ f.fittingRange) :
    f.drazinInverse (f x) = x := by
  have h := f.fittingRangeEquiv.symm_apply_apply ⟨x, hx⟩
  simp only [drazinInverse, LinearMap.comp_apply, LinearEquiv.coe_coe,
    projectionOnto_apply_of_mem_left _ (apply_mem_fittingRange hx), Submodule.subtype_apply]
  exact congrArg Subtype.val h

omit [IsNoetherian R M] in
/-- **`f` maps an invariant subspace on which it is injective onto itself.** -/
theorem le_map_of_disjoint {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) : p ≤ p.map f := by
  intro x hx
  have hg : Function.Injective (f.restrict hp) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Subtype.ext <| hinj.le_bot ⟨z.2, by simpa using congrArg Subtype.val hz⟩
  obtain ⟨z, hz⟩ := IsArtinian.surjective_of_injective_endomorphism _ hg ⟨x, hx⟩
  exact ⟨z, z.2, by simpa using congrArg Subtype.val hz⟩

omit [IsNoetherian R M] in
/-- **An invariant subspace on which `f` is injective lies in the Fitting range.** -/
theorem le_fittingRange_of_disjoint {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) : p ≤ f.fittingRange :=
  le_fittingRange (le_map_of_disjoint hp hinj)

/-- **The Drazin inverse inverts `f` on every invariant subspace on which `f` is injective**:
`f fᴰ y = y` for `y` in such a subspace. -/
theorem apply_drazinInverse_apply_of_mem {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) {y : M} (hy : y ∈ p) : f (f.drazinInverse y) = y :=
  apply_drazinInverse_apply_of_mem_fittingRange (le_fittingRange_of_disjoint hp hinj hy)

/-- `fᴰ f x = x` on an invariant subspace on which `f` is injective. -/
theorem drazinInverse_apply_apply_of_mem {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) {x : M} (hx : x ∈ p) : f.drazinInverse (f x) = x :=
  drazinInverse_apply_apply_of_mem_fittingRange (le_fittingRange_of_disjoint hp hinj hx)

/-- **The Drazin inverse preserves every invariant subspace on which `f` is injective.** -/
theorem drazinInverse_apply_mem_of_mem {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    (hinj : Disjoint p (ker f)) {y : M} (hy : y ∈ p) : f.drazinInverse y ∈ p := by
  obtain ⟨z, hz, rfl⟩ := le_map_of_disjoint hp hinj hy
  rwa [drazinInverse_apply_apply_of_mem hp hinj hz]

variable (f) in
/-- **`fᴰ = f⁻¹`** for an invertible `f`. -/
theorem drazinInverse_of_isUnit (hf : IsUnit f) : f.drazinInverse = Ring.inverse f := by
  have hinj : Function.Injective f := ((Module.End.isUnit_iff f).1 hf).1
  refine LinearMap.ext fun y ↦ hinj ?_
  rw [apply_drazinInverse_apply_of_mem (p := ⊤) (fun _ _ ↦ mem_top)
    (by rw [ker_eq_bot.2 hinj]; exact disjoint_bot_right) mem_top, ← mul_apply_eq_comp,
    Ring.mul_inverse_cancel f hf, one_apply_eq_self]

/-- Every vector is the sum of one of the Fitting kernel and one of the Fitting range. -/
theorem exists_add_fittingKer_fittingRange (y : M) :
    ∃ k ∈ f.fittingKer, ∃ r ∈ f.fittingRange, k + r = y :=
  mem_sup.1 ((isCompl_fittingKer_fittingRange f).codisjoint.eq_top ▸ mem_top)

variable (f) in
/-- **The kernel of `fᴰ` is the Fitting kernel.** -/
theorem ker_drazinInverse : ker f.drazinInverse = f.fittingKer := by
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ drazinInverse_apply_of_mem_fittingKer hy
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  rw [mem_ker, map_add, drazinInverse_apply_of_mem_fittingKer hk, zero_add] at hy
  rw [← apply_drazinInverse_apply_of_mem_fittingRange hr, hy, map_zero, add_zero]
  exact hk

variable (f) in
/-- **The range of `fᴰ` is the Fitting range.** -/
theorem range_drazinInverse : range f.drazinInverse = f.fittingRange :=
  le_antisymm (range_le_iff_comap.2 <| eq_top_iff.2 fun y _ ↦ drazinInverse_apply_mem f y)
    fun _ hr ↦ ⟨_, drazinInverse_apply_apply_of_mem_fittingRange hr⟩

/-- **The Drazin inverse is natural**: an intertwiner `g` of `f₂` and `f` (`f g = g f₂`)
intertwines their Drazin inverses, `fᴰ g = g f₂ᴰ`.  `g` need not be injective nor onto: the
Fitting decompositions are carried along by `g` (`apply_mem_fittingKer_of_comp_eq`,
`apply_mem_fittingRange_of_comp_eq`).  For the inclusion of an invariant submodule this says
that the Drazin inverse of the restriction is the restriction of the Drazin inverse. -/
theorem drazinInverse_comp_of_comp_eq {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [IsArtinian R M₂] [IsNoetherian R M₂] {f₂ : Module.End R M₂} {g : M₂ →ₗ[R] M}
    (h : f ∘ₗ g = g ∘ₗ f₂) : f.drazinInverse ∘ₗ g = g ∘ₗ f₂.drazinInverse := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f₂) y
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ f₂.fittingRange, f₂ s = r :=
    ⟨f₂.drazinInverse r, drazinInverse_apply_mem f₂ r,
      apply_drazinInverse_apply_of_mem_fittingRange hr⟩
  have hgs : g (f₂ s) = f (g s) := (LinearMap.congr_fun h s).symm
  simp only [comp_apply, map_add, drazinInverse_apply_of_mem_fittingKer hk,
    drazinInverse_apply_of_mem_fittingKer (apply_mem_fittingKer_of_comp_eq h hk), map_zero,
    zero_add, drazinInverse_apply_apply_of_mem_fittingRange hs, hgs,
    drazinInverse_apply_apply_of_mem_fittingRange (apply_mem_fittingRange_of_comp_eq h hs)]

/-- `fᴰ g y = g f₂ᴰ y` for an intertwiner `g` of `f₂` and `f` (`drazinInverse_comp_of_comp_eq`). -/
theorem drazinInverse_apply_of_comp_eq {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [IsArtinian R M₂] [IsNoetherian R M₂] {f₂ : Module.End R M₂} {g : M₂ →ₗ[R] M}
    (h : f ∘ₗ g = g ∘ₗ f₂) (y : M₂) : f.drazinInverse (g y) = g (f₂.drazinInverse y) :=
  LinearMap.congr_fun (drazinInverse_comp_of_comp_eq h) y

/-- An endomorphism which commutes with `f` commutes with its Drazin inverse. -/
theorem _root_.Commute.drazinInverse_right {g : Module.End R M} (h : Commute g f) :
    Commute g f.drazinInverse :=
  (drazinInverse_comp_of_comp_eq h.eq.symm).symm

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
    drazinInverse_apply_apply_of_mem_fittingRange hr, zero_add,
    projection_apply_of_mem_left _ hr, projection_apply_of_mem_right _ hk]

variable (f) in
/-- **`fᴰ f fᴰ = fᴰ`.** -/
theorem drazinInverse_mul_self_mul_drazinInverse :
    f.drazinInverse * f * f.drazinInverse = f.drazinInverse := by
  refine LinearMap.ext fun y ↦ ?_
  rw [mul_apply_eq_comp, drazinInverse_mul_self, projection_apply_of_mem_left _
    (drazinInverse_apply_mem f y)]

/-- **`f^(k+1) fᴰ = f^k`** as soon as `ker fᵏ` is the Fitting kernel, that is for `k` at least
the index of `f`. -/
theorem pow_succ_mul_drazinInverse_of_le {k : ℕ} (hk : f.fittingKer ≤ ker (f ^ k)) :
    f ^ (k + 1) * f.drazinInverse = f ^ k := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨a, ha, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  rw [pow_succ, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, map_add, map_add,
    drazinInverse_apply_of_mem_fittingKer ha, map_zero, zero_add,
    apply_drazinInverse_apply_of_mem_fittingRange hr, map_add (f ^ k), mem_ker.1 (hk ha), zero_add]

variable (f) in
/-- **The third Drazin equation** `f^(k+1) fᴰ = f^k` for some `k`. -/
theorem exists_pow_succ_mul_drazinInverse : ∃ k : ℕ, f ^ (k + 1) * f.drazinInverse = f ^ k := by
  obtain ⟨k, hk⟩ := exists_fittingKer_eq_ker_pow f
  exact ⟨k, pow_succ_mul_drazinInverse_of_le hk.le⟩

/-- **The characterisation of the Drazin inverse**: `g = fᴰ` if and only if `g f g = g`,
`f g = g f`, and `f^(k+1) g = f^k` for some `k`. -/
theorem eq_drazinInverse_iff {g : Module.End R M} :
    g = f.drazinInverse ↔ g * f * g = g ∧ Commute f g ∧ ∃ k : ℕ, f ^ (k + 1) * g = f ^ k := by
  refine ⟨fun h ↦ h ▸ ⟨drazinInverse_mul_self_mul_drazinInverse f, commute_drazinInverse f,
    exists_pow_succ_mul_drazinInverse f⟩, fun ⟨hg, hgf, k, hk⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_pow_succ_mul_drazinInverse f
  exact drazin_unique hg hgf (pow_succ_mul_eq_pow_of_le hk (le_max_left k l))
    (drazinInverse_mul_self_mul_drazinInverse f) (commute_drazinInverse f)
    (pow_succ_mul_eq_pow_of_le hl (le_max_right k l))

variable (f) in
/-- **The Drazin inverse is carried along by multiplicative maps of endomorphism rings**:
`(φ f)ᴰ = φ fᴰ`, for instance for the isomorphisms of endomorphism rings and for the restriction
of scalars (`drazinInverse_restrictScalars`): the Drazin inverse is characterised by equations in
the monoid of endomorphisms (`eq_drazinInverse_iff`). -/
theorem map_drazinInverse {S M₂ : Type*} [Ring S] [AddCommGroup M₂] [Module S M₂]
    [IsArtinian S M₂] [IsNoetherian S M₂] {F : Type*}
    [FunLike F (Module.End R M) (Module.End S M₂)]
    [MonoidHomClass F (Module.End R M) (Module.End S M₂)] (φ : F) :
    (φ f).drazinInverse = φ f.drazinInverse := by
  obtain ⟨k, hk⟩ := exists_pow_succ_mul_drazinInverse f
  refine (eq_drazinInverse_iff.2 ⟨?_, (commute_drazinInverse f).map φ, k, ?_⟩).symm
  · rw [← map_mul, ← map_mul, drazinInverse_mul_self_mul_drazinInverse]
  · rw [← map_pow, ← map_mul, hk, map_pow]

/-- **The Drazin inverse commutes with the restriction of scalars**: for an `S`-linear `g`, with
`S` acting on `M` over `R`, `(g|_R)ᴰ = (gᴰ)|_R`, the module being Artinian and Noetherian over
both. -/
theorem drazinInverse_restrictScalars {S : Type*} [Ring S] [Module S M] [IsArtinian S M]
    [IsNoetherian S M] [SMul R S] [IsScalarTower R S M] (g : Module.End S M) :
    drazinInverse (g.restrictScalars R) = g.drazinInverse.restrictScalars R :=
  map_drazinInverse g (⟨⟨LinearMap.restrictScalars R, rfl⟩, fun _ _ ↦ rfl⟩ :
    Module.End S M →* Module.End R M)

variable (f) in
/-- **`(e f e⁻¹)ᴰ = e fᴰ e⁻¹`**, the Drazin inverse of a conjugate endomorphism. -/
theorem drazinInverse_conjRingEquiv {M₂ : Type*} [AddCommGroup M₂] [Module R M₂]
    [IsArtinian R M₂] [IsNoetherian R M₂] (e : M ≃ₗ[R] M₂) :
    (e.conjRingEquiv f).drazinInverse = e.conjRingEquiv f.drazinInverse :=
  map_drazinInverse f e.conjRingEquiv.toMulEquiv

/-- **The Drazin inverse of `0` is `0`.** -/
@[simp]
theorem drazinInverse_zero : (0 : Module.End R M).drazinInverse = 0 := by
  refine LinearMap.ext fun y ↦ drazinInverse_apply_of_mem_fittingKer ?_
  exact ker_le_fittingKer 0 (by simp)

/-- **`fᴰ = 0` exactly for a nilpotent `f`.** -/
theorem drazinInverse_eq_zero_iff : f.drazinInverse = 0 ↔ IsNilpotent f := by
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ LinearMap.ext fun y ↦
    drazinInverse_apply_of_mem_fittingKer (ker_pow_le_fittingKer f n (by simp [hn]))⟩
  obtain ⟨k, hk⟩ := exists_fittingKer_eq_ker_pow f
  have hR : f.fittingRange = ⊥ := by rw [← range_drazinInverse, h, range_zero]
  have hK : f.fittingKer = ⊤ := by
    simpa [hR] using (isCompl_fittingKer_fittingRange f).sup_eq_top
  exact ⟨k, ker_eq_top.1 (hk ▸ hK)⟩

/-- **`f fᴰ f = f` at index at most one**, that is where `ker f ⊓ ran f = ⊥`: `fᴰ` is then the
group inverse of `f`. -/
theorem self_mul_drazinInverse_mul_self_of_disjoint (h : Disjoint (ker f) (range f)) :
    f * f.drazinInverse * f = f := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨k, hk, r, hr, rfl⟩ := exists_add_fittingKer_fittingRange (f := f) y
  rw [fittingKer_eq_ker_of_disjoint h] at hk
  simp only [mul_apply_eq_comp, map_add, mem_ker.1 hk, map_zero, zero_add,
    drazinInverse_apply_apply_of_mem_fittingRange hr]

/-- **`fᴰ` inverts `f` on its range at index at most one.** -/
theorem apply_drazinInverse_apply_of_disjoint (h : Disjoint (ker f) (range f)) {y : M}
    (hy : y ∈ range f) : f (f.drazinInverse y) = y := by
  obtain ⟨x, rfl⟩ := hy
  exact LinearMap.congr_fun (self_mul_drazinInverse_mul_self_of_disjoint h) x

end Ring

section CommRing

variable {R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsArtinian R M]
  [IsNoetherian R M] [AddCommGroup M₂] [Module R M₂] [IsArtinian R M₂] [IsNoetherian R M₂]
  (f : Module.End R M)

/-- **`(e f e⁻¹)ᴰ = e fᴰ e⁻¹`** (`LinearEquiv.conj`), the Drazin inverse of a conjugate
endomorphism. -/
theorem drazinInverse_conj (e : M ≃ₗ[R] M₂) : (e.conj f).drazinInverse = e.conj f.drazinInverse :=
  drazinInverse_conjRingEquiv f e

/-- **`(u f)ᴰ = u⁻¹ fᴰ`** for a unit `u`: the Drazin inverse is homogeneous of degree `-1`. -/
theorem drazinInverse_units_smul (u : Rˣ) : (u • f).drazinInverse = u⁻¹ • f.drazinInverse := by
  obtain ⟨k, hk⟩ := exists_pow_succ_mul_drazinInverse f
  refine (eq_drazinInverse_iff.2 ⟨?_, ?_, k, ?_⟩).symm
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, drazinInverse_mul_self_mul_drazinInverse,
      inv_mul_cancel, one_mul]
  · exact ((commute_drazinInverse f).smul_left u).smul_right u⁻¹
  · rw [smul_pow, smul_mul_smul_comm, hk, pow_succ, mul_assoc, mul_inv_cancel, mul_one, smul_pow]

end CommRing

section Field

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (f : Module.End K M)

/-- **`(c f)ᴰ = c⁻¹ fᴰ`**: the Drazin inverse is homogeneous of degree `-1` (both sides vanish at
`c = 0`; `drazinInverse_units_smul` otherwise). -/
theorem drazinInverse_smul (c : K) : (c • f).drazinInverse = c⁻¹ • f.drazinInverse := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [drazinInverse_zero]
  have h := drazinInverse_units_smul f (Units.mk0 c hc)
  rwa [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at h

end Field

end Module.End
