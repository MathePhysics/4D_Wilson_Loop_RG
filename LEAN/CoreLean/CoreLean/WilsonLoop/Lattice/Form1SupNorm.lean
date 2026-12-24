module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
public import CoreLean.WilsonLoop.Lattice.Form1Single

@[expose] public section

/-!
# The supremum norm of a form on the bonds of a set of sites — `‖Y‖_{∞,X}`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:norms`(i)) measures a function on a set
of bonds by the largest operator norm of its values.  For a set `X` of sites of a lattice, given
by a predicate `P`, this file defines the *bonds of `X`*, the positive bonds with both ends in `X`,
the form which agrees with a form `Y` on these bonds and vanishes on the others, and the norm
`‖Y‖_{∞,X}`, the largest norm of the values of `Y` on the bonds of `X`, as a seminorm on the forms.
The norm `‖Y‖_c = ‖Y‖_{∞, B^1(c)}` of `lem:unit-average-bond` is `‖Y‖_{∞,X}` for the two blocks of
a coarse bond (`CoreLean.WilsonLoop.blockNorm`).

## Main definitions

* `CoreLean.Form1.bondsIn P`: the positive bonds `(σ, w)` with `P w` and `P (w + e_σ)`.
* `CoreLean.Form1.ValuedIn P S Y`: the form `Y` has values in the set `S` on the bonds of `X`;
  it is preserved by the operations of a subspace `S` (`ValuedIn.add`, `ValuedIn.smul`, ...).
* `CoreLean.Form1.restrictOn P`: `Y ↦ 1_{bonds of X} Y`, the restriction of `Y` to the bonds of
  `X` extended by zero, as a continuous linear projection of the forms.
* `CoreLean.Form1.supportedOn P`: the subspace of the forms which vanish off the bonds of `X`,
  the range of `restrictOn P`: the forms on the bonds of `X`, extended by zero.
* `CoreLean.Form1.supNormOn P`: the seminorm `‖Y‖_{∞,X}`.

## Main statements

* `CoreLean.Form1.supNormOn_apply`: `‖Y‖_{∞,X} = ‖1_{bonds of X} Y‖`, the supremum norm of the
  form extended by zero (the bridge through which abstract estimates on normed spaces apply to
  it).  `CoreLean.Form1.supNormOn_of_mem_supportedOn`: on the subspace `supportedOn P` of the
  forms on the bonds of `X`, extended by zero, `‖·‖_{∞,X}` is the norm of the forms, so that this
  subspace, with `‖·‖_{∞,X}`, is a normed space (a closed subspace of the forms).
* `CoreLean.Form1.norm_apply_le`: the value at a bond is at most the supremum norm.
* `CoreLean.Form1.norm_apply_le_supNormOn`, `supNormOn_le_iff`, `supNormOn_eq_iSup`: `‖·‖_{∞,X}`
  is the largest norm of the values on the bonds of `X`.
* `CoreLean.Form1.supNormOn_congr`: it reads the values on the bonds of `X` only;
  `supNormOn_mono`: it grows with `X`; `supNormOn_le_of_norm_le`: with the norms of the values;
  `supNormOn_realPart_le`, `supNormOn_imaginaryPart_le`: the real and imaginary parts of a form
  have smaller norms; `supNormOn_le_norm`, `continuous_supNormOn`.
* `CoreLean.Form1.supNormOn_single_of_mem`, `norm_single`: forms carried by one bond.

## Implementation notes

* The bonds of `X` are those with *both* ends in `X`, the bonds on which a form "on the bonds of
  `X`" of the Core lives; for such a form, extended by zero, this is also the supremum over the
  bonds with their first end in `X`.  For a form defined on all bonds, `def:norms`(i) takes the
  supremum over the bonds with their *first* end in `X`, which can be larger; `supNormOn` is the
  norm of the Core for forms on the bonds of `X`, not that one.
* The set `X` is a predicate `P : Site n → Prop`, so that the blocks of the Core, which are
  predicates (`CoreLean.WilsonLoop.blockPair`), enter without coercions.
* The norm of `M_N(ℂ)` is the operator norm (`Matrix.Norms.L2Operator`), and that of the forms
  the supremum norm of the product (`Pi.normedAddCommGroup`).

## References

* Core, `def:norms`(i), `lem:unit-average-bond`.
-/

open scoped Matrix.Norms.L2Operator ComplexStarModule

noncomputable section

namespace CoreLean

namespace Form1

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The bonds of a set of sites -/

/-- **The bonds of a set `X` of sites** (Core, `def:norms`(i)), given by a predicate `P`: the
positive bonds `(σ, w)`, from `w` to `w + e_σ`, with both ends in `X`. -/
def bondsIn (P : Site n → Prop) : Set (Fin 4 × Site n) :=
  {b | P b.2 ∧ P (b.2 + unit n b.1)}

@[simp]
theorem mem_bondsIn {P : Site n → Prop} {b : Fin 4 × Site n} :
    b ∈ bondsIn P ↔ P b.2 ∧ P (b.2 + unit n b.1) :=
  Iff.rfl

/-- The bonds of `X` grow with `X`. -/
theorem bondsIn_mono {P Q : Site n → Prop} (h : ∀ w, P w → Q w) : bondsIn P ⊆ bondsIn Q :=
  fun _ hb ↦ ⟨h _ hb.1, h _ hb.2⟩

/-! ### Forms with values in a set on the bonds of a set of sites -/

/-- **A form with values in `S` on the bonds of `X`**: `Y(σ, w) ∈ S` for every bond `(σ, w)` of
`X` (`valuedIn_iff`), the set `X` being given by a predicate `P`.  The Core's forms "with values in
`𝔤`" (or `𝔤^c`) on the bonds of the blocks `B^1(c)` of a bond (`lem:unit-average-bond`). -/
def ValuedIn (P : Site n → Prop) (S : Set Mat) (Y : Form1 N n) : Prop :=
  ∀ σ w, P w → P (w + unit n σ) → Y σ w ∈ S

section ValuedIn

variable {P Q : Site n → Prop} {S T : Set (Matrix (Fin N) (Fin N) ℂ)} {Y Y' : Form1 N n}

theorem valuedIn_iff : ValuedIn P S Y ↔ ∀ b ∈ bondsIn P, Y b.1 b.2 ∈ S :=
  ⟨fun h b hb ↦ h b.1 b.2 hb.1 hb.2, fun h σ w hw hw' ↦ h (σ, w) ⟨hw, hw'⟩⟩

/-- A form with values in `S` on the bonds of `X` has values in any larger set. -/
theorem ValuedIn.mono_right (h : ValuedIn P S Y) (hST : S ⊆ T) : ValuedIn P T Y :=
  fun σ w hw hw' ↦ hST (h σ w hw hw')

/-- A form with values in `S` on the bonds of `X` has values in `S` on the bonds of a subset. -/
theorem ValuedIn.mono_left (h : ValuedIn Q S Y) (hPQ : ∀ w, P w → Q w) : ValuedIn P S Y :=
  fun σ w hw hw' ↦ h σ w (hPQ _ hw) (hPQ _ hw')

/-- `ValuedIn P S` reads the values on the bonds of `X` only. -/
theorem ValuedIn.congr (h : ValuedIn P S Y) (e : ∀ b ∈ bondsIn P, Y b.1 b.2 = Y' b.1 b.2) :
    ValuedIn P S Y' :=
  fun σ w hw hw' ↦ e (σ, w) ⟨hw, hw'⟩ ▸ h σ w hw hw'

variable {M : Type*} [SetLike M (Matrix (Fin N) (Fin N) ℂ)] {S : M}

@[simp]
theorem valuedIn_zero [ZeroMemClass M Mat] : ValuedIn P (S : Set Mat) (0 : Form1 N n) :=
  fun _ _ _ _ ↦ zero_mem S

theorem ValuedIn.add [AddMemClass M Mat] (h : ValuedIn P (S : Set Mat) Y)
    (h' : ValuedIn P (S : Set Mat) Y') : ValuedIn P (S : Set Mat) (Y + Y') :=
  fun σ w hw hw' ↦ add_mem (h σ w hw hw') (h' σ w hw hw')

theorem ValuedIn.neg [NegMemClass M Mat] (h : ValuedIn P (S : Set Mat) Y) :
    ValuedIn P (S : Set Mat) (-Y) :=
  fun σ w hw hw' ↦ neg_mem (h σ w hw hw')

theorem ValuedIn.sub [AddSubgroupClass M Mat] (h : ValuedIn P (S : Set Mat) Y)
    (h' : ValuedIn P (S : Set Mat) Y') : ValuedIn P (S : Set Mat) (Y - Y') :=
  fun σ w hw hw' ↦ sub_mem (h σ w hw hw') (h' σ w hw hw')

theorem ValuedIn.smul {R : Type*} [SMul R Mat] [SMulMemClass M R Mat]
    (h : ValuedIn P (S : Set Mat) Y) (a : R) : ValuedIn P (S : Set Mat) (a • Y) :=
  fun σ w hw hw' ↦ SMulMemClass.smul_mem a (h σ w hw hw')

/-- `δ_b Z` has values in `S` on the bonds of every set, for `Z ∈ S`. -/
theorem valuedIn_single [ZeroMemClass M Mat] (b : Fin 4 × Site n) {Z : Mat} (hZ : Z ∈ S) :
    ValuedIn P (S : Set Mat) (single b Z) := fun σ w _ _ ↦ by
  rw [single_apply]
  split_ifs
  exacts [hZ, zero_mem S]

/-- A form with values in a real subspace `S` on the bonds of `X` keeps them there when
multiplied by a real number, as a complex scalar. -/
theorem ValuedIn.ofReal_smul {S : Submodule ℝ Mat} (h : ValuedIn P (S : Set Mat) Y) (t : ℝ) :
    ValuedIn P (S : Set Mat) ((t : ℂ) • Y) := by
  simpa only [Complex.coe_smul] using ValuedIn.smul h t

end ValuedIn

/-! ### The restriction to the bonds of a set, extended by zero -/

/-- **The restriction of a form to the bonds of `X`, extended by zero**: the form with the values
of `Y` on the bonds of `X` and `0` on the other bonds, as a continuous linear map of `Y`. -/
def restrictOn (P : Site n → Prop) : Form1 N n →L[ℂ] Form1 N n :=
  ContinuousLinearMap.pi fun σ ↦ ContinuousLinearMap.pi fun w ↦ (bondsIn P).indicator eval (σ, w)

variable {P Q : Site n → Prop}

theorem restrictOn_apply (Y : Form1 N n) (σ : Fin 4) (w : Site n) :
    restrictOn P Y σ w = (bondsIn P).indicator (fun b ↦ Y b.1 b.2) (σ, w) := by
  by_cases h : (σ, w) ∈ bondsIn P <;> simp [restrictOn, h]

@[simp]
theorem restrictOn_apply_of_mem (Y : Form1 N n) {σ : Fin 4} {w : Site n}
    (h : (σ, w) ∈ bondsIn P) : restrictOn P Y σ w = Y σ w := by
  simp [restrictOn_apply, h]

@[simp]
theorem restrictOn_apply_of_notMem (Y : Form1 N n) {σ : Fin 4} {w : Site n}
    (h : (σ, w) ∉ bondsIn P) : restrictOn P Y σ w = 0 := by
  simp [restrictOn_apply, h]

/-- Two forms have the same restriction to the bonds of `X` if and only if they agree there. -/
theorem restrictOn_eq_restrictOn_iff {Y Y' : Form1 N n} :
    restrictOn P Y = restrictOn P Y' ↔ ∀ b ∈ bondsIn P, Y b.1 b.2 = Y' b.1 b.2 := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ funext fun σ ↦ funext fun w ↦ ?_⟩
  · simpa [hb] using congrFun (congrFun h b.1) b.2
  · by_cases hb : (σ, w) ∈ bondsIn P
    · simp [hb, h _ hb]
    · simp [hb]

/-- `restrictOn P` is a projection. -/
@[simp]
theorem restrictOn_restrictOn (Y : Form1 N n) : restrictOn P (restrictOn P Y) = restrictOn P Y :=
  restrictOn_eq_restrictOn_iff.2 fun _ hb ↦ restrictOn_apply_of_mem _ hb

/-- `restrictOn P` is an idempotent of the algebra of the continuous linear maps. -/
theorem isIdempotentElem_restrictOn : IsIdempotentElem (restrictOn P (N := N)) :=
  ContinuousLinearMap.ext restrictOn_restrictOn

/-- Restricting to the bonds of `Q ⊇ X` and then to those of `X` is restricting to the bonds of
`X`. -/
theorem restrictOn_restrictOn_of_le (h : ∀ w, P w → Q w) (Y : Form1 N n) :
    restrictOn P (restrictOn Q Y) = restrictOn P Y :=
  restrictOn_eq_restrictOn_iff.2 fun _ hb ↦ restrictOn_apply_of_mem _ (bondsIn_mono h hb)

/-- A form which vanishes off the bonds of `X` is its own restriction. -/
theorem restrictOn_eq_self {Y : Form1 N n} (h : ∀ σ w, (σ, w) ∉ bondsIn P → Y σ w = 0) :
    restrictOn P Y = Y := by
  funext σ w
  by_cases hb : (σ, w) ∈ bondsIn P
  · simp [hb]
  · simp [hb, h σ w hb]

/-- The restriction to the bonds of the whole lattice is the identity. -/
theorem restrictOn_of_forall (h : ∀ w, P w) : restrictOn P (N := N) = 1 :=
  ContinuousLinearMap.ext fun _ ↦ restrictOn_eq_self fun _ _ hb ↦ (hb ⟨h _, h _⟩).elim

@[simp]
theorem restrictOn_top : restrictOn (⊤ : Site n → Prop) (N := N) = 1 :=
  restrictOn_of_forall fun _ ↦ trivial

/-- A form carried by a bond of `X` is its own restriction. -/
theorem restrictOn_single_of_mem {b : Fin 4 × Site n} (hb : b ∈ bondsIn P) (Z : Mat) :
    restrictOn P (single b Z) = single b Z :=
  restrictOn_eq_self fun _ _ h ↦ single_apply_of_ne Z fun e ↦ h (e ▸ hb)

/-! ### The forms on the bonds of a set -/

variable (P) in
/-- **The forms on the bonds of `X`, extended by zero**: the subspace of the forms which vanish
off the bonds of `X`, the range of the projection `restrictOn P`. -/
def supportedOn : Submodule ℂ (Form1 N n) :=
  LinearMap.range (restrictOn P).toLinearMap

/-- A form lies in `supportedOn P` if and only if it is its own restriction to the bonds of `X`. -/
theorem mem_supportedOn_iff {Y : Form1 N n} : Y ∈ supportedOn P ↔ restrictOn P Y = Y :=
  ⟨fun ⟨Y', h⟩ ↦ h ▸ restrictOn_restrictOn Y', fun h ↦ ⟨Y, h⟩⟩

/-- A form lies in `supportedOn P` if and only if it vanishes off the bonds of `X`. -/
theorem mem_supportedOn_iff_forall {Y : Form1 N n} :
    Y ∈ supportedOn P ↔ ∀ σ w, (σ, w) ∉ bondsIn P → Y σ w = 0 := by
  refine ⟨fun h σ w hb ↦ ?_, fun h ↦ mem_supportedOn_iff.2 (restrictOn_eq_self h)⟩
  rw [← mem_supportedOn_iff.1 h, restrictOn_apply_of_notMem _ hb]

theorem restrictOn_mem_supportedOn (Y : Form1 N n) : restrictOn P Y ∈ supportedOn P :=
  ⟨Y, rfl⟩

/-- The forms on the bonds of `X` are a closed subspace. -/
theorem isClosed_supportedOn : IsClosed (supportedOn P (N := N) : Set (Form1 N n)) := by
  have : (supportedOn P (N := N) : Set (Form1 N n)) = {Y | restrictOn P Y = Y} :=
    Set.ext fun _ ↦ mem_supportedOn_iff
  rw [this]
  exact isClosed_eq (restrictOn P).continuous continuous_id

/-! ### The supremum norm on the bonds of a set -/

variable [NeZero n]

/-- `δ_b Z` has the norm of `Z`. -/
@[simp]
theorem norm_single (b : Fin 4 × Site n) (Z : Mat) : ‖single b Z‖ = ‖Z‖ := by
  rw [single_apply_eq_piSingle, Pi.norm_single, Pi.norm_single]

/-- `‖δ_b‖ ≤ 1` as an operator from the matrices to the forms with the supremum norm. -/
theorem norm_single_le_one (b : Fin 4 × Site n) : ‖(single b : Mat →L[ℂ] Form1 N n)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z ↦ by rw [norm_single, one_mul]

/-- The value of a form at a bond is at most its supremum norm. -/
theorem norm_apply_le (Y : Form1 N n) (σ : Fin 4) (w : Site n) : ‖Y σ w‖ ≤ ‖Y‖ :=
  (norm_le_pi_norm (Y σ) w).trans (norm_le_pi_norm Y σ)

variable (P) in
/-- **The supremum norm `‖Y‖_{∞,X}`** of a form on the bonds of a set `X` of sites: the largest
operator norm of the values of `Y` on the bonds of `X`, those with both ends in `X`
(`supNormOn_eq_iSup`), defined as the supremum norm of the restriction of `Y` to these bonds
extended by zero (`supNormOn_apply`).

This is the norm of the Core for a form on the bonds of `X`, such as the norm `‖Y‖_c` of
`lem:unit-average-bond`.  It is not the norm of `def:norms`(i) for a form on all bonds, which takes
the supremum over the bonds with their first end in `X` (deviation ledger, #141); the two agree on
the forms which vanish off the bonds of `X` (`supportedOn`). -/
def supNormOn : Seminorm ℂ (Form1 N n) :=
  (normSeminorm ℂ (Form1 N n)).comp (restrictOn P).toLinearMap

/-- **The bridge to the normed space of the forms**: `‖Y‖_{∞,X}` is the supremum norm of the form
`1_{bonds of X} Y`. -/
theorem supNormOn_apply (Y : Form1 N n) : supNormOn P Y = ‖restrictOn P Y‖ :=
  rfl

/-- The value at a bond of `X` is at most `‖Y‖_{∞,X}`. -/
theorem norm_apply_le_supNormOn (Y : Form1 N n) {b : Fin 4 × Site n} (hb : b ∈ bondsIn P) :
    ‖Y b.1 b.2‖ ≤ supNormOn P Y := by
  rw [supNormOn_apply, ← restrictOn_apply_of_mem Y hb]
  exact norm_apply_le _ _ _

/-- `‖Y‖_{∞,X} ≤ a` if and only if the values of `Y` on the bonds of `X` have norms at most `a`,
for `a ≥ 0`. -/
theorem supNormOn_le_iff {Y : Form1 N n} {a : ℝ} (ha : 0 ≤ a) :
    supNormOn P Y ≤ a ↔ ∀ b ∈ bondsIn P, ‖Y b.1 b.2‖ ≤ a := by
  refine ⟨fun h b hb ↦ (norm_apply_le_supNormOn Y hb).trans h, fun h ↦ ?_⟩
  rw [supNormOn_apply, pi_norm_le_iff_of_nonneg ha]
  intro σ
  rw [pi_norm_le_iff_of_nonneg ha]
  intro w
  by_cases hb : (σ, w) ∈ bondsIn P
  · simpa [hb] using h _ hb
  · simpa [hb] using ha

/-- **Monotonicity of `‖·‖_{∞,X}` in the norms of the values**: if the values of `Y` on the bonds
of `X` have norms at most those of `Y'`, then `‖Y‖_{∞,X} ≤ ‖Y'‖_{∞,X}`. -/
theorem supNormOn_le_of_norm_le {Y Y' : Form1 N n}
    (h : ∀ b ∈ bondsIn P, ‖Y b.1 b.2‖ ≤ ‖Y' b.1 b.2‖) : supNormOn P Y ≤ supNormOn P Y' :=
  (supNormOn_le_iff (apply_nonneg _ _)).2 fun b hb ↦ (h b hb).trans (norm_apply_le_supNormOn Y' hb)

/-- The real part `ℜ Y = (Y + Y^*)/2` of a form, taken bond by bond, has `‖·‖_{∞,X}` at most that
of the form: `‖ℜ Z‖ ≤ ‖Z‖` in the operator norm (Mathlib's `realPart.norm_le`). -/
theorem supNormOn_realPart_le (Y : Form1 N n) : supNormOn P (ℜ Y : Form1 N n) ≤ supNormOn P Y :=
  supNormOn_le_of_norm_le fun b _ ↦ by
    rw [Pi.realPart_apply, Pi.realPart_apply]
    exact realPart.norm_le (Y b.1 b.2)

/-- The imaginary part `ℑ Y = (Y - Y^*)/(2i)` of a form, taken bond by bond, has `‖·‖_{∞,X}` at
most that of the form (Mathlib's `imaginaryPart.norm_le`). -/
theorem supNormOn_imaginaryPart_le (Y : Form1 N n) :
    supNormOn P (ℑ Y : Form1 N n) ≤ supNormOn P Y :=
  supNormOn_le_of_norm_le fun b _ ↦ by
    rw [Pi.imaginaryPart_apply, Pi.imaginaryPart_apply]
    exact imaginaryPart.norm_le (Y b.1 b.2)

/-- **`‖Y‖_{∞,X}` is the largest norm of the values of `Y` on the bonds of `X`** (`0` if `X` has
no bonds). -/
theorem supNormOn_eq_iSup (Y : Form1 N n) :
    supNormOn P Y = ⨆ b : bondsIn P, ‖Y b.1.1 b.1.2‖ := by
  have hbdd : BddAbove (Set.range fun b : bondsIn P ↦ ‖Y b.1.1 b.1.2‖) :=
    ⟨supNormOn P Y, Set.forall_mem_range.2 fun b ↦ norm_apply_le_supNormOn Y b.2⟩
  refine le_antisymm ((supNormOn_le_iff (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).2
    fun b hb ↦ le_ciSup hbdd ⟨b, hb⟩) ?_
  exact Real.iSup_le (fun b ↦ norm_apply_le_supNormOn Y b.2) (apply_nonneg _ _)

/-- **Locality**: `‖Y‖_{∞,X}` reads the values of `Y` on the bonds of `X` only. -/
theorem supNormOn_congr {Y Y' : Form1 N n} (h : ∀ b ∈ bondsIn P, Y b.1 b.2 = Y' b.1 b.2) :
    supNormOn P Y = supNormOn P Y' := by
  rw [supNormOn_apply, supNormOn_apply, restrictOn_eq_restrictOn_iff.2 h]

/-- On the forms on the bonds of `X`, extended by zero, `‖·‖_{∞,X}` is the norm of the forms. -/
theorem supNormOn_of_mem_supportedOn {Y : Form1 N n} (hY : Y ∈ supportedOn P) :
    supNormOn P Y = ‖Y‖ := by
  rw [supNormOn_apply, mem_supportedOn_iff.1 hY]

/-- On the whole lattice, `‖·‖_{∞,X}` is the norm of the forms. -/
theorem supNormOn_of_forall (h : ∀ w, P w) (Y : Form1 N n) : supNormOn P Y = ‖Y‖ := by
  rw [supNormOn_apply, restrictOn_of_forall h, one_apply_eq_self]

@[simp]
theorem supNormOn_top (Y : Form1 N n) : supNormOn (⊤ : Site n → Prop) Y = ‖Y‖ :=
  supNormOn_of_forall (fun _ ↦ trivial) Y

@[simp]
theorem supNormOn_restrictOn (Y : Form1 N n) : supNormOn P (restrictOn P Y) = supNormOn P Y := by
  rw [supNormOn_apply, supNormOn_apply, restrictOn_restrictOn]

/-- `‖Y‖_{∞,X}` grows with `X`. -/
theorem supNormOn_mono (h : ∀ w, P w → Q w) (Y : Form1 N n) : supNormOn P Y ≤ supNormOn Q Y :=
  (supNormOn_le_iff (apply_nonneg _ _)).2 fun _ hb ↦
    norm_apply_le_supNormOn Y (bondsIn_mono h hb)

/-- `‖Y‖_{∞,X}` is at most the supremum norm of `Y`. -/
theorem supNormOn_le_norm (Y : Form1 N n) : supNormOn P Y ≤ ‖Y‖ :=
  (supNormOn_le_iff (norm_nonneg _)).2 fun b _ ↦
    (norm_le_pi_norm (Y b.1) b.2).trans (norm_le_pi_norm Y b.1)

/-- `‖·‖_{∞,X}` is continuous for the supremum norm of the forms. -/
theorem continuous_supNormOn : Continuous (supNormOn P (N := N)) :=
  continuous_norm.comp (restrictOn P).continuous

/-- A form carried by one bond has `‖·‖_{∞,X}` at most the norm of its value. -/
theorem supNormOn_single_le (b : Fin 4 × Site n) (Z : Mat) : supNormOn P (single b Z) ≤ ‖Z‖ :=
  (supNormOn_le_norm _).trans_eq (norm_single b Z)

/-- A form carried by a bond of `X` has the norm of its value. -/
theorem supNormOn_single_of_mem {b : Fin 4 × Site n} (hb : b ∈ bondsIn P) (Z : Mat) :
    supNormOn P (single b Z) = ‖Z‖ := by
  rw [supNormOn_apply, restrictOn_single_of_mem hb, norm_single]

end Form1

end CoreLean
