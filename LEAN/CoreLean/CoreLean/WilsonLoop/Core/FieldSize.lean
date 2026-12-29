module

public import CoreLean.WilsonLoop.Core.CovariantLinearMaps

/-!
# The sizes of a field and of a shift — `eq:shift-domain`

The pairs of the constructions of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:evaluation-pairs`) are bounded through two sizes of a `1`-form `𝐀` on a domain `X`, at a
scale `j`, with the transports of a gauge field `U`:

* the *size of the field*, `a_j ‖𝐀‖_∞ ≤ ρ` and `a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on `X`
  (`def:pair-space`(i), (ii) for the field of a pair, `def:evaluation-pairs`(iv) for a free field);
* the *size of a shift* `(𝐀, ψ')`, the five numbers of `eq:shift-domain` (`prop:space-stability`):
  `a_j ‖𝐀‖_∞`, `a_j² ‖∇_U 𝐀‖_∞`, `a_j² ‖∇_U 𝐀‖^{(j)}_{β,X}`, `a_j² ‖ψ'‖_∞`, `a_j² ‖ψ'‖^{(j)}_{β,X}`,
  all at most `ρ` (`def:evaluation-pairs`(iii)).

The first differences `(∇_U 𝐀)_{μν}(x) = (D_{U,μ} 𝐀_ν)(x)` have the cells of the plaquettes
`p_{μν}(x)`, as the components `K` of the forms of `def:local-divergence-form`; the last four
numbers of a shift are therefore the size (`SecondEntryForms.IsOfSizeOn`) of the forms
`(∇_U 𝐀, ψ', 0)` (`SecondEntryForms.gradForms`), and the shift sizes inherit its API.

## Main definitions

* `CoreLean.WilsonLoop.IsFieldOfSize S U X j ρ 𝐀`: `a_j ‖𝐀‖_∞ ≤ ρ` and `a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on `X`.
* `IsFieldOfSizeOn` restricts the bounds to bonds and plaquettes based in a given set.
* `CoreLean.WilsonLoop.SecondEntryForms.gradForms a U 𝐀 ψ'`: the forms `(∇_U 𝐀, ψ', 0)`.
* `CoreLean.WilsonLoop.IsShiftOfSize S U X j β ρ 𝐀 ψ'`: the five numbers of `eq:shift-domain` are
  at most `ρ`.

## Main statements

* `IsFieldOfSize.mono_const`, `.mono`, `.zero`, `.add`; the same for `IsShiftOfSize`, with
  `IsShiftOfSize.of_scale_le` (a smaller scale) and `IsShiftOfSize.isFieldOfSize`.

## References

* Core `def:evaluation-pairs`(iii), (iv), `def:pair-space`(i), (ii), `prop:space-stability`,
  `eq:shift-domain`, `def:local-divergence-form`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

namespace WilsonLoop

open LatticePaths

/-! ### The forms of a shift -/

namespace SecondEntryForms

/-- **The forms `(∇_U 𝐀, ψ', 0)` of a shift** (Core `eq:shift-domain`): the `2`-form of the first
differences `(∇_U 𝐀)_{μν} = D_{U,μ} 𝐀_ν`, the function `ψ'`, and no `1`-form.  The last four
numbers of `eq:shift-domain` are the size of these forms (`IsShiftOfSize`). -/
def gradForms (a : ℂ) (U : Config N n) (A : Form1 N n) (ψ : Form0 N n) : SecondEntryForms N n :=
  ⟨fun μ ν ↦ Dfw a U μ (A ν), ψ, 0⟩

variable (a : ℂ) (U : Config N n) (A A' : Form1 N n) (ψ ψ' : Form0 N n)

@[simp] theorem gradForms_K : (gradForms a U A ψ).K = fun μ ν ↦ Dfw a U μ (A ν) := rfl

@[simp] theorem gradForms_ψ : (gradForms a U A ψ).ψ = ψ := rfl

@[simp] theorem gradForms_p : (gradForms a U A ψ).p = 0 := rfl

/-- The forms of the zero shift are zero. -/
@[simp]
theorem gradForms_zero : gradForms a U 0 0 = 0 := by
  refine SecondEntryForms.ext ?_ rfl rfl
  funext μ ν
  exact map_zero (DfwLinearMap a U μ)

/-- The forms of a shift are additive in the shift. -/
theorem gradForms_add :
    gradForms a U (A + A') (ψ + ψ') = gradForms a U A ψ + gradForms a U A' ψ' := by
  refine SecondEntryForms.ext ?_ rfl (by simp)
  funext μ ν
  exact map_add (DfwLinearMap a U μ) (A ν) (A' ν)

end SecondEntryForms

/-! ### The size of a field -/

/-- **A field of the size `ρ`** at the scale `j` on `X`, with the transports of `U` (Core
`def:pair-space`(i), (ii); `def:evaluation-pairs`(iv)): `a_j ‖𝐀‖_∞ ≤ ρ` on the bonds of `X` and
`a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on the plaquettes of `X`, the differences at the spacing `a₀`. -/
structure IsFieldOfSize (S : Scales) (U : Config N S.size) (X : Finset (Site S.size)) (j : ℕ)
    (ρ : ℝ) (A : Form1 N S.size) : Prop where
  /-- `a_j ‖𝐀‖_∞ ≤ ρ` on the bonds of `X`. -/
  A_le : ∀ b ∈ bondsIn X, S.spacing j * ‖A b.1 b.2‖ ≤ ρ
  /-- `a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on the plaquettes of `X`. -/
  grad_le : ∀ x μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ ρ

/-- **The size of a `1`-form at scale `i` on a part `T` of `X`** (Core `def:evaluation-pairs`(E3)
for one layer `T = X_i`): `a_i ‖A‖ ≤ ρ` at the bonds of `X` which begin in `T` and
`a_i² ‖∇_U A‖ ≤ ρ` at the plaquettes of `X` based in `T`.  For `T = X` it is `IsFieldOfSize`. -/
structure IsFieldOfSizeOn (S : Scales) (U : Config N S.size) (X T : Finset (Site S.size)) (i : ℕ)
    (ρ : ℝ) (A : Form1 N S.size) : Prop where
  /-- `a_i ‖A‖ ≤ ρ` at the bonds of `X` which begin in `T`. -/
  A_le : ∀ b ∈ bondsIn X, b.2 ∈ T → S.spacing i * ‖A b.1 b.2‖ ≤ ρ
  /-- `a_i² ‖∇_U A‖ ≤ ρ` at the plaquettes of `X` based in `T`. -/
  grad_le : ∀ x ∈ T, ∀ μ ν, plaqCorners x μ ν ⊆ X →
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A ν) x‖ ≤ ρ

theorem isFieldOfSizeOn_self_iff {S : Scales} {U : Config N S.size} {X : Finset (Site S.size)}
    {i : ℕ} {ρ : ℝ} {A : Form1 N S.size} :
    IsFieldOfSizeOn S U X X i ρ A ↔ IsFieldOfSize S U X i ρ A :=
  ⟨fun h ↦ ⟨fun b hb ↦ h.A_le b hb (mem_bondsIn.1 hb).1,
    fun x μ ν hx ↦ h.grad_le x (hx (mem_plaqCorners_self x μ ν)) μ ν hx⟩,
    fun h ↦ ⟨fun b hb _ ↦ h.A_le b hb, fun x _ μ ν hx ↦ h.grad_le x μ ν hx⟩⟩

namespace IsFieldOfSize

variable {S : Scales} {U : Config N S.size} {X X' : Finset (Site S.size)} {j : ℕ} {ρ ρ' : ℝ}
  {A A' : Form1 N S.size}

/-- The size weakens as the bound grows. -/
theorem mono_const (h : IsFieldOfSize S U X j ρ A) (hρ : ρ ≤ ρ') : IsFieldOfSize S U X j ρ' A :=
  ⟨fun b hb ↦ (h.A_le b hb).trans hρ, fun x μ ν hp ↦ (h.grad_le x μ ν hp).trans hρ⟩

/-- The size on `X` bounds that on a smaller set. -/
theorem mono (h : IsFieldOfSize S U X j ρ A) (hX : X' ⊆ X) : IsFieldOfSize S U X' j ρ A :=
  ⟨fun b hb ↦ h.A_le b (bondsIn_mono hX hb), fun x μ ν hp ↦ h.grad_le x μ ν (hp.trans hX)⟩

/-- The zero field is of every size `ρ ≥ 0`. -/
theorem zero (hρ : 0 ≤ ρ) : IsFieldOfSize S U X j ρ 0 :=
  ⟨fun _ _ ↦ by simpa using hρ, fun _ _ _ _ ↦ by simpa [Dfw, Ad] using hρ⟩

/-- **The sizes add**: both numbers are seminorms. -/
theorem add (h : IsFieldOfSize S U X j ρ A) (h' : IsFieldOfSize S U X j ρ' A') :
    IsFieldOfSize S U X j (ρ + ρ') (A + A') where
  A_le b hb := by
    rw [Pi.add_apply, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (S.spacing_pos j).le).trans
      (by rw [mul_add]; exact add_le_add (h.A_le b hb) (h'.A_le b hb))
  grad_le x μ ν hp := by
    rw [Pi.add_apply, ← DfwLinearMap_apply, map_add, Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
      (by rw [mul_add]; exact add_le_add (h.grad_le x μ ν hp) (h'.grad_le x μ ν hp))

end IsFieldOfSize

/-! ### The size of a shift -/

/-- **The five numbers of `eq:shift-domain` are at most `ρ`** (Core `prop:space-stability`), for a
field `𝐀` and a function `ψ'`, at the scale `j` on `X`, with the transports of the gauge field `U`:
`a_j ‖𝐀‖_∞ ≤ ρ` on the bonds of `X`, and the forms `(∇_U 𝐀, ψ', 0)` (`gradForms`) are of the size
`ρ` on `X` (`SecondEntryForms.IsOfSizeOn`): `a_j² ‖∇_U 𝐀‖_∞`, `a_j² ‖∇_U 𝐀‖^{(j)}_{β,X}`,
`a_j² ‖ψ'‖_∞`, `a_j² ‖ψ'‖^{(j)}_{β,X}` are at most `ρ`. -/
structure IsShiftOfSize (S : Scales) (U : Config N S.size) (X : Finset (Site S.size)) (j : ℕ)
    (β ρ : ℝ) (A : Form1 N S.size) (ψ : Form0 N S.size) : Prop where
  /-- `a_j ‖𝐀‖_∞ ≤ ρ` on the bonds of `X`. -/
  A_le : ∀ b ∈ bondsIn X, S.spacing j * ‖A b.1 b.2‖ ≤ ρ
  /-- The other four numbers: the forms `(∇_U 𝐀, ψ', 0)` are of the size `ρ` on `X`. -/
  forms : (SecondEntryForms.gradForms (S.spacing 0 : ℂ) U A ψ).IsOfSizeOn U X X j β ρ

namespace IsShiftOfSize

variable {S : Scales} {U : Config N S.size} {X X' : Finset (Site S.size)} {j : ℕ} {β ρ ρ' : ℝ}
  {A A' : Form1 N S.size} {ψ ψ' : Form0 N S.size}

/-- **A shift of the size `ρ` has a field of the size `ρ`**: `a_j ‖𝐀‖_∞ ≤ ρ` and
`a_j² ‖∇_U 𝐀‖_∞ ≤ ρ` on `X`. -/
theorem isFieldOfSize (h : IsShiftOfSize S U X j β ρ A ψ) : IsFieldOfSize S U X j ρ A :=
  ⟨h.A_le, fun x μ ν hp ↦ h.forms.K_le x (hp (mem_plaqCorners_self x μ ν)) μ ν hp⟩

/-- The numbers stay bounded by a larger bound. -/
theorem mono_const (h : IsShiftOfSize S U X j β ρ A ψ) (hρ : ρ ≤ ρ') :
    IsShiftOfSize S U X j β ρ' A ψ :=
  ⟨(h.isFieldOfSize.mono_const hρ).A_le, h.forms.mono_const hρ⟩

/-- The numbers on `X` bound those on a smaller set. -/
theorem mono (h : IsShiftOfSize S U X j β ρ A ψ) (hX : X' ⊆ X) : IsShiftOfSize S U X' j β ρ A ψ :=
  ⟨(h.isFieldOfSize.mono hX).A_le, h.forms.mono hX hX⟩

/-- **The zero shift** has all five numbers `0 ≤ ρ`. -/
theorem zero (hρ : 0 ≤ ρ) : IsShiftOfSize S U X j β ρ 0 0 :=
  ⟨(IsFieldOfSize.zero (U := U) hρ).A_le, by
    rw [SecondEntryForms.gradForms_zero]
    exact SecondEntryForms.IsOfSizeOn.zero U X X j β hρ⟩

/-- **The numbers add**: the five quantities are seminorms. -/
theorem add (h : IsShiftOfSize S U X j β ρ A ψ) (h' : IsShiftOfSize S U X j β ρ' A' ψ') :
    IsShiftOfSize S U X j β (ρ + ρ') (A + A') (ψ + ψ') :=
  ⟨(h.isFieldOfSize.add h'.isFieldOfSize).A_le, by
    rw [SecondEntryForms.gradForms_add]
    exact h.forms.add h'.forms⟩

/-- **A smaller scale** (Core, the third property after `def:local-divergence-form`): a shift of
the size `ρ ≥ 0` at the scale `j` is one of the size `ρ` at every scale `i ≤ j`, for an exponent
`β ≥ 0`. -/
theorem of_scale_le {i : ℕ} (h : IsShiftOfSize S U X j β ρ A ψ) (hij : i ≤ j) (hρ : 0 ≤ ρ)
    (hβ : 0 ≤ β) : IsShiftOfSize S U X i β ρ A ψ := by
  have hr0 : 0 ≤ S.spacing i / S.spacing j := div_nonneg (S.spacing_pos i).le (S.spacing_pos j).le
  have hr1 : S.spacing i / S.spacing j ≤ 1 :=
    (div_le_one (S.spacing_pos j)).2 (S.spacing_monotone hij)
  refine ⟨fun b hb ↦ ?_, (h.forms.of_scale_le hij hρ hβ).mono_const ?_⟩
  · exact (mul_le_mul_of_nonneg_right (S.spacing_monotone hij) (norm_nonneg _)).trans
      (h.A_le b hb)
  · exact mul_le_of_le_one_left hρ (pow_le_one₀ hr0 hr1)

end IsShiftOfSize

end WilsonLoop

end CoreLean
