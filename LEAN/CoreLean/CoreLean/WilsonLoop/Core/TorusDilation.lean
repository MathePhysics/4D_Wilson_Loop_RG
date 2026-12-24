module

public import CoreLean.WilsonLoop.Core.TorusLatticesPatches

@[expose] public section

/-!
# The dilation of the continuum torus — rescaling `(ℝ/pℤ)⁴` onto `(ℝ/qℤ)⁴`

Upstream's torus of side `p` is `CoreLean.Lattices.Tor p = (ℝ/pℤ)⁴` with the sup norm of the
coordinates (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`).  The same torus
read in two units of length has two sides `p` and `q`; the change of units is the dilation
`z ↦ (q/p) z`, coordinatewise Mathlib's `AddCircle.equivAddCircle`.  It multiplies every length by
`q/p`: the norm, the distance, the spacings of the lattices `Lat p a`, the cells and the distance
`setDist` of two sets.

## Main definitions

* `CoreLean.Lattices.torDilate p q hp hq`: the dilation `Tor p ≃+ Tor q`, `z ↦ (p⁻¹ q) z`.

## Main statements

* `CoreLean.Lattices.torDilate_refl`, `torDilate_symm`, `torDilate_trans`: the dilations form a
  groupoid, with the factors multiplying.
* `CoreLean.Lattices.norm_torDilate`, `dist_torDilate`: lengths are multiplied by `|p⁻¹ q|`.
* `CoreLean.Lattices.torDilate_mem_Lat_iff`: the dilation maps the lattice of spacing `a` onto the
  lattice of spacing `p⁻¹ q a`.
* `CoreLean.Lattices.torDilate_mem_cell_iff`: it maps the cell of side `a` at `y` onto the cell of
  side `|p⁻¹ q| a` at the image of `y`.
* `CoreLean.Lattices.setDist_image_torDilate`: it multiplies `setDist` by `|p⁻¹ q|`.

## Implementation notes

The factor is written `p⁻¹ * q`, the form of `AddCircle.equivAddCircle_apply_mk`, so that the
lemmas about the coordinates rewrite without a commutation.  Everything takes only `p ≠ 0` and
`q ≠ 0`, as Mathlib's `equivAddCircle`; lengths are multiplied by `|p⁻¹ q|`.  The rescaling
lemmas of the circles (`equivAddCircle_symm`, `_refl`, `_trans`) hold over any field.

## References

* Core, `def:lattices`; [WL], the proof of `lem:infinite-volume` (the change of units).
-/

noncomputable section

namespace AddCircle

section Field

variable {𝕜 : Type*} [Field 𝕜] {p q r : 𝕜}

/-- The inverse of the rescaling of the circles is the rescaling back. -/
@[simp]
theorem equivAddCircle_symm (hp : p ≠ 0) (hq : q ≠ 0) :
    (equivAddCircle p q hp hq).symm = equivAddCircle q p hq hp := by
  ext x
  induction x using QuotientAddGroup.induction_on
  simp

/-- The rescaling of the circle onto itself is the identity. -/
@[simp]
theorem equivAddCircle_refl (hp : p ≠ 0) : equivAddCircle p p hp hp = AddEquiv.refl _ := by
  ext x
  induction x using QuotientAddGroup.induction_on
  simp [inv_mul_cancel₀ hp]

/-- Two rescalings of circles compose to the rescaling. -/
theorem equivAddCircle_trans (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (equivAddCircle p q hp hq).trans (equivAddCircle q r hq hr) = equivAddCircle p r hp hr := by
  ext x
  induction x using QuotientAddGroup.induction_on
  simp only [AddEquiv.trans_apply, equivAddCircle_apply_mk]
  congr 1
  field_simp

end Field

variable {p q : ℝ}

/-- `‖t x‖ = |t| ‖x‖` on circles whose periods are in the ratio `t` (Mathlib's `norm_coe_mul`
with the period `t p` given as `q`). -/
private theorem norm_coe_mul_of_eq {t : ℝ} (h : q = t * p) (x : ℝ) :
    ‖((t * x : ℝ) : AddCircle q)‖ = |t| * ‖(x : AddCircle p)‖ := by
  subst h
  exact norm_coe_mul p x t

/-- **The rescaling of the circles multiplies the norm by the ratio of the periods.** -/
theorem norm_equivAddCircle (hp : p ≠ 0) (hq : q ≠ 0) (x : AddCircle p) :
    ‖equivAddCircle p q hp hq x‖ = |p⁻¹ * q| * ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  have hpq : q = p⁻¹ * q * p := by field_simp
  change ‖equivAddCircle p q _ _ (x : AddCircle p)‖ = |p⁻¹ * q| * ‖(x : AddCircle p)‖
  rw [equivAddCircle_apply_mk, mul_comm x, norm_coe_mul_of_eq hpq]

end AddCircle

namespace CoreLean.Lattices

variable {p q r : ℝ}

/-- **The dilation of the torus** `(ℝ/pℤ)⁴ → (ℝ/qℤ)⁴`, `z ↦ (p⁻¹ q) z`, coordinatewise
`AddCircle.equivAddCircle`: the change of units which turns the side `p` into the side `q`. -/
def torDilate (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : Tor p ≃+ Tor q :=
  AddEquiv.piCongrRight fun _ ↦ AddCircle.equivAddCircle p q hp hq

@[simp]
theorem torDilate_apply (hp : p ≠ 0) (hq : q ≠ 0) (z : Tor p) (ν : Fin 4) :
    torDilate p q hp hq z ν = AddCircle.equivAddCircle p q hp hq (z ν) :=
  rfl

@[simp]
theorem torDilate_refl (hp : p ≠ 0) : torDilate p p hp hp = AddEquiv.refl _ := by
  ext z ν
  simp [AddCircle.equivAddCircle_refl]

@[simp]
theorem torDilate_symm (hp : p ≠ 0) (hq : q ≠ 0) :
    (torDilate p q hp hq).symm = torDilate q p hq hp := by
  ext z ν
  simp [torDilate, AddCircle.equivAddCircle_symm]

@[simp]
theorem torDilate_trans (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (torDilate p q hp hq).trans (torDilate q r hq hr) = torDilate p r hp hr := by
  ext z ν
  simp only [AddEquiv.trans_apply, torDilate_apply]
  rw [← AddEquiv.trans_apply, AddCircle.equivAddCircle_trans]

/-- **The dilation multiplies the norm by `|p⁻¹ q|`.** -/
theorem norm_torDilate (hp : p ≠ 0) (hq : q ≠ 0) (z : Tor p) :
    ‖torDilate p q hp hq z‖ = |p⁻¹ * q| * ‖z‖ := by
  have ht : 0 < |p⁻¹ * q| := abs_pos.2 (mul_ne_zero (inv_ne_zero hp) hq)
  have hc (ν : Fin 4) : ‖torDilate p q hp hq z ν‖ = |p⁻¹ * q| * ‖z ν‖ :=
    AddCircle.norm_equivAddCircle hp hq (z ν)
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ ?_) ?_
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z ν) ht.le
  · rw [← le_div_iff₀' ht]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦ ?_
    rw [le_div_iff₀' ht, ← hc]
    exact norm_le_pi_norm _ ν

/-- The dilation multiplies the distance by `|p⁻¹ q|`. -/
theorem dist_torDilate (hp : p ≠ 0) (hq : q ≠ 0) (z w : Tor p) :
    dist (torDilate p q hp hq z) (torDilate p q hp hq w) = |p⁻¹ * q| * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_torDilate hp hq]

/-- The rescaling of the circles maps the multiples of `a` onto the multiples of `p⁻¹ q a`. -/
theorem equivAddCircle_mem_LatC_iff (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} {t : AddCircle p} :
    AddCircle.equivAddCircle p q hp hq t ∈ LatC q (p⁻¹ * q * a) ↔ t ∈ LatC p a := by
  have key (s : ℤ) : AddCircle.equivAddCircle p q hp hq (((s : ℝ) * a : ℝ) : AddCircle p) =
      (((s : ℝ) * (p⁻¹ * q * a) : ℝ) : AddCircle q) := by
    rw [AddCircle.equivAddCircle_apply_mk]
    congr 1
    ring
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (AddCircle.equivAddCircle p q hp hq).injective (hs.trans (key s).symm)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, key s⟩

/-- **The dilation maps the lattice of spacing `a` onto the lattice of spacing `p⁻¹ q a`.** -/
theorem torDilate_mem_Lat_iff (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} {z : Tor p} :
    torDilate p q hp hq z ∈ Lat q (p⁻¹ * q * a) ↔ z ∈ Lat p a :=
  forall_congr' fun _ ↦ equivAddCircle_mem_LatC_iff hp hq

/-- **The dilation maps the cell of side `a` at `y` onto the cell of side `|p⁻¹ q| a` at the image
of `y`.** -/
theorem torDilate_mem_cell_iff (hp : p ≠ 0) (hq : q ≠ 0) {a : ℝ} {y z : Tor p} :
    torDilate p q hp hq z ∈ cell (|p⁻¹ * q| * a) (torDilate p q hp hq y) ↔ z ∈ cell a y := by
  have ht : 0 < |p⁻¹ * q| := abs_pos.2 (mul_ne_zero (inv_ne_zero hp) hq)
  rw [mem_cell, mem_cell, ← map_sub, norm_torDilate hp hq, mul_div_assoc,
    mul_le_mul_iff_right₀ ht]

/-- **The dilation multiplies the distance `setDist` of two sets by `|p⁻¹ q|`.** -/
theorem setDist_image_torDilate (hp : p ≠ 0) (hq : q ≠ 0) (A B : Set (Tor p)) :
    setDist (torDilate p q hp hq '' A) (torDilate p q hp hq '' B) =
      |p⁻¹ * q| * setDist A B := by
  unfold setDist
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (abs_nonneg _)]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, Set.exists_mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, (dist_torDilate hp hq x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, (dist_torDilate hp hq x y).symm⟩

end CoreLean.Lattices
