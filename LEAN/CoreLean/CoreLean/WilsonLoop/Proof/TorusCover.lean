module

public import CoreLean.WilsonLoop.Core.LinfDiam
public import CoreLean.WilsonLoop.Core.TorusAgreement
public import CoreLean.RetainedCriticalRegularAverages

/-!
# The covering map of two tori on small sets

For tori `(ℤ / n ℤ)⁴` and `(ℤ / n' ℤ)⁴` with `n ∣ n'` the covering map `p : 𝕋' → 𝕋` is the
reduction of the coordinates (`criticalRegularPeriodReduction`). [WL] (the paragraph "The two tori
of the clause (vi)" after `lem:torus-condition`) uses three facts about it: it does not increase
the `ℓ^∞`-distance, it is injective on every set whose diameter is less than the period of `𝕋`, and
a set of `𝕋` of small diameter has a lift to `𝕋'` which is isometric. The lift is a small shift
(`LocalShift`, Core `def:grid-maps`(i)) with the vector `0`, the form in which the Core's agreement
of the families of two tori (`StepFrame.FamiliesAgree`) is stated.

## Main definitions

* `LocalShift.ofBall`: the lift to `𝕋'` of a set of `𝕋` in a ball of radius `D` with
  `2 (2D + 1) < n`, as a small shift with the vector `0`.

## Main statements

* `Blocks.cd_castHom_le`, `RetainedVariational.dinf_criticalRegularPeriodReduction_le`: `p` does
  not increase distances.
* `RetainedVariational.injOn_criticalRegularPeriodReduction`: `p` is injective on every set of
  diameter less than `n`.
* `LocalShift.criticalRegularPeriodReduction_map_ofBall`: the lift is a section of `p`.
* `LocalShift.dinf_map_ofBall`: the lift is isometric on the ball.
* `LocalShift.exists_of_dinfDiam_lt`: a set of small diameter has an isometric lift which is a
  section of `p`.

## Implementation notes

The lift of a site `x` is the integer point `x₀ + (x - x₀)` with both summands represented by
their least absolute residues (`ZMod.valMinAbs`): it lies in the box of side `2D + 1` about the
representative of the centre `x₀`. This suffices for embedding objects of diameter
less than `n/16`. Comparison regions can have diameter `D = (n - 2)/4 < n/4`, where
`2 (2D + 1) < n` fails. A shift there needs a tighter box, e.g. of side `D + 1`.

The distance bounds make public the arguments of the private `critical_regular_period_cd_le`
and `critical_regular_periodReduction_dinf_le` in `RetainedCriticalRegularDomain`. For the
`Tor` and `SeqDom` representation see `Cover.IsCover.exists_gridMap` in `Core/CoverGridMap`
and the Core's `exists_lift_margin`.

## References

* [WL] `lem:torus-condition` and the paragraphs after it ("embeds", "The two tori of the clause
  (vi)"), `lem:locality`(i).
* Core `def:grid-maps`(i), `lem:polarisation-covering`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace Blocks

variable {n n' : ℕ} [NeZero n]

/-- The reduction `ℤ / n' ℤ → ℤ / n ℤ` does not increase the circular distance to `0`. -/
theorem cd_castHom_le (hd : n ∣ n') (u : ZMod n') : cd (ZMod.castHom hd (ZMod n) u) ≤ cd u := by
  conv_lhs => rw [← ZMod.coe_valMinAbs u, map_intCast]
  exact cd_intCast_le _

end Blocks

namespace RetainedVariational

open Blocks

variable {n n' : ℕ}

/-- **The covering map does not increase distances**: `|p x - p y|_∞ ≤ |x - y|_∞`. -/
theorem dinf_criticalRegularPeriodReduction_le [NeZero n] [NeZero n']
    (hd : n ∣ n') (x y : Site n') :
    dinf (criticalRegularPeriodReduction hd x) (criticalRegularPeriodReduction hd y) ≤
      dinf x y :=
  Finset.sup_le fun ν _ ↦ by
    simpa only [criticalRegularPeriodReduction, ← map_sub] using
      (cd_castHom_le hd (x ν - y ν)).trans (cd_le_dinf x y ν)

variable [NeZero n']

/-- Two sites of `𝕋'` with the same image under the covering map and at a distance less than `n`
are equal. -/
theorem eq_of_criticalRegularPeriodReduction_eq (hd : n ∣ n') {x y : Site n'}
    (h : criticalRegularPeriodReduction hd x = criticalRegularPeriodReduction hd y)
    (hxy : dinf x y < n) : x = y := by
  funext ν
  rw [← sub_eq_zero, ← ZMod.coe_valMinAbs (x ν - y ν)]
  have hν := congrFun h ν
  simp only [criticalRegularPeriodReduction] at hν
  rw [← sub_eq_zero, ← map_sub, ← ZMod.coe_valMinAbs (x ν - y ν), map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hν
  have hlt : (x ν - y ν).valMinAbs.natAbs < n := (cd_le_dinf x y ν).trans_lt hxy
  rw [Int.eq_zero_of_abs_lt_dvd hν (by rw [Int.abs_eq_natAbs]; exact_mod_cast hlt), Int.cast_zero]

/-- **The covering map is injective on every set of diameter less than the period** of the
smaller torus ([WL], "The two tori of the clause (vi)": `p` is injective on every set whose
diameter is less than half the smallest period of `𝕋`). -/
theorem injOn_criticalRegularPeriodReduction (hd : n ∣ n') {S : Finset (Site n')}
    (hS : dinfDiam S < n) : Set.InjOn (criticalRegularPeriodReduction hd) S :=
  fun _ hx _ hy h ↦
    eq_of_criticalRegularPeriodReduction_eq hd h ((dinf_le_dinfDiam hx hy).trans_lt hS)

end RetainedVariational

namespace WilsonLoop

open Blocks RetainedVariational

namespace LocalShift

variable {n n' : ℕ}

/-- The integer lift `x₀ + (x - x₀)` of a site, both summands by their least absolute residues. -/
def liftAbout (x₀ x : Site n) (μ : Fin 4) : ℤ := (x₀ μ).valMinAbs + (x μ - x₀ μ).valMinAbs

/-- The integer lift reduces to the original coordinate. -/
@[simp]
theorem intCast_liftAbout (x₀ x : Site n) (μ : Fin 4) :
    ((liftAbout x₀ x μ : ℤ) : ZMod n) = x μ := by
  simp [liftAbout, ZMod.coe_valMinAbs]

variable [NeZero n]

/-- Lifting about the centre keeps each coordinate within the radius of the ball. -/
theorem abs_liftAbout_sub_le {x₀ x : Site n} {D : ℕ} (hx : dinf x x₀ ≤ D) (μ : Fin 4) :
    |liftAbout x₀ x μ - (x₀ μ).valMinAbs| ≤ D := by
  rw [liftAbout, add_sub_cancel_left, Int.abs_eq_natAbs]
  exact_mod_cast (cd_le_dinf x x₀ μ).trans hx

/-- **The lift of a ball** of the torus `𝕋 = (ℤ / n ℤ)⁴` of radius `D` about `x₀`, with
`2 (2D + 1) < n ≤ n'`, to the torus `(ℤ / n' ℤ)⁴`: the small shift (Core `def:grid-maps`(i)) with
the vector `0` whose lifts are `x₀ + (x - x₀)` in the least absolute residues, in the box of side
`2D + 1` about `x₀` ([WL], "The two tori of the clause (vi)": the lifts of a set on which the
covering map is injective). Every set of the ball is lifted, and `d` is arbitrary since the
vector is `0`. -/
def ofBall (x₀ : Site n) (D d : ℕ) (hD : 2 * (2 * D + 1) < n) (hn : n ≤ n') (X : Set (Site n))
    (hX : ∀ x ∈ X, dinf x x₀ ≤ D) : LocalShift n n' d X where
  lift := liftAbout x₀
  v := 0
  corner μ := (x₀ μ).valMinAbs - D
  side := 2 * D + 1
  lift_spec x _ μ := intCast_liftAbout x₀ x μ
  lift_box x hx μ := by
    have h := abs_le.1 (abs_liftAbout_sub_le (hX x hx) μ)
    constructor <;> push_cast <;> omega
  side_lt := ⟨hD, hD.trans_le hn⟩
  dvd _ := dvd_zero _

variable {x₀ : Site n} {D d : ℕ} {hD : 2 * (2 * D + 1) < n} {hn : n ≤ n'} {X : Set (Site n)}
  {hX : ∀ x ∈ X, dinf x x₀ ≤ D}

/-- Coordinates of the shift in Core `def:grid-maps`(i) for a lifted ball. -/
@[simp]
theorem map_ofBall_apply (x : Site n) (μ : Fin 4) :
    (ofBall (n' := n') x₀ D d hD hn X hX).map x μ = ((liftAbout x₀ x μ : ℤ) : ZMod n') := by
  simp [map, ofBall]

/-- **The lift is a section of the covering map**: `p (x̃) = x` for every site. -/
@[simp]
theorem criticalRegularPeriodReduction_map_ofBall (hd : n ∣ n') (x : Site n) :
    criticalRegularPeriodReduction hd ((ofBall x₀ D d hD hn X hX).map x) = x := by
  funext μ
  rw [criticalRegularPeriodReduction, map_ofBall_apply, map_intCast, intCast_liftAbout]

variable [NeZero n']

/-- **The lift is isometric on the ball** ([WL] `lem:locality`(i): "the dependence set of `Γ`
embeds isometrically in `T'`"): `|x̃ - ỹ|_∞ = |x - y|_∞` for `x`, `y` within `D` of `x₀`. -/
theorem dinf_map_ofBall {x y : Site n} (hx : dinf x x₀ ≤ D) (hy : dinf y x₀ ≤ D) :
    dinf ((ofBall x₀ D d hD hn X hX).map x) ((ofBall x₀ D d hD hn X hX).map y) = dinf x y := by
  have key : ∀ μ, cd ((ofBall x₀ D d hD hn X hX).map x μ - (ofBall x₀ D d hD hn X hX).map y μ) =
      cd (x μ - y μ) := fun μ ↦ by
    have hδ : (liftAbout x₀ x μ - liftAbout x₀ y μ).natAbs ≤ 2 * D := by
      have h₁ := abs_le.1 (abs_liftAbout_sub_le hx μ)
      have h₂ := abs_le.1 (abs_liftAbout_sub_le hy μ)
      omega
    have hxy : x μ - y μ = ((liftAbout x₀ x μ - liftAbout x₀ y μ : ℤ) : ZMod n) := by
      push_cast
      rw [intCast_liftAbout, intCast_liftAbout]
    rw [map_ofBall_apply, map_ofBall_apply, ← Int.cast_sub, hxy, cd_intCast_eq (by omega),
      cd_intCast_eq (by omega)]
  simp only [dinf, key]

/-- **A set of small diameter lifts isometrically to a cover**: a set `X` of `(ℤ / n ℤ)⁴` with
`2 (2 diam X + 1) < n` has a lift to `(ℤ / n' ℤ)⁴`, `n ∣ n'`, as a small shift with the vector `0`,
which is a section of the covering map and isometric on `X`. -/
theorem exists_of_dinfDiam_lt (hd : n ∣ n') {X : Finset (Site n)}
    (hX : 2 * (2 * dinfDiam X + 1) < n) (d : ℕ) :
    ∃ τ : LocalShift n n' d (X : Set (Site n)),
      (∀ x, criticalRegularPeriodReduction hd (τ.map x) = x) ∧
        ∀ x ∈ X, ∀ y ∈ X, dinf (τ.map x) (τ.map y) = dinf x y := by
  have hn : n ≤ n' := Nat.le_of_dvd (NeZero.pos n') hd
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨ofBall 0 0 d (by simpa using hX) hn _ (by simp), fun x ↦ by simp, by simp⟩
  have hball : ∀ x ∈ X, dinf x x₀ ≤ dinfDiam X := fun x hx ↦ dinf_le_dinfDiam hx hx₀
  exact ⟨ofBall x₀ (dinfDiam X) d hX hn _ hball, fun x ↦ by simp,
    fun x hx y hy ↦ dinf_map_ofBall (hball x hx) (hball y hy)⟩

end LocalShift

end WilsonLoop

end CoreLean
