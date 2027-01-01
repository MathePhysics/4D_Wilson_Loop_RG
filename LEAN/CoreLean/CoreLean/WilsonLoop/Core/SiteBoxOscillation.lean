module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.FlatNumbers
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
import CoreLean.WilsonLoop.Core.AxialLift

/-!
# The oscillation of a function on a ball of sites

A function of the sites which changes by at most `δ` along every bond of a ball about `o` differs
from its value at `o` by at most `δ` times the length of a shortest path. This is used for the
values of a form at the trivial gauge field, and for a form in a gauge in which the links of the
ball are near `1`, where the covariant difference along a bond replaces the free one.

## Main statements

* `Transports.IsShortest.dinf_le`: a shortest path from `x` to `x'` runs within the
  `ℓ^∞`-distance `|x' - x|_∞` of `x`.
* `norm_sub_le_d1_mul_of_mem_siteBox`, `norm_sub_le_of_mem_siteBox`: the oscillation on a ball,
  from a bound at each bond.
* `norm_Ad_add_unit_sub_le`: the free difference along a bond in a gauge, from the covariant one.
* `norm_Ad_sub_le_of_mem_siteBox`, `norm_Ad_sub_le_of_bonds`: the oscillation in a gauge.
* `ofs_mem_siteBox_of_mem_boxHull`: the box of the cells of a pair of sites lies within the
  `ℓ^∞`-distance `|x' - x|_∞ + 2` of the first site.
* `norm_Ad_sub_le_of_holder`: the covariant difference along a bond from a Hölder bound.

## References

Supplement `lem:change-of-base`(iii), `S-lem:two-lattice-current`. Core `eq:holder`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Shortest paths and boxes near a site -/

section Geometry

variable {n : ℕ} [NeZero n]

/-- **A shortest path runs near its first site**: every site of a shortest path from `x` to `x'`
lies within the `ℓ^∞`-distance `|x' - x|_∞` of `x`, since it lies between `x` and `x'` in every
coordinate. -/
theorem _root_.CoreLean.Transports.IsShortest.dinf_le {x x' : Site n} {γ : List (Bond n)}
    (hγ : IsShortest x x' γ) {b : Bond n} (hb : b ∈ γ) :
    dinf b.site x ≤ dinf x' x ∧ dinf b.plus x ≤ dinf x' x := by
  have key {p : Site n} (hp : d1 x p + d1 p x' = d1 x x') : dinf p x ≤ dinf x' x :=
    dinf_le_iff.2 fun κ ↦ by
      have h₁ := coord_between hp κ
      have h₂ := cd_le_dinf x' x κ
      rw [cd_sub_comm] at h₂ ⊢
      omega
  obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
  exact ⟨key h₁, key h₂⟩

end Geometry

/-- The offsets of the corners of a plaquette lie in `[0, 2]`. -/
theorem mem_Icc_of_mem_plaqCell {μ ν : Fin 4} {o : Fin 4 → ℤ} (ho : o ∈ plaqCell μ ν) (κ : Fin 4) :
    o κ ∈ Set.Icc 0 2 := by
  simp only [plaqCell, Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    simp only [Pi.zero_apply, Pi.add_apply, Pi.single_apply] <;> (try split_ifs) <;> norm_num

/-- The offset of a site lies in `[0, 2]`. -/
theorem mem_Icc_of_mem_siteCell {o : Fin 4 → ℤ} (ho : o ∈ siteCell) (κ : Fin 4) :
    o κ ∈ Set.Icc 0 2 := by
  obtain rfl := ho
  simp

/-- **The box of the cells of a pair of sites lies near the first site**, for cells with offsets
between `0` and `2`, as those of a site and of a plaquette: within the `ℓ^∞`-distance
`|x' - x|_∞ + 2` of `x`. -/
theorem ofs_mem_siteBox_of_mem_boxHull {n : ℕ} [NeZero n] {cell : Set (Fin 4 → ℤ)}
    (hc : ∀ o ∈ cell, ∀ ν, o ν ∈ Set.Icc 0 2) {x x' : Site n} {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (cell ∪ (displacement x x' +ᵥ cell))) :
    ofs x z ∈ siteBox x (dinf x' x + 2) := by
  have hd (ν : Fin 4) : |displacement x x' ν| ≤ dinf x' x := by
    rw [Int.abs_eq_natAbs, natAbs_displacement, cd_sub_comm]
    exact_mod_cast cd_le_dinf x' x ν
  have key {p : Fin 4 → ℤ} (hp : p ∈ cell ∪ (displacement x x' +ᵥ cell)) (ν : Fin 4) :
      |p ν| ≤ dinf x' x + 2 := by
    have := abs_le.1 (hd ν)
    rcases hp with hp | ⟨o, ho, rfl⟩
    · have := hc p hp ν
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hc o ho ν
      simp only [vadd_eq_add, Pi.add_apply]
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  refine mem_siteBox.2 (dinf_le_iff.2 fun ν ↦ ?_)
  have e : ofs x z ν - x ν = ((z ν : ℤ) : ZMod n) := by simp [ofs]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz ν
  zify
  exact abs_le.2 ⟨(abs_le.1 (key hp ν)).1.trans h₁, h₂.trans (abs_le.1 (key hp' ν)).2⟩

/-! ### The oscillation on a ball -/

section Oscillation

variable {n : ℕ} [NeZero n] {o x : Site n} {R : ℕ}

/-- **The oscillation on a ball, by the length of a shortest path**: if `f` changes by at most `δ`
along every bond of the ball of radius `R` about `o`, then `‖f x - f o‖ ≤ |x - o|₁ δ` in it. -/
theorem norm_sub_le_d1_mul_of_mem_siteBox {E : Type*} [NormedAddCommGroup E] {f : Site n → E}
    {δ : ℝ} (hf : ∀ b ∈ bondsIn (siteBox o R), ‖f (b.2 + unit n b.1) - f b.2‖ ≤ δ)
    (hx : x ∈ siteBox o R) : ‖f x - f o‖ ≤ d1 o x * δ := by
  obtain ⟨γ, hγ⟩ := exists_shortest o x
  have hx' := mem_siteBox.1 hx
  have h := norm_pend_sub_le (W := (siteBox o R : Set (Site n)))
    (fun κ y hy hy' ↦ hf (κ, y) (mem_bondsIn.2 ⟨hy, hy'⟩)) γ o hγ.1 fun b hb ↦
      ⟨mem_siteBox.2 ((hγ.dinf_le hb).1.trans hx'), mem_siteBox.2 ((hγ.dinf_le hb).2.trans hx')⟩
  rwa [hγ.2.1, hγ.2.2] at h

/-- **The oscillation on a ball**: if `f` changes by at most `δ` along every bond of the ball of
radius `R` about `o`, then `‖f x - f o‖ ≤ 4 R δ` in it. -/
theorem norm_sub_le_of_mem_siteBox {E : Type*} [NormedAddCommGroup E] {f : Site n → E} {δ : ℝ}
    (hf : ∀ b ∈ bondsIn (siteBox o R), ‖f (b.2 + unit n b.1) - f b.2‖ ≤ δ)
    (hx : x ∈ siteBox o R) : ‖f x - f o‖ ≤ 4 * R * δ := by
  have hd : d1 o x ≤ 4 * R := by
    have := mem_siteBox.1 hx
    rw [dinf_comm] at this
    exact (d1_le_four_dinf o x).trans (Nat.mul_le_mul_left 4 this)
  refine (norm_sub_le_d1_mul_of_mem_siteBox hf hx).trans ?_
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [Nat.le_zero.1 hd]
  · have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf (0, o) (mem_bondsIn.2
      ⟨self_mem_siteBox o R, mem_siteBox.2 ((dinf_add_unit o 0).trans hR)⟩))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hδ

variable {U : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero n] in
/-- **The free difference along a bond in a gauge**, against the covariant one: the error is twice
the distance of the link to `1` in this gauge, times the value at the end of the bond. -/
theorem norm_Ad_add_unit_sub_le (hu : ∀ z, IsU (u z)) {κ : Fin 4} {z : Site n}
    (hU : IsU (U.gauge u κ z)) (f : Site n → Mat) :
    ‖Ad (u (z + unit n κ)) (f (z + unit n κ)) - Ad (u z) (f z)‖ ≤
      ‖Ad (U κ z) (f (z + unit n κ)) - f z‖ +
        2 * ‖(U.gauge u κ z : Mat) - 1‖ * ‖f (z + unit n κ)‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (Ad (U.gauge u κ z) (Ad (u (z + unit n κ)) (f (z + unit n κ)))) _).trans ?_
  rw [add_comm]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Config.gauge, Ad_gauge, ← Ad_sub, SupportCont.opNorm_Ad_unitary (hu _)]
  · rw [norm_sub_rev]
    exact (norm_Ad_sub_le_of_isU hU _).trans_eq (by rw [SupportCont.opNorm_Ad_unitary (hu _)])

/-- **The oscillation on a ball in a gauge** (for the local gauges of Supplement
`lem:change-of-base`(iii)): let the links of the ball of radius `R` about `o` be unitary and within
`t` of `1` in the gauge `u`. If `‖f‖ ≤ M` on the ball and the covariant differences of `f` along its
bonds are at most `q`, then `Ad_u f` is within `4 R (q + 2 t M)` of its value at `o`. -/
theorem norm_Ad_sub_le_of_mem_siteBox (hu : ∀ z, IsU (u z)) {t M q : ℝ}
    (hb : ∀ b ∈ bondsIn (siteBox o R),
      IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ t)
    {f : Site n → Mat} (hf : ∀ z ∈ siteBox o R, ‖f z‖ ≤ M)
    (hd : ∀ b ∈ bondsIn (siteBox o R), ‖Ad (U b.1 b.2) (f (b.2 + unit _ b.1)) - f b.2‖ ≤ q)
    (hx : x ∈ siteBox o R) :
    ‖Ad (u x) (f x) - Ad (u o) (f o)‖ ≤ 4 * R * (q + 2 * t * M) := by
  refine norm_sub_le_of_mem_siteBox (f := fun z ↦ Ad (u z) (f z)) (fun b hmem ↦ ?_) hx
  obtain ⟨hU, ht⟩ := hb b hmem
  have hM := hf _ (mem_bondsIn.1 hmem).2
  have ht₀ := (norm_nonneg _).trans ht
  exact (norm_Ad_add_unit_sub_le hu hU f).trans (add_le_add (hd b hmem) (by gcongr))

/-- **The oscillation on a ball in a gauge, with one rate** (Supplement
`lem:change-of-base`(iii)): `norm_Ad_sub_le_of_mem_siteBox` when the covariant differences are at
most `t M`, with the `t` of the links. -/
theorem norm_Ad_sub_le_of_bonds (hu : ∀ z, IsU (u z)) {t M : ℝ}
    (hb : ∀ b ∈ bondsIn (siteBox o R),
      IsU (U.gauge u b.1 b.2) ∧ ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ t)
    {f : Form0 N n} (hf : ∀ z ∈ siteBox o R, ‖f z‖ ≤ M)
    (hd : ∀ b ∈ bondsIn (siteBox o R),
      ‖Ad (U b.1 b.2) (f (b.2 + unit _ b.1)) - f b.2‖ ≤ t * M)
    (hx : x ∈ siteBox o R) :
    ‖Ad (u x) (f x) - Ad (u o) (f o)‖ ≤ 12 * R * t * M :=
  (norm_Ad_sub_le_of_mem_siteBox hu hb hf hd hx).trans_eq (by ring)

end Oscillation

/-! ### One bond of a Hölder bound -/

/-- **One bond of a Hölder bound near a centre** (Core `eq:holder`, for Supplement
`lem:change-of-base`(iii)): a form with the Hölder constant `P` at the scale `s` changes by at most
`P s^{-β}` along each bond of the ball of radius `R` about `o`, in the transported sense. The ball
of radius `R + 3` covers the box of the cells of the two ends. -/
theorem norm_Ad_sub_le_of_holder {n : ℕ} [NeZero n] {o : Site n} {R s : ℕ} {U : Config N n}
    {X : Finset (Site n)} {ι : Type*} {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {P β : ℝ}
    (h : HolderBoundOn U X X s cell f P β) (hn : 2 < n) (hs : 1 ≤ s)
    (hX : siteBox o (R + 3) ⊆ X) (i : ι) (hi : ∀ p ∈ cell i, ∀ ν, p ν ∈ Set.Icc 0 2)
    (b : Fin 4 × Site n) (hb : b ∈ bondsIn (siteBox o R)) :
    ‖Ad (U b.1 b.2) (f i (b.2 + unit _ b.1)) - f i b.2‖ ≤ P * (1 / s : ℝ) ^ β := by
  obtain ⟨hz, hz'⟩ := mem_bondsIn.1 hb
  have ht := (siteBox_mono o (show R ≤ R + 3 by omega)).trans hX
  refine h.norm_Ad_val_sub_le_mul_rpow hs hn i ⟨b.2, b.1, true⟩ (ht hz) (ht hz') fun w hw ↦ ?_
  have he : dinf (ofs b.2 w) b.2 ≤ dinf (b.2 + unit n b.1) b.2 + 2 :=
    mem_siteBox.1 (ofs_mem_siteBox_of_mem_boxHull hi hw)
  change ofs b.2 w ∈ X
  exact hX (mem_siteBox.2 ((dinf_triangle _ b.2 _).trans (by
    have := mem_siteBox.1 hz
    have := dinf_add_unit b.2 b.1
    omega)))

end CoreLean.WilsonLoop
