module

public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.DivergenceForm
public import CoreLean.WilsonLoop.Core.FieldSize
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.SiteBoxOscillation

/-!
# The oscillation of a field near a centre — values and first differences at the trivial gauge field

Supplement `S-lem:two-lattice-current`, the proof of (iii), Step 3: the values and the first
differences of a form `𝐀` on `T^{(-1)}` at two sites within the `ℓ^∞`-distance `3a₀` of a site `Ly`
of `T^{(0)}` differ by little.  Each site is joined to the centre `o = Ly` by a shortest path of at
most `12L` bonds of `T^{(-1)}` (`|x - o|₁ ≤ 4|x - o|_∞`), each of whose steps changes `𝐀` by at most
`a_{-1} ϱ / a_j²`; the first differences are compared by the Hölder bound `eq:holder` when
`|x - o|₁ ≤ a_j`, and by twice their supremum otherwise.  At the trivial gauge field the transports
are trivial, and nothing but the two sizes of `𝐀` and its Hölder bound enters.

## Main statements

* `IsFieldOfSize.norm_sub_le_of_dinf_le`, `IsFieldOfSize.norm_sub_le_of_dinf_le_of_dinf_le`: the
  values of a field of size `ϱ` at the trivial gauge field near a centre.
* `HolderBoundOn.norm_sub_le_of_dinf_le`: a Hölder bound at the trivial gauge field between the
  centre and a nearby site.
* `IsFieldOfSize.norm_Dfw_sub_le_of_dinf_le`,
  `IsFieldOfSize.norm_Dfw_sub_le_of_dinf_le_of_dinf_le`: the first differences near a centre.
* `IsFieldOfSize.current_data_oscillation_le`: the two bounds in the grid of the first step of run
  B, for sites within `3a₀` of a site of `S`, from the sizes on `S⁺`.

## Implementation notes

The neighbourhood `S⁺` is written `siteNbhd (S.image (up h m (k + 1) 0)) (6L)`, which is
`liftNbhd S (6L)` by definition, so that this file lies below `Core/TwoLatticeCurrent.lean`.

## References

* Supplement `S-lem:two-lattice-current`, the proof of (iii), Step 3.
* Core `eq:holder`, `def:local-divergence-form`.
-/

@[expose] public section

open Finset

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths MultiscaleAverages

variable {N : ℕ}

/-! ### Values near a centre -/

namespace IsFieldOfSize

variable {S : Scales} {X : Finset (Site S.size)} {i : ℕ} {ϱ : ℝ} {A : Form1 N S.size}
  {o x z : Site S.size} {r : ℕ}

/-- The size is not negative, if `X` contains a bond. -/
theorem nonneg (hA : IsFieldOfSize S 1 X i ϱ A) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn X) :
    0 ≤ ϱ :=
  (mul_nonneg (S.spacing_pos i).le (norm_nonneg _)).trans (hA.A_le b hb)

/-- The size is not negative, if `X` contains the sites near a site `o`. -/
theorem nonneg_of_siteBox_subset (hA : IsFieldOfSize S 1 X i ϱ A) (hX : siteBox o 1 ⊆ X) :
    0 ≤ ϱ :=
  hA.nonneg (b := (0, o)) (mem_bondsIn.2 ⟨hX (self_mem_siteBox o _),
    hX (mem_siteBox.2 (by rw [dinf_comm]; exact dinf_self_add_unit o 0))⟩)

/-- **One step changes a field of size `ϱ` by at most `a₀ ϱ / a_i²`** at the trivial gauge field,
when the plaquette `p_{κν}(y)` lies in `X`. -/
theorem norm_add_unit_sub_le (hA : IsFieldOfSize S 1 X i ϱ A) {y : Site S.size} {κ ν : Fin 4}
    (hy : plaqCorners y κ ν ⊆ X) :
    ‖A ν (y + unit _ κ) - A ν y‖ ≤ S.spacing 0 * (ϱ / S.spacing i ^ 2) := by
  have ha := S.spacing_pos 0
  have h := hA.grad_le y κ ν hy
  simp only [Dfw, Pi.one_apply, Ad_one, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le] at h
  rwa [← le_div_iff₀' (by positivity [S.spacing_pos i]), inv_mul_le_iff₀ ha] at h

/-- **The values of a field near a centre** (Supplement `S-lem:two-lattice-current`, the proof of
(iii), Step 3): at the trivial gauge field, if the sites within the `ℓ^∞`-distance `r + 1` of `o`
lie in `X`, then for `|x - o|_∞ ≤ r` a shortest path of `|x - o|₁` bonds from `o` to `x` gives
`a_i ‖𝐀_ν(x) - 𝐀_ν(o)‖ ≤ |x - o|₁ L^{-i} ϱ`. -/
theorem norm_sub_le_of_dinf_le (hA : IsFieldOfSize S 1 X i ϱ A) (hX : siteBox o (r + 1) ⊆ X)
    (hx : dinf x o ≤ r) (ν : Fin 4) :
    S.spacing i * ‖A ν x - A ν o‖ ≤ d1 o x / S.L ^ i * ϱ := by
  have h := norm_sub_le_d1_mul_of_mem_siteBox (f := A ν)
    (δ := S.spacing 0 * (ϱ / S.spacing i ^ 2)) (fun b hb ↦ ?_) (mem_siteBox.2 hx)
  swap
  · obtain ⟨hy, hy'⟩ := mem_bondsIn.1 hb
    have h₁ {w : Site S.size} (hw : w ∈ siteBox o r) : w + unit _ ν ∈ X :=
      hX (mem_siteBox.2 ((dinf_triangle _ w _).trans
        (by linarith [dinf_add_unit w ν, mem_siteBox.1 hw])))
    have h₀ := (siteBox_mono o r.le_succ).trans hX
    exact hA.norm_add_unit_sub_le (plaqCorners_subset_iff.2 ⟨h₀ hy, h₀ hy', h₁ hy, h₁ hy'⟩)
  have hi := S.spacing_pos i
  calc S.spacing i * ‖A ν x - A ν o‖
      ≤ S.spacing i * (d1 o x * (S.spacing 0 * (ϱ / S.spacing i ^ 2))) := by gcongr
    _ = d1 o x * (S.spacing 0 / S.spacing i) * ϱ := by field_simp
    _ = d1 o x / S.L ^ i * ϱ := by rw [S.spacing_zero_div_spacing, div_eq_mul_inv]

/-- **The values of a field at two sites near a centre** (Supplement `S-lem:two-lattice-current`,
the proof of (iii), Step 3): at the trivial gauge field, if the sites within the `ℓ^∞`-distance
`r + 1` of `o` lie in `X`, then for `|x - o|_∞, |z - o|_∞ ≤ r`,
`a_i ‖𝐀_ν(x) - 𝐀_ν(z)‖ ≤ 8r L^{-i} ϱ`. -/
theorem norm_sub_le_of_dinf_le_of_dinf_le (hA : IsFieldOfSize S 1 X i ϱ A)
    (hX : siteBox o (r + 1) ⊆ X) (hx : dinf x o ≤ r) (hz : dinf z o ≤ r) (ν : Fin 4) :
    S.spacing i * ‖A ν x - A ν z‖ ≤ 8 * r / S.L ^ i * ϱ := by
  have hϱ := hA.nonneg_of_siteBox_subset (hX.trans' (siteBox_mono o (by omega)))
  have hL : (0 : ℝ) < S.L ^ i := by have := S.L_pos; positivity
  have hleg {w : Site S.size} (hw : dinf w o ≤ r) :
      S.spacing i * ‖A ν w - A ν o‖ ≤ 4 * r / S.L ^ i * ϱ :=
    (hA.norm_sub_le_of_dinf_le hX hw ν).trans (by
      gcongr
      rw [dinf_comm] at hw
      exact_mod_cast (d1_le_four_dinf o w).trans (by omega))
  calc S.spacing i * ‖A ν x - A ν z‖
      ≤ S.spacing i * (‖A ν x - A ν o‖ + ‖A ν z - A ν o‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (S.spacing_pos i).le
        rw [norm_sub_rev (A ν z)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * r / S.L ^ i * ϱ + 4 * r / S.L ^ i * ϱ := by
        rw [mul_add]; exact add_le_add (hleg hx) (hleg hz)
    _ = 8 * r / S.L ^ i * ϱ := by ring

end IsFieldOfSize

/-! ### First differences near a centre -/

namespace HolderBoundOn

variable {n : ℕ} [NeZero n] {X T : Finset (Site n)} {s : ℕ} {ι : Type*}
  {cell : ι → Set (Fin 4 → ℤ)} {f : ι → Form0 N n} {c β : ℝ} {o x : Site n}

/-- **A Hölder bound at the trivial gauge field between a centre and a nearby site** (Core
`eq:holder`): if the sites within the `ℓ^∞`-distance `|x - o|_∞ + 2` of a first site `o ∈ T` lie in
`X`, and the offsets of the cells lie in `[0, 2]`, then `‖f_i(x) - f_i(o)‖ ≤ c (|x - o|₁ / s)^β` for
`0 < |x - o|₁ ≤ s`. -/
theorem norm_sub_le_of_dinf_le (h : HolderBoundOn 1 X T s cell f c β)
    (hcell : ∀ i, ∀ p ∈ cell i, ∀ ν, p ν ∈ Set.Icc 0 2) (ho : o ∈ T)
    (hX : siteBox o (dinf x o + 2) ⊆ X) (h0 : 0 < d1 o x) (hs : d1 o x ≤ s) (i : ι) :
    ‖f i x - f i o‖ ≤ c * ((d1 o x : ℝ) / s) ^ β := by
  obtain ⟨γ, hγ⟩ := exists_shortest o x
  have h := h i o x γ ho (hX (mem_siteBox.2 (by omega))) hγ h0 hs fun w hw ↦
    hX (ofs_mem_siteBox_of_mem_boxHull (hcell i) hw)
  rwa [Config.hol_one, Ad_one] at h

end HolderBoundOn

namespace IsFieldOfSize

variable {S : Scales} {X T : Finset (Site S.size)} {i : ℕ} {ϱ β : ℝ} {A : Form1 N S.size}
  {o x z : Site S.size} {r : ℕ}

/-- **The first differences of a field near a centre** (Supplement `S-lem:two-lattice-current`,
the proof of (iii), Step 3, with Core `eq:holder`): at the trivial gauge field, if the sites within
the `ℓ^∞`-distance `r + 2` of `o ∈ T` lie in `X`, the field is of size `ϱ` on `X` and its gradient
has the Hölder bound `ϱ / a_i²` on `X` at the first sites `T`, then for `|x - o|_∞ ≤ r`,
`a_i² ‖(D_κ 𝐀_ν)(x) - (D_κ 𝐀_ν)(o)‖ ≤ 2 (|x - o|₁ / L^i)^β ϱ`: by the Hölder bound if
`|x - o|₁ ≤ L^i`, and by twice the supremum otherwise. -/
theorem norm_Dfw_sub_le_of_dinf_le (hA : IsFieldOfSize S 1 X i ϱ A)
    (hhol : HolderBoundOn 1 X T (S.L ^ i) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU (S.spacing 0 : ℂ) 1 A) (ϱ / S.spacing i ^ 2) β)
    (hβ : 0 ≤ β) (ho : o ∈ T) (hX : siteBox o (r + 2) ⊆ X) (hx : dinf x o ≤ r) (κ ν : Fin 4) :
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) o‖ ≤
      2 * ((d1 o x : ℝ) / S.L ^ i) ^ β * ϱ := by
  have hi := S.spacing_pos i
  have hcorner {w : Site S.size} (hw : dinf w o ≤ r) : plaqCorners w κ ν ⊆ X := by
    refine plaqCorners_subset_of_plaqCell fun p hp ↦ hX ?_
    have := ofs_mem_siteBox_of_mem_boxHull (fun _ hq ↦ mem_Icc_of_mem_plaqCell hq) (x := w)
      (x' := w) (subset_boxHull _ (Or.inl hp))
    rw [mem_siteBox] at this ⊢
    exact (dinf_triangle _ w _).trans (by rw [dinf_self] at this; omega)
  have hϱ : 0 ≤ ϱ := (by positivity : 0 ≤ S.spacing i ^ 2 * ‖_‖).trans (hA.grad_le o κ ν
    (hcorner (by simp [dinf_self])))
  have hpow : 0 ≤ ((d1 o x : ℝ) / S.L ^ i) ^ β := Real.rpow_nonneg (by positivity) _
  rcases (Nat.eq_zero_or_pos (d1 o x)).symm with h0 | h0
  · rcases le_or_gt (d1 o x) (S.L ^ i) with hs | hs
    · -- the Hölder bound
      have h := hhol.norm_sub_le_of_dinf_le (fun q p hp ↦ mem_Icc_of_mem_plaqCell hp) ho
        (hX.trans' (siteBox_mono o (by omega))) h0 hs (κ, ν)
      simp only [gradU] at h
      calc S.spacing i ^ 2 * ‖_‖ ≤ S.spacing i ^ 2 * (ϱ / S.spacing i ^ 2 *
            ((d1 o x : ℝ) / ↑(S.L ^ i)) ^ β) := by gcongr
        _ = ((d1 o x : ℝ) / S.L ^ i) ^ β * ϱ := by push_cast; field_simp
        _ ≤ 2 * ((d1 o x : ℝ) / S.L ^ i) ^ β * ϱ := by nlinarith
    · -- twice the supremum
      have h₁ : 1 ≤ ((d1 o x : ℝ) / S.L ^ i) ^ β := Real.one_le_rpow (by
        rw [one_le_div (by have := S.L_pos; positivity)]; exact_mod_cast hs.le) hβ
      calc S.spacing i ^ 2 * ‖_‖ ≤ S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x‖ +
            S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) o‖ := by
            rw [← mul_add]; gcongr; exact norm_sub_le _ _
        _ ≤ ϱ + ϱ := add_le_add (hA.grad_le x κ ν (hcorner hx))
            (hA.grad_le o κ ν (hcorner (by simp [dinf_self])))
        _ ≤ 2 * ((d1 o x : ℝ) / S.L ^ i) ^ β * ϱ := by nlinarith
  · -- the centre itself
    obtain rfl : o = x := dinf_eq_zero.1 (Nat.le_zero.1 (h0 ▸ dinf_le_d1 o x))
    simpa using mul_nonneg (mul_nonneg zero_le_two hpow) hϱ

/-- **The first differences of a field at two sites near a centre** (Supplement
`S-lem:two-lattice-current`, the proof of (iii), Step 3, with Core `eq:holder`): under the
hypotheses of `norm_Dfw_sub_le_of_dinf_le`, for `|x - o|_∞, |z - o|_∞ ≤ r`,
`a_i² ‖(D_κ 𝐀_ν)(x) - (D_κ 𝐀_ν)(z)‖ ≤ 4 (4r / L^i)^β ϱ`. -/
theorem norm_Dfw_sub_le_of_dinf_le_of_dinf_le (hA : IsFieldOfSize S 1 X i ϱ A)
    (hhol : HolderBoundOn 1 X T (S.L ^ i) (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU (S.spacing 0 : ℂ) 1 A) (ϱ / S.spacing i ^ 2) β)
    (hβ : 0 ≤ β) (ho : o ∈ T) (hX : siteBox o (r + 2) ⊆ X) (hx : dinf x o ≤ r)
    (hz : dinf z o ≤ r) (κ ν : Fin 4) :
    S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) z‖ ≤
      4 * ((4 * r : ℝ) / S.L ^ i) ^ β * ϱ := by
  have hϱ := hA.nonneg_of_siteBox_subset (hX.trans' (siteBox_mono o (by omega)))
  have hL : (0 : ℝ) < S.L ^ i := by have := S.L_pos; positivity
  have hleg {w : Site S.size} (hw : dinf w o ≤ r) :
      S.spacing i ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) w - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) o‖ ≤
        2 * ((4 * r : ℝ) / S.L ^ i) ^ β * ϱ := by
    refine (hA.norm_Dfw_sub_le_of_dinf_le hhol hβ ho hX hw κ ν).trans ?_
    gcongr
    rw [dinf_comm] at hw
    exact_mod_cast (d1_le_four_dinf o w).trans (by omega)
  calc S.spacing i ^ 2 *
        ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) z‖
      ≤ S.spacing i ^ 2 *
          (‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) x - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) o‖ +
            ‖Dfw (S.spacing 0 : ℂ) 1 κ (A ν) z - Dfw (S.spacing 0 : ℂ) 1 κ (A ν) o‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [norm_sub_rev (Dfw _ _ _ _ z)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ((4 * r : ℝ) / S.L ^ i) ^ β * ϱ + 2 * ((4 * r : ℝ) / S.L ^ i) ^ β * ϱ := by
        rw [mul_add]; exact add_le_add (hleg hx) (hleg hz)
    _ = 4 * ((4 * r : ℝ) / S.L ^ i) ^ β * ϱ := by ring

end IsFieldOfSize

/-! ### The grid of the first step of run B -/

section ChangeOfBase

variable {h m k : ℕ} [NeZero h] [NeZero m]

/-- **The values and the first differences of `𝐀` near a site of `S`** (Supplement
`S-lem:two-lattice-current`, the proof of (iii), Step 3): in the grid of the first step of run B,
with the unit `a_j` the spacing `j + 1` of the fine grid, if `a_j‖𝐀‖` and `a_j²‖∇𝐀‖` are at most
`ϱ` on `S⁺` (the sites of `T^{(-1)}` within the `ℓ^∞`-distance `6a₀` of `S`) and the Hölder bound
of `∇𝐀` on `S⁺` is `ϱ / a_j²`, all at the trivial gauge field, then at two sites `x, z` of
`T^{(-1)}` within the distance `3a₀` of a site `Ly`, `y ∈ S`,
`a_j ‖𝐀_ν(x) - 𝐀_ν(z)‖ ≤ 24 (a₀/a_j) ϱ` and
`a_j² ‖(D_κ 𝐀_ν)(x) - (D_κ 𝐀_ν)(z)‖ ≤ 48 (a₀/a_j)^β ϱ`.  The set `S⁺` is
`liftNbhd S (6L)` by definition. -/
theorem IsFieldOfSize.current_data_oscillation_le {S : Finset (Site (nn h m (k + 1) 1))} {j : ℕ}
    {ϱ β : ℝ} {A : Form1 N (nn h m (k + 1) 0)} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsFieldOfSize (ChangeOfBase.grid h m (k + 1)) 1
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) (j + 1) ϱ A)
    (hhol : HolderBoundOn 1 (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)))
      (siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1))) ((2 * h + 1) ^ (j + 1))
      (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (gradU ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 A)
      (ϱ / (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2) β)
    {y : Site (nn h m (k + 1) 1)} (hy : y ∈ S) {x z : Site (nn h m (k + 1) 0)}
    (hx : dinf x (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1))
    (hz : dinf z (up h m (k + 1) 0 y) ≤ 3 * (2 * h + 1)) (κ ν : Fin 4) :
    (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) * ‖A ν x - A ν z‖ ≤
        24 * ((ChangeOfBase.grid h m (k + 1)).spacing 1 /
          (ChangeOfBase.grid h m (k + 1)).spacing (j + 1)) * ϱ ∧
      (ChangeOfBase.grid h m (k + 1)).spacing (j + 1) ^ 2 *
          ‖Dfw ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 κ (A ν) x -
            Dfw ((ChangeOfBase.grid h m (k + 1)).spacing 0 : ℂ) 1 κ (A ν) z‖ ≤
        48 * ((ChangeOfBase.grid h m (k + 1)).spacing 1 /
          (ChangeOfBase.grid h m (k + 1)).spacing (j + 1)) ^ β * ϱ := by
  set G := ChangeOfBase.grid h m (k + 1)
  have ho : up h m (k + 1) 0 y ∈ siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)) :=
    subset_siteNbhd _ _ (mem_image_of_mem _ hy)
  have hX (t : ℕ) (ht : t ≤ 2) : siteBox (up h m (k + 1) 0 y) (3 * (2 * h + 1) + t) ⊆
      siteNbhd (S.image (up h m (k + 1) 0)) (6 * (2 * h + 1)) := fun w hw ↦
    mem_siteNbhd.2 ⟨_, mem_image_of_mem _ hy, (mem_siteBox.1 hw).trans (by omega)⟩
  have hϱ := hA.nonneg_of_siteBox_subset ((hX 0 (by omega)).trans' (siteBox_mono _ (by omega)))
  have hGL : (G.L : ℝ) = 2 * h + 1 := by norm_cast
  have hq : G.spacing 1 / G.spacing (j + 1) = ((G.L : ℝ) ^ j)⁻¹ := by
    rw [add_comm j 1, G.spacing_div_spacing_add]
  have hr : (4 * (3 * (2 * h + 1) : ℕ) : ℝ) / G.L ^ (j + 1) =
      12 * (G.spacing 1 / G.spacing (j + 1)) := by
    rw [hq, pow_succ, hGL]
    push_cast
    field_simp
    norm_num
  refine ⟨(hA.norm_sub_le_of_dinf_le_of_dinf_le (hX 1 (by omega)) hx hz ν).trans_eq ?_,
    (hA.norm_Dfw_sub_le_of_dinf_le_of_dinf_le hhol hβ ho (hX 2 le_rfl) hx hz κ ν).trans ?_⟩
  · rw [show (8 * ((3 * (2 * h + 1) : ℕ) : ℝ)) = 2 * (4 * (3 * (2 * h + 1) : ℕ) : ℝ) by ring,
      mul_div_assoc, hr]
    ring
  · rw [hr, Real.mul_rpow (by norm_num) (by rw [hq]; positivity)]
    have h12 : (12 : ℝ) ^ β ≤ 12 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 12) hβ₁
    have hp : 0 ≤ (G.spacing 1 / G.spacing (j + 1)) ^ β := by
      rw [hq]; exact Real.rpow_nonneg (by positivity) _
    calc 4 * ((12 : ℝ) ^ β * (G.spacing 1 / G.spacing (j + 1)) ^ β) * ϱ
        ≤ 4 * (12 * (G.spacing 1 / G.spacing (j + 1)) ^ β) * ϱ := by gcongr
      _ = 48 * (G.spacing 1 / G.spacing (j + 1)) ^ β * ϱ := by ring

end ChangeOfBase

end CoreLean.WilsonLoop
