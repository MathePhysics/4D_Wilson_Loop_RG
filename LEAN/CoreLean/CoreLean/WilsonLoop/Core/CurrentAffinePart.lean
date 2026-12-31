module

public import CoreLean.HolderNorm
public import CoreLean.WilsonLoop.Core.CurrentUnitFunction
public import CoreLean.WilsonLoop.Core.HolderNeighbour
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzInterpolation

/-!
# The remainder of the current of a field and of its affine part

Supplement `S-lem:two-lattice-current` (iii), Step 1 (the affine forms `𝐁_{g,G}`) and Step 2.  For
a `1`-form `𝐁` on a lattice of the spacing `a` and a site `x`, the affine part `𝐁^b` at `x` has the
values `𝐁(κ, x)` and the first differences `(∇_λ 𝐁_κ)(x)` of `𝐁` at `x`.  If the first differences
of `𝐁` are Hölder continuous with the exponent `β`, the remainders `𝐅(1, 𝐁)` and `𝐅(1, 𝐁^b)` at the
bonds which begin at `x` differ by `O((a/a_j)^β ϱ²)` in the units of a spacing `a_j ≥ 2a`.

The difference `𝐁 - 𝐁^b` is small relative to the bounds of `𝐁`, by the factor `θ = (a/a_j)^β`; the
remainder is holomorphic along the complex line through `𝐁^b` and `𝐁`, and bounded on its disc of
radius `θ⁻¹`.  The lemma of Schwarz gives the factor `2θ`.

## Main definitions

* `affineForm a g H x`: the affine form `𝐁_{g,G}(κ, y) = g_κ + a Σ_λ m_λ G_{λκ}`, `y = x + a m`.
* `affinePart a A x`: the affine part `𝐁^b` of a form at the site `x`.

## Main statements

* `pow_three_smul_currentRemainder_affineForm`: `a³ 𝐅(1, 𝐁_{g,G})(μ, x) = Φ_μ(a g, a² G)`.
* `norm_unitCurrentRemainder_sub_affineOffsets_le`: Step 2 for the function `φ_μ` of the unit
  values.
* `pow_three_mul_norm_currentRemainder_sub_affinePart_le`: Step 2 on a lattice,
  `w³ ‖𝐅(1, 𝐁)(μ, x) - 𝐅(1, 𝐁^b)(μ, x)‖ ≤ 18 C₈ (a/w)^β ϱ²`, `C₈ = 512N`.
* `HolderBoundOn.norm_Dfw_sub_le_of_mem_currentStarDiffs`: the differences on the star from the
  Hölder bound `eq:holder` of the gradient.
* `pow_three_mul_norm_currentRemainder_sub_affinePart_le_of_holderBoundOn`: the same from the
  Hölder bound `eq:holder` of the gradient at the scale `w = s a`.

## Implementation notes

* The source has the constant `416 C₈`, for `ϱ ≤ min{c₆/4, 2⁻⁶}`, `c₆ = (48√N)⁻¹`.  Here the
  constant is `18 C₈` for `ϱ ≤ 2c₆/3`: the pairs of sites which enter are at the distance `a`, not
  `2a`, and the disc has the radius `θ⁻¹` instead of `θ⁻¹/4`.
* The displacements from `x` are read as signed representatives (`displacement`), so the affine
  form has the values of the source at the bonds of the star if the side of the torus is at least
  `3`.

## References

* Supplement `S-lem:two-lattice-current` (iii), Steps 1 and 2.
* Core `lem:current-expansion`(i), `eq:current-remainder`, `eq:holder`.
-/

@[expose] public section

open Finset AffineMap

open scoped Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.LatticePaths

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The unit values -/

section Unit

variable {B : Fin 4 × (Fin 4 → ℤ) → Matrix (Fin N) (Fin N) ℂ} {μ : Fin 4}

/-- **Unit values and their affine data at the origin differ by `2ε` on the star** (Supplement
`S-lem:two-lattice-current` (iii), Step 2), if the differences on the star are within `ε` of those
at the origin: a bond of the star is reached from the origin by at most two of them. -/
theorem norm_sub_affineOffsets_le {ε : ℝ}
    (hH : ∀ d ∈ currentStarDiffs μ,
      ‖offsetDiff B d.1 d.2.1 d.2.2 - offsetDiff B d.1 d.2.1 0‖ ≤ ε) :
    ∀ b ∈ currentStar μ,
      ‖(B - affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0)) b‖ ≤ 2 * ε := by
  set D := B - affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0) with hD
  have hD0 (κ : Fin 4) : D (κ, 0) = 0 := by simp [hD]
  have hDd (κ l : Fin 4) (w : Fin 4 → ℤ) :
      D (l, w + Pi.single κ 1) - D (l, w) = offsetDiff B κ l w - offsetDiff B κ l 0 := by
    rw [← offsetDiff_affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0) κ l w]
    simp only [hD, offsetDiff, Pi.sub_apply]
    abel
  have hD1 (κ l : Fin 4) : D (l, 0 + Pi.single κ 1) = 0 := by
    simpa [hD0] using hDd κ l 0
  have hH' := forall_mem_currentStarDiffs.1 hH
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hH' ν₀ hν₀).1
  refine forall_mem_currentStar.2 fun ν hν w hw ↦ ?_
  obtain ⟨h₁, h₂⟩ := hH' ν hν
  rcases hw with rfl | rfl
  · have h : (0 : ℝ) ≤ 2 * ε := by positivity
    simp only [hD0, hD1, norm_zero, h, and_self]
  obtain ⟨h₂, h₃⟩ := h₂ _ (.inr rfl)
  simp only [← hDd] at h₁ h₂ h₃
  have e : (Pi.single ν (-1) + Pi.single ν 1 : Fin 4 → ℤ) = 0 := by
    rw [← Pi.single_add, neg_add_cancel, Pi.single_zero]
  rw [e, hD0, zero_sub, norm_neg] at h₁ h₂
  refine ⟨by linarith, by simpa [e, hD0] using hε, ?_, by linarith⟩
  have := norm_le_insert' (D (ν, Pi.single ν (-1) + Pi.single μ 1)) (D (ν, Pi.single ν (-1)))
  linarith

/-- **A field and its affine part, in unit values** (Supplement `S-lem:two-lattice-current` (iii),
Step 2): let the values of `B` in `𝔤^c` be at most `m₀` on the star, its differences at the origin
at most `m₁`, and the differences on the star within `θ m₁` of those at the origin, `0 ≤ θ ≤ 1`.
Then `φ_μ(B)` is within `2θ` times the bound `eq:current-remainder` for the values `m₀ + 4m₁` and
the differences `2m₁` of `φ_μ` at the affine data of `B`. -/
theorem norm_unitCurrentRemainder_sub_affineOffsets_le [NeZero N] (hB : ∀ b, B b ∈ G.lieC)
    {m₀ m₁ θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (h₀ : ∀ b ∈ currentStar μ, ‖B b‖ ≤ m₀)
    (h₁ : ∀ κ l, ‖offsetDiff B κ l 0‖ ≤ m₁)
    (hH : ∀ d ∈ currentStarDiffs μ,
      ‖offsetDiff B d.1 d.2.1 d.2.2 - offsetDiff B d.1 d.2.1 0‖ ≤ θ * m₁)
    (hsmall : m₀ + 4 * m₁ ≤ 1 / (48 * Real.sqrt N)) :
    ‖unitCurrentRemainder hG μ B - unitCurrentRemainder hG μ
        (affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0))‖ ≤
      2 * θ * (512 * N * ((m₀ + 4 * m₁ + 2 * m₁) * (2 * m₁) + (m₀ + 4 * m₁) ^ 3)) := by
  have hm₁ : 0 ≤ m₁ := (norm_nonneg _).trans (h₁ 0 0)
  have hD := norm_sub_affineOffsets_le hH
  set A := affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0) with hA
  rcases hθ₀.eq_or_lt with rfl | hθ
  · have e : unitCurrentRemainder hG μ B = unitCurrentRemainder hG μ A :=
      dependsOn_unitCurrentRemainder hG μ fun b hb ↦
        sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hD b hb))
    simp [e]
  have hAC : ∀ b, A b ∈ G.lieC := affineOffsets_mem_lieC hG (fun _ ↦ hB _) fun _ _ ↦
    (GaugeGroup.lieCSubmodule hG).sub_mem (hB _) (hB _)
  have hline (t : ℂ) (b : Fin 4 × (Fin 4 → ℤ)) : lineMap A B t b = B b + (t - 1) • (B - A) b := by
    simp only [lineMap_apply_module', Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    module
  -- the bound on the closed disc of radius `θ⁻¹`
  have hbd (t : ℂ) (ht : ‖t‖ * θ ≤ 1) : ‖unitCurrentRemainder hG μ (lineMap A B t)‖ ≤
      512 * N * ((m₀ + 4 * m₁ + 2 * m₁) * (2 * m₁) + (m₀ + 4 * m₁) ^ 3) := by
    refine norm_unitCurrentRemainder_le hG (fun b ↦ ?_) (fun b hb ↦ ?_) (fun d hd ↦ ?_) hsmall
    · rw [hline]
      exact (GaugeGroup.lieCSubmodule hG).add_mem (hB b) ((GaugeGroup.lieCSubmodule hG).smul_mem _
        ((GaugeGroup.lieCSubmodule hG).sub_mem (hB b) (hAC b)))
    · rw [hline]
      have ht1 : ‖t - 1‖ * θ ≤ 2 := by
        have : ‖t - 1‖ ≤ ‖t‖ + 1 := by simpa using norm_sub_le t 1
        nlinarith
      refine (norm_add_le_of_le (h₀ b hb) ?_ : _ ≤ m₀ + 4 * m₁)
      rw [norm_smul]
      calc ‖t - 1‖ * ‖(B - A) b‖ ≤ ‖t - 1‖ * (2 * (θ * m₁)) := by gcongr; exact hD b hb
        _ = 2 * (‖t - 1‖ * θ) * m₁ := by ring
        _ ≤ 2 * 2 * m₁ := by gcongr
        _ = 4 * m₁ := by ring
    · have e : offsetDiff (lineMap A B t) d.1 d.2.1 d.2.2 = offsetDiff B d.1 d.2.1 0 +
          t • (offsetDiff B d.1 d.2.1 d.2.2 - offsetDiff B d.1 d.2.1 0) := by
        rw [← offsetDiff_affineOffsets (fun κ ↦ B (κ, 0)) (offsetDiff B · · 0) d.1 d.2.1 d.2.2,
          ← hA]
        simp only [offsetDiff, lineMap_apply_module', Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        module
      rw [e, two_mul]
      refine norm_add_le_of_le (h₁ _ _) ?_
      rw [norm_smul]
      calc ‖t‖ * _ ≤ ‖t‖ * (θ * m₁) := by gcongr; exact hH d hd
        _ = ‖t‖ * θ * m₁ := by ring
        _ ≤ 1 * m₁ := by gcongr
        _ = m₁ := one_mul _
  refine Complex.norm_sub_le_two_mul_mul_of_differentiableOn_lineMap
    (V := Fin 4 × (Fin 4 → ℤ) → Mat) hθ hθ₁ (fun t _ ↦ ?_) (fun t ht ↦ hbd t ?_) ?_
  · refine (analyticAt_unitCurrentRemainder hG (fun b ↦ ?_) μ).differentiableAt
      |>.differentiableWithinAt
    simp only [hline]
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
  · exact (le_div_iff₀ hθ).1 ((mem_ball_zero_iff.1 ht).le.trans_eq (one_div θ).symm)
  · simpa using hbd 1 (by simpa using hθ₁)

end Unit

/-! ### Affine forms on a lattice -/

variable {n : ℕ} [NeZero n] {a : ℂ}

/-- **The affine form `𝐁_{g,G}(κ, y) = g_κ + a Σ_λ m_λ G_{λκ}`** about the site `x`, `m` the
displacement from `x` to `y` in lattice units (Supplement `S-lem:two-lattice-current` (iii),
Step 1). -/
def affineForm (a : ℂ) (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat) (x : Site n) : Form1 N n :=
  fun κ y ↦ g κ + a • ∑ l, (displacement x y l : ℂ) • H l κ

/-- **The affine part `𝐁^b` of a form at the site `x`** (Supplement `S-lem:two-lattice-current`
(iii), Step 2): the affine form of its values and its first differences at `x`. -/
def affinePart (a : ℂ) (A : Form1 N n) (x : Site n) : Form1 N n :=
  affineForm a (A · x) (fun κ l ↦ Dfw a 1 κ (A l) x) x

/-- The unit values of the affine form of `(g, G)` on the star are the affine data of
`(a g, a² G)`. -/
theorem smul_affineForm_ofs (hn : 2 < n) (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat) (x : Site n)
    {μ : Fin 4} {b : Fin 4 × (Fin 4 → ℤ)} (hb : b ∈ currentStar μ) :
    a • affineForm a g H x b.1 (ofs x b.2) = affineOffsets (a • g) (a ^ 2 • H) b := by
  have hd : displacement x (ofs x b.2) = b.2 := displacement_ofs x fun i ↦ by
    have := currentStar_subset_offsetBox μ hb i
    push_cast at this
    omega
  simp only [affineForm, affineOffsets, hd, Pi.smul_apply, smul_add, smul_sum, smul_smul]
  congr 1
  exact sum_congr rfl fun l _ ↦ by congr 1; ring

/-- **`a³ 𝐅(1, 𝐁_{g,G})(μ, x) = Φ_μ(a g, a² G)`** (Supplement `S-lem:two-lattice-current` (iii),
Step 1), on every torus of side at least `3`. -/
theorem pow_three_smul_currentRemainder_affineForm (hn : 2 < n) (ha : a ≠ 0)
    (g : Fin 4 → G.lieCSubmodule hG) (H : Fin 4 → Fin 4 → G.lieCSubmodule hG) (μ : Fin 4)
    (x : Site n) :
    a ^ 3 • currentRemainder a hG 1 (affineForm a (fun κ ↦ g κ) (fun κ l ↦ H κ l) x) μ x =
      affineCurrentRemainder hG μ (a • g, a ^ 2 • H) := by
  rw [pow_three_smul_currentRemainder_one hG ha]
  exact dependsOn_unitCurrentRemainder hG μ fun b hb ↦ smul_affineForm_ofs hn _ _ x hb

/-- `a³ 𝐅(1, 𝐁^b)(μ, x)` is `φ_μ` of the affine data of the unit values of `𝐁`. -/
theorem pow_three_smul_currentRemainder_affinePart (hn : 2 < n) (ha : a ≠ 0) (A : Form1 N n)
    (μ : Fin 4) (x : Site n) :
    a ^ 3 • currentRemainder a hG 1 (affinePart a A x) μ x =
      unitCurrentRemainder hG μ (affineOffsets (fun κ ↦ a • A κ (ofs x 0))
        (offsetDiff (fun b ↦ a • A b.1 (ofs x b.2)) · · 0)) := by
  rw [pow_three_smul_currentRemainder_one hG ha]
  refine dependsOn_unitCurrentRemainder hG μ fun b hb ↦ ?_
  rw [affinePart, smul_affineForm_ofs hn _ _ x hb]
  congr 1
  · simp only [ofs_zero]
    rfl
  · funext κ l
    have h := Dfw_one_ofs a A κ l x 0
    rw [ofs_zero] at h
    simp only [Pi.smul_apply, h, offsetDiff, ← smul_sub, smul_smul]
    congr 1
    field_simp

/-- **A field and its affine part** (Supplement `S-lem:two-lattice-current` (iii), Step 2): let the
form `𝐁` with values in `𝔤^c` have, in the units of a spacing `w ≥ 2|a|`, values at most `ϱ` on the
star of the bond `(μ, x)`, first differences at most `ϱ` at `x`, and first differences on the star
within `(|a|/w)^β ϱ` of those at `x` (`eq:holder` for two neighbouring
sites).  If `ϱ ≤ (72√N)⁻¹`, then
`w³ ‖𝐅(1, 𝐁)(μ, x) - 𝐅(1, 𝐁^b)(μ, x)‖ ≤ 18 C₈ (|a|/w)^β ϱ²` with `C₈ = 512N`. -/
theorem pow_three_mul_norm_currentRemainder_sub_affinePart_le [NeZero N] (hn : 2 < n) (ha : a ≠ 0)
    {A : Form1 N n} (hA : ∀ κ y, A κ y ∈ G.lieC) {μ : Fin 4} {x : Site n} {w ϱ β : ℝ}
    (hβ : 0 ≤ β) (hw : 2 * ‖a‖ ≤ w) (hϱ : ϱ ≤ 1 / (72 * Real.sqrt N))
    (h₀ : ∀ b ∈ currentStar μ, w * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, w ^ 2 * ‖Dfw a 1 κ (A l) x‖ ≤ ϱ)
    (hH : ∀ d ∈ currentStarDiffs μ, w ^ 2 * ‖Dfw a 1 d.1 (A d.2.1) (ofs x d.2.2) -
      Dfw a 1 d.1 (A d.2.1) x‖ ≤ (‖a‖ / w) ^ β * ϱ) :
    w ^ 3 * ‖currentRemainder a hG 1 A μ x - currentRemainder a hG 1 (affinePart a A x) μ x‖ ≤
      18 * (512 * N) * (‖a‖ / w) ^ β * ϱ ^ 2 := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hw₀ : 0 < w := by linarith
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity) (h₁ 0 0)
  set r := ‖a‖ / w with hr
  have hr₀ : 0 < r := by positivity
  have hr₂ : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hw₀]; linarith
  have har : ‖a‖ = r * w := by rw [hr]; field_simp
  set B : Fin 4 × (Fin 4 → ℤ) → Mat := fun b ↦ a • A b.1 (ofs x b.2) with hBdef
  -- the unit values and their differences
  have hval {X : Mat} (h : w * ‖X‖ ≤ ϱ) : ‖a • X‖ ≤ r * ϱ := by
    rw [norm_smul, har, mul_assoc]
    gcongr
  have hdif {X : Mat} {c : ℝ} (h : w ^ 2 * ‖X‖ ≤ c) : ‖a ^ 2 • X‖ ≤ r ^ 2 * c := by
    rw [norm_smul, norm_pow, har, mul_pow, mul_assoc]
    gcongr
  have hBd (κ l : Fin 4) (z : Fin 4 → ℤ) :
      offsetDiff B κ l z = a ^ 2 • Dfw a 1 κ (A l) (ofs x z) := by
    rw [Dfw_one_ofs, smul_smul, show a ^ 2 * a⁻¹ = a by field_simp]
    simp only [hBdef, offsetDiff, smul_sub]
  have hBd0 (κ l : Fin 4) : offsetDiff B κ l 0 = a ^ 2 • Dfw a 1 κ (A l) x := by
    rw [hBd, ofs_zero]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hsmall : r * ϱ + 4 * (r ^ 2 * ϱ) ≤ 1 / (48 * Real.sqrt N) := calc
    r * ϱ + 4 * (r ^ 2 * ϱ) = r * (1 + 4 * r) * ϱ := by ring
    _ ≤ 1 / 2 * (1 + 4 * (1 / 2)) * (1 / (72 * Real.sqrt N)) := by gcongr
    _ = 1 / (48 * Real.sqrt N) := by field_simp; norm_num
  have h := norm_unitCurrentRemainder_sub_affineOffsets_le hG (B := B) (μ := μ) (m₀ := r * ϱ)
    (m₁ := r ^ 2 * ϱ) (θ := r ^ β) (fun b ↦ (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA _ _))
    (by positivity) (Real.rpow_le_one hr₀.le (by linarith) hβ) (fun b hb ↦ hval (h₀ b hb))
    (fun κ l ↦ by rw [hBd0]; exact hdif (h₁ κ l))
    (fun d hd ↦ by
      rw [hBd, hBd0, ← smul_sub, mul_left_comm]
      exact hdif (hH d hd)) hsmall
  rw [← pow_three_smul_currentRemainder_one hG ha,
    ← pow_three_smul_currentRemainder_affinePart hG hn ha, ← smul_sub, norm_smul, norm_pow,
    har] at h
  have h27 : 27 * ϱ ≤ 1 := by
    have h1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h2 : 1 / (72 * Real.sqrt N) ≤ 1 / 72 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- `(r + 6r²) 2r² ϱ² + (r + 4r²)³ ϱ³ ≤ 9 r³ ϱ²`, as `r ≤ 1/2` and `27ϱ ≤ 1`
  have hpoly : (r * ϱ + 4 * (r ^ 2 * ϱ) + 2 * (r ^ 2 * ϱ)) * (2 * (r ^ 2 * ϱ)) +
      (r * ϱ + 4 * (r ^ 2 * ϱ)) ^ 3 ≤ r ^ 3 * (9 * ϱ ^ 2) := calc
    _ = r ^ 3 * ((2 + 12 * r) * ϱ ^ 2 + (1 + 4 * r) ^ 3 * ϱ * ϱ ^ 2) := by ring
    _ ≤ r ^ 3 * ((2 + 12 * (1 / 2)) * ϱ ^ 2 + (1 + 4 * (1 / 2)) ^ 3 * ϱ * ϱ ^ 2) := by gcongr
    _ = r ^ 3 * ((8 + 27 * ϱ) * ϱ ^ 2) := by ring
    _ ≤ r ^ 3 * ((8 + 1) * ϱ ^ 2) := by gcongr
    _ = r ^ 3 * (9 * ϱ ^ 2) := by ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hr₀ 3)
  calc r ^ 3 * (w ^ 3 * _) = (r * w) ^ 3 * _ := by rw [mul_pow, mul_assoc]
    _ ≤ _ := h
    _ ≤ 2 * r ^ β * (512 * N * (r ^ 3 * (9 * ϱ ^ 2))) := by gcongr
    _ = r ^ 3 * (18 * (512 * N) * r ^ β * ϱ ^ 2) := by ring

omit [NeZero n] in
/-- The box of a plaquette cell and of its translate by `-e_ν` lies in `[-2, 2]⁴`. -/
private theorem abs_le_two_of_mem_boxHull_plaqCell {κ l ν : Fin 4} {z : Fin 4 → ℤ}
    (hz : z ∈ boxHull (plaqCell κ l ∪ ((Pi.single ν (-1) : Fin 4 → ℤ) +ᵥ plaqCell κ l)))
    (i : Fin 4) : |z i| ≤ 2 := by
  have h1 (j : Fin 4) : 0 ≤ (Pi.single j 1 : Fin 4 → ℤ) i ∧ (Pi.single j 1 : Fin 4 → ℤ) i ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have h2 : -1 ≤ (Pi.single ν (-1) : Fin 4 → ℤ) i ∧ (Pi.single ν (-1) : Fin 4 → ℤ) i ≤ 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hcell : ∀ p ∈ plaqCell κ l, 0 ≤ p i ∧ p i ≤ 2 := by
    rintro p (rfl | rfl | rfl | rfl)
    · simp
    · exact ⟨(h1 κ).1, (h1 κ).2.trans one_le_two⟩
    · exact ⟨(h1 l).1, (h1 l).2.trans one_le_two⟩
    · exact ⟨add_nonneg (h1 κ).1 (h1 l).1, add_le_add (h1 κ).2 (h1 l).2⟩
  have hP : ∀ p ∈ plaqCell κ l ∪ ((Pi.single ν (-1) : Fin 4 → ℤ) +ᵥ plaqCell κ l),
      -2 ≤ p i ∧ p i ≤ 2 := by
    rintro p (hp | ⟨q, hq, rfl⟩)
    · exact ⟨by linarith [(hcell p hp).1], (hcell p hp).2⟩
    · simp only [vadd_eq_add, Pi.add_apply]
      have := hcell q hq
      omega
  obtain ⟨p, hp, p', hp', h₁, h₂⟩ := hz i
  exact abs_le.2 ⟨(hP p hp).1.trans h₁, h₂.trans (hP p' hp').2⟩

/-- **The differences of the gradient on the star from `eq:holder`** (Supplement
`S-lem:two-lattice-current` (iii), Step 2): if the gradient of a form has the Hölder bound `c` at
the scale `s ≥ 1` on a set `X` of sites which contains the cube of the points within the
`ℓ^∞`-distance `2` of `x ∈ T`, then the differences of the gradient on the star of a bond at `x`
are within `c (1/s)^β` of those at `x`. -/
theorem HolderBoundOn.norm_Dfw_sub_le_of_mem_currentStarDiffs (hn : 2 < n) {A : Form1 N n}
    {μ : Fin 4} {x : Site n} {s : ℕ} {c β : ℝ} (hc : 0 ≤ c) (hs : 1 ≤ s)
    {X T : Finset (Site n)} (hxT : x ∈ T) (hX : ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ 2) → ofs x z ∈ X)
    (hH : HolderBoundOn 1 X T s (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (Transports.gradU a 1 A) c β) :
    ∀ d ∈ currentStarDiffs μ,
      ‖Dfw a 1 d.1 (A d.2.1) (ofs x d.2.2) - Dfw a 1 d.1 (A d.2.1) x‖ ≤ c * (1 / s : ℝ) ^ β := by
  -- `eq:holder` for the neighbours `x` and `x - e_ν`
  have hnb (ν κ l : Fin 4) :
      ‖Dfw a 1 κ (A l) (ofs x (Pi.single ν (-1))) - Dfw a 1 κ (A l) x‖ ≤
        c * (1 / s : ℝ) ^ β := by
    have hd : displacement x (Bond.plus ⟨x, ν, false⟩) = Pi.single ν (-1) :=
      displacement_site_plus hn ⟨x, ν, false⟩
    have e : (Bond.plus ⟨x, ν, false⟩ : Site n) = ofs x (Pi.single ν (-1)) := by
      rw [← hd, ofs_displacement]
    have hcell : ∀ z ∈ boxHull (plaqCell κ l ∪
        (displacement x (Bond.plus ⟨x, ν, false⟩) +ᵥ plaqCell κ l)), ofs x z ∈ X := by
      rw [hd]
      exact fun z hz ↦ hX z (abs_le_two_of_mem_boxHull_plaqCell hz)
    have h := hH.norm_Ad_val_sub_le_mul_rpow hs hn (κ, l) ⟨x, ν, false⟩ hxT
      (e ▸ hX _ fun i ↦ by simp only [Pi.single_apply]; split_ifs <;> simp) hcell
    rw [e] at h
    simpa only [Config.val, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one, Ad_one,
      Transports.gradU] using h
  have hpos : 0 ≤ c * (1 / s : ℝ) ^ β := by positivity
  refine forall_mem_currentStarDiffs.2 fun ν _ ↦ ⟨hnb ν ν ν, ?_⟩
  rintro w (rfl | rfl)
  · simpa [ofs_zero] using hpos
  · exact ⟨hnb ν ν μ, hnb ν μ ν⟩

/-- **A field and its affine part, from the Hölder bound `eq:holder` of the gradient** (Supplement
`S-lem:two-lattice-current` (iii), Step 2): `pow_three_mul_norm_currentRemainder_sub_affinePart_le`
at the spacing `w = s|a|`, `s ≥ 2`, for a form whose gradient has the Hölder bound `ϱ/w²` at the
scale `s` on a set `X` of sites which contains the cube of the points within the `ℓ^∞`-distance `2`
of `x`. -/
theorem pow_three_mul_norm_currentRemainder_sub_affinePart_le_of_holderBoundOn [NeZero N]
    (hn : 2 < n) (ha : a ≠ 0) {A : Form1 N n} (hA : ∀ κ y, A κ y ∈ G.lieC) {μ : Fin 4}
    {x : Site n} {s : ℕ} {ϱ β : ℝ} (hβ : 0 ≤ β) (hs : 2 ≤ s) (hϱ : ϱ ≤ 1 / (72 * Real.sqrt N))
    {X T : Finset (Site n)} (hxT : x ∈ T) (hX : ∀ z : Fin 4 → ℤ, (∀ i, |z i| ≤ 2) → ofs x z ∈ X)
    (h₀ : ∀ b ∈ currentStar μ, (s * ‖a‖) * ‖A b.1 (ofs x b.2)‖ ≤ ϱ)
    (h₁ : ∀ κ l, (s * ‖a‖) ^ 2 * ‖Dfw a 1 κ (A l) x‖ ≤ ϱ)
    (hH : HolderBoundOn 1 X T s (fun q : Fin 4 × Fin 4 ↦ plaqCell q.1 q.2)
      (Transports.gradU a 1 A) (ϱ / (s * ‖a‖) ^ 2) β) :
    (s * ‖a‖) ^ 3 *
        ‖currentRemainder a hG 1 A μ x - currentRemainder a hG 1 (affinePart a A x) μ x‖ ≤
      18 * (512 * N) * (1 / s : ℝ) ^ β * ϱ ^ 2 := by
  have ha₀ : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hw₀ : 0 < (s * ‖a‖) ^ 2 := by positivity
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity) (h₁ 0 0)
  have hr : ‖a‖ / (s * ‖a‖) = 1 / s := by field_simp
  have hd := hH.norm_Dfw_sub_le_of_mem_currentStarDiffs (μ := μ) hn (by positivity) (by omega)
    hxT hX
  rw [← hr]
  refine pow_three_mul_norm_currentRemainder_sub_affinePart_le hG hn ha hA hβ
    (by gcongr; exact_mod_cast hs) hϱ h₀ h₁ fun d hd' ↦ ?_
  calc _ ≤ (s * ‖a‖) ^ 2 * (ϱ / (s * ‖a‖) ^ 2 * (1 / s : ℝ) ^ β) := by gcongr; exact hd d hd'
    _ = _ := by rw [hr]; field_simp

end CoreLean.WilsonLoop
