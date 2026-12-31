module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.IntBox
public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.GaugeGroup.ReductionPhase
public import CoreLean.WilsonLoop.Lattice.AxialGauge
public import CoreLean.CurrentRemainder

/-!
# The gauge reduction of a slowly varying complex part

[WL] `lem:gauge-reduction`: on a cube `Q` of side `D` of the fine lattice, let `U = e^{iζ}` with `ζ`
in `𝔤`, and let `α` be a field in `𝔤^c` which varies slowly.  The gauge transformations
`u_t = e^{itω}`, `ω(x) = ∑_μ α(⟨x₀, x₀ + e_μ⟩) (x - x₀)_μ`, remove from `α` its constant part:
`(e^{iα}U)^{u_t} = e^{iα_t}U` on the bonds of `Q`, where `α_1` is small with the differences of `α`,
and `α_t` stays bounded and slowly varying along the path.

## Main definitions

* `CoreLean.WilsonLoop.LatticeBox.reductionField`: the field `ω` of `eq:gauge-function`.
* `CoreLean.WilsonLoop.LatticeBox.reductionGauge`: the gauge transformations `u_t`.
* `CoreLean.WilsonLoop.LatticeBox.reducedField`: the fields `α_t`.
* `CoreLean.WilsonLoop.LatticeBox.IsSlowlyVarying`: the hypotheses `eq:reduction-hypotheses`.
* `CoreLean.WilsonLoop.plainDiffBound`, `CoreLean.WilsonLoop.reductionErrorBound`,
  `CoreLean.WilsonLoop.reducedDiffBound`: the bounds `a''`, `r_Φ` and that of
  `eq:reduced-difference`.
* `CoreLean.WilsonLoop.IsReductionSmall`: the conditions `4aD, a, z ≤ ρ₀/2`.

## Main statements

For `h : B.IsSlowlyVarying G U α ζ x₀ a a' z z'`, `hc : ReductionConstants G ρ₀ c`
and `hs : IsReductionSmall ρ₀ a z D`, which are together **`lem:gauge-reduction`**:

* `LatticeBox.reductionGauge_base`, `IsSlowlyVarying.norm_reductionField_le`: `u_t(x₀) = 1` and
  `‖ω‖ ≤ 4aD`.
* `IsSlowlyVarying.gauge_eq`: `(e^{iα}U)^{u_t} = e^{iα_t}U`.
* `IsSlowlyVarying.reducedField_mem`: `α_t` has values in `𝔤^c`.
* `IsSlowlyVarying.norm_reducedField_one_le`, `IsSlowlyVarying.norm_reducedField_le`:
  `eq:reduced-phase`.
* `IsSlowlyVarying.norm_Dfw_reducedField_le`, `IsSlowlyVarying.norm_Dbw_reducedField_le`:
  `eq:reduced-difference` for the unit vectors `e_ν` and `-e_ν`.

For the use of the path `u_t` in `lem:complexified-covariance`: `reductionGauge_zero`,
`continuous_reductionGauge`, `IsSlowlyVarying.reductionGauge_mem_complexified`.

## Implementation notes

* The cube `Q` is a `LatticeBox`, of side `D < n`, and "`b, b + e` in `Q`" means that the two bonds
  and the bond which joins their initial sites are bonds of the box, so that the translation does
  not close a period.
* The hypothesis on the differences is asked for `e = e_ν` only; for `e = -e_ν` it follows.  The
  hypotheses `a' ≤ a` and `D ≥ 1` of [WL] are not needed; the second one follows from
  `x₀ + e_μ ∈ Q`.
* The fields are functions on the positive bonds (`Form1`), and `α_t(⟨x, x + e_μ⟩)` is
  `Φ(tω(x), α(⟨x, x + e_μ⟩), ζ(⟨x, x + e_μ⟩), tα(⟨x₀, x₀ + e_μ⟩))`.

## References

* [WL] `lem:gauge-reduction`, `eq:reduction-hypotheses`, `eq:gauge-function`, `eq:reduced-phase`,
  `eq:reduced-difference`.
-/

@[expose] public section

open Set CoreLean.LatticePaths

open Complex (I norm_I)

open NormedSpace (exp)

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The bounds of the lemma -/

/-- **The bound `a'' = a' + c_G z a`** of the plain differences of `α` ([WL] `lem:gauge-reduction`),
from the bound `a'` of its covariant differences. -/
def plainDiffBound (c a a' z : ℝ) : ℝ := a' + c * z * a

/-- **The bound `r_Φ = c_G [2a(4aD + 2a + z) + 4aDz]`** of the remainder of second order ([WL]
`lem:gauge-reduction`). -/
def reductionErrorBound (c a z D : ℝ) : ℝ :=
  c * (2 * a * (4 * a * D + 2 * a + z) + 4 * a * D * z)

/-- **The bound of [WL] `eq:reduced-difference`**,
`a'' + c_G z (2a + r_Φ) + c_G [(2a + z)a + (4aD + 2a + z)a'' + (4aD + 2a)z']`. -/
def reducedDiffBound (c a a' z z' D : ℝ) : ℝ :=
  plainDiffBound c a a' z + c * z * (2 * a + reductionErrorBound c a z D) +
    c * ((2 * a + z) * a + (4 * a * D + 2 * a + z) * plainDiffBound c a a' z +
      (4 * a * D + 2 * a) * z')

/-- `a'' ≥ 0`. -/
theorem plainDiffBound_nonneg {c a a' z : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hz : 0 ≤ z) : 0 ≤ plainDiffBound c a a' z := by
  unfold plainDiffBound
  positivity

/-- `r_Φ ≥ 0`. -/
theorem reductionErrorBound_nonneg {c a z D : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (hD : 0 ≤ D) : 0 ≤ reductionErrorBound c a z D := by
  unfold reductionErrorBound
  positivity

/-- The bound of `eq:reduced-difference` is nonnegative. -/
theorem reducedDiffBound_nonneg {c a a' z z' D : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (ha'' : 0 ≤ plainDiffBound c a a' z) (hz : 0 ≤ z) (hz' : 0 ≤ z') (hD : 0 ≤ D) :
    0 ≤ reducedDiffBound c a a' z z' D := by
  have := reductionErrorBound_nonneg hc ha hz hD
  unfold reducedDiffBound
  positivity

/-- **The smallness conditions `4aD, a, z ≤ ρ₀/2`** of [WL] `lem:gauge-reduction`. -/
structure IsReductionSmall (ρ a z D : ℝ) : Prop where
  /-- `4aD ≤ ρ₀/2`, the bound of `ω`. -/
  field_le : 4 * a * D ≤ ρ / 2
  /-- `a ≤ ρ₀/2`. -/
  a_le : a ≤ ρ / 2
  /-- `z ≤ ρ₀/2`. -/
  z_le : z ≤ ρ / 2

namespace LatticeBox

variable {N n : ℕ} {B : LatticeBox n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Bonds and offsets in a box -/

/-- The offsets of a site of the box lie in the cube. -/
theorem inCube_offset {x : Site n} (hx : x ∈ B.sites) : B.InCube (B.offset x) := by
  obtain ⟨m, hm, rfl⟩ := hx
  rwa [offset_ofs hm]

/-- A site of the box is the corner translated by its offsets. -/
theorem ofs_offset {x : Site n} (hx : x ∈ B.sites) : ofs B.corner (B.offset x) = x := by
  obtain ⟨m, hm, rfl⟩ := hx
  rw [offset_ofs hm]

/-- `⟨x, x + e_ν⟩` is a bond of the box if `x` is a site and `x - o + e_ν` lies in the cube. -/
theorem isBond_pos_iff {x : Site n} {ν : Fin 4} :
    B.IsBond ⟨x, ν, true⟩ ↔ x ∈ B.sites ∧ B.InCube (B.offset x + Pi.single ν 1) := by
  constructor
  · rintro ⟨m, hm, hm', rfl⟩
    exact ⟨⟨m, hm, rfl⟩, by rw [offset_ofs hm]; exact hm'⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, inCube_offset hx, h, (ofs_offset hx).symm⟩

/-- The offsets along a bond `⟨x, x + e_ν⟩` of the box: `(x + e_ν) - o = (x - o) + e_ν`. -/
theorem offset_add_unit {x : Site n} {ν : Fin 4} (h : B.IsBond ⟨x, ν, true⟩) :
    B.offset (x + unit n ν) = B.offset x + Pi.single ν 1 := by
  have := B.neZero
  obtain ⟨hx, h'⟩ := isBond_pos_iff.1 h
  rw [← offset_ofs h', ofs_add_single, ofs_offset hx, one_smul]

/-- Two bonds of the box at `x` with different directions span a square of the box. -/
theorem isBond_add_unit {x : Site n} {μ ν : Fin 4} (hμν : μ ≠ ν) (hμ : B.IsBond ⟨x, μ, true⟩)
    (hν : B.IsBond ⟨x, ν, true⟩) : B.IsBond ⟨x + unit n ν, μ, true⟩ := by
  refine isBond_pos_iff.2 ⟨by simpa [Bond.plus] using hν.plus_mem, fun σ ↦ ?_⟩
  have h1 := (isBond_pos_iff.1 hμ).2 σ
  have h2 := (isBond_pos_iff.1 hν).2 σ
  rw [offset_add_unit hν]
  rcases eq_or_ne σ μ with rfl | hσ
  · simpa [hμν] using h1
  · simpa [hσ] using h2

/-- The offsets of two sites of the box differ by at most `4D` in the `ℓ¹`-norm. -/
theorem sum_abs_offset_sub_le {x y : Site n} (hx : x ∈ B.sites) (hy : y ∈ B.sites) :
    ∑ μ, |((B.offset x μ - B.offset y μ : ℤ) : ℝ)| ≤ 4 * B.side := by
  have h (μ : Fin 4) : |((B.offset x μ - B.offset y μ : ℤ) : ℝ)| ≤ B.side := by
    obtain ⟨h1, h2⟩ := inCube_offset hx μ
    obtain ⟨h3, h4⟩ := inCube_offset hy μ
    simp only [Pi.zero_apply] at h1 h3
    rw [← Int.cast_abs]
    exact_mod_cast abs_le.2 ⟨by linarith, by linarith⟩
  calc _ ≤ ∑ _μ : Fin 4, (B.side : ℝ) := Finset.sum_le_sum fun μ _ ↦ h μ
    _ = 4 * B.side := by simp

/-- **A field with small differences in the box is nearly constant**: if the values of `f` on the
bonds `b, b + e_ν` of the box with the direction `μ` differ by at most `C`, then its values on two
bonds of the box with the direction `μ` differ by at most `4DC`.  They are joined by a chain of at
most `4D` translations by unit vectors in the box. -/
theorem norm_sub_le_of_forall_isBond {E : Type*} [SeminormedAddCommGroup E] {f : Site n → E}
    {μ : Fin 4} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ ν x, B.IsBond ⟨x, μ, true⟩ → B.IsBond ⟨x + unit n ν, μ, true⟩ → B.IsBond ⟨x, ν, true⟩ →
      ‖f (x + unit n ν) - f x‖ ≤ C)
    {x y : Site n} (hx : B.IsBond ⟨x, μ, true⟩) (hy : B.IsBond ⟨y, μ, true⟩) :
    ‖f x - f y‖ ≤ 4 * B.side * C := by
  have := B.neZero
  -- the offsets of the bonds of the direction `μ` form a box
  let hi : Fin 4 → ℤ := (fun _ ↦ (B.side : ℤ)) - Pi.single μ 1
  have hmem {m : Fin 4 → ℤ} : m ∈ Icc 0 hi ↔ B.InCube m ∧ B.InCube (m + Pi.single μ 1) := by
    refine ⟨fun h ↦ ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩, fun h ↦ ⟨fun σ ↦ (h.1 σ).1, fun σ ↦ ?_⟩⟩
    · have h1 := h.1 σ
      have h2 := h.2 σ
      rcases eq_or_ne σ μ with rfl | hσ
      · simp only [hi, Pi.sub_apply, Pi.single_eq_same] at h2
        exact ⟨h1, by linarith⟩
      · simp only [hi, Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero] at h2
        exact ⟨h1, h2⟩
    · have h1 := h.1 σ
      have h2 := h.2 σ
      simp only [hi, Pi.sub_apply, Pi.zero_apply] at h1 h2
      rcases eq_or_ne σ μ with rfl | hσ
      · simp only [Pi.single_eq_same] at h2
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply]
        exact ⟨by linarith, by linarith⟩
      · simp only [Pi.single_eq_of_ne hσ, sub_zero] at h2
        simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, Pi.zero_apply, add_zero]
        exact ⟨h1, h2⟩
    · exact le_sub_iff_add_le.2 (h.2 σ).2
  have hbond {m : Fin 4 → ℤ} (hm : m ∈ Icc 0 hi) : B.IsBond ⟨ofs B.corner m, μ, true⟩ :=
    ⟨m, (hmem.1 hm).1, (hmem.1 hm).2, rfl⟩
  have hoff {x : Site n} (hx : B.IsBond ⟨x, μ, true⟩) : B.offset x ∈ Icc 0 hi :=
    hmem.2 ⟨inCube_offset (isBond_pos_iff.1 hx).1, (isBond_pos_iff.1 hx).2⟩
  have h := norm_sub_le_mul_sum_abs_of_mem_Icc (f := fun m ↦ f (ofs B.corner m)) (C := C)
    (fun m hm ν hm' ↦ by
      have h' := hbond hm'
      rw [ofs_add_single, one_smul] at h' ⊢
      exact hf ν _ (hbond hm) h' ⟨m, (hmem.1 hm).1, (hmem.1 hm').1, rfl⟩)
    (hoff hy) (hoff hx)
  simp only [ofs_offset (isBond_pos_iff.1 hx).1, ofs_offset (isBond_pos_iff.1 hy).1] at h
  calc _ ≤ _ := h
    _ ≤ C * (4 * B.side) := mul_le_mul_of_nonneg_left
        (sum_abs_offset_sub_le (isBond_pos_iff.1 hx).1 (isBond_pos_iff.1 hy).1) hC
    _ = _ := mul_comm _ _

/-! ### The gauge transformations `u_t` -/

variable (B) in
/-- The field `ω(x) = ∑_μ α(⟨x₀, x₀ + e_μ⟩) (x - x₀)_μ` on the sites of the box ([WL]
`eq:gauge-function`). -/
def reductionField (α : Form1 N n) (x₀ x : Site n) : Mat :=
  ∑ μ, (B.offset x μ - B.offset x₀ μ) • α μ x₀

variable (B) in
/-- The gauge transformations `u_t = e^{itω}` ([WL] `eq:gauge-function`). -/
def reductionGauge (α : Form1 N n) (x₀ : Site n) (t : ℝ) (x : Site n) : GLN :=
  expU (I • t • B.reductionField α x₀ x)

variable (B) in
/-- The fields `α_t(b) = Φ(tω(x), α(b), ζ(b), tα(⟨x₀, x₀ + e_μ⟩))`, `b = ⟨x, x + e_μ⟩` ([WL]
`lem:gauge-reduction`, proof). -/
def reducedField (α ζ : Form1 N n) (x₀ : Site n) (t : ℝ) : Form1 N n := fun μ x ↦
  reductionPhase (t • B.reductionField α x₀ x, α μ x, ζ μ x, t • α μ x₀)

variable {α ζ : Form1 N n} {x₀ : Site n}

/-- `ω(x₀) = 0`. -/
@[simp]
theorem reductionField_base : B.reductionField α x₀ x₀ = 0 := by simp [reductionField]

/-- `u_t(x₀) = 1` ([WL] `lem:gauge-reduction`). -/
@[simp]
theorem reductionGauge_base (t : ℝ) : B.reductionGauge α x₀ t x₀ = 1 := by
  ext1
  simp [reductionGauge]

/-- `u_0 = 1`. -/
@[simp]
theorem reductionGauge_zero (x : Site n) : B.reductionGauge α x₀ 0 x = 1 := by
  ext1
  simp [reductionGauge]

/-- The path `t ↦ u_t(x)` is continuous. -/
theorem continuous_reductionGauge (x : Site n) :
    Continuous fun t : ℝ ↦ (B.reductionGauge α x₀ t x : Mat) :=
  Units.continuous_val.comp (continuous_expU.comp (by fun_prop))

/-- `ω(x + e_ν) = ω(x) + α(⟨x₀, x₀ + e_ν⟩)` along the bonds of the box. -/
theorem reductionField_add_unit {x : Site n} {ν : Fin 4} (h : B.IsBond ⟨x, ν, true⟩) :
    B.reductionField α x₀ (x + unit n ν) = B.reductionField α x₀ x + α ν x₀ := by
  have e (μ : Fin 4) : (B.offset x μ + (Pi.single ν 1 : Fin 4 → ℤ) μ - B.offset x₀ μ) • α μ x₀ =
      (B.offset x μ - B.offset x₀ μ) • α μ x₀ + if μ = ν then α ν x₀ else 0 := by
    rcases eq_or_ne μ ν with rfl | hμ
    · rw [Pi.single_eq_same, ite_eq_left rfl, add_sub_right_comm, add_smul, one_smul]
    · rw [Pi.single_eq_of_ne hμ, ite_eq_right hμ, add_zero, add_zero]
  simp only [reductionField, offset_add_unit h, Pi.add_apply, e, Finset.sum_add_distrib]
  simp

/-! ### The hypotheses -/

variable {G : GaugeGroup N} {U : Config N n} {a a' z z' ρ c : ℝ}

variable (B G) in
/-- **The hypotheses of the gauge reduction** ([WL] `lem:gauge-reduction`,
`eq:reduction-hypotheses`): `U = e^{iζ}` on the bonds of the box, with `ζ` in `𝔤`, and `α` is a
field in `𝔤^c` with `‖α(b)‖ ≤ a`, `‖(δ_e α)(b)‖ ≤ a'`, `‖ζ(b)‖ ≤ z` and `‖ζ(b + e) - ζ(b)‖ ≤ z'`. -/
structure IsSlowlyVarying (U : Config N n) (α ζ : Form1 N n) (x₀ : Site n) (a a' z z' : ℝ) :
    Prop where
  /-- `x₀` and the sites `x₀ + e_μ` belong to the box. -/
  isBond_base : ∀ μ, B.IsBond ⟨x₀, μ, true⟩
  /-- `U = e^{iζ}` on the bonds of the box. -/
  config_eq : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → U μ x = expU (I • ζ μ x)
  /-- `ζ` has values in `𝔤`. -/
  zeta_mem : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → ζ μ x ∈ G.lie
  /-- `α` has values in `𝔤^c`. -/
  alpha_mem : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → α μ x ∈ G.lieC
  /-- `‖α(b)‖ ≤ a`. -/
  norm_alpha_le : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → ‖α μ x‖ ≤ a
  /-- `‖(δ_e α)(b)‖ ≤ a'` for `b, b + e` in the box. -/
  norm_Dfw_alpha_le : ∀ ν μ x, B.IsBond ⟨x, μ, true⟩ → B.IsBond ⟨x + unit n ν, μ, true⟩ →
    B.IsBond ⟨x, ν, true⟩ → ‖Dfw 1 U ν (α μ) x‖ ≤ a'
  /-- `‖ζ(b)‖ ≤ z`. -/
  norm_zeta_le : ∀ μ x, B.IsBond ⟨x, μ, true⟩ → ‖ζ μ x‖ ≤ z
  /-- `‖ζ(b + e) - ζ(b)‖ ≤ z'` for `b, b + e` in the box. -/
  norm_zeta_sub_le : ∀ ν μ x, B.IsBond ⟨x, μ, true⟩ → B.IsBond ⟨x + unit n ν, μ, true⟩ →
    B.IsBond ⟨x, ν, true⟩ → ‖ζ μ (x + unit n ν) - ζ μ x‖ ≤ z'

namespace IsSlowlyVarying

/-- `a ≥ 0`. -/
theorem nonneg_a (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') : 0 ≤ a :=
  (norm_nonneg _).trans (h.norm_alpha_le 0 x₀ (h.isBond_base 0))

/-- `z ≥ 0`. -/
theorem nonneg_z (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') : 0 ≤ z :=
  (norm_nonneg _).trans (h.norm_zeta_le 0 x₀ (h.isBond_base 0))

/-- `x₀` is a site of the box. -/
theorem base_mem (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') : x₀ ∈ B.sites :=
  (isBond_pos_iff.1 (h.isBond_base 0)).1

/-- **`‖ω‖ ≤ 4aD`** ([WL] `lem:gauge-reduction`). -/
theorem norm_reductionField_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') {x : Site n}
    (hx : x ∈ B.sites) : ‖B.reductionField α x₀ x‖ ≤ 4 * a * B.side := by
  calc ‖B.reductionField α x₀ x‖
      ≤ ∑ μ, |((B.offset x μ - B.offset x₀ μ : ℤ) : ℝ)| * a := norm_sum_le_of_le _ fun μ _ ↦ by
        refine (norm_zsmul_le _ _).trans ?_
        rw [Int.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h.norm_alpha_le μ x₀ (h.isBond_base μ)) (abs_nonneg _)
    _ ≤ 4 * B.side * a := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_abs_offset_sub_le hx h.base_mem) h.nonneg_a
    _ = _ := by ring

/-- `ω` has values in `𝔤^c`. -/
theorem reductionField_mem (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hG : G.LieInput)
    (x : Site n) : B.reductionField α x₀ x ∈ G.lieC :=
  (G.lieCSubmodule hG).sum_mem fun μ _ ↦
    zsmul_mem (K := G.lieCSubmodule hG) (h.alpha_mem μ x₀ (h.isBond_base μ)) _

/-- `u_t` has values in `G^c`. -/
theorem reductionGauge_mem_complexified (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hG : G.LieInput) (t : ℝ) (x : Site n) : B.reductionGauge α x₀ t x ∈ G.complexified :=
  GaugeGroup.expU_I_smul_mem_complexified
    ((G.lieCSubmodule hG).smul_of_tower_mem t (h.reductionField_mem hG x))

/-- The bounds of the four arguments of `Φ`. -/
private theorem norm_arg_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : Site n} (hx : x ∈ B.sites) (μ : Fin 4) :
    ‖t • B.reductionField α x₀ x‖ ≤ 4 * a * B.side ∧ ‖t • α μ x₀‖ ≤ a := by
  have key {X : Mat} : ‖t • X‖ ≤ ‖X‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact ⟨key.trans (h.norm_reductionField_le hx),
    key.trans (h.norm_alpha_le μ x₀ (h.isBond_base μ))⟩

private theorem norm_args_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hs : IsReductionSmall ρ a z B.side) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4} {x : Site n} (hb : B.IsBond ⟨x, μ, true⟩) :
    ‖(t • B.reductionField α x₀ x, α μ x, ζ μ x, t • α μ x₀)‖ ≤ ρ / 2 := by
  obtain ⟨h1, h2⟩ := h.norm_arg_le ht (isBond_pos_iff.1 hb).1 μ
  exact max_le (h1.trans hs.field_le) (max_le ((h.norm_alpha_le μ x hb).trans hs.a_le)
    (max_le ((h.norm_zeta_le μ x hb).trans hs.z_le) (h2.trans hs.a_le)))

/-! ### The gauge transform -/

/-- **`(e^{iα}U)^{u_t} = e^{iα_t}U` on the bonds of the box** ([WL] `lem:gauge-reduction`). -/
theorem gauge_eq (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hc : ReductionConstants G ρ c)
    (hs : IsReductionSmall ρ a z B.side) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4} {x : Site n} (hb : B.IsBond ⟨x, μ, true⟩) :
    Config.gauge (fun μ x ↦ expU (I • α μ x) * U μ x) (B.reductionGauge α x₀ t) μ x =
      expU (I • B.reducedField α ζ x₀ t μ x) * U μ x := by
  have hlt := hc.norm_product_sub_one_lt _
    ((h.norm_args_le hs ht hb).trans_lt (half_lt_self hc.pos))
  have hcancel : exp (-(I • ζ μ x)) * exp (I • ζ μ x) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (I • ζ μ x)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  ext1
  simp only [Config.gauge, reductionGauge, expU_inv, Units.val_mul, h.config_eq μ x hb,
    expU_val, reducedField, exp_I_smul_reductionPhase hlt, reductionProduct,
    reductionField_add_unit hb, smul_add, mul_assoc, hcancel, mul_one]

/-- **`α_t` has values in `𝔤^c`** ([WL] `lem:gauge-reduction`). -/
theorem reducedField_mem (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hG : G.LieInput)
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) : B.reducedField α ζ x₀ t μ x ∈ G.lieC :=
  hc.phase_mem _ ((G.lieCSubmodule hG).smul_of_tower_mem t (h.reductionField_mem hG x)) _
    (h.alpha_mem μ x hb) _ (GaugeGroup.lie_subset_lieC (h.zeta_mem μ x hb)) _
    ((G.lieCSubmodule hG).smul_of_tower_mem t (h.alpha_mem μ x₀ (h.isBond_base μ)))
    ((h.norm_args_le hs ht hb).trans_lt (half_lt_self hc.pos))

/-! ### The plain differences of `α` -/

/-- The covariant and the plain difference of a field `f` in `𝔤^c` along a bond of the box:
`‖(D_{U,ν} f)(x) - (f(x + e_ν) - f(x))‖ ≤ c_G z ‖f(x + e_ν)‖`, from (N1). -/
theorem norm_Dfw_sub_sub_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hz : z ≤ ρ / 2) {ν : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, ν, true⟩) {f : Form0 N n} (hf : f (x + unit n ν) ∈ G.lieC) :
    ‖Dfw 1 U ν f x - (f (x + unit n ν) - f x)‖ ≤ c * z * ‖f (x + unit n ν)‖ := by
  have hζ := h.norm_zeta_le ν x hb
  have e : Dfw 1 U ν f x - (f (x + unit n ν) - f x) =
      Ad (expU (I • ζ ν x)) (f (x + unit n ν)) - f (x + unit n ν) := by
    rw [Dfw, h.config_eq ν x hb, inv_one, one_smul]
    abel
  rw [e]
  refine (hc.norm_Ad_sub_le _ (GaugeGroup.lie_subset_lieC (h.zeta_mem ν x hb)) _ hf
    (hζ.trans (hz.trans (half_le_self hc.pos.le)))).trans ?_
  have := hc.nonneg
  gcongr

/-- **The plain differences of `α`**: `‖α(b + e) - α(b)‖ ≤ a'' = a' + c_G z a` ([WL]
`lem:gauge-reduction`, proof). -/
theorem norm_alpha_sub_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hz : z ≤ ρ / 2) {ν μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) (hb' : B.IsBond ⟨x + unit n ν, μ, true⟩)
    (hν : B.IsBond ⟨x, ν, true⟩) : ‖α μ (x + unit n ν) - α μ x‖ ≤ plainDiffBound c a a' z := by
  have h1 := h.norm_Dfw_sub_sub_le hc hz hν (f := α μ) (h.alpha_mem μ _ hb')
  have h2 : c * z * ‖α μ (x + unit n ν)‖ ≤ c * z * a :=
    mul_le_mul_of_nonneg_left (h.norm_alpha_le μ _ hb') (mul_nonneg hc.nonneg h.nonneg_z)
  have h3 := norm_le_norm_add_norm_sub (Dfw 1 U ν (α μ) x) (α μ (x + unit n ν) - α μ x)
  rw [plainDiffBound]
  linarith [h.norm_Dfw_alpha_le ν μ x hb hb' hν]

/-- `a'' ≥ 0`. -/
theorem plainDiffBound_nonneg (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hz : z ≤ ρ / 2) : 0 ≤ plainDiffBound c a a' z :=
  (norm_nonneg _).trans (h.norm_alpha_sub_le hc hz (h.isBond_base 0)
    (isBond_add_unit (by decide) (h.isBond_base 0) (h.isBond_base 1)) (h.isBond_base 1))

/-- **`α` is nearly constant**: `‖α(b) - α(⟨x₀, x₀ + e_μ⟩)‖ ≤ 4Da''` on the bonds of the direction
`μ` of the box ([WL] `lem:gauge-reduction`, proof). -/
theorem norm_alpha_sub_base_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hz : z ≤ ρ / 2) {μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) : ‖α μ x - α μ x₀‖ ≤ 4 * B.side * plainDiffBound c a a' z :=
  norm_sub_le_of_forall_isBond (h.plainDiffBound_nonneg hc hz)
    (fun _ _ hb hb' hν ↦ h.norm_alpha_sub_le hc hz hb hb' hν) hb (h.isBond_base μ)

/-! ### The bounds of the reduced fields -/

/-- `‖Ψ(tω(x), α(b), ζ(b), tα(⟨x₀, x₀ + e_μ⟩))‖ ≤ r_Φ`, with
`r_Φ = c_G [2a(4aD + 2a + z) + 4aDz]`. -/
private theorem norm_remainder_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) :
    ‖reductionRemainder (t • B.reductionField α x₀ x, α μ x, ζ μ x, t • α μ x₀)‖ ≤
      reductionErrorBound c a z B.side := by
  obtain ⟨h1, h4⟩ := h.norm_arg_le ht (isBond_pos_iff.1 hb).1 μ
  have h2 := h.norm_alpha_le μ x hb
  have h3 := h.norm_zeta_le μ x hb
  have := hc.nonneg
  have := h.nonneg_a
  calc _ ≤ _ := hc.norm_reductionRemainder_le (h.norm_args_le hs ht hb)
    _ ≤ c * ((a + a) * (4 * a * B.side + a + z + a) + 4 * a * B.side * z) := by gcongr
    _ = _ := by rw [reductionErrorBound]; ring

/-- **[WL] `eq:reduced-phase` at `t = 1`**: `‖α_1(b)‖ ≤ 4Da'' + r_Φ`, with `a'' = a' + c_G z a` and
`r_Φ = c_G [2a(4aD + 2a + z) + 4aDz]`. -/
theorem norm_reducedField_one_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {μ : Fin 4} {x : Site n} (hb : B.IsBond ⟨x, μ, true⟩) :
    ‖B.reducedField α ζ x₀ 1 μ x‖ ≤ 4 * B.side * plainDiffBound c a a' z +
      reductionErrorBound c a z B.side := by
  rw [reducedField, reductionPhase_eq]
  refine norm_add_le_of_le ?_ (h.norm_remainder_le hc hs (right_mem_Icc.2 zero_le_one) hb)
  simpa only [one_smul] using h.norm_alpha_sub_base_le hc hs.z_le hb

/-- **[WL] `eq:reduced-phase`**: `‖α_t(b)‖ ≤ 2a + r_Φ` for `t ∈ [0, 1]`, with
`r_Φ = c_G [2a(4aD + 2a + z) + 4aDz]`. -/
theorem norm_reducedField_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) :
    ‖B.reducedField α ζ x₀ t μ x‖ ≤ 2 * a + reductionErrorBound c a z B.side := by
  rw [reducedField, reductionPhase_eq]
  refine norm_add_le_of_le ?_ (h.norm_remainder_le hc hs ht hb)
  rw [two_mul]
  exact norm_sub_le_of_le (h.norm_alpha_le μ x hb) (h.norm_arg_le ht (isBond_pos_iff.1 hb).1 μ).2

/-- The plain differences of `α_t`:
`‖α_t(b + e) - α_t(b)‖ ≤ a'' + c_G [(2a + z)a + (4aD + 2a + z)a'' + (4aD + 2a)z']`. -/
theorem norm_reducedField_sub_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z')
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ν μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) (hb' : B.IsBond ⟨x + unit n ν, μ, true⟩)
    (hν : B.IsBond ⟨x, ν, true⟩) :
    ‖B.reducedField α ζ x₀ t μ (x + unit n ν) - B.reducedField α ζ x₀ t μ x‖ ≤
      plainDiffBound c a a' z + c * ((2 * a + z) * a +
        (4 * a * B.side + 2 * a + z) * plainDiffBound c a a' z +
          (4 * a * B.side + 2 * a) * z') := by
  obtain ⟨hX, hA⟩ := h.norm_arg_le ht (isBond_pos_iff.1 hb).1 μ
  have hX' := (h.norm_arg_le ht (isBond_pos_iff.1 hb').1 μ).1
  have hα := h.norm_alpha_sub_le hc hs.z_le hb hb' hν
  have hζ := h.norm_zeta_sub_le ν μ x hb hb' hν
  have hω : ‖t • B.reductionField α x₀ (x + unit n ν) - t • B.reductionField α x₀ x‖ ≤ a := by
    rw [reductionField_add_unit hν, smul_add, add_sub_cancel_left]
    exact (h.norm_arg_le ht (isBond_pos_iff.1 hb).1 ν).2
  have hΨ := hc.norm_reductionRemainder_sub_le hs.field_le hs.a_le hs.z_le hs.a_le hX hX'
    (h.norm_alpha_le μ x hb) (h.norm_alpha_le μ _ hb') (h.norm_zeta_le μ x hb)
    (h.norm_zeta_le μ _ hb') hA
  have hc0 := hc.nonneg
  have ha0 := h.nonneg_a
  have hz0 := h.nonneg_z
  calc _ = ‖(α μ (x + unit n ν) - α μ x) +
        (reductionRemainder (t • B.reductionField α x₀ (x + unit n ν), α μ (x + unit n ν),
          ζ μ (x + unit n ν), t • α μ x₀) -
        reductionRemainder (t • B.reductionField α x₀ x, α μ x, ζ μ x, t • α μ x₀))‖ := by
        rw [reducedField, reducedField, reductionPhase_eq, reductionPhase_eq]
        congr 1
        abel
    _ ≤ plainDiffBound c a a' z + (c * (a + z + a) * a +
          c * (4 * a * B.side + a + z + a) * plainDiffBound c a a' z +
          c * (4 * a * B.side + a + a) * z') := by
        refine norm_add_le_of_le hα (hΨ.trans ?_)
        gcongr
    _ = _ := by ring

/-- **[WL] `eq:reduced-difference`** for the unit vector `e = e_ν`:
`‖(δ_e α_t)(b)‖ ≤ a'' + c_G z (2a + r_Φ) + c_G [(2a + z)a + (4aD + 2a + z)a'' + (4aD + 2a)z']`, with
`a'' = a' + c_G z a` and `r_Φ = c_G [2a(4aD + 2a + z) + 4aDz]`. -/
theorem norm_Dfw_reducedField_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hG : G.LieInput)
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ν μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) (hb' : B.IsBond ⟨x + unit n ν, μ, true⟩)
    (hν : B.IsBond ⟨x, ν, true⟩) :
    ‖Dfw 1 U ν (B.reducedField α ζ x₀ t μ) x‖ ≤ reducedDiffBound c a a' z z' B.side := by
  have h1 := h.norm_Dfw_sub_sub_le hc hs.z_le hν (f := B.reducedField α ζ x₀ t μ)
    (h.reducedField_mem hG hc hs ht hb')
  have h2 := h.norm_reducedField_sub_le hc hs ht hb hb' hν
  have h3 := mul_le_mul_of_nonneg_left (h.norm_reducedField_le hc hs ht hb')
    (mul_nonneg hc.nonneg h.nonneg_z)
  have h4 := norm_le_norm_add_norm_sub' (Dfw 1 U ν (B.reducedField α ζ x₀ t μ) x)
    (B.reducedField α ζ x₀ t μ (x + unit n ν) - B.reducedField α ζ x₀ t μ x)
  rw [reducedDiffBound]
  linarith

/-- **[WL] `eq:reduced-difference`** for the unit vector `e = -e_ν`: the same bound for the backward
difference at the bond `⟨x + e_ν, x + e_ν + e_μ⟩`. -/
theorem norm_Dbw_reducedField_le (h : B.IsSlowlyVarying G U α ζ x₀ a a' z z') (hG : G.LieInput)
    (hc : ReductionConstants G ρ c) (hs : IsReductionSmall ρ a z B.side)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ν μ : Fin 4} {x : Site n}
    (hb : B.IsBond ⟨x, μ, true⟩) (hb' : B.IsBond ⟨x + unit n ν, μ, true⟩)
    (hν : B.IsBond ⟨x, ν, true⟩) :
    ‖Dbw 1 U ν (B.reducedField α ζ x₀ t μ) (x + unit n ν)‖ ≤
      reducedDiffBound c a a' z z' B.side := by
  have := B.neZero
  have hU : U.val ⟨x + unit n ν, ν, false⟩ ∈ G.carrier := by
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right,
      h.config_eq ν x hν]
    exact G.carrier.inv_mem (GaugeGroup.expU_I_smul_mem (h.zeta_mem ν x hν))
  rw [Dbw_eq_neg_Ad_Dfw, norm_neg, GaugeGroup.opNorm_Ad hU, add_sub_cancel_right]
  exact h.norm_Dfw_reducedField_le hG hc hs ht hb hb' hν

end IsSlowlyVarying

end LatticeBox

end CoreLean.WilsonLoop
