module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.FundamentalChartExpect
public import CoreLean.WilsonLoop.GaugeGroup.LieL2
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The norms of matrix-valued fields on one cell

The norms of Supplement `S-eq:defect-bloch` on a cell `s : D → Site n` of the volume one, in the
normalised Hilbert–Schmidt norm of the values.

## Main definitions

* `cellSiteSup s l`, `cellBondSup s A`: the supremum over the sites of the cell, and over the
  positive bonds based there.
* `cellSiteL2 s l`, `cellBondL2 s A`: the `ℓ²` norms with the weight `η⁴ = |D|⁻¹`.
* `IsHsPeriodic ρ l`: the Hilbert–Schmidt norms of the values of `l` are periodic under the
  translations `ρ`. It holds for every Bloch field (`IsHsPeriodic.of_smul`).

## Main statements

* `IsHsPeriodic.hs_le_cellSiteSup`: for a field with periodic norms the supremum over a
  fundamental domain bounds the values everywhere.
* `IsHsPeriodic.expect_hs_add`: the mean of the norms over a fundamental domain does not change
  under a shift of the field.
* `cellSiteL2_eq_norm_toLp`, `cellBondL2_eq_norm_toLp`: the `ℓ²` norms are those of `PiLp 2`
  divided by `√|D|`; `cellSiteL2_valL2` and `cellBondL2_valForm1L2` are the case of the
  `𝔤`-valued functions.

## Implementation notes

A cell is any finite family of sites; only the statements on fields with periodic norms need a
fundamental domain. The bond norm sums the energies of the four directions, without a mean.

## References

Supplement `S-eq:defect-bloch`; Core `def:norms`, `def:group` (ii).
-/

@[expose] public section

open Finset AddAction
open scoped BigOperators

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N n : ℕ} {D : Type*} [Fintype D] (s : D → Site n)

/-- The site supremum on one cell in `S-eq:defect-bloch`, in the normalised Hilbert–Schmidt norm.
Compare `Form1.supNormOn` in the operator norm, over the bonds of a region. -/
def cellSiteSup (l : Form0 N n) : ℝ := ‖fun t ↦ hs (l (s t))‖

/-- The supremum over the positive bonds based in one cell in `S-eq:defect-bloch`. -/
def cellBondSup (A : Form1 N n) : ℝ := ‖fun μ ↦ cellSiteSup s (A μ)‖

/-- The site norm with cell volume one in `S-eq:defect-bloch`, on an arbitrary cell. Compare
upstream's `physicalScalarBlockL2` on the blocks of a sequence of domains, with the weight `a₀⁴`. -/
def cellSiteL2 (l : Form0 N n) : ℝ := Real.sqrt (𝔼 t, hs (l (s t)) ^ 2)

/-- The bond norm in `S-eq:defect-bloch`. Its square sums the four directional energies. -/
def cellBondL2 (A : Form1 N n) : ℝ :=
  Real.sqrt (∑ μ, 𝔼 t, hs (A μ (s t)) ^ 2)

theorem cellSiteSup_nonneg (l : Form0 N n) : 0 ≤ cellSiteSup s l := norm_nonneg _

theorem cellBondSup_nonneg (A : Form1 N n) : 0 ≤ cellBondSup s A := norm_nonneg _

theorem cellSiteL2_nonneg (l : Form0 N n) : 0 ≤ cellSiteL2 s l := Real.sqrt_nonneg _

theorem cellBondL2_nonneg (A : Form1 N n) : 0 ≤ cellBondL2 s A := Real.sqrt_nonneg _

/-- The values on the cell are bounded by the site supremum. -/
theorem hs_le_cellSiteSup (l : Form0 N n) (t : D) : hs (l (s t)) ≤ cellSiteSup s l :=
  (le_abs_self _).trans (norm_le_pi_norm (fun u ↦ hs (l (s u))) t)

/-- The values on the bonds based in the cell are bounded by the bond supremum. -/
theorem hs_le_cellBondSup (A : Form1 N n) (μ : Fin 4) (t : D) :
    hs (A μ (s t)) ≤ cellBondSup s A :=
  (hs_le_cellSiteSup s (A μ) t).trans <|
    (le_abs_self _).trans (norm_le_pi_norm (fun ν ↦ cellSiteSup s (A ν)) μ)

/-- Cauchy–Schwarz with the cell volume one in `S-eq:defect-bloch`. -/
theorem expect_hs_le_cellSiteL2 (l : Form0 N n) :
    (𝔼 t, hs (l (s t))) ≤ cellSiteL2 s l := by
  apply Real.le_sqrt_of_sq_le
  cases isEmpty_or_nonempty D with
  | inl h => simp
  | inr h =>
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun t ↦ hs (l (s t))) (fun _ ↦ (1 : ℝ))

/-- The energy of one direction is at most the energy of the bond field. -/
theorem cellSiteL2_le_cellBondL2 (A : Form1 N n) (μ : Fin 4) :
    cellSiteL2 s (A μ) ≤ cellBondL2 s A :=
  Real.sqrt_le_sqrt <| single_le_sum (f := fun ν ↦ 𝔼 t, hs (A ν (s t)) ^ 2)
    (fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ)

/-! ### Comparison with `PiLp 2` -/

section PiLp

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **The site norm of the cell is the `PiLp 2` norm divided by `√|D|`**, for functions on the cell
whose values have the Hilbert–Schmidt norms of the field. -/
theorem cellSiteL2_eq_norm_toLp {l : Form0 N n} {f : D → E} (h : ∀ t, ‖f t‖ = hs (l (s t))) :
    cellSiteL2 s l = (Real.sqrt (Fintype.card D))⁻¹ * ‖WithLp.toLp 2 f‖ := by
  simp only [cellSiteL2, PiLp.norm_eq_of_L2, h, Fintype.expect_eq_sum_div_card]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_inv_mul]

/-- **The bond norm of the cell is the `PiLp 2` norm divided by `√|D|`**: the number of the bonds
based in the cell is `4 |D|`, but the weight of a bond is that of a site. -/
theorem cellBondL2_eq_norm_toLp {A : Form1 N n} {f : Fin 4 × D → E}
    (h : ∀ μ t, ‖f (μ, t)‖ = hs (A μ (s t))) :
    cellBondL2 s A = (Real.sqrt (Fintype.card D))⁻¹ * ‖WithLp.toLp 2 f‖ := by
  simp only [cellBondL2, PiLp.norm_eq_of_L2, h, Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type, ← sum_div]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_inv_mul]

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- The site norm of a `𝔤`-valued function, in the norm of `𝔤` (Core `def:group` (ii)). -/
theorem cellSiteL2_valL2 (f : LieSpace.L2 hG (Site n)) :
    cellSiteL2 s (LieSpace.valL2 hG _ f) =
      (Real.sqrt (Fintype.card D))⁻¹ * ‖WithLp.toLp 2 fun t ↦ f.ofLp (s t)‖ :=
  cellSiteL2_eq_norm_toLp s fun _ ↦ LieSpace.norm_eq_hs _

/-- The bond norm of a `𝔤`-valued `1`-form, in the norm of `𝔤` (Core `def:group` (ii)). -/
theorem cellBondL2_valForm1L2 (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    cellBondL2 s (LieSpace.valForm1L2 hG n f) =
      (Real.sqrt (Fintype.card D))⁻¹ *
        ‖WithLp.toLp 2 fun b : Fin 4 × D ↦ f.ofLp (b.1, s b.2)‖ :=
  cellBondL2_eq_norm_toLp s fun _ _ ↦ LieSpace.norm_eq_hs _

end PiLp

/-! ### Fields with periodic norms -/

variable {H : Type*} [AddCommGroup H]

/-- **The Hilbert–Schmidt norms of the values are periodic** under the translations `ρ`. This is
the only property of a Bloch field which the bounds of `S-eq:defect-bloch` use: the phase drops
out. -/
def IsHsPeriodic (ρ : H →+ Site n) (l : Form0 N n) : Prop :=
  ∀ g x, hs (l (ρ g + x)) = hs (l x)

namespace IsHsPeriodic

variable {ρ : H →+ Site n} {l : Form0 N n}

/-- **A Bloch field has periodic norms**, whatever its character. -/
theorem of_smul [Finite H] {χ : AddChar H ℂ} (h : ∀ g x, l (ρ g + x) = χ g • l x) :
    IsHsPeriodic ρ l := fun g x ↦ by
  rw [h, RegularAverages.hs_smul, AddChar.norm_apply, one_mul]

variable (c : @FundamentalChart H D (Site n) _ (AddAction.compHom _ ρ))

local notation "ι" =>
  (fun t ↦ @FundamentalChart.equiv H D (Site n) _ (AddAction.compHom _ ρ) c (0, t))

/-- **The supremum over a fundamental domain bounds the values everywhere**, for periodic norms. -/
theorem hs_le_cellSiteSup (h : IsHsPeriodic ρ l) (x : Site n) : hs (l x) ≤ cellSiteSup ι l := by
  let := AddAction.compHom (Site n) ρ
  obtain ⟨⟨g, t⟩, rfl⟩ := c.equiv.surjective x
  rw [c.equiv_eq_vadd]
  exact (h g _).trans_le (WilsonLoop.hs_le_cellSiteSup ι l t)

/-- **The mean of the norms over a fundamental domain does not change under a shift**, for periodic
norms. -/
theorem expect_hs_add [NeZero n] [Finite H] (h : IsHsPeriodic ρ l) (v : Site n) :
    (𝔼 t, hs (l (ι t + v))) = 𝔼 t, hs (l (ι t)) := by
  let := AddAction.compHom (Site n) ρ
  rw [← c.expect_eq_of_invariant (fun x ↦ hs (l (x + v))) (fun g x ↦ by
    change hs (l (ρ g + x + v)) = _
    rw [add_assoc, h]), ← c.expect_eq_of_invariant (fun x ↦ hs (l x)) h]
  exact Fintype.expect_equiv (Equiv.addRight v) _ _ fun _ ↦ rfl

end IsHsPeriodic

end CoreLean.WilsonLoop
