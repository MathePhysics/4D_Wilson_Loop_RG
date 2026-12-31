module

public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.CellGauge
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.AffineOneForm

/-!
# The affine part of the field in the linear gauge

Core `lem:cell-smooth`, "The affine part". The quadratic potential includes the
diagonal correction for a forward difference. Its gradient leaves precisely the
affine field of `lem:cell-energy`. On long paths the uniform gradient estimate
supplements the estimate relative to the centre.

## Main definitions

The value and first differences at the centre determine the affine field `cellAffine`,
its curvature `cellCurvature` and the potential `cellPotential`.

## Main statements

`cellAffine_eq` separates the exact form from the curvature term.
`IsSmoothPairRep.cellAffine_remainder` controls the error and its differences.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N n : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The affine approximation to `B` determined by its values and first differences
at `o` (Core `lem:cell-smooth`). -/
def cellAffine (a : ℝ) (o : Site n) (B : Form1 N n) : Form1 N n :=
  fun ν x ↦ B ν o + linExp a (fun μ ↦ Dfw (a : ℂ) 1 μ (B ν) o) (crdAt o) x

/-- The antisymmetric part of the first differences in Core `lem:cell-smooth`.
This is the curvature used in `lem:cell-energy`. -/
def cellCurvature (a : ℝ) (o : Site n) (B : Form1 N n) (μ ν : Fin 4) : Mat :=
  D1 (a : ℂ) 1 B μ ν o

/-- The curvature used in Core `lem:cell-energy` is antisymmetric. -/
theorem cellCurvature_antisymm (a : ℝ) (o : Site n) (B : Form1 N n) (μ ν : Fin 4) :
    cellCurvature a o B ν μ = -cellCurvature a o B μ ν := by
  simp [cellCurvature, D1]

/-- The affine approximation agrees with the field at the centre (Core `lem:cell-smooth`). -/
@[simp] theorem cellAffine_self (a : ℝ) (o : Site n) (B : Form1 N n) (ν : Fin 4) :
    cellAffine a o B ν o = B ν o := by
  simp [cellAffine, linExp, crdAt]

/-- The quadratic potential `λ` in Core `lem:cell-smooth`. In the quadratic term
contracting both coordinates with `G` already projects onto its symmetric part. -/
def cellPotential (a : ℝ) (o : Site n) (B : Form1 N n) : Form0 N n :=
  fun x ↦ linExp a (fun ν ↦ B ν o) (crdAt o) x + (2 : ℂ)⁻¹ •
    (linExp a (fun ν ↦ linExp a (fun μ ↦ Dfw (a : ℂ) 1 μ (B ν) o) (crdAt o) x)
      (crdAt o) x -
    (a : ℂ) • linExp a (fun ν ↦ Dfw (a : ℂ) 1 ν (B ν) o) (crdAt o) x)

variable {a : ℝ} {o x : Site n} {R : ℕ} {μ ν : Fin 4} {B : Form1 N n}

/-- The potential of Core `lem:cell-smooth` in integer coordinates. One factor of
`a` converts a difference to a bond integral, another scales the linear part. -/
theorem cellPotential_eq (a : ℝ) (o x : Site n) (B : Form1 N n) :
    cellPotential a o B x = (a : ℂ) • AffineOneForm.potential (fun ν ↦ B ν o)
      (fun μ ν ↦ (a : ℂ) • Dfw (a : ℂ) 1 μ (B ν) o) (fun i ↦ (crdAt o x i : ℂ)) := by
  let T := fun i j ↦ Dfw (a : ℂ) 1 i (B j) o
  let z := fun i ↦ (crdAt o x i : ℂ)
  have hsym : (∑ i, ∑ j, (z i * z j) • (⅟2 : ℂ) •
      ((a : ℂ) • T i j + (a : ℂ) • T j i)) =
      ∑ i, ∑ j, (z i * z j) • (a : ℂ) • T j i := by
    simp only [smul_add, sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ (z i * z j) • (⅟2 : ℂ) • (a : ℂ) • T i j),
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (z j), ← smul_add, ← two_smul ℂ, smul_invOf_smul]
  rw [AffineOneForm.potential, hsym]
  simp only [cellPotential, linExp, z, T, Complex.ofReal_mul, Complex.ofReal_intCast,
    invOf_eq_inv, smul_sub, sum_sub_distrib, smul_sum, smul_add]
  rw [sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  · exact sum_congr rfl fun i _ ↦ by rw [smul_smul]
  congr 1
  · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by module
  · exact sum_congr rfl fun i _ ↦ by module

variable [NeZero n]

/-- The derivative of the affine approximation is constant on the box. -/
theorem Dfw_cellAffine (ha : 0 < a) (hR : 2 * (4 * R + 1) < n)
    (hx : (μ, x) ∈ bondsIn (siteBox o R)) (B : Form1 N n) (ν : Fin 4) :
    Dfw (a : ℂ) 1 μ (cellAffine a o B ν) x = Dfw (a : ℂ) 1 μ (B ν) o := by
  have h := linExp_step (a := a) (linChart_siteBox o hR)
    (fun i ↦ Dfw (a : ℂ) 1 i (B ν) o) (κ := μ) (x := x) (mem_bondsIn.mp hx)
  rw [Dfw, Pi.one_apply, Pi.one_apply, Ad_one, cellAffine, cellAffine,
    h, add_sub_add_left_eq_sub, add_sub_cancel_left,
    inv_smul_smul₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')]

/-- The affine part is the gradient of `λ` plus `L^{F̂}` of Core `lem:cell-energy`. -/
theorem cellAffine_eq (ha : 0 < a) (hR : 2 * (4 * R + 1) < n)
    (hx : (ν, x) ∈ bondsIn (siteBox o R)) (B : Form1 N n) :
    cellAffine a o B ν x = D0 (a : ℂ) 1 (cellPotential a o B) ν x +
      constCurvatureForm a o (cellCurvature a o B) ν x := by
  let T := fun i j ↦ Dfw (a : ℂ) 1 i (B j) o
  let z := fun i ↦ (crdAt o x i : ℂ)
  have step : (fun i ↦ (crdAt o (x + unit n ν) i : ℂ)) = z + Pi.single ν 1 := by
    rw [(linChart_siteBox o hR).step ν x (mem_bondsIn.mp hx)]
    funext i
    by_cases hi : i = ν <;> simp [z, hi]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [D0, Dfw, Pi.one_apply, Pi.one_apply, Ad_one, cellPotential_eq, cellPotential_eq,
    step, ← smul_sub, inv_smul_smul₀ ha']
  have h := AffineOneForm.eval_eq_potential_add_linearOfCurvature
    (fun i ↦ B i o) (fun i j ↦ (a : ℂ) • T i j) ν z
  simp only [AffineOneForm.eval, AffineOneForm.linearOfCurvature, invOf_eq_inv,
    ← smul_sub, smul_smul, mul_comm _ (a : ℂ)] at h
  simpa only [cellAffine, linExp, constCurvatureForm_apply, cellCurvature, D1, T,
    z, crdAt, Complex.ofReal_mul, Complex.ofReal_intCast] using h

/-- The first differences of the remainder are exactly the variations of the first
differences from the centre (Core `lem:cell-smooth`). -/
theorem Dfw_sub_cellAffine (ha : 0 < a) (hR : 2 * (4 * R + 1) < n)
    (hx : (μ, x) ∈ bondsIn (siteBox o R)) (B : Form1 N n) (ν : Fin 4) :
    Dfw (a : ℂ) 1 μ ((B - cellAffine a o B) ν) x =
      Dfw (a : ℂ) 1 μ (B ν) x - Dfw (a : ℂ) 1 μ (B ν) o := by
  rw [← Dfw_cellAffine ha hR hx B ν]
  simp only [Dfw, Pi.one_apply, Ad_one, Pi.sub_apply, smul_sub]
  abel

/-- All three parts of the affine decomposition take their values in the
complexified Lie algebra. Only the bonds about the origin have to be tested. -/
theorem cellAffine_mem (hG : G.LieInput) (hr : 2 ≤ R)
    (hB : ∀ b ∈ bondsIn (siteBox o R), B b.1 b.2 ∈ G.lieC) (a : ℝ) :
    (∀ ν x, cellAffine a o B ν x ∈ G.lieC) ∧
    (∀ x, cellPotential a o B x ∈ G.lieC) ∧
    ∀ μ ν, cellCurvature a o B μ ν ∈ G.lieC := by
  have h₀ (i : Fin 4) : B i o ∈ G.lieC := hB (i, o)
    (mem_bondsIn.mpr ⟨self_mem_siteBox _ _, mem_siteBox.mpr
      ((dinf_add_unit _ i).trans (by omega))⟩)
  have hd (k i : Fin 4) : Dfw (a : ℂ) 1 k (B i) o ∈ G.lieC := by
    obtain ⟨-, h₁, -, h₂⟩ := plaqCorners_subset_iff.mp
      (plaqCorners_subset_siteBox_self hr o k i)
    simp only [Dfw, Pi.one_apply, Ad_one]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
      (hB (i, o + unit n k) (mem_bondsIn.mpr ⟨h₁, h₂⟩)) (h₀ _))
  have hl {C : Fin 4 → Mat} (hC : ∀ i, C i ∈ G.lieC) (x : Site n) :
      linExp a C (crdAt o) x ∈ G.lieC :=
    (G.lieCSubmodule hG).sum_mem fun i _ ↦ (G.lieCSubmodule hG).smul_mem _ (hC i)
  refine ⟨fun i x ↦ (G.lieCSubmodule hG).add_mem (h₀ _) (hl (fun k ↦ hd k i) x), ?_,
    fun μ ν ↦ (G.lieCSubmodule hG).sub_mem (hd μ ν) (hd ν μ)⟩
  exact fun x ↦ (G.lieCSubmodule hG).add_mem (hl h₀ x) ((G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sub_mem (hl (fun i ↦ hl (fun k ↦ hd k i) x) x)
      ((G.lieCSubmodule hG).smul_mem _ (hl (fun i ↦ hd i i) x))))

variable {S : Scales} {j : ℕ} {x₀ z : Site S.size} {β h t : ℝ}

/-- Integrate the variation from the centre over a path of parallel bonds.
A bound with `r^β` on first differences gives `r^(1+β)` on the remainder. -/
theorem norm_sub_cellAffine_le {B : Form1 N S.size} (hR : 2 * (4 * R + 1) < S.size)
    (hz : (ν, z) ∈ bondsIn (siteBox x₀ R)) {s : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β)
    (h : ∀ y μ, plaqCorners y μ ν ⊆ siteBox x₀ R →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (B ν) y -
        Dfw (S.spacing 0 : ℂ) 1 μ (B ν) x₀‖ ≤ s * ((d1 x₀ y : ℝ) / S.L ^ j) ^ β) :
    S.spacing j * ‖(B - cellAffine (S.spacing 0) x₀ B) ν z‖ ≤
      s * ((d1 x₀ z : ℝ) / S.L ^ j) ^ (1 + β) := by
  have hb := norm_sub_le_of_grad_siteBox (j := j) (A := B - cellAffine (S.spacing 0) x₀ B)
    hR hz (show 0 ≤ s * ((d1 x₀ z : ℝ) / S.L ^ j) ^ β by positivity) fun y μ hy hd ↦ by
      obtain ⟨h₀, h₁, -, -⟩ := plaqCorners_subset_iff.mp hy
      rw [Dfw_sub_cellAffine (S.spacing_pos 0) hR (mem_bondsIn.mpr ⟨h₀, h₁⟩)]
      refine (h y μ hy).trans ?_
      gcongr
  have h₀ : (B - cellAffine (S.spacing 0) x₀ B) ν x₀ = 0 := by simp
  rw [h₀, sub_zero] at hb
  refine hb.trans_eq ?_
  rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) hβ, Real.rpow_one]
  ring

private theorem grad_error_le {r z : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : 0 ≤ t)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (h₁ : z ≤ 64 * h ^ (2 + β) * t * r ^ β + 16809984 * r * h ^ 3 * t)
    (h₂ : z ≤ 32832 * h ^ 2 * t) :
    z ≤ 16810048 * h ^ (2 + β) * t * r ^ β := by
  have hp := hh.1
  rw [Real.rpow_add hp, Real.rpow_two] at h₁ ⊢
  rcases le_total (h * r) 1 with hsmall | hlarge
  · have he := Real.self_le_rpow_of_le_one (mul_nonneg hp.le hr) hsmall hβ.2
    rw [Real.mul_rpow hp.le hr] at he
    linarith only [h₁, mul_le_mul_of_nonneg_left he (show 0 ≤ h ^ 2 * t by positivity)]
  · have he := Real.one_le_rpow hlarge hβ.1
    rw [Real.mul_rpow hp.le hr] at he
    linarith only [h₂, mul_le_mul_of_nonneg_left he (show 0 ≤ h ^ 2 * t by positivity),
      show 0 ≤ h ^ 2 * t by positivity]

namespace IsSmoothPairRep

variable [NeZero N] {βd : ℝ} {q : PairOn N (siteBox x₀ R)}
    {u : Site S.size → G.carrier} {A : Form1 N S.size} {F : SecondEntryForms N S.size}
    (H : IsSmoothPairRep j βd h t β q u A F)
    (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024)
    (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512) (hβ : β ∈ Set.Icc (0 : ℝ) 1)

include H hr hR hh ht he hs

/-- The scale of the curvature `F̂` in Core `lem:cell-smooth`, "The affine part". -/
theorem norm_cellCurvature_le (μ ν : Fin 4) :
    S.spacing j ^ 2 *
      ‖cellCurvature (S.spacing 0) x₀ (cellGaugeForm (S.spacing 0) x₀ A) μ ν‖ ≤
        32832 * h ^ 2 * t := by
  have hd (i k : Fin 4) := (H.norm_grad_cellGaugeForm_le hr hR ⟨hh.1.le, hh.2⟩ ht he hs
    (plaqCorners_subset_siteBox_self hr x₀ i k)).1
  rw [cellCurvature, D1]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (hd μ ν) (hd ν μ)).trans_eq (by ring)

include hβ

private theorem norm_grad_sub_le_cell {μ : Fin 4} (hz : plaqCorners z μ ν ⊆ siteBox x₀ R) :
    S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ (cellGaugeForm (S.spacing 0) x₀ A ν) z -
      Dfw (S.spacing 0 : ℂ) 1 μ (cellGaugeForm (S.spacing 0) x₀ A ν) x₀‖ ≤
        16810048 * h ^ (2 + β) * t * ((d1 x₀ z : ℝ) / S.L ^ j) ^ β := by
  obtain ⟨h₁, h₂⟩ := H.norm_grad_cellGaugeForm_le hr hR ⟨hh.1.le, hh.2⟩ ht he hs hz
  have h₃ := (H.norm_grad_cellGaugeForm_le hr hR ⟨hh.1.le, hh.2⟩ ht he hs
    (plaqCorners_subset_siteBox_self hr x₀ μ ν)).1
  refine grad_error_le hh ht.1 hβ (by positivity) h₂
    ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_)
  rw [mul_add]
  exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- Both bounds for `R_𝐁 = 𝐁 - L` in Core `lem:cell-smooth`, "The affine part".
The distance powers here are `1 + β'` and `β'` with no additive constant in `r`. -/
theorem cellAffine_remainder :
    (∀ b ∈ bondsIn (siteBox x₀ R),
      S.spacing j * ‖(cellGaugeForm (S.spacing 0) x₀ A -
        cellAffine (S.spacing 0) x₀ (cellGaugeForm (S.spacing 0) x₀ A)) b.1 b.2‖ ≤
          16810048 * h ^ (2 + β) * t * ((d1 x₀ b.2 : ℝ) / S.L ^ j) ^ (1 + β)) ∧
    ∀ z μ ν, plaqCorners z μ ν ⊆ siteBox x₀ R →
      S.spacing j ^ 2 * ‖Dfw (S.spacing 0 : ℂ) 1 μ ((cellGaugeForm (S.spacing 0) x₀ A -
        cellAffine (S.spacing 0) x₀ (cellGaugeForm (S.spacing 0) x₀ A)) ν) z‖ ≤
          16810048 * h ^ (2 + β) * t * ((d1 x₀ z : ℝ) / S.L ^ j) ^ β := by
  have hh₀ := hh.1
  have ht₀ := ht.1
  constructor
  · intro b hb
    exact norm_sub_cellAffine_le hR hb (by positivity) hβ.1
      (fun _ _ hy ↦ H.norm_grad_sub_le_cell hr hR hh ht he hs hβ hy)
  · intro y i k hy
    obtain ⟨h₀, h₁, -, -⟩ := plaqCorners_subset_iff.mp hy
    rw [Dfw_sub_cellAffine (S.spacing_pos 0) hR (mem_bondsIn.mpr ⟨h₀, h₁⟩)]
    exact H.norm_grad_sub_le_cell hr hR hh ht he hs hβ hy

end IsSmoothPairRep

end CoreLean.WilsonLoop
