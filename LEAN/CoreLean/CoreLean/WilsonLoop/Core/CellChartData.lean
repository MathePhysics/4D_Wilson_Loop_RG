module

public import CoreLean.WilsonLoop.Core.CellKernelMoments
public import CoreLean.WilsonLoop.Core.CellDomainSum
public import CoreLean.WilsonLoop.Core.ChartTangent

/-!
# The data of the affine field of a cell

The proof of Core `lem:cell-energy` compares the energy of a cell, a second derivative in the fine
field, with the second derivative of the terms at the minimal configurations, a function of the data
on `T^{(j)}`. This file has the two facts about the data: the form `fieldForm` at a critical field
is the polarisation at its averages, and the averages of the cut affine field `χL^F` are affine near
the centre of the cell.

## Main statements

* `CoreLean.WilsonLoop.HasRealFieldBounds.fieldForm_lieLift_eq_partialForm`: the form at a critical
  field.
* `CoreLean.WilsonLoop.exists_affine_smul_levelAverage_cutAffineField`: the data of `χL^F`.

## References

* Core `lem:cell-energy`, the proof, "The data of the affine field" and "The fine field".
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField MultiscaleAverages SequenceAverages Lattices SequenceIndex RetainedGauge
open GaugeGroup Blocks Set
open Polarisation (nc)
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

/-- The number of points per side of upstream's lattice `T^{(j)}` is ours. -/
theorem CubeSystem.nn_seqDom_eq_cellNum (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k) :
    nn (hS C.seqDom) C.seqDom.mT C.seqDom.k j = C.cellNum j :=
  ((DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)).cellNum_eq_nn hj).symm

variable {hG : G.LieInput} {Q : PairSetting hG C.seqDom}

/-- The transport of the points of `T^{(j)}` in `zoneField` as a transport of the data. -/
theorem zoneField_eq_zoneField_rfl {S : SeqDom} {Q : PairSetting hG S} {j n : ℕ} {hj : j ≤ S.k}
    [NeZero n] (h : nn (hS S) S.mT S.k j = n) (B : Fin 4 × Site n → LieSpace hG) :
    zoneField S Q hj h B = zoneField S Q hj rfl fun b ↦ B (b.1, b.2.cast h) := by
  subst h
  rfl

/-- **The form at a critical field is the polarisation at its averages** (Core `lem:cell-energy`,
"The fine field"; `lem:action-coefficient`(i)): for `W` with `⟨∂W, ∂δ⟩ = 0` for every `δ` with
`Q_{j+1} δ = 0` and the data `B = a_{j+1} Q_{j+1} W` the tangent of the minimal configurations at
`B` is `W` up to a gradient, which the form does not see. -/
theorem HasRealFieldBounds.fieldForm_lieLift_eq_partialForm {E : TermFamily (N := N) C.seqDom}
    {ρ E₁ κ : ℝ} (h : HasRealFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hsimple : SimpleLie hG)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (haV : 0 < Q.P.aV0) (z : ZoneChart C.seqDom Q univ (j + 1) hj) (Λ T : Finset (Site C.size))
    {W : Fin 4 × Site C.size → LieSpace hG}
    (hW : ∀ δ, C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) δ = 0 → curvaturePairing (LieSpace hG) W δ = 0)
    {B : Fin 4 × Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) → LieSpace hG}
    (hB : B = fun e ↦ (C.spacing (j + 1) • C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) W) (e.1, e.2.cast (C.nn_seqDom_eq_cellNum hj))) :
    fieldForm hG E (C.cellDomains hj Λ T) (C.lieLift hG W) (C.lieLift hG W) =
      partialForm C.seqDom z E (C.cellDomains hj Λ T) (zoneField C.seqDom Q hj rfl B)
        (zoneField C.seqDom Q hj rfl B) := by
  obtain ⟨l, hl⟩ := (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0
    (Nat.zero_le _)).exists_fderiv_zoneHK_zoneField_eq Q hGc hconn haV (Nat.succ_pos j) z hW
  have hz := zoneField_eq_zoneField_rfl (Q := Q) (hj := hj) (C.nn_seqDom_eq_cellNum hj)
    (C.spacing (j + 1) • C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) W)
  rw [h.partialForm_eq_fieldForm hρ hsimple (C.cellDomains_subset _ _), hB, ← hz]
  exact (h.fieldForm_add_gradient hρ hsimple (C.cellDomains_subset _ _) hl).symm

/-- Special case of `HasRealFieldBounds.fieldForm_lieLift_eq_partialForm`. -/
theorem HasFieldBounds.fieldForm_lieLift_eq_partialForm {E : TermFamily (N := N) C.seqDom}
    {ρ E₁ κ : ℝ} (h : HasFieldBounds Q hj E ρ E₁ κ) (hρ : 0 < ρ) (hsimple : SimpleLie hG)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (haV : 0 < Q.P.aV0) (z : ZoneChart C.seqDom Q univ (j + 1) hj) (Λ T : Finset (Site C.size))
    {W : Fin 4 × Site C.size → LieSpace hG}
    (hW : ∀ δ, C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) δ = 0 → curvaturePairing (LieSpace hG) W δ = 0)
    {B : Fin 4 × Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) → LieSpace hG}
    (hB : B = fun e ↦ (C.spacing (j + 1) • C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) W) (e.1, e.2.cast (C.nn_seqDom_eq_cellNum hj))) :
    fieldForm hG E (C.cellDomains hj Λ T) (C.lieLift hG W) (C.lieLift hG W) =
      partialForm C.seqDom z E (C.cellDomains hj Λ T) (zoneField C.seqDom Q hj rfl B)
        (zoneField C.seqDom Q hj rfl B) :=
  h.hasRealFieldBounds.fieldForm_lieLift_eq_partialForm hρ hsimple hGc hconn haV z Λ T hW hB

omit [NeZero N] in
/-- The centre of a cell as a point of `T^{(j+1)}` lies at the centre of the cell. -/
theorem CubeSystem.levelEmbedding_levelCellEquiv_cellPoint (b : (C.pi (j + 1) hj).Idx) :
    C.levelEmbedding (j + 1) (hj.trans (Nat.le_add_left _ _))
      (C.levelCellEquiv hj (C.cellPoint hj b)) = (C.pi (j + 1) hj).centre b := by
  rw [CubeSystem.cellPoint, Equiv.apply_symm_apply]
  exact CubeGrid.centre_cubeOf_centre (C.cells_side_dvd_pi hj) b

omit [NeZero N] in
/-- **The averages of the cut affine field near the centre of a cell**, read on upstream's points:
`levelAverage_cutAffineField_add`. -/
theorem levelAverage_cutAffineField_add_cellPoint (hn : 48 ≤ C.cellNum (j + 1))
    (b : (C.pi (j + 1) hj).Idx) (o : Fin 4 → ℤ) (F : Fin 4 → Fin 4 → LieSpace hG) (μ : Fin 4)
    {x : Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1))}
    (hx : ∀ i, |(nc x i : ℝ)| ≤ C.cellNum (j + 1) / 16) :
    C.toScales.levelAverage (LieSpace hG) (j + 1) (hj.trans (Nat.le_add_left _ _))
        (cutAffineField ((C.pi (j + 1) hj).centre b) o F)
        (μ, (x + C.cellPoint hj b).cast (C.nn_seqDom_eq_cellNum hj)) =
      C.toScales.levelAverage (LieSpace hG) (j + 1) (hj.trans (Nat.le_add_left _ _))
        (cutAffineField ((C.pi (j + 1) hj).centre b) o F)
        (μ, (C.cellPoint hj b).cast (C.nn_seqDom_eq_cellNum hj)) +
      ∑ κ, (nc x κ : ℝ) • ((2 : ℝ)⁻¹ * (C.L : ℝ) ^ (j + 1)) • F κ μ := by
  have hc := C.levelEmbedding_levelCellEquiv_cellPoint (hj := hj) b
  have hnc (i) : nc (x.cast (C.nn_seqDom_eq_cellNum hj)) i = nc x i := by
    have key : ∀ {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (x : Site n),
        nc (x.cast h) i = nc x i := by
      intro n n' _ _ h x
      subst h
      rfl
    exact key _ _
  rw [Site.cast_add, ← hc]
  refine (levelAverage_cutAffineField_add (hj.trans (Nat.le_add_left _ _)) hn _ o F μ
    fun i ↦ ?_).trans ?_
  · rw [hnc]
    have := hx i
    rw [le_div_iff₀ (by norm_num)] at this
    have h' : (16 : ℝ) * |(nc x i : ℝ)| ≤ C.cellNum (j + 1) := by linarith
    exact_mod_cast h'
  · simp only [hnc]
    rfl

omit [NeZero N] in
/-- **The data of the affine field** (Core `lem:cell-energy`, the proof, "The data of the affine
field"): the data `B = a_{j+1} Q_{j+1}(χL^F)` are at most `n a_{j+1}² |F|`, `n = ℓ_𝕋/a_{j+1}`, and
affine in the cube of the side `⅛ ℓ_𝕋` about the centre of the cell, with a slope of at most
`a_{j+1}² |F|`. -/
theorem exists_affine_smul_levelAverage_cutAffineField (hn : 48 ≤ C.cellNum (j + 1))
    (b : (C.pi (j + 1) hj).Idx) {o : Fin 4 → ℤ} (ho : ∀ κ, 8 * |o κ| ≤ C.size)
    {F : Fin 4 → Fin 4 → LieSpace hG} {f : ℝ} (hF : ∀ κ ν, ‖F κ ν‖ ≤ f)
    {B : Fin 4 × Site (nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (j + 1)) → LieSpace hG}
    (hB : B = fun e ↦ (C.spacing (j + 1) • C.toScales.levelAverage (LieSpace hG) (j + 1)
      (hj.trans (Nat.le_add_left _ _)) (cutAffineField ((C.pi (j + 1) hj).centre b) o
        (C.spacing 0 • F))) (e.1, e.2.cast (C.nn_seqDom_eq_cellNum hj))) :
    (∀ e, ‖B e‖ ≤ C.cellNum (j + 1) * (C.spacing (j + 1) ^ 2 * f)) ∧
    ∃ F' : Fin 4 → Fin 4 → LieSpace hG, (∀ κ μ, ‖F' κ μ‖ ≤ C.spacing (j + 1) ^ 2 * f) ∧
      ∀ μ x, (∀ i, |(nc x i : ℝ)| ≤ C.cellNum (j + 1) / 16) →
        B (μ, x + C.cellPoint hj b) =
          B (μ, C.cellPoint hj b) + ∑ κ, (nc x κ : ℝ) • F' κ μ := by
  subst hB
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hs := (C.spacing_pos 0).le
  have hs' := (C.spacing_pos (j + 1)).le
  have hsp := C.toScales.spacing_eq_pow_mul (j + 1)
  have hp : j + 1 ≤ C.mT + C.k := hj.trans (Nat.le_add_left _ _)
  have hsize : (C.size : ℝ) = (C.L : ℝ) ^ (j + 1) * C.cellNum (j + 1) := by
    rw [← C.L_pow_mul_cellNum hp]; push_cast; rfl
  have hF' (κ ν : Fin 4) : ‖(C.spacing 0 • F) κ ν‖ ≤ C.spacing 0 * f := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hF κ ν) hs
  refine ⟨fun e ↦ ?_, fun κ μ ↦ C.spacing (j + 1) • ((2 : ℝ)⁻¹ * (C.L : ℝ) ^ (j + 1)) •
    (C.spacing 0 • F) κ μ, fun κ μ ↦ ?_, fun μ x hx ↦ ?_⟩
  · simp only [Pi.smul_apply]
    rw [norm_smul, Real.norm_of_nonneg hs']
    refine (mul_le_mul_of_nonneg_left (norm_levelAverage_le hp
      (norm_cutAffineField_le ho hF') _) hs').trans_eq ?_
    rw [hsize, hsp]
    ring
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg hs', Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF' κ μ) (by positivity))
      hs').trans ?_
    have : 0 ≤ C.spacing (j + 1) ^ 2 * f := by positivity
    linear_combination this / 2 + (-(1 / 2) * C.spacing (j + 1) * f) * hsp
  · simp only [Pi.smul_apply]
    rw [levelAverage_cutAffineField_add_cellPoint hn b o _ μ hx, smul_add, Finset.smul_sum]
    simp only [smul_comm (C.spacing (j + 1)), Pi.smul_apply]

end CoreLean.WilsonLoop
