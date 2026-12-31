module

public import CoreLean.ConcretePairing
public import CoreLean.Hessian
public import CoreLean.OpNorm

/-!
# Representatives of linear functionals for the trace pairing

A complex linear functional `φ` of matrix-valued functions `f : ι → M_N(ℂ)` on a finite set is the
pairing `Σ_i tr(f(i) X(i))` with exactly one function `X`, its representative. On the lattice, with
the weight `a⁴` of Core `eq:pairing`, this turns a linear functional of the `1`-forms, or of the
covariant gradients, into the source paired with them. The value of the representative at one
point is bounded by the values of `φ` on the functions carried by that point.

The Supplement writes its sources as transposes of explicit operators (the proofs of
`lem:average-square`, `lem:curl-average`, `lem:curvature-term`). The representative of the
composite functional is that transpose, and its bound at one bond is the duality used there.

## Main definitions

* `CoreLean.traceRep φ`: the representative, `Σ_i tr(f(i) traceRep φ i) = φ f`.
* `CoreLean.pairRep a ψ`: for a functional of families `κ → Form0 N n`, the family with
  `Σ_q ⟨G_q, pairRep a ψ q⟩ = ψ G` for the pairing of Core `eq:pairing` at a nonzero spacing `a`.

## Main statements

* `CoreLean.norm_le_of_forall_norm_ntr_mul_le`: `‖X‖ ≤ N c` if `|tr(ZX)| ≤ c‖Z‖` for every `Z`.
* `CoreLean.sum_pair0_pairRep`, `CoreLean.pair1_pairRep`: the defining identities.
* `CoreLean.norm_pairRep_le`: the bound at one point by the values on single functions.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A matrix is bounded by its pairings: `‖X‖ ≤ N c` if `|tr(ZX)| ≤ c ‖Z‖` for every `Z`. -/
theorem norm_le_of_forall_norm_ntr_mul_le {X : Mat} {c : ℝ}
    (h : ∀ Z : Mat, ‖ntr (Z * X)‖ ≤ c * ‖Z‖) : ‖X‖ ≤ N * c := by
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · have h1 := (norm_nonneg _).trans (h 1)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [← h0]
    · have : 0 < ‖(1 : Mat)‖ := by
        have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        exact norm_pos_iff.2 one_ne_zero
      rw [← h0]
      exact mul_nonneg (Nat.cast_nonneg N) (nonneg_of_mul_nonneg_left h1 this)
  · have h1 : ‖X‖ ^ 2 ≤ N * hs2 X := by
      refine (pow_le_pow_left₀ h0.le (opNorm_le_sqrt_mul_hs X) 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq]
    have h2 : hs2 X ≤ c * ‖X‖ := by
      have := h Xᴴ
      rw [opNorm_conjTranspose] at this
      exact (Complex.re_le_norm _).trans this
    refine le_of_mul_le_mul_right ?_ h0
    calc ‖X‖ * ‖X‖ = ‖X‖ ^ 2 := (sq _).symm
      _ ≤ N * (c * ‖X‖) := h1.trans (by gcongr)
      _ = N * c * ‖X‖ := by ring

section Rep

variable {ι : Type*} [Fintype ι]

open ConcretePairing in
/-- **The representative of a linear functional** for the trace pairing
`(f, X) ↦ Σ_i tr(f(i) X(i))`, which is nondegenerate. -/
def traceRep (φ : Module.Dual ℂ (ι → Mat)) : ι → Mat :=
  ((wpair fun _ : ι ↦ ((1 : ℝ) : ℂ)).toDual
    (wpair_nondegenerate (fun _ ↦ 1) fun _ ↦ one_pos)).symm φ

/-- The defining identity of `traceRep`. -/
theorem sum_ntr_mul_traceRep (φ : Module.Dual ℂ (ι → Mat)) (f : ι → Mat) :
    ∑ i, ntr (f i * traceRep φ i) = φ f := by
  have e := LinearMap.BilinForm.apply_toDual_symm_apply
    (hB := ConcretePairing.wpair_nondegenerate (N := N) (fun _ : ι ↦ 1) fun _ ↦ one_pos) φ f
  rw [← e, traceRep, ConcretePairing.wpair_apply]
  simp only [Complex.ofReal_one, one_mul, ntr_mul_comm (f _)]

variable [DecidableEq ι]

/-- The value of `traceRep φ` at one point, tested with a matrix. -/
theorem ntr_mul_traceRep (φ : Module.Dual ℂ (ι → Mat)) (i : ι) (Y : Mat) :
    ntr (Y * traceRep φ i) = φ (Pi.single i Y) := by
  rw [← sum_ntr_mul_traceRep, sum_eq_single i (fun j _ hj ↦ by simp [hj, ntr]) (by simp)]
  simp

/-- **The bound of a representative at one point** by the values of the functional on the
functions carried by that point. -/
theorem norm_traceRep_le {φ : Module.Dual ℂ (ι → Mat)} {i : ι} {c : ℝ}
    (h : ∀ Y : Mat, ‖φ (Pi.single i Y)‖ ≤ c * ‖Y‖) : ‖traceRep φ i‖ ≤ N * c :=
  norm_le_of_forall_norm_ntr_mul_le fun Y ↦ by rw [ntr_mul_traceRep]; exact h Y

end Rep

section Lattice

variable {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- **The representative of a linear functional of families of `0`-forms** for the pairing of
Core `eq:pairing` at a nonzero spacing `a`: `Σ_q ⟨G_q, pairRep a ψ q⟩ = ψ G` (`sum_pair0_pairRep`).
For `κ = Fin 4` the families are the `1`-forms (`pair1_pairRep`); for `κ = Fin 4 × Fin 4` they are
the covariant gradients `∇_U A` of Core `def:current`. The functional is read on the families as
functions of the pairs `(q, x)` through `LinearEquiv.curry`. -/
def pairRep (a : ℂ) (ψ : Module.Dual ℂ (κ → Form0 N n)) : κ → Form0 N n := fun q x ↦
  (a ^ 4)⁻¹ • traceRep (ψ ∘ₗ (LinearEquiv.curry ℂ Mat κ (Site n)).toLinearMap) (q, x)

/-- The defining identity of `pairRep`, at a nonzero spacing `a`. -/
theorem sum_pair0_pairRep {a : ℂ} (ha : a ≠ 0) (ψ : Module.Dual ℂ (κ → Form0 N n))
    (G : κ → Form0 N n) : ∑ q, pair0 a (G q) (pairRep a ψ q) = ψ G := by
  have e := sum_ntr_mul_traceRep (ψ ∘ₗ (LinearEquiv.curry ℂ Mat κ (Site n)).toLinearMap)
    fun p : κ × Site n ↦ G p.1 p.2
  rw [Fintype.sum_prod_type] at e
  change _ = (ψ ∘ₗ (LinearEquiv.curry ℂ Mat κ (Site n)).toLinearMap) fun p : κ × Site n ↦ G p.1 p.2
  rw [← e]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [pairRep, Matrix.mul_smul, ntr_smul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 ha),
    one_mul]

/-- `pairRep` for `1`-forms: `⟨T, pairRep a φ⟩ = φ T`. -/
theorem pair1_pairRep {a : ℂ} (ha : a ≠ 0) (φ : Module.Dual ℂ (Form1 N n)) (T : Form1 N n) :
    pair1 a T (pairRep a φ) = φ T :=
  sum_pair0_pairRep ha φ T

/-- A single-site test of the defining identity for the pairing of Core `eq:pairing`. -/
theorem mul_ntr_mul_pairRep [DecidableEq κ] {a : ℂ} (ha : a ≠ 0)
    (ψ : Module.Dual ℂ (κ → Form0 N n)) (q : κ) (x : Site n) (Y : Mat) :
    a ^ 4 * ntr (Y * pairRep a ψ q x) = ψ (Pi.single q (Pi.single x Y)) := by
  rw [← sum_pair0_pairRep ha, sum_eq_single q (fun p _ hp ↦ by simp [hp, pair0, ntr]) (by simp),
    Pi.single_eq_same, pair0, sum_eq_single x (fun y _ hy ↦ by simp [hy, ntr]) (by simp),
    Pi.single_eq_same]

/-- **The bound of `pairRep` at one point** by the values of the functional on the families
carried by that point. -/
theorem norm_pairRep_le [DecidableEq κ] {a : ℂ} (ha : a ≠ 0)
    {ψ : Module.Dual ℂ (κ → Form0 N n)} {q : κ} {x : Site n} {c : ℝ}
    (h : ∀ Y : Mat, ‖ψ (Pi.single q (Pi.single x Y))‖ ≤ c * ‖Y‖) :
    ‖pairRep a ψ q x‖ ≤ N * c / ‖a‖ ^ 4 := by
  rw [mul_div_assoc]
  apply norm_le_of_forall_norm_ntr_mul_le
  intro Y
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm, ← norm_pow, ← norm_mul,
    mul_ntr_mul_pairRep ha]
  exact h Y

end Lattice

end CoreLean
