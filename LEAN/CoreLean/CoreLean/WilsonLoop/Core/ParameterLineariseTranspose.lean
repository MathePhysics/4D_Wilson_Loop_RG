module

public import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
public import CoreLean.RetainedTripleSetMoments
public import CoreLean.WilsonLoop.Core.SummationNumbers
import CoreLean.RetainedTripleSetWeightedCorrections
import CoreLean.RetainedTripleSetLinearising
import CoreLean.RetainedTripleQuadraticResponse
import CoreLean.WilsonLoop.Core.SecondFormBound
import CoreLean.WilsonLoop.Core.SourceMapLocality

/-!
# The transposes of the derivative of the linearising map in the value norm

The value entry of the gradient in Supplement `eq:gradient-representation` contains `𝔇(A')ᵀ μ₁` and
`𝔇₃(A')ᵀ μ₂` with `μᵢ = Hᵀ Wᵢ`, that is, the transposes of `H 𝔇(A')` and `H 𝔇₃(A')` at one-forms
`Wᵢ`.  This file bounds them in the norm of order `-3`, with the factors `‖A'‖` and `‖A'‖²`.

## Main definitions

* `liftTransposeConst`, `remainderTransposeConst`, `cubicTransposeConst`: the constants.

## Main statements

* `WalkLocal.retainedTripleSetLiftTranspose_le`: `Hᵀ` is bounded in the norms of order `-3`.
* `WalkLocal.retainedTripleSet_linearising_transposes_le`: the two bounds for an analytic solution
  of the linearising equation.
* `ParameterFamilies.liftTranspose_eq`: the transpose of `H d` is `dᵀ Hᵀ`.
* `ParameterFamilies.liftTranspose_congr`: it reads a one-form at the bonds of `Z(σ)` only.
* `ParameterFamilies.pairForm1_constraintTranspose`: the defining property of the transpose of a map
  from the forms to the data.
* `ParameterFamilies.landauValue_constraintTranspose_fderiv_linearise_le`: the two bounds for the
  transposes of the derivatives of `𝖣` and of its cubic part, at any data on the rows.
* `ParameterFamilies.landauValue_liftTranspose_fderiv_linearise_le_layer`: the two bounds for `𝖣`,
  by the norm of `HᵀW`.
* `ParameterFamilies.landauValue_liftTranspose_fderiv_linearise_le`: the same by the norm of `W`.

## Implementation notes

* The bound of `Hᵀ` uses the decay of `H` only, and no regularity of the configuration, since the
  source has no divergence part.
* `𝖣` reads a form through its projection `P` to `𝔤ᶜ`, so that `𝖣'(X) = D'(PX) P` with `D` an
  analytic solution on all forms.  The projection costs the factor `√N`.

## References

* Core `def:operator-triple`, `lem:constraint-remainder`, `prop:divergence-fixed-points`,
  `eq:linearising-transposes`, `lem:potential-gradients`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`, `eq:two-run-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages WalkLocal WalkFamilies SequenceOperators
  PairConcrete ConcretePairing

/-- The constant of `Hᵀ` in the norms of order `-3`, for the bound `B` of `H` and the rate `ρ` of
the sum over the blocks. -/
def liftTransposeConst (N L : ℕ) (B ρ : ℝ) : ℝ :=
  N * (4 * (summationC1 L (1 / 2) ρ * (B * √N)))

/-- The constant of the transposed derivative of the remainder `𝖢` (Core `lem:constraint-remainder`)
at the corrected argument `A - H 𝖣(A)`, per unit of the norm of `A`. -/
def remainderTransposeConst (N L : ℕ) (B C_K : ℝ) : ℝ :=
  16 * N * ((L : ℝ) ^ 3 * (C_K * (L * (1 + B * √N))))

/-- The constant of the transposed derivative of the cubic part of `𝖣`, per unit of the square of
the norm of the argument: `ε` is the radius of the bounds of `𝖢`, `K` bounds `Hᵀ`, and
`‖𝖣(A)‖ ≤ q ‖A‖²`. -/
def cubicTransposeConst (N L : ℕ) (B C_Q C_K ε K q : ℝ) : ℝ :=
  16 * N * (2 * C_Q * ((L : ℝ) ^ 3) ^ 2 * (B * √N * q)) +
    16 * N * ((L : ℝ) ^ 3 * (2 * C_K * (L * (1 + B * √N)) ^ 2 / ε)) +
    2 * K * remainderTransposeConst N L B C_K ^ 2

theorem liftTransposeConst_nonneg (N L : ℕ) {B : ℝ} (ρ : ℝ) (hB : 0 ≤ B) :
    0 ≤ liftTransposeConst N L B ρ := by
  have := summationC1_nonneg L (1 / 2) ρ
  unfold liftTransposeConst
  positivity

theorem remainderTransposeConst_nonneg (N L : ℕ) {B C_K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ C_K) :
    0 ≤ remainderTransposeConst N L B C_K := by
  unfold remainderTransposeConst
  positivity

theorem cubicTransposeConst_nonneg (N L : ℕ) {B C_Q C_K ε K q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ C_Q)
    (hCK : 0 ≤ C_K) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hq : 0 ≤ q) :
    0 ≤ cubicTransposeConst N L B C_Q C_K ε K q := by
  unfold cubicTransposeConst
  positivity

end CoreLean.WilsonLoop

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "u[" A "]" => landauValueNorm (S := S) (fun _ ↦ 1) (-1) A
local notation "p[" A "]" => landauValueNorm (S := S) (fun _ ↦ 1) (-3) A

/-- A datum at one row, in the norm with the weight which grows from that row. -/
theorem retainedTripleSetLayerNorm_single_le (Z : Set (Tor (ellT S.L S.mT)))
    [DecidableEq (retainedTripleSetRows (S := S) Z)] (θ : ℝ)
    (c : retainedTripleSetRows (S := S) Z) (Y : Mat) :
    retainedTripleSetLayerNorm Z (fun y ↦ Real.exp (θ * dB S y (layerInitialCenter c.val)))
      (Pi.single c Y) ≤ c.val.ac * ‖Y‖ := by
  refine (retainedTripleSetLayerNorm_le Z _ _ (mul_nonneg c.val.ac_pos.le (norm_nonneg _))).2
    fun d ↦ ?_
  by_cases hd : d = c
  · subst hd
    simp [retainedAverageLayerWeight, dB, S.dF_self]
  · rw [Pi.single_eq_of_ne hd, norm_zero, mul_zero]
    exact mul_nonneg c.val.ac_pos.le (norm_nonneg _)

variable {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {op : RetainedTripleSetOperators hG Z} {β B θ ρ : ℝ}

/-- **The pairing of a one-form of order `-1` which decays from a block with one of order `-3`**:
if `a‖A‖ ≤ M e^{-θ d(y₀, ·)}`, in the norm with the growing weight, then the pairing with `W` is at
most `4 c₁ M` times the norm of `W`. -/
theorem norm_pair1_le_of_decay (hρ : 0 < ρ) (hρθ : ρ ≤ 2 * θ)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y₀ : Bp S) {A : Forms}
    {M : ℝ} (hM : 0 ≤ M) (hA : landauValueNorm (fun y ↦ Real.exp (θ * dB S y y₀)) (-1) A ≤ M)
    (W : Forms) :
    ‖pair1 (aC S) A W‖ ≤ 4 * (summationC1 S.L (1 / 2) ρ * (M * p[W])) := by
  have hW : 0 ≤ p[W] := solution_holder_norm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hpair (i : Fin 4) :
      ‖pair0 (aC S) (A i) (W i)‖ ≤ summationC1 S.L (1 / 2) ρ * (M * p[W]) := by
    refine norm_pair0_le hρ (mul_nonneg hM hW) hsep y₀ fun x ↦ ?_
    let y : Bp S := ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩
    let a := vectorBlockSpacing S x
    have ha : 0 < a := vectorBlockSpacing_pos S x
    have hd : 0 ≤ dB S y y₀ := dB_nonneg S y y₀
    have h₁ : Real.exp (θ * dB S y y₀) * a * ‖A i x‖ ≤ M := by
      have h := (landauValue_sample_le _ (-1) A i x).trans hA
      rwa [neg_neg, Real.rpow_one] at h
    have h₂ : a ^ 3 * ‖W i x‖ ≤ p[W] := by
      have h := landauValue_sample_le (S := S) (fun _ ↦ 1) (-3) W i x
      rwa [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, landauSiteWeight,
        one_mul] at h
    have h₃ : a * ‖A i x‖ ≤ M * Real.exp (-(1 / 2 * ρ * dB S y₀ y)) := by
      rw [show dB S y₀ y = dB S y y₀ from S.dF_comm y₀.val y.val, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (Real.exp_pos _)]
      have hexp : Real.exp (1 / 2 * ρ * dB S y y₀) ≤ Real.exp (θ * dB S y y₀) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)
      calc a * ‖A i x‖ * Real.exp (1 / 2 * ρ * dB S y y₀)
          ≤ a * ‖A i x‖ * Real.exp (θ * dB S y y₀) :=
            mul_le_mul_of_nonneg_left hexp (mul_nonneg ha.le (norm_nonneg _))
        _ = Real.exp (θ * dB S y y₀) * a * ‖A i x‖ := by ring
        _ ≤ M := h₁
    calc a ^ 4 * (‖A i x‖ * ‖W i x‖) = (a * ‖A i x‖) * (a ^ 3 * ‖W i x‖) := by ring
      _ ≤ M * Real.exp (-(1 / 2 * ρ * dB S y₀ y)) * p[W] :=
        mul_le_mul h₃ h₂ (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _))
          (mul_nonneg hM (Real.exp_pos _).le)
      _ = _ := by ring
  calc ‖pair1 (aC S) A W‖ ≤ ∑ i : Fin 4, ‖pair0 (aC S) (A i) (W i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, summationC1 S.L (1 / 2) ρ * (M * p[W]) :=
      Finset.sum_le_sum fun i _ ↦ hpair i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- **The transpose of `H` in the norms of order `-3`** (Core `prop:divergence-fixed-points`), for a
source without divergence part.  The decay (T1) of `H` at the rate `θ` is used, and nothing on the
configuration. -/
theorem retainedTripleSetLiftTranspose_le (hB : 0 ≤ B) (hρ : 0 < ρ) (hρθ : ρ ≤ 2 * θ)
    (hsep : S.toContSeq.r1 (1 / 2) ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hop : RetainedTripleSetOperatorBounds hG Z V op β B θ) (W : Forms) :
    retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) (retainedTripleSetLiftTranspose hG Z op W) ≤
      liftTransposeConst N S.L B ρ * p[W] := by
  classical
  have hW : 0 ≤ p[W] := solution_holder_norm_nonneg _ (fun _ ↦ zero_le_one) _ _
  have hb : 0 ≤ B * √N := mul_nonneg hB (Real.sqrt_nonneg _)
  let C := 4 * (summationC1 S.L (1 / 2) ρ * (B * √N * p[W]))
  have hC : 0 ≤ C :=
    mul_nonneg (by norm_num) (mul_nonneg (summationC1_nonneg _ _ _) (mul_nonneg hb hW))
  -- The pairing of `Hᵀ W` with a datum at one row is that of `W` with its lift, which decays.
  have hrow (c : retainedTripleSetRows (S := S) Z) (Y : Mat) :
      ‖wpair (fun b : retainedTripleSetRows (S := S) Z ↦ b.val.ac ^ 4) (Pi.single c Y)
        (retainedTripleSetLiftTranspose hG Z op W)‖ ≤ c.val.ac * C * ‖Y‖ := by
    have hA := (le_max_left _ _).trans ((retainedTripleSetLift_weighted_bound hG Z V op hB hop _
      (retainedLinearisingLocalWeight θ (by linarith) (layerInitialCenter c.val))
        (Pi.single c Y)).trans
          (mul_le_mul_of_nonneg_left (retainedTripleSetLayerNorm_single_le Z θ c Y) hb))
    rw [retainedTripleSetLiftTranspose_pair]
    refine (norm_pair1_le_of_decay hρ hρθ hsep _
      (mul_nonneg hb (mul_nonneg c.val.ac_pos.le (norm_nonneg _))) hA W).trans_eq ?_
    ring
  refine (retainedTripleSetLayerOrderThreeNorm_le Z _ _ (mul_nonneg
    (liftTransposeConst_nonneg N S.L ρ hB) hW)).2 fun c ↦ ?_
  have h := retainedDivergence_layer_test_of_spacing (fun b : retainedTripleSetRows (S := S) Z ↦
    b.val.ac) c c.val.ac_pos (retainedTripleSetLiftTranspose hG Z op W) hC (hrow c)
  rw [retainedAverageLayerWeight, neg_neg, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  refine h.trans_eq ?_
  simp only [C, liftTransposeConst]
  ring

/-- **The transposed derivatives of a solution of the linearising equation** (Core
`eq:linearising-transposes`; Core `lem:potential-gradients`): for `D(X) = 𝖢(X - H D(X))` near `A`,
with `‖D(A)‖ ≤ ‖A‖`, the transpose of `D'(A)` is bounded in the norms of order `-3` with the factor
`‖A‖`; if also `‖D(A)‖ ≤ q ‖A‖²`, the transpose of the derivative of `D - 𝖰` at `A` is bounded with
the factor `‖A‖²`.  Assumed here: the bounds of the rows of `𝖢` (Core `lem:constraint-remainder`),
the bound of `H`, the bound `K` of `Hᵀ`, and the smallness of `A`. -/
theorem retainedTripleSet_linearising_transposes_le {ε C₂ C₃ C_Q C_K K : ℝ} (hε : 0 < ε)
    (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hrow : ∀ b : retainedTripleSetRows (S := S) Z,
      RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hHt : ∀ W : Forms, retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1)
      (retainedTripleSetLiftTranspose hG Z op W) ≤ K * p[W])
    {D : Forms → retainedTripleSetRows (S := S) Z → Mat} {A : Forms} (hD : AnalyticAt ℂ D A)
    (hEq : D =ᶠ[𝓝 A] fun X ↦
      retainedTripleSetRemainder Z V (X - retainedTripleSetLift hG Z op (D X)))
    (hDA : retainedTripleSetLayerNorm Z (fun _ ↦ 1) (D A) ≤ u[A])
    (hsize : (S.L : ℝ) * ((1 + B * √N) * u[A]) ≤ ε / 2)
    (hinv : K * (remainderTransposeConst N S.L B C_K * u[A]) ≤ 1 / 2)
    (μ : retainedTripleSetRows (S := S) Z → Mat) :
    p[retainedTripleSetConstraintTranspose Z (fderiv ℂ D A).toLinearMap μ] ≤
        2 * remainderTransposeConst N S.L B C_K * u[A] *
          retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) μ ∧
      ∀ q : ℝ, 0 ≤ q → retainedTripleSetLayerNorm Z (fun _ ↦ 1) (D A) ≤ q * u[A] ^ 2 →
        p[retainedTripleSetConstraintTranspose Z
          (fderiv ℂ (fun X ↦ D X - retainedTripleSetQuadratic Z V X X) A).toLinearMap μ] ≤
        cubicTransposeConst N S.L B C_Q C_K ε K q * u[A] ^ 2 *
          retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) μ := by
  let H := retainedTripleSetLift hG Z op
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let b := B * √N
  let T := A - H (D A)
  let t := (S.L : ℝ) * u[T]
  let C := 16 * (N : ℝ) * ((S.L : ℝ) ^ 3 * (C_K * t))
  have hu (X : Forms) : 0 ≤ u[X] := retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) X
  have hb : 0 ≤ b := by positivity
  have hone (ν : retainedTripleSetRows (S := S) Z → Mat) := retainedTripleSetLayerOrderThreeNorm_eq
    (N := N) Z (fun _ ↦ 1) (fun _ ↦ zero_le_one) ν
  have hweight : RetainedAverageWeight S 0 (fun _ ↦ 1) :=
    ⟨fun _ ↦ one_pos, fun _ _ ↦ by simp⟩
  have hloss : retainedAverageWeightLoss S 0 = (S.L : ℝ) ^ 3 := by simp [retainedAverageWeightLoss]
  -- The corrected argument `T = A - H D(A)`.
  have hH := retainedTripleSet_lift_scaled_bound hG Z V op hB hθ hop (D A)
  have hHD : u[H (D A)] ≤ b * u[A] := hH.trans (mul_le_mul_of_nonneg_left hDA hb)
  have hT : u[T] ≤ (1 + b) * u[A] := by
    have h := retainedTripleValueNorm_sub_le (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) A
      (H (D A))
    change u[T] ≤ _ at h
    linarith
  have ht₀ : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (hu T)
  have ht : t ≤ S.L * ((1 + b) * u[A]) := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
  have htε : t ≤ ε / 2 := ht.trans hsize
  have hC₀ : 0 ≤ C := by positivity
  have hC : C ≤ remainderTransposeConst N S.L B C_K * u[A] := by
    calc C ≤ 16 * (N : ℝ) * ((S.L : ℝ) ^ 3 * (C_K * (S.L * ((1 + b) * u[A])))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hCK)
            (by positivity)) (by positivity)
      _ = _ := by unfold remainderTransposeConst; ring
  have hKC : K * C ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hC hK).trans hinv
  have hn : 0 ≤ retainedTripleSetLayerOrderThreeNorm Z (fun _ ↦ 1) μ :=
    retainedTripleSetLayerOrderThreeNorm_nonneg Z _ (fun _ ↦ zero_le_one) μ
  simp only [hone] at hHt hn ⊢
  have hT' := retainedTripleSet_remainder_transposes Z le_rfl hε le_rfl hCK hRM hrow _ hweight T htε
  have han : AnalyticAt ℂ (retainedTripleSetRemainder Z V) T := by
    have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) S.L]
    exact analyticAt_pi_iff.2 fun c ↦
      (hrow c).analytic T t ht₀ (by linarith) (constraintSize_le_on_support hRM₂ T c.val)
  constructor
  · have hd := retainedDivergence_linearising_derivative_equation_for _ H D A hD han hEq
    refine (retained_triple_linearising_transpose_leOn (retainedTripleSetRows Z) H Ht
      (retainedTripleSetLiftTranspose_pair hG Z op) (fderiv ℂ D A).toLinearMap
      (fderiv ℂ (retainedTripleSetRemainder Z V) T).toLinearMap hd (fun _ ↦ 1) (fun _ ↦ one_pos)
      hC₀ hK hKC (fun ν ↦ ?_) hHt μ).trans ?_
    · have hν := retainedTripleLayerOrderThreeNormOn_nonneg (retainedTripleSetRows Z) (fun _ ↦ 1) ν
      have h := (hT' ν hν ((retainedTripleLayerOrderThreeNormOn_le (retainedTripleSetRows Z) _
        (fun _ ↦ zero_le_one) ν hν).1 le_rfl)).1
      rwa [hloss] at h
    · rw [mul_assoc 2 (remainderTransposeConst N S.L B C_K)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC zero_le_two) hn
  · intro q hq hDq
    have hTA : u[T - A] ≤ b * (q * u[A] ^ 2) := by
      have h : T - A = -H (D A) := by simp only [T]; abel
      rw [h, ← retainedLinearisingFineScale_norm, map_neg, norm_neg,
        retainedLinearisingFineScale_norm]
      exact hH.trans (mul_le_mul_of_nonneg_left hDq hb)
    have h := retainedTripleSet_cubic_first_transpose Z V H Ht
      (retainedTripleSetLiftTranspose_pair hG Z op) D A hD hEq le_rfl hε le_rfl hCQ hCK hK hRM hrow
      hweight hHt
    simp only [hloss] at h
    refine (h htε hKC μ).trans (mul_le_mul_of_nonneg_right ?_ hn)
    have h₁ : 16 * (N : ℝ) * (2 * C_Q * ((S.L : ℝ) ^ 3) ^ 2 * u[T - A]) ≤
        16 * N * (2 * C_Q * ((S.L : ℝ) ^ 3) ^ 2 * (b * (q * u[A] ^ 2))) := by gcongr
    have h₂ : 16 * (N : ℝ) * ((S.L : ℝ) ^ 3 * (2 * C_K * t ^ 2 / ε)) ≤
        16 * N * ((S.L : ℝ) ^ 3 * (2 * C_K * (S.L * ((1 + b) * u[A])) ^ 2 / ε)) := by gcongr
    have h₃ : 2 * C * K * C ≤ 2 * (remainderTransposeConst N S.L B C_K * u[A]) * K *
        (remainderTransposeConst N S.L B C_K * u[A]) := by
      have := hC₀.trans hC
      gcongr
    refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
    unfold cubicTransposeConst
    ring

end CoreLean.WalkLocal

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceIndex SequenceAverages WalkLocal WalkFamilies SequenceOperators
  PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Form1 N (SequenceAverages.N0 T)
local notation "u[" A "]" => landauValueNorm (S := T) (fun _ ↦ 1) (-1) A
local notation "p[" A "]" => landauValueNorm (S := T) (fun _ ↦ 1) (-3) A

/-- **The transpose of `H d` is `dᵀ Hᵀ`** (Core `eq:potential-gradients`), with `Hᵀ` and `dᵀ` the
transposes for the pairings of the one-forms and of the data on the rows of `Z(σ)`. -/
theorem liftTranspose_eq
    (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat)) (W : Fine) :
    E.liftTranspose Yc σ s Φ d W =
      retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ) d.toLinearMap
        (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos T)).2 _ fun B ↦ ?_)
  rw [map_sub, sub_eq_zero, liftTranspose_pair, pairForm1_symm (aC T) B]
  refine Eq.trans ?_ (transpose_spec _ _ _ _ _ _).symm
  rw [wpair_symm]
  exact (pairForm1_apply _ _ _).trans (retainedTripleSetLiftTranspose_pair hG _ _ W (d B)).symm

/-- **The transpose of `H d` reads a one-form at the bonds of `Z(σ)` only** (Core
`def:operator-triple`, `eq:potential-gradients`): `H` has values supported there. -/
theorem liftTranspose_congr
    (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat)) {W W' : Fine}
    (h : ∀ μ, ∀ x ∈ bondsOf (T.ef ⁻¹' ZSigma E.hD m n Yc σ) μ, W μ x = W' μ x) :
    E.liftTranspose Yc σ s Φ d W = E.liftTranspose Yc σ s Φ d W' := by
  rw [liftTranspose_eq, liftTranspose_eq, retainedTripleSetLiftTranspose_compress_congr hG _
    (E.operators Yc σ s Φ) (retainedTripleCompress_congr hG h)]

omit [NeZero N] in
/-- The transpose `Fᵀ` in the trace pairings of the forms and of the data on the rows of `Z`
(Core `eq:linearising-transposes`). -/
theorem pairForm1_constraintTranspose {Z : Set (Tor (ellT T.L T.mT))}
    (F : Fine →ₗ[ℂ] (retainedTripleSetRows (S := T) Z → Mat))
    (η : retainedTripleSetRows (S := T) Z → Mat) (B : Fine) :
    pairForm1 (aC T) (retainedTripleSetConstraintTranspose Z F η) B =
      wpair (fun c : retainedTripleSetRows (S := T) Z ↦ ((c.val.ac : ℂ)) ^ 4) η (F B) :=
  transpose_spec _ _ _ _ _ _

/-- The transpose of `d P`, with `P` the projection to `𝔤ᶜ`, is `P dᵀ` (Core
`eq:linearising-transposes`). -/
theorem constraintTranspose_comp_lieProjection {Z : Set (Tor (ellT T.L T.mT))}
    (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) Z → Mat))
    (η : retainedTripleSetRows (S := T) Z → Mat) :
    retainedTripleSetConstraintTranspose Z
        (d.comp ((lieForms hG).subtypeL.comp (retainedLieProjection (S := T) hG))).toLinearMap η =
      (retainedLieProjection (S := T) hG
        (retainedTripleSetConstraintTranspose Z d.toLinearMap η)).val := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos T)).1 _ fun B ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, pairForm1_constraintTranspose]
  exact (pairForm1_constraintTranspose d.toLinearMap η _).symm.trans
    (CriticalSequence.piF1_symm hG Set.univ (aC T) _ B).symm

/-- The transpose of `H d P`, with `P` the projection to `𝔤ᶜ`, is `P (H d)ᵀ`. -/
theorem liftTranspose_comp_lieProjection
    (d : Fine →L[ℂ] (retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat)) (W : Fine) :
    E.liftTranspose Yc σ s Φ
        (d.comp ((lieForms hG).subtypeL.comp (retainedLieProjection (S := T) hG))) W =
      (retainedLieProjection (S := T) hG (E.liftTranspose Yc σ s Φ d W)).val := by
  rw [liftTranspose_eq, liftTranspose_eq, constraintTranspose_comp_lieProjection]

/-- **The transposes of the derivatives of `𝖣` and of its cubic part** (Core
`eq:linearising-transposes`; Supplement `prop:two-run-gradients`): at a form `X` whose projection to
`𝔤ᶜ` has norm `u < a₃`, the transposes of `𝔇(X)` and of `𝔇₃(X)`, with `𝔇₃` the derivative of
`𝖣 - 𝖰(P·, P·)`, are bounded in the norms of order `-3`, with the factors `u` and `u²`.  The data
`η` on the rows are arbitrary.  Assumed here: the bounds of the rows of `𝖢` and its values in `𝔤ᶜ`
on the ball `L‖A‖ ≤ ε`, the bounds of the operators with parameters (expected from Core
`prop:parameter-field`), the two conditions on `a₃`, and the further smallness `hinv` of `u`, under
which the transposed linearising equation is inverted. -/
theorem landauValue_constraintTranspose_fderiv_linearise_le {ε C₂ C₃ C_Q C_K β B θ : ℝ} (hε : 0 < ε)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hB : 1 ≤ B) (hθ : E.θ ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine}
    (hX : u[(retainedLieProjection (S := T) hG X).val] < E.a₃)
    (hinv : liftTransposeConst N T.L B (E.θ / 2) *
      (remainderTransposeConst N T.L B C_K * u[(retainedLieProjection (S := T) hG X).val]) ≤ 1 / 2)
    (η : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ) → Mat) :
    p[retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ)
        (fderiv ℂ (E.linearise Yc σ s Φ) X).toLinearMap η] ≤
        √N * (2 * remainderTransposeConst N T.L B C_K) *
          u[(retainedLieProjection (S := T) hG X).val] *
            retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η ∧
      p[retainedTripleSetConstraintTranspose (ZSigma E.hD m n Yc σ)
        (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
          retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
            (retainedLieProjection (S := T) hG Y).val (retainedLieProjection (S := T) hG Y).val)
            X).toLinearMap η] ≤
        √N * cubicTransposeConst N T.L B C_Q C_K ε (liftTransposeConst N T.L B (E.θ / 2))
            (2 * ((C₂ + 1) * (T.L : ℝ) ^ 2)) *
          u[(retainedLieProjection (S := T) hG X).val] ^ 2 *
            retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) η := by
  let P : Fine →L[ℂ] Fine := (lieForms hG).subtypeL.comp (retainedLieProjection (S := T) hG)
  let Z := ZSigma E.hD m n Yc σ
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hθ₀ : 0 < θ := E.hθ.trans_le hθ
  have hu : 0 ≤ u[P X] := retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) _
  have ha : 0 ≤ E.a₃ := hu.trans hX.le
  have hK := liftTransposeConst_nonneg N T.L (E.θ / 2) hB₀
  have hHt := retainedTripleSetLiftTranspose_le hB₀ (half_pos E.hθ) (by linarith [E.hθ]) E.hr hop
  obtain ⟨D, hD, hval⟩ :=
    exists_analyticAt_eq_linearise hε hC₂ hC₃ hB hθ₀.le hrow hop hlie ha hrad hsmall
  obtain ⟨hDan, hDeq⟩ := hD _ hX.le
  have hDq : retainedTripleSetLayerNorm Z (fun _ ↦ 1) (D (P X)) ≤
      2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * u[P X] ^ 2 := by
    obtain ⟨h₁, h₂, -⟩ := hval X hX.le
    rwa [h₁] at h₂
  have hDX : retainedTripleSetLayerNorm Z (fun _ ↦ 1) (D (P X)) ≤ u[P X] := by
    refine hDq.trans ?_
    have h₃ : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * u[P X] ≤ 1 :=
      (mul_le_mul_of_nonneg_left hX.le (by positivity)).trans hsmall
    calc _ = 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * u[P X] * u[P X] := by ring
      _ ≤ 1 * u[P X] := mul_le_mul_of_nonneg_right h₃ hu
      _ = _ := one_mul _
  have hsize : (T.L : ℝ) * ((1 + B * √N) * u[P X]) ≤ ε / 2 := by
    have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
    have h := (hX.trans (hrad.trans_le (min_le_left _ _))).le
    rw [le_div_iff₀ (by positivity)] at h
    change u[P X] * _ ≤ ε at h
    linarith
  have hRM : 4 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    linarith [E.twelve_mul_L_le, Nat.cast_nonneg (α := ℝ) T.L]
  have hmain := retainedTripleSet_linearising_transposes_le hε hCQ hCK hB₀ hθ₀.le hK hRM hrow hop
    hHt hDan hDeq hDX hsize hinv η
  -- Near `X` the map and its cubic part are those of `D` after the projection.
  have hnear : ∀ᶠ Y in 𝓝 X, E.linearise Yc σ s Φ Y = D (P Y) := by
    have hcont : Continuous fun Y : Fine ↦ u[P Y] := by
      simp_rw [← retainedLinearisingFineScale_norm]
      exact ((retainedLinearisingFineScale T).continuous.comp P.continuous).norm
    exact (hcont.continuousAt.eventually_lt_const hX).mono fun Y hY ↦ (hval Y hY.le).1
  have hcomp {F : Fine → retainedTripleSetRows (S := T) Z → Mat}
      {F' : Fine → retainedTripleSetRows (S := T) Z → Mat} (hF : AnalyticAt ℂ F (P X))
      (hF' : F' =ᶠ[𝓝 X] F ∘ P) {c : ℝ}
      (h : p[retainedTripleSetConstraintTranspose Z (fderiv ℂ F (P X)).toLinearMap η] ≤ c) :
      p[retainedTripleSetConstraintTranspose Z (fderiv ℂ F' X).toLinearMap η] ≤ √N * c := by
    have hd : fderiv ℂ F' X = (fderiv ℂ F (P X)).comp P := by
      rw [hF'.fderiv_eq, fderiv_comp X hF.differentiableAt P.differentiableAt, P.fderiv]
    rw [hd, constraintTranspose_comp_lieProjection]
    exact (retainedTripleCompression_value_bound hG Set.univ _ (fun _ ↦ zero_le_one) _ _).trans
      (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  refine ⟨(hcomp hDan hnear hmain.1).trans_eq
      (by change √N * (_ * u[P X] * _) = _ * u[P X] * _; ring),
    (hcomp (F := fun Y ↦ D Y - retainedTripleSetQuadratic Z Φ.U Y Y) ?_ ?_
      (hmain.2 _ (by positivity) hDq)).trans_eq
        (by change √N * (_ * u[P X] ^ 2 * _) = _ * u[P X] ^ 2 * _; ring)⟩
  · exact hDan.sub (((retainedTripleSetQuadraticL Z Φ.U).analyticAt_bilinear _).comp_of_eq
      (analyticAt_id.prod analyticAt_id) rfl)
  · filter_upwards [hnear] with Y hY
    rw [hY]
    rfl

/-- **The two transposes of the value entry of the gradient, by the data `HᵀW`** (Core
`eq:linearising-transposes`, `lem:potential-gradients`; Supplement `prop:two-run-gradients`): at a
form `X` whose projection to `𝔤ᶜ` has norm `u < a₃`, the transposes of `H 𝔇(X)` and of `H 𝔇₃(X)` at
`W`, with `𝔇₃` the derivative of `𝖣 - 𝖰(P·, P·)`, are bounded in the norm of order `-3` by the norm
of order `-3` of `HᵀW`, with the factors `u` and `u²`.  For `W` in divergence form, `HᵀW` is small
although `W` is not (Core `eq:minimiser-transpose`).  Assumed here: the
bounds of the rows of `𝖢` and its values in `𝔤ᶜ` on the ball `L‖A‖ ≤ ε`, the bounds of the operators
with parameters (expected from Core `prop:parameter-field`), the two conditions on `a₃`, and the
further smallness `hinv` of `u`, under which the transposed linearising equation is inverted. -/
theorem landauValue_liftTranspose_fderiv_linearise_le_layer {ε C₂ C₃ C_Q C_K β B θ : ℝ}
    (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hB : 1 ≤ B)
    (hθ : E.θ ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine}
    (hX : u[(retainedLieProjection (S := T) hG X).val] < E.a₃)
    (hinv : liftTransposeConst N T.L B (E.θ / 2) *
      (remainderTransposeConst N T.L B C_K * u[(retainedLieProjection (S := T) hG X).val]) ≤ 1 / 2)
    (W : Fine) :
    p[E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) X) W] ≤
        √N * (2 * remainderTransposeConst N T.L B C_K) *
          u[(retainedLieProjection (S := T) hG X).val] *
          retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) ∧
      p[E.liftTranspose Yc σ s Φ (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
          retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
            (retainedLieProjection (S := T) hG Y).val (retainedLieProjection (S := T) hG Y).val)
            X) W] ≤
        √N * (cubicTransposeConst N T.L B C_Q C_K ε (liftTransposeConst N T.L B (E.θ / 2))
            (2 * ((C₂ + 1) * (T.L : ℝ) ^ 2))) *
          u[(retainedLieProjection (S := T) hG X).val] ^ 2 *
          retainedTripleSetLayerOrderThreeNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
            (retainedTripleSetLiftTranspose hG _ (E.operators Yc σ s Φ) W) := by
  simp only [liftTranspose_eq]
  exact landauValue_constraintTranspose_fderiv_linearise_le hε hC₂ hC₃ hCQ hCK hB hθ hrow hop hlie
    hrad hsmall hX hinv _

/-- **The two transposes of the value entry of the gradient** (Core `eq:linearising-transposes`,
`lem:potential-gradients`; Supplement `prop:two-run-gradients`): at a form `X` whose projection to
`𝔤ᶜ` has norm `u < a₃`, the transposes of `H 𝔇(X)` and of `H 𝔇₃(X)`, with `𝔇₃` the derivative of
`𝖣 - 𝖰(P·, P·)`, are bounded in the norm of order `-3`, with the factors `u` and `u²`.  The form
`W` enters only through the bonds of `Z(σ)` (`liftTranspose_congr`).  Assumed here: the bounds of
the rows of `𝖢` and its values in `𝔤ᶜ` on the ball `L‖A‖ ≤ ε`, the bounds of the operators with
parameters (expected from Core `prop:parameter-field`), the two conditions on `a₃`, and the further
smallness `hinv` of `u`, under which the transposed linearising equation is inverted. -/
theorem landauValue_liftTranspose_fderiv_linearise_le {ε C₂ C₃ C_Q C_K β B θ : ℝ} (hε : 0 < ε)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hB : 1 ≤ B)
    (hθ : E.θ ≤ θ)
    (hrow : ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds (S := T) Φ.U b.val ε C₂ C₃ C_Q C_K)
    (hop : RetainedTripleSetOperatorBounds hG (ZSigma E.hD m n Yc σ) Φ.U
      (E.operators Yc σ s Φ) β B θ)
    (hlie : ∀ A : Fine, A ∈ lieForms hG → (T.L : ℝ) * u[A] ≤ ε →
      ∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC)
    (hrad : E.a₃ < retainedLinearisingRadius T.L ε ((C₂ + 1) * (T.L : ℝ) ^ 2)
      ((C₃ + 1) * (T.L : ℝ) ^ 2) (B * Real.sqrt N))
    (hsmall : 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) * E.a₃ ≤ 1) {X : Fine}
    (hX : u[(retainedLieProjection (S := T) hG X).val] < E.a₃)
    (hinv : liftTransposeConst N T.L B (E.θ / 2) *
      (remainderTransposeConst N T.L B C_K * u[(retainedLieProjection (S := T) hG X).val]) ≤ 1 / 2)
    (W : Fine) :
    p[E.liftTranspose Yc σ s Φ (fderiv ℂ (E.linearise Yc σ s Φ) X) W] ≤
        √N * (2 * remainderTransposeConst N T.L B C_K * liftTransposeConst N T.L B (E.θ / 2)) *
          u[(retainedLieProjection (S := T) hG X).val] * p[W] ∧
      p[E.liftTranspose Yc σ s Φ (fderiv ℂ (fun Y ↦ E.linearise Yc σ s Φ Y -
          retainedTripleSetQuadratic (S := T) (ZSigma E.hD m n Yc σ) Φ.U
            (retainedLieProjection (S := T) hG Y).val (retainedLieProjection (S := T) hG Y).val)
            X) W] ≤
        √N * (cubicTransposeConst N T.L B C_Q C_K ε (liftTransposeConst N T.L B (E.θ / 2))
            (2 * ((C₂ + 1) * (T.L : ℝ) ^ 2)) * liftTransposeConst N T.L B (E.θ / 2)) *
          u[(retainedLieProjection (S := T) hG X).val] ^ 2 * p[W] := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hu : 0 ≤ u[(retainedLieProjection (S := T) hG X).val] :=
    retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) _
  have hHt := retainedTripleSetLiftTranspose_le hB₀ (half_pos E.hθ) (by linarith [E.hθ]) E.hr hop W
  have hR := remainderTransposeConst_nonneg N T.L hB₀ hCK
  have hR₃ := cubicTransposeConst_nonneg N T.L hB₀ hCQ hCK hε.le
    (liftTransposeConst_nonneg N T.L (E.θ / 2) hB₀)
    (show 0 ≤ 2 * ((C₂ + 1) * (T.L : ℝ) ^ 2) by positivity)
  have h := landauValue_liftTranspose_fderiv_linearise_le_layer hε hC₂ hC₃ hCQ hCK hB hθ hrow hop
    hlie hrad hsmall hX hinv W
  have hmul (c K u p : ℝ) : √N * c * u * (K * p) = √N * (c * K) * u * p := by ring
  exact ⟨h.1.trans ((mul_le_mul_of_nonneg_left hHt (by positivity)).trans_eq (hmul _ _ _ _)),
    h.2.trans ((mul_le_mul_of_nonneg_left hHt (by positivity)).trans_eq (hmul _ _ _ _))⟩

end CoreLean.WilsonLoop.ParameterFamilies
