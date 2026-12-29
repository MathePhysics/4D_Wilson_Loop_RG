module

public import CoreLean.NearCancellationR
public import CoreLean.RetainedHaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct
public import CoreLean.WilsonLoop.GaugeGroup.PsiDeriv

/-!
# Variations of a product in exponential coordinates

Near a point `B` of `𝔤` a field of a gauge theory can be varied by `e^{itA} e^{iB}`, `A ∈ 𝔤`, or in
the exponential coordinates by `e^{i(B + tX)}`, `X ∈ 𝔤`. To first order the two families are the
same: the first is `e^{iΨ(tA, B)}` with the product `Ψ` of `lem:product` (Core), and every `X ∈ 𝔤`
is the derivative of `t ↦ Ψ(tA, B)` at `0` for some `A ∈ 𝔤`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.differentiableAt_uncurry_psi`: `Ψ` on `𝔤` is differentiable on
  `‖X‖ + ‖Y‖ < log 2`.
* `CoreLean.GaugeGroup.LieSpace.differentiableAt_psi_smul_left`: `t ↦ Ψ(tA, B)` is differentiable
  at `0`.
* `CoreLean.GaugeGroup.LieSpace.exists_hasDerivAt_psi_smul_left`: every `X ∈ 𝔤` is its derivative
  for some `A ∈ 𝔤`.

## References

* Core, `lem:product`; `prop:free-data`(i), for the critical points of a function on the fields.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **`Ψ` on `𝔤` is differentiable** on `‖X‖ + ‖Y‖ < log 2` (Core, `lem:product`). -/
theorem differentiableAt_uncurry_psi {q : LieSpace hG × LieSpace hG}
    (hq : ‖val q.1‖ + ‖val q.2‖ < Real.log 2) :
    DifferentiableAt ℝ (Function.uncurry (psi hG)) q := by
  let f : LieSpace hG × LieSpace hG →L[ℝ] Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
    valL.prodMap valL
  have h : DifferentiableAt ℝ (Function.uncurry CoreLean.psi) (f q) :=
    CoreLean.differentiableAt_uncurry_psi hq
  exact (projL hG).differentiableAt.comp q (h.comp q f.differentiableAt)

/-- The function `t ↦ Ψ(tA, B)` is differentiable at `0`, for `‖B‖ < log 2`. -/
theorem differentiableAt_psi_smul_left (A : LieSpace hG) {B : LieSpace hG}
    (hB : ‖val B‖ < Real.log 2) : DifferentiableAt ℝ (fun t : ℝ ↦ psi hG (t • A) B) 0 :=
  (differentiableAt_uncurry_psi (q := ((0 : ℝ) • A, B)) (by simpa using hB)).comp (0 : ℝ)
    (f := fun t : ℝ ↦ (t • A, B)) (by fun_prop)

/-- `Ψ(Ψ(X, -B), B) = X` for `‖X‖, ‖B‖ < 1/20`, if `‖Ψ(X, -B)‖ < 1/20` (Core, `lem:product`). -/
private theorem psi_psi_neg_left {X B : LieSpace hG} (hX : ‖val X‖ < 1 / 20)
    (hB : ‖val B‖ < 1 / 20) : psi hG (psi hG X (-B)) B = X := by
  have hn : ‖val (-B)‖ < 1 / 20 := by rwa [map_neg, norm_neg]
  have hlog : (1 : ℝ) / 10 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := RetainedUnit.psi_psi_neg (Z := val X) (W := val (-B)) (by linarith)
  rw [← val_psi (by linarith), map_neg, neg_neg] at h
  rw [psi, h, proj_val]

/-- **Every direction is that of a left variation** (Core, `lem:product`): for `‖B‖ < 1/20` and
every `X ∈ 𝔤` there is `A ∈ 𝔤` such that `t ↦ Ψ(tA, B)` has the derivative `X` at `0`; it is the
derivative of `t ↦ Ψ(B + tX, -B)`. -/
theorem exists_hasDerivAt_psi_smul_left {B : LieSpace hG} (hB : ‖val B‖ < 1 / 20)
    (X : LieSpace hG) : ∃ A : LieSpace hG, HasDerivAt (fun t : ℝ ↦ psi hG (t • A) B) X 0 := by
  have hlog : (1 : ℝ) / 10 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let c : LieSpace hG → LieSpace hG := fun Z ↦ psi hG Z (-B)
  have hc₀ : c B = 0 := by
    change psi hG B (-B) = 0
    rw [psi, map_neg, NearCancellationR.psi_neg_self, map_zero]
  have hc : HasFDerivAt c (fderiv ℝ c B) B :=
    ((differentiableAt_uncurry_psi (q := (B, -B)) (by
      simp only [map_neg, norm_neg]; linarith)).comp B
        (f := fun Z ↦ (Z, -B)) (by fun_prop)).hasFDerivAt
  let L := fderiv ℝ (fun Z ↦ psi hG Z B) 0
  have hL : HasFDerivAt (fun Z ↦ psi hG Z B) L 0 :=
    ((differentiableAt_uncurry_psi (q := (0, B)) (by
      simp only [map_zero, norm_zero]; linarith)).comp (0 : LieSpace hG)
        (f := fun Z ↦ (Z, B)) (by fun_prop)).hasFDerivAt
  -- `Ψ(·, -B)` is a right inverse of `Ψ(·, B)` near `B`
  have hback : (fun Z ↦ psi hG (c Z) B) =ᶠ[𝓝 B] id := by
    have : ContinuousAt (fun Z : LieSpace hG ↦ ‖val Z‖) B := continuous_val.norm.continuousAt
    filter_upwards [this.eventually_lt continuousAt_const hB] with Z hZ
    exact psi_psi_neg_left hZ hB
  have hid : L.comp (fderiv ℝ c B) = .id ℝ _ :=
    ((hc₀.symm ▸ hL).comp B hc).unique ((hasFDerivAt_id B).congr_of_eventuallyEq hback)
  refine ⟨fderiv ℝ c B X, ?_⟩
  have hs : HasDerivAt (fun t : ℝ ↦ t • fderiv ℝ c B X) (fderiv ℝ c B X) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ c B X)
  have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [zero_smul]; exact hL) hs
  exact h.congr_deriv (congrArg (· X) hid)

end GaugeGroup.LieSpace

end CoreLean
