module

public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# Products of exponentials on `𝔤` — `lem:product` read on the Euclidean space `𝔤`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:product`) defines
`Ψ(X, Y) = (1/i) log(e^{iX} e^{iY})` for small `X, Y ∈ 𝔤^c`; upstream's `CoreLean.psi` is this
function on all the matrices, with the logarithm series `CoreLean.LogM` (`CoreLean.psi_eq_Log`),
and `CoreLean.psi_lipschitz` is `eq:product-lipschitz` (with `C_Ψ = 256` for the norms `≤ 1/32`).
This file reads `Ψ` on the Euclidean space `𝔤 = LieSpace hG`: for `X, Y ∈ 𝔤` with
`‖X‖ + ‖Y‖ < 1/10` the matrix `Ψ(X, Y)` lies in `𝔤` (the Lie-algebraic BCH theorem for the real
Lie algebra `i𝔤`), and `e^{iΨ(X, Y)} = e^{iX} e^{iY}`.

## Main definitions

* `CoreLean.GaugeGroup.lieI hG`: the real Lie algebra `i𝔤 = {iA | A ∈ 𝔤}` of anti-Hermitian
  matrices.
* `CoreLean.GaugeGroup.LieSpace.psi hG X Y`: `Ψ(X, Y)` as an element of `𝔤`, the projection onto
  `𝔤` of `CoreLean.psi X Y` (which changes nothing for `‖X‖ + ‖Y‖ < 1/10`).

## Main statements

* `CoreLean.GaugeGroup.psi_mem_lie`: `Ψ(X, Y) ∈ 𝔤` for `X, Y ∈ 𝔤`, `‖X‖ + ‖Y‖ < 1/10`.
* `CoreLean.GaugeGroup.LieSpace.val_psi`, `LieSpace.expChart_psi`: `Ψ(X, Y)` is `CoreLean.psi`
  there, and `e^{iΨ(X, Y)} = e^{iX} e^{iY}`.
* `CoreLean.GaugeGroup.LieSpace.psi_zero_right`, `LieSpace.psi_zero_left`: `Ψ(X, 0) = X`,
  `Ψ(0, Y) = Y`.
* `CoreLean.GaugeGroup.LieSpace.norm_val_psi_sub_le`: `‖Ψ(X, Y) - X‖ ≤ (1 + 256‖X‖)‖Y‖`
  (`eq:product-lipschitz`).
* `CoreLean.GaugeGroup.LieSpace.measurable_psi`: `Ψ` is a Borel function on `𝔤 × 𝔤`.

## Implementation notes

The norms are operator norms of the matrices `val X`, as in `lem:product`.  Upstream's
`CoreLean.psi_mem` gives `Ψ(X, Y) ∈ 𝔤^c`; the stronger `Ψ(X, Y) ∈ 𝔤` for `X, Y ∈ 𝔤` is the BCH
theorem for the closed real Lie algebra `i𝔤` (`BakerCampbellHausdorff.bch_mem_of_isScalarTower`),
which needs only `G.LieInput`.  Upstream proves it on the larger ball `‖X‖ + ‖Y‖ < log 2` for a
closed group (`CoreLean.RetainedUnit.psi_mem_lie_ball`, by the identity theorem from
`CoreLean.GroupMean.psi_mem_lie`), and reads `Ψ` on `𝔤` as `CoreLean.RetainedUnit.psiL`, the
projection along a non-canonical complement of `𝔤`, with its derivative
(`RetainedUnit.hasFDerivAt_psiL2`, `RetainedUnit.dPsi2`) and the inverse
`Ψ(-X, Ψ(X, Y)) = Y` (`RetainedUnit.psi_neg_psi`).  `LieSpace.psi` uses the orthogonal projection
of `LieSpace.proj`; the two agree on the ball `‖X‖ + ‖Y‖ < log 2` of a closed group
(`LieSpace.equivLieSub_psi`, `GaugeGroup/LieProductRetained.lean`), through which the
derivative and the inverse of upstream apply to `LieSpace.psi`.

## References

* Core, `lem:logarithm`, `lem:product`, `eq:product-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace GaugeGroup

variable {G : GaugeGroup N}

variable (hG : G.LieInput) in
/-- **The real Lie algebra `i𝔤`**: the matrices `iA`, `A ∈ 𝔤`, a real subspace of `M_N(ℂ)` closed
under the commutator (`lieI_commutator_mem`). -/
def lieI : Submodule ℝ Mat :=
  (G.lieSubmodule hG).map ((Complex.I • LinearMap.id : Mat →ₗ[ℂ] Mat).restrictScalars ℝ)

theorem mem_lieI {hG : G.LieInput} {Z : Mat} : Z ∈ lieI hG ↔ ∃ A ∈ G.lie, Complex.I • A = Z := by
  simp [lieI]

/-- `i𝔤` is closed under the commutator: `[iA, iB] = i (i[A, B])`, and `i[A, B] ∈ 𝔤`. -/
theorem lieI_commutator_mem (hG : G.LieInput) {Z W : Mat} (hZ : Z ∈ lieI hG) (hW : W ∈ lieI hG) :
    Z * W - W * Z ∈ lieI hG := by
  obtain ⟨A, hA, rfl⟩ := mem_lieI.1 hZ
  obtain ⟨B, hB, rfl⟩ := mem_lieI.1 hW
  refine mem_lieI.2 ⟨Complex.I • (A * B - B * A), hG.bracket_mem _ hA _ hB, ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]

/-- **`Ψ(X, Y) ∈ 𝔤` for small `X, Y ∈ 𝔤`** (Core, `lem:product`): the Lie-algebraic BCH theorem
for the closed real Lie algebra `i𝔤`, since `Ψ(X, Y) = -i bch(iX, iY)`.  Compare upstream's
`CoreLean.psi_mem` (`Ψ(X, Y) ∈ 𝔤^c` for `X, Y ∈ 𝔤^c`), `CoreLean.GroupMean.psi_mem_lie` (for
`‖X‖, ‖Y‖` below a constant of a closed group, through the chart of the group) and
`CoreLean.RetainedUnit.psi_mem_lie_ball` (on `‖X‖ + ‖Y‖ < log 2`, for a closed group); this one
needs only `G.LieInput`. -/
theorem psi_mem_lie (hG : G.LieInput) {X Y : Mat} (hX : X ∈ G.lie) (hY : Y ∈ G.lie)
    (h : ‖X‖ + ‖Y‖ < 1 / 10) : psi X Y ∈ G.lie := by
  have hcl : IsClosed (lieI hG : Set Mat) := Submodule.isClosed_of_finiteDimensional _
  have hb := BakerCampbellHausdorff.bch_mem_of_isScalarTower (𝕂 := ℂ) hcl
    (fun _ hx _ hy ↦ lieI_commutator_mem hG hx hy) (mem_lieI.2 ⟨X, hX, rfl⟩)
    (mem_lieI.2 ⟨Y, hY, rfl⟩) (by rwa [CoreLean.norm_I_smul, CoreLean.norm_I_smul])
  obtain ⟨C, hC, hCb⟩ := mem_lieI.1 hb
  rw [psi, ← hCb, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  exact hC

namespace LieSpace

variable (hG : G.LieInput)

/-- **The function `Ψ` of `lem:product` on `𝔤`**: `Ψ(X, Y) = (1/i) log(e^{iX} e^{iY})`
(`CoreLean.psi`, with the logarithm series), projected onto `𝔤`.  For `‖X‖ + ‖Y‖ < 1/10`
(operator norms) the projection changes nothing (`val_psi`); elsewhere the value is junk. -/
def psi (X Y : LieSpace hG) : LieSpace hG :=
  proj hG (CoreLean.psi (val X) (val Y))

variable {hG}

/-- `Ψ(X, Y)` is upstream's `CoreLean.psi (val X) (val Y)` for `‖X‖ + ‖Y‖ < 1/10`. -/
theorem val_psi {X Y : LieSpace hG} (h : ‖val X‖ + ‖val Y‖ < 1 / 10) :
    val (psi hG X Y) = CoreLean.psi (val X) (val Y) := by
  rw [psi, proj_eq_mk (psi_mem_lie hG (val_mem X) (val_mem Y) h), val_mk]

/-- **`e^{iΨ(X, Y)} = e^{iX} e^{iY}`** for `‖X‖ + ‖Y‖ < 1/10` (Core, `lem:product`). -/
theorem expChart_psi {X Y : LieSpace hG} (h : ‖val X‖ + ‖val Y‖ < 1 / 10) :
    expChart (psi hG X Y) = expChart X * expChart Y := by
  have hlog : ‖val X‖ + ‖val Y‖ < Real.log 2 := h.trans (by
    have := log_two_gt_eighth; linarith)
  refine Subtype.ext (Units.ext ?_)
  simp only [coe_expChart, Subgroup.coe_mul, Units.val_mul, expU_val, val_psi h]
  exact exp_I_psi hlog

/-- `Ψ(X, 0) = X` for `‖X‖ < 1/4`. -/
theorem psi_zero_right {X : LieSpace hG} (hX : ‖val X‖ < 1 / 4) : psi hG X 0 = X := by
  rw [psi, map_zero, CoreLean.psi_zero_right hX, proj_val]

/-- `Ψ(0, Y) = Y` for `‖Y‖ < 1/4`. -/
theorem psi_zero_left {Y : LieSpace hG} (hY : ‖val Y‖ < 1 / 4) : psi hG 0 Y = Y := by
  rw [psi, map_zero, CoreLean.psi_zero_left hY, proj_val]

/-- **`‖Ψ(X, Y) - X‖ ≤ (1 + 256‖X‖)‖Y‖`** for `‖X‖, ‖Y‖ ≤ 1/32` (`eq:product-lipschitz` between
`(X, 0)` and `(X, Y)`, with upstream's `C_Ψ = 256`). -/
theorem norm_val_psi_sub_le {X Y : LieSpace hG} (hX : ‖val X‖ ≤ 1 / 32)
    (hY : ‖val Y‖ ≤ 1 / 32) : ‖val (psi hG X Y) - val X‖ ≤ (1 + 256 * ‖val X‖) * ‖val Y‖ := by
  have h := psi_lipschitz (Y := 0) hX (by simp) hX hY
  rw [CoreLean.psi_zero_right (by linarith), sub_self, sub_zero, sub_zero, norm_zero, mul_zero,
    zero_add] at h
  rw [val_psi (by linarith)]
  calc ‖CoreLean.psi (val X) (val Y) - val X‖
      ≤ ‖CoreLean.psi (val X) (val Y) - val X - val Y‖ + ‖val Y‖ := by
        simpa using norm_add_le (CoreLean.psi (val X) (val Y) - val X - val Y) (val Y)
    _ ≤ (1 + 256 * ‖val X‖) * ‖val Y‖ := by nlinarith

variable (hG) in
/-- **`Ψ` is a Borel function on `𝔤 × 𝔤`**: the logarithm series is (`measurable_LogM`), and the
rest is continuous. -/
theorem measurable_psi : Measurable fun p : LieSpace hG × LieSpace hG ↦ psi hG p.1 p.2 := by
  have hexp : Continuous fun Z : Mat ↦ ((expU (Complex.I • Z) : GLN) : Mat) :=
    Units.continuous_val.comp (continuous_expU.comp (continuous_const_smul _))
  have h : Measurable fun p : LieSpace hG × LieSpace hG ↦ CoreLean.psi (val p.1) (val p.2) := by
    simp only [psi_eq_Log, ← expU_val]
    exact (measurable_LogM.comp ((hexp.comp (continuous_val.comp continuous_fst)).mul
      (hexp.comp (continuous_val.comp continuous_snd))).measurable).const_smul
      (Complex.I⁻¹ : ℂ)
  exact (projL hG).continuous.measurable.comp h

end LieSpace

end GaugeGroup

end CoreLean
