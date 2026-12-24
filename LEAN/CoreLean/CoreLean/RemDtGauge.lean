module

public import CoreLean.RetainedUnitBondFixed
public import CoreLean.UnitLatticeIVUnit

@[expose] public section

/-!
# The covariance of `D̃`

`lem:unit-maps`(iii), (iv): if `w` is a complex gauge transformation such that `V^w` is also of the form of the
hypothesis (`BondHyp` at `V` and at `V^w`), then `ι = δ_c(Lq_c)⁻¹` is covariant (`iotaC_gauge`, from `qinv_gauge`
and `AdF_deltaB`), so `Ad_{w(c₋)}D̃(B)(c)` solves the equation `z = C̃(B^w − ιz)(c)` at `V^w` (`Ct_gauge`); if
`‖B^w‖_c ≤ a₇` and `‖Ad_{w(c₋)}D̃(B)(c)‖ ≤ a₇`, it is the unique solution there (`fixed_exists`), so
`D̃_{V^w}(B^w)(c) = Ad_{w(c₋)}D̃_V(B)(c)` (`Dt_gauge`).
* `iotaC_gauge`, `Dt_gauge`, `Dt_gauge_G`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- **`ι = δ_c(Lq_c)⁻¹` is covariant**: `ι_{V^w}(Ad_{w(c₋)}z) = (ι_V z)^w`. -/
lemma iotaC_gauge (hn : 4 * h + 2 ≤ n) (V : Config N n) (w : Site n → GLN) (y : Site n) (μ : Fin 4) (z : Mat) :
    iotaC (V.gauge w) y μ h (Ad (w y) z) = AdF w (iotaC V y μ h z) := by
  simp only [iotaC, ContinuousLinearMap.comp_apply]
  rw [qinv_gauge hn, AdF_deltaB]

/-- **`D̃` is covariant**: `D̃_{V^w}(B^w)(c) = Ad_{w(c₋)}D̃_V(B)(c)` where `V` and `V^w` are of the form of the
hypothesis, `‖B‖_c, ‖B^w‖_c ≤ a₇` and `‖Ad_{w(c₋)}D̃_V(B)(c)‖ ≤ a₇`. -/
theorem Dt_gauge [NeZero N] {G : GaugeGroup N} {rM : ℝ} (hrM : 0 < rM) {y : Site n} {μ : Fin 4} {V : Config N n}
    {w u₁ u₂ : Site n → GLN} {A₁ A₂ : Form1 N n} (H₁ : BondHyp G h rM y μ V u₁ A₁)
    (H₂ : BondHyp G h rM y μ (V.gauge w) u₂ A₂) (B : Form1 N n) (hB : normC y h μ B ≤ a7 h rM)
    (hBw : normC y h μ (AdF w B) ≤ a7 h rM) (hz : ‖Ad (w y) (Dt V y μ h (a7 h rM) B)‖ ≤ a7 h rM) :
    Dt (V.gauge w) y μ h (a7 h rM) (AdF w B) = Ad (w y) (Dt V y μ h (a7 h rM) B) := by
  obtain ⟨-, hfix⟩ := Dt_spec H₁ hrM B hB
  obtain ⟨hD₂, hfix₂⟩ := Dt_spec H₂ hrM (AdF w B) hBw
  -- `Ad_{w(c₋)}D̃_V(B)(c)` solves the equation at `V^w`
  have hsol : Ct (V.gauge w) (AdF w B - iotaC (V.gauge w) y μ h (Ad (w y) (Dt V y μ h (a7 h rM) B))) y μ h =
      Ad (w y) (Dt V y μ h (a7 h rM) B) := by
    rw [iotaC_gauge H₁.hn, ← AdF_sub, Ct_gauge H₁.hn, hfix]
  exact (fixed_exists H₂ hrM (AdF w B) hBw).1.unique ⟨hD₂, hfix₂⟩ ⟨hz, hsol⟩

/-- **`D̃` is covariant under a gauge transformation with values in `G`**, where `V` and `V^w` satisfy the hypothesis
and `‖B‖_c ≤ a₇`: the norms are unchanged (`normC_AdF`, `Ad` isometric on `G`). -/
theorem Dt_gauge_G [NeZero N] {G : GaugeGroup N} {rM : ℝ} (hrM : 0 < rM) {y : Site n} {μ : Fin 4}
    {V : Config N n} {w u₁ u₂ : Site n → GLN} {A₁ A₂ : Form1 N n} (hw : ∀ z, w z ∈ G.carrier)
    (H₁ : BondHyp G h rM y μ V u₁ A₁) (H₂ : BondHyp G h rM y μ (V.gauge w) u₂ A₂) (B : Form1 N n)
    (hB : normC y h μ B ≤ a7 h rM) :
    Dt (V.gauge w) y μ h (a7 h rM) (AdF w B) = Ad (w y) (Dt V y μ h (a7 h rM) B) := by
  refine Dt_gauge hrM H₁ H₂ B hB (by rw [normC_AdF (fun z _ => hw z)]; exact hB) ?_
  rw [GaugeGroup.opNorm_Ad (hw y)]
  exact (Dt_spec H₁ hrM B hB).1

end RetainedUnit
end CoreLean
