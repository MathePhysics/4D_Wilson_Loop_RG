module

public import CoreLean.RemGauge
public import CoreLean.RelativeAverageCov

@[expose] public section

/-! # The invariance of the gauge-fixing terms

`lem:remainder-local`(ii), invariance: "the quotients of the transports are conjugated (`lem:unit-maps`(iv))" and `a` is
invariant under conjugation. For a gauge transformation `u` with `‖Ad_{u(y)}‖ ≤ K` (the core's `K = 16`):
* the mean of the exponents is covariant where the exponents are at most `ρ` with `ρ ≤ 1/512` and `Kρ ≤ 1/512`, so that
  both the exponents and their conjugates lie in the ball of uniqueness of the mean (`meanV_Ad'`, `mean_conj'`), and the
  transports are covariant there (`trans_gauge'`); this is `meanV_Ad` with `‖Ad_u‖ ≤ K` in the place of `‖Ad_u‖ ≤ 2`;
* `a(uWu⁻¹) = a(W)` (`aTerm_conj`, the normalised trace of `reW` being invariant);
* hence `G_y(V^u, Ad_uB) = G_y(V, B)` (`gaugeTerm_gauge`).
* `meanV_Ad'`, `mean_conj'`, `trans_gauge'`, `aTerm_conj`, `gaugeTerm_gauge`. -/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports GroupMean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The mean is covariant** under `Ad_u` with `‖Ad_u‖ ≤ K`, for exponents at most `ρ`, `ρ ≤ 1/512`, `Kρ ≤ 1/512`. -/
theorem meanV_Ad' {k : ℕ} (hk : 0 < k) (u : GLN) {K ρ : ℝ} (hK : 0 ≤ K) (hu : ∀ X : Mat, ‖Ad u X‖ ≤ K * ‖X‖)
    {Y : Fin k → Mat} (hY : ∀ i, ‖Y i‖ ≤ ρ) (hρ : ρ ≤ 1 / 512) (hKρ : K * ρ ≤ 1 / 512) :
    meanV (fun i => Ad u (Y i)) = Ad u (meanV Y) := by
  have hY512 : ∀ i, ‖Y i‖ ≤ 1 / 512 := fun i => (hY i).trans hρ
  symm
  refine meanV_unique hk (fun i => ((hu _).trans (mul_le_mul_of_nonneg_left (hY i) hK)).trans hKρ) ?_
    (solves_Ad u Y (meanV Y) (meanV_spec hk hY512).2)
  have hm := norm_meanV_le hk hY512 ρ hY
  calc ‖Ad u (meanV Y)‖ ≤ K * ‖meanV Y‖ := hu _
    _ ≤ K * (2 * ρ) := mul_le_mul_of_nonneg_left hm hK
    _ ≤ 1 / 256 := by linarith only [hKρ]

/-- **The covariance of the mean**, with `‖Ad_u‖ ≤ K`. -/
theorem mean_conj' {k : ℕ} (hk : 0 < k) (u v : GLN) {K ρ : ℝ} (hK : 0 ≤ K) (hu : ∀ X : Mat, ‖Ad u X‖ ≤ K * ‖X‖)
    {Y : Fin k → Mat} (hY : ∀ i, ‖Y i‖ ≤ ρ) (hρ : ρ ≤ 1 / 512) (hKρ : K * ρ ≤ 1 / 512) (W : GLN) :
    mean (fun i => Ad u (Y i)) (u * W * v) = u * mean Y W * v := by
  simp only [mean, meanV_Ad' hk u hK hu hY hρ hKρ, ← Ad_smul, expU_Ad]
  group

variable {n : ℕ} [NeZero n]

/-- **The covariance of the transports**, with `‖Ad_{u(y)}‖ ≤ K`. -/
theorem trans_gauge' (V : Config N n) (u : Site n → GLN) (y : Site n) (h : ℕ) (x : Pts h) {K ρ : ℝ} (hK : 0 ≤ K)
    (hu : ∀ X : Mat, ‖Ad (u y) X‖ ≤ K * ‖X‖) (hY : ∀ i, ‖expsG V y h x i‖ ≤ ρ) (hρ : ρ ≤ 1 / 512)
    (hKρ : K * ρ ≤ 1 / 512) :
    trans (V.gauge u) y h x = u y * trans V y h x * (u (ofs y (offP h x)))⁻¹ := by
  rw [trans, expsG_gauge, holG_gauge, mean_conj' (card_ords_pos _) _ _ hK hu hY hρ hKρ, trans]

omit [NeZero n] in
/-- **`a` is invariant under conjugation**: `a(uWu⁻¹) = a(W)`. -/
theorem aTerm_conj (u W : GLN) : aTerm (u * W * u⁻¹) = aTerm W := by
  rw [aTerm, aTerm, reW_conj, ntr, trace_conj, ← ntr]

/-- **`G_y` is invariant**: `G_y(V^w, Ad_wB) = G_y(V, B)` where `‖Ad_{w(y)}‖ ≤ K` and the exponents of the transports
from `y` at `V` and at `e^{iB}V` are at most `ρ`, `ρ ≤ 1/512`, `Kρ ≤ 1/512`. -/
theorem gaugeTerm_gauge (V : Config N n) (w : Site n → GLN) (B : Fin 4 → Site n → Mat) (y : Site n) (h : ℕ)
    {K ρ : ℝ} (hK : 0 ≤ K) (hu : ∀ X : Mat, ‖Ad (w y) X‖ ≤ K * ‖X‖) (hY : ∀ x i, ‖expsG V y h x i‖ ≤ ρ)
    (hYB : ∀ x i, ‖expsG (moveC V B) y h x i‖ ≤ ρ) (hρ : ρ ≤ 1 / 512) (hKρ : K * ρ ≤ 1 / 512) :
    gaugeTerm (V.gauge w) (AdF w B) y h = gaugeTerm V B y h := by
  unfold gaugeTerm
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [moveC_gauge, trans_gauge' _ _ _ _ _ hK hu (hYB x) hρ hKρ, trans_gauge' _ _ _ _ _ hK hu (hY x) hρ hKρ]
    have e : w y * trans (moveC V B) y h x * (w (ofs y (offP h x)))⁻¹ *
        (w y * trans V y h x * (w (ofs y (offP h x)))⁻¹)⁻¹ =
        w y * (trans (moveC V B) y h x * (trans V y h x)⁻¹) * (w y)⁻¹ := by group
    rw [e, aTerm_conj]
  · rfl

end RelativeAverage
end CoreLean
