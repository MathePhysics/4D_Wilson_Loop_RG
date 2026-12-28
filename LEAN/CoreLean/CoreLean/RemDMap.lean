module

public import CoreLean.RetainedFluctuationCoordinates
public import CoreLean.RemOrder
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The map `B ↦ hD̃(B)` at `0`

`def:fluctuation-remainder` and the proof of `lem:remainder-local`(i): "`D̃(B)` [vanishes] to the second [order]" and
`D̃₃ = D̃ − C̃^{(2)}` "to the third". From `prop:unit-linearising`(ii) (`coord_linearising_ii_props`): `B ↦ hD̃(B)` is
holomorphic on the ball of the radius `a₇` (a finite sum of continuous linear maps of the holomorphic `D̃(·)(c)`),
bounded by `2L³C_ul‖B‖²` (`norm_hmap_le`), hence vanishes with its first derivative at `0` (`order_two_of_sq`); and its
part of the second order is `hC̃^{(2)}(B)`, by `secondPart (D̃(·)(c)) = C̃^{(2)}(·)(c)` and the linearity of `secondPart`
under sums and continuous linear maps.
* `secondPart_sum`, `hD_analyticOn`, `hD_order_two`, `secondPart_comp_hD`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **`secondPart` of a finite sum** of functions holomorphic near `0`. -/
theorem secondPart_sum [CompleteSpace V] {ι : Type*} (s : Finset ι) {f : ι → E → V} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) (ball 0 ρ)) (B : E) :
    RetainedUnit.secondPart (fun x => ∑ i ∈ s, f i x) B = ∑ i ∈ s, RetainedUnit.secondPart (f i) B := by
  have hev : fderiv ℂ (fun x => ∑ i ∈ s, f i x) =ᶠ[𝓝 (0 : E)] fun x => ∑ i ∈ s, fderiv ℂ (f i) x := by
    filter_upwards [ball_mem_nhds (0 : E) hρ] with x hx
    exact fderiv_fun_sum fun i hi => (hf i hi x hx).differentiableAt
  unfold RetainedUnit.secondPart
  rw [hev.fderiv_eq, fderiv_fun_sum fun i hi => (hf i hi).fderiv 0 (mem_ball_self hρ) |>.differentiableAt]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]

end RemainderLocal

namespace RetainedUnit

open RemainderLocal MultiscaleAverages

variable {N : ℕ} [NeZero N] {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}
  (σ : CoordSetting G (r0 h rM) h m k j)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `hD̃ = Σ_{c ∈ c'} δ_{b₀(c)} ∘ q_c⁻¹ ∘ D̃(·)(c)`. -/
lemma hD_eq_sum (B : Form1 N (nn h m k j)) :
    σ.hmap (Dset σ (a7 h rM) B) =
      ∑ c ∈ σ.cset, ((deltaB (cb h m k j c)).comp (σ.qinv c)) (Dset σ (a7 h rM) B c) := rfl

/-- **`B ↦ hD̃(B)` is holomorphic** on the ball of the radius `a₇`. -/
theorem hD_analyticOn (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) :
    AnalyticOnNhd ℂ (fun B => σ.hmap (Dset σ (a7 h rM) B)) (ball 0 (a7 h rM)) := fun B hB => by
  have hB' : B ∈ {B : Form1 N (nn h m k j) | ‖B‖ < a7 h rM} := by
    simpa [mem_ball_zero_iff] using hB
  simp only [hD_eq_sum]
  exact Finset.analyticAt_fun_sum _ fun c _ =>
    ((deltaB (cb h m k j c)).comp (σ.qinv c)).analyticAt _ |>.comp
      ((coord_linearising_ii_props σ hh hm hj hrM).1 c B hB')

/-- **`hD̃` vanishes with its first derivative at `0`.** -/
theorem hD_order_two (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) :
    σ.hmap (Dset σ (a7 h rM) 0) = 0 ∧ fderiv ℂ (fun B => σ.hmap (Dset σ (a7 h rM) B)) 0 = 0 := by
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hL := Lr_pos h
  refine order_two_of_sq (r := a7 h rM) (K := 2 * Lr h ^ 3 * Cul h rM) (a7_pos hrM)
    ((hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))).differentiableAt) fun B hB => ?_
  have hD := (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 B hB
  have h' := norm_hmap_le σ hh hm hj hrM (M := Cul h rM * ‖B‖ ^ 2) (by positivity) (fun c _ => hD c)
  calc ‖σ.hmap (Dset σ (a7 h rM) B)‖ ≤ 2 * Lr h ^ 3 * (Cul h rM * ‖B‖ ^ 2) := h'
    _ = 2 * Lr h ^ 3 * Cul h rM * ‖B‖ ^ 2 := by ring

/-- **The part of the second order of `ℓ ∘ hD̃` is `ℓ ∘ hC̃^{(2)}`**, for a continuous linear map `ℓ`. -/
theorem secondPart_comp_hD (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (ℓ : Form1 N (nn h m k j) →L[ℂ] W) (B : Form1 N (nn h m k j)) :
    secondPart (fun B => ℓ (σ.hmap (Dset σ (a7 h rM) B))) B = ℓ (σ.hmap fun c => σ.Ct2 B c) := by
  have ha := a7_pos (h := h) hrM
  have hDc : ∀ c, AnalyticOnNhd ℂ (fun B => Dset σ (a7 h rM) B c) (ball 0 (a7 h rM)) := fun c B hB =>
    (coord_linearising_ii_props σ hh hm hj hrM).1 c B (by simpa [mem_ball_zero_iff] using hB)
  rw [secondPart_comp_left ℓ ha (hD_analyticOn σ hh hm hj hrM)]
  congr 1
  simp only [hD_eq_sum]
  rw [secondPart_sum σ.cset (f := fun c B => ((deltaB (cb h m k j c)).comp (σ.qinv c)) (Dset σ (a7 h rM) B c)) ha
    fun c _ => fun B hB => ((deltaB (cb h m k j c)).comp (σ.qinv c)).analyticAt _ |>.comp (hDc c B hB)]
  unfold CoordSetting.hmap
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [secondPart_comp_left _ ha (hDc c), (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.2 c hc B]
  rfl

end RetainedUnit
end CoreLean
