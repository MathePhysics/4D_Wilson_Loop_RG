module

public import CoreLean.RetainedUnitBondMaps
public import CoreLean.RetainedUnitAverageComplex
public import CoreLean.RetainedCentralJacobian

@[expose] public section

/-! # `C̃^{(2)}` has values in `𝔤^c`

The part of the second order `C̃^{(2)}(B)(c) = ½D²C̃(0)(B, B)` of the map `B ↦ C̃(B)(c)`, which is holomorphic near `0`
and has values in the closed subspace `𝔤^c` at the forms with values in `𝔤^c` (`Ct_mem_lieC`), lies in `𝔤^c`: the
derivatives along the complex line `t ↦ tB` of a map with values in a closed subspace lie in the subspace. This is
the input `hν` of `unit_current_le` (the term of the current in the proof of `thm:unit-lattice`(i)). -/

open Matrix Metric Filter Topology
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A derivative of a map with values near `t` in a closed subspace lies in the subspace. -/
lemma hasDerivAt_mem_of_eventually {K : Submodule ℂ Mat} (hK : IsClosed (K : Set Mat)) {φ : ℂ → Mat} {v : Mat}
    {t : ℂ} (hφ : HasDerivAt φ v t) (hmem : ∀ᶠ s in 𝓝 t, φ s ∈ K) : v ∈ K := by
  have ht : φ t ∈ K := hmem.self_of_nhds
  refine hK.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hφ) ?_
  filter_upwards [nhdsWithin_le_nhds hmem] with s hs
  rw [slope_def_module]
  exact K.smul_mem _ (K.sub_mem hs ht)

/-- **The part of the second order of a map with values in a closed subspace**: if `f` is holomorphic on the ball of
radius `r` and `f(sB)` lies in `K` whenever `‖sB‖ < r`, then `½D²f(0)(B, B) ∈ K`. -/
lemma secondPart_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K : Submodule ℂ Mat}
    (hK : IsClosed (K : Set Mat)) {f : E → Mat} {r : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r)) {B : E}
    (hmem : ∀ s : ℂ, ‖s • B‖ < r → f (s • B) ∈ K) : secondPart f B ∈ K := by
  unfold secondPart
  refine K.smul_mem _ ?_
  set ε := r / (‖B‖ + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ∀ s : ℂ, ‖s‖ < ε → ‖s • B‖ < r := fun s hs => by
    rw [norm_smul]
    have hB1 : ‖B‖ < ‖B‖ + 1 := by linarith
    calc ‖s‖ * ‖B‖ ≤ ‖s‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left hB1.le (norm_nonneg _)
      _ < ε * (‖B‖ + 1) := mul_lt_mul_of_pos_right hs (by positivity)
      _ = r := by rw [hε]; field_simp
  have hnear : ∀ s : ℂ, ‖s‖ < ε → ∀ᶠ u in 𝓝 s, ‖u‖ < ε := fun s hs =>
    (isOpen_lt continuous_norm continuous_const).mem_nhds hs
  have hline : ∀ s : ℂ, HasDerivAt (fun u : ℂ => u • B) B s := fun s => by
    simpa using (hasDerivAt_id s).smul_const B
  -- the first derivative along the line lies in `K` near `0`
  have h1 : ∀ s : ℂ, ‖s‖ < ε → fderiv ℂ f (s • B) B ∈ K := by
    intro s hs
    have hd : DifferentiableAt ℂ f (s • B) :=
      (hf (s • B) (mem_ball_zero_iff.2 (hsmall s hs))).differentiableAt
    have hφ : HasDerivAt (fun u : ℂ => f (u • B)) (fderiv ℂ f (s • B) B) s :=
      hd.hasFDerivAt.comp_hasDerivAt s (hline s)
    refine hasDerivAt_mem_of_eventually hK hφ ?_
    filter_upwards [hnear s hs] with u hu
    exact hmem u (hsmall u hu)
  -- the second derivative
  have ha : AnalyticAt ℂ (fderiv ℂ f) 0 := (hf 0 (mem_ball_self hr)).fderiv
  have hg := (ha.differentiableAt.hasFDerivAt).clm_apply (hasFDerivAt_const B (0 : E))
  have hψB := hg.comp_hasDerivAt_of_eq (0 : ℂ) (hline 0) (by simp)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply] at hψB
  refine hasDerivAt_mem_of_eventually hK hψB ?_
  filter_upwards [hnear 0 (by simpa using hε0)] with u hu
  exact h1 u hu

section Bond

variable {n : ℕ} [NeZero n] {h : ℕ} {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}

/-- **`C̃^{(2)}(B)(c) ∈ 𝔤^c`** for `B` with values in `𝔤^c`, at a bond with its gauge (`BondHyp`). -/
lemma Ct2_mem_lieC (H : BondHyp G h rM y μ V u A) (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) : Ct2 V B y μ h ∈ G.lieC := by
  refine secondPart_mem (K := GaugeGroup.lieCSubmodule hG) (isClosed_lieC hG) (r0_pos (h := h) hrM) ?_ ?_
  · intro B' hB'
    exact Ct_analyticOn H hrM B' (lt_of_le_of_lt (normC_le_norm y μ B') (mem_ball_zero_iff.1 hB'))
  · intro s hs
    exact Ct_mem_lieC H hG hGc hr hLog hrM (fun ν z => (GaugeGroup.lieCSubmodule hG).smul_mem s (hB ν z))
      (lt_of_le_of_lt (normC_le_norm y μ _) hs)

end Bond

section Setting

variable [NeZero N] {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}
  (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

include hh hm hj

open MultiscaleAverages

/-- `C̃^{(2)}(B)(c) ∈ 𝔤^c` at the bonds `c` of the coordinate setting. -/
lemma sigma_Ct2_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lieC) {c : Fin 4 × CoarseL h m k j}
    (hc : c ∈ σ.cset) : σ.Ct2 B c ∈ G.lieC :=
  Ct2_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hB

/-- `(Lq_c)⁻¹` maps `𝔤^c` to itself at the bonds of the coordinate setting. -/
lemma sigma_qinv_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {Z : Mat} (hZ : Z ∈ G.lieC) :
    σ.qinv c Z ∈ G.lieC :=
  inv_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hZ

/-- `hD` has values in `𝔤^c` for `D` with values in `𝔤^c` on `𝖼'`. -/
lemma sigma_hmap_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {D : Fin 4 × CoarseL h m k j → Mat} (hD : ∀ c ∈ σ.cset, D c ∈ G.lieC) :
    ∀ ν z, σ.hmap D ν z ∈ G.lieC := by
  classical
  intro ν z
  have e : σ.hmap D ν z = ∑ c ∈ σ.cset, deltaB (cb h m k j c) (σ.qinv c (D c)) ν z := by
    simp only [CoordSetting.hmap, Finset.sum_apply]
  rw [e]
  refine (GaugeGroup.lieCSubmodule hG).sum_mem fun c hc => ?_
  rw [deltaB_apply]
  split_ifs
  · exact sigma_qinv_mem_lieC σ hh hm hj hG hGc hr hLog hrM hc (hD c hc)
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

end Setting

end RetainedUnit
end CoreLean
