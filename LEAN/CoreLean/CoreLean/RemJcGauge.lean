module

public import CoreLean.RemJacGauge
public import CoreLean.RemBprimeMem
public import CoreLean.RetainedUnitCt2Lie
public import CoreLean.RetainedUnitLatticeCmap

@[expose] public section

/-! # `J_c` at a configuration under a gauge transformation with values in `G`

`lem:remainder-local`(ii), invariance of `J_c(A) = log det(I − (Lq_c)⁻¹K_c(CB̃))` (F601: `w` with values in `G`). At a
configuration `V` and its transform `V^w` both satisfying the hypothesis `BondHyp` at `c ∈ c'`, and `‖CB̃‖_c < a₇`:
* `D̃` at `V^w` is `Ad_w` of `D̃` at `V` on a neighbourhood of `CB̃` (`Dt_gauge_G`; `‖C + δ_cY‖_c ≤ ‖C‖_c + ‖Y‖`), so `K_c`
  is conjugated (`KcW_gauge_G`, from `KcW_gauge`);
* `K_c` maps `𝔤^c` to `𝔤^c` where `CB̃` has values in `𝔤^c` on `B¹(c)`: `K_cZ` is the derivative of
  `t ↦ D̃(CB̃ + tδ_cZ)(c)`, which has values in `𝔤^c` near `0` (`Dt_mem_lieC` on the restriction to `B¹(c)`), and `𝔤^c` is
  closed (`hasDerivAt_mem_of_eventually`; `KcW_mem`);
* hence `J_c` at `(V^w, (CB̃)^w)` equals `J_c` at `(V, CB̃)` (`JcW_gauge`, `inv_mem_lieC`; `JcW_gauge_G`).
* `KcW_gauge_G`, `KcW_mem`, `JcW_gauge_G`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {h m k j : ℕ} [NeZero (nn h m k j)]

/-- `‖X + δ_bY‖_c ≤ ‖X‖_c + ‖Y‖`. -/
lemma normC_add_deltaB_le (y : Site (nn h m k j)) (μ : Fin 4) (X : Form1 N (nn h m k j))
    (b : Fin 4 × Site (nn h m k j)) (Y : Mat) : normC y h μ (X + deltaB b Y) ≤ normC y h μ X + ‖Y‖ := by
  have hd : normC y h μ (deltaB b Y) ≤ ‖Y‖ := by
    rw [normC_deltaB_le y μ b Y]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  unfold normC at hd ⊢
  rw [restrictC_add]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hd)

/-- **`K_c` is conjugated** at `V^w` for `w` with values in `G`, where `V` and `V^w` satisfy the hypothesis at `c` and
`‖CB̃‖_c < a₇`. -/
theorem KcW_gauge_G {rM : ℝ} (hrM : 0 < rM) (cset : Finset (Fin 4 × CoarseL h m k j)) (V : Config N (nn h m k j))
    {w : Site (nn h m k j) → GLN} (hw : ∀ z, w z ∈ G.carrier) (C : Form1 N (nn h m k j))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {u₁ u₂ : Site (nn h m k j) → GLN} {A₁ A₂ : Form1 N (nn h m k j)}
    (H₁ : BondHyp G h rM (cm h m k j c) c.1 V u₁ A₁) (H₂ : BondHyp G h rM (cm h m k j c) c.1 (V.gauge w) u₂ A₂)
    (hC : normC (cm h m k j c) h c.1 C < a7 h rM) :
    KcW cset rM (V.gauge w) (AdF w C) c =
      (AdCLE (w (cm h m k j c)) : Mat →L[ℂ] Mat).comp
        ((KcW cset rM V C c).comp ((AdCLE (w (cb h m k j c).2)).symm : Mat →L[ℂ] Mat)) := by
  refine KcW_gauge cset rM V w C c ?_
  have hev : ∀ᶠ Y in 𝓝 (0 : Mat), ‖Y‖ < a7 h rM - normC (cm h m k j c) h c.1 C :=
    (continuous_norm.tendsto (0 : Mat)).eventually (gt_mem_nhds (by rw [norm_zero]; linarith))
  filter_upwards [hev] with Y hY
  set b := cb h m k j c
  have hinv : Ad (w b.2) (Ad (w b.2)⁻¹ Y) = Y := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have e : AdF w C + deltaB b Y = AdF w (C + deltaB b (Ad (w b.2)⁻¹ Y)) := by
    funext μ z
    simp only [AdF, Pi.add_apply, deltaB_apply, Ad_add]
    split_ifs with hb'
    · rw [hb'.2, hinv]
    · simp [Ad]
  have hn : normC (cm h m k j c) h c.1 (C + deltaB b (Ad (w b.2)⁻¹ Y)) ≤ a7 h rM := by
    refine (normC_add_deltaB_le _ _ _ _ _).trans ?_
    rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (hw _))]
    linarith
  simp only [DsetW, if_pos hc]
  rw [e]
  exact Dt_gauge_G hrM hw H₁ H₂ _ hn

/-- **`K_c` maps `𝔤^c` to `𝔤^c`** where `CB̃` has values in `𝔤^c` on `B¹(c)` and `‖CB̃‖_c < a₇`. -/
theorem KcW_mem (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) {rM : ℝ} (hrM : 0 < rM)
    (hn : 4 * h + 2 ≤ nn h m k j) (cset : Finset (Fin 4 × CoarseL h m k j)) (V : Config N (nn h m k j))
    (C : Form1 N (nn h m k j)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {u₁ : Site (nn h m k j) → GLN}
    {A₁ : Form1 N (nn h m k j)} (H₁ : BondHyp G h rM (cm h m k j c) c.1 V u₁ A₁)
    (hC : normC (cm h m k j c) h c.1 C < a7 h rM)
    (hCm : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → C ν z ∈ G.lieC) {Z : Mat} (hZ : Z ∈ G.lieC) :
    KcW cset rM V C c Z ∈ G.lieC := by
  set b := cb h m k j c
  set f : Mat → Mat := fun Y => DsetW cset V (a7 h rM) (C + deltaB b Y) c with hfd
  -- `f` is `D̃` along the line `C + δ_cY`, holomorphic near `0`
  have hf : f = fun Y => Dt V (cm h m k j c) c.1 h (a7 h rM) (C + deltaB b Y) := by
    funext Y; simp only [hfd, DsetW, if_pos hc]
  have hDa : DifferentiableAt ℂ f 0 := by
    rw [hf]
    have h1 := (Dt_analyticOn H₁ hrM) (C + deltaB b 0) (by simpa using hC)
    exact h1.differentiableAt.comp (0 : Mat) ((differentiableAt_const C).add (deltaB b).differentiableAt)
  have hK : KcW cset rM V C c = fderiv ℂ f 0 := rfl
  have hφ : HasDerivAt (fun t : ℂ => f (t • Z)) (KcW cset rM V C c Z) 0 := by
    have h2 : HasDerivAt (fun t : ℂ => t • Z) Z 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const Z
    have h3 : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • Z) := by rw [zero_smul]; exact hDa.hasFDerivAt
    rw [hK]
    exact h3.comp_hasDerivAt (0 : ℂ) h2
  -- `f(tZ)` is in `𝔤^c` for small `t`
  have hev : ∀ᶠ t : ℂ in 𝓝 0, ‖t • Z‖ < a7 h rM - normC (cm h m k j c) h c.1 C := by
    have hT : Tendsto (fun t : ℂ => ‖t • Z‖) (𝓝 0) (𝓝 ‖(0 : ℂ) • Z‖) :=
      ((continuous_id.smul continuous_const).norm).tendsto 0
    rw [zero_smul, norm_zero] at hT
    exact hT.eventually (gt_mem_nhds (by linarith))
  refine hasDerivAt_mem_of_eventually (K := G.lieCSubmodule hG) (isClosed_lieC hG) hφ ?_
  filter_upwards [hev] with t ht
  show f (t • Z) ∈ G.lieC
  rw [hf]
  have hn' : normC (cm h m k j c) h c.1 (C + deltaB b (t • Z)) < a7 h rM :=
    (normC_add_deltaB_le _ _ _ _ _).trans_lt (by linarith)
  have hD : Dt V (cm h m k j c) c.1 h (a7 h rM) (C + deltaB b (t • Z)) =
      Dt V (cm h m k j c) c.1 h (a7 h rM) (restrictC (cm h m k j c) h c.1 (C + deltaB b (t • Z))) :=
    Dt_restrict' hn V _ _ _ (by rw [restrictC_restrictC])
  show Dt V (cm h m k j c) c.1 h (a7 h rM) (C + deltaB b (t • Z)) ∈ G.lieC
  rw [hD]
  refine Dt_mem_lieC H₁ hG hGc hr hLog hrM (restrictC_mem_lieC hG fun ν z hb' => ?_)
    (by rw [normC_restrictC]; exact hn'.le)
  rw [Pi.add_apply, Pi.add_apply, deltaB_apply]
  refine (G.lieCSubmodule hG).add_mem (hCm ν z hb') ?_
  split_ifs
  · exact (G.lieCSubmodule hG).smul_mem t hZ
  · exact (G.lieCSubmodule hG).zero_mem

/-- **`J_c` is invariant** under a gauge transformation with values in `G`, where `V` and `V^w` satisfy the hypothesis
at `c`, `‖CB̃‖_c < a₇` and `CB̃` has values in `𝔤^c` on `B¹(c)`. -/
theorem JcW_gauge_G (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) {rM : ℝ} (hrM : 0 < rM)
    (hn : 4 * h + 2 ≤ nn h m k j) (cset : Finset (Fin 4 × CoarseL h m k j)) (V : Config N (nn h m k j))
    {w : Site (nn h m k j) → GLN} (hw : ∀ z, w z ∈ G.carrier) (hwc : ∀ z, w z ∈ G.complexified)
    (C : Form1 N (nn h m k j)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {u₁ u₂ : Site (nn h m k j) → GLN}
    {A₁ A₂ : Form1 N (nn h m k j)} (H₁ : BondHyp G h rM (cm h m k j c) c.1 V u₁ A₁)
    (H₂ : BondHyp G h rM (cm h m k j c) c.1 (V.gauge w) u₂ A₂) (hC : normC (cm h m k j c) h c.1 C < a7 h rM)
    (hCm : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → C ν z ∈ G.lieC) :
    JcW hG cset rM (V.gauge w) (AdF w C) c = JcW hG cset rM V C c :=
  JcW_gauge hG cset rM hn V w C (AdF w C) c (hwc _) (KcW_gauge_G hrM cset V hw C hc H₁ H₂ hC)
    fun Z hZ => by
      rw [ContinuousLinearMap.comp_apply]
      exact inv_mem_lieC H₁ hG hGc hr hLog hrM (KcW_mem hG hGc hr hLog hrM hn cset V C hc H₁ hC hCm hZ)

end RetainedUnit
end CoreLean
