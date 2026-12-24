module

public import CoreLean.RetainedUnitAverageBond
public import CoreLean.RealPoints

@[expose] public section

/-!
# `lem:unit-average-bond`(iv): the values in `𝔤^c`

BALABAN_CORE.tex (`51ed4c202745`), the part of (iv) for `𝔤^c` (FINDINGS F559): `q_c` maps `𝔤^c` to itself, and
`L(Q̃B)(c)`, `C̃(B)(c)`, `D̃(B)(c)` lie in `𝔤^c` for `B` with values in `𝔤^c`.

* `Gfun_mem_lieC`: `G(A', B) ∈ 𝔤^c` for `A'`, `B` with values in `𝔤^c` and `‖A'‖, ‖B‖ < (256L)⁻¹`, by
  `lem:real-points`(ii) (`RealPoints.real_points_ii`) from `Gfun_mem_lie` at the real families near `0`.
* `unitLog_mem_lieC`, `LQt_mem_lieC`, `qc_mem_lieC`, `Ct_mem_lieC`, `inv_mem_lieC`, `Dt_mem_lieC`: as for `𝔤`.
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

/-! ### `G(A', B) ∈ 𝔤^c`, by `lem:real-points`(ii) -/

variable {n : ℕ} [NeZero n] {h : ℕ} {G : GaugeGroup N}

/-- The pair of forms `(A', B)` read from one family of matrices indexed by `Bool × (Fin 4 × Site n)`. -/
def pairOf : (Bool × (Fin 4 × Site n) → Mat) →L[ℂ] Form1 N n × Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => (fun ν z => Z (false, (ν, z)), fun ν z => Z (true, (ν, z)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma pairOf_apply (Z : Bool × (Fin 4 × Site n) → Mat) :
    pairOf (N := N) Z = (fun ν z => Z (false, (ν, z)), fun ν z => Z (true, (ν, z))) := rfl

lemma norm_pairOf_le (Z : Bool × (Fin 4 × Site n) → Mat) :
    ‖(pairOf (N := N) Z).1‖ ≤ ‖Z‖ ∧ ‖(pairOf (N := N) Z).2‖ ≤ ‖Z‖ := by
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    fun z => norm_le_pi_norm Z _, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z => norm_le_pi_norm Z _⟩

lemma pairOf_sum_le (Z : Bool × (Fin 4 × Site n) → Mat) :
    ((2 * h + 1 : ℕ) : ℝ) * (‖(pairOf (N := N) Z).1‖ + ‖(pairOf (N := N) Z).2‖) ≤ Lr h * (2 * ‖Z‖) :=
  mul_le_mul_of_nonneg_left (by linarith [(norm_pairOf_le (N := N) Z).1, (norm_pairOf_le (N := N) Z).2])
    (Lr_pos h).le

lemma pairOf_differentiableOn (y : Site n) (μ : Fin 4) :
    DifferentiableOn ℂ (fun Z : Bool × (Fin 4 × Site n) → Mat => Gfun y μ h (pairOf Z).1 (pairOf Z).2)
      (ball 0 (1 / (256 * Lr h))) := fun Z hZ => by
  rw [mem_ball, dist_zero_right] at hZ
  have hL := Lr_pos h
  have h2 : Lr h * (2 * ‖Z‖) ≤ 1 / 128 := by
    have : Lr h * (2 * (1 / (256 * Lr h))) = 1 / 128 := by field_simp; ring
    rw [← this]; gcongr
  have hs := (pairOf_sum_le (h := h) Z).trans h2
  have h3 := (Gfun_analyticAt (h := h) y μ (pairOf Z) hs).comp_of_eq ((pairOf (N := N)).analyticAt Z) rfl
  have h4 := h3.differentiableAt.differentiableWithinAt (s := ball 0 (1 / (256 * Lr h)))
  exact h4

lemma pairOf_real (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (y : Site n) (μ : Fin 4) (Z : Bool × (Fin 4 × Site n) → Mat) (hZr : ∀ i, Z i ∈ G.lie)
    (hZ : ‖Z‖ < min (1 / (256 * Lr h)) (r / (54 * Lr h))) :
    Gfun y μ h (pairOf Z).1 (pairOf Z).2 ∈ G.lie := by
  have hL := Lr_pos h
  have h1 := hZ.le.trans (min_le_left _ _)
  have h2 := hZ.le.trans (min_le_right _ _)
  have hs := pairOf_sum_le (h := h) Z
  refine Gfun_mem_lie hGc hLog y μ (fun ν z => hZr _) (fun ν z => hZr _) (hs.trans ?_) ?_
  · calc Lr h * (2 * ‖Z‖) ≤ Lr h * (2 * (1 / (256 * Lr h))) := by gcongr
      _ = 1 / 128 := by field_simp; ring
  · have : Lr h * (2 * ‖Z‖) ≤ r / 27 := by
      calc Lr h * (2 * ‖Z‖) ≤ Lr h * (2 * (r / (54 * Lr h))) := by gcongr
        _ = r / 27 := by field_simp; ring
    show 27 * (Lr h * _) ≤ r
    linarith

/-- **`G(A', B) ∈ 𝔤^c`** for `A'`, `B` with values in `𝔤^c` and `‖A'‖, ‖B‖ < (256L)⁻¹`: `lem:real-points`(ii) on the
ball of radius `(256L)⁻¹`, with the real families of norm less than `ε` as the set `V`, on which `Gfun_mem_lie`
applies. -/
theorem Gfun_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (y : Site n) (μ : Fin 4) {A' B : Form1 N n} (hA' : ∀ ν z, A' ν z ∈ G.lieC) (hB : ∀ ν z, B ν z ∈ G.lieC)
    (hA's : ‖A'‖ < 1 / (256 * Lr h)) (hBs : ‖B‖ < 1 / (256 * Lr h)) :
    Gfun y μ h A' B ∈ G.lieC := by
  have hL := Lr_pos h
  have hρ0 : (0 : ℝ) < 1 / (256 * Lr h) := by positivity
  have hε0 : (0 : ℝ) < min (1 / (256 * Lr h)) (r / (54 * Lr h)) := lt_min hρ0 (by positivity)
  have hερ := min_le_left (1 / (256 * Lr h)) (r / (54 * Lr h))
  set ε := min (1 / (256 * Lr h)) (r / (54 * Lr h))
  have hVo : ∀ Z₀ ∈ {Z : Bool × (Fin 4 × Site n) → Mat | (∀ i, Z i ∈ G.lie) ∧ ‖Z‖ < ε}, ∃ ε' > 0, ∀ Z,
      (∀ i, Z i ∈ G.lie) → ‖Z - Z₀‖ < ε' → Z ∈ {Z : Bool × (Fin 4 × Site n) → Mat | (∀ i, Z i ∈ G.lie) ∧ ‖Z‖ < ε} :=
    fun Z₀ hZ₀ => ⟨ε - ‖Z₀‖, by linarith [hZ₀.2], fun Z hZr hZd => ⟨hZr, by linarith [norm_sub_norm_le Z Z₀]⟩⟩
  have hVD : {Z : Bool × (Fin 4 × Site n) → Mat | (∀ i, Z i ∈ G.lie) ∧ ‖Z‖ < ε} ⊆ ball 0 (1 / (256 * Lr h)) :=
    fun Z hZ => by rw [mem_ball, dist_zero_right]; exact hZ.2.trans_le hερ
  set Z₀ : Bool × (Fin 4 × Site n) → Mat := fun i => if i.1 then B i.2.1 i.2.2 else A' i.2.1 i.2.2
  have hZ₀D : Z₀ ∈ ball (0 : Bool × (Fin 4 × Site n) → Mat) (1 / (256 * Lr h)) := by
    rw [mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff hρ0).2 fun i => ?_
    rcases i with ⟨b, ν, z⟩
    cases b
    · exact (norm_le_pi_norm (A' ν) z).trans_lt ((norm_le_pi_norm A' ν).trans_lt hA's)
    · exact (norm_le_pi_norm (B ν) z).trans_lt ((norm_le_pi_norm B ν).trans_lt hBs)
  have hZ₀C : ∀ i, Z₀ i ∈ G.lieC := fun i => by
    rcases i with ⟨b, ν, z⟩
    cases b
    · exact hA' ν z
    · exact hB ν z
  have key := RealPoints.real_points_ii G hGc isOpen_ball (convex_ball _ _) hVD (fun Z hZ => hZ.1) hVo
    ⟨0, fun _ => G.zero_mem_lie, by rw [norm_zero]; exact hε0⟩ (pairOf_differentiableOn y μ)
    (fun Z hZ => pairOf_real hGc hr hLog y μ Z hZ.1 hZ.2) Z₀ hZ₀D hZ₀C
  simp only [pairOf_apply, Z₀, Bool.false_eq_true, ite_false, ite_true] at key
  exact key

/-! ### (iv) for `𝔤^c` in the setting of the lemma -/

lemma isClosed_lieC (hG : G.LieInput) : IsClosed G.lieC :=
  (GaugeGroup.lieCSubmodule hG).closed_of_finiteDimensional

section LieC

variable {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N n} (H : BondHyp G h rM y μ V u A)

omit [NeZero n] in
lemma restrictC_mem_lieC (hG : G.LieInput) {X : Form1 N n} (hX : ∀ ν z, BondBc y h μ ν z → X ν z ∈ G.lieC) :
    ∀ ν z, restrictC y h μ X ν z ∈ G.lieC := by
  intro ν z
  unfold restrictC
  split_ifs with hb
  · exact hX ν z hb
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

lemma deltaB_mem_lieC (hG : G.LieInput) {Z : Mat} (hZ : Z ∈ G.lieC) :
    ∀ ν z, deltaB (bZero y μ h) Z ν z ∈ G.lieC := by
  intro ν z
  rw [deltaB_apply]
  split_ifs
  · exact hZ
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

include H

lemma Tmap_mem_lieC (hG : G.LieInput) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) :
    ∀ ν z, Tmap y μ h u B ν z ∈ G.lieC := by
  intro ν z
  rw [Tmap_apply]
  unfold restrictC
  split_ifs with hb
  · exact CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (H.u_G z hb.1) (hB ν z)
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- **`F(V; B) ∈ 𝔤^c`** for `B` with values in `𝔤^c` and `‖B‖_c < r₀`. -/
theorem unitLog_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) (hBs : normC y h μ B < r0 h rM) :
    unitLog V B y μ h ∈ G.lieC := by
  rw [unitLog_eq_T H]
  have hr0 : r0 h rM ≤ 1 / (256 * Lr h) := min_le_left _ _
  exact Gfun_mem_lieC hG hGc hr hLog y μ (restrictC_mem_lieC hG H.A_lieC) (Tmap_mem_lieC H hG hB)
    ((norm_A0_lt H hrM).trans_le hr0) (by rw [norm_Tmap H]; exact hBs.trans_le hr0)

/-- `L(Q̃B)(c) ∈ 𝔤^c` for `B` with values in `𝔤^c`. -/
theorem LQt_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B ∈ G.lieC := by
  rw [← ContinuousLinearMap.smul_apply, LQt_eq H]
  refine QLie.fderiv_mem_real (fun B' => unitLog V B' y μ h) (isClosed_lieC hG)
    (GaugeGroup.lieCSubmodule hG).zero_mem (fun a ha b hb => (GaugeGroup.lieCSubmodule hG).sub_mem ha hb)
    (fun t a ha => (GaugeGroup.lieCSubmodule hG).smul_mem (t : ℂ) ha) B ?_
  have hr0 := r0_pos (h := h) hrM
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ * normC y h μ B < r0 h rM := by
    have hT : Tendsto (fun t : ℝ => ‖(t : ℂ)‖ * normC y h μ B) (𝓝 0) (𝓝 (‖((0 : ℝ) : ℂ)‖ * normC y h μ B)) :=
      ((continuous_norm.comp Complex.continuous_ofReal).mul continuous_const).tendsto 0
    rw [Complex.ofReal_zero, norm_zero, zero_mul] at hT
    exact hT (Iio_mem_nhds hr0)
  filter_upwards [hev] with t ht
  refine unitLog_mem_lieC H hG hGc hr hLog hrM (fun ν z => ?_) ?_
  · exact (GaugeGroup.lieCSubmodule hG).smul_mem (t : ℂ) (hB ν z)
  · rw [normC_smul]; exact ht

/-- **`q_c` maps `𝔤^c` to itself.** -/
theorem qc_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {Z : Mat} (hZ : Z ∈ G.lieC) : qc V y μ h Z ∈ G.lieC := by
  have h1 := LQt_mem_lieC H hG hGc hr hLog hrM (B := deltaB (bZero y μ h) Z) (deltaB_mem_lieC hG hZ)
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : qc V y μ h Z =
      (((2 * h + 1 : ℕ) : ℂ))⁻¹ • (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h (deltaB (bZero y μ h) Z)) := by
    rw [qc, ContinuousLinearMap.comp_apply, smul_smul, inv_mul_cancel₀ hL, one_smul]
  rw [e]
  exact (GaugeGroup.lieCSubmodule hG).smul_mem _ h1

/-- **`C̃(B)(c) ∈ 𝔤^c`** for `B` with values in `𝔤^c` and `‖B‖_c < r₀`. -/
theorem Ct_mem_lieC (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) (hBs : normC y h μ B < r0 h rM) :
    Ct V B y μ h ∈ G.lieC := by
  rw [Ct]
  exact (GaugeGroup.lieCSubmodule hG).sub_mem (unitLog_mem_lieC H hG hGc hr hLog hrM hB hBs)
    (LQt_mem_lieC H hG hGc hr hLog hrM hB)

/-- **`(Lq_c)⁻¹` maps `𝔤^c` to itself.** -/
theorem inv_mem_lieC [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {Z : Mat} (hZ : Z ∈ G.lieC) :
    Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) Z ∈ G.lieC := by
  set Q := ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h
  set S := GaugeGroup.lieCSubmodule hG
  have hQmem : ∀ W ∈ S, Q W ∈ S := fun W hW =>
    S.smul_mem _ (qc_mem_lieC H hG hGc hr hLog hrM hW)
  have hU := (q_unit H hrM).1
  have hinj : Function.Injective Q := by
    intro W W' hWW
    have := congrArg (fun X => (Ring.inverse Q : Mat →L[ℂ] Mat) X) hWW
    rwa [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel Q hU,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at this
  let T : S →ₗ[ℂ] S :=
    { toFun := fun w => ⟨Q w, hQmem w w.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hTinj : Function.Injective T := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hTinj) ⟨Z, hZ⟩
  have hw' : Q w = Z := congrArg Subtype.val hw
  rw [← hw', ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel Q hU, ContinuousLinearMap.one_apply]
  exact w.2

/-- **`D̃(B)(c) ∈ 𝔤^c`** for `B` with values in `𝔤^c` and `‖B‖_c ≤ a₇`. -/
theorem Dt_mem_lieC [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lieC) (hBs : normC y h μ B ≤ a7 h rM) :
    Dt V y μ h (a7 h rM) B ∈ G.lieC := by
  have ha := a7_pos (h := h) hrM
  obtain ⟨hD1, hD2⟩ := Dt_spec H hrM B hBs
  refine fixed_mem_closed (fun z => Ct V (B - iotaC V y μ h z) y μ h) G.lieC (isClosed_lieC hG)
    (GaugeGroup.lieCSubmodule hG).zero_mem (fun z hz hzl => ⟨Phi_maps H hrM hBs hz, ?_⟩)
    (fun z z' hz hz' => Phi_lipschitz H hrM hBs hz hz') ha.le hD1 hD2
  have hι : ∀ ν x, iotaC V y μ h z ν x ∈ G.lieC := by
    simp only [iotaC, ContinuousLinearMap.comp_apply]
    exact deltaB_mem_lieC hG (inv_mem_lieC H hG hGc hr hLog hrM hzl)
  obtain ⟨h1, h2, h3⟩ := arg_small H hrM hBs hz
  have hr0 := r0_pos (h := h) hrM
  refine Ct_mem_lieC H hG hGc hr hLog hrM (fun ν x => ?_) (by linarith)
  exact (GaugeGroup.lieCSubmodule hG).sub_mem (hB ν x) (hι ν x)

end LieC

end RetainedUnit
end CoreLean

end
