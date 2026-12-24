module

public import CoreLean.RetainedUnitLinearising
public import CoreLean.FluctuationCoordinates

@[expose] public section

/-!
# `thm:fluctuation-coordinates`(i), (ii)

BALABAN_CORE.tex (`950cc689bbc5`). Plan: `SECTION10_PLAN.md`, A4, sub-steps (F1)–(F5); (F6), the density of the Haar
measure and (iii), is a separate sub-project.

In a setting of the coordinates `σ` (`CoordSetting`, with `r₀ = r0 h rM`), for a function `B̃` on `𝖻'^*`:
`B'(B̃) = C B̃ - h D̃(C B̃)` (`Bprime`) and `Ψ(B̃) = e^{iB'(B̃)} V^ref` (`Psi`).

* (F2) `LQt_Cmap`: `L Q̃ C B̃ = 0` on `𝖼'`; `norm_Cmap_le`, `norm_Bprime_le`: `‖C B̃‖ ≤ (1 + 2L³C_ul)‖B̃‖ ≤ a₇/2` and
  `‖B'‖ ≤ a₇` for `‖B̃‖ ≤ a₈`, `(2 + 4L³C_ul)a₈ ≤ a₇`.
* (F3) `fluct_avg`: (i), `M(Ψ(B̃))(c) = M(V^ref)(c)` for `c ∈ 𝖼'`.
-/

open Matrix NormedSpace Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}

/-- `B'(B̃) = C B̃ - h D̃(C B̃)`. -/
def Bprime (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  σ.Cmap B - σ.hmap (Dset σ (a7 h rM) (σ.Cmap B))

/-- `Ψ(B̃) = e^{iB'(B̃)} V^ref`. -/
def Psi (σ : CoordSetting G (r0 h rM) h m k j) (B : Form1 N (nn h m k j)) : Config N (nn h m k j) :=
  moveC σ.Vref (Bprime σ B)

/-- If `F(V; B) = 0` at `c` and `‖B‖_c < r₀`, then `M(e^{iB}V)(c) = M(V)(c)`: the matrix under the logarithm lies
within `1/4` of `id`, where `exp ∘ Log = id`. -/
lemma avgM_eq_of_unitLog_zero {n : ℕ} [NeZero n] {y : Site n} {μ : Fin 4} {V : Config N n}
    {u : Site n → GLN} {A : Form1 N n} (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) {B : Form1 N n}
    (hn : normC y h μ B < r0 h rM) (hF : unitLog V B y μ h = 0) :
    avgM (moveC V B) y μ h = avgM V y μ h := by
  have hmat := matrix_bound H hrM _ hn
  have hlog : LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) = 0 := by
    unfold unitLog at hF
    rwa [smul_eq_zero, or_iff_right (by simp [Complex.I_ne_zero])] at hF
  have h1 := exp_LogM (W := ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) (by linarith)
  rw [hlog, NormedSpace.exp_zero] at h1
  exact mul_inv_eq_one.1 (Units.ext h1.symm)

section Setting

variable (σ : CoordSetting G (r0 h rM) h m k j)

lemma norm_restrictStar_le (B : Form1 N (nn h m k j)) : ‖σ.restrictStar B‖ ≤ ‖B‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    fun z => ?_
  unfold CoordSetting.restrictStar
  split_ifs
  · exact (norm_le_pi_norm (B ν) z).trans (norm_le_pi_norm B ν)
  · rw [norm_zero]; exact norm_nonneg _

variable (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
include hh hm hj

lemma norm_hmap_le [NeZero N] (hrM : 0 < rM) {D : Fin 4 × CoarseL h m k j → Mat} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ c ∈ σ.cset, ‖D c‖ ≤ M) : ‖σ.hmap D‖ ≤ 2 * Lr h ^ 3 * M := by
  have hL := Lr_pos h
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun z => coord_hmap_norm σ hh hm hj hrM hM0 hM ν z

/-- **(F2)** `L Q̃ C B̃ = 0` at the bonds of `𝖼'`. -/
lemma LQt_Cmap [NeZero N] (hrM : 0 < rM) (B : Form1 N (nn h m k j)) {c : Fin 4 × CoarseL h m k j}
    (hc : c ∈ σ.cset) : ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.Cmap B) c = 0 := by
  have e : σ.Qt (σ.Cmap B) c = σ.Qt (σ.restrictStar B) c -
      σ.Qt (σ.hmap fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) c := by
    simp only [CoordSetting.Cmap, CoordSetting.Qt, map_sub]
  rw [e, smul_sub, coord_LQt_hmap σ hh hm hj hrM hc, sub_self]

/-- **(F2)** `‖C B̃‖ ≤ (1 + 2L³C_ul)‖B̃‖`. -/
lemma norm_Cmap_le [NeZero N] (hrM : 0 < rM) (B : Form1 N (nn h m k j)) :
    ‖σ.Cmap B‖ ≤ (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ := by
  have hL := Lr_pos h
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hr := norm_restrictStar_le σ B
  have hq : ∀ c ∈ σ.cset, ‖((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c‖ ≤ Cul h rM * ‖B‖ :=
    fun c hc => ((coord_linearising_i σ hh hm hj hrM hc).2.2.2.2 _).trans
      (mul_le_mul_of_nonneg_left hr hCul)
  have hh' := norm_hmap_le σ hh hm hj hrM (by positivity) hq
  calc ‖σ.Cmap B‖ ≤ ‖σ.restrictStar B‖ + ‖σ.hmap fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c‖ :=
        norm_sub_le _ _
    _ ≤ ‖B‖ + 2 * Lr h ^ 3 * (Cul h rM * ‖B‖) := add_le_add hr hh'
    _ = (1 + 2 * Lr h ^ 3 * Cul h rM) * ‖B‖ := by ring

/-- **(F2)** For `‖B̃‖ ≤ a₈` with `(2 + 4L³C_ul)a₈ ≤ a₇`: `‖C B̃‖ ≤ a₇/2` and `‖B'‖ ≤ a₇`. -/
lemma norm_Bprime_le [NeZero N] (hrM : 0 < rM) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    (B : Form1 N (nn h m k j)) (hB : ‖B‖ ≤ a8) :
    ‖σ.Cmap B‖ ≤ a7 h rM / 2 ∧ ‖Bprime σ B‖ ≤ a7 h rM := by
  have hL := Lr_pos h
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have ha7 := a7_pos (h := h) hrM
  have hC := (FluctuationCoordinates.coordinates_C hL.le hCul hB (norm_nonneg _)
    ((norm_Cmap_le σ hh hm hj hrM B).trans (le_of_eq (by ring))) ha8).2
  refine ⟨hC, ?_⟩
  have hCa : ‖σ.Cmap B‖ ≤ a7 h rM := by linarith
  have hD : ∀ c ∈ σ.cset, ‖Dset σ (a7 h rM) (σ.Cmap B) c‖ ≤ Cul h rM * ‖σ.Cmap B‖ ^ 2 :=
    fun c _ => (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 _ hCa c
  have hh' := norm_hmap_le σ hh hm hj hrM (by positivity) hD
  have hsmall : 12 * Lr h ^ 3 * Cul h rM * a7 h rM ≤ 1 := by
    rw [Cul_a7 hrM]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Lr_ge_one h))
  exact FluctuationCoordinates.coordinates_B' hL.le hCul ha7.le (norm_nonneg _) hC le_rfl
    ((norm_sub_le _ _).trans (add_le_add le_rfl hh')) hsmall

/-- **(F3) `thm:fluctuation-coordinates`(i)**: `M(Ψ(B̃))(c) = M(V^ref)(c)` for `c ∈ 𝖼'` and `‖B̃‖ ≤ a₈`. -/
theorem fluct_avg [NeZero N] (hrM : 0 < rM) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    (B : Form1 N (nn h m k j)) (hB : ‖B‖ ≤ a8) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    avgM (Psi σ B) (cm h m k j c) c.1 h = avgM σ.Vref (cm h m k j c) c.1 h := by
  have H := coordBondHyp σ hh hm hj hc
  obtain ⟨hC, hB'⟩ := norm_Bprime_le σ hh hm hj hrM ha8 B hB
  have ha7r := a7_le_r0 H hrM
  have hr := r0_pos (h := h) hrM
  have hCa : ‖σ.Cmap B‖ ≤ a7 h rM := by linarith [a7_pos (h := h) hrM]
  -- `F(V^ref; B') = L Q̃B' + C̃(B') = L Q̃ C B̃ = 0`
  have hid := (coord_linearising_iii σ hh hm hj hrM).1 _ hCa c hc
  rw [LQt_Cmap σ hh hm hj hrM B hc] at hid
  have hF : unitLog σ.Vref (Bprime σ B) (cm h m k j c) c.1 h = 0 := by
    have e : unitLog σ.Vref (Bprime σ B) (cm h m k j c) c.1 h =
        ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (Bprime σ B) c + σ.Ct (Bprime σ B) c := by
      simp only [CoordSetting.Qt, CoordSetting.Ct, Ct]; abel
    rw [e]; exact hid
  have hn : normC (cm h m k j c) h c.1 (Bprime σ B) < r0 h rM :=
    lt_of_le_of_lt ((normC_le_norm _ _ _).trans hB') (by linarith [a7_pos (h := h) hrM])
  exact avgM_eq_of_unitLog_zero H hrM hn hF

end Setting

/-! ### (F4) `thm:fluctuation-coordinates`(ii): injectivity -/

section Inj

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

/-- `h` vanishes off the central bonds. -/
lemma hmap_apply_not_central (D : Fin 4 × CoarseL h m k j → Mat) {ν : Fin 4} {z : FineL h m k j}
    (hz : (ν, z) ∉ σ.central) : σ.hmap D ν z = 0 := by
  classical
  simp only [CoordSetting.hmap, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c hc => ?_
  rw [deltaB_apply, if_neg]
  rintro ⟨h1, h2⟩
  exact hz ⟨c, hc, Prod.ext h1.symm h2.symm⟩

/-- `restrictStar ∘ h = 0`: the central bonds are not in `𝖻'^*`. -/
lemma restrictStar_hmap (D : Fin 4 × CoarseL h m k j → Mat) : σ.restrictStar (σ.hmap D) = 0 := by
  classical
  funext ν z
  unfold CoordSetting.restrictStar
  split_ifs with hs
  · exact hmap_apply_not_central σ D hs.2
  · rfl

lemma restrictStar_restrictStar (B : Form1 N (nn h m k j)) : σ.restrictStar (σ.restrictStar B) = σ.restrictStar B := by
  classical
  funext ν z
  unfold CoordSetting.restrictStar
  split_ifs <;> rfl

lemma restrictStar_sub (X Y : Form1 N (nn h m k j)) :
    σ.restrictStar (X - Y) = σ.restrictStar X - σ.restrictStar Y := by
  classical
  funext ν z
  simp only [CoordSetting.restrictStar, Pi.sub_apply]
  split_ifs <;> simp

/-- `C B̃ = B̃` on `𝖻'^*`. -/
lemma restrictStar_Cmap (B : Form1 N (nn h m k j)) : σ.restrictStar (σ.Cmap B) = σ.restrictStar B := by
  rw [CoordSetting.Cmap, restrictStar_sub, restrictStar_restrictStar, restrictStar_hmap, sub_zero]

/-- `B'(B̃) = B̃` on `𝖻'^*`. -/
lemma restrictStar_Bprime (B : Form1 N (nn h m k j)) : σ.restrictStar (Bprime σ B) = σ.restrictStar B := by
  rw [Bprime, restrictStar_sub, restrictStar_Cmap, restrictStar_hmap, sub_zero]

include hh hm hj

/-- **(F4)** `B'` is injective on `𝖻'^*`-functions: `B'(B̃₁) = B'(B̃₂)` with `‖B̃ᵢ‖ ≤ a₈` forces `B̃₁ = B̃₂` on `𝖻'^*`. -/
theorem Bprime_inj [NeZero N] (hrM : 0 < rM) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    {B₁ B₂ : Form1 N (nn h m k j)} (hB₁ : ‖B₁‖ ≤ a8) (hB₂ : ‖B₂‖ ≤ a8) (he : Bprime σ B₁ = Bprime σ B₂) :
    σ.restrictStar B₁ = σ.restrictStar B₂ := by
  have ha7 := a7_pos (h := h) hrM
  have h1 := (norm_Bprime_le σ hh hm hj hrM ha8 B₁ hB₁).1
  have h2 := (norm_Bprime_le σ hh hm hj hrM ha8 B₂ hB₂).1
  have hC : σ.Cmap B₁ = σ.Cmap B₂ :=
    (coord_linearising_iii σ hh hm hj hrM).2.1 _ _ (by linarith) (by linarith) he
  rw [← restrictStar_Cmap σ B₁, hC, restrictStar_Cmap]

end Inj

/-- A small exponent is determined by its exponential: `e^{iX} = e^{iY}` with `‖X‖, ‖Y‖ < log 2` forces `X = Y`. -/
lemma exp_I_inj {X Y : Mat} (hX : ‖X‖ < Real.log 2) (hY : ‖Y‖ < Real.log 2)
    (he : NormedSpace.exp (Complex.I • X) = NormedSpace.exp (Complex.I • Y)) : X = Y := by
  have h1 := LogM_exp (Z := Complex.I • X) (by rwa [CoreLean.norm_I_smul])
  have h2 := LogM_exp (Z := Complex.I • Y) (by rwa [CoreLean.norm_I_smul])
  rw [he, h2] at h1
  have := congrArg (fun Z => (1 / Complex.I : ℂ) • Z) h1
  simpa [smul_smul, Complex.I_ne_zero] using this.symm

/-! ### (F4) `thm:fluctuation-coordinates`(ii): the image -/

section Surj

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

/-- A form supported on `𝖻'` is `B̃ + hμ` with `B̃` its restriction to `𝖻'^*` and `μ(c) = Lq_c B(b₀(c))`. -/
lemma decomp_central [NeZero N] (hrM : 0 < rM) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) {B : Form1 N (nn h m k j)}
    (hB : ∀ ν z, (ν, z) ∉ σ.bset → B ν z = 0) :
    B = σ.restrictStar B + σ.hmap (fun c => (((2 * h + 1 : ℕ) : ℂ) • σ.q c) (B (cb h m k j c).1 (cb h m k j c).2)) := by
  classical
  funext ν z
  by_cases hs : (ν, z) ∈ σ.bStar
  · rw [Pi.add_apply, Pi.add_apply, hmap_apply_not_central σ _ hs.2, add_zero]
    simp only [CoordSetting.restrictStar, if_pos hs]
  · by_cases hcen : (ν, z) ∈ σ.central
    · obtain ⟨c, hc, he⟩ := hcen
      have hcs : c ∈ σ.cset := hc
      have hrs : σ.restrictStar B ν z = 0 := by simp only [CoordSetting.restrictStar, if_neg hs]
      rw [Pi.add_apply, Pi.add_apply, hrs, zero_add]
      simp only [CoordSetting.hmap, Finset.sum_apply]
      rw [Finset.sum_eq_single c]
      · rw [deltaB_apply, if_pos (by rw [he]; exact ⟨rfl, rfl⟩)]
        have hU : IsUnit (((2 * h + 1 : ℕ) : ℂ) • σ.q c) := (q_unit (coordBondHyp σ hh hm hj hcs) hrM).1
        rw [CoordSetting.qinv, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ hU,
          ContinuousLinearMap.one_apply, he]
      · intro c' hc' hne
        rw [deltaB_apply, if_neg]
        rintro ⟨h1, h2⟩
        exact hne (cb_injective hj ((Prod.ext h1.symm h2.symm).trans he.symm))
      · intro hnc; exact absurd hcs hnc
    · have hnb : (ν, z) ∉ σ.bset := fun hb => hs ⟨hb, hcen⟩
      rw [Pi.add_apply, Pi.add_apply, hB ν z hnb, hmap_apply_not_central σ _ hcen, add_zero]
      simp only [CoordSetting.restrictStar, if_neg hs]

include hh hm hj

/-- **(F4)** The image of `B'`: for `B''` supported on `𝖻'` with `‖B''‖ ≤ a₈/4` and `F(V^ref; B'')(c) = 0` on `𝖼'` (the
averages of `e^{iB''}V^ref` are those of `V^ref`), there is `B̃` on `𝖻'^*` with `‖B̃‖ ≤ a₈` and `B'(B̃) = B''`. -/
theorem Bprime_surj [NeZero N] (hrM : 0 < rM) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    (ha80 : 0 ≤ a8) {B'' : Form1 N (nn h m k j)} (hsupp : ∀ ν z, (ν, z) ∉ σ.bset → B'' ν z = 0)
    (hB'' : ‖B''‖ ≤ a8 / 4) (hF : ∀ c ∈ σ.cset, unitLog σ.Vref B'' (cm h m k j c) c.1 h = 0) :
    ∃ B : Form1 N (nn h m k j), ‖B‖ ≤ a8 ∧ σ.restrictStar B = B ∧ Bprime σ B = B'' := by
  classical
  have ha7 := a7_pos (h := h) hrM
  have hr := r0_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  -- `a₈ ≤ a₇/2`
  have ha8a7 : a8 ≤ a7 h rM / 2 := by nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Lr h ^ 3) hCul) ha80]
  set Cf : Fin 4 × CoarseL h m k j → Mat := fun c => if c ∈ σ.cset then σ.Ct B'' c else 0 with hCf
  set B : Form1 N (nn h m k j) := B'' + σ.hmap Cf with hBdef
  -- the bound of `C̃(B'')`
  set cc : ℝ := 4 * (a8 / 4) ^ 2 / r0 h rM ^ 2 with hcc
  have hcc0 : 0 ≤ cc := by positivity
  have hCt : ∀ c ∈ σ.cset, ‖Cf c‖ ≤ cc := fun c hc => by
    rw [show Cf c = σ.Ct B'' c from if_pos hc]
    have H := coordBondHyp σ hh hm hj hc
    have hn := (normC_le_norm (h := h) (cm h m k j c) c.1 B'').trans hB''
    have h7 := a7_le_r0 H hrM
    have hn0 : 0 ≤ normC (cm h m k j c) h c.1 B'' := norm_nonneg _
    refine (Ct_bound H hrM B'' (by linarith)).trans ?_
    rw [hcc]; gcongr
  have hBn : ‖B‖ ≤ a8 / 2 := by
    have h1 := norm_hmap_le σ hh hm hj hrM hcc0 hCt
    have h2 : 2 * Lr h ^ 3 * cc ≤ a8 / 4 := by
      have e : 2 * Lr h ^ 3 * cc = (2 * Lr h ^ 3 * a8 / (4 * r0 h rM ^ 2)) * a8 := by rw [hcc]; field_simp
      rw [e]
      have h3 : 2 * Lr h ^ 3 * a8 / (4 * r0 h rM ^ 2) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have : a8 ≤ r0 h rM ^ 2 / (384 * Lr h ^ 6) := by
          have e7 : a7 h rM / 2 = r0 h rM ^ 2 / (384 * Lr h ^ 6) := by unfold a7; field_simp; ring
          linarith
        have h4 : 2 * Lr h ^ 3 * a8 ≤ 2 * Lr h ^ 3 * (r0 h rM ^ 2 / (384 * Lr h ^ 6)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have h5 : 2 * Lr h ^ 3 * (r0 h rM ^ 2 / (384 * Lr h ^ 6)) ≤ r0 h rM ^ 2 := by
          rw [show 2 * Lr h ^ 3 * (r0 h rM ^ 2 / (384 * Lr h ^ 6)) = r0 h rM ^ 2 / (192 * Lr h ^ 3) by
            field_simp; ring]
          exact div_le_self (by positivity) (by nlinarith)
        linarith
      nlinarith
    calc ‖B‖ ≤ ‖B''‖ + ‖σ.hmap Cf‖ := norm_add_le _ _
      _ ≤ a8 / 4 + a8 / 4 := add_le_add hB'' (h1.trans h2)
      _ = a8 / 2 := by ring
  have hBa7 : ‖B‖ ≤ a7 h rM := by linarith
  -- `D̃(B) = C̃(B'')` and `B - hD̃(B) = B''`
  have hD : Cf = Dset σ (a7 h rM) B := by
    refine (coord_linearising_ii σ hh hm hj hrM B hBa7).2 Cf (fun c hc => if_neg hc) fun c hc => ⟨?_, ?_⟩
    · refine (hCt c hc).trans ?_
      have : cc ≤ a8 / 4 := by
        rw [hcc]
        have : a8 / 4 * a8 ≤ a8 / 4 * r0 h rM ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : a8 ≤ a7 h rM := by linarith
          have h7 : a7 h rM ≤ r0 h rM ^ 2 := by
            unfold a7; exact div_le_self (sq_nonneg _) (by nlinarith [one_le_pow₀ (n := 6) hL])
          linarith
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    · rw [hBdef, add_sub_cancel_right]; exact if_pos hc
  have hB'B : B - σ.hmap (Dset σ (a7 h rM) B) = B'' := by rw [← hD, hBdef, add_sub_cancel_right]
  -- `L Q̃ B = 0` on `𝖼'`
  have hLQ : ∀ c ∈ σ.cset, ((2 * h + 1 : ℕ) : ℂ) • σ.Qt B c = 0 := fun c hc => by
    have e1 : σ.Qt B c = σ.Qt B'' c + σ.Qt (σ.hmap Cf) c := by
      simp only [hBdef, CoordSetting.Qt, map_add]
    rw [e1, smul_add, coord_LQt_hmap σ hh hm hj hrM hc, show Cf c = σ.Ct B'' c from if_pos hc]
    have e2 := hF c hc
    simp only [CoordSetting.Qt, CoordSetting.Ct, Ct, e2]
    abel
  -- `B = C B̃` with `B̃ = B` on `𝖻'^*`
  have hsuppB : ∀ ν z, (ν, z) ∉ σ.bset → B ν z = 0 := fun ν z hb => by
    have hcen : (ν, z) ∉ σ.central := fun ⟨c, hc, he⟩ => hb (he ▸ σ.central_mem c hc)
    simp only [hBdef, Pi.add_apply, hsupp ν z hb, hmap_apply_not_central σ Cf hcen, add_zero]
  have hdec := decomp_central σ hrM hh hm hj hsuppB
  have hCm : σ.Cmap (σ.restrictStar B) = B := by
    -- `L Q̃ B = L Q̃ B̃ + μ = 0` on `𝖼'`, so `μ = -L Q̃ B̃` there
    have hk : ∀ c ∈ σ.cset, (((2 * h + 1 : ℕ) : ℂ) • σ.q c) (B (cb h m k j c).1 (cb h m k j c).2) =
        -(((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) := fun c hc => by
      have e := hLQ c hc
      have e0 : ((2 * h + 1 : ℕ) : ℂ) • σ.Qt B c = ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B +
          σ.hmap (fun c => (((2 * h + 1 : ℕ) : ℂ) • σ.q c) (B (cb h m k j c).1 (cb h m k j c).2))) c :=
        congrArg (fun X => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt X c) hdec
      have e3 : σ.Qt (σ.restrictStar B + σ.hmap (fun c => (((2 * h + 1 : ℕ) : ℂ) • σ.q c)
          (B (cb h m k j c).1 (cb h m k j c).2))) c = σ.Qt (σ.restrictStar B) c +
          σ.Qt (σ.hmap (fun c => (((2 * h + 1 : ℕ) : ℂ) • σ.q c) (B (cb h m k j c).1 (cb h m k j c).2))) c := by
        simp only [CoordSetting.Qt, map_add]
      rw [e3, smul_add, coord_LQt_hmap σ hh hm hj hrM hc, e] at e0
      exact eq_neg_of_add_eq_zero_right e0.symm
    have hhm : σ.hmap (fun c => (((2 * h + 1 : ℕ) : ℂ) • σ.q c) (B (cb h m k j c).1 (cb h m k j c).2)) =
        σ.hmap (fun c => -(((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c)) := by
      simp only [CoordSetting.hmap]
      exact Finset.sum_congr rfl fun c hc => by rw [hk c hc]
    have hneg : σ.hmap (fun c => -(((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c)) =
        -σ.hmap (fun c => ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) := by
      simp only [CoordSetting.hmap, map_neg, ← Finset.sum_neg_distrib]
    rw [CoordSetting.Cmap, restrictStar_restrictStar]
    conv_rhs => rw [hdec]
    rw [hhm, hneg, sub_eq_add_neg]
  refine ⟨σ.restrictStar B, (norm_restrictStar_le σ B).trans (by linarith), restrictStar_restrictStar σ B, ?_⟩
  rw [Bprime, hCm, hB'B]

end Surj

/-! ### (F4) `thm:fluctuation-coordinates`(ii) for the fields -/

section Field

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

open Classical in
/-- `B'' = (1/i) log(V_j V^ref⁻¹)` on `𝖻'`, zero elsewhere. -/
def logDev (Vj : Config N (nn h m k j)) : Form1 N (nn h m k j) := fun ν z =>
  if (ν, z) ∈ σ.bset then (1 / Complex.I : ℂ) • LogM ((Vj ν z * (σ.Vref ν z)⁻¹ : GLN) : Mat) else 0

lemma logDev_pos (Vj : Config N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j} (hb : (ν, z) ∈ σ.bset) :
    logDev σ Vj ν z = (1 / Complex.I : ℂ) • LogM ((Vj ν z * (σ.Vref ν z)⁻¹ : GLN) : Mat) := by
  unfold logDev; exact if_pos hb

lemma logDev_neg (Vj : Config N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j} (hb : (ν, z) ∉ σ.bset) :
    logDev σ Vj ν z = 0 := by
  unfold logDev; exact if_neg hb

lemma moveC_logDev {Vj : Config N (nn h m k j)} (hfix : ∀ b ∈ fset σ.cset σ.bset, Vj b.1 b.2 = σ.Vref b.1 b.2)
    (hlog : ∀ b ∈ σ.bset, ‖((Vj b.1 b.2 * (σ.Vref b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1) {ν : Fin 4}
    {z : FineL h m k j} (hb : (ν, z) ∈ σ.bset ∨ (ν, z) ∈ fset σ.cset σ.bset) :
    moveC σ.Vref (logDev σ Vj) ν z = Vj ν z := by
  rcases hb with hb | hb
  · have e : Complex.I • logDev σ Vj ν z = LogM ((Vj ν z * (σ.Vref ν z)⁻¹ : GLN) : Mat) := by
      rw [logDev_pos σ Vj hb, smul_smul, one_div, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
    simp only [moveC]
    rw [e]
    apply Units.ext
    rw [Units.val_mul, expU_val, exp_LogM (hlog _ hb)]
    simp
  · simp only [moveC, logDev_neg σ Vj hb.1, smul_zero, expU_zero, one_mul]
    exact (hfix _ hb).symm

lemma norm_logDev_le {Vj : Config N (nn h m k j)} {a : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ b ∈ σ.bset, ‖(1 / Complex.I : ℂ) • LogM ((Vj b.1 b.2 * (σ.Vref b.1 b.2)⁻¹ : GLN) : Mat)‖ ≤ a) :
    ‖logDev σ Vj‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha).2 fun ν => (pi_norm_le_iff_of_nonneg ha).2 fun z => ?_
  by_cases hb : (ν, z) ∈ σ.bset
  · rw [logDev_pos σ Vj hb]; exact hsmall (ν, z) hb
  · rw [logDev_neg σ Vj hb, norm_zero]; exact ha

/-- Equal averages give the exponent `0`. -/
lemma unitLog_of_avgM_eq {n : ℕ} {V : Config N n} {B : Form1 N n} {y : Site n} {μ : Fin 4}
    (e : avgM (moveC V B) y μ h = avgM V y μ h) : unitLog V B y μ h = 0 := by
  unfold unitLog
  rw [e, mul_inv_cancel, Units.val_one, CoreLean.LogM_one, smul_zero]

lemma unitLog_logDev {Vj : Config N (nn h m k j)} (hfix : ∀ b ∈ fset σ.cset σ.bset, Vj b.1 b.2 = σ.Vref b.1 b.2)
    (hlog : ∀ b ∈ σ.bset, ‖((Vj b.1 b.2 * (σ.Vref b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (havg : ∀ c ∈ σ.cset, avgM Vj (cm h m k j c) c.1 h = avgM σ.Vref (cm h m k j c) c.1 h)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) (hn : 4 * h + 2 ≤ nn h m k j) :
    unitLog σ.Vref (logDev σ Vj) (cm h m k j c) c.1 h = 0 := by
  have hagree : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → moveC σ.Vref (logDev σ Vj) ν z = Vj ν z :=
    fun ν z hbond => by
      by_cases hb : (ν, z) ∈ σ.bset
      · exact moveC_logDev σ hfix hlog (Or.inl hb)
      · exact moveC_logDev σ hfix hlog (Or.inr ⟨hb, c, hc, hbond⟩)
  have e1 := avgM_congrC hn hagree
  exact unitLog_of_avgM_eq (e1.trans (havg c hc))

include hh hm hj

/-- **(F4) `thm:fluctuation-coordinates`(ii), the image, for the fields**: a field `V_j` on `𝖻'`, completed by the
fixed field on `𝖿'`, with the averages of `V^ref` on `𝖼'` and with `‖(1/i)log(V_j(b)V^ref(b)⁻¹)‖ ≤ a₈/4` on `𝖻'`, is
`Ψ(B̃)` for a `B̃` on `𝖻'^*` with `‖B̃‖ ≤ a₈`. -/
theorem fluct_image [NeZero N] (hrM : 0 < rM) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    (ha80 : 0 ≤ a8) (Vj : Config N (nn h m k j))
    (hfix : ∀ b ∈ fset σ.cset σ.bset, Vj b.1 b.2 = σ.Vref b.1 b.2)
    (hlog : ∀ b ∈ σ.bset, ‖((Vj b.1 b.2 * (σ.Vref b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hsmall : ∀ b ∈ σ.bset, ‖(1 / Complex.I : ℂ) • LogM ((Vj b.1 b.2 * (σ.Vref b.1 b.2)⁻¹ : GLN) : Mat)‖ ≤ a8 / 4)
    (havg : ∀ c ∈ σ.cset, avgM Vj (cm h m k j c) c.1 h = avgM σ.Vref (cm h m k j c) c.1 h) :
    ∃ B : Form1 N (nn h m k j), ‖B‖ ≤ a8 ∧ σ.restrictStar B = B ∧
      ∀ ν z, ((ν, z) ∈ σ.bset ∨ (ν, z) ∈ fset σ.cset σ.bset) → Psi σ B ν z = Vj ν z := by
  have hsupp : ∀ ν z, (ν, z) ∉ σ.bset → logDev σ Vj ν z = 0 := fun ν z hb => logDev_neg σ Vj hb
  have hB'' := norm_logDev_le σ (by positivity) hsmall
  have hF : ∀ c ∈ σ.cset, unitLog σ.Vref (logDev σ Vj) (cm h m k j c) c.1 h = 0 := fun c hc =>
    unitLog_logDev σ hfix hlog havg hc (coordBondHyp σ hh hm hj hc).hn
  obtain ⟨B, hB, hBs, hBp⟩ := Bprime_surj σ hh hm hj hrM ha8 ha80 hsupp hB'' hF
  refine ⟨B, hB, hBs, fun ν z hb => ?_⟩
  have e : Psi σ B = moveC σ.Vref (logDev σ Vj) := by rw [Psi, hBp]
  rw [e]
  exact moveC_logDev σ hfix hlog hb

end Field

end RetainedUnit
end CoreLean

end
