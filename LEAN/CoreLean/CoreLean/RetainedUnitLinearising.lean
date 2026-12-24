module

public import CoreLean.RetainedUnitAverageLemma
public import CoreLean.RetainedUnitDecouple
public import CoreLean.UnitLinearising

@[expose] public section

/-!
# `prop:unit-linearising`(i)–(iii) in a setting of the coordinates

BALABAN_CORE.tex (`1936e8b411ec`, line 7639). In a setting of the coordinates `σ` (`CoordSetting`, with the number
`r₀ = r0 h rM` of `lem:unit-average-bond`) the hypothesis of `lem:unit-average-bond` holds at every `c ∈ c'`
(`coordBondHyp`); since `b₀(c')` is a bond of `B¹(c)` only for `c' = c` (`central_bond_unique`), the restriction of
`hD` to the bonds of `B¹(c)` is `δ_c(Lq_c)⁻¹D(c)` (`restrictC_hmap`), and `eq:unit-linearising` decouples into the
equations of `lem:unit-average-bond`(iii) at the single bonds (`coord_Ct_hmap`).

* `Dset σ a B c`: `D̃(B)(c)` for `c ∈ c'`, zero elsewhere;
* `coord_linearising_i`, `coord_linearising_ii`, `coord_linearising_iii`: the parts (i)–(iii);
* `coord_A_mem_lie`: in a real setting the forms `A_c` have values in `𝔤` (the argument of `def:coordinate-setting`).

The forms `B` are forms on all the bonds of `T^{(j)}`, with the supremum norm; the statements for the functions on `b'`
are the cases of the forms which vanish outside `b'`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Restriction to the bonds of `B¹(c)` -/

section Restrict

variable {n : ℕ} [NeZero n] {h : ℕ}

lemma restrictC_sub' (y : Site n) (μ : Fin 4) (X Y : Form1 N n) :
    restrictC y h μ (X - Y) = restrictC y h μ X - restrictC y h μ Y := by
  rw [← restrictCL_apply, map_sub]; rfl

lemma restrictC_deltaB_of_not {y : Site n} {μ : Fin 4} {b : Fin 4 × Site n} (hb : ¬ BondBc y h μ b.1 b.2)
    (Z : Mat) : restrictC y h μ (deltaB b Z) = 0 := by
  funext ν z
  by_cases hbz : BondBc y h μ ν z
  · rw [restrictC_of_bond hbz, deltaB_apply, if_neg]
    · rfl
    · rintro ⟨rfl, rfl⟩; exact hb hbz
  · rw [restrictC_of_not_bond hbz]; rfl

variable {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}

/-- `L(Q̃X)(c)` depends on `X` on the bonds of `B¹(c)` only. -/
lemma LQt_restrictC (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (X : Form1 N n) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h X = ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h (restrictC y h μ X) := by
  rw [← ContinuousLinearMap.smul_apply, ← ContinuousLinearMap.smul_apply, LQt_eq H, fderiv_unitLog_eq H hrM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Tmap_restrictC H]

/-- `L(Q̃ δ_c(Lq_c)⁻¹z)(c) = z`. -/
lemma LQt_iotaC [NeZero N] (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h (iotaC V y μ h z) = z := by
  have hU := (q_unit H hrM).1
  have e : ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h (iotaC V y μ h z) =
      ((((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) * Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h)) z := rfl
  rw [e, Ring.mul_inverse_cancel _ hU]; rfl

/-- `C̃(X - ιz)(c)` depends on `X` on the bonds of `B¹(c)` only. -/
lemma Ct_sub_iotaC_restrict (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (X : Form1 N n) (z : Mat) :
    Ct V (X - iotaC V y μ h z) y μ h = Ct V (restrictC y h μ X - iotaC V y μ h z) y μ h := by
  rw [Ct_restrictC H hrM, restrictC_sub', restrictC_iotaC H]

/-- `D̃(X)(c)` depends on `X` on the bonds of `B¹(c)` only. -/
lemma Dt_restrict (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (a : ℝ) {X X' : Form1 N n}
    (hX : restrictC y h μ X = restrictC y h μ X') : Dt V y μ h a X = Dt V y μ h a X' := by
  have e : ∀ z, Ct V (X - iotaC V y μ h z) y μ h = Ct V (X' - iotaC V y μ h z) y μ h := fun z => by
    rw [Ct_sub_iotaC_restrict H hrM, hX, ← Ct_sub_iotaC_restrict H hrM]
  unfold Dt WalkLocal.retainedDivergenceSelectedFixed
  by_cases hc : ∃! x, ‖x‖ ≤ a ∧ Ct V (X - iotaC V y μ h x) y μ h = x
  · have hc' : ∃! x, ‖x‖ ≤ a ∧ Ct V (X' - iotaC V y μ h x) y μ h = x := by simpa only [e] using hc
    rw [dif_pos hc, dif_pos hc']
    have s1 := Classical.choose_spec hc.exists
    have s2 := Classical.choose_spec hc'.exists
    exact hc.unique s1 ⟨s2.1, by rw [e]; exact s2.2⟩
  · have hc' : ¬ ∃! x, ‖x‖ ≤ a ∧ Ct V (X' - iotaC V y μ h x) y μ h = x := by simpa only [e] using hc
    rw [dif_neg hc, dif_neg hc']

end Restrict

/-! ### The setting -/

variable {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ}

lemma Lr_eq_real (h : ℕ) : Lr h = (2 * h + 1 : ℝ) := by simp only [Lr]; push_cast; ring

/-- At every `c ∈ c'` the hypothesis of `lem:unit-average-bond` holds. -/
lemma coordBondHyp (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    BondHyp G h rM (cm h m k j c) c.1 σ.Vref (σ.u c) (σ.A c) :=
  ⟨CoreLean.MultiscaleAverages.four_mul_add_two_le_nn h m k j hj, σ.u_G c hc, σ.u_cm c hc, σ.A_lieC c hc, by rw [Lr_eq_real]; exact σ.A_small c hc,
    σ.gauge_eq c hc⟩

open Classical in
/-- **`D̃(B)(c)`** in the setting: the solution of `lem:unit-average-bond`(iii) at `c ∈ c'`, zero elsewhere. -/
def Dset (σ : CoordSetting G (r0 h rM) h m k j) (a : ℝ) (B : Form1 N (nn h m k j)) (c : Fin 4 × CoarseL h m k j) :
    Mat :=
  if c ∈ σ.cset then Dt σ.Vref (cm h m k j c) c.1 h a B else 0

section Setting

variable (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

lemma Dset_of_mem {a : ℝ} {B : Form1 N (nn h m k j)} {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    Dset σ a B c = Dt σ.Vref (cm h m k j c) c.1 h a B := if_pos hc

lemma Dset_of_not_mem {a : ℝ} {B : Form1 N (nn h m k j)} {c : Fin 4 × CoarseL h m k j} (hc : c ∉ σ.cset) :
    Dset σ a B c = 0 := if_neg hc

include hh hm hj

/-- **The decoupling**: the restriction of `hD` to the bonds of `B¹(c)` is `δ_c(Lq_c)⁻¹D(c)`. -/
lemma restrictC_hmap {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) (D : Fin 4 × CoarseL h m k j → Mat) :
    restrictC (cm h m k j c) h c.1 (σ.hmap D) = iotaC σ.Vref (cm h m k j c) c.1 h (D c) := by
  classical
  have H := coordBondHyp σ hh hm hj hc
  rw [CoordSetting.hmap, ← restrictCL_apply, map_sum, Finset.sum_eq_single c]
  · rw [restrictCL_apply, restrictC_deltaB_bZero H.hn]; rfl
  · intro c' _ hne
    rw [restrictCL_apply]
    exact restrictC_deltaB_of_not (fun hb => hne (central_bond_unique hh hm hj hb)) _
  · intro hnc; exact absurd hc hnc

/-- `eq:unit-linearising` at `c` is the equation of `lem:unit-average-bond`(iii). -/
lemma coord_Ct_hmap (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) (B : Form1 N (nn h m k j))
    (D : Fin 4 × CoarseL h m k j → Mat) :
    σ.Ct (B - σ.hmap D) c = Ct σ.Vref (B - iotaC σ.Vref (cm h m k j c) c.1 h (D c)) (cm h m k j c) c.1 h := by
  have H := coordBondHyp σ hh hm hj hc
  rw [CoordSetting.Ct, Ct_restrictC H hrM (B - σ.hmap D), restrictC_sub', restrictC_hmap σ hh hm hj hc,
    ← Ct_sub_iotaC_restrict H hrM]

/-- `L(Q̃hD)(c) = D(c)` for `c ∈ c'`. -/
lemma coord_LQt_hmap [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    (D : Fin 4 × CoarseL h m k j → Mat) : ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.hmap D) c = D c := by
  have H := coordBondHyp σ hh hm hj hc
  rw [CoordSetting.Qt, LQt_restrictC H hrM, restrictC_hmap σ hh hm hj hc, LQt_iotaC H hrM]

/-- `‖(hD)(b)‖ ≤ 2L³ max_c ‖D(c)‖`: the central bonds of different bonds are different. -/
lemma coord_hmap_norm [NeZero N] (hrM : 0 < rM) {D : Fin 4 × CoarseL h m k j → Mat} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ c ∈ σ.cset, ‖D c‖ ≤ M) (ν : Fin 4) (z : FineL h m k j) :
    ‖σ.hmap D ν z‖ ≤ 2 * Lr h ^ 3 * M := by
  classical
  have e : σ.hmap D ν z = ∑ c ∈ σ.cset, deltaB (cb h m k j c) (σ.qinv c (D c)) ν z := by
    simp only [CoordSetting.hmap, Finset.sum_apply]
  have hL := Lr_pos h
  by_cases hex : ∃ c ∈ σ.cset, cb h m k j c = (ν, z)
  · obtain ⟨c0, hc0, he⟩ := hex
    have H := coordBondHyp σ hh hm hj hc0
    rw [e, Finset.sum_eq_single c0]
    · rw [deltaB_apply, if_pos (by rw [he]; exact ⟨rfl, rfl⟩)]
      calc ‖σ.qinv c0 (D c0)‖ ≤ ‖σ.qinv c0‖ * ‖D c0‖ := (σ.qinv c0).le_opNorm _
        _ ≤ 2 * Lr h ^ 3 * M := mul_le_mul (q_unit H hrM).2 (hM c0 hc0) (norm_nonneg _) (by positivity)
    · intro c _ hne
      rw [deltaB_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact hne (cb_injective hj ((Prod.ext h1.symm h2.symm).trans he.symm))
    · intro hnc; exact absurd hc0 hnc
  · rw [e, Finset.sum_eq_zero]
    · rw [norm_zero]; positivity
    · intro c hc
      rw [deltaB_apply, if_neg]
      rintro ⟨h1, h2⟩
      exact hex ⟨c, hc, Prod.ext h1.symm h2.symm⟩

/-! ### (i) -/

/-- **`prop:unit-linearising`(i)**, the complex part: at `c ∈ c'`, `q_c = L⁻⁴(I + E_c)Ad_{u_c(z_c)}` with
`‖E_c‖ ≤ 1/4`, `Lq_c` is invertible with `‖(Lq_c)⁻¹‖ ≤ 2L³`, and `‖L(Q̃B)(c)‖ ≤ C_ul‖B‖_∞`. -/
theorem coord_linearising_i [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    σ.q c = (((Lr h ^ 4)⁻¹ : ℝ) : ℂ) • ((1 + Ec (cm h m k j c) c.1 h (σ.A c)) *
      AdL (σ.u c (zc (cm h m k j c) c.1 h))) ∧
    ‖Ec (cm h m k j c) c.1 h (σ.A c)‖ ≤ 1 / 4 ∧
    IsUnit (((2 * h + 1 : ℕ) : ℂ) • σ.q c) ∧ ‖σ.qinv c‖ ≤ 2 * Lr h ^ 3 ∧
    ∀ B : Form1 N (nn h m k j), ‖((2 * h + 1 : ℕ) : ℂ) • σ.Qt B c‖ ≤ Cul h rM * ‖B‖ := by
  have H := coordBondHyp σ hh hm hj hc
  refine ⟨qc_formula H hrM, (Ec_norm H hrM).trans (by norm_num), (q_unit H hrM).1, (q_unit H hrM).2,
    fun B => (LQt_bound H hrM B).trans ?_⟩
  have hr := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have hn := normC_le_norm (h := h) (cm h m k j c) c.1 B
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
  unfold Cul
  rw [div_le_iff₀ hr]
  calc normC (cm h m k j c) h c.1 B ≤ ‖B‖ := hn
    _ ≤ 16 / r0 h rM ^ 2 * ‖B‖ * r0 h rM := by
        rw [show 16 / r0 h rM ^ 2 * ‖B‖ * r0 h rM = 16 / r0 h rM * ‖B‖ by field_simp]
        have : 1 ≤ 16 / r0 h rM := by rw [le_div_iff₀ hr]; linarith
        nlinarith

omit hh hm hj in
/-- In a real setting the forms `A_c` have values in `𝔤`: `e^{iA_c(b)}` lies in `G` within `r_G` of `id`, so that its
logarithm, `iA_c(b)`, lies in `i𝔤`. -/
theorem coord_A_mem_lie (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {ν : Fin 4}
    {z : FineL h m k j} (hb : BondBc (cm h m k j c) h c.1 ν z) : σ.A c ν z ∈ G.lie := by
  have hV : σ.Vref ν z ∈ G.carrier := by
    by_cases hbs : (ν, z) ∈ σ.bset
    · exact hreal (ν, z) (Or.inl hbs)
    · exact hreal (ν, z) (Or.inr ⟨hbs, c, hc, hb⟩)
  have hW : (σ.Vref.gauge (σ.u c)) ν z ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (σ.u_G c hc z hb.1) hV) (G.carrier.inv_mem (σ.u_G c hc _ hb.2))
  rw [σ.gauge_eq c hc ν z hb] at hW
  -- the size of `A_c(b)`
  have hr := r0_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hLr := Lr_mul_r0 h rM
  have hr0M : r0 h rM ≤ rM / 4 := min_le_right _ _
  have hA : ‖σ.A c ν z‖ ≤ r0 h rM ^ 2 / (32 * (2 * h + 1 : ℝ) ^ 3) :=
    (norm_val_le_normC hb _).trans (σ.A_small c hc)
  have hA' : ‖σ.A c ν z‖ ≤ r0 h rM := by
    refine hA.trans ?_
    rw [← Lr_eq_real, div_le_iff₀ (by positivity)]
    have : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
    nlinarith [r0_le_one h rM]
  have hr0 : r0 h rM ≤ 1 / 256 := by nlinarith
  have hr' : 0 < r := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 16 * Lr h)).1 (hrM.trans_le hrMG)
  have hrr : r0 h rM ≤ r / 64 := by
    have h1 : rM ≤ r / 16 := hrMG.trans (div_le_div_of_nonneg_left hr'.le (by norm_num) (by nlinarith))
    linarith
  set X : Mat := Complex.I • σ.A c ν z
  have hX : ‖X‖ = ‖σ.A c ν z‖ := by simp only [X, norm_smul, Complex.norm_I, one_mul]
  have hX1 : ‖X‖ ≤ 1 := by rw [hX]; linarith
  have hexp : ‖exp X - 1‖ ≤ r := by
    have h1 := norm_exp_sub_one_sub_le X hX1
    have h2 : ‖exp X - 1‖ ≤ ‖exp X - 1 - X‖ + ‖X‖ := by
      calc ‖exp X - 1‖ = ‖(exp X - 1 - X) + X‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖X‖ ^ 2 ≤ ‖X‖ := by nlinarith [norm_nonneg X]
    rw [hX] at h1 h2 h3
    linarith
  have hlog := hLog _ hW (by rw [expU_val]; exact hexp)
  have hl2 : ‖X‖ < Real.log 2 := by
    rw [hX]; have := Real.log_two_gt_d9; linarith
  rw [expU_val, LogM_exp hl2] at hlog
  have e : (1 / Complex.I : ℂ) • X = σ.A c ν z := by
    simp only [X, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  rwa [e] at hlog

/-- **`prop:unit-linearising`(i)**, the real part: in a real setting `q_c` maps `𝔤` to itself. -/
theorem coord_linearising_i_real (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) {Z : Mat}
    (hZ : Z ∈ G.lie) : σ.q c Z ∈ G.lie :=
  qc_mem_lie (coordBondHyp σ hh hm hj hc) hG hGc hLog hrM hrMG
    (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hZ

/-! ### (ii) -/

/-- **`prop:unit-linearising`(ii)**, existence and uniqueness: for `‖B‖_∞ ≤ a₇` the function `D̃(B)` on `c'` solves
`eq:unit-linearising` with `‖D̃(B)‖_∞ ≤ a₇`, and it is the only such function on `c'`. -/
theorem coord_linearising_ii [NeZero N] (hrM : 0 < rM) (B : Form1 N (nn h m k j)) (hB : ‖B‖ ≤ a7 h rM) :
    (∀ c ∈ σ.cset, ‖Dset σ (a7 h rM) B c‖ ≤ a7 h rM ∧
      Dset σ (a7 h rM) B c = σ.Ct (B - σ.hmap (Dset σ (a7 h rM) B)) c) ∧
    ∀ D : Fin 4 × CoarseL h m k j → Mat, (∀ c ∉ σ.cset, D c = 0) →
      (∀ c ∈ σ.cset, ‖D c‖ ≤ a7 h rM ∧ D c = σ.Ct (B - σ.hmap D) c) → D = Dset σ (a7 h rM) B := by
  have hBc : ∀ c : Fin 4 × CoarseL h m k j, normC (cm h m k j c) h c.1 B ≤ a7 h rM :=
    fun c => (normC_le_norm _ _ B).trans hB
  refine ⟨fun c hc => ?_, fun D hD0 hD => funext fun c => ?_⟩
  · have H := coordBondHyp σ hh hm hj hc
    obtain ⟨h1, h2⟩ := Dt_spec H hrM B (hBc c)
    rw [coord_Ct_hmap σ hh hm hj hrM hc, Dset_of_mem σ hc]
    exact ⟨h1, h2.symm⟩
  · by_cases hc : c ∈ σ.cset
    · have H := coordBondHyp σ hh hm hj hc
      rw [Dset_of_mem σ hc]
      have hDc : ‖D c‖ ≤ a7 h rM ∧
          Ct σ.Vref (B - iotaC σ.Vref (cm h m k j c) c.1 h (D c)) (cm h m k j c) c.1 h = D c :=
        ⟨(hD c hc).1, by rw [← coord_Ct_hmap σ hh hm hj hrM hc]; exact (hD c hc).2.symm⟩
      exact (fixed_exists H hrM B (hBc c)).1.unique hDc (Dt_spec H hrM B (hBc c))
    · rw [hD0 c hc, Dset_of_not_mem σ hc]

/-- **`prop:unit-linearising`(ii)**, the properties of `D̃`: holomorphic in `B`, and in `A_c` at the fixed `u_c`;
local; bounded by `C_ul‖B‖²_∞`; with the part of the second order `C̃^{(2)}(B)`. -/
theorem coord_linearising_ii_props [NeZero N] (hrM : 0 < rM) :
    (∀ c, AnalyticOnNhd ℂ (fun B => Dset σ (a7 h rM) B c) {B | ‖B‖ < a7 h rM}) ∧
    (∀ c ∈ σ.cset, ∀ B : Form1 N (nn h m k j), ‖B‖ < a7 h rM →
      Dset σ (a7 h rM) B c = Dt (VA (σ.u c) (σ.A c)) (cm h m k j c) c.1 h (a7 h rM) B ∧
      AnalyticAt ℂ (fun p : Form1 N (nn h m k j) × Form1 N (nn h m k j) =>
        Dt (VA (σ.u c) p.1) (cm h m k j c) c.1 h (a7 h rM) p.2) (σ.A c, B)) ∧
    (∀ c ∈ σ.cset, ∀ B B' : Form1 N (nn h m k j),
      restrictC (cm h m k j c) h c.1 B = restrictC (cm h m k j c) h c.1 B' →
        Dset σ (a7 h rM) B c = Dset σ (a7 h rM) B' c) ∧
    (∀ B : Form1 N (nn h m k j), ‖B‖ ≤ a7 h rM → ∀ c, ‖Dset σ (a7 h rM) B c‖ ≤ Cul h rM * ‖B‖ ^ 2) ∧
    (∀ c ∈ σ.cset, ∀ B : Form1 N (nn h m k j), secondPart (fun B' => Dset σ (a7 h rM) B' c) B = σ.Ct2 B c) := by
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  refine ⟨fun c => ?_, fun c hc B hB => ?_, fun c hc B B' hBB => ?_, fun B hB c => ?_, fun c hc B => ?_⟩
  · by_cases hc : c ∈ σ.cset
    · have H := coordBondHyp σ hh hm hj hc
      have e : (fun B => Dset σ (a7 h rM) B c) = Dt σ.Vref (cm h m k j c) c.1 h (a7 h rM) :=
        funext fun B => Dset_of_mem σ hc
      rw [e]
      exact (Dt_analyticOn H hrM).mono fun B hB => lt_of_le_of_lt (normC_le_norm _ _ B) hB
    · have e : (fun B => Dset σ (a7 h rM) B c) = fun _ => 0 := funext fun B => Dset_of_not_mem σ hc
      rw [e]
      exact analyticOnNhd_const
  · have H := coordBondHyp σ hh hm hj hc
    have hBc : normC (cm h m k j c) h c.1 B < a7 h rM := lt_of_le_of_lt (normC_le_norm _ _ B) hB
    exact ⟨(Dset_of_mem σ hc).trans (Dt_congr H.unitLog_eq_VA _ B), Dt_VA_analyticAt hrM H.toVA hBc⟩
  · have H := coordBondHyp σ hh hm hj hc
    rw [Dset_of_mem σ hc, Dset_of_mem σ hc]
    exact Dt_restrict H hrM _ hBB
  · by_cases hc : c ∈ σ.cset
    · have H := coordBondHyp σ hh hm hj hc
      have hn := normC_le_norm (h := h) (cm h m k j c) c.1 B
      rw [Dset_of_mem σ hc]
      refine (Dt_bound H hrM B (hn.trans hB)).trans ?_
      have h0 : 0 ≤ normC (cm h m k j c) h c.1 B := norm_nonneg _
      gcongr
    · rw [Dset_of_not_mem σ hc, norm_zero]; positivity
  · have H := coordBondHyp σ hh hm hj hc
    have e : (fun B' => Dset σ (a7 h rM) B' c) = Dt σ.Vref (cm h m k j c) c.1 h (a7 h rM) :=
      funext fun B => Dset_of_mem σ hc
    rw [e]
    exact Dt_secondPart H hrM B

/-- **`prop:unit-linearising`(ii)**, the reality: in a real setting `D̃(B)` has values in `𝔤` for `B` with values in
`𝔤`. -/
theorem coord_linearising_ii_real [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie)
    (hB : ‖B‖ ≤ a7 h rM) (c : Fin 4 × CoarseL h m k j) : Dset σ (a7 h rM) B c ∈ G.lie := by
  by_cases hc : c ∈ σ.cset
  · rw [Dset_of_mem σ hc]
    exact Dt_mem_lie (coordBondHyp σ hh hm hj hc) hG hGc hLog hrM hrMG
      (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hBg ((normC_le_norm _ _ B).trans hB)
  · rw [Dset_of_not_mem σ hc]; exact G.zero_mem_lie

/-- **`prop:unit-linearising`(i), (ii), the values in `𝔤^c`**: `L(Q̃B)(c)` and `q_c` preserve `𝔤^c`, and `D̃(B)` has
values in `𝔤^c` for `B` with values in `𝔤^c` (`lem:unit-average-bond`(iv), core `51ed4c202745`). -/
theorem coord_linearising_lieC [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) :
    (∀ c ∈ σ.cset, ∀ B : Form1 N (nn h m k j), (∀ ν z, B ν z ∈ G.lieC) →
      ((2 * h + 1 : ℕ) : ℂ) • σ.Qt B c ∈ G.lieC) ∧
    (∀ c ∈ σ.cset, ∀ Z : Mat, Z ∈ G.lieC → σ.q c Z ∈ G.lieC) ∧
    (∀ B : Form1 N (nn h m k j), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a7 h rM → ∀ c, Dset σ (a7 h rM) B c ∈ G.lieC) := by
  refine ⟨fun c hc B hB => LQt_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hB,
    fun c hc Z hZ => qc_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hZ, fun B hB hBs c => ?_⟩
  by_cases hc : c ∈ σ.cset
  · rw [Dset_of_mem σ hc]
    exact Dt_mem_lieC (coordBondHyp σ hh hm hj hc) hG hGc hr hLog hrM hB ((normC_le_norm _ _ B).trans hBs)
  · rw [Dset_of_not_mem σ hc]; exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-! ### (iii) -/

/-- **`prop:unit-linearising`(iii)**: `B ↦ B' = B - hD̃(B)` satisfies `LQ̃B' + C̃(B') = LQ̃B` on `c'`, is injective on
the ball `‖B‖_∞ ≤ a₇`, and its image contains the ball `‖B'‖_∞ ≤ a₇/2`. -/
theorem coord_linearising_iii [NeZero N] (hrM : 0 < rM) :
    (∀ B : Form1 N (nn h m k j), ‖B‖ ≤ a7 h rM → ∀ c ∈ σ.cset,
      ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (B - σ.hmap (Dset σ (a7 h rM) B)) c +
        σ.Ct (B - σ.hmap (Dset σ (a7 h rM) B)) c = ((2 * h + 1 : ℕ) : ℂ) • σ.Qt B c) ∧
    (∀ B₁ B₂ : Form1 N (nn h m k j), ‖B₁‖ ≤ a7 h rM → ‖B₂‖ ≤ a7 h rM →
      B₁ - σ.hmap (Dset σ (a7 h rM) B₁) = B₂ - σ.hmap (Dset σ (a7 h rM) B₂) → B₁ = B₂) ∧
    (∀ B' : Form1 N (nn h m k j), ‖B'‖ ≤ a7 h rM / 2 →
      ∃ B : Form1 N (nn h m k j), ‖B‖ ≤ a7 h rM ∧ B - σ.hmap (Dset σ (a7 h rM) B) = B') := by
  have ha := a7_pos (h := h) hrM
  have hr := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have hL := Lr_ge_one h
  refine ⟨fun B hB c hc => ?_, fun B₁ B₂ hB₁ hB₂ he => ?_, fun B' hB' => ?_⟩
  · obtain ⟨hspec, -⟩ := coord_linearising_ii σ hh hm hj hrM B hB
    have h1 : σ.Qt (B - σ.hmap (Dset σ (a7 h rM) B)) c =
        σ.Qt B c - σ.Qt (σ.hmap (Dset σ (a7 h rM) B)) c := by
      simp only [CoordSetting.Qt, map_sub]
    rw [← (hspec c hc).2, h1, smul_sub, coord_LQt_hmap σ hh hm hj hrM hc]
    abel
  · have hD : Dset σ (a7 h rM) B₁ = Dset σ (a7 h rM) B₂ := by
      funext c
      by_cases hc : c ∈ σ.cset
      · rw [((coord_linearising_ii σ hh hm hj hrM B₁ hB₁).1 c hc).2,
          ((coord_linearising_ii σ hh hm hj hrM B₂ hB₂).1 c hc).2, he]
      · rw [Dset_of_not_mem σ hc, Dset_of_not_mem σ hc]
    rw [← sub_add_cancel B₁ (σ.hmap (Dset σ (a7 h rM) B₁)), he, hD, sub_add_cancel]
  · classical
    set Cf : Fin 4 × CoarseL h m k j → Mat := fun c => if c ∈ σ.cset then σ.Ct B' c else 0 with hCf
    set cc : ℝ := 4 * (r0 h rM ^ 2 / (192 * Lr h ^ 6) / 2) ^ 2 / r0 h rM ^ 2 with hcc
    have hcc0 : 0 ≤ cc := by positivity
    have hB'c : ∀ c : Fin 4 × CoarseL h m k j, normC (cm h m k j c) h c.1 B' ≤ a7 h rM / 2 :=
      fun c => (normC_le_norm _ _ B').trans hB'
    have hCt : ∀ c ∈ σ.cset, ‖σ.Ct B' c‖ ≤ cc := fun c hc => by
      have H := coordBondHyp σ hh hm hj hc
      have h7 := a7_le_r0 H hrM
      have hn0 : 0 ≤ normC (cm h m k j c) h c.1 B' := norm_nonneg _
      refine (Ct_bound H hrM B' (by linarith [hB'c c])).trans ?_
      rw [hcc]
      have : normC (cm h m k j c) h c.1 B' ≤ r0 h rM ^ 2 / (192 * Lr h ^ 6) / 2 := hB'c c
      gcongr
    have hCfb : ∀ c ∈ σ.cset, ‖Cf c‖ ≤ cc := fun c hc => by
      rw [show Cf c = σ.Ct B' c from if_pos hc]; exact hCt c hc
    -- the bounds of `surjective_bounds`
    have hbd : ∀ ν z, ‖(B' + σ.hmap Cf) ν z‖ ≤ a7 h rM ∧ cc ≤ a7 h rM := fun ν z => by
      have h1 : ‖(B' + σ.hmap Cf) ν z‖ ≤ r0 h rM ^ 2 / (192 * Lr h ^ 6) / 2 + 2 * Lr h ^ 3 * cc := by
        have hb1 : ‖B' ν z‖ ≤ ‖B'‖ := (norm_le_pi_norm (B' ν) z).trans (norm_le_pi_norm B' ν)
        have hb2 := coord_hmap_norm σ hh hm hj hrM hcc0 hCfb ν z
        calc ‖(B' + σ.hmap Cf) ν z‖ = ‖B' ν z + σ.hmap Cf ν z‖ := rfl
          _ ≤ ‖B' ν z‖ + ‖σ.hmap Cf ν z‖ := norm_add_le _ _
          _ ≤ _ := by unfold a7 at hB'; linarith
      obtain ⟨hc1, hc2⟩ := UnitLinearising.surjective_bounds hL hr hr1 h1 le_rfl
      exact ⟨hc2, hc1⟩
    have hBn : ‖B' + σ.hmap Cf‖ ≤ a7 h rM :=
      (pi_norm_le_iff_of_nonneg ha.le).2 fun ν => (pi_norm_le_iff_of_nonneg ha.le).2 fun z => (hbd ν z).1
    have hcca : cc ≤ a7 h rM := (hbd 0 0).2
    refine ⟨B' + σ.hmap Cf, hBn, ?_⟩
    have hD : Cf = Dset σ (a7 h rM) (B' + σ.hmap Cf) := by
      refine (coord_linearising_ii σ hh hm hj hrM _ hBn).2 Cf (fun c hc => if_neg hc)
        fun c hc => ⟨(hCfb c hc).trans hcca, ?_⟩
      rw [add_sub_cancel_right]; exact if_pos hc
    rw [← hD, add_sub_cancel_right]

end Setting

end RetainedUnit
end CoreLean

end
