module

public import CoreLean.RemJcGauge
public import CoreLean.UnitLatticeIVIsoPairs
public import CoreLean.UnitLatticeIIIPos
public import CoreLean.UnitFormData
public import CoreLean.CurrentIso
public import CoreLean.RemP
public import CoreLean.RetainedHaarHolo

@[expose] public section

/-! # The coordinates of the fluctuation integral under the isometries of the torus

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance". For an isometry `r` of the torus and settings `σ`, `σ'`
of the bonds at `V` and `rV`:
* the loops of a bond at `e^{iX}V` are within `¼` of `id` for `‖X‖_c ≤ r₀` (`loops_moveC`), so that
  `(1/i)log(M(e^{iB}V)M(V)⁻¹)` and `C̃` are transported on the whole ball (`unitLog_config_neg_at`, `Ct_config_neg_at`);
* `D̃` is transported, being the unique solution of its equation (`Dt_config`, `Dt_config_neg`, `Dset_config`), and so is
  `B' = CB̃ − hD̃(CB̃)` (`Bprime_config`);
* `K_c` is conjugated and `J_c` is invariant (`Kc_config`, `Jc_config`);
* `det φ(ad_X)` is even on `𝔤` near `0` (`detC_neg`), and the sum of the terms `log σ(B'(b))/σ₀` is invariant
  (`sum_detC_config`);
* the gauge-fixing function is invariant (`gaugeFix_config`). -/

open Matrix Filter Topology Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The loops of a bond at `e^{iX}V`** are within `¼` of `id` for `‖X‖_c ≤ r₀`. -/
theorem loops_moveC {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
    {u : Site n → GLN} {A : Form1 N n} (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) {X : Form1 N n}
    (hX : normC y h μ X ≤ r0 h rM) (x : Pts h) (Γ Γ' : Ords (offP h x)) :
    ‖(((moveC V X).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) :
      Mat) - 1‖ < 1 / 4 := by
  have e2 := hol_lpath_gauge (moveC V X) u y μ h x Γ Γ'
  rw [H.u0, one_mul, _root_.inv_one, mul_one] at e2
  have e3 := RetainedAdmissiblePair.hol_lpath_congr_on_box H.hn (y := y) (μ := μ)
    (V := (moveC V X).gauge u) (W := W2 (restrictC y h μ A) (Tmap y μ h u X)) (fun ν z hbx => by
      rw [← moveC_gauge]
      simp only [W2, moveC, oneC, Tmap_apply, restrictC_of_bond hbx, H.gauge ν z hbx, mul_one]) x Γ Γ'
  rw [← e2, e3]
  have hs := pair_small (h := h) (norm_A0_lt H hrM).le ((norm_Tmap H X).le.trans hX)
  refine ((avgM_W2_lin (h := h) y μ _ _ hs).1 x Γ Γ').trans_lt ?_
  linarith only [hs]

/-- The loops at `V` itself. -/
theorem loops_self {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
    {u : Site n → GLN} {A : Form1 N n} (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (x : Pts h) (Γ Γ' : Ords (offP h x)) :
    ‖((V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) :
      Mat) - 1‖ < 1 / 4 := by
  have h0 : normC y h μ (0 : Form1 N n) ≤ r0 h rM :=
    (normC_le_norm y μ _).trans (by rw [norm_zero]; exact (r0_pos hrM).le)
  have h1 := loops_moveC H hrM h0 x Γ Γ'
  rwa [moveC_zero] at h1

/-- **`det φ(ad_X)` is even** on `𝔤` near `0`: `σ` is, and `σ = σ₀ det φ(ad)` there. -/
theorem detC_neg [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ Z ∈ G.lie, ‖Z‖ < r → detC hG (-Z) = detC hG Z := by
  haveI := compactSpace_carrier G hGc
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  obtain ⟨r, hr, H⟩ := haarDensity_near_zero hG hGc
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min r (Real.log 2), lt_min hr hl2, fun Z hZ hZn => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : ↥(lieSub hG), (X : Mat) = Z := ⟨⟨Z, hZ⟩, rfl⟩
  have h0 : 0 < haarDensity hG hGc 0 := (expChart hG hGc).density_zero_pos (WilsonLoop.haar G) (volG hG)
  obtain ⟨h1, -, e1⟩ := H X (hZn.trans_le (min_le_left _ _))
  obtain ⟨h2, -, e2⟩ := H (-X) (by
    show ‖-(X : Mat)‖ < r
    rw [norm_neg]
    exact hZn.trans_le (min_le_left _ _))
  have h3 := haarDensity_neg hG hGc (X := X) (hZn.trans_le (min_le_right _ _))
  rw [e1, e2] at h3
  have h4 := mul_left_cancel₀ h0.ne' h3
  show detC hG ((-X : ↥(lieSub hG)) : Mat) = _
  rw [detC_lie hG (-X) h2, detC_lie hG X h1, h4]

end RetainedUnit

namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex RetainedUnit RetainedGauge MultiscaleAverages RelativeAverage AxialReference
  LatticePaths AverageHolo BlockPaths WalkLocal

variable {N : ℕ} (P : SignedPerm)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### One bond in a reflected direction -/

section Bond

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] {t y : Site n} {V : Config N n} {μ : Fin 4} {h : ℕ} {rM : ℝ}
  {u u' : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A A' : Form1 N n}

/-- **`(1/i)log(M(e^{iB}V)M(V)⁻¹)` at a bond in a reflected direction** for `‖B‖_c < r₀`. -/
theorem unitLog_config_neg_at (hf : P.neg μ = true) (H : BondHyp G h rM y μ V u A)
    (H' : BondHyp G h rM (P.cNeg t y μ h) (P.σ μ) (P.config t V) u' A') (hrM : 0 < rM) {B : Form1 N n}
    (hB : normC y h μ B < r0 h rM) (hB' : normC (P.cNeg t y μ h) h (P.σ μ) (RetainedUnit.isoForm P t V B) ≤ r0 h rM) :
    RetainedUnit.unitLog (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
      -Ad (avgM V y μ h)⁻¹ (RetainedUnit.unitLog V B y μ h) := by
  have hMB := P.avgM_config_neg t y (moveC V B) μ h hf fun x Γ Γ' => by
    rw [moveC_config]; exact (loops_moveC H' hrM hB' x Γ Γ').le
  have hM0 := P.avgM_config_neg t y V μ h hf fun x Γ Γ' => (loops_self H' hrM x Γ Γ').le
  have hW := matrix_bound H hrM B hB
  have key : (((avgM (moveC V B) y μ h)⁻¹ * avgM V y μ h : GLN) : Mat) =
      Ad (avgM V y μ h)⁻¹ ((((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹)⁻¹ : GLN)) : Mat) := by
    generalize avgM (moveC V B) y μ h = a
    generalize avgM V y μ h = b
    rw [Ad, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val (by group)
  unfold RetainedUnit.unitLog
  rw [← moveC_config, hMB, hM0, inv_inv, key, CoreLean.LogM_Ad, LogM_inv hW, Ad_neg, smul_neg, ← Ad_smul]

/-- **`C̃` at a bond in a reflected direction** for `‖B‖_c < r₀`. -/
theorem Ct_config_neg_at (hf : P.neg μ = true) (H : BondHyp G h rM y μ V u A)
    (H' : BondHyp G h rM (P.cNeg t y μ h) (P.σ μ) (P.config t V) u' A') (hrM : 0 < rM) {B : Form1 N n}
    (hB : normC y h μ B < r0 h rM) (hB' : normC (P.cNeg t y μ h) h (P.σ μ) (RetainedUnit.isoForm P t V B) ≤ r0 h rM) :
    RetainedUnit.Ct (P.config t V) (RetainedUnit.isoForm P t V B) (P.cNeg t y μ h) (P.σ μ) h =
      -Ad (avgM V y μ h)⁻¹ (RetainedUnit.Ct V B y μ h) := by
  unfold RetainedUnit.Ct
  have hQ := P.Qt_config_neg t y V μ h hf (fun x Γ Γ' => loops_self H' hrM x Γ Γ') B
  rw [P.unitLog_config_neg_at hf H H' hrM hB hB', hQ, Ad_sub, Ad_smul, smul_neg, sub_neg_eq_add, neg_sub, sub_eq_neg_add]

/-- The lift `δ_c(Lq_c)⁻¹` at a bond in a reflected direction. -/
lemma iotaC_config_neg (hf : P.neg μ = true) (H' : BondHyp G h rM (P.cNeg t y μ h) (P.σ μ) (P.config t V) u' A')
    (hrM : 0 < rM) (z : Mat) :
    RetainedUnit.isoForm P t V (iotaC V y μ h z) =
      iotaC (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (-Ad (avgM V y μ h)⁻¹ z) := by
  unfold iotaC
  have hq := P.qinv_config_neg t y V μ h hf (fun x Γ Γ' => loops_self H' hrM x Γ Γ') z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hq,
    P.isoForm_deltaB_neg t V (bZero y μ h) hf, P.bZero_config_neg t y μ h hf]
  rfl

/-- The lift at a bond in a direction which is not reflected. -/
lemma iotaC_config (hf : P.neg μ = false) (z : Mat) :
    RetainedUnit.isoForm P t V (iotaC V y μ h z) = iotaC (P.config t V) (P.apply y + t) (P.σ μ) h z := by
  unfold iotaC
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, P.qinv_config t y V μ h hf,
    P.isoForm_deltaB_pos t V (bZero y μ h) hf, P.bZero_config t y μ h hf]

/-- **`D̃` at a bond in a direction which is not reflected**: the solution of the transported equation is unique. -/
theorem Dt_config [NeZero N] (hf : P.neg μ = false) (H : BondHyp G h rM y μ V u A)
    (H' : BondHyp G h rM (P.apply y + t) (P.σ μ) (P.config t V) u' A') (hrM : 0 < rM) {B : Form1 N n}
    (hB : normC y h μ B ≤ a7 h rM) (hB' : normC (P.apply y + t) h (P.σ μ) (RetainedUnit.isoForm P t V B) ≤ a7 h rM) :
    Dt (P.config t V) (P.apply y + t) (P.σ μ) h (a7 h rM) (RetainedUnit.isoForm P t V B) = Dt V y μ h (a7 h rM) B := by
  obtain ⟨h1, h2⟩ := Dt_spec H hrM B hB
  refine (fixed_exists H' hrM _ hB').1.unique (Dt_spec H' hrM _ hB') ⟨h1, ?_⟩
  rw [← P.iotaC_config hf, ← isoFormL_apply, ← isoFormL_apply, ← map_sub, isoFormL_apply, P.Ct_config t y V μ h hf]
  exact h2

/-- **`D̃` at a bond in a reflected direction.** -/
theorem Dt_config_neg [NeZero N] (hf : P.neg μ = true) (H : BondHyp G h rM y μ V u A)
    (H' : BondHyp G h rM (P.cNeg t y μ h) (P.σ μ) (P.config t V) u' A') (hrM : 0 < rM) (hM : avgM V y μ h ∈ G.carrier)
    {B : Form1 N n} (hB : normC y h μ B ≤ a7 h rM)
    (hB' : normC (P.cNeg t y μ h) h (P.σ μ) (RetainedUnit.isoForm P t V B) ≤ a7 h rM) :
    Dt (P.config t V) (P.cNeg t y μ h) (P.σ μ) h (a7 h rM) (RetainedUnit.isoForm P t V B) =
      -Ad (avgM V y μ h)⁻¹ (Dt V y μ h (a7 h rM) B) := by
  have hr := r0_pos (h := h) hrM
  obtain ⟨h1, h2⟩ := Dt_spec H hrM B hB
  have h3 : ‖-Ad (avgM V y μ h)⁻¹ (Dt V y μ h (a7 h rM) B)‖ ≤ a7 h rM := by
    rw [norm_neg, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hM)]
    exact h1
  refine (fixed_exists H' hrM _ hB').1.unique (Dt_spec H' hrM _ hB') ⟨h3, ?_⟩
  obtain ⟨a1, a2, a3⟩ := arg_small H hrM hB h1
  obtain ⟨b1, b2, b3⟩ := arg_small H' hrM hB' h3
  have e : RetainedUnit.isoForm P t V B - iotaC (P.config t V) (P.cNeg t y μ h) (P.σ μ) h
      (-Ad (avgM V y μ h)⁻¹ (Dt V y μ h (a7 h rM) B)) =
        RetainedUnit.isoForm P t V (B - iotaC V y μ h (Dt V y μ h (a7 h rM) B)) := by
    rw [← P.iotaC_config_neg hf H' hrM, ← isoFormL_apply, ← isoFormL_apply, ← map_sub, isoFormL_apply]
  rw [e] at b1 ⊢
  rw [P.Ct_config_neg_at hf H H' hrM (by linarith only [a1, a2, a3, hr]) (by linarith only [b1, b2, b3, hr]), h2]

end Bond

/-! ### The settings at `V` and `rV` -/

/-- The first component of the image of a bond. -/
lemma bondImg_fst {n : ℕ} (t : Site n) (b : Fin 4 × Site n) : (P.bondImg t b).1 = P.σ b.1 := by
  unfold bondImg; split_ifs <;> rfl

/-- The transport of a form at a configuration with values in `G` does not increase the norm. -/
lemma norm_isoForm_le' [NeZero N] {G : GaugeGroup N} {n : ℕ} [NeZero n] (t : Site n) {V : Config N n}
    (hV : ∀ μ x, V μ x ∈ G.carrier) (B : Form1 N n) : ‖RetainedUnit.isoForm P t V B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z =>
    P.norm_isoForm_le t hV (fun μ x => (norm_le_pi_norm (B μ) x).trans (norm_le_pi_norm B μ)) ν z

/-- The transport of a form with values in `𝔤` at a configuration with values in `G` has values in `𝔤`. -/
lemma isoForm_lie [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] (t : Site n) {V : Config N n}
    (hV : ∀ μ x, V μ x ∈ G.carrier) {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (x : Site n) :
    RetainedUnit.isoForm P t V B μ x ∈ G.lie := by
  obtain ⟨b, hb⟩ := (P.bondEquiv t).surjective (μ, x)
  replace hb : P.bondImg t b = (μ, x) := hb
  have h1 := P.isoForm_at_bondImg t V B b
  rw [hb] at h1
  rw [h1]
  split_ifs
  · exact (G.lieSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hV _ _)) (hB _ _))
  · exact hB _ _

/-- **Two settings of the bonds of a step at `V` and `rV`**: the sets `𝖼(𝒪)`, `𝖻(𝒪)`, and `V`, `M(V)` with values in `G`. -/
structure SettingsIso {G : GaugeGroup N} (S : SeqDom) (n : ℕ) (t : Site (SequenceAverages.N0 S)) {rM : ℝ}
    (σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) : Prop where
  hn : n < S.k
  ht : S.ef t ∈ S.TL (n + 1)
  hΩ : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i
  Vref : σ'.Vref = P.config (levelTrans S n t) σ.Vref
  cset : σ.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n)
  cset' : σ'.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n)
  bset : ∀ b, b ∈ σ.bset ↔ b ∈ RetainedUnit.bO S n
  bset' : ∀ b, b ∈ σ'.bset ↔ b ∈ RetainedUnit.bO S n
  VG : ∀ μ x, σ.Vref μ x ∈ G.carrier
  MG : ∀ c ∈ RetainedUnit.cO S n, avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S) ∈ G.carrier
  hh : 1 ≤ hS S
  rM_pos : 0 < rM

namespace SettingsIso

variable {P} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {t : Site (SequenceAverages.N0 S)} {rM : ℝ}
  {σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (I : P.SettingsIso S n t σ σ')

/-- The image of a coarse bond. -/
local notation "rc" => P.bondImg (levelTrans S (n + 1) t)

/-- The image of a fine bond. -/
local notation "rb" => P.bondImg (levelTrans S n t)

/-- The transport of the forms. -/
local notation "τ" => RetainedUnit.isoForm P (levelTrans S n t) σ.Vref

include I

lemma mem {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) : c ∈ σ.cset := by
  rw [I.cset]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩

lemma mem' {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) : rc c ∈ σ'.cset := by
  rw [I.cset']
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (P.cO_iso S I.hn t I.ht I.hΩ c).2 hc⟩

lemma hyp {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) :
    BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 σ.Vref (σ.u c) (σ.A c) :=
  coordBondHyp σ I.hh S.one_le_mT I.hn (I.mem hc)

lemma hyp_pos {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) (hf : P.neg c.1 = false) :
    BondHyp G (hS S) rM (P.apply (RetainedUnit.cm (hS S) S.mT S.k n c) + levelTrans S n t) (P.σ c.1)
      (P.config (levelTrans S n t) σ.Vref) (σ'.u (rc c)) (σ'.A (rc c)) := by
  have h := coordBondHyp σ' I.hh S.one_le_mT I.hn (I.mem' hc)
  rw [P.cm_bondImg S I.hn t I.ht c, P.bondImg_fst, I.Vref] at h
  simpa only [hf, Bool.false_eq_true, ↓reduceIte] using h

lemma hyp_neg {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) (hf : P.neg c.1 = true) :
    BondHyp G (hS S) rM (P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S)) (P.σ c.1)
      (P.config (levelTrans S n t) σ.Vref) (σ'.u (rc c)) (σ'.A (rc c)) := by
  have h := coordBondHyp σ' I.hh S.one_le_mT I.hn (I.mem' hc)
  rw [P.cm_bondImg S I.hn t I.ht c, P.bondImg_fst, I.Vref] at h
  simpa only [hf, ↓reduceIte] using h

lemma loops : ∀ c ∈ RetainedUnit.cO S n, P.neg c.1 = true → ∀ x Γ Γ',
    ‖(((P.config (levelTrans S n t) σ.Vref).hol (lpath (P.cNeg (levelTrans S n t) (RetainedUnit.cm (hS S) S.mT S.k n c)
      c.1 (hS S)) (P.σ c.1) (2 * hS S + 1) (offP (hS S)) (ordG (hS S)) x Γ Γ') : GLN) : Mat) - 1‖ < 1 / 4 :=
  fun _ hc hf => loops_self (I.hyp_neg hc hf) I.rM_pos

/-- **`D̃` is transported.** -/
theorem Dset_config {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ ≤ a7 (hS S) rM) {c : Fin 4 × CoarseL (hS S) S.mT S.k n}
    (hc : c ∈ RetainedUnit.cO S n) :
    Dset σ' (a7 (hS S) rM) (τ B) (rc c) =
      if P.neg c.1 then -Ad (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹ (Dset σ (a7 (hS S) rM) B c)
      else Dset σ (a7 (hS S) rM) B c := by
  have hB' : ‖τ B‖ ≤ a7 (hS S) rM := (P.norm_isoForm_le' _ I.VG B).trans hB
  rw [Dset_of_mem σ' (I.mem' hc), Dset_of_mem σ (I.mem hc), P.cm_bondImg S I.hn t I.ht c, P.bondImg_fst, I.Vref]
  cases hf : P.neg c.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact P.Dt_config hf (I.hyp hc) (I.hyp_pos hc hf) I.rM_pos ((normC_le_norm _ _ _).trans hB) ((normC_le_norm _ _ _).trans hB')
  · simp only [↓reduceIte]
    exact P.Dt_config_neg hf (I.hyp hc) (I.hyp_neg hc hf) I.rM_pos (I.MG c hc) ((normC_le_norm _ _ _).trans hB)
      ((normC_le_norm _ _ _).trans hB')

lemma mem_bStar {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ RetainedUnit.bStarO S n) : b ∈ σ.bStar := by
  refine ⟨(I.bset b).2 hb.1, fun ⟨c, hc, e⟩ => hb.2 ⟨c, ?_, e⟩⟩
  rw [I.cset] at hc
  exact (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2

lemma mem_bStar' {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ RetainedUnit.bStarO S n) : b ∈ σ'.bStar := by
  refine ⟨(I.bset' b).2 hb.1, fun ⟨c, hc, e⟩ => hb.2 ⟨c, ?_, e⟩⟩
  rw [I.cset'] at hc
  exact (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2

omit I in
/-- A transported form vanishes at the image of a bond where the form vanishes. -/
lemma tau_zero {B : Form1 N (nn (hS S) S.mT S.k n)} {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (h : B b.1 b.2 = 0) :
    τ B (rb b).1 (rb b).2 = 0 := by
  rw [P.isoForm_at_bondImg, h]
  split_ifs
  · simp [Ad]
  · rfl

/-- **`C` is transported** on the forms on `𝖻^*(𝒪)`. -/
theorem Cmap_config {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ z, (μ, z) ∉ RetainedUnit.bStarO S n → B μ z = 0) :
    σ'.Cmap (τ B) = τ (σ.Cmap B) := by
  have hB' : ∀ μ z, (μ, z) ∉ RetainedUnit.bStarO S n → τ B μ z = 0 := fun μ z h => by
    obtain ⟨b, hb⟩ := (P.bondEquiv (levelTrans S n t)).surjective (μ, z)
    replace hb : rb b = (μ, z) := hb
    have h1 : b ∉ RetainedUnit.bStarO S n := fun h' => h (hb ▸ (P.bStarO_iso S I.hn t I.ht I.hΩ b).2 h')
    have h2 := tau_zero (σ := σ) (t := t) (P := P) (hB b.1 b.2 h1)
    rwa [hb] at h2
  rw [WalkFamilies.Cmap_eq_CmapV_of σ' I.cset' (fun b hb => I.mem_bStar' hb) _ hB', WalkFamilies.Cmap_eq_CmapV_of σ I.cset (fun b hb => I.mem_bStar hb) _ hB,
    I.Vref]
  exact P.CmapV_config S I.hn t I.ht I.hΩ σ.Vref I.loops B

/-- **`h` is transported.** -/
theorem hmap_config {D D' : Fin 4 × CoarseL (hS S) S.mT S.k n → Mat}
    (hD : ∀ c ∈ RetainedUnit.cO S n, D' (rc c) =
      if P.neg c.1 then -Ad (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹ (D c) else D c) :
    σ'.hmap D' = τ (σ.hmap D) := by
  rw [hmap_eq_hmapV σ' I.cset', hmap_eq_hmapV σ I.cset, I.Vref]
  exact P.hmapV_config S I.hn t I.ht I.hΩ σ.Vref D D' I.loops hD

/-- **`B' = CB̃ − hD̃(CB̃)` is transported.** -/
theorem Bprime_config {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ μ z, (μ, z) ∉ RetainedUnit.bStarO S n → B μ z = 0)
    (hC : ‖σ.Cmap B‖ ≤ a7 (hS S) rM) : Bprime σ' (τ B) = τ (Bprime σ B) := by
  unfold Bprime
  rw [I.Cmap_config hB, I.hmap_config (D := Dset σ (a7 (hS S) rM) (σ.Cmap B)) fun c hc => I.Dset_config hC hc]
  exact (map_sub (P.isoFormL (levelTrans S n t) σ.Vref) _ _).symm

/-! ### The Jacobian -/

/-- `K_c` at the image of a bond in a direction which is not reflected. -/
lemma Kc_config_pos {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < a7 (hS S) rM) {c : Fin 4 × CoarseL (hS S) S.mT S.k n}
    (hc : c ∈ RetainedUnit.cO S n) (hf : P.neg c.1 = false) : Kc σ' (τ B) (rc c) = Kc σ B c := by
  have hK : HasFDerivAt (fun Y : Mat => Dset σ (a7 (hS S) rM) (B + deltaB (RetainedUnit.cb (hS S) S.mT S.k n c) Y) c)
      (Kc σ B c) 0 := hasFDerivAt_D σ I.hh S.one_le_mT I.hn I.rM_pos c hB
  refine (hK.congr_of_eventuallyEq ?_).fderiv
  have hev : ∀ᶠ Y in 𝓝 (0 : Mat), ‖Y‖ < a7 (hS S) rM - ‖B‖ :=
    (continuous_norm.tendsto (0 : Mat)).eventually (gt_mem_nhds (by rw [norm_zero]; linarith only [hB]))
  filter_upwards [hev] with Y hY
  have e : τ B + deltaB (RetainedUnit.cb (hS S) S.mT S.k n (rc c)) Y = τ (B + deltaB (RetainedUnit.cb (hS S) S.mT S.k n c) Y) := by
    rw [← isoFormL_apply, ← isoFormL_apply, map_add, isoFormL_apply, isoFormL_apply, P.isoForm_deltaB, P.cb_bondImg S I.hn t I.ht,
      show P.neg (RetainedUnit.cb (hS S) S.mT S.k n c).1 = false from hf]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have hn : ‖B + deltaB (RetainedUnit.cb (hS S) S.mT S.k n c) Y‖ ≤ a7 (hS S) rM :=
    (norm_add_le _ _).trans (by linarith only [hY, norm_deltaB_le (N := N) (RetainedUnit.cb (hS S) S.mT S.k n c) Y])
  rw [e, I.Dset_config hn hc, hf]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- `K_c` at the image of a bond in a reflected direction. -/
lemma Kc_config_neg {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < a7 (hS S) rM) {c : Fin 4 × CoarseL (hS S) S.mT S.k n}
    (hc : c ∈ RetainedUnit.cO S n) (hf : P.neg c.1 = true) :
    Kc σ' (τ B) (rc c) = (negAdL (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹).comp
      ((Kc σ B c).comp (negAdL (σ.Vref (RetainedUnit.cb (hS S) S.mT S.k n c).1 (RetainedUnit.cb (hS S) S.mT S.k n c).2))) := by
  obtain ⟨b, hb⟩ : ∃ b, b = RetainedUnit.cb (hS S) S.mT S.k n c := ⟨_, rfl⟩
  rw [← hb]
  have hbf : P.neg b.1 = true := by rw [hb]; exact hf
  have hVb : σ.Vref b.1 b.2 ∈ G.carrier := I.VG _ _
  have hK : HasFDerivAt (fun Y : Mat => Dset σ (a7 (hS S) rM) (B + deltaB b Y) c) (Kc σ B c) 0 := by
    rw [hb]; exact hasFDerivAt_D σ I.hh S.one_le_mT I.hn I.rM_pos c hB
  have h1 : HasFDerivAt (fun Y : Mat => Dset σ (a7 (hS S) rM) (B + deltaB b (negAdL (σ.Vref b.1 b.2) Y)) c)
      ((Kc σ B c).comp (negAdL (σ.Vref b.1 b.2))) 0 := by
    have h2 : HasFDerivAt (fun Y : Mat => Dset σ (a7 (hS S) rM) (B + deltaB b Y) c) (Kc σ B c) (negAdL (σ.Vref b.1 b.2) 0) := by
      rw [map_zero]; exact hK
    exact h2.comp (0 : Mat) (negAdL (σ.Vref b.1 b.2)).hasFDerivAt
  have h3 := (negAdL (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹).hasFDerivAt.comp (0 : Mat) h1
  refine (h3.congr_of_eventuallyEq ?_).fderiv
  have hev : ∀ᶠ Y in 𝓝 (0 : Mat), ‖Y‖ < a7 (hS S) rM - ‖B‖ :=
    (continuous_norm.tendsto (0 : Mat)).eventually (gt_mem_nhds (by rw [norm_zero]; linarith only [hB]))
  filter_upwards [hev] with Y hY
  have e : τ B + deltaB (RetainedUnit.cb (hS S) S.mT S.k n (rc c)) Y = τ (B + deltaB b (negAdL (σ.Vref b.1 b.2) Y)) := by
    rw [← isoFormL_apply, ← isoFormL_apply, map_add, isoFormL_apply, isoFormL_apply, P.isoForm_deltaB, P.cb_bondImg S I.hn t I.ht,
      hbf, ← hb]
    simp only [↓reduceIte]
    refine congrArg (fun Z => _ + deltaB _ Z) ?_
    exact (congrArg (fun T : Mat →L[ℂ] Mat => T Y) (negAdL_inv_mul (σ.Vref b.1 b.2))).symm
  have hYn : ‖negAdL (σ.Vref b.1 b.2) Y‖ = ‖Y‖ := by
    rw [negAdL_apply, norm_neg, GaugeGroup.opNorm_Ad hVb]
  have hn : ‖B + deltaB b (negAdL (σ.Vref b.1 b.2) Y)‖ ≤ a7 (hS S) rM := by
    have h4 := norm_deltaB_le (N := N) b (negAdL (σ.Vref b.1 b.2) Y)
    rw [hYn] at h4
    exact (norm_add_le _ _).trans (by linarith only [hY, h4])
  rw [e, I.Dset_config hn hc, hf]
  simp only [↓reduceIte]
  rfl

/-- **`J_c` is invariant.** -/
theorem Jc_config (hG : G.LieInput) (hGc : IsClosed G.mats) (hGC : G.carrier ≤ G.complexified) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < a7 (hS S) rM) (hBc : ∀ μ z, B μ z ∈ G.lieC)
    {c : Fin 4 × CoarseL (hS S) S.mT S.k n} (hc : c ∈ RetainedUnit.cO S n) : Jc σ' hG (τ B) (rc c) = Jc σ hG B c := by
  have hq' : σ'.qinv (rc c) = Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (P.config (levelTrans S n t) σ.Vref)
      (RetainedUnit.cm (hS S) S.mT S.k n (rc c)) (P.σ c.1) (hS S)) := by
    unfold CoordSetting.qinv CoordSetting.q
    rw [I.Vref, P.bondImg_fst]
  unfold Jc
  cases hf : P.neg c.1
  · have h1 : σ'.qinv (rc c) = σ.qinv c := by
      rw [hq', P.cm_bondImg S I.hn t I.ht c, hf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact P.qinv_config _ _ σ.Vref c.1 (hS S) hf
    rw [I.Kc_config_pos hB hc hf, h1]
  · obtain ⟨g, hg⟩ : ∃ g, g = σ.Vref (RetainedUnit.cb (hS S) S.mT S.k n c).1 (RetainedUnit.cb (hS S) S.mT S.k n c).2 := ⟨_, rfl⟩
    have hgG : g ∈ G.complexified := by rw [hg]; exact hGC (I.VG _ _)
    have h1 : ∀ D : Mat, σ'.qinv (rc c) (-Ad (avgM σ.Vref (RetainedUnit.cm (hS S) S.mT S.k n c) c.1 (hS S))⁻¹ D) =
        negAdL g⁻¹ (σ.qinv c D) := fun D => by
      rw [hq', P.cm_bondImg S I.hn t I.ht c, hf]
      simp only [↓reduceIte]
      rw [P.qinv_config_neg _ _ σ.Vref c.1 (hS S) hf (I.loops c hc hf) D, hg]
      rfl
    have h2 : ContinuousLinearMap.id ℂ Mat - (σ'.qinv (rc c)).comp (Kc σ' (τ B) (rc c)) =
        negAdL g⁻¹ * (ContinuousLinearMap.id ℂ Mat - (σ.qinv c).comp (Kc σ B c)) * negAdL g := by
      refine ContinuousLinearMap.ext fun Z => ?_
      have h3 : negAdL g⁻¹ (negAdL g Z) = Z := congrArg (fun T : Mat →L[ℂ] Mat => T Z) (negAdL_inv_mul g)
      have h4 : (σ'.qinv (rc c)) (Kc σ' (τ B) (rc c) Z) = negAdL g⁻¹ (σ.qinv c (Kc σ B c (negAdL g Z))) := by
        rw [I.Kc_config_neg hB hc hf, ← hg]
        exact h1 _
      show Z - (σ'.qinv (rc c)) (Kc σ' (τ B) (rc c) Z) = negAdL g⁻¹ (negAdL g Z - σ.qinv c (Kc σ B c (negAdL g Z)))
      rw [map_sub, h3, h4]
    have hAd : ∀ g' ∈ G.complexified, ∀ Z ∈ G.lieC, negAdL g' Z ∈ G.lieC := fun g' hg' Z hZ =>
      (G.lieCSubmodule hG).neg_mem (GaugeGroup.Ad_mem_lieC hG hg' hZ)
    rw [h2, detLie_conj hG _ _ _ (fun Z hZ => ?_) (hAd _ (G.complexified.inv_mem hgG)) (hAd _ hgG) (negAdL_inv_mul g)
      (negAdL_mul_inv g)]
    refine (G.lieCSubmodule hG).sub_mem hZ ?_
    refine inv_mem_lieC (I.hyp hc) hG hGc hr hLog I.rM_pos ?_
    exact KcW_mem hG hGc hr hLog I.rM_pos (I.hyp hc).hn σ.cset σ.Vref B (I.mem hc) (I.hyp hc) ((normC_le_norm _ _ _).trans_lt hB)
      (fun ν z _ => hBc ν z) hZ

/-- **The sum of the `J_c` is invariant.** -/
theorem sum_Jc_config (hG : G.LieInput) (hGc : IsClosed G.mats) (hGC : G.carrier ≤ G.complexified) {r : ℝ} (hr : 0 < r)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ < a7 (hS S) rM) (hBc : ∀ μ z, B μ z ∈ G.lieC) :
    ∑ c ∈ σ'.cset, Jc σ' hG (τ B) c = ∑ c ∈ σ.cset, Jc σ hG B c := by
  rw [I.cset, I.cset']
  symm
  refine Finset.sum_equiv (P.bondEquiv (levelTrans S (n + 1) t)) (fun c => ?_) fun c hc => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (P.cO_iso S I.hn t I.ht I.hΩ c).symm
  · exact (I.Jc_config hG hGc hGC hr hLog hB hBc (Finset.mem_filter.1 hc).2).symm

/-- **The sum of the terms `log det φ(ad_{B'(b)})` is invariant**, for `B'` small with values in `𝔤`. -/
theorem sum_detC_config (hG : G.LieInput) (hGC : G.carrier ≤ G.complexified) {r : ℝ}
    (hr : ∀ Z ∈ G.lie, ‖Z‖ < r → detC hG (-Z) = detC hG Z) {B' : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B'‖ < r)
    (hBc : ∀ μ z, B' μ z ∈ G.lie) :
    ∑ b ∈ σ'.bset, Complex.log (detC hG (τ B' b.1 b.2)) = ∑ b ∈ σ.bset, Complex.log (detC hG (B' b.1 b.2)) := by
  symm
  refine Finset.sum_equiv (P.bondEquiv (levelTrans S n t)) (fun b => ?_) fun b hb => ?_
  · rw [I.bset, I.bset']
    exact (P.bO_iso S I.hn t I.ht I.hΩ b).symm
  · show _ = Complex.log (detC hG (τ B' (rb b).1 (rb b).2))
    rw [P.isoForm_at_bondImg]
    split_ifs with hf
    · have h1 : detC hG (Ad (σ.Vref b.1 b.2)⁻¹ (B' b.1 b.2)) = detC hG (B' b.1 b.2) :=
        detC_Ad hG (G.complexified.inv_mem (hGC (I.VG _ _))) (G.lie_subset_lieC (hBc _ _))
      rw [hr _ (GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (I.VG _ _)) (hBc _ _)) ?_, h1]
      rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem (I.VG _ _))]
      exact ((norm_le_pi_norm (B' b.1) b.2).trans (norm_le_pi_norm B' b.1)).trans_lt hB
    · rfl

omit [NeZero N] in
/-- **The gauge-fixing function is invariant**, where the transports of the blocks are good at `V`, `rV`, and at the moved
configurations. -/
theorem gaugeFix_config [NeZero N] {B' : Form1 N (nn (hS S) S.mT S.k n)}
    (hg : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S) ∧ GoodAt σ'.Vref (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (moveC σ.Vref B') (up (hS S) S.mT S.k n y) (hS S) ∧
          GoodAt (moveC σ'.Vref (τ B')) (up (hS S) S.mT S.k n y) (hS S)) :
    gaugeFix S n σ'.Vref (τ B') = gaugeFix S n σ.Vref B' := by
  unfold gaugeFix
  symm
  refine Finset.sum_equiv (P.siteEquiv (levelTrans S (n + 1) t)) (fun y => ?_) fun y hy => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (P.levelPoint_iso_Γ S le_rfl I.hn t I.ht I.hΩ y).symm
  · have hy' : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hy).2
    have hup : up (hS S) S.mT S.k n ((P.siteEquiv (levelTrans S (n + 1) t)) y) =
        P.apply (up (hS S) S.mT S.k n y) + levelTrans S n t := P.up_iso S (Nat.lt_succ_self n) I.hn t I.ht y
    obtain ⟨g1, -, g3, -⟩ := hg y hy'
    obtain ⟨-, g2, -, g4⟩ := hg _ ((P.levelPoint_iso_Γ S le_rfl I.hn t I.ht I.hΩ y).2 hy')
    change GoodAt _ (up (hS S) S.mT S.k n ((P.siteEquiv (levelTrans S (n + 1) t)) y)) _ at g2 g4
    rw [hup] at g2 g4 ⊢
    rw [I.Vref] at g2 g4 ⊢
    rw [← P.moveC_config] at g4
    unfold gaugeTerm
    refine Fintype.sum_equiv (P.ptsEquiv (hS S)) _ _ fun x => ?_
    show _ = if offP (hS S) (P.ptsP x) ≠ 0 then _ else _
    rw [← P.moveC_config]
    by_cases hx : offP (hS S) x ≠ 0
    · rw [ite_eq_left hx, ite_eq_left ((P.offP_ptsP_ne_zero x).2 hx)]
      show _ = aTerm (trans _ _ _ (P.ptsP x) * (trans _ _ _ (P.ptsP x))⁻¹)
      rw [P.trans_config _ _ _ _ x g3 g4, P.trans_config _ _ _ _ x g1 g2]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx ((P.offP_ptsP_ne_zero x).1 h)]

end SettingsIso

end SignedPerm
end RetainedSmallField
end CoreLean

end

end
