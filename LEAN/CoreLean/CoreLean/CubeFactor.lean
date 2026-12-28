module

public import CoreLean.CubeWBound
public import CoreLean.CubeBlockCharts
public import CoreLean.CubeHRep
public import CoreLean.CubeProdClose

@[expose] public section

/-! # `prop:cube-gauge`, CG8b: the factorisation `w = w_rw_c`

Proof of `prop:cube-gauge`, "The factorisation of `w`": "`w = w''^{−1}ū`, `ū(x) = u(y)` [...] `w_r(x) = U(τ_y) ∈ G`,
`‖w_c − id‖ ≤ C₁₇M(α'₀ + α'₁)`." At a site `x` of `□₀` with the centre `y` of its determining block (a site of `□₀`,
`centre_mem_cube0`), `w(x) = w''(x)^{−1}ū(x)` with `ū(x) = u(y)` (`CubeChart.w`, `ghat`, `blockConst`). Put
`w_r(x) ≔ u_r(y)`, the gauge of contours of the gauge field `U` alone (the pair `(U, 𝐉)`, `A' = 0`), which has its values
in `G` (`cubeU_mem`), and `w_c ≔ w_r^{−1}w`. Then `w_c(x) − id = w_r(x)^{−1}((w''(x)^{−1} − id)u(y) + (u(y) − u_r(y)))`,
and `‖w_r^{−1}‖ ≤ 1`:
* `‖w''^{−1} − id‖ ≤ 12C₁β`, `β = |C_mm|‖B''‖ ≤ D·Mα'₀` (the size clause of `lem:admissible-pair` at `(id, 0, 𝔥)` on a
  block of the scale `≥ 1`; `w'' = id` on a block of the scale `0`);
* `‖u(y)‖ ≤ e^{8ℓr} ≤ 2`, `r = (a₀/a_{n+1})α'₁` (`cubeU_norm_le`, `moved_bond_dev`);
* `‖u(y) − u_r(y)‖ ≤ 8ℓe^{8ℓr}·2r ≤ 32ℓr ≤ 384Mα'₁` (`cubeU_close`, the bonds within `2r`).
* `pairConfig_zero`, `centre_mem_cube0`, `wc_bound`, `cube_factor`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RetainedAdmissiblePair

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The pair `(U, 𝐉)` with `A' = 0` has the configuration of `U`. -/
theorem pairConfig_zero {S : SeqDom} (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) :
    pairConfig S (cubeMkPair n k 0 U J) = supportedConfigValue S (fineSet S (cube0 S n k)) U := by
  funext μ y
  simp only [pairConfig, supportedConfigValue, cubeMkPair]
  split_ifs
  · simp
  · rfl

/-- The centre of the determining block of a site of `□₀` is a site of `□₀`. -/
theorem centre_mem_cube0 {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {n : ℕ}
    (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ fineSet S (cube0 S n k)) :
    crd (cubeT S Q n hn k) 0 (determiningBlockOfFine (cubeT S Q n hn k) x).val.2 ∈ fineSet S (cube0 S n k) := by
  set p := determiningBlockOfFine (cubeT S Q n hn k) x with hp
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
  · rw [← layer_zero_site (cubeT S Q n hn k) x h0]; exact hx
  · refine block_subset_cube0 Q hn k p hpos ?_
    have hm := determining_centre_mem (cubeT S Q n hn k) p
    rw [levelPoint_crd _ p.property.1 p.property.2.1.2] at hm
    show levelPoint (cubeT S Q n hn k) 0 (crd (cubeT S Q n hn k) 0 p.val.2) ∈ _
    rw [levelPoint_crd _ (Nat.zero_le _) (SFBounds.T_zero_of_mem _ p.property.2.1.2)]
    exact hm

/-- `‖w_r^{−1}w''^{−1}u − id‖ ≤ ‖w''^{−1} − id‖‖u‖ + ‖u − w_r‖` for a unitary `w_r`. -/
theorem wc_bound {wr w u : GLN} (hwr : ((wr : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖(((wr⁻¹ * (w⁻¹ * u)) : GLN) : Mat) - 1‖ ≤
      ‖(((w⁻¹ : GLN) : Mat)) - 1‖ * ‖((u : GLN) : Mat)‖ + ‖((u : GLN) : Mat) - (wr : Mat)‖ := by
  have hi := norm_unit_inv_le_one hwr
  have e : (((wr⁻¹ * (w⁻¹ * u)) : GLN) : Mat) - 1 =
      ((wr⁻¹ : GLN) : Mat) * ((((w⁻¹ : GLN) : Mat) - 1) * (u : Mat) + ((u : Mat) - (wr : Mat))) := by
    have h1 : ((wr⁻¹ : GLN) : Mat) * (wr : Mat) = 1 := Units.inv_mul wr
    rw [Units.val_mul, Units.val_mul, mul_add, mul_sub, h1]
    noncomm_ring
  rw [e]
  calc ‖((wr⁻¹ : GLN) : Mat) * ((((w⁻¹ : GLN) : Mat) - 1) * (u : Mat) + ((u : Mat) - (wr : Mat)))‖
      ≤ 1 * ‖(((w⁻¹ : GLN) : Mat) - 1) * (u : Mat) + ((u : Mat) - (wr : Mat))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    _ ≤ _ := by
        rw [one_mul]
        exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

/-- **`‖w''^{−1} − id‖ ≤ 12C₁β` at every site.** -/
theorem cube_w_inv (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cS C₁ P : ℝ, 0 < cS ∧ 0 < C₁ ∧ 0 < P ∧
    ∀ (T : SeqDom), hS T = h → 11 ≤ T.L → 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    ∀ (𝔥 : Form1 N (SequenceAverages.N0 T)) {β : ℝ}, 0 ≤ β → β ≤ cS → P * β ≤ 1 →
      landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 ≤ β →
    ∀ x : Site (SequenceAverages.N0 T),
      ‖(((principalAdmissibleTransformation T .mean (fun _ _ => 1)
        (AverageHolo.moveC (fun _ _ => 1) (aC T • 𝔥)) x)⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * β := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, hc₄, hc₄', hcS, hC₁, hC₂, -, -, -, hField⟩ :=
    retained_admissible_pair_small_fields G hGc h hh (r₀ := 1) one_pos
  refine ⟨cSmall / 2, C₁, pairSizeConstant c₄ C₁ C₂, by positivity, hC₁,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro T hTh hL hRM 𝔥 β hβ0 hβc hPβ hβ x
  have hsz : ∀ μ y, vectorBlockSpacing T y * ‖(0 : Form1 N (SequenceAverages.N0 T)) μ y‖ ≤ cSmall / 2 ∧
      vectorBlockSpacing T y * ‖𝔥 μ y‖ ≤ cSmall / 2 := fun μ y => by
    refine ⟨by simp; positivity, ?_⟩
    have h1 := le_landauValueNorm (S := T) (fun _ => 1) (-1) 𝔥 μ y
    rw [neg_neg, Real.rpow_one] at h1
    simp only [landauSiteWeight, one_mul] at h1
    exact h1.trans ((le_max_left _ _).trans (hβ.trans hβc))
  have hP := (hField T hTh hL hRM (fun _ _ => 1) 0 𝔥 0 le_rfl (by rw [mul_zero]; exact hcS.le)
    (fun μ x => G.carrier.one_mem) (fun j _ μ ν y _ _ => by
      rw [show plaq ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ ν y = 1 from plaq_one μ ν y,
        Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity) hsz).1
  have hprin := hP.principal x
  simp only [smul_zero, AverageHolo.moveC_zero] at hprin
  rw [hprin]
  set p := determiningBlockOfFine T x with hpd
  have hx : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hC0 : 0 ≤ 12 * C₁ * β := by positivity
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | hp
  · rw [hP.scale_zero p h0 x hx, inv_one, Units.val_one, sub_self, norm_zero]; exact hC0
  have ht : admissibleBlockFieldSize T p 𝔥 ≤ β := blockFieldSize_le T p 𝔥 hβ0 hβ
  have ht0 : admissibleBlockFieldSize T p (0 : Form1 N (SequenceAverages.N0 T)) = 0 := by
    unfold admissibleBlockFieldSize
    have : {r : ℝ | ∃ (μ : Fin 4) (y : Site (SequenceAverages.N0 T)), T.ef y ∈ T.Δy p.val ∧
        T.ef (y + unit _ μ) ∈ T.Δy p.val ∧ r = ‖(0 : Form1 N (SequenceAverages.N0 T)) μ y‖} ⊆ {0} := by
      rintro r ⟨μ, y, -, -, rfl⟩; simp
    rcases Set.subset_singleton_iff_eq.1 this with h0 | h0 <;> rw [h0] <;> simp
  have hsize := hP.size p hp
    ((mul_le_mul_of_nonneg_left ht (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le).trans hPβ)
    (by rw [ht0, mul_zero]; exact zero_le_one) x hx
  refine hsize.2.1.trans ?_
  exact mul_le_mul_of_nonneg_left ht (by positivity)

open Classical in
/-- **The factorisation `w = w_rw_c` on `□₀`, with `w_r ∈ G` and `‖w_c − id‖ ≤ C_fM(α'₀ + α'₁)`.** -/
theorem cube_factor (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ Cf : ℝ, 0 < c₀ ∧ 0 ≤ Cf ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S n k), c.w q U x = wr x * wc x ∧
          ‖((wc x : Matˣ) : Mat) - 1‖ ≤ Cf * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c₂, CB, hc₂, hCB, hH⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  obtain ⟨cS, C₁, Pw, hcS, hC₁, hPw, hWi⟩ := cube_w_inv G hGc (hS R₀) hh
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = (|P₀.Cmm| + 1) * (CB + 1) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDd]; positivity
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = min c₂ (min (cS / D) (min (1 / ((Pw + 1) * D)) (1 / 960))) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀d]; exact lt_min hc₂ (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  refine ⟨c₀, 24 * C₁ * D + 384, hc₀, by positivity, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' hq
  rw [hc₀d] at hc₁₁₀
  have hcc₂ : c₁₁ ≤ c₂ := hc₁₁₀.trans (min_le_left _ _)
  have hccS : c₁₁ ≤ cS / D := hc₁₁₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hccP : c₁₁ ≤ 1 / ((Pw + 1) * D) := hc₁₁₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hcc9 : c₁₁ ≤ 1 / 960 := hc₁₁₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  obtain ⟨-, hRM, hTh, -, -, -, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hRMr : 2 * ((cubeT S Q n hn k).L : ℝ) ≤
      (((cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hL11' : 11 ≤ (cubeT S Q n hn k).L := by change 11 ≤ S.L; rw [hSL]; exact hL11
  -- the size of `𝔥`
  obtain ⟨-, -, -, -, hBn, -, -, hhn, -, -, -⟩ :=
    hH c₁₁ hc₁₁ hcc₂ S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm q U A' hq
  have hCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hMα₀ : (S.L : ℝ) ^ S.mM * α₀ ≤ c₁₁ := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM * α₁ := by positivity
    nlinarith only [hsm, this]
  have hMα₁ : (S.L : ℝ) ^ S.mM * α₁ ≤ c₁₁ := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
    nlinarith only [hsm, this]
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = |P₀.Cmm| * ‖CubeChart.B Q n hn k q‖ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβd]; positivity
  have hβn : landauFieldNorm (S := cubeT S Q n hn k) RelativeAverage.oneC (fun _ => 1) (c.h q) ≤ β := by
    rw [hβd]; refine hhn.trans ?_; rw [hCmm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hβM : β ≤ D * ((S.L : ℝ) ^ S.mM * α₀) := by
    rw [hβd, hDd]
    have h1 : ‖CubeChart.B Q n hn k q‖ ≤ (CB + 1) * ((S.L : ℝ) ^ S.mM * α₀) := by
      have : 0 ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
      nlinarith only [hBn, this]
    calc |P₀.Cmm| * ‖CubeChart.B Q n hn k q‖ ≤ (|P₀.Cmm| + 1) * ((CB + 1) * ((S.L : ℝ) ^ S.mM * α₀)) :=
          mul_le_mul (by linarith [abs_nonneg P₀.Cmm]) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hβc : β ≤ D * c₁₁ := hβM.trans (mul_le_mul_of_nonneg_left hMα₀ hD.le)
  have hβS : β ≤ cS := by
    have := mul_le_mul_of_nonneg_left hccS hD.le
    rw [mul_div_cancel₀ _ hD.ne'] at this; linarith only [this, hβc]
  have hβP : Pw * β ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hccP (by positivity : (0 : ℝ) ≤ (Pw + 1) * D)
    rw [mul_one_div_cancel (by positivity)] at h1
    have : (Pw + 1) * β ≤ 1 := by nlinarith only [hβc, h1, hPw]
    nlinarith only [this, hβ0]
  -- the bonds
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hα₁c : α₁ ≤ c₁₁ := by nlinarith only [hMα₁, hM1, hα₁]
  obtain ⟨r, hrd⟩ : ∃ r, r = a0 S / sp S.L S.k (n + 1) * α₁ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; positivity
  have hr1' : r ≤ 1 := by rw [hrd]; nlinarith only [hr1, hα₁c, hcc9, hα₁, div_pos ha hsp]
  have bondA : ∀ b : XBonds S (cube0 S n k), a0 S * ‖A' b‖ ≤ r := fun b => by
    have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
        (a := b.val) b.2
    rw [formValue_on S A' b.2] at h1
    have h2 : sp S.L S.k (n + 1) * ‖A' b‖ ≤ α₁ := (mul_le_mul_of_nonneg_left h1 hsp.le).trans hq.form_sup
    rw [hrd]
    calc a0 S * ‖A' b‖ = a0 S / sp S.L S.k (n + 1) * (sp S.L S.k (n + 1) * ‖A' b‖) := by field_simp
      _ ≤ a0 S / sp S.L S.k (n + 1) * α₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hqe : q = cubeMkPair n k A' U q.2 := Prod.ext (funext hq.rep) rfl
  have hbd := fun μ y => moved_bond_dev n k hq.real_mem q.2 hr0 hr1' bondA μ y
  have hbd0 := fun μ y => moved_bond_dev n k hq.real_mem (A' := 0) q.2 hr0 hr1'
    (fun b => by rw [Pi.zero_apply, norm_zero, mul_zero]; exact hr0) μ y
  have hc1 : (1 : ℝ) ≤ Real.exp r := Real.one_le_exp hr0
  have hclose : ∀ μ y, CloseAt (Real.exp r) (2 * r) 1 ((pairConfig S q μ y : GLN) : Mat)
      ((pairConfig S (cubeMkPair n k 0 U q.2) μ y : GLN) : Mat) := fun μ y => by
    have hz0 := (hbd0 μ y).2.2.1
    rw [hqe]
    refine ⟨by rw [pow_one]; exact (hbd μ y).2.2.1, by rw [pow_one]; exact hz0, ?_⟩
    rw [pow_one, Nat.cast_one, one_mul, pairConfig_zero]
    exact (hbd μ y).1.trans (le_mul_of_one_le_left (by positivity) hc1)
  have hclosei : ∀ μ y, CloseAt (Real.exp r) (2 * r) 1 (((pairConfig S q μ y)⁻¹ : GLN) : Mat)
      (((pairConfig S (cubeMkPair n k 0 U q.2) μ y)⁻¹ : GLN) : Mat) := fun μ y => by
    have hz0 := (hbd0 μ y).2.2.2
    rw [hqe]
    refine ⟨by rw [pow_one]; exact (hbd μ y).2.2.2, by rw [pow_one]; exact hz0, ?_⟩
    rw [pow_one, Nat.cast_one, one_mul, pairConfig_zero]
    exact (hbd μ y).2.1.trans (le_mul_of_one_le_left (by positivity) hc1)
  have hV : ∀ μ y, ‖((pairConfig S q μ y : GLN) : Mat)‖ ≤ Real.exp r := fun μ y => by
    have := (hclose μ y).1; rwa [pow_one] at this
  have hVi : ∀ μ y, ‖(((pairConfig S q μ y)⁻¹ : GLN) : Mat)‖ ≤ Real.exp r := fun μ y => by
    have := (hclosei μ y).1; rwa [pow_one] at this
  -- `e^{8ℓr} ≤ 2` and `ℓr ≤ 12Mα'₁`
  have hℓr : (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r ≤ 12 * ((S.L : ℝ) ^ S.mM * α₁) := by
    rw [hrd, ← mul_assoc, side_ratio S n]
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
    nlinarith only [hL1, mul_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM) hα₁]
  have hexp : Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 2 := by
    rw [← Real.exp_nat_mul]
    have h8 : ((8 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r ≤ 1 / 2 := by
      have e : ((8 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r =
          8 * ((((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r) := by push_cast; ring
      rw [e]; nlinarith only [hℓr, hMα₁, hcc9]
    calc Real.exp (((8 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (h8.trans (by linarith only [Real.log_two_gt_d9]))
      _ = 2 := Real.exp_log (by norm_num)
  -- the factorisation
  refine ⟨fun x => cubeU S n k (cubeMkPair n k 0 U q.2)
      (crd (cubeT S Q n hn k) 0 (determiningBlockOfFine (cubeT S Q n hn k) x).val.2),
    fun x => (cubeU S n k (cubeMkPair n k 0 U q.2)
      (crd (cubeT S Q n hn k) 0 (determiningBlockOfFine (cubeT S Q n hn k) x).val.2))⁻¹ * c.w q U x,
    fun x => cubeU_mem n k hq.real_mem q.2 (A' := 0) (fun _ => G.zero_mem_lie) _, fun x hx => ⟨by group, ?_⟩⟩
  beta_reduce
  have hz := centre_mem_cube0 Q hn k hx
  obtain ⟨z, hzd⟩ : ∃ z, z = crd (cubeT S Q n hn k) 0 (determiningBlockOfFine (cubeT S Q n hn k) x).val.2 :=
    ⟨_, rfl⟩
  rw [← hzd] at hz ⊢
  have hw : c.w q U x = (c.w'' q x)⁻¹ * cubeU S n k q z := by
    unfold CubeChart.w CubeChart.ghat blockConst; rw [← hzd]; group
  rw [hw]
  have hwr := G.unitary _ (cubeU_mem n k hq.real_mem q.2 (A' := 0) (fun _ => G.zero_mem_lie) z)
  refine (wc_bound hwr).trans ?_
  have hi := hWi (cubeT S Q n hn k) hTh hL11' hRMr (c.h q) hβ0 hβS hβP hβn x
  have hi' : ‖(((c.w'' q x)⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * β := hi
  have hu := (cubeU_norm_le hn h10 k q hc1 hV hVi hz).1
  have hcl := cubeU_close hn h10 k q (cubeMkPair n k 0 U q.2) hc1 (by positivity) hclose hclosei hz
  have hu2 : ‖((cubeU S n k q z : GLN) : Mat)‖ ≤ 2 := hu.trans hexp
  have hcl2 : ‖((cubeU S n k q z : GLN) : Mat) - ((cubeU S n k (cubeMkPair n k 0 U q.2) z : GLN) : Mat)‖ ≤
      384 * ((S.L : ℝ) ^ S.mM * α₁) := by
    refine hcl.trans ?_
    have e : (((8 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ)) * Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) *
        (2 * r) = 16 * ((((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r) *
          Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n)))) := by push_cast; ring
    rw [e]
    have hℓr0 : 0 ≤ (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r := by positivity
    calc 16 * ((((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r) * Real.exp r ^ (8 * (2 * (6 * S.L ^ (S.mM + n))))
        ≤ 16 * (12 * ((S.L : ℝ) ^ S.mM * α₁)) * 2 :=
          mul_le_mul (by linarith only [hℓr]) hexp (by positivity) (by positivity)
      _ = 384 * ((S.L : ℝ) ^ S.mM * α₁) := by ring
  have hfin : ‖(((c.w'' q x)⁻¹ : GLN) : Mat) - 1‖ * ‖((cubeU S n k q z : GLN) : Mat)‖ ≤
      24 * C₁ * D * ((S.L : ℝ) ^ S.mM * α₀) := by
    have h1 := mul_le_mul hi' hu2 (norm_nonneg _) (by positivity)
    have h2 : 12 * C₁ * β * 2 ≤ 24 * C₁ * (D * ((S.L : ℝ) ^ S.mM * α₀)) := by
      nlinarith only [hβM, hC₁]
    linarith only [h1, h2]
  have hM0 : 0 ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
  have hM0' : 0 ≤ (S.L : ℝ) ^ S.mM * α₁ := by positivity
  have e : (24 * C₁ * D + 384) * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) =
      24 * C₁ * D * ((S.L : ℝ) ^ S.mM * α₀) + 384 * ((S.L : ℝ) ^ S.mM * α₁) +
        (24 * C₁ * D * ((S.L : ℝ) ^ S.mM * α₁) + 384 * ((S.L : ℝ) ^ S.mM * α₀)) := by ring
  rw [e]
  have : 0 ≤ 24 * C₁ * D * ((S.L : ℝ) ^ S.mM * α₁) + 384 * ((S.L : ℝ) ^ S.mM * α₀) := by positivity
  linarith only [hfin, hcl2, this]

end RetainedSmallField
end CoreLean

end
