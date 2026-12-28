module

public import CoreLean.CubeWBound
public import CoreLean.CubeBlockCharts
public import CoreLean.CubeHRep
public import CoreLean.CubeDerivedRep

@[expose] public section

/-! # `prop:cube-gauge`, CG9e: the charts of the averages of `𝐔₀` at a representative

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps") at a representative
`(e^{ia₀A'}U, 𝐉)` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)` with `M(α'₀ + α'₁) ≤ c₁₁`, `L ≥ 11`. On a determining block `Δ(p)` of
`T_□` of the scale `≥ 1`, `𝐔₀ = Z^{ū^{−1}w''}` (part (i), `cube_identity_rep`), and:
* the averages of `Z = e^{ia₀𝔥}` are `GoodAt` (`cube_Z_goodAt`), `‖𝔥‖_{∞,*} ≤ C_mm‖B''‖ ≤ C_mmC_B·Mα'₀` (`cube_h_rep`);
* `‖Ad_{w''(x)}Y‖ ≤ (1 + 36C₁β)‖Y‖ ≤ (3/2)‖Y‖` (`cube_w_Ad`);
* `ū(x) = u(y_p)`, the gauge of contours at the centre of `Δ(p)` (`blockConst_on_block`), a site of `□₀`; the bonds of
  `e^{ia₀A'}U` and their inverses are at most `e^r`, `r = (a₀/a_{n+1})α'₁` (`moved_bond_dev`), so that
  `‖Ad_{ū(x)^{−1}}Y‖ ≤ e^{16ℓr}‖Y‖ ≤ (5/4)‖Y‖`, `16ℓr = 192Mα'₁/L ≤ 1/5 < log(5/4)` (`Ad_cubeU_inv_le`);
so that `‖Ad_{ū(x)^{−1}w''(x)}‖ ≤ 15/8 ≤ 2` and `cube_block_charts` applies (`cube_rep_charts`).
* `level_size_all`, `cube_rep_charts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `4h + 4 ≤ |T^{(l)}|` at every level when `m_𝕋 ≥ 2`. -/
theorem level_size_all (T : SeqDom) (hmT : 2 ≤ T.mT) (l : ℕ) : 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
  have hExp : 2 ≤ T.mT + (T.k - l) := by omega
  have hPow := Nat.pow_le_pow_right T.Lpos hExp
  have hL := L_eq T
  have h3 := T.three_le_L
  rw [nn, ← L_eq]
  nlinarith only [hL, h3, hPow]

open Classical in
/-- **The charts of the averages of `𝐔₀` at the points of the determining blocks of scale `≥ 1`.** -/
theorem cube_rep_charts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ p : BPt (cubeT S Q n hn k), 1 ≤ p.val.1 →
      BlockCharts (cubeT S Q n hn k) p (cubeDerived (S := S) Q n hn k q U) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c₁, hc₁, hId⟩ := cube_identity_rep G hG hGc hconn hN R₀ P₀ hP₀
  obtain ⟨c₂, CB, hc₂, hCB, hH⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  obtain ⟨cg, hcg, hGood⟩ := cube_Z_goodAt G hG hGc hN (hS R₀) hh
  obtain ⟨cS, C₁, Pw, hcS, hC₁, hPw, hW⟩ := cube_w_Ad G hGc (hS R₀) hh
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = (|P₀.Cmm| + 1) * (CB + 1) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDd]; positivity
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = min (min c₁ c₂) (min (min (cg / (4 * D)) (cS / D))
      (min (1 / ((Pw + 1) * D)) (min (1 / (72 * (C₁ + 1) * D)) (1 / 960)))) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀d]
    exact lt_min (lt_min hc₁ hc₂) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' hq p hp
  rw [hc₀d] at hc₁₁₀
  have hcc₁ : c₁₁ ≤ c₁ := hc₁₁₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcc₂ : c₁₁ ≤ c₂ := hc₁₁₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hccg : c₁₁ ≤ cg / (4 * D) :=
    hc₁₁₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hccS : c₁₁ ≤ cS / D := hc₁₁₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hccP : c₁₁ ≤ 1 / ((Pw + 1) * D) :=
    hc₁₁₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hccC : c₁₁ ≤ 1 / (72 * (C₁ + 1) * D) := hc₁₁₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hcc9 : c₁₁ ≤ 1 / 960 := hc₁₁₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- the setting of `T_□`
  obtain ⟨-, hRM, hTh, -, -, hmT, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hRMr : 2 * ((cubeT S Q n hn k).L : ℝ) ≤
      (((cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hL11 : 11 ≤ (cubeT S Q n hn k).L := by change 11 ≤ S.L; rw [hSL]; exact hL11
  -- the form `𝔥` at the representative
  obtain ⟨-, -, -, -, hBn, -, hhl, hhn, -, -, -⟩ := hH c₁₁ hc₁₁ hcc₂ S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm q U A' hq
  have hCmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hMα₀ : (S.L : ℝ) ^ S.mM * α₀ ≤ c₁₁ := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM * α₁ := by positivity
    nlinarith only [hsm, this]
  obtain ⟨β, hβd⟩ : ∃ β : ℝ, β = |P₀.Cmm| * ‖CubeChart.B Q n hn k q‖ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβd]; positivity
  have hβn : landauFieldNorm (S := cubeT S Q n hn k) RelativeAverage.oneC (fun _ => 1) (c.h q) ≤ β := by
    rw [hβd]; refine hhn.trans ?_; rw [hCmm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hβc : β ≤ D * c₁₁ := by
    rw [hβd, hDd]
    have h1 : ‖CubeChart.B Q n hn k q‖ ≤ (CB + 1) * c₁₁ := by
      have : CB * ((S.L : ℝ) ^ S.mM * α₀) ≤ CB * c₁₁ := mul_le_mul_of_nonneg_left hMα₀ hCB
      nlinarith only [hBn, this, hc₁₁]
    have h2 : |P₀.Cmm| ≤ |P₀.Cmm| + 1 := by linarith
    calc |P₀.Cmm| * ‖CubeChart.B Q n hn k q‖ ≤ (|P₀.Cmm| + 1) * ((CB + 1) * c₁₁) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hDc : ∀ t : ℝ, 0 < t → c₁₁ ≤ t / D → D * c₁₁ ≤ t := fun t _ h => by
    have := mul_le_mul_of_nonneg_left h hD.le
    rwa [mul_div_cancel₀ _ hD.ne'] at this
  have hβg : 2 * β < cg := by
    have := hDc (cg / 4) (by positivity) (by rw [div_div]; exact hccg)
    linarith only [this, hβc, hcg]
  have hβS : β ≤ cS := hβc.trans (hDc cS hcS hccS)
  have hβP : Pw * β ≤ 1 := by
    have h := hDc (1 / (Pw + 1)) (by positivity) (by rw [div_div]; exact hccP)
    have : (Pw + 1) * β ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hβc.trans h) (by positivity : (0 : ℝ) ≤ Pw + 1)
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith only [this, hβ0]
  have hβC : 36 * C₁ * β ≤ 1 / 2 := by
    have h := hDc (1 / (72 * (C₁ + 1))) (by positivity) (by rw [div_div]; exact hccC)
    have : 72 * (C₁ + 1) * β ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hβc.trans h) (by positivity : (0 : ℝ) ≤ 72 * (C₁ + 1))
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith only [this, hβ0, hC₁]
  -- the identity (i)
  have hid := hId c₁₁ hc₁₁ hcc₁ S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm q U A' hq
  -- the bound of the gauge of contours
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hMα₁ : (S.L : ℝ) ^ S.mM * α₁ ≤ c₁₁ := by
    have : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM * α₀ := by positivity
    nlinarith only [hsm, this]
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hα₁c : α₁ ≤ c₁₁ := by nlinarith only [hMα₁, hM1, hα₁]
  obtain ⟨r, hrd⟩ : ∃ r, r = a0 S / sp S.L S.k (n + 1) * α₁ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; positivity
  have hr1' : r ≤ 1 := by
    rw [hrd]; nlinarith only [hr1, hα₁c, hcc9, hα₁, div_pos ha hsp]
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
  have hV : ∀ μ y, ‖((pairConfig S q μ y : GLN) : Mat)‖ ≤ Real.exp r := fun μ y => by
    rw [hqe]; exact (hbd μ y).2.2.1
  have hVi : ∀ μ y, ‖(((pairConfig S q μ y)⁻¹ : GLN) : Mat)‖ ≤ Real.exp r := fun μ y => by
    rw [hqe]; exact (hbd μ y).2.2.2
  have hexp : Real.exp r ^ (16 * (2 * (6 * S.L ^ (S.mM + n)))) ≤ 5 / 4 := by
    rw [← Real.exp_nat_mul]
    have hℓr := side_ratio S n
    have h16 : ((16 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r ≤ 1 / 5 := by
      rw [hrd]
      have e : ((16 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1) * α₁) =
          16 * ((((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1))) * α₁ := by
        push_cast; ring
      rw [e, hℓr]
      have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      have : 12 * (S.L : ℝ) ^ S.mM / S.L * α₁ ≤ 12 * ((S.L : ℝ) ^ S.mM * α₁) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
        nlinarith only [hL1, mul_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM) hα₁]
      nlinarith only [this, hMα₁, hcc9]
    have hlog : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at this ⊢; linarith only [this]
    calc Real.exp (((16 * (2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * r) ≤ Real.exp (Real.log (5 / 4)) :=
          Real.exp_le_exp.2 (h16.trans hlog)
      _ = 5 / 4 := Real.exp_log (by norm_num)
  have hc1 : (1 : ℝ) ≤ Real.exp r := Real.one_le_exp hr0
  -- the conjugations on the block
  have hAd : ∀ x : Site (SequenceAverages.N0 S), (cubeT S Q n hn k).ef x ∈ (cubeT S Q n hn k).Δy p.val →
      ∀ X : Mat, ‖Ad ((blockConst (cubeT S Q n hn k) (cubeU S n k q) x)⁻¹ * c.w'' q x) X‖ ≤ 2 * ‖X‖ := by
    intro x hx X
    have e : blockConst (cubeT S Q n hn k) (cubeU S n k q) x = cubeU S n k q (crd (cubeT S Q n hn k) 0 p.val.2) :=
      blockConst_on_block _ _ p x hx
    rw [e, Ad_mul]
    have hcen : crd (cubeT S Q n hn k) 0 p.val.2 ∈ fineSet S (cube0 S n k) := by
      refine block_subset_cube0 Q hn k p hp ?_
      have hm := determining_centre_mem (cubeT S Q n hn k) p
      rw [levelPoint_crd _ p.property.1 p.property.2.1.2] at hm
      show levelPoint (cubeT S Q n hn k) 0 (crd (cubeT S Q n hn k) 0 p.val.2) ∈ _
      rw [levelPoint_crd _ (Nat.zero_le _) (SFBounds.T_zero_of_mem _ p.property.2.1.2)]
      exact hm
    have h1 := Ad_cubeU_inv_le hn h10 k q hc1 hV hVi hcen (Ad (c.w'' q x) X)
    have h2 := (hW (cubeT S Q n hn k) hTh hL11 hRMr (c.h q) hβ0 hβS hβP hβn p hp x hx X)
    have h2' : ‖Ad (c.w'' q x) X‖ ≤ (1 + 36 * C₁ * β) * ‖X‖ := h2
    calc ‖Ad (cubeU S n k q (crd (cubeT S Q n hn k) 0 p.val.2))⁻¹ (Ad (c.w'' q x) X)‖
        ≤ Real.exp r ^ (16 * (2 * (6 * S.L ^ (S.mM + n)))) * ‖Ad (c.w'' q x) X‖ := h1
      _ ≤ 5 / 4 * ((1 + 36 * C₁ * β) * ‖X‖) :=
          mul_le_mul hexp h2' (norm_nonneg _) (by norm_num)
      _ ≤ 2 * ‖X‖ := by nlinarith only [hβC, norm_nonneg X]
  -- the averages of `Z`
  have hGood' : ∀ j < p.val.1, ∀ y : Site (nn (hS (cubeT S Q n hn k)) (cubeT S Q n hn k).mT (cubeT S Q n hn k).k
      (j + 1)), levelPoint (cubeT S Q n hn k) (j + 1) y ∈ (cubeT S Q n hn k).Δy p.val →
      GoodAt (averaged (cubeT S Q n hn k) (c.Z q) j)
        (up (hS (cubeT S Q n hn k)) (cubeT S Q n hn k).mT (cubeT S Q n hn k).k j y) (hS (cubeT S Q n hn k)) :=
    fun j hj y hy => hGood (cubeT S Q n hn k) hTh (level_size_all _ hmT) hRM (c.h q) hhl hβ0 hβg hβn
      (hj.trans_le p.property.1) y
      ((cubeT S Q n hn k).Ω_anti (Nat.succ_le_of_lt hj) (Δy_subset_Ω_of_det _ p hy))
  exact cube_block_charts c q U hid p hp hGood' hAd

end RetainedSmallField
end CoreLean

end
