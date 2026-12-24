module

public import CoreLean.LAFourthSum
public import CoreLean.LAIIFC1
public import CoreLean.LAConstsT

@[expose] public section

/-! # The numbers of a pair of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the proof: the conditions which the radii `α₀`, `α₁` of a representative and
the field have to satisfy, at the constants `LAc` of the potential of a pair. They hold for
`M(B_rα₀ + α₁) ≤ c_s min{γ, c'_Γ}` (`eq:localised-space-radii`, with `M²c_sp = c'_loc min{γ, c'_Γ}`) and for `g‖A‖ ≤ ε^f`.
* `StepRadii`, `exists_stepRadii`.
* `StepField`, `exists_stepField`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedSmallField MultiscaleAverages RemainderLocal WalkFamilies

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "c11" => (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀ : 11 ≤ R₀.L)
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀
local notation "Cdl₂" => LAc.Cdl₂ G hG hGc hconn R₀ hR₀ P₀ hP₀

/-- **The conditions on the radii `α₀`, `α₁` of a representative** (see the module documentation), for the bound `C₁₇` of
the gauges of the cubes, the constants `c₁₁` of these gauges and `c_dp` of the charts, and a bound `a` of the radii of the
old terms. -/
structure StepRadii (S : SeqDom) (Q : PairSetting hG S) (mw RW : ℕ) (C₁₇ c₁₁ cdp a γ cΓ α₀ α₁ : ℝ) : Prop where
  pos₀ : 0 < α₀
  pos₁ : 0 < α₁
  cube : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (α₀ + α₁)) + (Cdl * α₁)) ≤
    LAc.c₀ G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM
  cube₁₁ : (S.L : ℝ) ^ S.mM * ((2 * Cdl * (α₀ + α₁)) + (Cdl * α₁)) ≤ c₁₁
  h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * ((2 * Cdl * (α₀ + α₁)) + (Cdl * α₁)))) ≤ 1
  ct1 : LAc.Cct G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM *
    (C₁₇ * (S.L : ℝ) ^ S.mM * (2 * Cdl * (α₀ + α₁))) ≤ 1 / 2
  sm : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤
    min (LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀) (LAc.cdl₂ G hG hGc hconn R₀ hR₀ P₀ hP₀)
  smG : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ LAc.cG G hG hGc hconn R₀ P₀ hP₀
  smT : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ LAc.ctA G hG hGc hconn R₀ P₀ hP₀
  smTg : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ LAc.ctG G hG hGc hconn R₀ hR₀ P₀ hP₀
  smC : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdp
  h6 : 6 * Cdl * α₁ ≤ 1 / 8
  z1 : ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (α₀ + α₁) ≤
    LAc.c5 G hG hGc hconn R₀ hR₀ P₀ hP₀
  z2 : 16 * (S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (α₀ + α₁) < γ
  z3 : 2 * (S.L : ℝ) ^ (2 : ℕ) * LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ *
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (α₀ + α₁) +
    (S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * α₁ < cΓ
  Jγ : LAc.Cj G hG hGc hconn R₀ hR₀ P₀ hP₀ * (α₀ + α₁) < γ
  a1 : 4 * (S.L : ℝ) ^ S.mM * Q.Br * α₀ + 2 * α₁ < S.L * cΓ
  a2 : 7 * α₀ < γ
  le₀ : 6 * α₀ ≤ a
  le₁ : 2 * α₁ ≤ a
  le1 : α₁ ≤ 1 / 88
  sq : Real.sqrt N * α₀ ≤ 1 / 512

/-- **The conditions on the radii hold for `M(B_rα₀ + α₁) ≤ c_s min{γ, c'_Γ}`.** -/
theorem exists_stepRadii {C₁₇ c₁₁ cdp a : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hc₁₁ : 0 < c₁₁) (hcdp : 0 < cdp) (ha : 0 < a) :
    ∃ cs : ℝ, 0 < cs ∧ ∀ (S : SeqDom) (Q : PairSetting hG S) (mw RW : ℕ) (γ cΓ α₀ α₁ : ℝ), S.L = R₀.L →
      (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁ ≤ 3 * (S.L : ℝ) ^ S.mM →
      0 < γ → γ ≤ 1 → 0 < cΓ → cΓ ≤ 1 → 0 < α₀ → 0 < α₁ →
      (S.L : ℝ) ^ S.mM * (Q.Br * α₀ + α₁) ≤ cs * min γ cΓ →
      StepRadii G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM S Q mw RW C₁₇ c₁₁ cdp a γ cΓ α₀ α₁ := by
  obtain ⟨hcdl, hCdl, -⟩ := LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl
  obtain ⟨hcdl₂, hCdl₂, hc5, hB2, hCj, -⟩ :=
    LAc.choose6' (domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl rfl rfl rfl rfl
  obtain ⟨hc₀, -, hCct, -⟩ :=
    LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  have hcG := (LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl).1
  have hct := (LAc.choose1' (chart_Ad_bound G hG hGc hconn R₀ P₀ hP₀) rfl).1
  have hctG := (LAc.choose1' (chart_gauge_facts G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl).1
  change 0 < LAc.cdl G hG hGc hconn R₀ hR₀ P₀ hP₀ at hcdl
  change 0 < Cdl at hCdl
  change 0 < LAc.cdl₂ G hG hGc hconn R₀ hR₀ P₀ hP₀ at hcdl₂
  change 0 < Cdl₂ at hCdl₂
  change 0 < LAc.c5 G hG hGc hconn R₀ hR₀ P₀ hP₀ at hc5
  change 0 < LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ at hB2
  change 0 < LAc.Cj G hG hGc hconn R₀ hR₀ P₀ hP₀ at hCj
  change 0 < LAc.c₀ G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM at hc₀
  change 0 < LAc.Cct G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM at hCct
  change 0 < LAc.cG G hG hGc hconn R₀ P₀ hP₀ at hcG
  change 0 < LAc.ctA G hG hGc hconn R₀ P₀ hP₀ at hct
  change 0 < LAc.ctG G hG hGc hconn R₀ hR₀ P₀ hP₀ at hctG
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨cs, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, hcs⟩ :=
    ((ev (3 * Cdl) _ hc₀).and ((ev (3 * Cdl) _ hc₁₁).and ((ev (16 * (C₁₇ * (3 * Cdl))) 1 one_pos).and
    ((ev (LAc.Cct G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM * (C₁₇ * (2 * Cdl))) (1 / 2) one_half_pos).and
    ((ev 1 _ hcdl).and ((ev 1 _ hcdl₂).and ((ev 1 _ hcG).and ((ev 1 _ hct).and ((ev 1 _ hctG).and ((ev 1 _ hcdp).and
    ((ev (6 * Cdl) (1 / 8) (by norm_num)).and ((ev (3 * Cdl₂) _ hc5).and
    ((ev (16 * (R₀.L : ℝ) ^ (3 : ℕ) * Cdl₂) (1 / 2) one_half_pos).and
    ((ev (2 * (R₀.L : ℝ) ^ (2 : ℕ) * LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * 3 * Cdl₂ + (R₀.L : ℝ) ^ (2 : ℕ) * Cdl₂)
      (1 / 2) one_half_pos).and ((ev (LAc.Cj G hG hGc hconn R₀ hR₀ P₀ hP₀) (1 / 2) one_half_pos).and
    ((ev 6 ((R₀.L : ℝ) / 2) (by positivity)).and ((ev 7 (1 / 2) one_half_pos).and ((ev 6 _ ha).and
    ((ev 1 (1 / 88) (by norm_num)).and ((ev (Real.sqrt N) (1 / 512) (by norm_num)).and
    self_mem_nhdsWithin)))))))))))))))))))).exists
  have hcs : 0 < cs := hcs
  refine ⟨cs, hcs, fun S Q mw RW γ cΓ α₀ α₁ hSL hw hγ hγ1 hcΓ hcΓ1 hα₀ hα₁ hs => ?_⟩
  have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨w, hwE⟩ : ∃ w : ℝ, w = (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hw0 : 0 ≤ w := by rw [hwE]; positivity
  rw [← hM] at hs hw
  rw [← hwE] at hw
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hBr := Q.one_le_Br
  -- `y = M(α₀ + α₁)` is at most `c_s`, `c_sγ`, `c_sc'_Γ`
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = M * (α₀ + α₁) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hBα : α₀ ≤ Q.Br * α₀ := le_mul_of_one_le_left hα₀.le hBr
  have hys : y ≤ cs * min γ cΓ := by
    rw [hy]; exact (mul_le_mul_of_nonneg_left (by linarith only [hBα]) hM0.le).trans hs
  have hyγ : y ≤ cs * γ := hys.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hcs.le)
  have hyΓ : y ≤ cs * cΓ := hys.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hcs.le)
  have hy1 : y ≤ cs := hyγ.trans (mul_le_of_le_one_right hcs.le hγ1)
  have hsy : α₀ + α₁ ≤ y := by rw [hy]; exact le_mul_of_one_le_left (by positivity) hM1
  have hM1y : M * α₁ ≤ y := by rw [hy]; exact mul_le_mul_of_nonneg_left (by linarith only [hα₀]) hM0.le
  have h0y : α₀ ≤ y := by linarith only [hsy, hα₁]
  have h1y : α₁ ≤ y := by linarith only [hsy, hα₀]
  have key : ∀ {X t z : ℝ}, 0 ≤ X → z ≤ y → X * cs ≤ t → X * z ≤ t := fun hX hz h =>
    (mul_le_mul_of_nonneg_left (hz.trans hy1) hX).trans h
  have keyγ : ∀ {X z : ℝ}, 0 ≤ X → z ≤ y → X * cs ≤ 1 / 2 → X * z < γ := fun {X z} hX hz h => by
    have h1 := mul_le_mul_of_nonneg_left (hz.trans hyγ) hX
    have h2 := mul_le_mul_of_nonneg_right h hγ.le
    linarith only [h1, h2, hγ]
  have keyΓ : ∀ {X z : ℝ}, 0 ≤ X → z ≤ y → X * cs ≤ 1 / 2 → X * z < cΓ := fun {X z} hX hz h => by
    have h1 := mul_le_mul_of_nonneg_left (hz.trans hyΓ) hX
    have h2 := mul_le_mul_of_nonneg_right h hcΓ.le
    linarith only [h1, h2, hcΓ]
  -- `M(2C_dl(α₀ + α₁) + C_dlα₁) ≤ 3C_dl y`, and `w(α₀ + α₁) ≤ 3y`
  have hg : M * ((2 * Cdl * (α₀ + α₁)) + (Cdl * α₁)) ≤ 3 * Cdl * y := by
    have h1 := mul_le_mul_of_nonneg_left hM1y hCdl.le
    have h2 : M * (2 * Cdl * (α₀ + α₁)) = 2 * Cdl * y := by rw [hy]; ring
    linarith only [h1, h2]
  have hwy : w * (α₀ + α₁) ≤ 3 * y := by
    rw [hy]
    have h1 := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ α₀ + α₁)
    linarith only [h1]
  have hL2 : (0 : ℝ) ≤ (R₀.L : ℝ) ^ (2 : ℕ) := by positivity
  have hyM : M * (α₀ + α₁) ≤ y := hy.ge
  refine ⟨hα₀, hα₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hM]; exact hg.trans (key (by positivity) le_rfl e1)
  · rw [← hM]; exact hg.trans (key (by positivity) le_rfl e2)
  · rw [← hM]
    have h1 := mul_le_mul_of_nonneg_left hg hC₁₇
    have h2 := key (X := 16 * (C₁₇ * (3 * Cdl))) (by positivity) le_rfl e3
    linarith only [h1, h2]
  · rw [← hM]
    refine le_trans (le_of_eq ?_) (key (X := LAc.Cct G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM *
      (C₁₇ * (2 * Cdl))) (by positivity) le_rfl e4)
    rw [hy]; ring
  · rw [← hM]
    exact le_min (by linarith only [hyM, key zero_le_one le_rfl e5]) (by linarith only [hyM, key zero_le_one le_rfl e6])
  · rw [← hM]; linarith only [hyM, key zero_le_one le_rfl e7]
  · rw [← hM]; linarith only [hyM, key zero_le_one le_rfl e8]
  · rw [← hM]; linarith only [hyM, key zero_le_one le_rfl e9]
  · rw [← hM]; linarith only [hyM, key zero_le_one le_rfl e10]
  · exact key (by positivity) h1y e11
  · rw [← hwE]
    have h1 := mul_le_mul_of_nonneg_left hwy hCdl₂.le
    have h2 := key (X := 3 * Cdl₂) (by positivity) le_rfl e12
    linarith only [h1, h2]
  · rw [hLr]; exact keyγ (by positivity) hsy e13
  · rw [← hwE, hLr]
    have h1 := mul_le_mul_of_nonneg_left hwy
      (by positivity : 0 ≤ 2 * (R₀.L : ℝ) ^ (2 : ℕ) * LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * Cdl₂)
    have h2 := mul_le_mul_of_nonneg_left h1y (by positivity : 0 ≤ (R₀.L : ℝ) ^ (2 : ℕ) * Cdl₂)
    have h3 := keyΓ (X := 2 * (R₀.L : ℝ) ^ (2 : ℕ) * LAc.B2 G hG hGc hconn R₀ hR₀ P₀ hP₀ * 3 * Cdl₂ +
      (R₀.L : ℝ) ^ (2 : ℕ) * Cdl₂) (by positivity) le_rfl e14
    linarith only [h1, h2, h3]
  · exact keyγ hCj.le hsy e15
  · -- `4MB_rα₀ + 2α₁ ≤ 6c_sc'_Γ`
    rw [← hM, hLr]
    have h1 : M * (Q.Br * α₀) + M * α₁ ≤ cs * cΓ := by
      have := hs.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hcs.le)
      linarith only [this]
    have h2 : α₁ ≤ M * α₁ := le_mul_of_one_le_left hα₁.le hM1
    have h3 : 0 ≤ M * (Q.Br * α₀) := by positivity
    have h4 := mul_le_mul_of_nonneg_right e16 hcΓ.le
    have h5 : 0 < (R₀.L : ℝ) * cΓ := by positivity
    linarith only [h1, h2, h3, h4, h5, hα₁]
  · exact keyγ (by norm_num) h0y e17
  · exact key (by norm_num) h0y e18
  · have := key (by norm_num) h1y e18
    linarith only [this, hα₁]
  · have := key zero_le_one h1y e19
    linarith only [this]
  · exact key (Real.sqrt_nonneg _) h0y e20

/-- **The conditions on the field**: `x = g‖A‖` is at most `ε^f`; `η` is a size of the fields of the walks. -/
structure StepField (θ c₁₂ C₁₉ κp Cbc Cb η r x : ℝ) : Prop where
  ηB : 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
    rowF hG (hS R₀) rM (LAc.Cbd G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) (3 * x) ≤ η
  s1 : 16 * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * LAc.Cbr G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) * (3 * x)) ≤
    a7 (hS R₀) rM
  s2 : 16 * (Cul (hS R₀) rM * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) *
    LAc.Cbr G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) * (3 * x)) ^ (2 : ℕ)) ≤ a7 (hS R₀) rM
  d1 : (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * LAc.Cbd G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) * (3 * x) ≤
    a7 (hS R₀) rM
  d2 : 16 * Real.exp (112 * κp) *
    rowF hG (hS R₀) rM (LAc.Cbd G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM) (3 * x) ≤ c₁₂
  C1 : (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbc) * x ≤ a7 (hS R₀) rM
  C2 : Cul (hS R₀) rM * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbc) * x) ^ (2 : ℕ) ≤ a7 (hS R₀) rM
  b1 : (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cb) * x ≤ a7 (hS R₀) rM
  b2 : 16 * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cb x ≤ c₁₂
  ηb : 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cb x ≤ η
  lt : x < r

/-- **The conditions on the field hold for `g‖A‖ ≤ ε^f`**, `ε^f` small. -/
theorem exists_stepField (θ C₁₉ κp Cbc Cb : ℝ) {c₁₂ η r : ℝ} (hc₁₂ : 0 < c₁₂) (hη : 0 < η) (hr : 0 < r) :
    ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ εf₀ →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM θ c₁₂ C₁₉ κp Cbc Cb η r x := by
  have ha7 : 0 < a7 (hS R₀) rM := a7_pos hrM
  have ev : ∀ {f : ℝ → ℝ} {t : ℝ}, Continuous f → f 0 < t → ∀ᶠ x in 𝓝 (0 : ℝ), f x < t := fun hf h =>
    hf.continuousAt.eventually_lt continuousAt_const h
  have hrow : ∀ C : ℝ, Continuous (rowF hG (hS R₀) rM C) := fun C => by unfold rowF; fun_prop
  have hrow0 : ∀ C : ℝ, rowF hG (hS R₀) rM C 0 = 0 := fun C => by unfold rowF; ring
  have hrow3 : ∀ C : ℝ, Continuous fun x : ℝ => rowF hG (hS R₀) rM C (3 * x) := fun C =>
    (hrow C).comp (continuous_const.mul continuous_id)
  generalize hCbd : LAc.Cbd G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM = Cbd
  generalize hCbr : LAc.Cbr G hG hGc hconn hN R₀ c11 P₀ hP₀ (hS R₀) h28 rM hrM = Cbr
  have H := ((ev (t := η) (f := fun x => 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
      rowF hG (hS R₀) rM Cbd (3 * x)) (continuous_const.mul (hrow3 _)) (by simp [hrow0, hη])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => 16 * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbr) * (3 * x))) (by fun_prop) (by simp [ha7])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => 16 * (Cul (hS R₀) rM * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbr) * (3 * x)) ^ (2 : ℕ)))
      (by fun_prop) (by simp [ha7])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbd) * (3 * x)) (by fun_prop) (by simp [ha7])).and
    ((ev (t := c₁₂) (f := fun x => 16 * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cbd (3 * x)) (continuous_const.mul (hrow3 _))
      (by simp [hrow0, hc₁₂])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbc) * x) (by fun_prop) (by simp [ha7])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => Cul (hS R₀) rM * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbc) * x) ^ (2 : ℕ)) (by fun_prop)
      (by simp [ha7])).and
    ((ev (t := a7 (hS R₀) rM) (f := fun x => (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cb) * x) (by fun_prop) (by simp [ha7])).and
    ((ev (t := c₁₂) (f := fun x => 16 * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cb x) (continuous_const.mul (hrow _))
      (by simp [hrow0, hc₁₂])).and
    ((ev (t := η) (f := fun x => 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cb x)
      (continuous_const.mul (hrow _)) (by simp [hrow0, hη])).and
    (ev (t := r) (f := fun x => x) continuous_id hr)))))))))))
  obtain ⟨d, hd, H⟩ := Metric.eventually_nhds_iff.1 H
  refine ⟨d / 2, half_pos hd, fun x hx0 hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := H (y := x) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; linarith only [hx, hd])
  subst hCbd hCbr
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le, h9.le, h10.le, h11⟩

end RetainedUnit
end CoreLean

end
