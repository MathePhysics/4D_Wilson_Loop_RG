module

public import CoreLean.LABgBounds
public import CoreLean.LABgCont
public import CoreLean.LABgIdentity
public import CoreLean.LABgLocal
public import CoreLean.LAStepBundle

@[expose] public section

/-! # The clauses of the background

BALABAN_CORE.tex, `prop:localised-action`(i), (iii), (iv) at the background, and the dependence on `A` in `Y` only, for the
potentials `StepPot.Vb`, with the numbers chosen in the order of the core.
* `Potential.Bounds.mono`, `exists_cube_domain`.
* `bgClause`, `bg_claim`: (i), (iii), and the dependence on `A`.
* `bgContClause`, `bg_cont_claim`: (iv). -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

/-- The bounds with larger constants. -/
theorem Potential.Bounds.mono {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    {W : Potential 𝒢} {Y : Set 𝒢.Tr} {C C' E₀ εf : ℝ} {q q' : ℕ} {A : 𝒢.Fld} (h : W.Bounds Y C E₀ εf q A) (hC0 : 0 ≤ C)
    (hC : C ≤ C') (hq : q ≤ q') (hE : 0 ≤ E₀) (hε : 0 ≤ εf) : W.Bounds Y C' E₀ εf q' A := by
  have hM : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ (by exact_mod_cast R₀.Lpos)
  have hp : ((R₀.L : ℝ) ^ mM) ^ q ≤ ((R₀.L : ℝ) ^ mM) ^ q' := pow_le_pow_right₀ hM hq
  have hp0 : 0 ≤ ((R₀.L : ℝ) ^ mM) ^ q := by positivity
  have hC' : 0 ≤ C' := hC0.trans hC
  exact ⟨h.eq, h.symm, fun b b' => (h.form b b').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hC hε) hp hp0 (by positivity)) (Real.exp_pos _).le),
    h.rest.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hE) hε) hp hp0 (by positivity)) (Real.exp_pos _).le)⟩

/-- A cube of `π_n` is a domain of `𝐃_n`. -/
theorem exists_cube_domain (S : SeqDom) (n : ℕ) : ∃ Y : Set (Tor (ellT S.L S.mT)), IsLocDomain S n Y ∧ Y.Nonempty := by
  obtain ⟨d, hd, h0⟩ := cells_cover (gridSide_pos S S.mM n) (0 : Tor (ellT S.L S.mT))
  refine ⟨cubesOf S (gridSide S (S.L ^ S.mM) n) {d}, ⟨{d}, singleton_subset_iff.2 hd, rfl, fun c hc c' hc' => ?_⟩, 0,
    mem_iUnion₂.2 ⟨d, rfl, h0⟩⟩
  rw [mem_singleton_iff.1 hc, mem_singleton_iff.1 hc']

variable (ρ : RefNumbers) (βd : ℝ) (mB RB : ℕ)

/-- **(i), (iii), and the dependence on `A`, at the background.** -/
def bgClause (a₈ aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ q C₁₀ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ _ _ α₀ α₁ D =>
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IdentityAt 𝒢 𝒞 rM a₈ εf (D.Vb 𝒞 hE₀) ∧
      ∀ Y, 𝒢.YMeets Y → ∀ A, 𝒢.IsRealField 𝒞.g εf A →
        (D.Vb 𝒞 hE₀ Y).Bounds Y C₁₀ E₀ εf q A ∧
        ∀ A', 𝒢.IsRealField 𝒞.g εf A' → 𝒢.AgreeOn Y A A' → (D.Vb 𝒞 hE₀ Y).Each fun f => f A = f A'

/-- **(iv) at the background.** -/
def bgContClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ _ _ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ _ _ α₀ α₁ D =>
    ∀ {Pm : Type} [TopologicalSpace Pm] (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), Couplings.Cont 𝒢 𝒞 →
    (∀ x, BgArgs 𝒢.OD (𝒞 x).T 𝒢.D.U) → ∀ (h₀ : Pm) (A : 𝒢.Fld), (𝒞 h₀).g * ‖A‖ < εf → ∀ Y, 𝒢.YMeets Y →
      ContinuousAt (fun h => (D.Vb (𝒞 h) hE₀ Y).V A) h₀

variable {ρ βd}

theorem bg_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) {rL : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rL → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ rL / (16 * Lr (hS R₀))) {ā : ℝ} (hā : 0 < ā) (C : ℝ) :
    ∃ aV0 aV1 B₃ εs a₈ : ℝ, 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εs ∧ 0 < a₈ ∧ OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εs ∧
      StepFieldsExist hG R₀ rM aV0 aV1 B₃ εs ∧
      StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εs
        (bgClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB a₈ aV0 aV1 B₃ εs) := by
  obtain ⟨cub, mb, Rb, CSb, ab, CEb, δEb, qb, hcub, hab, -, hCEb, hδEb, HB⟩ :=
    bg_bounds G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hsimple hrM ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1
  obtain ⟨md, R₂, Nw, aV0, aV1, B₃, εs, a₈, cui, mi, Ri, ai, haV1, hB₃, hεs, ha₈, hcui, hai, hbd, hSD, hFE, HI⟩ :=
    bg_identity G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hrM hLog hrMG hā C
  obtain ⟨cul, hcul, HL⟩ := bg_local G hG hGc hconn hN R₀ hR₀ P₀ hrM
  refine ⟨aV0, aV1, B₃, εs, a₈, haV1, hB₃, hεs, ha₈, hbd, hSD, hFE, min ab (min ai 1), CEb, δEb, qb, 0, lt_min hab (lt_min hai one_pos),
    hCEb, hδEb, fun RW _ => ⟨min cub (min cui (min cul (1 / 256))), 0,
      lt_min hcub (lt_min hcui (lt_min hcul (by norm_num))), fun F _ hFβ _ _ _ _ hFc => ?_⟩⟩
  have hF1 := hFc.trans (min_le_left _ _)
  have hF2 := hFc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hF3 := hFc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hF4 := hFc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨mw1, Z1⟩ := exists_stepSizes R₀ hR₀ hθ P₀.δ_pos
  obtain ⟨mw2, Z2⟩ := exists_stepSizes R₀ hR₀ hθ P₀.δ_pos
  obtain ⟨mw3, hmw3⟩ : ∃ m : ℕ, Nw ≤ R₀.L ^ m := ⟨Nw, (Nat.lt_pow_self (by omega)).le⟩
  refine ⟨max (max mw1 mw2) (max md mw3), fun mw hmw c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩
  have hmdw : md ≤ mw := (le_max_left _ _).trans ((le_max_right _ _).trans hmw)
  have hNw : Nw ≤ R₀.L ^ mw :=
    hmw3.trans (Nat.pow_le_pow_right R₀.Lpos ((le_max_right _ _).trans ((le_max_right _ _).trans hmw)))
  replace hmw := (le_max_left _ _).trans hmw
  obtain ⟨X1, -, Z1⟩ := Z1 mb Rb CSb mw ((le_max_left _ _).trans hmw)
  obtain ⟨X2, -, Z2⟩ := Z2 mi Ri 0 mw ((le_max_right _ _).trans hmw)
  obtain ⟨crlb, cαb, hcrlb, hcαb, HB⟩ := HB F hFβ hF1 hF4 c₁₂ C₁₉ C₁₇ h12 h19 h17
  obtain ⟨crli, cαi, hcrli, hcαi, HI⟩ := HI F hF2 hF4 c₁₂ C₁₉ C₁₇ h12 h19 h17
  obtain ⟨crll, hcrll, HL⟩ := HL F hF3 hF4 c₁₂ C₁₉ h12 h19
  refine ⟨0, min crlb (min crli crll), 1, 1, 1, min cαb cαi, max X1 (max X2 (((R₂ + 1) * R₀.L ^ md : ℕ) : ℝ)),
    lt_min hcrlb (lt_min hcrli hcrll), one_pos, one_pos, one_pos, lt_min hcαb hcαi, ?_⟩
  intro K e1 e2 e3 e4 e5 _ _ ham _ _ hcrl _ _ _ hcα κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hκ2 : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ := by unfold kappaL at hκ; linarith only [hκ]
  have hma := hmma.trans ham
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨C₁₀b, εb, hC₁₀b, hεb, HB⟩ := HB κ hκ mm hmm (hma.trans (min_le_left _ _))
  refine ⟨C₁₀b, fun q hq C₁₀ hC mM hE hX a₃ a₅ γ h3 h5 hγ hγl => ?_⟩
  have hγb := hγl.trans (mul_le_mul_of_nonneg_right (hcrl.trans (min_le_left _ _)) hexp.le)
  have hγi := hγl.trans (mul_le_mul_of_nonneg_right (hcrl.trans ((min_le_right _ _).trans (min_le_left _ _))) hexp.le)
  have hγL := hγl.trans (mul_le_mul_of_nonneg_right (hcrl.trans ((min_le_right _ _).trans (min_le_right _ _))) hexp.le)
  obtain ⟨εi, hεi, HI⟩ := HI (2 ^ (10 : ℕ) * κ) hκ2 mm hmm (hma.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hma.trans ((min_le_right _ _).trans (min_le_right _ _))) a₃ a₅ h3 h5 γ hγ hγi
  refine ⟨min εb (min εi (crll * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))))), lt_min hεb (lt_min hεi (by positivity)),
    fun εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒞 hE₀' hargs => ?_⟩
  have hνβ : ν.βd = βd := by rw [← 𝒢.numbers.βd_eq, ← D.step.βF, hFβ]
  have hϱ : P₀.ϱ ≤ ν.layer.ϱb := by
    have h := D.step.ϱ_le
    rw [𝒢.numbers.layer_eq] at h
    exact (𝒢.numbers.P_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm.le.trans h
  have hα0 := D.step.α₀_pos
  have hα1 := D.step.α₁_pos
  have hBb := D.bg_sm.trans (mul_le_mul_of_nonneg_right (hcα.trans (min_le_left _ _)) hmm.le)
  have hBi := D.bg_sm.trans (mul_le_mul_of_nonneg_right (hcα.trans (min_le_right _ _)) hmm.le)
  have h1 : ∀ A : 𝒢.Fld, 𝒞.g * ‖A‖ < εf → ∀ Y : Set 𝒢.Tr, IsLocDomain 𝒢.S n Y → Y.Nonempty → _ := fun A hA =>
    HB εf hεf (hεfl.trans (min_le_left _ _)) γ hγb mM hE α₀ α₁ E₀ hα0 hα1 D.step.min_eq hE₀ ν hνβ hϱ aV0 aV1 B₃ εs cloc k n
      𝒢 cloc D.cloc_pos hBb D.reg D.cloc_le D.step.M_ge D.hj K.mw D.hmw' D.hC K.B a₃ a₅ D.O
      (D.sizes_of Z1 ((le_max_left _ _).trans hX)) D.hmn 𝒞 hE₀' A hA hargs
  obtain ⟨Y₀, hY₀, hY₀n⟩ := exists_cube_domain 𝒢.S n
  have hrows : ∀ A : 𝒢.Fld, 𝒞.g * ‖A‖ < εf → D.O.RowsLe 𝒞.g A ∧
      D.O.TermsGood 𝒢.OD D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀' j).E) 𝒞.cutβ (2 ^ (10 : ℕ) * κ) A := fun A hA =>
    ⟨(h1 A hA Y₀ hY₀ hY₀n).1, (h1 A hA Y₀ hY₀ hY₀n).2.1⟩
  have hX3 : (R₂ + 1) * 𝒢.S.L ^ md ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    rw [𝒢.L_eq, 𝒢.mM_eq]
    exact_mod_cast h
  have hL1 : 1 < 𝒢.S.L := by have := 𝒢.S.three_le_L; omega
  have hmd : md ≤ 𝒢.S.mM := (Nat.pow_le_pow_iff_right hL1).1 ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hX3)
  have hR2 : R₂ ≤ (reblockOf 𝒢.S md hmd).R := by
    show R₂ ≤ 𝒢.S.R * 𝒢.S.L ^ (𝒢.S.mM - md)
    have h4 : (R₂ + 1) * 𝒢.S.L ^ md ≤ 𝒢.S.L ^ (𝒢.S.mM - md) * 𝒢.S.L ^ md := by
      rw [← pow_add, Nat.sub_add_cancel hmd]; exact hX3
    have h5 := Nat.le_of_mul_le_mul_right h4 (pow_pos 𝒢.S.Lpos md)
    exact ((Nat.le_succ _).trans h5).trans (Nat.le_mul_of_pos_left _ (by have := D.hRS; omega))
  have hid : IdentityAt 𝒢 𝒞 rM a₈ εf (bgPot D.O D.hmn 𝒞.g (fun j => (𝒞.cutT hE₀' j).E) 𝒞.cutβ) :=
    HI εf (hεfl.trans ((min_le_right _ _).trans (min_le_left _ _))) ν κ ρ α₀ α₁ E₀ hα0 hα1 D.step.min_eq
      (hνβ.le.trans hβb) (hνβ ▸ hβ0.le) (hFβ.trans hνβ.symm) hϱ cloc k n mM 𝒢 cloc D.cloc_pos hBi 𝒢.small D.step.M_ge
      hmd hR2 D.hj K.mw D.hmw' D.hC K.B hmdw (by rw [𝒢.L_eq]; exact hNw) D.support D.O 0 P₀.δ
      (D.sizes_of Z2 (((le_max_left _ _).trans (le_max_right _ _)).trans hX)) D.hmn 𝒞 hE₀' hargs fun A hA => hrows A hA.1.small
  refine ⟨?_, fun Y hY A hA => ?_⟩
  · obtain ⟨m, hm, σ, α, a₄, BH, C₆, d, i1, i2, i3, i4, i5, i6⟩ := hid
    exact ⟨m, hm, σ, α, a₄, BH, C₆, d, i1, i2, i3, i4, i5, i6.1, fun A hA Un hU => (i6.2 A hA Un hU).trans
      (finsum_congr fun Y => finsum_congr fun hY =>
        congrArg (fun W : Potential 𝒢 => W.V A) (D.Vb_eq 𝒞 hE₀' (hY.2.mono inter_subset_left)).symm)⟩
  · have hYn : Y.Nonempty := hY.2.mono inter_subset_left
    rw [D.Vb_eq 𝒞 hE₀' hYn]
    have hl := HL (2 ^ (10 : ℕ) * κ) hκ2 γ εf hγL (hεfl.trans ((min_le_right _ _).trans (min_le_right _ _))) ν κ mm aV0 aV1 B₃
      εs cloc k n mM 𝒢 D.hj K.mw D.hmw' D.hC K.B a₃ a₅ cloc K.C₁₇ D.O mb Rb CSb P₀.δ
      (D.sizes_of Z1 ((le_max_left _ _).trans hX)) D.hmn 𝒞.g 𝒞.g_pos (fun j => (𝒞.cutT hE₀' j).E) 𝒞.cutβ A hA.1.small Y hY.1
    obtain ⟨r1, r2, r3, r4⟩ := h1 A hA.1.small Y hY.1 hYn
    exact ⟨Potential.Bounds.mono G ⟨hl.1, hl.2.1, r3, r4⟩ hC₁₀b.le hC hq hE₀' hεf.le, fun A' hA' hag =>
      hl.2.2 A' hA'.1.small r1 (hrows A' hA'.1.small).1 r2 (hrows A' hA'.1.small).2 hag⟩

theorem bg_cont_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (bgContClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cub, mb, Rb, CSb, ab, CEb, δEb, hcub, hab, -, hCEb, hδEb, HB⟩ :=
    bg_cont G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hsimple hrM ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1
  refine ⟨ab, CEb, δEb, 0, 0, hab, hCEb, hδEb, fun RW _ => ⟨min cub (1 / 256), 0, lt_min hcub (by norm_num),
    fun F _ hFβ _ _ _ _ hFc => ?_⟩⟩
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨mw1, Z1⟩ := exists_stepSizes R₀ hR₀ hθ P₀.δ_pos
  refine ⟨mw1, fun mw hmw c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩
  obtain ⟨X1, -, Z1⟩ := Z1 mb Rb CSb mw hmw
  obtain ⟨crlb, cαb, hcrlb, hcαb, HB⟩ :=
    HB F hFβ (hFc.trans (min_le_left _ _)) (hFc.trans (min_le_right _ _)) c₁₂ C₁₉ C₁₇ h12 h19 h17
  refine ⟨0, crlb, 1, 1, 1, cαb, X1, hcrlb, one_pos, one_pos, one_pos, hcαb, ?_⟩
  intro K e1 e2 e3 e4 e5 _ _ ham _ _ hcrl _ _ _ hcα κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨εb, hεb, HB⟩ := HB κ hκ mm hmm (hmma.trans ham)
  refine ⟨0, fun q _ C₁₀ _ mM hE hX a₃ a₅ γ h3 h5 hγ hγl => ⟨εb, hεb, ?_⟩⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D Pm _ 𝒞 hE₀' hC hargs h₀ A hA Y hY
  have hνβ : ν.βd = βd := by rw [← 𝒢.numbers.βd_eq, ← D.step.βF, hFβ]
  have hϱ : P₀.ϱ ≤ ν.layer.ϱb := by
    have h := D.step.ϱ_le
    rw [𝒢.numbers.layer_eq] at h
    exact (𝒢.numbers.P_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm.le.trans h
  have hYn : Y.Nonempty := hY.2.mono inter_subset_left
  have h := HB εf hεf hεfl γ (hγl.trans (mul_le_mul_of_nonneg_right hcrl hexp.le)) mM hE α₀ α₁ E₀ D.step.α₀_pos D.step.α₁_pos
    D.step.min_eq hE₀ ν hνβ hϱ aV0 aV1 B₃ εBF cloc k n 𝒢 cloc D.cloc_pos
    (D.bg_sm.trans (mul_le_mul_of_nonneg_right hcα hmm.le)) D.reg D.cloc_le D.step.M_ge D.hj K.mw D.hmw' D.hC K.B a₃ a₅ D.O
    (D.sizes_of Z1 hX) D.hmn 𝒞 hE₀' hC h₀ A hA hargs Y hY.1 hYn
  simp only [D.Vb_eq _ hE₀' hYn]
  exact h

end RetainedUnit
end CoreLean

end
