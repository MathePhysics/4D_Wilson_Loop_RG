module

public import CoreLean.WalkIsWideStep
public import CoreLean.LACubeBg
public import CoreLean.ZoneChartAll
public import CoreLean.LAStepSizes
public import CoreLean.LAStepBg

@[expose] public section

/-! # The objects of a step in the proof of `prop:localised-action`

The parts of `prop:localised-action` are proved for given families of `prop:parameter-field`, a given setting of the
coordinates, gauges of the cubes, and charts of the boxes. This file chooses them once for a step.
* `WalkNums` : the numbers which determine the families of `prop:parameter-field`.
* `StepObjs` : the objects of a step at a background `U`, with the facts on them which the parts of the proposition use.
  They depend on the geometry and the background only, not on the coupling and the old terms.
* `exists_stepObjs` : they exist for `M` large and a background with a small constant. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The numbers of the families of `prop:parameter-field`**: the radii `R_W`, `R_X`, the exponents `m'`, `e` of the block
sizes of the local inverses, and the constants of the domains and of the bounds. -/
structure WalkNums where
  RW : ℕ
  RX : ℕ
  m' : ℕ
  e : ℕ
  hRW : 2 ≤ RW
  hRXW : RX ≤ RW
  hme : m' + 1 ≤ e
  β : ℝ
  ccube : ℝ
  cE : ℝ
  γb : ℝ
  δ : ℝ
  β_pos : 0 < β
  β_lt : β < 1
  ccube_pos : 0 < ccube
  cE_pos : 0 < cE
  cE_le : cE ≤ ccube
  δ_pos : 0 < δ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

set_option hygiene false in
local notation "wH" => trip3W (tωP hD F.RW F.hRW) (walkZ hD F.RW) (tωM hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme heM hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG hD F.hRW) (walkZ hD F.RW) (tωY hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme heM hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme heM hD G hG F.hRW F.hRXW F.γb

/-- **The objects of a step at the background `U`** (see the module documentation). -/
structure StepObjs (hG : G.LieInput) (rM : ℝ) (F : WalkNums) {S : SeqDom} {n : ℕ} (hj : n < S.k) {mw : ℕ}
    (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT (TT).L (TT).mT)))
    [Fact (S.IsWide ΩD)] (Q : PairSetting hG S) (U : Config N (SequenceAverages.N0 S)) (γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ) where
  hM : 12 ≤ (TT).L ^ (TT).mM
  hR : 12 * (TT).L ≤ (TT).R
  heM : F.e + 1 ≤ (TT).mM
  hD : GridDirichlet (TT) hM hR ΩD
  /-- the conclusions of `prop:parameter-field` -/
  pf : ∀ Yc, PFConclusions hG S.mM n Yc κp F.β B F.δ (F.δ / 4) F.ccube F.cE γ F.RX wH fH w0 f0 wT fT c₁₂ C₁₉ a₃ a₅
  loc : ∀ Yc, PFLocalisation hG S.mM n Yc κp F.β F.ccube F.cE γ F.RX wH fH w0 f0 wT fT c₁₂ a₃ a₅
  mono : ∀ Yc, PFMono hG S.mM n Yc κp F.β F.ccube F.cE γ F.RX wH fH w0 f0 wT fT c₁₂ a₃ a₅
  /-- part (i) of `prop:parameter-field` for the families, and the rate against the block size -/
  fam : ∃ aw, ParamFamilies hG (TT) F.hme heM hD F.hRW F.hRXW F.β γ F.γb aw F.ccube F.cE B F.δ
  κp_nonneg : 0 ≤ κp
  rate : 2 ^ 14 * κp ≤ F.δ * (S.L : ℝ) ^ S.mM
  /-- the background quadruple -/
  bg : StepBg hG (TT) hD F.RW F.RX F.ccube F.cE γ F.β fH f0 fT U (bgV hG (TT) U) U
  /-- the coordinate setting -/
  σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n
  σ_ref : σ.Vref = averaged S U n
  σ_c : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n
  σ_b : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n
  σ_real : σ.IsReal
  σ_good : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
    GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)
  /-- the charts and the gauges of the cubes -/
  cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
    CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1
  gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
    CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb (baseSite S m k.1)
  cube : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
    BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (cc m k) (gg m k)
  /-- the charts of the boxes -/
  cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj
  c₀ : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}) (j : ℕ) (hj : j ≤ S.k),
    ZoneChart S Q (cube0 S m k.1) j hj

/-- **The objects of a step exist** (see the module documentation), for `M_w ≥ M_w⁰`, `M ≥ M₀`, `γ ≤ γ₀`, and a background
with a constant `α_b`, `Mα_b ≤ c min{1, γ}`. -/
theorem exists_stepObjs (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {rM : ℝ} (hrM : 0 < rM) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβb : β ≤ P₀.βb) (RW RX : ℕ) (hRW : 2 ≤ RW) (hRX : 32 * R₀.L ≤ RX) (hRXW : RX ≤ RW) (cu : ℝ) (hcu : 0 < cu)
    (mlow : ℕ) :
    ∃ (F : WalkNums) (C₁₇ : ℝ) (mw₀ : ℕ), F.RW = RW ∧ F.RX = RX ∧ F.β = β ∧ F.ccube ≤ cu ∧ mlow ≤ F.m' ∧ F.e = F.m' + 2 ∧
      0 < C₁₇ ∧
    ∀ mw : ℕ, mw₀ ≤ mw → ∃ (M₀ B γ₀ c₁₂ C₁₉ cα : ℝ) (R3 R5 : ℝ → ℝ), 0 < B ∧ 0 < γ₀ ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧ 0 < cα ∧
      (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → ∀ hj : n < S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R →
      (∀ j, n + 1 < j → S.Ω j = ∅) → M₀ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT (TT).L (TT).mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (TT) hM hR ΩD) → ∀ (Q : PairSetting hG S), Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd = β →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
      (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (αb : ℝ), 0 < αb → (S.L : ℝ) ^ S.mM * αb ≤ cα * min 1 γ →
      (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds (S := S) hG W U αb → CriticalField S hG U →
      retainedSecondProjectedGreen (S := TT) hG ΩD U (current (PairConcrete.aC (TT)) hG U)
        (current (PairConcrete.aC (TT)) hG U) = 0 →
    ∀ κp : ℝ, 0 ≤ κp → 2 ^ 14 * κp ≤ F.δ * (S.L : ℝ) ^ S.mM → γ * Real.exp (112 * κp) ≤ c₁₂ →
      Nonempty (StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ (R3 κp) (R5 κp) αb C₁₇) := by
  have hLp := R₀.Lpos
  have hhR : 1 ≤ hS R₀ := by change 1 ≤ (R₀.L - 1) / 2; omega
  obtain ⟨m', e, mw₀, hme, aw, ccube, cE, γb, δ, hml, he2, haw, hcc, hccu, hcE, hcEc, -, hδ, HF⟩ :=
    step_families hG hGc hconn R₀ h28 β hβ0 hβ1 RW RX hRW hRX hRXW cu hcu mlow
  -- the numbers of the families as one opaque object
  obtain ⟨F, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉⟩ : ∃ F : WalkNums, F.RW = RW ∧ F.RX = RX ∧ F.m' = m' ∧ F.e = e ∧ F.β = β ∧
      F.ccube = ccube ∧ F.cE = cE ∧ F.γb = γb ∧ F.δ = δ :=
    ⟨⟨RW, RX, m', e, hRW, hRXW, hme, β, ccube, cE, γb, δ, hβ0, hβ1, hcc, hcE, hcEc, hδ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
  subst e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  -- the index types contain the proofs of the inequalities: take those of `F`
  obtain rfl : hRW = F.hRW := rfl
  obtain rfl : hRXW = F.hRXW := rfl
  obtain rfl : hme = F.hme := rfl
  obtain ⟨mw₁, HB⟩ := step_background_adm G hG hGc hconn R₀ h28 F.RW
  obtain ⟨c₁₁, C₁₇, cbg, hc₁₁, hC₁₇, hcbg, HC⟩ := bgCube_exists G hG hGc hconn hN R₀ (by omega) P₀ hP₀
  obtain ⟨αul, hαul, -, Hσ⟩ := retained_unit_linearising_step_of_support G hGc hG (hS R₀) hhR rM hrM
  obtain ⟨εR, hεR, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS R₀) hhR
  obtain ⟨δg, hδg, HV⟩ := goodAt_step G hG hGc (hS R₀) hhR
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := id hP₀
  refine ⟨F, C₁₇, max mw₀ mw₁, rfl, rfl, rfl, hccu, hml, he2, hC₁₇, fun mw hmw => ?_⟩
  obtain ⟨M₀, B, γ₀, c₁₂, C₁₉, R3, R5, hB, hγ₀, hc₁₂, hC₁₉, hR35, HF⟩ := HF mw ((le_max_left _ _).trans hmw)
  obtain ⟨M₁, HB⟩ := HB mw ((le_max_right _ _).trans hmw)
  obtain ⟨cb, hcb, HB⟩ := HB aw F.ccube F.cE haw hcE hcEc
  -- the bound of the constant of the background: all the conditions read `Xα_b ≤ t`
  have hL0 : (0 : ℝ) < (R₀.L : ℝ) := by exact_mod_cast hLp
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  have hCd0 : 0 < P₀.C_d' := P₀.C_d'_pos
  have haV1' : 0 < P₀.aV1' := P₀.aV1'_pos
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨cα, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, hcα⟩ :=
    ((ev 1 cb hcb).and ((ev 2 cbg hcbg).and ((ev ((R₀.L : ℝ) ^ 2) cbg hcbg).and
      ((ev ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * 2)) cbg hcbg).and ((ev (P₀.C_d' * 2) P₀.aV1' haV1').and
      ((ev 2 P₀.aV1 haV1).and ((ev 2 c₁₁ hc₁₁).and ((ev (C₁₇ * 2) (1 / 2) one_half_pos).and
      ((ev 1 P₀.aV0 haV0).and ((ev 2 αul hαul).and ((ev ((R₀.L : ℝ) ^ 2) δg hδg).and
      ((ev ((R₀.L : ℝ) ^ 2) εR hεR).and self_mem_nhdsWithin)))))))))))).exists
  have hcα : 0 < cα := hcα
  refine ⟨max M₀ M₁, B, γ₀, c₁₂, C₁₉, cα, R3, R5, hB, hγ₀, hc₁₂, hC₁₉, hcα, hR35, ?_⟩
  intro γ hγ hγ₀' S n hSL hj h10 h27 hΩ hM₀ hmw' hC ΩD hWD hDc Q hSame hϱ hMQ hQβ W hWs hW1 U αb hαb hαc hUG hreg hcrit hland κp hκp hδM hγκ
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  -- `α_b ≤ Mα_b ≤ c`
  have hy : (S.L : ℝ) ^ S.mM * αb ≤ cα := hαc.trans (mul_le_of_le_one_right hcα.le (min_le_left _ _))
  have hαy : αb ≤ (S.L : ℝ) ^ S.mM * αb := le_mul_of_one_le_left hαb.le hM1
  have hα1 : αb ≤ cα := hαy.trans hy
  have key : ∀ {X t : ℝ}, 0 ≤ X → X * cα ≤ t → X * αb ≤ t := fun hX h => (mul_le_mul_of_nonneg_left hα1 hX).trans h
  have keyM : ∀ {X t : ℝ}, 0 ≤ X → X * cα ≤ t → X * ((S.L : ℝ) ^ S.mM * αb) ≤ t := fun hX h =>
    (mul_le_mul_of_nonneg_left hy hX).trans h
  obtain ⟨e_m₁, e_R₁, e_R₂, e_aV0, e_aV1, e_B₃, e_Cd, e_Cd', e_δM, e_aV1', -⟩ := id hSame
  -- the sizes
  have hML : 2 * S.L ≤ S.L ^ S.mM := by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
    calc 2 * S.L ≤ 2 * (27 + S.L) * 1 := by omega
      _ ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.mul_le_mul_left _ h1
      _ ≤ _ := hMQ
  have hRM : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
  have hRM27 : 27 * S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul_right _ h27
  obtain ⟨hM, hR, heM, hD, -, hPF, H⟩ := HF γ hγ hγ₀' S n hSL hj h10 ((le_max_left _ _).trans hM₀) hmw' hC ΩD hDc
  obtain ⟨hadm, hW⟩ := HB γ hγ S n hSL hj h10 ((le_max_right _ _).trans hM₀) hmw' hC hM hR hD F.β F.RX W hWs U αb hαb.le
    hUG hreg
    (by
      have h1 : αb ≤ cα * min 1 γ := hαy.trans hαc
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [a1]) (lt_min one_pos hγ).le))
  -- the coordinate setting
  have hstep : IsStepSequence S n (S.L ^ S.mM) := ⟨hj, hΩ, le_rfl, h27⟩
  have hdataG : ∀ c, layerData S U c ∈ G.carrier := (parentChart_of_support hG hW1 (hSh.symm ▸ hReg) hUG hreg hαb.le
    (by rw [hLr]; exact key (by positivity) a12) (by omega)).layerData_mem
  have hcol : SupportCollar S W := supportCollar_of_three hW1
  obtain ⟨σ, hσc, hσb, hσV, -, -⟩ := Hσ S hSh hstep (by omega) hW1 U hUG hreg hαb.le (key (by norm_num) a10)
    (layerData S U) hdataG rfl
  have hσr : σ.IsReal := vref_isReal S hG hj U (hSh.symm ▸ hReg) hW1 hUG hreg hαb.le
    (by rw [hLr]; exact key (by positivity) a12) (by omega) σ hσV hσb
  have hgood := HV S hSh (by omega) hj (hΩ _ (by omega)) hcol U αb hαb.le (by rw [hLr]; exact key (by positivity) a11) hUG hreg
  -- the cubes
  have hcub := fun (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}) =>
    HC S Q hSL hSame hϱ hMQ h10 (by omega) (by rw [hQβ]; exact hβ0.le) (by rw [hQβ]; exact hβb) hcol U hUG
      (retainedBaseFieldBounds_mono hreg (by rw [e_aV0]; linarith only [key zero_le_one a9])) hcrit αb hαb hreg
      (by have := keyM zero_le_two a2; linarith only [this]) (by linarith only [key zero_le_two a2, hαb])
      (by rw [hLr]; exact key (by positivity) a3)
      (by rw [hLr, e_B₃]; have := key (by positivity) a4; linarith only [this])
      (by rw [e_Cd', e_aV1']; have := key (by positivity) a5; linarith only [this])
      (by rw [e_aV1]; exact key zero_le_two a6)
      (by have := keyM zero_le_two a7; linarith only [this])
      (by have := keyM (by positivity) a8; linarith only [this])
      m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 k.2
  choose cc gg hcub using hcub
  -- the charts
  have hZ : ∀ (l : ℕ) (hl : l ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) Z →
      Nonempty (ZoneChart S Q Z l hl) := fun l hl Z hZ =>
    zone_chart_all hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hMQ hl hZ
  have hbox : ∀ τ : OldTerm S, IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) (box S n τ) := fun τ =>
    isCubeUnion_lower S (n := level S n τ.set - 1)
      (by have := (level_spec (S := S) n τ.set).1; omega) (Nat.zero_le _) (Zl_isCubeUnion S _ τ.set)
  have hc0 : ∀ (m : Fin (n + 1)) (k : Fin 4 → Fin (StepCubes.stepQ S m)),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) 0) (cube0 S m k) := fun m k =>
    cube0_isCubeUnion_lower S (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k (j := 1) le_rfl (Nat.le_add_left _ _)
  have H' := H κp hκp hδM hγκ
  exact ⟨{ hM := hM, hR := hR, heM := heM, hD := hD
           pf := fun Yc => (H' Yc).1
           loc := fun Yc => (H' Yc).2.1
           mono := fun Yc => (H' Yc).2.2
           fam := ⟨aw, hPF⟩, κp_nonneg := hκp, rate := hδM
           bg := stepBg_of_families hG hGc (TT) F.hme heM hD F.hRW F.hRXW hPF U hUG hW hadm hland
           σ := σ, σ_ref := hσV, σ_c := hσc, σ_b := hσb, σ_real := hσr
           σ_good := fun y hy => by rw [hσV]; exact hgood y hy
           cc := cc, gg := gg, cube := hcub
           cZ := fun τ hj => Classical.choice (hZ _ hj _ (hbox τ))
           c₀ := fun m k j hj => Classical.choice (hZ _ hj _ (hc0 m k.1)) }⟩

end RetainedUnit
end CoreLean

end
