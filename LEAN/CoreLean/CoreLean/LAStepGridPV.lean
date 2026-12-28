module

public import CoreLean.LAStepLift
public import CoreLean.LAIIF36
public import CoreLean.LAStepPermInputs

@[expose] public section

/-! # The potentials of the pairs of the step under a grid map

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps (`eq:localised-action-grid`): for two settings of the step
with the same numbers, the potential of `Y'` at the transports of a pair and of a function `A` is the one of `Y` at the
pair and at `A`.
For a grid map with permuted directions the statement is restricted to the real pairs and `ε^f ≤ ε_g` (`lem:permuted-grid-maps`,
`perm_step_inputs`).
* `StepGrid.transports` : the correspondence of the walk families of the two settings.
* `PV_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'

set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wH'" => trip3W (tωP O'.hD F.RW F.hRW) (walkZ O'.hD F.RW) (tωM O'.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH'" => tKH F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0'" => trip3W (tωG O'.hD F.hRW) (walkZ O'.hD F.RW) (tωY O'.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0'" => tKH0 F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT'" => tωGt O'.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT'" => tKGt F.hme O'.heM O'.hD G hG F.hRW F.hRXW F.γb

/-- The bounds of the pair in the units of the representative. -/
private lemma div_identities {x y z c : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : 2 * x * (c / (3 * x)) = 2 * c / 3 ∧
    2 * x * (1 / (48 * x * z)) = 1 / (24 * z) ∧ 2 * x * (1 / (4 * y * x * z)) = 1 / (2 * y * z) := by
  refine ⟨by field_simp, by field_simp; norm_num, by field_simp; norm_num⟩

/-- **The walk families of two settings of the step correspond on `𝔔_ΓX`** (`lem:walk-locality-layers`): the families of
`H`, `H₀`, and `G̃`, for `M_w` and `m'` above thresholds and `c_□` below a constant, which depend on `G`, `β`, and `R_w`. -/
theorem StepGrid.transports {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (rM : ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (RW : ℕ) (hRW : 2 ≤ RW) :
    ∃ (mlow mwY : ℕ) (cY : ℝ), 0 < cY ∧
    ∀ {F : WalkNums} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
      {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
      {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ cΓ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇},
      F.RW = RW → F.β = β → 𝒢.S.L = R₀.L → 𝒢'.S.L = R₀.L → 27 ≤ 𝒢.S.R → 27 ≤ 𝒢'.S.R →
      (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM → mwY ≤ mw → F.e = F.m' + 2 → mlow ≤ F.m' →
      32 * R₀.L ≤ F.RX → F.RW ≠ F.RX → 0 < γ → F.ccube ≤ cY →
    ∀ {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr} (D : StepGrid 𝒢 𝒢' O O' Z Z'),
      GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportD (N := N)) (D.W.transportF1L D.W.X)
        (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
        (fun ω => ω.X) wH fH wH' fH' ∧
      GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportD (N := N)) (D.W.transportF1L D.W.X)
        (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
        (fun ω => ω.X) w0 f0 w0' f0' ∧
      GridMaps.FamTransport D.W.τ D.W.hk (D.W.transportSrcL (N := N) D.W.X) (D.W.transportF1L D.W.X)
        (QGamXT (hM := D.W.hM) (hR := D.W.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW D.W.n cΓ γ F.β) (fun ω => ω.X)
        (fun ω => ω.X) wT fT wT' fT' := by
  obtain ⟨mlow, mwY, cY, hcY, HY⟩ := yfam_step hG hGc hconn R₀ hR₀ β hβ0 hβ1 RW hRW
  refine ⟨mlow, mwY, cY, hcY, ?_⟩
  intro F ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 𝒢' mw hmw hC hj hmw' hC' hj' γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ cΓ ΩD hWD O ΩD' hWD' O' hFRW hFβ
    hSL hSL' hRS hRS' hRWM hmwY hFe hFm hRX hRWX hγ hcu Z Z' D
  subst hFRW hFβ
  have h := D.W.transports D.hρd F.hRW F.hRXW F.γb hG (ccube := F.ccube) (cE := F.cE) (β := F.β) (cΓ := cΓ) (cΓ' := cΓ)
    hγ (show 32 * 𝒢.S.L ≤ F.RX by rw [hSL]; exact hRX) hRWX (D.W.hsm_of D.RWM 𝒢.wide)
    (D.W.hsm_of' D.RWM' 𝒢'.wide)
    (by
      obtain ⟨B, δ, b, h0, h1⟩ := HY D.W.mw hmwY D.W.S D.W.n hSL 𝒢.wide hRS hRWM D.W.hmw D.W.hC D.W.hM D.W.hR D.W.hme D.W.heM hFm hFe D.W.hD F.ccube hcu
      exact ⟨B, δ, b, h0, by convert h1 using 2⟩)
    (by
      obtain ⟨B, δ, b, h0, h1⟩ := HY D.W.mw hmwY D.W.S' D.W.n hSL' 𝒢'.wide hRS' D.RWM' D.W.hmw' D.W.hC' D.W.hM' D.W.hR' D.W.hme D.W.heM' hFm hFe D.W.hD' F.ccube hcu
      exact ⟨B, δ, b, h0, by convert h1 using 2⟩)
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by with_unfolding_none exact h1, by with_unfolding_none exact h2, by with_unfolding_none exact h3⟩

open StepGrid in
/-- **The potential of `Y'` at the transported pair and the transported function** (see the module documentation), for
`n ≥ 1`. -/
theorem PV_grid (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ∃ a₀ εg : ℝ, 0 < a₀ ∧ 0 < εg ∧ ∀ RW : ℕ, 2 ≤ RW →
    ∃ (mlow mwY : ℕ) (cu cdp' c₁₅ Cη Cb : ℝ), 0 < cu ∧ 0 < cdp' ∧ 0 < c₁₅ ∧ 0 < Cη ∧ 0 ≤ Cb ∧
    ∀ (F : WalkNums) (C₁₇ : ℝ), F.RW = RW → F.β = β → F.e = F.m' + 2 → mlow ≤ F.m' → 32 * R₀.L ≤ F.RX → F.RW ≠ F.RX →
      0 ≤ C₁₇ → ∃ c₁₁' : ℝ, 0 < c₁₁' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
      {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
      {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {gp' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S m) // IsGood 𝒢'.S m k}),
        CubeGauge 𝒢'.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj')) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢'.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O' gp' m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      cQ ≤ cu → am ≤ a₀ → 0 < am → cdp ≤ cdp' → c₁₁ ≤ c₁₁' → mwY ≤ mw →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → 𝒢'.Q.Br = 𝒢.Q.Br →
    ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm → Cη * η ≤ 1 / 2 → ∀ (Cbc r εf : ℝ), (∀ x, 0 ≤ x → x ≤ εf →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η r x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
      (hmc' : 𝒢'.Q.mc ≤ 𝒢'.S.mM) (hRS' : 27 ≤ 𝒢'.S.R) (hmn' : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
      {Y Z : Set 𝒢.Tr} {Y' Z' : Set 𝒢'.Tr} (D : StepGrid 𝒢 𝒢' O O' Z Z'), 𝒢.ZCond Z → 𝒢'.ZCond Z' → 𝒢.YIn Y Z →
      𝒢'.YIn Y' Z' → MapsOnto 𝒢 𝒢' D.τ Y Y' →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)), (∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x) → D.τ.σ = τ.σ →
      TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y →
    ∀ (q : PairOn (N := N) 𝒢.S Z), D.τ.σ = 1 ∨ (𝒢.PairReal q ∧ εf ≤ εg) → ∀
      (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS (centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y)) q αp₀ αp₁),
      LieCQuad G (formValue 𝒢.S Z c.A'X, c.K, c.ψ, (repQuad 𝒢.S n mw hmw hC q c.Ux c.K c.ψ c.p).p) →
      PairArgs 𝒢.OD 𝒞.T Y q c.Ux →
      PairArgs 𝒢'.OD 𝒞'.T Y' (D.push q) (D.push (c.Ux, c.A'X)).1 →
    ∀ (A : 𝒢.Fld), (∀ μ x, A μ x ∈ G.lieC) → 3 * (𝒞.g * ‖A‖) ≤ εf →
      O'.PV gp' hmc' hRS' 𝒢'.OD hmn' 𝒞'.g (fun j => (𝒞'.cutT hE₀ j).E) 𝒞'.cutβ (cellsOf 𝒢'.S n hmn' Y')
        (D.push q) αp₀ αp₁ (D.W.transportNL A) =
      O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) q αp₀ αp₁ A := by
  refine Classical.byContradiction fun hcon => ?_
  have hG0 := VspaceDef_grid G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM
  obtain ⟨cA, cq, cb, Cb, cF, aF, CctF, a₆, c₁₅, aK, CctK, c₀K, hcA, hcq, hcb, hCb, hcF, haF, hCctF, ha₆, hc₁₅, haK,
    hCctK, hc₀K, HG⟩ := hG0
  have hI0 := perm_step_inputs G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hh hPG
  obtain ⟨cI, hcI, HI⟩ := hI0
  obtain ⟨CI, hCI, hCIe⟩ : ∃ x : ℝ, 0 < x ∧ x = cI⁻¹ := ⟨_, inv_pos.2 hcI, rfl⟩
  have hDP0 := domainPair_i_ii_v G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cdc, hDP0⟩ := hDP0
  obtain ⟨Cdc, hDP0⟩ := hDP0
  have hcdc := hDP0.1
  have HCH := hDP0.2.2
  have hCdl : 0 < Cdl := (LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl).2.1
  have h7 := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  have ha : 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM := h7.2.1
  have hCct : 0 < LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM := h7.2.2.1
  have hcr : 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM := h7.2.2.2.1
  have hcd : 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM := h7.2.2.2.2.2.1
  have hcv := vgHoloConst_pos G hGc hN (hS R₀) h28 rM hrM
  have hcre := (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.1
  have hL0 : (0 : ℝ) < (R₀.L : ℝ) := by exact_mod_cast R₀.Lpos
  have hL1 : (1 : ℝ) ≤ (R₀.L : ℝ) := by exact_mod_cast R₀.Lpos
  obtain ⟨a₀, ha₀, ha1, ha2, ha3, ha4, ha56⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧
      a₀ ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM ∧
      a₀ ≤ aF ∧ a₀ ≤ a₆ ∧ a₀ ≤ aK ∧ a₀ ≤ min (1 / 44) cI :=
    ⟨min (min _ aF) (min a₆ (min aK (min (1 / 44) cI))), lt_min (lt_min ha haF) (lt_min ha₆ (lt_min haK (lt_min (by norm_num) hcI))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have ha5 := ha56.trans (min_le_left _ _)
  have ha6 := ha56.trans (min_le_right _ _)
  refine hcon ⟨a₀, cI, ha₀, hcI, fun RW hRW => ?_⟩
  clear hcon
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨mlow, mwY, cY, hcY, HY⟩ := StepGrid.transports hG hGc hconn R₀ hR₀ P₀ rM β hβ0 hβ1 RW hRW
  -- the constants of the walks, the radii of the old terms, and the smallness of the pairs
  obtain ⟨cu, hcu, hcuY, hcub, hcuv, hcud, hcu56⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ cY ∧ cu ≤ cb ∧
      cu ≤ vgHoloConst G hGc hN (hS R₀) h28 rM hrM ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ min (1 / 256) cI :=
    ⟨min (min cY cb) (min (vgHoloConst G hGc hN (hS R₀) h28 rM hrM) (min (min _ _) (min (1 / 256) cI))),
      lt_min (lt_min hcY hcb) (lt_min hcv (lt_min (lt_min hcr hcd) (lt_min (by norm_num) hcI))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hcu5 := hcu56.trans (min_le_left _ _)
  have hcu6 := hcu56.trans (min_le_right _ _)
  have hq0 : 0 < cq / (2 * Cdl * (R₀.L : ℝ) ^ 2) := by positivity
  have hr0 : 0 < (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose / (R₀.L : ℝ) ^ 2 := by positivity
  have h10 : 0 < 1 / (128 * Cdl) := by positivity
  obtain ⟨cd', hcd', hcd1, hcd2, hcd3, hcd4, hcd56⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ cA ∧ x ≤ cdc ∧ x ≤ cq / (2 * Cdl * (R₀.L : ℝ) ^ 2) ∧
      x ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose / (R₀.L : ℝ) ^ 2 ∧ x ≤ min (1 / (128 * Cdl)) cI :=
    ⟨min (min cA cdc) (min (cq / (2 * Cdl * (R₀.L : ℝ) ^ 2)) (min _ (min (1 / (128 * Cdl)) cI))),
      lt_min (lt_min hcA hcdc) (lt_min hq0 (lt_min hr0 (lt_min h10 hcI))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hcd5 := hcd56.trans (min_le_left _ _)
  have hcd6 := hcd56.trans (min_le_right _ _)
  refine hcon ⟨mlow, mwY, cu, cd', min c₁₅ cI,
    LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM + 2 * CctF + CctK + CI,
    Cb, hcu, hcd', lt_min hc₁₅ hcI, by positivity, hCb, ?_⟩
  clear hcon
  intro F C₁₇ hFRW hFβ hFe hFm hRX hRWX hC₁₇
  subst hFRW hFβ
  refine Classical.byContradiction fun hcon => ?_
  have hC1 : 0 < C₁₇ + 1 := by linarith only [hC₁₇]
  obtain ⟨c₁₁', hc₁₁', hx1, hx2, hx3, hx4, hx56⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ cF ∧ x ≤ 1 / (2 * (CctF * (C₁₇ + 1))) ∧
      x ≤ 2 * c₀K / 3 ∧ x ≤ 1 / (24 * (C₁₇ + 1)) ∧
      x ≤ min (1 / (2 * CctK * (C₁₇ + 1))) (1 / (2 * (CI * (C₁₇ + 1)))) :=
    ⟨min (min cF (1 / (2 * (CctF * (C₁₇ + 1))))) (min (2 * c₀K / 3) (min (1 / (24 * (C₁₇ + 1)))
      (min (1 / (2 * CctK * (C₁₇ + 1))) (1 / (2 * (CI * (C₁₇ + 1))))))),
      lt_min (lt_min hcF (by positivity)) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hx5 := hx56.trans (min_le_left _ _)
  have hx6 := hx56.trans (min_le_right _ _)
  refine hcon ⟨c₁₁', hc₁₁', ?_⟩
  clear hcon
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 𝒢' mw hmw hC hj hmw' hC' hj' γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ ΩD hWD O ΩD' hWD' O' gp gp' m₁ R₁ CS δ₀
    cQ crl cΓ c₁₁ cdp am α₀ α₁ H H' hcQ ham ham0 hcdp hc₁₁ hmwY ρ E₀ 𝒞 𝒞' hE₀ hgc hβc hBr η hη hη60 hηC Cbc r εf hF hmc
    hRS hmn hmc' hRS' hmn' Y Z Y' Z' D hZ hZ' hY hY' hYY τ hτ hσ hTe q hσR c hl hA hA' A hAl hAs
  refine Classical.byContradiction fun hcon => ?_
  have hLL := L_same 𝒢 𝒢'
  have hMM := mM_same 𝒢 𝒢'
  have hkk := k_same 𝒢 𝒢'
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSL' : 𝒢'.S.L = R₀.L := 𝒢'.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSLr' : (𝒢'.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL']
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hSh' : hS 𝒢'.S = hS R₀ := by change (𝒢'.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL']
  have hsz := H.sizes
  have hsz' := H'.sizes
  have hr := H.radii
  have hr' := H'.radii
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hΩ2' : 𝒢'.S.Ω (n + 2) = ∅ := 𝒢'.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hL28' : 28 ≤ 𝒢'.S.L := hSL' ▸ hR₀
  have hκr : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ :=
    H.κ_ge.trans (le_mul_of_one_le_left (by linarith only [H.κ_ge]) (by norm_num))
  have hκp : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by linarith only [hκr]
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hFu : F.ccube ≤ cu := H.ccube_le.trans hcQ
  have hFc : F.ccube ≤ 1 / 256 := hFu.trans hcu5
  have hcE1 : F.cE ≤ 1 / 256 := F.cE_le.trans hFc
  -- the cells of `Y` and of `Y'`
  have himg := D.image_cells hY hY' hYY hmn hmn'
  have hU : centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y) = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hU' : centreYc 𝒢'.S n mw hmw' hC' ((cellsOf 𝒢.S n hmn Y).image D.W.cellMap) = Y' :=
    (congrArg (centreYc 𝒢'.S n mw hmw' hC') himg).trans (cubesOf_cellsOf hmn' hY'.1.isCubeUnion)
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  have hYZ' : Y' ⊆ Z' := Set.subset_union_left.trans hY'.2
  have hYO : centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y) ⊆ 𝒢.S.Ω (n + 1) := hU.le.trans (hYZ.trans hZ.2.2.sub)
  have hYO' : centreYc 𝒢'.S n mw hmw' hC' ((cellsOf 𝒢.S n hmn Y).image D.W.cellMap) ⊆ 𝒢'.S.Ω (n + 1) :=
    hU'.le.trans (hYZ'.trans hZ'.2.2.sub)
  -- the sizes of the functions
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgf : ∀ (S : SeqDom) (A : Form1 N (nn (hS S) S.mT S.k n)), gFormNorm S n 𝒞.g A = 𝒞.g * ‖A‖ := fun S A => by
    unfold gFormNorm; rw [norm_smul, hgn]
  obtain ⟨x, hx⟩ : ∃ x, x = 𝒞.g * ‖A‖ := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = 𝒞.g * ‖D.W.transportNL A‖ := ⟨_, rfl⟩
  have hgN : gFormNorm 𝒢.S n 𝒞.g A = x := (hgf 𝒢.S A).trans hx.symm
  have hx0 : 0 ≤ x := (mul_nonneg 𝒞.g_pos.le (norm_nonneg _)).trans_eq hx.symm
  have hx0' : 0 ≤ x' := (mul_nonneg 𝒞.g_pos.le (norm_nonneg _)).trans_eq hx'.symm
  have hxx : x' ≤ x := hx'.trans_le
    ((mul_le_mul_of_nonneg_left (norm_transportNL_le (G := D.W) A) 𝒞.g_pos.le).trans_eq hx.symm)
  have hAs : 3 * x ≤ εf := (congrArg (3 * ·) hx).trans_le hAs
  have hgN' : gFormNorm 𝒢'.S n 𝒞.g (D.W.transportNL A) = x' := (hgf D.W.S' (D.W.transportNL A)).trans hx'.symm
  have hF1 := hF x hx0 (by linarith only [hx0, hAs])
  have hF1' := hF x' hx0' (by linarith only [hx0, hxx, hAs])
  have hF3 := hF (3 * x) (by linarith only [hx0]) hAs
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) :=
    c1_eq (T := TT) (show (TT).L = R₀.L from hSL) (1 / 2) (F.δ / 4 / 2)
  have hc1T' : (TT').toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) :=
    c1_eq (T := TT') (show (TT').L = R₀.L from hSL') (1 / 2) (F.δ / 4 / 2)
  have hfs : ∀ (h : ℕ) (y c₁ : ℝ), h = hS R₀ → (y = x ∨ y = x') → c₁ = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) →
      16 * ((1 + 2 * Lr h ^ (3 : ℕ) * LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀
        (hS R₀) h28 rM hrM) * (3 * y)) ≤ a7 h rM ∧
      16 * (Cul h rM * ((1 + 2 * Lr h ^ (3 : ℕ) * LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀)
        P₀ hP₀ (hS R₀) h28 rM hrM) * (3 * y)) ^ (2 : ℕ)) ≤ a7 h rM ∧
      (1 + 2 * Lr h ^ (3 : ℕ) * LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀
        (hS R₀) h28 rM hrM) * (3 * y) ≤ a7 h rM ∧
      16 * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * rowF hG h rM (LAc.Cbd G hG hGc hconn hN R₀
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) (3 * y) ≤ c₁₂ ∧
      20 * C₁₉ * c₁ * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * rowF hG h rM (LAc.Cbd G hG hGc hconn hN R₀
        (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) (3 * y) ≤ η := by
    rintro _ _ _ rfl (rfl | rfl) rfl
    · exact ⟨hF1.s1, hF1.s2, hF1.d1, hF1.d2, hF1.ηB⟩
    · exact ⟨hF1'.s1, hF1'.s2, hF1'.d1, hF1'.d2, hF1'.ηB⟩
  have fr := hfs _ _ _ hSh (Or.inl hgN) hc1T
  have fs := hfs _ _ _ hSh' (Or.inr hgN') hc1T'
  have hrow3 : 0 ≤ rowF hG (hS R₀) rM Cb (3 * x) := by
    have h1 := rowF_mono hG (hS R₀) hrM hCb le_rfl (show 0 ≤ 3 * x by linarith only [hx0])
    have h2 : rowF hG (hS R₀) rM Cb 0 = 0 := by simp [rowF]
    exact h2 ▸ h1
  -- the old terms
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
  have hmin : min (min α₀ am) (min α₁ am) = mm := by
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]
  have hmm : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
  have hη6 := hη60.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hmm.le)
  have hη7 := hη60.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hmm.le)
  have hNt : 𝒢'.OD.Nt = 𝒢.OD.Nt := by
    have h := 𝒢'.Nt_least
    rw [hLL] at h
    exact h.unique 𝒢.Nt_least
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [hmin]; exact h
  have hNtm' : 1 ≤ (𝒢'.S.L : ℝ) ^ 𝒢'.OD.Nt * min (min α₀ am) (min α₁ am) := by rw [hNt, hLL]; exact hNtm
  have h6r : 6 * αp₀ ≤ 𝒢.S.L * min α₀ am := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.six (hSLr ▸ hr.le₀)
  have h2r : 2 * αp₁ ≤ 𝒢.S.L * min α₁ am := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.two (hSLr ▸ hr.le₁)
  -- the smallness of the pairs
  have hM1 : (1 : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := one_le_pow₀ (by exact_mod_cast 𝒢.S.Lpos)
  have hMr : (𝒢'.S.L : ℝ) ^ 𝒢'.S.mM = (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by rw [hLL, hMM]
  have hp0 := hr.pos₀
  have hp1 := hr.pos₁
  have hy : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (αp₀ + αp₁) ≤ cd' := hr.smC.trans hcdp
  have hy' : αp₀ + αp₁ ≤ cd' := (le_mul_of_one_le_left (by linarith only [hp0, hp1]) hM1).trans hy
  have hsq : ∀ a : ℝ, 0 ≤ a → a ≤ αp₀ + αp₁ → (𝒢.S.L : ℝ) ^ 2 * (2 * Cdl * a) ≤ cq := fun a h0 h => by
    have h1 := (le_div_iff₀ (by positivity)).1 (h.trans (hy'.trans hcd3))
    rw [hSLr]; linarith only [h1]
  have hre : ∀ a : ℝ, 0 ≤ a → a ≤ αp₀ + αp₁ → (𝒢.S.L : ℝ) ^ 2 * a ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose :=
    fun a h0 h => by
      have h1 := (le_div_iff₀ (by positivity)).1 (h.trans (hy'.trans hcd4))
      rw [hSLr]; linarith only [h1]
  have hLsq : ∀ a : ℝ, 0 ≤ a → (𝒢.S.L : ℝ) * a ≤ (𝒢.S.L : ℝ) ^ 2 * a := fun a h0 =>
    mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast 𝒢.S.Lpos) two_ne_zero) h0
  have hu : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) ≤ c₁₁' := by
    have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hCdl.le hp1.le) :
      2 * Cdl * (αp₀ + αp₁) ≤ 2 * Cdl * (αp₀ + αp₁) + Cdl * αp₁) (zero_le_one.trans hM1)
    exact h1.trans (hr.cube₁₁.trans hc₁₁)
  have hdiv : ∀ t s : ℝ, 2 * Cdl * s = t → c₁₁' ≤ t → (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (αp₀ + αp₁) ≤ s := fun t s e h => by
    refine le_of_mul_le_mul_left (a := 2 * Cdl) ?_ (by positivity)
    have h1 := hu.trans h
    rw [e]; linarith only [h1]
  have hdE := div_identities (c := c₀K) hCdl.ne' hCctK.ne' hC1.ne'
  have hηC₁ : LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤
      1 / 2 := by
    have h1 := mul_nonneg hCctF.le hη.le
    have h2 := mul_nonneg hCctK.le hη.le
    linarith only [hηC, h1, h2, mul_nonneg hCI.le hη.le]
  have hηF : CctF * (2 * η) ≤ 1 / 2 := by
    have h1 := mul_nonneg hCct.le hη.le
    have h2 := mul_nonneg hCctK.le hη.le
    linarith only [hηC, h1, h2, mul_nonneg hCI.le hη.le]
  have hηK : η ≤ 1 / (2 * CctK) := by
    have h1 := mul_nonneg hCct.le hη.le
    have h2 := mul_nonneg hCctF.le hη.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [hηC, h1, h2, mul_nonneg hCI.le hη.le]
  have hC1F : CctF * (2 * η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hu.trans hx2)
    have h2 : 0 ≤ CctF * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) :=
      mul_nonneg hCctF.le (mul_nonneg (zero_le_one.trans hM1) (mul_nonneg (mul_nonneg zero_le_two hCdl.le) (add_nonneg hp0.le hp1.le)))
    linarith only [hηF, h1, h2]
  have hC1I : CI * (η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 (hu.trans hx6)
    have h2 : 0 ≤ CI * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) :=
      mul_nonneg hCI.le (mul_nonneg (zero_le_one.trans hM1) (mul_nonneg (mul_nonneg zero_le_two hCdl.le) (add_nonneg hp0.le hp1.le)))
    linarith only [hηC, h1, h2, mul_nonneg hCct.le hη.le, mul_nonneg hCctF.le hη.le, mul_nonneg hCctK.le hη.le]
  have h128 : 128 * (Cdl * αp₁) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity)).1 ((show αp₁ ≤ αp₀ + αp₁ by linarith only [hp0]).trans (hy'.trans hcd5))
    linarith only [h1]
  have hcq1 : (𝒢.S.L : ℝ) * (Cdl * αp₁) ≤ cq := by
    have h0 : 0 ≤ Cdl * αp₁ := mul_nonneg hCdl.le hp1.le
    have h1 := hsq αp₁ hp1.le (by linarith only [hp0])
    have h2 := hLsq _ h0
    have h3 := mul_nonneg (sq_nonneg (𝒢.S.L : ℝ)) h0
    linarith only [h1, h2, h3]
  have hPC := hPG.crit.same 𝒢.numbers.P_eq 𝒢.L_eq
  have hPq := hPG.cube.same 𝒢.numbers.P_eq 𝒢.L_eq
  have hβo : ∀ j, 𝒞'.cutβ j = 𝒞.cutβ j := fun j => by
    unfold StepCouplings.cutβ
    split_ifs with h
    · exact hβc j h.1 h.2
    · rfl
  -- the sizes of the two tori
  have hh2 : 𝒢.S.L = 2 * hS 𝒢.S + 1 := SequenceAverages.L_eq 𝒢.S
  have hmM2 : 2 ≤ 𝒢.S.mM := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L2M
  have hmcM : 𝒢.Q.mc ≤ 𝒢'.S.mT := hmc.trans (hMM.symm.le.trans 𝒢'.S.mM_le)
  have hQ' : 𝒢'.Q = 𝒢.Q.transport 𝒢'.S hLL hMM hmcM := Q_eq hBr hmcM
  have hN20 := N0_large 𝒢.wide hj
  have hN20' := N0_large 𝒢'.wide hj'
  rw [hLL, hMM] at hN20'
  have hpn : 𝒢.S.L ^ (𝒢.S.mM + n) ≤ 𝒢.S.L ^ (𝒢.S.mM + n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ _)
  have hnn' : 2 * ((7 * hS 𝒢.S + 2 : ℕ) : ℤ) < (nn (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n : ℤ) := by
    rw [hSh.trans hSh'.symm]; exact seven_half_lt_nn 𝒢'.S hL28' hj'
  have hR8 : 8 ≤ 𝒢.S.R := (Nat.le_of_ble_eq_true rfl).trans hRS
  have hR8' : 8 ≤ 𝒢'.S.R := (Nat.le_of_ble_eq_true rfl).trans hRS'
  have h15 : 15 ≤ 𝒢.S.L := (Nat.le_of_ble_eq_true rfl).trans hL28
  have h15' : 15 ≤ 𝒢'.S.L := (Nat.le_of_ble_eq_true rfl).trans hL28'
  have hdv' : 𝒢.S.L ^ (𝒢.S.mM + n) ∣ SequenceAverages.N0 𝒢'.S := by
    rw [← hLL, ← hMM]; exact pow_dvd_N0 𝒢'.S hj' (Nat.le_succ _)
  have hN4 : 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S := by have := hsz.N4; omega
  have hN4' : 4 * 𝒢'.S.L ^ n < SequenceAverages.N0 𝒢'.S := by have := hsz'.N4; omega
  have hN6 : 6 * 𝒢.S.L ^ (𝒢.S.mM + n) < SequenceAverages.N0 𝒢.S := by omega
  have hN6' : 6 * 𝒢.S.L ^ (𝒢.S.mM + n) < SequenceAverages.N0 𝒢'.S := by omega
  have hsS : ∀ m, StepCubes.stepSide 𝒢.S m = StepCubes.stepSide 𝒢'.S m := fun m => by unfold StepCubes.stepSide; rw [hLL, hMM, hkk]
  have hwd : ∀ S : SeqDom, 10 * S.L ^ S.mM < S.L ^ S.mT → S.L = 𝒢.S.L → S.mM = 𝒢.S.mM →
      10 * 𝒢.S.L ^ 𝒢.Q.mc < 𝒢.S.L ^ S.mT := fun S h e1 e2 => by
    rw [e1, e2] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right 𝒢.S.Lpos hmc)).trans_lt h
  have hMesh : 𝒢.S.L * 𝒢.Q.P.R₂ * 𝒢.S.L ^ 𝒢.Q.P.m₁ ≤ 𝒢.S.L ^ 𝒢.Q.mc := by
    have h := 𝒢.Q.isMc.1.L_mul_R₂_mul_M₁_le
    rw [𝒢.Q.layer_R₂, 𝒢.Q.layer_M₁] at h
    exact_mod_cast h
  have hϱ27 : 𝒢.Q.P.ϱ ≤ ((27 * 𝒢.S.L ^ 𝒢.Q.mc : ℕ) : ℝ) := by
    push_cast
    exact H.ϱ_le.trans 𝒢.Q.isMc.1.ϱb_le
  have hsz0 : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hsz0' : 0 < 𝒢'.side := gridSide_pos 𝒢'.S 𝒢'.S.mM n
  -- `Z` and `Z'` as unions of cubes with odd sides
  have hH' : Blocks.half 𝒢.S.L (𝒢.S.mM + (n + 1)) = Blocks.half 𝒢'.S.L (𝒢'.S.mM + (n + 1)) := by rw [hLL, hMM]
  obtain ⟨CZ, hCZ, hZe⟩ := cubes_odd hZ.2.2.cubes rfl
  obtain ⟨CZ', hCZ', hZe'⟩ := cubes_odd hZ'.2.2.cubes hH'
  have hNj := four_lt 𝒢 hj
  have hNj' : 4 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢'.S := by rw [← hLL]; exact four_lt 𝒢' hj'
  -- the transported representative, and its chart
  have hrep := D.exists_rep hGc hconn hP₀ hh hPG H.ϱ_le H.M_ge hBr hZ hZ' hp0 hp1 (hre αp₀ hp0.le (by linarith only [hp1]))
    ((hLsq αp₁ hp1.le).trans (hre αp₁ hp1.le (by linarith only [hp0]))) (q := q)
    (⟨c.rep, c.boxesG, c.div, c.skew⟩ : 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q c.Ux c.A'X c.K c.ψ c.p)
  have hYcu' : IsCubeUnion 𝒢'.S (gridSide 𝒢'.S (𝒢'.S.L ^ 𝒢'.S.mM) n)
      (centreYc 𝒢'.S n mw hmw' hC' ((cellsOf 𝒢.S n hmn Y).image D.W.cellMap)) := by rw [hU']; exact hY'.1.isCubeUnion
  have hne := (HCH 𝒢'.S n 𝒢'.Q hSL' 𝒢'.numbers.P_eq H'.ϱ_le hj' hRS' hmc' H'.M_ge Z' _ (hU'.le.trans hYZ') hYcu' αp₀ αp₁
    hp0 hp1 (hr'.smC.trans (hcdp.trans hcd2)) _ _ _ hrep.rep).1.1
  -- the radius of the linearising step
  have hrad : 0 < a₅ ∧ 4 * a₅ ≤ a₃ := by
    have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hFc hmc hRS hmn hZ hY c
    rw [repQuad_eq_move 𝒢.S n mw hmw hC q c.Ux c.A'X c.rep.rep c.K c.ψ c.p] at hadm
    have h := O.pf (centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y)) ∅ (Finset.coe_empty.subset.trans (Set.empty_subset _)) _ (fun _ => 0) _ hl
      (fun μ ν x => c.skew ν μ x) (hadm.mono (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n (Finset.Subset.refl _)
        (Finset.empty_subset _))) (fun c => by rw [norm_zero]; exact Real.exp_pos _)
    have h9 := h.2.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, h9⟩ := h9
    exact ⟨h9.2.1, h9.2.2.1⟩
  obtain ⟨ha₅, h4⟩ := hrad
  have hBc : 0 ≤ C₁₉ * Real.exp (16 * (2 ^ (10 : ℕ) * κ + 1 / 2)) := mul_nonneg H.C₁₉_nonneg (Real.exp_pos _).le
  obtain ⟨c₄, l, l', -, -, -, hrd⟩ := exists_radius_eq 𝒢.S.Lpos (by linarith only [ha₅, h4]) hBc (a₃ := a₃)
  subst hrd
  have hvg : ∀ (h' : ℕ) (e : h' = hS R₀) (h28' : 28 ≤ 2 * h' + 1),
      vgHoloConst G hGc hN (hS R₀) h28 rM hrM = vgHoloConst G hGc hN h' h28' rM hrM := by rintro _ rfl _; rfl
  -- the families of the two settings
  obtain ⟨hTH, hT0, hTT⟩ := HY rfl rfl 𝒢.L_eq 𝒢'.L_eq hRS hRS' H.RWM hmwY hFe hFm hRX hRWX H.γ_pos (hFu.trans hcuY) (cΓ := cΓ) D
  have hs1 := seProper_tKH O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have hs2 := seProper_tKH0 O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have hs3 := seProper_tKGt O.hD F.hme O.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have hs1' := seProper_tKH O'.hD F.hme O'.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have hs2' := seProper_tKH0 O'.hD F.hme O'.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have hs3' := seProper_tKGt O'.hD F.hme O'.heM G hG F.hRW F.hRXW F.γb
    (QGamXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
  have h28' : 28 ≤ 2 * hS 𝒢'.S + 1 := by rw [hSh']; exact h28
  have hq0 : ∀ q, QXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆
      QSmall G (vgHoloConst G hGc hN (hS 𝒢'.S) h28' rM hrM) 9 q := fun q =>
    qXT_zero_sub ((hFu.trans hcuv).trans_eq (hvg _ hSh' h28')) q
  have hql : IsLocalDomains G (QXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX γ F.β) :=
    qXT_localDomains hG hcE1 F.cE_le hFc F.RX γ F.β
  have hq1 : ∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G cb 9 q := fun q =>
    qXT_zero_sub (hFu.trans hcub) q
  have hq1' : ∀ q, QXT (hM := O'.hM) (hR := O'.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G cb 9 q := fun q =>
    qXT_zero_sub (hFu.trans hcub) q
  have hγ₂ : 5 * (𝒢.S.L : ℝ) ^ 4 * (𝒢.S.L : ℝ) ^ (2 * F.β) * γ = 5 * (𝒢'.S.L : ℝ) ^ 4 * (𝒢'.S.L : ℝ) ^ (2 * F.β) * γ := by
    rw [hLL]
  have hjs : 1 ≤ n → ∀ (𝒦 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (h1 : mw ≤ (oldSeq 𝒦.S n).mM)
      (h2 : RetainedBaseCells (oldSeq 𝒦.S n) mw) (y : Site (SequenceAverages.N0 𝒦.S)), 𝒦.S.ef y ∈ 𝒦.S.Ω (n + 1) →
      n ≤ (WalkFamilies.walkSeq 𝒦.S n mw h1 h2).toDomSeq.sc y ∧ 1 ≤ (WalkFamilies.walkSeq 𝒦.S n mw h1 h2).toDomSeq.sc y :=
    fun hn1 𝒦 h1 h2 y hy => by
      have h := le_sc_walk 𝒦.S n mw h1 h2 le_rfl (𝒦.S.Ω_anti (Nat.le_succ n) hy)
      exact ⟨h, hn1.trans h⟩
  -- the inputs for permuted directions, at a real pair
  have hSi := hσR.imp_right fun hR => HI hC₁₇ H H' hFc (hFu.trans hcu6) (ham.trans ha6) ham0 𝒞 𝒞' hE₀ hβo hη hη7 (hy.trans hcd6)
    ((le_inv_mul_iff₀ hCI).2 hC1I |>.trans_eq (by rw [hCIe, inv_inv, mul_one]))
    hNtm h6r h2r hNt hBr hMesh hϱ27 hMM hdv' hmc hRS hmn hRS' hmn' D hZ hZ' hY hY' hYY τ hτ hσ hTe q hR.1 c hA hA' hrep.rep
  obtain ⟨e, he0, hAe, hgO⟩ : ∃ e : ℝ, 0 < e ∧ 3 * gFormNorm 𝒢.S n 𝒞.g A ≤ e ∧
      ∀ O₁ : Set (Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)), (∀ B ∈ O₁, ‖((𝒞.g : ℝ) : ℂ) • B‖ ≤ e) →
        D.W.GaugeGood (cellsOf 𝒢.S n hmn Y) O.σ.cset O.σ.bset rM 𝒞.g (pairConfig 𝒢.S q) O₁ := by
    rcases hσR with hσ1 | hR
    · exact ⟨3 * gFormNorm 𝒢.S n 𝒞.g A + 1, by rw [hgN]; linarith only [hx0], by linarith only [], fun _ _ => Or.inl hσ1⟩
    · exact ⟨cI, hcI, by rw [hgN]; exact hAs.trans hR.2, hSi.elim (fun h _ _ => Or.inl h) (·.2.2)⟩
  have key := HG _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl D.W hSh hSh' (αl₀ := αp₀) (αl₁ := αp₁) wH fH w0 f0 wT fT wH' fH' w0' f0' wT' fT'
    hmn hmn' O.σ.cset O.σ.bset O'.σ.cset O'.σ.bset 𝒞.g hsz.lev hsz'.lev hsz.threeL hsz'.threeL hR8 hR8'
    (fun c hc => (O.σ_c c).1 hc) (fun c hc => (O'.σ_c c).1 hc) hκp H.c₁₂_pos O.pf O'.pf (cellsOf 𝒢.S n hmn Y) A
    𝒢.Q 𝒢'.Q hSL hSL' 𝒢.numbers.P_eq 𝒢'.numbers.P_eq H.ϱ_le H'.ϱ_le H.M_ge H'.M_ge H.βd_le H'.βd_le 𝒢.wide 𝒢'.wide
    hsz.M6 hsz'.M6 hRS hRS' hΩ2 hΩ2' h15 h15' hsz.mM1 hsz'.mM1 𝒢.OD 𝒢'.OD
    (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset (oldTerms_finite (S := 𝒢'.S) (Nat.le_of_lt hj') 𝒢'.OD).toFinset
    (fun τ => Set.Finite.mem_toFinset _) (fun τ => Set.Finite.mem_toFinset _)
    (fun j => (𝒞.cutT hE₀ j).E) (fun j => (𝒞'.cutT hE₀ j).E) 𝒞.cutβ 𝒞'.cutβ O.cZ O'.cZ hr.cube hr'.cube C₁₇ hC₁₇ hr.h16 hr'.h16
    gp gp' H.gp_of H'.gp_of hα₀m hα₁m ((min_le_right _ _).trans (ham.trans ha1)) ((min_le_right _ _).trans (ham.trans ha1))
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl)
    (fun j => (𝒞'.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl)
    η hη
    (by have := hr.ct1; linarith only [this, hηC₁]) hNtm (by have := hr'.ct1; linarith only [this, hηC₁]) hNtm'
    H.βF H'.βF H.C₁₉_nonneg ((Nat.le_of_ble_eq_true rfl).trans h15) ((Nat.le_of_ble_eq_true rfl).trans h15') hsz.R27T hsz'.R27T hθ hsz.r12 hsz'.r12
    hsz.c1nn hsz'.c1nn ((Nat.le_of_ble_eq_true rfl).trans h15) ((Nat.le_of_ble_eq_true rfl).trans h15') F.β_pos.le
    hN4 hN4' hsz.N4 hsz'.N4
    (fun hn1 y hy => hjs hn1 𝒢 hmw hC y (hYO hy)) (fun hn1 y hy => hjs hn1 𝒢' hmw' hC' y (hYO' hy))
    hsz.RM2 hsz'.RM2 hsz.RMT hsz'.RMT (fun b hb => (O.σ_b b).1 hb) (fun b hb => (O'.σ_b b).1 hb) hsz.RT2 hsz'.RT2
    hsz.RTw hsz'.RTw hsz.L3w hsz'.L3w (hFu.trans hcud) fr.1 fr.2.1
    fr.2.2.1 fr.2.2.2.1 fs.1 fs.2.1 fs.2.2.1 fs.2.2.2.1 hmc hmc'
    (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) (himg.subset.trans (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn' Y')))
    hYO hYO' H.Mw_eq H'.Mw_eq H.RW_eq H'.RW_eq H.ϱs_le H'.ϱs_le cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le
    (hFc.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hp0 hp1 hr.sm hr'.sm hr.h6 Z Z' D.sub_X D.onto_T (hU.le.trans hYZ)
    (hU'.le.trans hYZ') q c (PairArgs.hat hmn fun j X z hm hX => hA j X z hm (hX.trans hU.le)) (PairArgs.hat hmn' fun j X z hm hX => hA' j X z hm (hX.trans hU'.le)) hr.z1 hr'.z1 hr.z2 hr'.z2 hr.z3 hr'.z3 hr.Jγ hAl hr.smG hr'.smG
    hs1 hs2 hs3 hs1' hs2' hs3' hmw3 hmw3
    hsz0 (Nat.mul_pos two_pos (pow_pos 𝒢.S.Lpos _)) (ellT_eq_gridSide 𝒢.S hmn) ((a0_le_half_gridSide 𝒢.S hsz.mM1 n).trans (half_le_self hsz0.le))
    (by rw [hU]; exact hY.1.isCubeUnion) (by rw [hU]; exact hY.2) hsz0' (Nat.mul_pos two_pos (pow_pos 𝒢'.S.Lpos _)) (ellT_eq_gridSide 𝒢'.S hmn')
    ((a0_le_half_gridSide 𝒢'.S hsz'.mM1 n).trans (half_le_self hsz0'.le)) hYcu' (by rw [hU']; exact hY'.2) hr.smT hr'.smT
    H.RWM H'.RWM hZ.2.2.sub hZ'.2.2.sub hZ.2.1.isCubeUnion hZ'.2.1.isCubeUnion hr.a1 hr'.a1 hr.a2
    (𝒢'.numbers.βd_eq.trans 𝒢.numbers.βd_eq.symm) hBr hCZ hCZ' hZe hZe' hNj hNj' (boxWidth_same _) (boxWidth_odd _)
    (boxWidth_dvd hj') D.lat_corr (boxSide_same _) hrep.rep.derived hne hTH
    hT0 hTT hMM D.vdvd
    (pow_dvd_N0 𝒢.S hj (Nat.le_succ _)) hdv'
    (D.cells_near hZ) D.bset_corr D.cset_corr hq0
    hql (seven_half_lt_nn 𝒢.S hL28 hj) hnn' (ellT_eq_even_stepSide 𝒢.S hj) (ellT_eq_even_stepSide 𝒢'.S hj')
    (fun m hm => ⟨three_stepSide_le_ellT 𝒢.S hL28 hj m hm, (hsS m).symm ▸ three_stepSide_le_ellT 𝒢'.S hL28' hj' m hm⟩) hNt
    (fun hσ1 j X z hτm hs hXX hXX' p hp =>
      D.cut_terms_centre hY hmn 𝒞 𝒞' hE₀ τ hτ hσ hTe j X z hτm hs hXX hXX' p hp.1 (Or.inl hσ1))
    (fun y _ => iff_of_false (fun h => (hΩ2 ▸ h : _ ∈ (∅ : Set 𝒢.Tr))) fun h => (hΩ2' ▸ h : _ ∈ (∅ : Set 𝒢'.Tr)))
    (pow_mul_half_le 𝒢.S n hL28 hsz.L2M) (D.region hZ hZ' hY hY' hYY hmn hmn') hβo ha₅ h4 hl.2.1 hl.2.2.1 fr.2.2.2.2 fs.2.2.2.2
    (hy.trans hcd1) ((hMr ▸ hy).trans hcd1) h128 hN6 hN6' (D.W.hsm_of D.RWM 𝒢.wide)
    (by rw [mul_assoc]; exact D.W.hsm_of' D.RWM' 𝒢'.wide) hQ' (D.sizesA hmM2 H.M_ge 𝒢.Q.m₁_le) hMesh hϱ27
    (hwd 𝒢.S 𝒢.wide rfl rfl) (hwd 𝒢'.S 𝒢'.wide hLL hMM) hPC.1 hPC.2 hPq.1 hPq.2 (hsq _ (by linarith only [hp0, hp1]) le_rfl)
    hcq1 (two_sp_lt_gridSide 𝒢.S (show 3 ≤ 𝒢.S.L by omega) hsz.L2M) hq1 hq1'
    (by rw [hgN, hSh]; exact ⟨hF3.b1, by have := hF3.b2; have h2 := mul_nonneg (Real.exp_pos (112 * (2 ^ (10 : ℕ) * κ + 1 / 2))).le hrow3; linarith only [this, h2]⟩)
    (hr.cube₁₁.trans (hc₁₁.trans hx1)) (hr'.cube₁₁.trans (hc₁₁.trans hx1)) ((min_le_right _ _).trans (ham.trans ha2))
    ((min_le_right _ _).trans (ham.trans ha2)) hC1F hNtm (hMr ▸ hC1F) hNtm' ((min_le_right _ _).trans (ham.trans ha3))
    ((min_le_right _ _).trans (ham.trans ha3)) (by have := (min_le_right α₁ am).trans (ham.trans ha5); linarith only [this])
    (ηh := c₁₅ * mm / 3) (by positivity) (by rw [hmin]) (by linarith only [hη6]) h6r h2r
    (fun Yc σ hσ U₁ t v₁ hv hsk hadm ht => O.lift hL28 hRS H.γ_pos.le hFc H.RWM hmn rfl rfl Yc σ hσ U₁ t v₁ hv hsk hadm ht)
    (fun Yc σ hσ U₁ t v₁ hv hsk hadm ht => (O'.lift hL28' hRS' H.γ_pos.le hFc H'.RWM hmn' (by rw [hLL]) hγ₂ Yc σ hσ U₁ t v₁
      hv hsk hadm ht).1)
    ((min_le_right _ _).trans (ham.trans ha4)) ((min_le_right _ _).trans (ham.trans ha4))
    (le_min (hdiv _ _ hdE.1 hx3) (le_min (hdiv _ _ hdE.2.1 hx4) (hdiv _ _ hdE.2.2 hx5)))
    hηK (hSi.elim Or.inl (·.1.1)) (hSi.imp_right (·.1.2.1)) (hSi.elim Or.inl (·.1.2.2)) e he0 hAe (hgO _ fun _ hB => hB.2.2)
    (fun hn1 => hSi.imp_right (·.2.1.1 hn1)) (hSi.imp_right (·.2.1.2))
  exact hcon ((congrArg₂ (fun g C => O'.PV gp' hmc' hRS' 𝒢'.OD hmn' g (fun j => (𝒞'.cutT hE₀ j).E) 𝒞'.cutβ C
    (D.push q) αp₀ αp₁ (D.W.transportNL A)) hgc himg.symm).trans key)

end RetainedUnit
end CoreLean
