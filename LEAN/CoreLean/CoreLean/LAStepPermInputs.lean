module

public import CoreLean.LAPairCrit
public import CoreLean.LAStepGridRep
public import CoreLean.LAStepGridTerms
public import CoreLean.LAPermGauge
public import CoreLean.LAPermGoodAll
public import CoreLean.LAPermInputs
public import CoreLean.LAStepGridSizes

@[expose] public section

/-! # The inputs of the potential of the step at a real pair, for the setting of the step

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The conditions of `VspaceDef_grid` for a grid map with permuted directions between two
settings of the step, at a real pair of the space of `Z`, for the terms cut to the scales `1 ≤ j ≤ n` (`choice_good`, `perm_inputs`,
`gaugeGood_quad`).
* `cut_terms_centre`: the correspondence of the cut terms for `Y` as the union of its cells;
* `perm_step_inputs`. -/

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


namespace StepGrid

variable {G hG R₀ P₀}

/-- **The correspondence of the cut terms**, with `Y` as the union of its cells. -/
theorem cut_terms_centre {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
    {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
    {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B κ₁ c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κ₁ c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {ΩD' : Set (Tor (ellT 𝒢'.S.L 𝒢'.S.mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κ₁ c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}
    (D : StepGrid 𝒢 𝒢' O O' Z Z') (hY : 𝒢.YIn Y Z) (hmn : 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k)
    {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀)
    (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (hτ : ∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x)
    (hσ : D.τ.σ = τ.σ) (hT : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y)
    (j : ℕ) (X : Set (Tor (ellT D.W.T.L D.W.T.mT))) (z : Tor (ellT D.W.T.L D.W.T.mT))
    (hτm : (OldTerm.triple j X z : OldTerm D.W.S).Mem 𝒢.OD)
    (hs : ∀ x : Site (SequenceAverages.N0 D.W.T), D.W.T.ef x ∈ X →
      D.W.T.ef x ∈ centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y))
    (hXX : fineSet D.W.T X ⊆ D.W.X) (hXX' : D.W.τ.map '' fineSet D.W.T X = fineSet D.W.T' (D.W.domMap j X))
    (p : PairOn (N := N) D.W.T X) (hp : p ∈ (𝒞.T j).dom.set X) (hr : D.W.τ.σ = 1 ∨ 𝒢.PairReal p) :
    (𝒞'.cutT hE₀ j).E (D.W.domMap j X) (pairPush (G := D.W) hXX hXX' p) (D.W.cellMap z) = (𝒞.cutT hE₀ j).E X p z :=
  D.cut_terms hY hmn 𝒞 𝒞' hE₀ τ hτ hσ hT j X z hτm
    (fun y hy => (cubesOf_cellsOf hmn hY.1.isCubeUnion : centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y) = Y) ▸ hs y hy) hXX hXX' p
    hp (hr.imp_left fun h => hσ.symm.trans h)

end StepGrid

open StepGrid in
/-- **The inputs of the potential at a real pair** (see the module documentation). -/
theorem perm_step_inputs (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ cI : ℝ, 0 < cI ∧ ∀ {F : WalkNums} {C₁₇ : ℝ}, 0 ≤ C₁₇ →
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
      {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
      {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {ΩD' : Set (Tor (ellT 𝒢'.S.L 𝒢'.S.mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {gp' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S m) // IsGood 𝒢'.S m k}),
        CubeGauge 𝒢'.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj')) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢'.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O' gp' m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      F.ccube ≤ 1 / 256 → F.ccube ≤ cI → am ≤ cI → 0 < am →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      (∀ j, 𝒞'.cutβ j = 𝒞.cutβ j) → ∀ {η : ℝ}, 0 < η → 6 * η < cI * mm →
      (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (αp₀ + αp₁) ≤ cI → η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) ≤ cI →
      1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) → 6 * αp₀ ≤ 𝒢.S.L * min α₀ am → 2 * αp₁ ≤ 𝒢.S.L * min α₁ am →
      𝒢'.OD.Nt = 𝒢.OD.Nt → 𝒢'.Q.Br = 𝒢.Q.Br → 𝒢.S.L * 𝒢.Q.P.R₂ * 𝒢.S.L ^ 𝒢.Q.P.m₁ ≤ 𝒢.S.L ^ 𝒢.Q.mc →
      𝒢.Q.P.ϱ ≤ ((27 * 𝒢.S.L ^ 𝒢.Q.mc : ℕ) : ℝ) →
    ∀ (hMM : 𝒢'.S.mM = 𝒢.S.mM) (hdv' : 𝒢.S.L ^ (𝒢.S.mM + n) ∣ SequenceAverages.N0 𝒢'.S)
      (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
      (_ : 27 ≤ 𝒢'.S.R) (_ : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
      {Y Z : Set 𝒢.Tr} {Y' Z' : Set 𝒢'.Tr} (D : StepGrid 𝒢 𝒢' O O' Z Z'), 𝒢.ZCond Z → 𝒢'.ZCond Z' → 𝒢.YIn Y Z →
      𝒢'.YIn Y' Z' → MapsOnto 𝒢 𝒢' D.τ Y Y' →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)), (∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x) → D.τ.σ = τ.σ →
      TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y → ∀ (q : PairOn (N := N) 𝒢.S Z), 𝒢.PairReal q →
    ∀ (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS (centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y)) q αp₀ αp₁),
      PairArgs 𝒢.OD 𝒞.T Y q c.Ux →
      PairArgs 𝒢'.OD 𝒞'.T Y' (D.push q) (D.push (c.Ux, c.A'X)).1 →
      PairSpaceRep 𝒢'.Q (n + 1) Z' αp₀ αp₁ αp₀ (D.push q)
        (D.push (c.Ux, c.A'X)).1 (D.push (c.Ux, c.A'X)).2 →
      (D.W.BgGood (tildeNeg D.W.T (piSide (S := D.W.T) D.W.S.mM D.W.n) 2 (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)))
          (chartCritical D.W.S D.W.n D.W.mw D.W.hmw D.W.hC 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart) ∧
        AxGood (retainedBaseReblock (minimalSeq D.W.T 𝒢.Q.P.m₁ 𝒢.Q.mc (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y))
          (D.W.n + 1) D.W.hjk (hmc.trans D.W.S.mM_le)) 𝒢.Q.P.m₁ 𝒢.Q.m₁_le (retained_base_cells 𝒢.Q.m₁_le)) (pairConfig D.W.T q) ∧
        D.W.BgGood (⋃ c ∈ cellsOf 𝒢.S n hmn Y, cell (piSide (S := D.W.T) D.W.S.mM D.W.n) c) (pairConfig D.W.S q)) ∧
      ((1 ≤ D.W.n → D.W.CubeFnsAgree hG hMM D.vdvd (pow_dvd_N0 𝒢.S hj (Nat.le_succ _)) hdv' 𝒢.wide 𝒢'.wide hmn
          (ellT_eq_even_stepSide 𝒢.S hj) (ellT_eq_even_stepSide 𝒢'.S hj') (cellsOf 𝒢.S n hmn Y) 𝒢.OD 𝒢'.OD 𝒢.Q 𝒢'.Q
          (fun j => (𝒞.cutT hE₀ j).E) (fun j => (𝒞'.cutT hE₀ j).E) 𝒞.cutβ 𝒞'.cutβ O.cZ O'.cZ gp gp'
          (chartCritical D.W.S D.W.n D.W.mw D.W.hmw D.W.hC 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart)
          (chartReal D.W.S D.W.n 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart)
          (chartField D.W.S D.W.n 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart)
          (D.W.cfgT (chartCritical D.W.S D.W.n D.W.mw D.W.hmw D.W.hC 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart))
          (D.W.cfgT (chartReal D.W.S D.W.n 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart))
          (D.W.τ.transportF1 D.W.X (chartField D.W.S D.W.n 𝒢.Q D.W.hn hmc hRS (centreYc D.W.S D.W.n D.W.mw D.W.hmw D.W.hC (cellsOf 𝒢.S n hmn Y)) c.chart)) η) ∧
        D.W.DirectFnsAgree hG hMM D.vdvd (pow_dvd_N0 𝒢.S hj (Nat.le_succ _)) hdv' hmn (ellT_eq_even_stepSide 𝒢.S hj)
          (ellT_eq_even_stepSide 𝒢'.S hj') (hsm11_of D.W 𝒢.wide) (hsm11_of' D.W hMM 𝒢'.wide) (cellsOf 𝒢.S n hmn Y) 𝒢.OD
          (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset (fun j => (𝒞.cutT hE₀ j).E) (fun j => (𝒞'.cutT hE₀ j).E)
          D.sub_X D.onto_T q (supportedConfigValue D.W.S (fineSet D.W.S Z) c.Ux) 𝒢.Q.βd (2 * η)) ∧
      ∀ O₁ : Set (Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)), (∀ B ∈ O₁, ‖((𝒞.g : ℝ) : ℂ) • B‖ ≤ cI) →
        D.W.GaugeGood (cellsOf 𝒢.S n hmn Y) O.σ.cset O.σ.bset rM 𝒞.g (pairConfig 𝒢.S q) O₁ := by
  refine Classical.byContradiction fun hcon => ?_
  have hR₂0 : 2 ≤ P₀.R₂ := (by norm_num : 2 ≤ 6).trans ((Nat.le_add_left 6 _).trans hP₀.2.2.1)
  obtain ⟨cs, aI, CI, cd₁, hcs, haI, hCI, hcd₁, HI⟩ := WGrid.perm_inputs G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) hh
  obtain ⟨cgd, hcgd, HGd⟩ := choice_good G hG hGc hconn hN R₀ P₀ hP₀ (hS R₀) hh
  obtain ⟨cgg, εg, hcgg, hεg, HGg⟩ := gaugeGood_quad G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨cI, hcI, i1, i2, i3, i4, i5, i6, i7⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ cs ∧ c ≤ cgd ∧ c ≤ aI ∧ c ≤ CI⁻¹ ∧ c ≤ cd₁ ∧ c ≤ cgg ∧ c ≤ εg := by
    refine ⟨min cs (min cgd (min aI (min CI⁻¹ (min cd₁ (min cgg εg))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine hcon ⟨cI, hcI, ?_⟩
  clear hcon
  intro F C₁₇ hC₁₇ ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 𝒢' mw hmw hC hj hmw' hC' hj' γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ ΩD hWD O ΩD' hWD' O' gp gp' m₁ R₁ CS δ₀
    cQ crl cΓ c₁₁ cdp am α₀ α₁ H H' hFc hFg0 ham6 ham0 ρ E₀ 𝒞 𝒞' hE₀ hβo η hη hη70 hy hC1I0 hNtm h6r h2r hNt hBr hMesh hϱ27 hMM hdv' hmc
    hRS hmn hRS' hmn' Y Z Y' Z' D hZ hZ' hY hY' hYY τ hτ hσ hTe q hR c hA hA' hrep
  have hLL := L_same 𝒢 𝒢'
  have hkk := k_same 𝒢 𝒢'
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSL' : 𝒢'.S.L = R₀.L := 𝒢'.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hsz := H.sizes
  have hsz' := H'.sizes
  have hr := H.radii
  have hp0 := hr.pos₀
  have hp1 := hr.pos₁
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hΩ2' : 𝒢'.S.Ω (n + 2) = ∅ := 𝒢'.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hL28' : 28 ≤ 𝒢'.S.L := hSL' ▸ hR₀
  have himg := D.image_cells hY hY' hYY hmn hmn'
  have hU : centreYc 𝒢.S n mw hmw hC (cellsOf 𝒢.S n hmn Y) = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hU' : centreYc 𝒢'.S n mw hmw' hC' ((cellsOf 𝒢.S n hmn Y).image D.W.cellMap) = Y' :=
    (congrArg (centreYc 𝒢'.S n mw hmw' hC') himg).trans (cubesOf_cellsOf hmn' hY'.1.isCubeUnion)
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  have hYZ' : Y' ⊆ Z' := Set.subset_union_left.trans hY'.2
  have hFg := hFg0.trans i6
  have ham := ham6.trans i3
  have hmm : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
  have hη7 := hη70.trans_le (mul_le_mul_of_nonneg_right i5 hmm.le)
  have hC1I : CI * (η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hC1I0.trans i4) hCI.le).trans_eq (mul_inv_cancel₀ hCI.ne')
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
  have hmin : min (min α₀ am) (min α₁ am) = mm := by
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]
  have hPq := hPG.cube.same 𝒢.numbers.P_eq 𝒢.L_eq
  have hh2 : 𝒢.S.L = 2 * hS 𝒢.S + 1 := SequenceAverages.L_eq 𝒢.S
  have hmM2 : 2 ≤ 𝒢.S.mM := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L2M
  have hmcM : 𝒢.Q.mc ≤ 𝒢'.S.mT := hmc.trans (hMM.symm.le.trans 𝒢'.S.mM_le)
  have hQ' : 𝒢'.Q = 𝒢.Q.transport 𝒢'.S hLL hMM hmcM := Q_eq hBr hmcM
  have h15 : 15 ≤ 𝒢.S.L := (Nat.le_of_ble_eq_true rfl).trans hL28
  have hsS : ∀ m, StepCubes.stepSide 𝒢.S m = StepCubes.stepSide 𝒢'.S m := fun m => by unfold StepCubes.stepSide; rw [hLL, hMM, hkk]
  have hwd : ∀ S : SeqDom, 10 * S.L ^ S.mM < S.L ^ S.mT → S.L = 𝒢.S.L → S.mM = 𝒢.S.mM →
      10 * 𝒢.S.L ^ 𝒢.Q.mc < 𝒢.S.L ^ S.mT := fun S h e1 e2 => by
    rw [e1, e2] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right 𝒢.S.Lpos hmc)).trans_lt h
  have hNj := four_lt 𝒢 hj
  have hNj' : 4 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢'.S := by rw [← hLL]; exact four_lt 𝒢' hj'
  have hmnS : 𝒢.S.mM + n ≤ 𝒢'.S.mT + 𝒢'.S.k := hMM ▸ hmn'
  have hR₂2 : 2 ≤ 𝒢.Q.P.R₂ := hR₂0.trans_eq 𝒢.numbers.P_eq.2.2.1.symm
  have hS3 := HGd D.W hSh 𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le hmc hRS H.M_ge hΩ2 hR₂2 hMesh hmn
    (cellsOf 𝒢.S n hmn Y) (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) (hU.le.trans hYZ) (by rw [hU]; exact hY.2) q hR.1
    αp₀ αp₁ hp0 hp1 (hy.trans i2) c
  have hS2 := HI _ rfl D.W hSh hMM D.vdvd (pow_dvd_N0 𝒢.S hj (Nat.le_succ _)) hdv' 𝒢.wide 𝒢'.wide hmn
    hmnS (ellT_eq_even_stepSide 𝒢.S hj) (ellT_eq_even_stepSide 𝒢'.S hj')
    (fun m hm => ⟨three_stepSide_le_ellT 𝒢.S hL28 hj m hm, (hsS m).symm ▸ three_stepSide_le_ellT 𝒢'.S hL28' hj' m hm⟩)
    (D.region hZ hZ' hY hY' hYY hmn hmn') (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) 𝒢.OD 𝒢'.OD hNt hRS hRS' hΩ2 hΩ2' h15
    𝒢.Q 𝒢'.Q hmcM hQ' hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le 𝒢.Q.βd_pos.le hSL' 𝒢'.numbers.P_eq H'.ϱ_le H'.M_ge
    (𝒢'.numbers.βd_eq.trans 𝒢.numbers.βd_eq.symm) hmn' hsz.L2M hsz'.L2M hsz.N4 hsz'.N4
    (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset (fun τ => Set.Finite.mem_toFinset _) hmc hsz.lev
    (D.sizesA hmM2 H.M_ge 𝒢.Q.m₁_le) hMesh hϱ27 (hwd 𝒢.S 𝒢.wide rfl rfl) (hwd 𝒢'.S 𝒢'.wide hLL hMM) hNj hNj' hPq.1 hPq.2 hα₀m hα₁m
    ((min_le_right _ _).trans (ham)) ((min_le_right _ _).trans (ham)) (fun j => (𝒞.cutT hE₀ j).E)
    (fun j => (𝒞'.cutT hE₀ j).E) (fun j X => (𝒞.T j).dom.set X) (fun j X z hτm hs hXX hXX' p hp h1 h2 =>
      D.cut_terms_centre hY hmn 𝒞 𝒞' hE₀ τ hτ hσ hTe j X z hτm hs hXX hXX' p hp (Or.inr ⟨h1, h2⟩))
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) (fun _ _ _ hq => hq.1)
    (fun j => (𝒞'.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl)
    𝒞.cutβ 𝒞'.cutβ hβo O.cZ O'.cZ hp0 hp1
    (hy.trans i1) gp gp' hC₁₇ hη hr.h16 hC1I hNtm H.gp_of H'.gp_of (by rw [hmin]; exact hη7) h6r h2r D.sub_X D.onto_T
    (hU.le.trans hYZ) (hU'.le.trans hYZ') hZ.2.1.isCubeUnion hZ'.2.1.isCubeUnion q hR.1 hR.2 c (PairArgs.hat hmn fun j X z hm hX => hA j X z hm (hX.trans hU.le)) (PairArgs.hat hmn' fun j X z hm hX => hA' j X z hm (hX.trans hU'.le)) hrep
  refine ⟨hS3, hS2, fun O₁ hO₁ => ?_⟩
  have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hFc hmc hRS hmn hZ hY c
  exact HGg D.W hSh hsz.lev hsz.RT2 hsz.RTw hsz.L3w ((Nat.le_of_ble_eq_true rfl).trans hRS) hsz.w22 _ (fun q' => qXT_zero_sub hFg q') _
    O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc) (cellsOf 𝒢.S n hmn Y) hadm 𝒞.g O₁ fun B hB => (hO₁ B hB).trans i7

end RetainedUnit
end CoreLean
