module

public import CoreLean.LAPairCrit
public import CoreLean.LAStepRep
public import CoreLean.LAConsTQFamily
public import CoreLean.LAPairChartFam
public import CoreLean.LAIIFC25

@[expose] public section

/-! # The holomorphy of the potentials of the pairs of the step

BALABAN_CORE.tex, `prop:localised-action`(ii), the holomorphy: along a family of pairs with representatives of one real
part whose forms depend holomorphically on a parameter, and functions `A` which do, the potential of `Y` and its rest are
holomorphic in the parameter.
* `restrK_analyticAt`, `restrψ_analyticAt`.
* `PV_F12` : the potential with the constituents in `Y`.
* `pair_holo`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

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

variable {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)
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

omit [NeZero N] in
/-- The restriction of the forms `K` is holomorphic in a parameter. -/
theorem restrK_analyticAt (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : E → Form2 N (SequenceAverages.N0 S)} {t : E} (hK : AnalyticAt ℂ K t) :
    AnalyticAt ℂ (fun t => restrK S Z (K t)) t := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun ν' => analyticAt_pi_iff.2 fun x => ?_
  have h := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK μ) ν') x
  by_cases hc : μ ≠ ν' ∧ PlaqIn (fineSet S Z) μ ν' x
  · exact h.congr (Eventually.of_forall fun _ => (ite_eq_left hc).symm)
  · exact analyticAt_const.congr (Eventually.of_forall fun _ => (ite_eq_right hc).symm)

omit [NeZero N] in
/-- The restriction of the forms `ψ` is holomorphic in a parameter. -/
theorem restrψ_analyticAt (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : E → Form0 N (SequenceAverages.N0 S)} {t : E} (hψ : AnalyticAt ℂ ψ t) :
    AnalyticAt ℂ (fun t => restrψ S Z (ψ t)) t := by
  refine analyticAt_pi_iff.2 fun x => ?_
  have h := analyticAt_pi_iff.1 hψ x
  by_cases hc : x ∈ fineSet S Z
  · exact h.congr (Eventually.of_forall fun _ => (ite_eq_left hc).symm)
  · exact analyticAt_const.congr (Eventually.of_forall fun _ => (ite_eq_right hc).symm)

set_option hygiene false in
local notation "K12" => consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset
set_option hygiene false in
local notation "F12" => GridMaps.WGrid.F12 𝒢.S n mw hmw' hC hmn 𝒢.OD
  (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset

/-- **The sum over the constituents with fewer of the first two kinds**: those left out have no terms. -/
theorem Vcons_sub_K12 {α ι M : Type*} [DecidableEq α] [AddCommMonoid M] (𝒰 : Finset α) {K K' K₃ : Finset ι}
    [DecidablePred (· ∈ K)] [DecidablePred (· ∈ K')] (Cc : ι → Finset α)
    (e : Finset α → Finset α) (t₁ t₃ : ι → Finset α → M) (Y : Finset α) (hsub : K' ⊆ K) (h₃ : ∀ i ∈ K₃, i ∉ K)
    (h₀ : ∀ i ∈ K, i ∉ K' → Cc i ⊆ Y → ∀ σ, t₁ i σ = 0) :
    Vcons 𝒰 K K₃ Cc e (fun i σ => if i ∈ K then t₁ i σ else t₃ i σ) Y =
      Vcons 𝒰 K' K₃ Cc e (fun i σ => if i ∈ K' then t₁ i σ else t₃ i σ) Y := by
  unfold Vcons
  refine congrArg₂ (· + ·) (Eq.symm ?_) (Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun i hi => ?_)
  · refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset_filter _ hsub) (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨h1, h3⟩ := Finset.mem_filter.1 h1
      exact (ite_eq_left h1).trans (h₀ i h1 (fun h => h2 (Finset.mem_filter.2 ⟨h, h3⟩)) h3 _)
    · have h1 := (Finset.mem_filter.1 hi).1
      exact (ite_eq_left h1).trans (ite_eq_left (hsub h1)).symm
  · have h1 := h₃ i (Finset.mem_filter.1 hi).1
    exact (ite_eq_right h1).trans (ite_eq_right fun h2 => h1 (hsub h2)).symm

set_option hygiene false in
local notation "TS" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The potential at a pair with fewer constituents of the first two kinds**: the functions of those left out vanish. -/
theorem VpairQ_sub_K12 (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (TS).L ^ (TS).mM} {hR : 12 * (TS).L ≤ (TS).R}
    {ΩD : Set (Tor (ellT (TS).L (TS).mT))} (hD : GridDirichlet (TS) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TS) N → (LBond (TS) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TS)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TS) N → (LBond (TS) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TS)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TS) N → (Form2 N (SequenceAverages.N0 (TS)) × Form0 N (SequenceAverages.N0 (TS)) ×
      Form1 N (SequenceAverages.N0 (TS))) →L[ℂ] Form1 N (SequenceAverages.N0 (TS)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TS).mT + (TS).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (q₁ qY : Quad (TS) N) {ι : Type*} {K K' K₃ : Finset ι}
    (Cc : ι → Finset (Tor (ellT (TS).L (TS).mT))) (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TS)) → ℂ)
    (Y : Finset (Tor (ellT (TS).L (TS).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    (hsub : K' ⊆ K) (h₃ : ∀ i ∈ K₃, i ∉ K) (h₀ : ∀ i ∈ K, i ∉ K' → Cc i ⊆ Y → ∀ H, Kf₁ i H = 0) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K K₃ Cc Kf₁ Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K' K₃ Cc Kf₁ Kf₃ Y A AT := by
  unfold VpairQ
  have h := Vcons_sub_K12 (lat_piSide_finite (S := TS) hmn).toFinset Cc (enl2Cells S n mw hmw' hC hmn)
    (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) σ A)
    (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qY (Kf₃ i) σ AT) Y hsub h₃
    (fun i h1 h2 h3 σ => consTQ_zero S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i)
      (h₀ i h1 h2 h3) σ A)
  exact congrArg (fun v => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A +
    VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A + v) h

/-- The constituents in `Y` whose cube meets their term are constituents of the first two kinds. -/
theorem F12_sub {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    (hj : n < 𝒢.S.k) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT))) : F12 C ⊆ K12 :=
  fun _ hi => (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1

/-- **The constituents of the first two kinds of the potential of `Y` at a pair are those in `Y`** whose cube meets their
term: the functions of the others vanish. -/
theorem PV_F12 {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αg₀ αg₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁ (baseSite 𝒢.S m k.1))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ)
    (E : ℕ → TermFamily (N := N) 𝒢.S) (β : ℕ → ℝ) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {Z : Set 𝒢.Tr} (q : PairOn (N := N) 𝒢.S Z) (α₀ α₁ : ℝ) (A : 𝒢.Fld) :
    O.PV gp hmc hRS 𝒢.OD hmn g E β C q α₀ α₁ A =
      VspaceDef 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g 𝒢.Q hj hmc hRS 𝒢.OD E β
        O.cZ gp (F12 C) C q α₀ α₁ A := by
  unfold StepObjs.PV VspaceDef
  by_cases h : Nonempty (SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS (centreYc 𝒢.S n mw hmw' hC C) q α₀ α₁)
  · rw [dite_eq_left h, dite_eq_left h]
    refine VpairQ_sub_K12 (hsub := F12_sub G hG R₀ P₀ hj hmn C) (h₃ := ?_) (h₀ := ?_) ..
    · intro i hi
      rcases i with i | ⟨m, k⟩
      · simp [consK3top] at hi
      · exact GridMaps.WGrid.not_inr_mem_consK12 _ _ _
    · intro i h1 h2 h3
      exact consKfP_eq_zero hG _ _ _ _ _ _ _ _ _ i fun hl => h2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, hl⟩, h3⟩)
  · rw [dite_eq_right h, dite_eq_right h]

/-- **The holomorphy of the potentials of the pairs of the step** (see the module documentation). -/
theorem pair_holo :
    ∃ (cu a₀ cdp' c₁₅ Cbc Cct' : ℝ) (Cbs : Finset ℝ), 0 < cu ∧ 0 < a₀ ∧ 0 < cdp' ∧ 0 < c₁₅ ∧ 0 ≤ Cbc ∧ 0 < Cct' ∧
      (∀ C ∈ Cbs, 0 ≤ C) ∧
    ∀ (F : WalkNums) (c₁₂ C₁₉ C₁₇ : ℝ), 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ → ∃ crl' c₁₁' : ℝ, 0 < crl' ∧ 0 < c₁₁' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      cQ ≤ cu → am ≤ a₀ → 0 < am → cdp ≤ cdp' → crl ≤ crl' → c₁₁ ≤ c₁₁' →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
      Cct' * (3 * η) ≤ 1 / 2 →
    ∀ ρ₁ : ℝ, 0 < ρ₁ → (∀ x, 0 ≤ x → x ≤ ρ₁ → ∀ C ∈ Cbs,
        StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc C η
          (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y Z : Set 𝒢.Tr), 𝒢.ZCond Z →
      𝒢.YIn Y Z → ∀ (m : ℕ) (Ω : Set (Fin m → ℂ)), IsOpen Ω → ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N)
      (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S Z) (A' : (Fin m → ℂ) → XBonds 𝒢.S Z → Mat)
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' Ω → AnalyticOnNhd ℂ K Ω → AnalyticOnNhd ℂ ψ Ω → AnalyticOnNhd ℂ p Ω → AnalyticOnNhd ℂ A Ω →
      (∀ z ∈ Ω, 𝒞.args Y Z (q' z) U) →
      (∀ z ∈ Ω, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ (q' z) U (A' z) (K z) (ψ z) (p z) ∧
        (∀ μ x, A z μ x ∈ G.lieC) ∧ 6 * (𝒞.g * ‖A z‖) < ρ₁) →
      let V := pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y
      AnalyticOnNhd ℂ (fun z => (V (restrictPairTo 𝒢.S Z Y (q' z))).V (A z)) Ω ∧
      AnalyticOnNhd ℂ (fun z => (V (restrictPairTo 𝒢.S Z Y (q' z))).V'' (A z)) Ω := by
  obtain ⟨cQ₁, Kf, cmf, am₁, c₁₅a, Cbc, Cb, hcQ₁, hKf, hcmf, ham₁, hc₁₅a, hCbc, hCb, HREP⟩ :=
    pairPot_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdpa, hcdpa, HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdf, hcdf, HCF⟩ := exists_chart_family G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨c₀', a', Cct', cq, Cb', a₆, c₁₅b, cq₁, Cb₁, hc₀', ha', hCct', hcq, hCb', ha₆, hc₁₅b, hcq₁, hCb₁, H13⟩ :=
    VspaceDef_family_analyticAt_h13 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM
  obtain ⟨cT, CbT, hcT, hCbT, HT⟩ := consTQ_family_analyticAt G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨c₀q, Kq, cmq, cQq, CJ₁q, CJ₂q, CdJq, hc₀q, hcmq, -, -, -, -, -, hKq, HR⟩ :=
    remainder_local G hG hGc hconn hN (hS R₀) h28 rM hrM
  obtain ⟨-, haL, -, hcrL, -, hcdL, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at haL
  change 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcrL
  change 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcdL
  obtain ⟨-, hCL⟩ := LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl
  obtain ⟨cu, hcu0, hcu1, hcu2, hcu3, hcu4, hcu5, hcu6, hcu7⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ cQ₁ ∧ cu ≤ c₀q ∧ cu ≤ cq ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ 1 / 256 ∧ cu ≤ cq₁ ∧ cu ≤ cT :=
    ⟨min (min (min cQ₁ c₀q) (min cq (min (min _ _) (1 / 256)))) (min cq₁ cT),
      lt_min (lt_min (lt_min hcQ₁ hc₀q) (lt_min hcq (lt_min (lt_min hcrL hcdL) (by norm_num)))) (lt_min hcq₁ hcT),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨a₀, ha₀, ha1, ha2, ha3, ha4, ha5⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ am₁ ∧
      a₀ ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM ∧
      a₀ ≤ a' ∧ a₀ ≤ a₆ ∧ a₀ ≤ 1 / 88 :=
    ⟨min (min am₁ _) (min a' (min a₆ (1 / 88))),
      lt_min (lt_min ham₁ haL) (lt_min ha' (lt_min ha₆ (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨cu, a₀, min cdpa cdf, min c₁₅a (c₁₅b / 3), Cbc, Cct', {Cb, Cb', Cb₁, CbT}, hcu0, ha₀, lt_min hcdpa hcdf,
    lt_min hc₁₅a (by linarith only [hc₁₅b]), hCbc, hCct', by
      intro C h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> assumption, ?_⟩
  intro F c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crq, hcrqE⟩ : ∃ x, x = crl₀ Kq cmq hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrq : 0 < crq := hcrqE ▸ crl₀_pos (zero_le_one.trans hKq) hcmq hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  have hC2 : 0 < 2 * (Cct' * (C₁₇ + 1)) := by positivity
  refine ⟨min (crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0) crq, min c₀' (1 / (2 * (Cct' * (C₁₇ + 1)))),
    lt_min (crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl) hcrq,
    lt_min hc₀' (one_div_pos.2 hC2), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 mw hmw' hC hj γ B a₃ a₅ αb αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am
    α₀ α₁ H hcQ ham ham0 hcdp hcrl hc₁₁ ρ E₀ 𝒞 hE₀ η hη hη6 hηC hηC' ρ₁ hρ₁ hF hmc hRS hmn Y Z hZ hY m Ω hΩ U q' A'
    K ψ p A hA' hK hψ hp hA hargs hall V
  have hsz := H.sizes
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hκ2 : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ :=
    H.κ_ge.trans (le_mul_of_one_le_left (by linarith only [H.κ_ge]) (by norm_num))
  have hκp0 : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by linarith only [hκ2]
  have hFu : F.ccube ≤ cu := H.ccube_le.trans hcQ
  have hF256 : F.ccube ≤ 1 / 256 := hFu.trans hcu5
  have hcE1 : F.cE ≤ 1 / 256 := F.cE_le.trans hF256
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hle := carrier_le_complexified G hGc hconn
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ∀ X : 𝒢.Fld, ‖((𝒞.g : ℝ) : ℂ) • X‖ = 𝒞.g * ‖X‖ := fun X => by rw [norm_smul, hgn]
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.1.isCubeUnion
  have hYZ : Yc ⊆ Z := hU.le.trans (Set.subset_union_left.trans hY.2)
  have hZO : Z ⊆ 𝒢.S.Ω (n + 1) := hZ.2.2.sub
  have hYO : Yc ⊆ 𝒢.S.Ω (n + 1) := hYZ.trans hZO
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hmem1 : Cb ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ) := by simp
  have hmem2 : Cb' ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ) := by simp
  have hmem3 : Cb₁ ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ) := by simp
  have hmem4 : CbT ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ) := by simp
  -- the potentials at the representatives
  have hη6a : 6 * η < c₁₅a * mm := hη6.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (H.min_eq ▸
    (lt_min H.α₀_pos H.α₁_pos).le))
  have hη6b : 6 * η < c₁₅b / 3 * mm := hη6.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (H.min_eq ▸
    (lt_min H.α₀_pos H.α₁_pos).le))
  have hPV : ∀ z ∈ Ω, ∀ c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc (q' z) αp₀ αp₁, c.Ux = U →
      LieCQuad G (formValue 𝒢.S Z c.A'X, c.K, c.ψ, (repQuad 𝒢.S n mw hmw' hC (q' z) c.Ux c.K c.ψ c.p).p) →
      (V (restrictPairTo 𝒢.S Z Y (q' z))).V (A z) =
        O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) (q' z) αp₀ αp₁ (A z) ∧
      (V (restrictPairTo 𝒢.S Z Y (q' z))).V'' (A z) =
        O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) (q' z) αp₀ αp₁ (A z) -
          O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC (q' z) c.Ux c.K c.ψ c.p) (A z) := by
    intro z hz c hcU hl
    have hx0 : 0 ≤ 𝒞.g * ‖A z‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
    have h := HREP (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hcQ.trans hcu1) le_rfl (ham.trans ha1))
      (hcrl.trans (min_le_left _ _)) 𝒞 hE₀ η hη hη6a hηC (A z) (hall z hz).2.1
      (hF _ hx0 (by linarith only [hx0, (hall z hz).2.2]) _ hmem1) hmc hRS hmn Y Z hZ hY (q' z) c hl (hcU ▸ hargs z hz)
      (fun _ => 1) (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))
    rw [gaugePair_one, adField_one] at h
    exact h
  suffices hmain : ∀ z₀ ∈ Ω, AnalyticAt ℂ (fun z => (V (restrictPairTo 𝒢.S Z Y (q' z))).V (A z)) z₀ ∧
      AnalyticAt ℂ (fun z => (V (restrictPairTo 𝒢.S Z Y (q' z))).V'' (A z)) z₀ from
    ⟨fun z hz => (hmain z hz).1, fun z hz => (hmain z hz).2⟩
  intro z₀ hz₀
  -- one chart near `z₀`
  have H' := H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM le_rfl (hcdp.trans (min_le_left _ _)) le_rfl
  obtain ⟨c₀, hc₀U, hc₀A, -, -, -, -⟩ := HC H' hmc hRS hmn hZ hY (hall z₀ hz₀).1
  obtain ⟨Ff, Tf, hFf, hTf, hev⟩ := HCF 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge hYZ hcu hr.pos₀ hr.pos₁
    (hr.smC.trans (hcdp.trans (min_le_right _ _))) c₀
  rw [hc₀A] at hFf hTf hev
  obtain ⟨Vp, hVps, hVp, hz₀V⟩ := _root_.mem_nhds_iff.1
    (((hA' z₀ hz₀).continuousAt.eventually hev).and (hΩ.mem_nhds hz₀))
  have hcf : ∀ z ∈ Vp, ∃ c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc (q' z) αp₀ αp₁, c.Ux = U ∧ c.A'X = A' z ∧
      c.K = restrK 𝒢.S Z (K z) ∧ c.ψ = restrψ 𝒢.S Z (ψ z) ∧ c.p = p z ∧
      LieCQuad G (formValue 𝒢.S Z c.A'X, c.K, c.ψ, (repQuad 𝒢.S n mw hmw' hC (q' z) c.Ux c.K c.ψ c.p).p) ∧
      chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart = chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c₀.chart ∧
      chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart = Ff (A' z) ∧
      chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart = Tf (A' z) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hVps hz
    obtain ⟨c₁, e1, e2, e3, e4, e5, hl⟩ := HC H' hmc hRS hmn hZ hY (hall z hz2).1
    obtain ⟨c₂, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hz1 αp₀ αp₁ (q' z) c₁ (e1.trans hc₀U.symm) e2 hr.pos₀.le
    refine ⟨c₂, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, ?_, f6, f7, f8 mw hmw' hC⟩
    rw [f1, f2, f3, f4, f5]; exact hl
  choose cf hcU hcA hcK hcψ hcp hcl hcR hcF hcT using hcf
  have hchart : ∀ z (hz : z ∈ Vp), (∀ μ x, (cf z hz).chart.field μ x ∈ G.lieC) ∧
      ∀ μ x, (cf z hz).chart.critical μ x ∈ G.complexified := by
    intro z hz
    obtain ⟨hUG, hA'l, hPl, hA0, hrepc⟩ := rep_layer_hyps_S 𝒢.S 𝒢.Q n hj hmc hRS hYZ hr.pos₀.le (cf z hz).rep
    obtain ⟨h1, h2, -⟩ := hCL 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hRS hmc H.M_ge Yc hcu _ (RetainedSmallField.layerSupport_self _ _) αp₀ αp₁ hr.pos₀ hr.pos₁ hr.smG
      _ _ _ hUG hA'l (funext fun b => (hrepc b).symm) hPl hA0 (cf z hz).chart
    exact ⟨h1, h2⟩
  -- the forms of the representatives
  have hK₀ := restrK_analyticAt 𝒢.S Z (hK z₀ hz₀)
  have hψ₀ := restrψ_analyticAt 𝒢.S Z (hψ z₀ hz₀)
  have hrepV : ∀ z ∈ Vp, ∀ b, (q' z).1 b = expU ((Complex.I * aC 𝒢.S) • A' z b) * U b := fun z hz b =>
    (hall z (hVps hz).2).1.rep.rep b
  have hmemV : ∀ z ∈ Vp, ((formValue 𝒢.S Z (A' z), restrK 𝒢.S Z (K z), restrψ 𝒢.S Z (ψ z),
      (repQuad 𝒢.S n mw hmw' hC (q' z) U (restrK 𝒢.S Z (K z)) (restrψ 𝒢.S Z (ψ z)) (p z)).p) :
      Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
        Form1 N (SequenceAverages.N0 (TT))) ∈ lieCQuadSub (S := TT) G hG := by
    intro z hz
    have hs := (cf z hz).skew
    have hl := hcl z hz
    rw [hcU z hz, hcA z hz, hcK z hz, hcψ z hz, hcp z hz] at hl
    rw [hcK z hz] at hs
    exact mem_lieCQuadSub.2 ⟨hl, fun μ ν x => hs ν μ x⟩
  -- the admissibility at `z₀`, and the sizes of the field
  have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hY (cf z₀ hz₀V)
  rw [hcU z₀ hz₀V, hcK z₀ hz₀V, hcψ z₀ hz₀V, hcp z₀ hz₀V] at hadm
  have hAl₀ := (hall z₀ hz₀).2.1
  have hA₀6 := (hall z₀ hz₀).2.2
  have hx0 : 0 ≤ 𝒞.g * ‖A z₀‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
  have hrsB : rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crq * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Kq cmq hG rM 𝒢.L_eq, hcrqE]
  have hcm := mul_le_mul_of_nonneg_right (hcrl.trans (min_le_right _ _))
    (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  have hHR := HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub (hFu.trans hcu2) q) (qXT_localDomains hG hcE1 F.cE_le hF256 F.RX γ F.β) O.pf
    hκp0 (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ2 rfl hc₁₂ one_pos
    (le_refl (0 : ℝ)) (hrsB ▸ H.γ_le.trans hcm) hmn 𝒞.g 𝒞.g_pos
  have hHol := hHR.1
  have hAr : ‖((𝒞.g : ℝ) : ℂ) • A z₀‖ < rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0
      (2 ^ (10 : ℕ) * κ) := by
    rw [hrsB, hgA]; exact (hF _ hx0 (by linarith only [hx0, hA₀6]) _ hmem1).lt.trans_le hcm
  -- the first term
  have hVgA := (VgVJ_family_analyticAt 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g
    (cellsOf 𝒢.S n hmn Y) (WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' Yc)) _
    (fun U₁ v W _ _ _ φ hφ hφs w₀ had A₁ hA₁ =>
      hHol U₁ v φ hφ hφs O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) w₀ had A₁ hA₁)
    q' U A' (Filter.eventually_of_mem (hVp.mem_nhds hz₀V) hrepV) _ _ p
    (Filter.eventually_of_mem (hVp.mem_nhds hz₀V) hmemV) (hA' z₀ hz₀) hK₀ hψ₀ (hp z₀ hz₀) hadm (A z₀) hAr).1
  have hVgz : AnalyticAt ℂ (fun z => O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC (q' z) U
      (restrK 𝒢.S Z (K z)) (restrψ 𝒢.S Z (ψ z)) (p z)) (A z)) z₀ :=
    hVgA.comp (f := fun z => (z, A z)) (x := z₀) (analyticAt_id.prod (hA z₀ hz₀))
  have hPVz : AnalyticAt ℂ (fun z => O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ
      (cellsOf 𝒢.S n hmn Y) (q' z) αp₀ αp₁ (A z)) z₀ := by
    -- the radii of the old terms, of the cubes, and of the fields
    have hmm : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
    have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
    have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
    have hmin : min (min α₀ am) (min α₁ am) = mm := by
      rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]
    have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
      have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
      have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
      rw [mul_inv_cancel₀ h0.ne'] at h
      rw [hmin]; exact h
    have h6r : 6 * αp₀ ≤ 𝒢.S.L * min α₀ am := by
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      exact le_min H.six (hSLr ▸ hr.le₀)
    have h2r : 2 * αp₁ ≤ 𝒢.S.L * min α₁ am := by
      rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
      exact le_min H.two (hSLr ▸ hr.le₁)
    have hC1' : Cct' * (3 * η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 := by
      have hCdl : 0 < Cdl := (LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl).2.1
      have hu : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) ≤ 1 / (2 * (Cct' * (C₁₇ + 1))) := by
        have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hCdl.le hr.pos₁.le) :
          2 * Cdl * (αp₀ + αp₁) ≤ 2 * Cdl * (αp₀ + αp₁) + Cdl * αp₁) (pow_nonneg (Nat.cast_nonneg 𝒢.S.L) 𝒢.S.mM)
        exact h1.trans (hr.cube₁₁.trans (hc₁₁.trans (min_le_right _ _)))
      have h2 := mul_le_mul_of_nonneg_left hu (mul_nonneg hCct'.le hC₁₇)
      have h3 : Cct' * C₁₇ * (1 / (2 * (Cct' * (C₁₇ + 1)))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hC2 two_pos]
        linarith only [hCct']
      linarith only [h2, h3, hηC']
    have hr₂ := hF (ρ₁ / 2) (half_pos hρ₁).le (half_le_self hρ₁.le)
    have hCbs : ∀ C ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ), 0 ≤ C := by
      intro C h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> assumption
    have hrF0 : ∀ C : ℝ, 0 ≤ C → 0 ≤ rowF hG (hS R₀) rM C (ρ₁ / 2) := fun C h => by
      have h1 := rowF_mono hG (hS R₀) hrM h le_rfl (half_pos hρ₁).le
      have h2 : rowF hG (hS R₀) rM C 0 = 0 := by simp [rowF]
      exact h2 ▸ h1
    have hrow : ∀ C ∈ ({Cb, Cb', Cb₁, CbT} : Finset ℝ), Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) *
        rowF hG (hS R₀) rM C (ρ₁ / 2) ≤ c₁₂ := fun C hC => by
      have h1 := (hr₂ C hC).b2
      have h2 := mul_nonneg (Real.exp_pos (112 * (2 ^ (10 : ℕ) * κ + 1 / 2))).le (hrF0 C (hCbs C hC))
      linarith only [h1, h2]
    have hstr : (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * CbT) * (ρ₁ / 2) < a7 (hS R₀) rM := by
      have h1 := (hF ρ₁ hρ₁.le le_rfl CbT hmem4).b1
      have h2 : 0 < a7 (hS R₀) rM := a7_pos hrM
      linarith only [h1, h2]
    -- the cells of `Y`
    have hsz0 : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
    have hpz : ellT 𝒢.S.L 𝒢.S.mT = ((2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) : ℕ) : ℝ) * 𝒢.side :=
      ellT_eq_gridSide 𝒢.S hmn
    have hMz : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
    have haz : SequenceAverages.a0 𝒢.S < 𝒢.side :=
      (a0_le_half_gridSide 𝒢.S hsz.mM1 n).trans_lt (half_lt_self hsz0)
    have hYt : tilde 𝒢.S 𝒢.side Yc ⊆ Z := by rw [hU]; exact hY.2
    -- the functions `A` as functions with values in the forms of `𝔤^c`
    obtain ⟨PL, hPL⟩ := LinearMap.exists_leftInverse_of_injective
      (lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG).subtype (Submodule.ker_subtype _)
    have hPL' : ∀ X : lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG, PL (X : 𝒢.Fld) = X := fun X => LinearMap.congr_fun hPL X
    have hOA : IsOpen {X : 𝒢.Fld | 6 * (𝒞.g * ‖X‖) < ρ₁} :=
      isOpen_lt (continuous_const.mul (continuous_const.mul continuous_norm)) continuous_const
    have hTr3 := (pair_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hY (cf z₀ hz₀V)).2.2.2.2
      (A z₀) hAl₀
    rw [hcT z₀ hz₀V] at hTr3
    refine AnalyticAt.congr ?_ (Eventually.of_forall fun z => (PV_F12 (𝒢 := 𝒢) G hG R₀ P₀ rM O gp hmc hRS hmn 𝒞.g _ _ _ (q' z) αp₀ αp₁
      (A z)).symm)
    have key := H13 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD wH fH w0 f0 wT fT a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev
      hsz.threeL (by omega) hcO hκp0 hc₁₂.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y)
      (F12 (cellsOf 𝒢.S n hmn Y)) 𝒢.Q hSL hSN H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS hΩ2 (by omega) hsz.mM1 𝒢.OD
      (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ hC₁₇ hr.h16 O.cc gp H.gp_w
      (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2)
      (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c₀.chart) hα₀m hα₁m
      ((min_le_right _ _).trans (ham.trans ha2)) ((min_le_right _ _).trans (ham.trans ha2))
      (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
      (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF hC₁₉ (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
      hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
      (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
      (fun hn1 x hx => by
        have h := le_sc_walk 𝒢.S n mw hmw' hC le_rfl (𝒢.S.Ω_anti (Nat.le_succ n) (hYO hx))
        exact ⟨h, hn1.trans h⟩)
      hsz.RM2 hsz.RMT hbO hsz.RT2 hsz.RTw hsz.L3w (hFu.trans hcu4) hmc
      (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hYO H.Mw_eq H.RW_eq H.ϱs_le
      cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hF256.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁ hr.sm hr.h6
      Z hYZ q' hVp cf U A' (fun z => restrK 𝒢.S Z (K z)) (fun z => restrψ 𝒢.S Z (ψ z)) p (fun z => Ff (A' z))
      (fun z => Tf (A' z)) hcU hcK hcψ hcp hcR hcF hcT hrepV
      (fun z hz j X x hτ hX => hargs z (hVps hz).2 j X x hτ (hX.trans hU.le)) hmemV hz₀V (hA' z₀ hz₀) hK₀ hψ₀ (hp z₀ hz₀)
      (fun z hz => hcF z hz ▸ (hchart z hz).1)
      (fun z hz => by
        have h := (hchart z hz).2
        have e : (cf z hz).chart.critical = AverageHolo.moveC (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c₀.chart)
            (aC (TT) • Ff (A' z)) := by
          rw [← hcR z hz, ← hcF z hz]; rfl
        rw [e] at h; exact h)
      (hFf.comp_of_eq (hA' z₀ hz₀) rfl) (fun x => (hTf x).comp_of_eq (hA' z₀ hz₀) rfl)
      ⟨A z₀, hAl₀⟩ hOA hA₀6
      (fun z _ X hX hXl => by
        have hX0 : 0 ≤ 𝒞.g * ‖X‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
        have hgX : gFormNorm 𝒢.S n 𝒞.g X = 𝒞.g * ‖X‖ := hgA X
        have hX' : 6 * (𝒞.g * ‖X‖) < ρ₁ := hX
        obtain ⟨y, hy⟩ : ∃ y, y = 𝒞.g * ‖X‖ := ⟨_, rfl⟩
        rw [← hy] at hX0 hgX hX'
        have hf := hF y hX0 (by linarith only [hX0, hX']) _ hmem1
        rw [hgX, hc1T, hSh]
        exact ⟨hf.ηB, hf.s1, hf.s2, hf.d1, hf.d2⟩)
      (WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
        ((TT).ef ⁻¹' Yc)) _
      (fun U₁ v W _ _ _ φ hφ hφs w₀ had A₁ hA₁ =>
        hHol U₁ v φ hφ hφs O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) w₀ had A₁ hA₁) hadm hAr
      (r₁ := ρ₁ / 2)
      (fun C σ U₁ W _ _ _ φ hφ hφs O' hO' F' hF' w₀ A₁ hg hO'₀ =>
        HT 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hG
          (fun q => qXT_zero_sub (hFu.trans hcu7) q) (qXT_localDomains hG hcE1 F.cE_le hF256 F.RX γ F.β) hmn C (O.pf _) hκp0
          σ U₁ 0 φ hφ hφs O.σ.cset O.σ.bset hcO 𝒞.g (by rw [hSh]; exact hstr) (by rw [hSh]; exact hrow _ hmem4) O' hO' F'
          (fun p h1 h2 h3 t ht => hF' p ⟨h1, h2⟩ h3 t ht) w₀ A₁ hg.1 hg.2 hO'₀)
      hr.z1 hr.z2 hr.z3 hr.Jγ hr.smG (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _)
      (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3
      (fun i hi hiK => by
        obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 (F12_sub G hG R₀ P₀ hj hmn _ hiK)
        simp [consK3top] at hi)
      hsz0 hMz hpz haz.le hcu hYt hr.smT H.RWM hZO hZ.2.1.isCubeUnion (fun k => H.gp_of (Fin.last n) k)
      (hr.cube₁₁.trans (hc₁₁.trans (min_le_left _ _))) ((min_le_right _ _).trans (ham.trans ha3))
      ((min_le_right _ _).trans (ham.trans ha3)) hC1' hNtm (fun q => qXT_zero_sub (hFu.trans hcu3) q) (half_pos hρ₁).le
      (by rw [hSh]; exact (hr₂ _ hmem2).b1) (by rw [hSh]; exact hrow _ hmem2) (by rw [hc1T, hSh]; exact (hr₂ _ hmem2).ηb)
      (by
        rw [hgA]
        have h := mul_le_mul_of_nonneg_left hTr3.2 𝒞.g_pos.le
        linarith only [h, hA₀6])
      (by have := hsz.N4; omega) (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset
      (fun τ => Set.Finite.mem_toFinset _) (fun i hi => hi)
      ((min_le_right _ _).trans (ham.trans ha4)) ((min_le_right _ _).trans (ham.trans ha4))
      (by have := (min_le_right α₁ am).trans (ham.trans ha5); linarith only [this]) (by rw [hmin]; linarith only [hη6b])
      hsz.L2M haz (by rw [hgA]; linarith only [hx0, hA₀6]) h6r h2r (hcA z₀ hz₀V)
      (fun q => qXT_zero_sub (hFu.trans hcu6) q) (by rw [hSh]; exact (hr₂ _ hmem3).b1) (by rw [hSh]; exact hrow _ hmem3)
      (by rw [hc1T, hSh]; exact (hr₂ _ hmem3).ηb) hr.a1 hr.a2
    have hin : AnalyticAt ℂ (fun z => (z, LinearMap.toContinuousLinearMap PL (A z))) z₀ :=
      analyticAt_id.prod (((LinearMap.toContinuousLinearMap PL).analyticAt _).comp (hA z₀ hz₀))
    refine (AnalyticAt.comp_of_eq key hin (Prod.ext rfl (hPL' ⟨A z₀, hAl₀⟩))).congr ?_
    filter_upwards [hVp.mem_nhds hz₀V] with z hz
    have h := congrArg (Subtype.val) (hPL' ⟨A z, (hall z (hVps hz).2).2.1⟩)
    exact congrArg (fun X : 𝒢.Fld => VspaceDef 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM
      𝒞.g 𝒢.Q hj hmc hRS 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ gp (F12 (cellsOf 𝒢.S n hmn Y))
      (cellsOf 𝒢.S n hmn Y) (q' z) αp₀ αp₁ X) h
  refine ⟨hPVz.congr ?_, (hPVz.sub hVgz).congr ?_⟩
  · filter_upwards [hVp.mem_nhds hz₀V] with z hz
    exact (hPV z (hVps hz).2 (cf z hz) (hcU z hz) (hcl z hz)).1.symm
  · filter_upwards [hVp.mem_nhds hz₀V] with z hz
    have h := (hPV z (hVps hz).2 (cf z hz) (hcU z hz) (hcl z hz)).2
    rw [hcU z hz, hcK z hz, hcψ z hz, hcp z hz] at h
    exact h.symm

end RetainedUnit
end CoreLean

end
