module

public import CoreLean.LAPairStep
public import CoreLean.LAStepChoice
public import CoreLean.LAIIF28
public import CoreLean.LABgCons

@[expose] public section

/-! # The representatives of the pairs of the step, and the invariance of the pair potentials

BALABAN_CORE.tex, `prop:localised-action`(ii): a representative `(U, A', K, ψ, p)` of a pair on `Z ⊃ Y^∼` in the space with
the radii `α'₀`, `α'₁` has a chart on `Y`, and its forms `K`, `ψ` can be replaced by their restrictions to `Z`, so that
all of its forms have their values in `𝔤^c`. Hence the potential `pairPot` can be read at it (`pairPot_rep`), and the
invariance `eq:localised-action-invariance` is the reading at `q^w` and at `q`.
* `gaugePair_one`, `adField_one`.
* `BgArgs.pair` : the pairs of the background on a set are arguments of the classes if those on the domains of the terms are.
* `PairStep.mono`.
* `exists_stepChoice` : the data of a representative of the step.
* `pair_gauge` : the invariance of the potentials of the pairs of the step. -/

open Set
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

variable {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- The background on a set `Z` with the arguments of the domains in `Y ⊆ Z`. -/
theorem _root_.CoreLean.RetainedSmallField.BgArgs.pair {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}
    {OD : OldTermData S n} {T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} {U : Config N (SequenceAverages.N0 S)} (h : BgArgs OD T U)
    {Y Z : Set (Tor (ellT S.L S.mT))} (hYZ : Y ⊆ Z) : PairArgs OD T Y (currentPair S hG Z U) (restrictSupport S (fineSet S Z) U) := by
  intro j X z hτ hX
  have e : restrictRealTo S Z X (restrictSupport S (fineSet S Z) U) = restrictSupport S (fineSet S X) U :=
    funext fun b => support_config_value_on S (fineSet S Z) U b.val.1 b.val.2 ⟨hYZ (hX b.2.1), hYZ (hX b.2.2)⟩
  rw [e, restrictPairTo_currentPair hG (hX.trans hYZ) U]
  exact h j X z hτ

/-- `Ad_1A = A`. -/
theorem adField_one (A : 𝒢.Fld) : 𝒢.adField (fun _ => (1 : GLN)) A = A :=
  funext fun μ => funext fun x => Ad_one (A μ x)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)

/-- `2(L^{n+1} + 2) < N₀`. -/
theorem StepGeometry.period_large (h28' : 28 ≤ R₀.L) (hj : n < 𝒢.S.k) :
    2 * (𝒢.S.L ^ (n + 1) + 2) < SequenceAverages.N0 𝒢.S := by
  have hL : 28 ≤ 𝒢.S.L := 𝒢.L_eq ▸ h28'
  have h1 : 𝒢.S.L ^ (n + 1) ≤ 𝒢.S.L ^ 𝒢.S.k := Nat.pow_le_pow_right (by omega) hj
  have h2 : 28 ≤ 𝒢.S.L ^ (n + 1) := hL.trans (Nat.le_self_pow (Nat.succ_ne_zero n) _)
  have h3 : 10 < 𝒢.S.L ^ 𝒢.S.mT := by
    have h := 𝒢.wide
    have h0 : 1 ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.one_le_pow _ _ (by omega)
    omega
  have h4 : 10 * 𝒢.S.L ^ 𝒢.S.k ≤ 𝒢.S.L ^ 𝒢.S.mT * 𝒢.S.L ^ 𝒢.S.k := Nat.mul_le_mul_right _ h3.le
  rw [N0_eq, pow_add 𝒢.S.L 𝒢.S.mT]
  omega

/-- **The numbers of the pairs of a step with larger bounds.** -/
theorem PairStep.mono {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ cQ' crl cΓ c₁₁ cdp cdp' am am' α₀ α₁ : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (h1 : cQ ≤ cQ') (h2 : cdp ≤ cdp') (h3 : am ≤ am') :
    PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ' crl cΓ c₁₁ cdp' am' α₀ α₁ :=
  { H with
    ccube_le := H.ccube_le.trans h1
    mm_le := H.mm_le.trans h3
    radii := { H.radii with
      smC := H.radii.smC.trans h2
      le₀ := H.radii.le₀.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      le₁ := H.radii.le₁.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) } }

/-- **The data of a representative of the step** (see the module documentation). -/
theorem exists_stepChoice : ∃ cdp : ℝ, 0 < cdp ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
      {Y Z : Set 𝒢.Tr}, 𝒢.ZCond Z → 𝒢.YIn Y Z → ∀ {q : PairOn (N := N) 𝒢.S Z}
      {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Mat} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
      {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q U A' K ψ p →
      ∃ c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc q αp₀ αp₁, c.Ux = U ∧ c.A'X = A' ∧ c.K = restrK 𝒢.S Z K ∧
        c.ψ = restrψ 𝒢.S Z ψ ∧ c.p = p ∧
        LieCQuad G (formValue 𝒢.S Z c.A'X, c.K, c.ψ, (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p).p) := by
  obtain ⟨cdp, hcdp, HC⟩ := exists_spaceChoice G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdp, hcdp, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁
    am α₀ α₁ H hmc hRS hmn Y Z hZ hY q U A' K ψ p hr
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hYZ : Yc ⊆ Z := hU.le.trans (Set.subset_union_left.trans hY.2)
  obtain ⟨c, rfl, rfl, rfl, rfl, rfl⟩ := HC 𝒢.S n 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq H.ϱ_le hj hRS hmc H.M_ge Z Yc hYZ
    (hYZ.trans hZ.2.2.sub) (by rw [hU]; exact hY.1.isCubeUnion) αp₀ αp₁ H.radii.pos₀ H.radii.pos₁ H.radii.smC q U A' K ψ p
    hr.rep hr.boxes hr.div hr.skew
  have hle := carrier_le_complexified G hGc hconn
  exact ⟨c.restr (StepGeometry.period_large G hG R₀ P₀ hR₀ hj), rfl, rfl, rfl, rfl, rfl,
    (mem_lieCQuadSub.1 (repQuad_restr_mem n mw hmw' hC hG hle q (c.pair_mem_complexified hle) c.Ux c.rep.real_mem c.A'X c.rep.form_mem
      c.K c.ψ c.p c.div c.skew)).1⟩

/-- **The invariance of the potentials of the pairs of the step** (`eq:localised-action-invariance`): at a representative
of `q'` on `Z ⊃ Y^∼`, the potential of `Y` at the restriction of `q'^w` and at `Ad_wA` is the one at the restriction of
`q'` and at `A`, and so is its rest. -/
theorem pair_gauge :
    ∃ cQ Kf cmf am c₁₅ Cbc Cb cdp : ℝ, 0 < cQ ∧ 1 ≤ Kf ∧ 0 < cmf ∧ 0 < am ∧ 0 < c₁₅ ∧ 0 ≤ Cbc ∧ 0 ≤ Cb ∧ 0 < cdp ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ crl cΓ c₁₁ α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      crl ≤ crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
    ∀ (A : 𝒢.Fld), (∀ μ x, A μ x ∈ G.lieC) →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η
        (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) (𝒞.g * ‖A‖) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y Z : Set 𝒢.Tr), 𝒢.ZCond Z →
      𝒢.YIn Y Z → ∀ (q' : PairOn (N := N) 𝒢.S Z) U A' K ψ p, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q' U A' K ψ p →
      𝒞.args Y Z q' U →
      ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal q') → ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
      let V := pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y
      (V (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V (𝒢.adField w A) = (V (restrictPairTo 𝒢.S Z Y q')).V A ∧
      (V (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V'' (𝒢.adField w A) =
        (V (restrictPairTo 𝒢.S Z Y q')).V'' A := by
  obtain ⟨cQ, Kf, cmf, am, c₁₅, Cbc, Cb, h1, h2, h3, h4, h5, h6, h7, HR⟩ :=
    pairPot_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdp, hcdp, HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  refine ⟨cQ, Kf, cmf, am, c₁₅, Cbc, Cb, cdp, h1, h2, h3, h4, h5, h6, h7, hcdp, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ crl cΓ c₁₁
    α₀ α₁ H hcrl ρ E₀ 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y Z hZ hY q' U A' K ψ p hrep harg hinv w hw
  obtain ⟨c, rfl, -, -, -, -, hl⟩ := HC H hmc hRS hmn hZ hY hrep
  have hw1 := HR H hcrl 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y Z hZ hY q' c hl harg w hw (hinv.imp id Or.inr)
  have h11 := HR H hcrl 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y Z hZ hY q' c hl harg (fun _ => 1)
    (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))
  rw [gaugePair_one, adField_one] at h11
  exact ⟨hw1.1.trans h11.1.symm, hw1.2.trans h11.2.symm⟩

end RetainedUnit
end CoreLean

end
