module

public import CoreLean.LAStepRep
public import CoreLean.LAStepGridPV
public import CoreLean.LAStepGridClause

@[expose] public section

/-! # The clause of the grid maps at the step

BALABAN_CORE.tex, `prop:localised-action`(ii), `eq:localised-action-grid`: `𝐕'(τ(Y); τ_*q, τ_*A) = 𝐕(Y; q, A)` for the
potentials of the pairs of two settings of the step with the same numbers.
* `StepGrid.pair_eq` : a pair of the second setting with the values of `q` at the corresponding bonds is the transported
  pair.
* `pair_grid`. The representative of `q` gives the one of `τ_*q` (`StepGrid.exists_rep`), the functions are replaced by
  their restrictions to the bonds of `Y` and `τ(Y)` (`StepGrid.field_corr`, and the locality in the function), and
  `PV_grid` is used at the representatives (`pairPot_rep`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N]

section PairEq

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

/-- **The transported pair is the only pair with the values of `q` at the corresponding bonds.** -/
theorem StepGrid.pair_eq (D : StepGrid 𝒢 𝒢' O O' Z Z') {τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)}
    (hσ : D.τ.σ = τ.σ) (hτ : ∀ x ∈ fineSet 𝒢.S Z, D.τ.map x = τ.map x) {q : PairOn (N := N) 𝒢.S Z} {q'' : PairOn (N := N) 𝒢'.S Z'}
    (hq : PairCorr 𝒢 𝒢' τ q q'') : q'' = D.push q := by
  have key : ∀ b : XBonds 𝒢'.S Z', q''.1 b = (D.push q).1 b ∧
      q''.2 b = (D.push q).2 b := by
    rintro ⟨⟨μ, x'⟩, hb⟩
    obtain ⟨x, hx, hxe⟩ := xbond_pre (G := D.W) D.sub_X D.onto_T ⟨(μ, x'), hb⟩
    have hxe' : τ.map x = x' := (hτ x hx.1).symm.trans hxe
    subst hxe'
    obtain ⟨ν, rfl⟩ := τ.σ.surjective μ
    have hx : x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S Z) ν := by
      have hx0 : x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S Z) (D.τ.σ.symm (τ.σ ν)) := hx
      rwa [hσ, Equiv.symm_apply_apply] at hx0
    have h1 := hq ν x hx hb
    have e1 := pairConfig_push (G := D.W) D.sub_X D.onto_T q (D.sub_X hx.1) ν
    have e2 := formValue_push (G := D.W) D.sub_X D.onto_T q (D.sub_X hx.1) ν
    have hxW : D.W.τ.map x = τ.map x := hτ x hx.1
    have hσν : D.W.τ.σ ν = τ.σ ν := congrArg (fun s : Equiv.Perm (Fin 4) => s ν) hσ
    rw [hxW, hσν] at e1 e2
    exact ⟨h1.1.trans ((((dite_eq_left hb).symm.trans e1).trans (dite_eq_left hx)).symm),
      h1.2.trans ((((dite_eq_left hb).symm.trans e2).trans (dite_eq_left hx)).symm)⟩
  exact Prod.ext (funext fun b => (key b).1) (funext fun b => (key b).2)

end PairEq

variable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'

/-- **The clause of the grid maps** (see the module documentation), for `n ≥ 1`; the locality of the potentials in the
function is the one of `pair_bounds`. -/
theorem pair_grid (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ∃ a₀ εg : ℝ, 0 < a₀ ∧ 0 < εg ∧ ∀ RW : ℕ, 30 ≤ RW →
    ∃ (mlow mwY : ℕ) (cu cdp' c₁₅ Cη Kf cmf Cbc Cb Cb' : ℝ), 0 < cu ∧ 0 < cdp' ∧ 0 < c₁₅ ∧ 0 < Cη ∧
      1 ≤ Kf ∧ 0 < cmf ∧ 0 ≤ Cbc ∧ 0 ≤ Cb ∧ 0 ≤ Cb' ∧
    ∀ (F : WalkNums) (C₁₇ : ℝ), F.RW = RW → F.β = β → F.e = F.m' + 2 → mlow ≤ F.m' → 32 * R₀.L ≤ F.RX → F.RW ≠ F.RX →
      0 ≤ C₁₇ → ∃ c₁₁' : ℝ, 0 < c₁₁' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM}
      {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k} {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM}
      {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)]
      {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {ΩD' : Set (Tor (ellT (TT').L (TT').mT))} [Fact (𝒢'.S.IsWide ΩD')]
      {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {gp' : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢'.S m) // IsGood 𝒢'.S m k}),
        CubeGauge 𝒢'.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj')) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢'.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O' gp' m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      cQ ≤ cu → crl ≤ crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 → am ≤ a₀ → 0 < am → cdp ≤ cdp' → c₁₁ ≤ c₁₁' →
      mwY ≤ mw → 4 ≤ mw →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → 𝒢'.Q.Br = 𝒢.Q.Br →
    ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm → Cη * η ≤ 1 / 2 → ∀ (εf : ℝ), (∀ x, 0 ≤ x → x ≤ 3 * εf →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η
        (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x ∧
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb' η
        (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
      (hmc' : 𝒢'.Q.mc ≤ 𝒢'.S.mM) (hRS' : 27 ≤ 𝒢'.S.R) (hmn' : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
      {Y Z : Set 𝒢.Tr} {Y' Z' : Set 𝒢'.Tr}, 𝒢.ZCond Z → 𝒢'.ZCond Z' → 𝒢.YIn Y Z → 𝒢'.YIn Y' Z' →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)), MapsOnto 𝒢 𝒢' τ Z Z' → MapsOnto 𝒢 𝒢' τ Y Y' →
      TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y →
    ∀ {q : PairOn (N := N) 𝒢.S Z} {q'' : PairOn (N := N) 𝒢'.S Z'}, τ.σ = 1 ∨ (𝒢.PairReal q ∧ 3 * εf ≤ εg) → PairCorr 𝒢 𝒢' τ q q'' →
    ∀ {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Mat} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
      {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q U A' K ψ p → PairArgs 𝒢.OD 𝒞.T Y q U →
      (∀ U'', RealCorr 𝒢 𝒢' τ U U'' → PairArgs 𝒢'.OD 𝒞'.T Y' q'' U'') →
      -- the dependence of the two potentials on the function
      (∀ A A₁ : 𝒢.Fld, 𝒢.IsField 𝒞.g εf A → 𝒢.IsField 𝒞.g εf A₁ → 𝒢.AgreeOn Y A A₁ →
        (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y (restrictPairTo 𝒢.S Z Y q)).V A =
        (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y (restrictPairTo 𝒢.S Z Y q)).V A₁) →
      (∀ U₁ A₁' K₁ ψ₁ p₁, 𝒢'.StepRep 𝒢'.Q.Br 𝒢'.Q.one_le_Br Z' αp₀ αp₁ q'' U₁ A₁' K₁ ψ₁ p₁ → PairArgs 𝒢'.OD 𝒞'.T Y' q'' U₁ →
        ∀ A A₁ : 𝒢'.Fld, 𝒢'.IsField 𝒞'.g εf A → 𝒢'.IsField 𝒞'.g εf A₁ → 𝒢'.AgreeOn Y' A A₁ →
        (pairPot O' gp' hmc' hRS' hmn' 𝒞'.g (fun j => (𝒞'.cutT hE₀ j).E) 𝒞'.cutβ αp₀ αp₁ (𝒞'.args Y') Y'
          (restrictPairTo 𝒢'.S Z' Y' q'')).V A =
        (pairPot O' gp' hmc' hRS' hmn' 𝒞'.g (fun j => (𝒞'.cutT hE₀ j).E) 𝒞'.cutβ αp₀ αp₁ (𝒞'.args Y') Y'
          (restrictPairTo 𝒢'.S Z' Y' q'')).V A₁) →
    ∀ {A : 𝒢.Fld} {A'' : 𝒢'.Fld}, 𝒢.IsField 𝒞.g εf A → 𝒢'.IsField 𝒞'.g εf A'' → FieldCorr 𝒢 𝒢' τ Y A A'' →
      (pairPot O' gp' hmc' hRS' hmn' 𝒞'.g (fun j => (𝒞'.cutT hE₀ j).E) 𝒞'.cutβ αp₀ αp₁ (𝒞'.args Y') Y'
        (restrictPairTo 𝒢'.S Z' Y' q'')).V A'' =
      (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y (restrictPairTo 𝒢.S Z Y q)).V A := by
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨a₀, εg, ha₀, hεg, HG⟩ := PV_grid G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hh hPG β hβ0 hβ1
  obtain ⟨cQr, Kf, cmf, amr, c₁₅r, Cbc, Cb, hcQr, hKf, hcmf, hamr, hc₁₅r, hCbc, hCb, HR⟩ :=
    pairPot_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdc, hcdc, HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  have hcre := (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.1
  obtain ⟨Cct, hCct⟩ : ∃ x, x = LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀)
    h28 rM hrM := ⟨_, rfl⟩
  refine hcon ⟨min a₀ amr, εg, lt_min ha₀ hamr, hεg, fun RW hRW => ?_⟩
  obtain ⟨mlow, mwY, cu, cdp', c₁₅, Cη, Cb', hcu, hcdp', hc₁₅, hCη, hCb', HG⟩ := HG RW (by omega)
  refine ⟨mlow, mwY, min cu cQr, min cdp' (min cdc (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose),
    min c₁₅ c₁₅r, max Cη Cct, Kf, cmf, Cbc, Cb, Cb', lt_min hcu hcQr, lt_min hcdp' (lt_min hcdc hcre),
    lt_min hc₁₅ hc₁₅r, lt_max_of_lt_left hCη, hKf, hcmf, hCbc, hCb, hCb', ?_⟩
  clear hcon
  intro F C₁₇ hFRW hFβ hFe hFm hRX hRWX hC₁₇
  obtain ⟨c₁₁', hc₁₁', HG⟩ := HG F C₁₇ hFRW hFβ hFe hFm hRX hRWX hC₁₇
  refine ⟨c₁₁', hc₁₁', ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 𝒢' mw hmw hC hj hmw' hC' hj' γ B c₁₂ C₁₉ a₃ a₅ αb αp₀ αp₁ ΩD hWD O ΩD' hWD' O' gp gp' m₁ R₁ CS δ₀
    cQ crl cΓ c₁₁ cdp am α₀ α₁ H H' hcQ hcrl ham ham0 hcdp hc₁₁ hmwY hmw4 ρ E₀ 𝒞 𝒞' hE₀ hgc hβc hBr η hη hη6 hηC εf hF hmc hRS
    hmn hmc' hRS' hmn' Y Z Y' Z' hZ hZ' hY hY' τ hτZ hτY hT q q'' hσR hq U A' K ψ p hr hargs hargs' hloc hloc' A A'' hA hA'' hAA
  have hmm0 : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
  have hη1 : 6 * η < c₁₅ * mm := hη6.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hmm0.le)
  have hη2 : 6 * η < c₁₅r * mm := hη6.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hmm0.le)
  have hη3 : Cη * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hη.le).trans hηC
  have hη4 : Cct * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le).trans hηC
  rw [hCct] at hη4
  have hcd1 := hcdp.trans (min_le_left _ _)
  have hcd2 := hcdp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcd3 := hcdp.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the grid map on the neighbourhood of `Z`, and the transported pair
  obtain ⟨D, hσ, hD⟩ := exists_stepGrid 𝒢 𝒢' O O' τ hτZ hZ hZ' (hFRW ▸ hRW) hmw4 H.RWM hR₀
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  have hDY : MapsOnto 𝒢 𝒢' D.τ Y Y' := (Set.image_congr fun x hx => hD x (hYZ hx)).trans hτY
  have hqe := D.pair_eq hσ hD hq
  -- the representatives
  have hp0 := H.radii.pos₀
  have hp1 := H.radii.pos₁
  have hL1 : (1 : ℝ) ≤ (𝒢.S.L : ℝ) := by exact_mod_cast 𝒢.S.Lpos
  have hL2 : (𝒢.S.L : ℝ) ^ 2 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by exact_mod_cast H.sizes.L2M
  have hsm : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (αp₀ + αp₁) ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose := H.radii.smC.trans hcd3
  have hc0 : (𝒢.S.L : ℝ) ^ 2 * αp₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose :=
    (mul_le_mul hL2 (le_add_of_nonneg_right hp1.le) hp0.le (zero_le_one.trans (one_le_pow₀ hL1))).trans hsm
  have hc1 : (𝒢.S.L : ℝ) * αp₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose :=
    (mul_le_mul ((le_self_pow₀ hL1 two_ne_zero).trans hL2) (le_add_of_nonneg_left hp0.le) hp1.le
      (zero_le_one.trans (one_le_pow₀ hL1))).trans hsm
  have hr' := D.exists_rep hGc hconn hP₀ hh hPG H.ϱ_le H.M_ge hBr hZ hZ' hp0 hp1 hc0 hc1 hr
  rw [← hqe] at hr'
  obtain ⟨c, hcU, hcA, -, -, -, hc⟩ := HC (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM le_rfl hcd2 le_rfl) hmc hRS hmn hZ hY hr
  obtain ⟨c', hcU', -, -, -, -, hc'⟩ :=
    HC (H'.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM le_rfl hcd2 le_rfl) hmc' hRS' hmn' hZ' hY' hr'
  -- the arguments of the classes
  have hA' : PairArgs 𝒢'.OD 𝒞'.T Y' q'' (D.push (U, A')).1 := hargs' _ fun μ x h h' => by
    have hx : D.τ.map x = τ.map x := hD x h.1
    have key : ∀ y (_ : y = D.τ.map x) (ν : Fin 4) (_ : ν = D.τ.σ μ) (h' : (ν, y) ∈ supportBondSet 𝒢'.S (fineSet 𝒢'.S Z')),
        (D.push (U, A')).1 ⟨(ν, y), h'⟩ = U ⟨(μ, x), h⟩ := by
      rintro _ rfl _ rfl h'
      exact (pairPush_corr D.sub_X D.onto_T (U, A') μ x h h').1
    exact key _ hx.symm _ (congrArg (fun s : Equiv.Perm (Fin 4) => s μ) hσ.symm) h'
  -- the functions
  obtain ⟨A₁, hA₁, hAA₁, hB₁, hBA⟩ := D.field_corr hYZ hDY 𝒞.g_pos.le hA (hgc ▸ hA'') fun μ y y' h1 h2 h3 =>
    (congrArg (fun s : Equiv.Perm (Fin 4) => A'' (s μ) y') hσ).trans <| hAA μ y y' h1 h2 ((hD _ (hYZ (Set.mem_of_eq_of_mem (levelPoint_ups 𝒢.S hj.le y) h1))).symm.trans h3)
  have hx0 : 0 ≤ 𝒞.g * ‖A₁‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
  have hB₂ : 𝒢'.IsField 𝒞'.g εf (D.W.transportNL A₁) := hgc ▸ hB₁
  have hεf : 𝒞.g * ‖A₁‖ ≤ 3 * εf := by linarith only [hx0, hA₁.small]
  have hεf3 : εf ≤ 3 * εf := by linarith only [hx0, hA₁.small]
  have e1 := (HR (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hcQ.trans (min_le_right _ _)) le_rfl
    (ham.trans (min_le_right _ _))) hcrl 𝒞 hE₀ η hη hη2 hη4 A₁ hA₁.lieC (hF _ hx0 hεf).1 hmc hRS hmn Y Z hZ hY q c hc (hcU.symm ▸ hargs)
    (fun _ => 1) (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))).1
  have e2 := (HR (H'.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hcQ.trans (min_le_right _ _)) le_rfl
    (ham.trans (min_le_right _ _))) hcrl 𝒞' hE₀ η hη hη2 hη4 (D.W.transportNL A₁) hB₂.lieC (hF _ (mul_nonneg 𝒞'.g_pos.le (norm_nonneg _)) (hB₂.small.le.trans hεf3)).1 hmc' hRS' hmn'
    Y' Z' hZ' hY' _ c' hc' (hcU'.symm ▸ hA') (fun _ => 1) (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))).1
  rw [gaugePair_one, adField_one] at e1
  rw [gaugePair_one] at e2
  have e2 := (congrArg (Potential.V _) (adField_one G hG R₀ P₀ (𝒢 := 𝒢') (D.W.transportNL A₁))).symm.trans e2
  have e3 := HG H H' (hcQ.trans (min_le_left _ _)) (ham.trans (min_le_left _ _)) ham0 hcd1 hc₁₁ hmwY 𝒞 𝒞' hE₀ hgc hβc hBr η
    hη hη1 hη3 Cbc _ (3 * εf) (fun x h1 h2 => (hF x h1 h2).2) hmc hRS hmn hmc' hRS' hmn' D hZ hZ' hY hY' hDY τ hD hσ hT q (hσR.imp_left hσ.trans) c hc (hcU.symm ▸ hargs)
    (by rw [hcU, hcA, ← hqe]; exact hA') A₁
    hA₁.lieC (mul_le_mul_of_nonneg_left hA₁.small.le (by norm_num))
  have e4 := hloc A A₁ hA hA₁ hAA₁
  have e5 := hloc' _ _ _ _ _ hr' hA' _ A'' hB₂ hA'' hBA
  rw [← hqe] at e3
  exact (((e5.symm.trans e2).trans e3).trans e1.symm).trans e4.symm

end RetainedUnit
end CoreLean
