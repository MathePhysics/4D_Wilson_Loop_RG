module

public import CoreLean.LAVIs
public import CoreLean.LAStepRep
public import CoreLean.LALayerCrit
public import CoreLean.LAVIt
public import CoreLean.LAClaimAux

@[expose] public section

/-! # The invariance of the potentials of the pairs in the layers of the step

BALABAN_CORE.tex, `prop:localised-action`(vi), with `eq:localised-action-invariance`: the potential `layerPot` of `Y` at the
pair transformed by a gauge transformation `w` and at `Ad_wA` is the one at the pair and at `A`. It reads the pair on `Y`
in the support of the step only, so the same holds for each pair which agrees there with the transformed pair
(`AgreeOnSupport`); with `w = 1` this is the locality of the potential.
* `layer_gauge`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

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

/-- **The invariance of the potentials of the pairs in the layers of the step** (see the module documentation). -/
theorem layer_gauge {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ cQ Kf cmf am c₁₅ Cbc Cb cs' : ℝ, 0 < cQ ∧ 1 ≤ Kf ∧ 0 < cmf ∧ 0 < am ∧ 0 < c₁₅ ∧ 0 ≤ Cbc ∧ 0 ≤ Cb ∧ 0 < cs' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {CS δ₀ crl cΓ c₁₁ cdp α₀ α₁ cs c : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c),
      mm ≤ 1 → cs ≤ cs' → crl ≤ crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
    ∀ (A : 𝒢.Fld), (∀ μ x, A μ x ∈ G.lieC) →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η
        (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) (𝒞.g * ‖A‖) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) {Y : Set 𝒢.Tr}, IsLocDomain 𝒢.S n Y →
    ∀ (r₁ : PairOn (N := N) 𝒢.S Y),
      (∃ d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) (restrictPairTo 𝒢.S Y Yc r₁), 𝒞.largs Y r₁ d.U) →
      (∀ b, r₁.2 b ∈ G.lieC) →
    ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
      -- the transformed pair has a datum
      Nonempty (LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
        (restrictPairTo 𝒢.S Y Yc (gaugePair 𝒢.S w r₁))) ∧
      -- the terms are invariant, or the pair is real in the support, or the transformation is trivial
      ((∀ j, (𝒞.T j).IsInvariant) ∨ RealOnSupport G 𝒢.S 𝒢.Wp Y r₁ ∨ (∀ x, w x = 1) →
        ∀ r₂ : PairOn (N := N) 𝒢.S Y, Nonempty (LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
          (restrictPairTo 𝒢.S Y Yc r₂)) → AgreeOnSupport 𝒢.S 𝒢.Wp Y (gaugePair 𝒢.S w r₁) r₂ →
      (layerPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (𝒞.largs Y r₂) Y r₂).V (𝒢.adField w A) =
        (layerPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (𝒞.largs Y r₁) Y r₁).V A) := by
  obtain ⟨c₀f, Kf, cmf, a₆, c₁₅, crc, Cbc, hc₀f, hcmf, hKf, ha₆, hc₁₅, hcrc, hCbc, HG⟩ :=
    VlayerDef_invariant G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM
  obtain ⟨csm, hcsm0, HT⟩ := layer_terms G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hSize hBox
  obtain ⟨cdlg', hcdlg', HLC⟩ := layerChoice_gauge G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cq, Cb, hcq, hCb, HD⟩ := rows_quad_data G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨-, ha, -, hcr, -, hcd, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at ha
  change 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcr
  change 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcd
  -- one bound of the constants of the walks, and one of the radii of the old terms
  obtain ⟨cQ, hcQ, hcQ1, hcQ2, hcQ3, hcQ4, hcQ5⟩ : ∃ cQ : ℝ, 0 < cQ ∧ cQ ≤ c₀f ∧ cQ ≤ crc ∧ cQ ≤ cq ∧
      cQ ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cQ ≤ 1 / 256 :=
    ⟨min (min c₀f crc) (min cq (min (min _ _) (1 / 256))),
      lt_min (lt_min hc₀f hcrc) (lt_min hcq (lt_min (lt_min hcr hcd) (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨am, ham, ham1, ham2, ham3⟩ : ∃ am : ℝ, 0 < am ∧
      am ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM ∧
      am ≤ a₆ ∧ am ≤ 1 / 44 :=
    ⟨min _ (min a₆ (1 / 44)), lt_min ha (lt_min ha₆ (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨cQ, Kf, cmf, am, c₁₅, Cbc, Cb, min csm (cdlg' / 2), hcQ, hKf, hcmf, ham, hc₁₅, hCbc, hCb,
    lt_min hcsm0 (by positivity), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp CS δ₀ crl cΓ c₁₁
    cdp α₀ α₁ cs c H Wl hmm1 hcsm hcrl ρ E₀ 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y hY r₁ hne hr₁ w hw
  -- the sequence
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hsz := H.sizes
  have hr := H.radii
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hκ1 : (1 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
  have hκr : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ := H.κ_ge.trans (le_mul_of_one_le_left (by linarith only [H.κ_ge]) hκ1)
  have hκp : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by linarith only [hκr]
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hFc : F.ccube ≤ 1 / 256 := H.ccube_le.trans hcQ5
  have hcE1 : F.cE ≤ 1 / 256 := F.cE_le.trans hFc
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hle := carrier_le_complexified G hGc hconn
  obtain ⟨d, hda⟩ := hne
  have hPA := PairArgs.cells (S := 𝒢.S) hU.le hda
  have hadm := layer_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H Wl hFc hmc hRS hmn hY d
  -- the size of the field
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ = 𝒞.g * ‖A‖ := by rw [norm_smul, hgn]
  have hgN : gFormNorm 𝒢.S n 𝒞.g A = 𝒞.g * ‖A‖ := hgA
  have hx0 : 0 ≤ 𝒞.g * ‖A‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
  obtain ⟨x, hx⟩ : ∃ x, x = 𝒞.g * ‖A‖ := ⟨_, rfl⟩
  rw [← hx] at hF hgA hgN hx0
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hrs : rStarRL Kf cmf hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Kf cmf hG rM 𝒢.L_eq]
  have hcrl' := mul_le_mul_of_nonneg_right hcrl (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  -- the old terms
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham
  have hmin : min (min α₀ am) (min α₁ am) = mm := by
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [hmin]; exact h
  have hmm : 0 < mm := hmin ▸ lt_min hα₀m hα₁m
  obtain ⟨-, -, -, -, hTX, -⟩ := HT H Wl (hcsm.trans (min_le_left _ _)) hmm hmm1 hFc hmc hRS hmn hY r₁ hr₁ d (min α₀ am)
    (min α₁ am) (hmin ▸ min_le_left _ _) (hmin ▸ min_le_right _ _)
  have hQ1 := repQuad_eq_move 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc r₁) (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) d.U)
    (fun b => d.A' b.val.1 b.val.2) d.hq1 d.K d.ψ d.p
  -- the rows at the representative
  have hrow : ∀ (Φ : Quad (TT) N) U v, Φ = Quad.move (S := TT) U v →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
        ((TT).ef ⁻¹' centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) Φ →
      ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)), C ⊆ cellsOf 𝒢.S n hmn Y → σ ⊆ cellsOf 𝒢.S n hmn Y →
        retainedTripleSetLayerNorm (S := TT) (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC C) ↑σ) (fun _ => 1)
          (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC C) ↑σ)
            (rowsQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g Φ A)) ≤ rowF hG (hS R₀) rM Cb x := by
    rintro _ U v rfl had C σ hCY hσY
    have h := (HD 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) _
      (fun q => qXT_zero_sub (H.ccube_le.trans hcQ3) q) U v (had.mono (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hCY hσY))
      O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc) hG 𝒞.g).1 A (by rw [hgA, hSh]; exact hF.b1)
    rw [hgA] at h
    exact h.trans (le_of_eq (congrArg (fun a => rowF hG a rM Cb x) hSh))
  have hrF0 : 0 ≤ rowF hG (hS R₀) rM Cb x := by
    unfold rowF
    have := (Lr_pos (hS R₀)).le
    have : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
    positivity
  have hE2 : (0 : ℝ) ≤ 16 * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) := by positivity
  have hcg' : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (c + c) ≤ cdlg' := by
    have h1 := Wl.sm.trans (mul_le_mul_of_nonneg_right (hcsm.trans (min_le_right _ _)) hmm.le)
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ cdlg' / 2) hmm1
    linarith only [h1, h2]
  -- the datum of the transformed pair (`layerChoice_gauge`)
  obtain ⟨d', hd'⟩ : ∃ d' : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
      (restrictPairTo 𝒢.S Y Yc (gaugePair 𝒢.S w r₁)), d'.U = d.U.gauge w := by
    rw [restrictPairTo_gaugePair (S := 𝒢.S) hU.le r₁ w]
    obtain ⟨d', -, h, -⟩ := HLC 𝒢.S n mw hmw' hC 𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le hj hΩ2 hRS hmc H.M_ge hmn (cellsOf 𝒢.S n hmn Y) 𝒢.nearP
      (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) c hcg' (restrictPairTo 𝒢.S Y Yc r₁) d w hw
    exact ⟨d', h⟩
  refine ⟨⟨d'⟩, fun hinv r₂ ⟨d₂⟩ hag => ?_⟩
  -- at a real pair the restrictions of the transform are representatives of the spaces (`layer_terms` at the transformed datum)
  have hreal : RealOnSupport G 𝒢.S 𝒢.Wp Y r₁ → ∀ j X z, (OldTerm.triple j X z).Mem 𝒢.OD →
      hatCells 𝒢.S n mw hmw' hC hmn X ⊆ cellsOf 𝒢.S n hmn Y →
        RealTransform 𝒢.Q j X (min α₀ am) (min α₁ am) (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc r₁))
          (restrictRealTo 𝒢.S Yc X (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) d.U)) w := by
    intro hr j X z hτ hs
    -- the bonds of `X ⊂ Ω_j` are interior bonds of the support
    obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ : _ := (id hτ : (OldTerm.triple j X z).Mem 𝒢.OD)
    have hΩ : X ⊆ 𝒢.S.Ω j := hXΛ.trans (𝒢.OD.Λ_sub j hj1 hjn).2
    have hint : ∀ b : XBonds 𝒢.S X, IsInteriorBond 𝒢.S 𝒢.Wp b.val.1 b.val.2 := fun b =>
      (𝒢.nearP.collar (le_trans (by norm_num) hsz.M6)).interior hj1 (hΩ b.2.1) (hΩ b.2.2)
    have hr' := RealOnSupport.restrict (S := 𝒢.S) (hr.mono hU.le) (X := Yc) subset_rfl
    have hXY := (hTX j X z hτ hs).1
    have hle' : ∀ b, (gaugePair 𝒢.S w r₁).2 b ∈ G.lieC := fun b =>
      GaugeGroup.Ad_mem_lieC hG (hle (hw _)) ((formValue_on 𝒢.S r₁.2 b.2).symm ▸ hr₁ ⟨_, b.2⟩)
    obtain ⟨-, -, -, -, hTX', -⟩ := HT H Wl (hcsm.trans (min_le_left _ _)) hmm hmm1 hFc hmc hRS hmn hY (gaugePair 𝒢.S w r₁) hle' d'
      (min α₀ am) (min α₁ am) (hmin ▸ min_le_left _ _) (hmin ▸ min_le_right _ _)
    have h1 := (hTX' j X z hτ hs).2
    have hE : restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (gaugePair 𝒢.S w r₁)) =
        gaugePair 𝒢.S w (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc r₁)) :=
      (congrArg (restrictPairTo 𝒢.S Yc X) (restrictPairTo_gaugePair (S := 𝒢.S) hU.le r₁ w)).trans (restrictPairTo_gaugePair (S := 𝒢.S) hXY _ w)
    have hcast : ∀ {p p' : PairOn (N := N) 𝒢.S X} {U' A'}, p = p' → PairSpaceRep 𝒢.Q j X (min α₀ am / 2) (min α₁ am / 2) (min α₀ am / 2) p U' A' →
        PairSpaceRep 𝒢.Q j X (min α₀ am / 2) (min α₁ am / 2) (min α₀ am / 2) p' U' A' := fun e h => e ▸ h
    refine ⟨fun b => hr'.fst _ _ (hXY b.2.1) (hXY b.2.2) (hint b).1.1 (hint b).1.2, fun b => hr'.snd _ _ (hXY b.2.1) (hXY b.2.2) (hint b),
      _, _, hcast hE h1, fun μ x hx => ?_⟩
    have hx' : (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S Yc) := ⟨hXY hx.1, hXY hx.2⟩
    have e : ∀ V : Config N (SequenceAverages.N0 𝒢.S), supportedConfigValue 𝒢.S (fineSet 𝒢.S X)
        (restrictRealTo 𝒢.S Yc X (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) V)) μ x = V μ x := fun V =>
      (configValue_on 𝒢.S _ hx).trans (configValue_on 𝒢.S _ hx')
    rw [e d'.U, hd']
    show w x * d.U μ x * (w (x + unit _ μ))⁻¹ = w x * _ * (w (x + unit _ μ))⁻¹
    rw [e d.U]
  have key := HG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD _ _ _ _ _ _ a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev hsz.threeL
    (by omega) (fun c hc => (O.σ_c c).1 hc) hκp H.c₁₂_pos.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y) (W := 𝒢.Wp) _ _ A _ rfl
    (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset)
    𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS hΩ2 (by omega) hsz.mM1 𝒢.OD
    (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ H.C₁₇_nonneg hr.h16 O.cc gp H.gp_w
    (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2) _ _ hα₀m hα₁m
    ((min_le_right _ _).trans ham1) ((min_le_right _ _).trans ham1)
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
    (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF H.C₁₉_nonneg (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
    (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
    hsz.RM2 hsz.RMT (fun b hb => (O.σ_b b).1 hb) (by rw [hgN, hc1T, hSh]; exact hF.ηB) hsz.RT2 hsz.RTw hsz.L3w
    (H.ccube_le.trans hcQ4) (by rw [hgN, hSh]; exact hF.s1) (by rw [hgN, hSh]; exact hF.s2) (by rw [hgN, hSh]; exact hF.d1)
    (by rw [hgN, hSh]; exact hF.d2) hmc w hw H.support 𝒢.nearP (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) H.RWM H.Mw_eq H.RW_eq Wl.ϱs
    cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁
    (le_min (hr.sm.trans (min_le_left _ _)) Wl.dl) hr.h6 c Wl.le₀ Wl.le₁ (restrictPairTo 𝒢.S Y Yc r₁) d Wl.z1 Wl.z2 Wl.z3
    Wl.Jγ rfl rfl rfl rfl hAl hr.smG hr.smTg rfl
    (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _) (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3
    Wl.m1 Wl.lct Wl.c5 Wl.cG Wl.cγ (restrictPairTo 𝒢.S Y Yc r₂) d₂
    (restrictPairTo_gaugePair (S := 𝒢.S) hU.le r₁ w ▸ (hag.mono hU.le).restrict subset_rfl subset_rfl) hsz.w22 (fun q => qXT_zero_sub (H.ccube_le.trans hcQ1) q)
    (qXT_localDomains hG hcE1 F.cE_le hFc F.RX γ F.β)
    (fun _ => O.pf _) hκp (by omega) hsz.r14 hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκr rfl H.c₁₂_pos
    (a₄ := 1) (B_H := 0) one_pos le_rfl (by rw [hrs]; exact H.γ_le.trans hcrl') 𝒞.g_pos
    (by rw [hrs, hgA]; exact hF.lt.trans_le hcrl') _ (fun τ => Set.Finite.mem_toFinset _) (Finset.Subset.refl _)
    (d.lieCQuad hle) hrF0
    (by rw [hc1T]; exact hF.ηb) (by have := hsz.N4; omega) hsz.L2M ((min_le_right _ _).trans ham2)
    ((min_le_right _ _).trans ham2) (by have := (min_le_right α₁ am).trans ham3; linarith only [this])
    (ηh := c₁₅ * mm / 3) (by linarith only [hη6, hη]) (by rw [hmin]) (by linarith only [hη6])
    (hinv.imp (fun h j => ((h j).cut hE₀ _).mono (min_le_left _ _) (min_le_left _ _)) fun h => h.elim (fun h => Or.inr (hreal h)) Or.inl)
    (fun j X z hτ hs => ⟨(hTX j X z hτ hs).1, (hTX j X z hτ hs).2, hPA.hat hmn j X z hτ hs⟩)
    (fun q => qXT_zero_sub (H.ccube_le.trans hcQ2) q) (by rw [hgA, hSh]; exact hF.C1) (by rw [hgA, hSh]; exact hF.C2)
    (fun i _ hi => (mul_le_mul_of_nonneg_left (hrow _ _ _ hQ1 hadm _ _ hi (GridMaps.finT_liftF_sub.trans Finset.sdiff_subset))
      hE2).trans hF.b2)
    (fun i _ hi c₂ => (layerNorm_ge _ _ c₂).trans (hrow _ _ _ hQ1 hadm _ _ hi (GridMaps.finT_liftF_sub.trans Finset.sdiff_subset)))
  have e1 := layerPot_V O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (𝒞.largs Y r₂) Y r₂ (𝒢.adField w A)
  have e2 := layerPot_V O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (𝒞.largs Y r₁) Y r₁ A
  refine e1.trans (Eq.trans ?_ e2.symm)
  unfold StepObjs.LV layerValue
  refine Eq.trans ?_ (key.trans ?_)
  · clear key e1 e2
    refine congr ?_ ?_
    · with_unfolding_none rfl
    · funext μ y
      rfl
  · with_unfolding_none rfl

end RetainedUnit
end CoreLean

end
