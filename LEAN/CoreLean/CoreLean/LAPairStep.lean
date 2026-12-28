module

public import CoreLean.LAKCube20
public import CoreLean.LABgPot
public import CoreLean.LAPairGaugeZ
public import CoreLean.LAPairPot
public import CoreLean.LAPairNums
public import CoreLean.LABgDefs
public import CoreLean.LABgNumbers

@[expose] public section

/-! # The potential of a pair of the step at every representative

BALABAN_CORE.tex, `prop:localised-action`(ii): the potential `pairPot` of `Y` at a pair `r` is formed with one choice of a
set `Z`, a representative, and a gauge transformation. Here it is read at every other one: if `r` is the restriction to
`Y` of the transform `q^w` of a pair `q` with a representative on `Z`, then the potential at `r` and `Ad_wA` is
`𝐕(Y; q, A)`, and its rest is `𝐕(Y; q, A) − 𝐕_g(Y; q₁, A)`. With `w = 1` this is the independence of the choices, and the
invariance `eq:localised-action-invariance` is the statement for `q^w` and for `q`.
* `PairStep` : the numbers of the pairs of a step.
* `pairPot_rep`. -/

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

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

/-- **The numbers of the pairs of a step** (`prop:localised-action`(ii)): the objects `O` with the constants of the walks
`≤ c_Q`, the block sizes, `γ ≤ c_rl e^{-128κ₁}` with `κ₁ = 2^{10}κ`, the constant `c'_Γ`, the gauges `gp` of the cubes at
the radii of the layer pairs, and the radii `α'₀`, `α'₁` of the representatives, for old terms with the radii `α₀`, `α₁`. -/
structure PairStep {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1))
    (m₁ R₁ : ℕ) (CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ) : Prop where
  ϱ_le : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb
  M_ge : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM
  βd_le : 𝒢.Q.βd ≤ 𝒢.Q.P.βb
  βF : F.β = 𝒢.Q.βd
  ccube_le : F.ccube ≤ cQ
  Mw_eq : 𝒢.Q.layer.Mw = (𝒢.S.L : ℝ) ^ mw
  RW_eq : 𝒢.Q.layer.RW = F.RW
  ϱs_le : LAc.ϱs G hG hGc hconn R₀ hR₀ P₀ hP₀ ≤ (𝒢.S.L : ℝ) ^ mw
  /-- The walks of the domain `Ω_D` stay in the support `W` of the setting. -/
  support : WalkFamilies.IsWalkSupport 𝒢.S n mw F.RW ΩD 𝒢.Wp
  RWM : (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM
  κ_ge : 2 ≤ κ
  γ_pos : 0 < γ
  γ_le : γ ≤ crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))
  cΓ_pos : 0 < cΓ
  cΓ_le : cΓ ≤ F.cE
  c₁₂_pos : 0 < c₁₂
  C₁₉_nonneg : 0 ≤ C₁₉
  C₁₇_nonneg : 0 ≤ C₁₇
  sizes : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀
  radii : StepRadii G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM 𝒢.S 𝒢.Q mw F.RW C₁₇ c₁₁ cdp (R₀.L * am) γ cΓ αp₀ αp₁
  six : 6 * αp₀ ≤ 𝒢.S.L * α₀
  two : 2 * αp₁ ≤ 𝒢.S.L * α₁
  α₀_pos : 0 < α₀
  α₁_pos : 0 < α₁
  min_eq : min α₀ α₁ = mm
  mm_le : mm ≤ am
  gp_w : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}) q U A', (gp m k).w q U A' = (O.cc m k).w q U
  gp_of : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}), IsCubeGaugeOf 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 C₁₇ (gp m k)

/-- **The potential of `Y` at every representative** (see the module documentation). -/
theorem pairPot_rep :
    ∃ cQ Kf cmf am c₁₅ Cbc Cb : ℝ, 0 < cQ ∧ 1 ≤ Kf ∧ 0 < cmf ∧ 0 < am ∧ 0 < c₁₅ ∧ 0 ≤ Cbc ∧ 0 ≤ Cb ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ crl cΓ c₁₁ cdp α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      crl ≤ crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
    ∀ (A : 𝒢.Fld), (∀ μ x, A μ x ∈ G.lieC) →
      StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η
        (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) (𝒞.g * ‖A‖) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y Z : Set 𝒢.Tr), 𝒢.ZCond Z →
      𝒢.YIn Y Z → ∀ (q : PairOn (N := N) 𝒢.S Z)
      (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) q αp₀ αp₁),
      LieCQuad G (formValue 𝒢.S Z c.A'X, c.K, c.ψ, (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p).p) → 𝒞.args Y Z q c.Ux →
    ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
      -- the terms are invariant, or the transformation is trivial, or the pair is real
      ((∀ j, (𝒞.T j).IsInvariant) ∨ (∀ x, w x = 1) ∨ (∀ b, q.1 b ∈ G.carrier) ∧ ∀ b, q.2 b ∈ G.lie) →
      (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y
        (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q))).V (𝒢.adField w A) =
        O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) q αp₀ αp₁ A ∧
      (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y
        (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q))).V'' (𝒢.adField w A) =
        O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) q αp₀ αp₁ A -
          O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p) A := by
  obtain ⟨c₀f, Kf, cmf, a₆, c₁₅, crc, Cbc, hc₀f, hcmf, hKf, ha₆, hc₁₅, hcrc, hCbc, HG⟩ :=
    VspaceDef_gaugeZ G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM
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
  refine ⟨cQ, Kf, cmf, am, c₁₅, Cbc, Cb, hcQ, hKf, hcmf, ham, hc₁₅, hCbc, hCb, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ crl cΓ c₁₁
    cdp α₀ α₁ H hcrl ρ E₀ 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y Z hZ hY q c hvl harg w hw hinv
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
  -- the cells of `Y`
  have hU : centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y) = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hZO : Z ⊆ 𝒢.S.Ω (n + 1) := hZ.2.2.sub
  have hYZ : Y ⊆ Z := Set.subset_union_left.trans hY.2
  have hYO : centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y) ⊆ 𝒢.S.Ω (n + 1) := hU.le.trans (hYZ.trans hZO)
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
  have h6r : 6 * αp₀ ≤ 𝒢.S.L * min α₀ am := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.six (hSLr ▸ hr.le₀)
  have h2r : 2 * αp₁ ≤ 𝒢.S.L * min α₁ am := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.two (hSLr ▸ hr.le₁)
  -- the data chosen in the definition of the potential
  have hne : Nonempty (PairData hG 𝒢.S n 𝒢.Q hj hmc hRS mw hmw' hC (fun Z => 𝒢.ZCond Z ∧ 𝒢.YIn Y Z) (𝒞.args Y) (cellsOf 𝒢.S n hmn Y) Y
      (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q)) αp₀ αp₁) := ⟨⟨Z, ⟨hZ, hY⟩, q, w, hw, rfl, c, hvl, harg⟩⟩
  obtain ⟨D, hD⟩ : ∃ D, D = PairData.pick hne := ⟨_, rfl⟩
  have hYZ' : Y ⊆ D.Z := Set.subset_union_left.trans D.hZ.2.2
  have hrel := restrictPairTo_rel hYZ hYZ' D.hq.symm
  have hrel' : ∀ Y', Y' = Y → restrictPairTo 𝒢.S Z Y' (gaugePair 𝒢.S (fun x => (D.u x)⁻¹ * w x) q) =
      restrictPairTo 𝒢.S D.Z Y' D.q := by rintro _ rfl; exact hrel
  have hDu : ∀ x, (D.u x)⁻¹ * w x ∈ G.carrier := fun x => G.carrier.mul_mem (G.carrier.inv_mem (D.hu x)) (hw x)
  -- for a trivial transformation the data are chosen with a trivial one
  have hinv' : (∀ j, (((𝒞.cutT hE₀ j).mono (min_le_left _ am) (min_le_left _ am))).IsInvariant) ∨ (∀ x, (D.u x)⁻¹ * w x = 1) ∨
      (∀ b, q.1 b ∈ G.carrier) ∧ ∀ b, q.2 b ∈ G.lie := by
    refine hinv.imp (fun h j => ((h j).cut hE₀ _).mono (min_le_left _ _) (min_le_left _ _)) fun h => h.imp (fun h x => ?_) id
    rw [hD, PairData.pick_u hne ⟨Z, ⟨hZ, hY⟩, q, w, hw, rfl, c, hvl, harg⟩ h x, h x, _root_.inv_one, one_mul]
  have hAd : 𝒢.adField (fun x => (D.u x)⁻¹) (𝒢.adField w A) = 𝒢.adField (fun x => (D.u x)⁻¹ * w x) A :=
    funext fun μ => funext fun x => (Ad_mul _ _ _).symm
  -- the representative of `q` is admissible on the sites of `Y`
  have hsz0 : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hpz : ellT 𝒢.S.L 𝒢.S.mT = ((2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) : ℕ) : ℝ) * 𝒢.side :=
    ellT_eq_gridSide 𝒢.S hmn
  have hMz : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
  have haz : SequenceAverages.a0 𝒢.S ≤ 𝒢.side :=
    (a0_le_half_gridSide 𝒢.S hsz.mM1 n).trans (half_le_self hsz0.le)
  have hYcu : IsCubeUnion 𝒢.S 𝒢.side (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) := by
    rw [hU]; exact hY.1.isCubeUnion
  have hYt : tilde 𝒢.S 𝒢.side (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) ⊆ Z := by rw [hU]; exact hY.2
  have hYt' : tilde 𝒢.S 𝒢.side (centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) ⊆ D.Z := by rw [hU]; exact D.hZ.2.2
  have hZm := sites_sub_Zminus 𝒢.S hsz0 hMz hpz haz hYcu hYt
  have hadm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p) :=
    admissible_QXT_of_QGamXT G H.cΓ_le F.cE_le fun q₀ r h1 h2 h3 =>
      (space_admissible_T G hG 𝒢.S n hL28 hj hΩ2 mw F.RW hmw' H.RWM hC O.hM O.hR O.hD F.ccube F.cE cΓ cΓ γ F.β 𝒢.Q.βd F.RX
        H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos H.βF.le 𝒢.Q.βd_lt_one Z hZO
        hZ.2.1.isCubeUnion αp₀ αp₁ αp₀ 𝒢.Q.Br hr.pos₀ hr.pos₁ hr.pos₀ 𝒢.Q.one_le_Br hr.a1 hr.a2 q c.Ux c.A'X c.K c.ψ c.p
        c.rep.rep c.rep.real_mem c.boxesG c.rep.form_mem c.rep.form_sup c.rep.form_grad c.div c.skew).1 q₀ r h1 h2
        (h3.trans hZm)
  have hQ1 := repQuad_eq_move 𝒢.S n mw hmw' hC q c.Ux c.A'X c.rep.rep c.K c.ψ c.p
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
  have key := HG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD _ _ _ _ _ _ a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev hsz.threeL
    (by omega) (fun c hc => (O.σ_c c).1 hc) hκp H.c₁₂_pos.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y) _ _ A _ rfl
    (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset)
    𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS hΩ2 (by omega) hsz.mM1 𝒢.OD
    (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ H.C₁₇_nonneg hr.h16 O.cc gp H.gp_w
    (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2) _ _ hα₀m hα₁m
    ((min_le_right _ _).trans ham1) ((min_le_right _ _).trans ham1)
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
    (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF H.C₁₉_nonneg (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
    (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
    (fun hn1 x hx => by
      have h := le_sc_walk 𝒢.S n mw hmw' hC le_rfl (𝒢.S.Ω_anti (Nat.le_succ n) (hYO hx))
      exact ⟨h, hn1.trans h⟩)
    hsz.RM2 hsz.RMT (fun b hb => (O.σ_b b).1 hb) (by rw [hgN, hc1T, hSh]; exact hF.ηB) hsz.RT2 hsz.RTw hsz.L3w
    (H.ccube_le.trans hcQ4) (by rw [hgN, hSh]; exact hF.s1) (by rw [hgN, hSh]; exact hF.s2) (by rw [hgN, hSh]; exact hF.d1)
    (by rw [hgN, hSh]; exact hF.d2) hmc (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hYO H.Mw_eq H.RW_eq H.ϱs_le
    cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁ hr.sm hr.h6 Z
    (hU.le.trans hYZ) q c D.Z (hU.le.trans hYZ') D.q D.c hr.z1 hr.z2 hr.z3 hr.Jγ rfl rfl rfl rfl hAl hr.smG
    (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _)
    (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3
    (fun i hi hiK => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hiK
      simp [consK3top] at hi)
    hsz0 hMz hpz haz hYcu hYt hYt' hr.smT H.RWM hZO hZ.2.1.isCubeUnion D.hZ.1.2.2.sub D.hZ.1.2.1.isCubeUnion hr.a1 hr.a2
    hr.smTg (fun x => (D.u x)⁻¹ * w x) hDu (hrel' _ hU) hvl hsz.w22 (fun q => qXT_zero_sub (H.ccube_le.trans hcQ1) q)
    (qXT_localDomains hG hcE1 F.cE_le hFc F.RX γ F.β)
    (qGamXT_localDomains hG hFc (H.cΓ_le.trans hcE1) F.RX F.RW n γ F.β
      (qGam_localDomains hG (H.cΓ_le.trans hcE1) F.RX (qY_localDomains hG hcE1 F.cE_le F.RX)))
    (fun Yc => O.pf Yc) hκp (by omega) hsz.r14 hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκr rfl H.c₁₂_pos
    (a₄ := 1) (B_H := 0) one_pos le_rfl (by rw [hrs]; exact H.γ_le.trans hcrl') 𝒞.g_pos
    (by rw [hrs, hgA]; exact hF.lt.trans_le hcrl') _ (fun τ => Set.Finite.mem_toFinset _) (Finset.Subset.refl _) hrF0
    (by rw [hc1T]; exact hF.ηb) (by have := hsz.N4; omega) hsz.L2M ((min_le_right _ _).trans ham2)
    ((min_le_right _ _).trans ham2) (by have := (min_le_right α₁ am).trans ham3; linarith only [this])
    (ηh := c₁₅ * mm / 3) (by linarith only [hη6, hη]) (by rw [hmin]) (by linarith only [hη6]) h6r h2r
    hinv' (fun j X z hτ hX => harg j X z hτ (hX.trans hU.le))
    (fun q => qXT_zero_sub (H.ccube_le.trans hcQ2) q) (by rw [hgA, hSh]; exact hF.C1) (by rw [hgA, hSh]; exact hF.C2)
    (fun i _ hi => (mul_le_mul_of_nonneg_left (hrow _ _ _ hQ1 hadm _ _ hi (GridMaps.finT_liftF_sub.trans Finset.sdiff_subset))
      hE2).trans hF.b2)
    (fun i _ hi c₂ => (layerNorm_ge _ _ c₂).trans (hrow _ _ _ hQ1 hadm _ _ hi (GridMaps.finT_liftF_sub.trans Finset.sdiff_subset)))
  have hpp : pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y
      (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q)) =
      (pairPotAt O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) D.q D.c).rotate
        (fun x => (D.u x)⁻¹) := by
    rw [hD]; exact dite_eq_left hne
  rw [hpp]
  exact ⟨(congrArg (pairPotAt O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) D.q D.c).V
      hAd).trans key.1,
    (congrArg (pairPotAt O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) D.q D.c).V''
      hAd).trans (congrArg₂ (· - ·) key.1 key.2)⟩

end RetainedUnit
end CoreLean

end
