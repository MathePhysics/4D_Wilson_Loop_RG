module

public import CoreLean.LAStepBundle
public import CoreLean.LALayerNums
public import CoreLean.LAPairCubes
public import CoreLean.LAStepSecond

@[expose] public section

/-! # The objects of the step in the proof of `prop:localised-action` exist

`StepPot` at every setting `𝒢` of the proposition whose numbers satisfy the conditions of the proposition. The gauges of
the cubes come from `exists_pairCube` at the radii of the pairs multiplied by `K_d = max{1, 1/C_dl}`, so that these radii
are at least the constant of the background; at the smaller radii they satisfy the same bounds with `C₁₇K_d`.
* `isCubeGaugeOf_mono_radii`, `BgCube.mono_C`.
* `exists_stepPot`. -/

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

variable {G hG} in
/-- **A gauge of a cube at smaller radii**, with the constant multiplied by the ratio of the radii. -/
theorem isCubeGaugeOf_mono_radii {S : SeqDom} {Q : PairSetting hG S} {m : ℕ} {hm : m + 1 ≤ S.k}
    {k : Fin 4 → Fin (StepCubes.stepQ S m)} {α₀ α₁ α₀' α₁' C Kd : ℝ}
    {g : CubeGauge Q m hm k α₀ α₁ (baseSite S m k)} (h : IsCubeGaugeOf Q m hm k C g) (h0 : α₀' ≤ α₀) (h1 : α₁' ≤ α₁)
    (hC : 0 ≤ C) (e0 : α₀ ≤ Kd * α₀') (e1 : α₁ ≤ Kd * α₁') : IsCubeGaugeOf Q m hm k (C * Kd) (g.mono h0 h1) := by
  obtain ⟨c, hc, hd, hb⟩ := h
  have hM : 0 ≤ C * (S.L : ℝ) ^ S.mM := mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)
  have hle : C * (S.L : ℝ) ^ S.mM * α₀ ≤ C * Kd * (S.L : ℝ) ^ S.mM * α₀' :=
    (mul_le_mul_of_nonneg_left e0 hM).trans_eq (by ring)
  have hle' : C * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ C * Kd * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) := by
    have h := mul_le_mul_of_nonneg_left (add_le_add e0 e1) hM
    linarith only [h]
  refine ⟨c, fun q U' A' => hc q U' A', fun q U' A' hr => ?_, fun q U' A' hr => ?_⟩
  · obtain ⟨wr, wc, hwr, hw⟩ := hd q U' A' (hr.mono h0 h1)
    exact ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1, (hw x hx).2.trans hle'⟩⟩
  · obtain ⟨p1, p2, p3, p4, p5⟩ := hb q U' A' (hr.mono h0 h1)
    exact ⟨p1.trans hle, p2.trans hle, p3.trans hle, p4.trans hle, p5⟩

variable {G hG} in
/-- **The bounds of the gauge at the background with a larger constant.** -/
theorem _root_.CoreLean.RetainedSmallField.BgCube.mono_C {S : SeqDom} {Q : PairSetting hG S}
    {U : Config N (SequenceAverages.N0 S)} {αb C C' : ℝ} {m : ℕ} {hm : m + 1 ≤ S.k} {k : Fin 4 → Fin (StepCubes.stepQ S m)}
    {c : CubeChart Q m hm k} {g : CubeGauge Q m hm k αb αb (baseSite S m k)} (h : BgCube Q U αb C m hm k c g)
    (hαb : 0 ≤ αb) (hC : C ≤ C') : BgCube Q U αb C' m hm k c g := by
  have hM : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := pow_nonneg (Nat.cast_nonneg _) _
  have hle : C * (S.L : ℝ) ^ S.mM * αb ≤ C' * (S.L : ℝ) ^ S.mM * αb :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hM) hαb
  refine ⟨h.gw, fun q U' A' hr => ?_, h.rep, h.h1.trans hle, h.h2.trans hle, h.h3.trans hle, h.land.trans hle, h.gauge,
    h.theta, h.lie⟩
  obtain ⟨wr, wc, hwr, hw⟩ := h.dec q U' A' hr
  exact ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1, (hw x hx).2.trans
    (mul_le_mul_of_nonneg_right hC (mul_nonneg hM (add_nonneg hαb hαb)))⟩⟩

/-- **The objects of the step exist** (see the module documentation). The gauges of the cubes for the pairs may be taken as any gauges with a property `Pg`
which does not mention the background, and the charts of the boxes are chosen from the pair setting alone: with these the potentials of the pairs do not
depend on the background. -/
theorem exists_stepPot (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hβb : β ≤ P₀.βb) (mB RB RW : ℕ) (hRW : 32 * R₀.L < RW)
    (cu : ℝ) (hcu : 0 < cu) (mlow : ℕ) :
    ∃ (F : WalkNums) (mw₀ : ℕ), F.RW = RW ∧ F.β = β ∧ F.e = F.m' + 2 ∧ mlow ≤ F.m' ∧ 32 * R₀.L ≤ F.RX ∧ F.RW ≠ F.RX ∧
      F.ccube ≤ cu ∧
    ∀ mw : ℕ, mw₀ ≤ mw → ∃ (B c₁₂ C₁₉ C₁₇ c₀ : ℝ) (R3 R5 : ℝ → ℝ), 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧ 0 ≤ C₁₇ ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ CS crl c₁₁ cdp am cs cα : ℝ, 0 < crl → crl ≤ c₀ → 0 < c₁₁ → 0 < cdp → 0 < am → 0 < cs → 0 < cα →
    ∃ (c₁ X : ℝ) (Pg : ∀ {S : SeqDom} (Q : PairSetting hG S) {n : ℕ} (hj : n < S.k) (a₀ a₁ : ℝ),
        (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
          CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 a₀ a₁ (baseSite S m k.1)) → Prop), 0 < c₁ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (γ cΓ c αp₀ αp₁ α₀ α₁ : ℝ),
      ν.βd = β → ν.RW = RW → ν.mw = mw → P₀.ϱ ≤ ν.layer.ϱb → 2 ≤ κ → X ≤ (R₀.L : ℝ) ^ mM →
      2 ^ (14 : ℕ) * (2 ^ (10 : ℕ) * κ + 1 / 2) ≤ F.δ * (R₀.L : ℝ) ^ mM →
      mm ≤ am → 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm →
      0 < γ → γ ≤ crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) → 0 < cΓ → cΓ ≤ 1 → cΓ ≤ F.cE →
      0 < cloc → (R₀.L : ℝ) ^ mM * cloc ≤ c₁ * min mm (min γ cΓ) → cloc ≤ αp₁ →
      0 < c → (R₀.L : ℝ) ^ mM * c ≤ c₁ * min mm (min γ cΓ) → c ≤ αp₀ → c ≤ αp₁ →
      6 * αp₀ ≤ R₀.L * α₀ → 2 * αp₁ ≤ R₀.L * α₁ → (R₀.L : ℝ) ^ mM * (𝒢.Q.Br * αp₀ + αp₁) ≤ c₁ * min γ cΓ →
      (∃ gp, Pg 𝒢.Q 𝒢.step.lt_k (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁) gp) ∧
      ∀ gp, Pg 𝒢.Q 𝒢.step.lt_k (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁) gp →
      ∃ D : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB
        ⟨F, mw, B, c₁₂, C₁₉, C₁₇, CS, cu, crl, c₁₁, cdp, am, cs, cα⟩ 𝒢 (R3 (2 ^ (10 : ℕ) * κ + 1 / 2))
        (R5 (2 ^ (10 : ℕ) * κ + 1 / 2)) γ cΓ c αp₀ αp₁ α₀ α₁,
        D.gp = gp ∧ D.O.cZ = fun τ hj => Classical.choice ⟨D.O.cZ τ hj⟩ := by
  obtain ⟨F, C₁₇o, mwo, f1, f2, f3, f4, f5, f6, -, HO⟩ := exists_stepObjs G hG hGc hconn hN R₀ hR₀ P₀ hP₀ hrM β hβ0 hβ1 hβb
    RW (32 * R₀.L) (by have := R₀.Lpos; omega) le_rfl hRW.le cu hcu mlow
  obtain ⟨mws, HS⟩ := exists_stepSizes R₀ hR₀ (θ := F.δ / 4) (by linarith only [F.δ_pos]) P₀.δ_pos
  obtain ⟨mwl, HL⟩ := exists_layerNums (G := G) hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨mwz, HZ⟩ := step_second_zero G hG hGc hconn R₀
  obtain ⟨c₁₁p, C₁₇p, cbg, hc₁₁p, hC₁₇p, hcbg, HP⟩ := exists_pairCube G hG hGc hconn hN R₀ (by omega) P₀ hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := id hP₀
  have hCdl : 0 < Cdl := (LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl).2.1
  obtain ⟨Kd, hKd⟩ : ∃ Kd : ℝ, Kd = max 1 (1 / Cdl) := ⟨_, rfl⟩
  have hKd1 : 1 ≤ Kd := hKd ▸ le_max_left _ _
  have hKdC : 1 ≤ Kd * Cdl := by
    have h := mul_le_mul_of_nonneg_right (hKd ▸ le_max_right 1 (1 / Cdl) : 1 / Cdl ≤ Kd) hCdl.le
    rwa [one_div, inv_mul_cancel₀ hCdl.ne'] at h
  refine ⟨F, max (max mwo mws) (max (max mwl mwz) ⌈LAc.ϱs G hG hGc hconn R₀ hR₀ P₀ hP₀⌉₊), f1, f3, f6, f5, f2 ▸ le_rfl,
    by rw [f1, f2]; exact hRW.ne', f4, fun mw hmw => ?_⟩
  obtain ⟨hmw, hmw'⟩ := max_le_iff.1 hmw
  obtain ⟨hmwo, hmws⟩ := max_le_iff.1 hmw
  obtain ⟨hmw', hmwϱ⟩ := max_le_iff.1 hmw'
  obtain ⟨hmwl, hmwz⟩ := max_le_iff.1 hmw'
  obtain ⟨M₀, B, γ₀, c₁₂, C₁₉, cαo, R3, R5, -, hγ₀, hc₁₂, hC₁₉, hcαo, hR35, HO⟩ := HO mw hmwo
  obtain ⟨Xz, cz, hcz, HZ⟩ := HZ mw hmwz
  refine ⟨B, c₁₂, C₁₉, C₁₇p * Kd, min 1 (min γ₀ c₁₂), R3, R5, hc₁₂, hC₁₉, by positivity,
    lt_min one_pos (lt_min hγ₀ hc₁₂), min_le_left _ _, hR35, fun CS crl c₁₁ cdp am cs cα hcrl hcrl₀ hc₁₁ hcdp ham hcs hcα => ?_⟩
  obtain ⟨Xs, -, HS⟩ := HS mB RB CS mw hmws
  obtain ⟨cl, hcl, HL⟩ := HL cs hcs
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨cr, hcr, HR⟩ := exists_stepRadii G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (C₁₇ := C₁₇p * Kd) (by positivity)
    hc₁₁ hcdp (mul_pos hL0 ham)
  -- the bound of the sizes: all the conditions read `X c₁ ≤ t`
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  have hCd0 : 0 < P₀.C_d' := P₀.C_d'_pos
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨c₁, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hc₁⟩ :=
    ((ev 1 cαo hcαo).and ((ev 1 cz hcz).and ((ev 1 cl hcl).and ((ev 1 cr hcr).and ((ev 1 cα hcα).and
      ((ev 1 P₀.aV0 haV0).and ((ev 2 cbg hcbg).and ((ev ((R₀.L : ℝ) ^ 2) cbg hcbg).and
      ((ev ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * 2)) cbg hcbg).and ((ev (P₀.C_d' * 2) P₀.aV1' P₀.aV1'_pos).and
      ((ev 2 P₀.aV1 haV1).and ((ev (C₁₇p * 2) (1 / 2) one_half_pos).and ((ev (Kd * (3 * Cdl)) c₁₁p hc₁₁p).and
      ((ev (C₁₇p * (Kd * (3 * Cdl))) (1 / 2) one_half_pos).and self_mem_nhdsWithin)))))))))))))).exists
  have hc₁ : 0 < c₁ := hc₁
  refine ⟨c₁, max M₀ (max Xs Xz), fun {S} Q {n} hj a₀ a₁ gp => ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
    ∃ (c : CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
      (g : CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (Kd * a₀) (Kd * a₁) (baseSite S m k.1)) (g0 : a₀ ≤ Kd * a₀) (g1 : a₁ ≤ Kd * a₁),
      gp m k = g.mono g0 g1 ∧ IsPairCube Q cbg C₁₇p m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 c g, hc₁, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 γ cΓ c αp₀ αp₁ α₀ α₁ n1 n2 n3 n4 hκ hX hδM hmm hα₀ hα₁ hmin hγ hγle hcΓ hcΓ1
    hcΓE hcl0 hMcl hclp hc0 hMc hcp₀ hcp₁ hsix htwo hMα
  obtain ⟨hX0, hX⟩ := max_le_iff.1 hX
  obtain ⟨hXs, hXz⟩ := max_le_iff.1 hX
  obtain ⟨e_P, e_β, e_layer, e_block, e_mc, -⟩ := 𝒢.numbers
  obtain ⟨e_m₁, e_R₁, -, e_aV0, e_aV1, e_B₃, -, e_Cd', -, e_aV1', -, -, -, -, e_ϱ, e_βb⟩ := id e_P
  have hSL := 𝒢.L_eq
  have hLr : (𝒢.S.L : ℝ) = R₀.L := by rw [hSL]
  have hLM : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := 𝒢.pow_eq
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  have hRS : 27 ≤ 𝒢.S.R := 𝒢.step.sep
  have hLp := 𝒢.S.Lpos
  -- the sizes, from `eq:block-size`
  obtain ⟨b1, b2, -, -⟩ := 𝒢.Q.block.blockSize_condition 𝒢.Q.isBlock
  have hMwE : 𝒢.Q.block.Mw = (𝒢.S.L : ℝ) ^ mw := by
    rw [← 𝒢.Q.block_L, e_block, ν.block_Mw, n3]
  have hRWE : 𝒢.Q.block.RW = RW := by rw [e_block, ν.block_RW, n2]
  have hRWM : (20 + 2 * RW) * 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    have h := (mul_le_mul_of_nonneg_right (le_max_left _ 𝒢.Q.block.R₁)
      (hMwE.symm ▸ pow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ 𝒢.Q.block.Mw)).trans b1
    rw [hRWE, 𝒢.Q.block_L, hMwE] at h
    exact_mod_cast h
  have hMcM : 𝒢.S.L ^ 2 * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    rw [𝒢.Q.block_L, 𝒢.Q.block_Mc] at b2
    exact_mod_cast b2
  have hL28 : 28 ≤ 𝒢.S.L := hSL.symm ▸ hR₀
  have hMQ : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    refine (Nat.mul_le_mul_right _ ?_).trans hMcM
    rw [pow_two]
    exact (show 2 * (27 + 𝒢.S.L) ≤ 28 * 𝒢.S.L by omega).trans (Nat.mul_le_mul_right _ hL28)
  have hmc : 𝒢.Q.mc ≤ 𝒢.S.mM := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1
    ((Nat.le_mul_of_pos_left _ (pow_pos hLp 2)).trans hMcM)
  have hwM : 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM := (Nat.le_mul_of_pos_left _ (by positivity)).trans hRWM
  have hmw' : mw ≤ (oldSeq 𝒢.S n).mM := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hwM
  have hC : RetainedBaseCells (oldSeq 𝒢.S n) mw := retained_base_cells (S := oldSeq 𝒢.S n) hmw'
  have hRM2 : 2 * 𝒢.S.L ≤ 𝒢.S.R * 𝒢.S.L ^ 𝒢.S.mM := by
    have h1 : 2 * 𝒢.S.L ≤ 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc :=
      (by omega : 2 * 𝒢.S.L ≤ 2 * (27 + 𝒢.S.L)).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
    exact (h1.trans hMQ).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsz : (2 * RW + 20) * (𝒢.S.L : ℝ) * (𝒢.S.L : ℝ) ^ mw ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
    have h : ((20 + 2 * RW) * 𝒢.S.L * 𝒢.S.L ^ mw : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by exact_mod_cast hRWM
    linarith only [h]
  have hm1M : (𝒢.S.L : ℝ) ^ 𝒢.Q.P.m₁ ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM :=
    pow_le_pow_right₀ (by exact_mod_cast hLp) (𝒢.Q.m₁_le.trans hmc)
  have hLw : (𝒢.S.L : ℝ) * (𝒢.S.L : ℝ) ^ mw ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
    have h : 𝒢.S.L * 𝒢.S.L ^ mw ≤ 𝒢.S.L ^ 𝒢.S.mM :=
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hRWM
    exact_mod_cast h
  -- the numbers
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ (by exact_mod_cast R₀.Lpos)
  have hγ1 : γ ≤ min 1 (min γ₀ c₁₂) :=
    (hγle.trans (mul_le_of_le_one_right hcrl.le (Real.exp_le_one_iff.2 (by linarith only [hκ])))).trans hcrl₀
  obtain ⟨hγ1, hγ2⟩ := le_min_iff.1 hγ1
  have hmm0 : 0 < mm := hmin ▸ lt_min hα₀ hα₁
  have hmin3 : min mm (min γ cΓ) ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have hzc : (R₀.L : ℝ) ^ mM * cloc ≤ c₁ := hMcl.trans (mul_le_of_le_one_right hc₁.le (hmin3.trans hγ1))
  have hcz : cloc ≤ (R₀.L : ℝ) ^ mM * cloc := le_mul_of_one_le_left hcl0.le hM1
  have hcc : cloc ≤ c₁ := hcz.trans hzc
  have key : ∀ {X t : ℝ}, 0 ≤ X → X * c₁ ≤ t → X * cloc ≤ t := fun hX h => (mul_le_mul_of_nonneg_left hcc hX).trans h
  have keyM : ∀ {X t : ℝ}, 0 ≤ X → X * c₁ ≤ t → X * ((R₀.L : ℝ) ^ mM * cloc) ≤ t := fun hX h =>
    (mul_le_mul_of_nonneg_left hzc hX).trans h
  have hp₀ : 0 < αp₀ := hc0.trans_le hcp₀
  have hp₁ : 0 < αp₁ := hc0.trans_le hcp₁
  have hy : (R₀.L : ℝ) ^ mM * (αp₀ + αp₁) ≤ c₁ * min γ cΓ := by
    refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hM1)).trans hMα
    have := le_mul_of_one_le_left hp₀.le 𝒢.Q.one_le_Br
    linarith only [this]
  have hy1 : (R₀.L : ℝ) ^ mM * (αp₀ + αp₁) ≤ c₁ := hy.trans (mul_le_of_le_one_right hc₁.le ((min_le_left _ _).trans hγ1))
  -- the background
  have hM3 : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM := (by omega : 3 ≤ 𝒢.S.L).trans ((Nat.le_mul_of_pos_right _ (pow_pos hLp mw)).trans
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hRWM))
  have hcol : SupportCollar 𝒢.S 𝒢.W := 𝒢.collar hM3
  have hcrit : CriticalField 𝒢.S hG 𝒢.D.U := 𝒢.D.critical_of_collar hcol hRM2
  have hWs : IsWalkSupport 𝒢.S n mw RW 𝒢.ΩD 𝒢.W := by rw [← n3, ← n2]; exact 𝒢.supportW
  have hWp : IsWalkSupport 𝒢.S n mw RW 𝒢.ΩD 𝒢.Wp := by rw [← n3, ← n2]; exact 𝒢.support
  have hGr : ∀ hM hR, GridDirichlet (walkSeq 𝒢.S n mw hmw' hC) hM hR 𝒢.ΩD := by subst n3; exact 𝒢.grid hmw' hC
  have hreg : RetainedBaseFieldBounds (S := 𝒢.S) hG 𝒢.W 𝒢.D.U cloc := 𝒢.field_bounds
  have hreg0 : RetainedBaseFieldBounds (S := 𝒢.S) hG 𝒢.W 𝒢.D.U 𝒢.Q.P.aV0 :=
    retainedBaseFieldBounds_mono hreg (by rw [e_aV0]; have := key zero_le_one a6; linarith only [this])
  have hland := HZ 𝒢.S n hSL hj 𝒢.wide hRS (𝒢.step.empty _ (by omega)) (by rw [hLM]; exact hXz) hmw' hC 𝒢.ΩD 𝒢.isWide
    hGr _ 𝒢.W hWs 𝒢.D.U cloc hcl0.le
    (by have := key zero_le_one a2; linarith only [this]) 𝒢.D.U_G 𝒢.D.U_outside hreg hcrit
  have hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [e_ϱ, e_layer]; exact n4
  have hβQ : 𝒢.Q.βd = β := e_β.trans n1
  have hγκ : γ * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) ≤ c₁₂ := by
    have h1 := mul_le_mul_of_nonneg_right hγle (Real.exp_pos (112 * (2 ^ (10 : ℕ) * κ + 1 / 2))).le
    rw [mul_assoc, ← Real.exp_add] at h1
    refine h1.trans ((mul_le_of_le_one_right hcrl.le (Real.exp_le_one_iff.2 ?_)).trans
      (hcrl₀.trans ((min_le_right _ _).trans (min_le_right _ _))))
    norm_num
    linarith only [hκ]
  obtain ⟨O⟩ := HO γ hγ (hγ2.trans (min_le_left _ _)) 𝒢.S n hSL hj 𝒢.wide hRS 𝒢.step.empty (by rw [hLM]; exact hX0) hmw' hC
    𝒢.ΩD hGr 𝒢.Q e_P hϱ hMQ (hβQ.trans f3.symm |>.trans f3) 𝒢.W hWs (𝒢.near_three hM3) 𝒢.D.U cloc hcl0 (by
      rw [hLM]
      refine hMcl.trans (mul_le_mul (by linarith only [a1]) (le_min (hmin3.trans hγ1) hmin3)
        (le_min hmm0.le (le_min hγ.le hcΓ.le)) hcαo.le)) 𝒢.D.U_G hreg hcrit hland (2 ^ (10 : ℕ) * κ + 1 / 2)
    (by linarith only [hκ]) (by rw [hLM]; exact hδM) hγκ
  -- the charts of the boxes are chosen from the pair setting alone
  obtain ⟨O, hO⟩ : ∃ O' : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ (R3 (2 ^ (10 : ℕ) * κ + 1 / 2))
      (R5 (2 ^ (10 : ℕ) * κ + 1 / 2)) cloc C₁₇o, O'.cZ = fun τ hj => Classical.choice ⟨O'.cZ τ hj⟩ :=
    ⟨{ O with cZ := fun τ hj => Classical.choice ⟨O.cZ τ hj⟩ }, rfl⟩
  -- the gauges of the cubes
  have hKC : 0 < Kd * Cdl := by linarith only [hKdC]
  have h0 : cloc ≤ Kd * (2 * Cdl * (αp₀ + αp₁)) := by
    have h := mul_le_mul_of_nonneg_right hKdC (by linarith only [hp₀, hp₁] : 0 ≤ 2 * (αp₀ + αp₁))
    linarith only [h, hclp, hp₀, hp₁]
  have h1 : cloc ≤ Kd * (Cdl * αp₁) := by
    have h := mul_le_mul_of_nonneg_right hKdC hp₁.le
    linarith only [h, hclp]
  have hrad : (R₀.L : ℝ) ^ mM * (Kd * (2 * Cdl * (αp₀ + αp₁)) + Kd * (Cdl * αp₁)) ≤ Kd * (3 * Cdl) * c₁ := by
    have h2 := mul_le_mul_of_nonneg_left hy1 (by linarith only [hKC] : 0 ≤ Kd * (3 * Cdl))
    have h3 : 0 ≤ (R₀.L : ℝ) ^ mM * (Kd * Cdl) * αp₀ := by positivity
    linarith only [h2, h3]
  have hcub := fun (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}) =>
    HP 𝒢.S 𝒢.Q hSL e_P hϱ hMQ 𝒢.wide hRM2 𝒢.Q.βd_pos.le (by rw [hβQ]; exact hβb) (hcl0.le.trans h0) (hcl0.le.trans h1)
      (by rw [hLM]; exact hrad.trans a13)
      (by rw [hLM]; have h := mul_le_mul_of_nonneg_left hrad hC₁₇p.le; linarith only [h, a14])
      m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1
  have g0 : 2 * Cdl * (αp₀ + αp₁) ≤ Kd * (2 * Cdl * (αp₀ + αp₁)) := le_mul_of_one_le_left (by positivity) hKd1
  have g1 : Cdl * αp₁ ≤ Kd * (Cdl * αp₁) := le_mul_of_one_le_left (by positivity) hKd1
  refine ⟨?_, fun gp hgp => ?_⟩
  · choose cc g hg using hcub
    exact ⟨fun m k => (g m k).mono g0 g1, fun m k => ⟨cc m k, g m k, g0, g1, rfl, hg m k⟩⟩
  choose cc g _ _ hgp hg using hgp
  obtain rfl : gp = fun m k => (g m k).mono g0 g1 := funext fun m => funext fun k => hgp m k
  have hbg := fun m k => (hg m k).bg hcol 𝒢.D.U 𝒢.D.U_G hreg0 hcrit cloc hcl0 hreg
    (by rw [hLM]; have := keyM zero_le_two a7; linarith only [this]) (by linarith only [key zero_le_two a7, hcl0])
    (by rw [hLr]; exact key (by positivity) a8)
    (by rw [hLr, e_B₃]; have := key (by positivity) a9; linarith only [this])
    (by rw [e_Cd', e_aV1']; have := key (by positivity) a10; linarith only [this])
    (by rw [e_aV1]; exact key zero_le_two a11)
    (by rw [hLM]; have := keyM (by positivity) a12; linarith only [this]) h0 h1 k.2
  have hSz := HS 𝒢.S n hSL hj hRS 𝒢.wide 𝒢.torus (by rw [hLM]; exact hXs) hmw' hC
  have hrw3 : (2 * F.RW + 20) * 𝒢.S.L * (𝒢.S.L : ℝ) ^ mw + 2 * (𝒢.S.L : ℝ) ^ 𝒢.Q.P.m₁ ≤ 3 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
    rw [f1]; linarith only [hsz, hm1M]
  exact ⟨{ hj := hj, hmw' := hmw', hC := hC
           O := O.withCube cc (fun m k => (g m k).mono h0 h1) fun m k =>
             (hbg m k).mono_C hcl0.le (le_mul_of_one_le_right hC₁₇p.le hKd1)
           gp := fun m k => (g m k).mono g0 g1
           step :=
             { ϱ_le := hϱ, M_ge := hMQ
               βd_le := by rw [hβQ, e_βb]; exact hβb
               βF := f3.trans hβQ.symm, ccube_le := f4
               Mw_eq := by rw [← 𝒢.Q.block_Mw]; exact hMwE
               RW_eq := by rw [← 𝒢.Q.block_RW, hRWE, f1]
               ϱs_le := by
                 have h2 : mw ≤ 𝒢.S.L ^ mw := (Nat.lt_pow_self (by omega)).le
                 exact (Nat.le_ceil _).trans (by exact_mod_cast hmwϱ.trans h2)
               support := by rw [f1]; exact hWp
               RWM := by rw [f1]; exact hRWM
               κ_ge := hκ, γ_pos := hγ, γ_le := hγle, cΓ_pos := hcΓ, cΓ_le := hcΓE, c₁₂_pos := hc₁₂, C₁₉_nonneg := hC₁₉
               C₁₇_nonneg := by positivity
               sizes := hSz
               radii := HR 𝒢.S 𝒢.Q mw F.RW γ cΓ αp₀ αp₁ hSL hrw3 hγ hγ1 hcΓ hcΓ1 hp₀ hp₁ (by
                 rw [hLM]
                 exact hMα.trans (mul_le_mul_of_nonneg_right (by linarith only [a4]) (le_min hγ.le hcΓ.le)))
               six := by rw [hLr]; exact hsix
               two := by rw [hLr]; exact htwo
               α₀_pos := hα₀, α₁_pos := hα₁, min_eq := hmin, mm_le := hmm
               gp_w := fun m k q U A' => ((hg m k).eq q U A').1
               gp_of := fun m k => isCubeGaugeOf_mono_radii (hg m k).of g0 g1 hC₁₇p.le le_rfl le_rfl }
           layer := HL 𝒢.S 𝒢.Q mw F.RW mm γ cΓ αp₀ αp₁ c hSL hmwl hrw3
             (by rw [f1]; linarith only [hsz, hLw]) hmm0 hγ hγ1 hcΓ hcΓ1 hc0 hcp₀ hcp₁
             (by rw [hLM]; exact hMc.trans (mul_le_mul_of_nonneg_right (by linarith only [a3])
               (le_min hmm0.le (le_min hγ.le hcΓ.le))))
             (by rw [hLM]; exact hy.trans (mul_le_mul_of_nonneg_right (by linarith only [a3]) (le_min hγ.le hcΓ.le)))
           hmc := hmc, hRS := hRS, hmn := hSz.cells, collar := hcol, support := by rw [f1]; exact hWs, reg0 := ⟨𝒢.D.U_G, hreg0⟩
           reg := ⟨𝒢.D.U_G, hreg⟩, crit := hcrit, cloc_pos := hcl0
           cloc_le := by have := key zero_le_one a6; linarith only [this]
           bg_sm := hMcl.trans (mul_le_mul (by linarith only [a5]) (min_le_left _ _)
             (le_min hmm0.le (le_min hγ.le hcΓ.le)) hcα.le)
           gJ := fun m k q q' U A' h => (hg m k).congr q q' U A' h
           gb := fun m k q U A' => ⟨rfl, rfl⟩ }, rfl, hO⟩

end RetainedUnit
end CoreLean

end
