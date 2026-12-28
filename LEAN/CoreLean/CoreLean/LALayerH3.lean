module

public import CoreLean.LAIIFC23
public import CoreLean.LALayerCrit

@[expose] public section

/-! BALABAN_CORE.tex, `prop:localised-action`(vi), "the holomorphy … as in (ii)": the constituents of the third kind of the
potential of a layer pair, at the step. Along a holomorphic family of pairs in the layers with one gauge field, the function of
a constituent `□` of `consK3` of any scale `m ≥ 1` with `Ĉ_□ ⊂ Y₀`, `Y₀^{∼2} = Y`, is holomorphic in the parameter and in the
field at every field of the walk construction: `critK_family_near` at the scale `m`, whose data (`CritCubeData`) are those of
the restrictions of the critical pair to `□₀` (`layer_crit`), and `fieldQ_fieldBounds` on `□^{∼4}`, whose sites have the scale
`≥ m` in the walk sequence (`cube4_scale_walk`).
* `layer_h3`. -/

set_option linter.unusedVariables false

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField Filter Topology

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀
set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))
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

/-- **The constituents of the third kind of a layer pair are holomorphic along a family of pairs with one gauge field.** -/
theorem layer_h3 :
    ∃ c₀ a Cct cq Cb : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < cq ∧ 0 ≤ Cb ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
      (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c),
      cQ ≤ cq → c₁₁ ≤ c₀ → 0 < am → am ≤ a → F.ccube ≤ 1 / 256 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (η : ℝ), 0 < η →
      Cct * (3 * η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 →
      1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y : Set 𝒢.Tr) (hY : IsLocDomain 𝒢.S n Y)
      -- the family of pairs with one gauge field and its critical pairs
      {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
      (qf : Ep → PairOn (N := N) 𝒢.S Yc) {Vp : Set Ep} (hVp : IsOpen Vp)
      (cf : ∀ t ∈ Vp, LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) (qf t))
      (U₁ : Config N (SequenceAverages.N0 𝒢.S)) (Ff : Ep → Form1 N (SequenceAverages.N0 𝒢.S))
      (Trf : Ep → Site (SequenceAverages.N0 (TT)) → GLN)
      (hcR : ∀ t (ht : t ∈ Vp), chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc (cf t ht).chart = U₁)
      (hcF : ∀ t (ht : t ∈ Vp), chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc (cf t ht).chart = Ff t)
      {t₀ : Ep} (ht₀ : t₀ ∈ Vp) (hFf : AnalyticAt ℂ Ff t₀) (hFl₀ : ∀ μ x, Ff t₀ μ x ∈ G.lieC)
      (hUYc₀ : ∀ μ x, (AverageHolo.moveC U₁ (aC (TT) • Ff t₀)) μ x ∈ G.complexified)
      -- the function `A` and the rows
      (A₀ : 𝒢.Fld) {r₁ : ℝ} (hr0 : 0 ≤ r₁) (hra : (1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb) * r₁ ≤ a7 (hS 𝒢.S) rM)
      (hrs : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ ≤ c₁₂)
      (hηB' : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) *
        WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ ≤ η)
      (hX₁ : ‖((𝒞.g : ℝ) : ℂ) • transA 𝒢.S n (Trf t₀) A₀‖ < r₁),
    ∃ V' ∈ 𝓝 t₀, ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
      enl2Cells 𝒢.S n mw hmw' hC hmn Y₀ = cellsOf 𝒢.S n hmn Y →
      ∀ i ∈ consK3 𝒢.S n, consCc 𝒢.S n mw hmw' hC hmn i ⊆ Y₀ →
      ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ = Y₀ \ consCc 𝒢.S n mw hmw' hC hmn i →
      ∃ OO : Set (lieCQuadSub (S := TT) G hG × 𝒢.Fld), IsOpen OO ∧
        (⟨_, critVec_mem hG ((TT).ef ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) hFl₀ hUYc₀⟩, transA 𝒢.S n (Trf t₀) A₀) ∈ OO ∧
        (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g r₁)
          (consCc 𝒢.S n mw hmw' hC hmn i) σ
          (Quad.move U₁ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) (AverageHolo.moveC U₁ (aC (TT) • Ff t₀))) : Q4)) (transA 𝒢.S n (Trf t₀) A₀) ∧
        ∀ t ∈ V', ∀ (w : lieCQuadSub (S := TT) G hG) (A : 𝒢.Fld), (w, A) ∈ OO →
          (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g r₁)
            (consCc 𝒢.S n mw hmw' hC hmn i) σ (Quad.move U₁ (w : Q4)) A →
          ∀ s ∈ (DiscQ 𝒢.S n mw hmw' hC hmn (2 ^ (10 : ℕ) * κ + 1 / 2)) (consCc 𝒢.S n mw hmw' hC hmn i) σ,
          AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) =>
            (critKf hj 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ gp (AverageHolo.moveC U₁ (aC (TT) • Ff q'.1)) U₁
              (Ff q'.1)) i q'.2)
            (t, (fldQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g)
              (consCc 𝒢.S n mw hmw' hC hmn i) σ (Quad.move U₁ (w : Q4)) A s) := by
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hNear⟩ := critK_family_near G hG hGc hconn hN R₀ (by omega) P₀ hP₀
  obtain ⟨cq, Cb, hcq, hCb, HR⟩ := WalkFamilies.rows_quad_data G hGc hN (hS R₀) h28 rM hrM
  refine hcon ⟨c₀, a, Cct, cq, Cb, hc₀, ha, hCct, hcq, hCb, ?_⟩
  clear hcon
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁
    cdp am α₀ α₁ cs c H W hcQ' hc₁₁ ham0 ham hF256 ρ E₀ 𝒞 hE₀ η hη hC1 hNtm hmc hRS hmn Y hY Ep _ _ _ qf Vp hVp cf U₁ Ff Trf hcR
    hcF t₀ ht₀ hFf hFl₀ hUYc₀ A₀ r₁ hr0 hra hrs hηB' hX₁
  have hsz := H.sizes
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hcQ : cQ ≤ cq := hcQ'
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hCdl : 0 < Cdl := (LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl).2.1
  -- the critical pairs of the family (`layer_crit`)
  have hUY : ∀ t (ht : t ∈ Vp), chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc (cf t ht).chart =
      AverageHolo.moveC U₁ (aC (TT) • Ff t) := fun t ht => by rw [← hcR t ht, ← hcF t ht]; rfl
  have hcr := fun t (ht : t ∈ Vp) =>
    layer_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H W hF256 hmc hRS hmn hY (cf t ht)
  have hadmY₀ := (hcr t₀ ht₀).2.1
  have hcT := (hcr t₀ ht₀).2.2.1
  rw [hUY t₀ ht₀] at hadmY₀ hcT
  have hCD : ∀ t ∈ Vp, ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      cube0 𝒢.S m k.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc →
      CritCubeData 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k C₁₇ (gp m k) U₁
        (AverageHolo.moveC U₁ (aC 𝒢.S • Ff t)) (Ff t) := fun t ht m k hk0 => by
    have h := (hcr t ht).2.2.2.1 m k hk0
    rw [hUY t ht, hcR t ht, hcF t ht] at h
    exact critCubeData_of 𝒢.Q m _ k C₁₇ (gp m k) U₁ _ (Ff t) h.1 (H.gp_of m k).choose_spec.2.2 h.2
  clear hcr
  have hadm₀ : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc)
      (Quad.move U₁ ((Ff t₀, (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG ((TT).ef ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) (AverageHolo.moveC U₁ (aC (TT) • Ff t₀))) : Q4)) := by
    rw [← critQuad_eq_move (S := TT) U₁ (Ff t₀) _, critQuad_move]
    exact hadmY₀
  -- the neighbourhoods of `critK_family_near`, cube by cube
  have hsm : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁) + Cdl * αp₁) ≤ c₀ := hr.cube₁₁.trans hc₁₁
  have hr₀0 : 0 ≤ 2 * Cdl * (αp₀ + αp₁) := by have := hr.pos₀; have := hr.pos₁; positivity
  have hr₁0 : 0 ≤ Cdl * αp₁ := by have := hr.pos₁; positivity
  have hNmm : ∀ m : Fin (n + 1), 2 * (𝒢.S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 𝒢.S := fun m => by
    have h1 := hsz.N4
    have h2 := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.lt_succ_iff.1 m.2)
    omega
  have key : ∀ x : (m : Fin (n + 1)) × {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k},
      ∃ V' ∈ 𝓝 t₀, ∃ ρ' > 0, 1 ≤ (x.1 : ℕ) → cube0 𝒢.S x.1 x.2.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc →
      ∀ t ∈ V', ∀ F' H₁ : Form1 N (SequenceAverages.N0 𝒢.S), ‖F' - Ff t₀‖ < ρ' → (∀ μ x, H₁ μ x ∈ G.lieC) →
        FieldBounds 𝒢.S (cube4 𝒢.S x.1 x.2.1) x.1 (pairConfig 𝒢.S (restrictPair 𝒢.S (cube0 𝒢.S x.1 x.2.1)
          (AverageHolo.moveC U₁ (aC 𝒢.S • F')) (current (aC 𝒢.S) hG (AverageHolo.moveC U₁ (aC 𝒢.S • F'))))) 𝒢.Q.βd η H₁ →
        AnalyticAt ℂ (fun p : Ep × Form1 N (SequenceAverages.N0 𝒢.S) =>
          critK 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ x.1 x.2 O.cZ (gp x.1 x.2)
            (AverageHolo.moveC U₁ (aC 𝒢.S • Ff p.1)) U₁ (Ff p.1) p.2) (t, H₁) := by
    rintro ⟨m, k⟩
    by_cases hk : 1 ≤ (m : ℕ) ∧ cube0 𝒢.S m k.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc
    · obtain ⟨cg, hcg, hdec, -⟩ := H.gp_of m k
      obtain ⟨V', hV', ρ', hρ', H'⟩ := hNear 𝒢.S 𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le (H.βF ▸ F.β_pos.le) 𝒢.wide
        hsz.M6 (Nat.succ_le_of_lt hj) hRS hΩ2 (by omega) 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ m
        (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) hk.1 k cg hr₀0 hr₁0 hsm C₁₇ (gp m k) (fun q U A' => (hcg q U A').1)
        H.C₁₇_nonneg hr.h16 hdec (fun q U A' => (hcg q U A').2) (hNmm m) U₁ Ff hVp ht₀ hFf (fun t ht => hCD t ht m k hk.2)
        (lt_min H.α₀_pos ham0) (lt_min H.α₁_pos ham0) ((min_le_right _ _).trans ham) ((min_le_right _ _).trans ham)
        (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη hC1 hNtm
      exact ⟨V', hV', ρ', hρ', fun _ _ => H'⟩
    · exact ⟨univ, univ_mem, 1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose V'f hV'f ρf hρf Hf using key
  refine ⟨⋂ x, V'f x, Filter.iInter_mem.2 hV'f, ?_⟩
  intro Y₀ hY₀ hYe i hi hCi σ hσ
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨m, k, hm1, e⟩ := mem_consK3_inr hi
  subst e
  have hmn' : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
  have hζ : ∃ y, seqZeta 𝒢.S n (some ⟨m, k⟩) y ≠ 0 := by
    obtain ⟨x, hx, he⟩ := Finset.mem_map.1 hi
    obtain rfl : x = ⟨m, k⟩ := Sum.inr_injective he
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hx).2.2
    exact ⟨_, hy⟩
  subst hσ
  have hY₀L := Finset.mem_powerset.1 hY₀
  have hsubk : hatCells 𝒢.S n mw hmw' hC hmn (cube0 𝒢.S m k.1) ⊆ Y₀ := hCi
  have hk0 : cube0 𝒢.S m k.1 ⊆
      tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc := by
    have h0 := cube0_sub_tildeNeg_le 𝒢.S n mw hmw' hC hmn hmn' k.1 Y₀ hY₀L hsubk
    rw [hYe] at h0
    exact h0
  have hY₀Y : centreYc 𝒢.S n mw hmw' hC Y₀ ⊆
      tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc := by
    have h0 := centre_sub_tildeNeg_enl2 𝒢.S n mw hmw' hC hmn Y₀ hY₀L
    rw [hYe] at h0
    exact h0
  have hYs := (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hsubk ((GridMaps.finT_liftF_sub (T := TT)
    (σ₀ := centreSigma0 𝒢.S n mw hmw' hC hmn (hatCells 𝒢.S n mw hmw' hC hmn (cube0 𝒢.S m k.1)))
    (σ := Y₀ \ hatCells 𝒢.S n mw hmw' hC hmn (cube0 𝒢.S m k.1))).trans Finset.sdiff_subset)).trans
    (Set.preimage_mono hY₀Y)
  -- the open set of quadruples and functions
  -- the transports of the moved configuration near `F(t₀)`: within `2 − e^{1/4}` of those at `F(t₀)`
  have hcont : ∀ μ x, ContinuousAt (fun B : Form1 N (SequenceAverages.N0 (TT)) => AverageHolo.moveC U₁ B μ x)
      (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) := fun μ x =>
    ((RetainedUnit.continuous_expU.comp ((continuous_const (y := Complex.I)).smul
      ((continuous_apply x).comp (continuous_apply μ)))).mul continuous_const).continuousAt
  obtain ⟨ρ₁, hρ₁0, hball⟩ := Metric.eventually_nhds_iff.1
    (config_ad_eventually hcont ((TT).L ^ (m : ℕ)) (sub_pos.2 exp_quarter_lt_two))
  have hc1' : Continuous fun p : lieCQuadSub (S := TT) G hG × 𝒢.Fld =>
      ((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀) :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const
  have hc2' : Continuous fun p : lieCQuadSub (S := TT) G hG × 𝒢.Fld =>
      aC (TT) • (((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) :=
    (continuous_const (y := aC (TT))).smul hc1'
  have hO1 : IsOpen {p : lieCQuadSub (S := TT) G hG × 𝒢.Fld |
      ‖((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)‖ < ρf ⟨m, k⟩} := isOpen_lt (continuous_norm.comp hc1') continuous_const
  have hO2 : IsOpen {p : lieCQuadSub (S := TT) G hG × 𝒢.Fld |
      ‖aC (TT) • (((p.1 : Q4)).1 - (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))‖ < ρ₁} := isOpen_lt (continuous_norm.comp hc2') continuous_const
  have hO := hO1.inter hO2
  have hadmt₀ := GridMaps.admissible_mono hadm₀ hYs
  refine hcon ⟨_, hO, ?_, ⟨hadmt₀, hX₁⟩, ?_⟩ <;> clear hcon
  · have h0 : ∀ x : Form1 N (SequenceAverages.N0 (TT)), ‖x - x‖ = 0 := fun x => by rw [sub_self, norm_zero]
    have h0' : ∀ x : Form1 N (SequenceAverages.N0 (TT)), ‖aC (TT) • (x - x)‖ = 0 := fun x => by
      rw [sub_self, smul_zero, norm_zero]
    exact ⟨lt_of_eq_of_lt (h0 _) (hρf ⟨m, k⟩), lt_of_eq_of_lt (h0' _) hρ₁0⟩
  intro t ht w A hwA hGood s hs
  obtain ⟨hwρ, hwρ₁⟩ := hwA
  set Cc := hatCells 𝒢.S n mw hmw' hC hmn (cube0 𝒢.S m k.1) with hCc
  set σL := liftF (centreSigma0 𝒢.S n mw hmw' hC hmn Cc) (Y₀ \ Cc) with hσL
  have hrs' := restrLift_liftExt σL s
  have hs' := norm_liftExt_lt σL (Real.exp_pos (2 ^ (10 : ℕ) * κ + 1 / 2)) hs
  -- the rows of the quadruple: small, in the layer `n`
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ ≤ r₁ := hGood.2.le
  have hK0 : 0 ≤ 1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb := by have := (Lr_pos (hS 𝒢.S)).le; positivity
  have hA1 : (1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb) * ‖((𝒞.g : ℝ) : ℂ) • A‖ ≤ a7 (hS 𝒢.S) rM :=
    (mul_le_mul_of_nonneg_left hgA hK0).trans hra
  have hZ := (HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) _ (fun q => qXT_zero_sub (H.ccube_le.trans hcQ) q) U₁
    (w : Q4) hGood.1 O.σ.cset O.σ.bset hcO hG 𝒞.g).1 A hA1
  have hrowF := WalkFamilies.rowF_mono hG (hS 𝒢.S) hrM hCb (norm_nonneg _) hgA
  have hZr := hZ.trans hrowF
  have h𝔟s : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * retainedTripleSetLayerNorm (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC Cc) (finT σL))
      (fun _ => 1) (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC Cc) (finT σL))
        (rowsQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (Quad.move U₁ (w : Q4)) A)) ≤ c₁₂ :=
    (mul_le_mul_of_nonneg_left hZr (Real.exp_pos _).le).trans hrs
  have hBb0 : 0 ≤ WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ := by
    have := WalkFamilies.rowF_mono hG (hS 𝒢.S) hrM hCb le_rfl hr0
    refine le_trans (le_of_eq ?_) this
    simp [WalkFamilies.rowF]
  -- the region of the cube
  have hN4s : 4 * (𝒢.S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 𝒢.S := by
    have h1 := hsz.N4
    have h2 := Nat.pow_le_pow_right 𝒢.S.Lpos hmn'
    omega
  have hN4m : 4 * ((TT).L ^ (m : ℕ) + 2) < SequenceAverages.N0 (TT) := hN4s
  have hNTm : 4 * (TT).L ^ (m : ℕ) < SequenceAverages.N0 (TT) := by
    change 4 * 𝒢.S.L ^ (m : ℕ) < SequenceAverages.N0 𝒢.S
    omega
  have h40 := cube4_sub_cube0 𝒢.S (hmn'.trans hj.le) k.1
  -- the transports of the moved configuration along the short paths of `□^{∼4}`
  have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ fineSet (TT) (cube4 𝒢.S m k.1) ∧
        b.plus ∈ fineSet (TT) (cube4 𝒢.S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad ((Quad.move U₁ (w : Q4)).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
    intro γ' hγ' hlen Z
    have hw : dist (aC (TT) • (w : Q4).1) (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀)) < ρ₁ := by
      rw [dist_eq_norm, ← smul_sub]; exact hwρ₁
    have h1 := (hball hw).2 γ' hlen Z
    have h2 := hcT m k hk0 γ' hγ' hlen Z
    have h2' : ‖Ad ((AverageHolo.moveC U₁ (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))).hol γ') Z‖ ≤
        Real.exp (1 / 4) * ‖Z‖ := h2
    have h3 := norm_le_insert' (Ad ((AverageHolo.moveC U₁ (aC (TT) • (w : Q4).1)).hol γ') Z)
      (Ad ((AverageHolo.moveC U₁ (aC (TT) • (show Form1 N (SequenceAverages.N0 (TT)) from Ff t₀))).hol γ') Z)
    have e : 2 * ‖Z‖ = Real.exp (1 / 4) * ‖Z‖ + (2 - Real.exp (1 / 4)) * ‖Z‖ := by ring
    show ‖Ad ((AverageHolo.moveC U₁ (aC (TT) • (w : Q4).1)).hol γ') Z‖ ≤ 2 * ‖Z‖
    rw [e]
    linarith only [h1, h2', h3]
  -- the bounds of the field of the lift
  have hq := fieldQ_fieldBounds 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn Cc O.σ.cset O.σ.bset rM 𝒞.g U₁
    (w : Q4) A (X := cube4 𝒢.S m k.1) (i := (m : ℕ))
    (Ub := pairConfig 𝒢.S (restrictPair 𝒢.S (cube0 𝒢.S m k.1)
      (AverageHolo.moveC U₁ (aC 𝒢.S • (w : Q4).1)) (current (aC 𝒢.S) hG (AverageHolo.moveC U₁ (aC 𝒢.S • (w : Q4).1)))))
    (O.pf _) w.2.1 w.2.2 σL hGood.1 h𝔟s H.C₁₉_nonneg (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    (fun c h => rowsQ_support 𝒢.S n mw hmw' hC hj hsz.RM2 hsz.RMT hG O.σ.cset O.σ.bset hcO hbO rM 𝒞.g _ _ c h) hBb0
    (fun c => (layerNorm_ge _ _ c).trans hZr) hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le hNTm hN4m
    (fun x hx => by
      have h := cube4_scale_walk 𝒢.S n mw hmw' hC (Nat.succ_le_of_lt hj) hRS hΩ2 m k hm1 hζ x hx
      exact ⟨h.1, h.2.1⟩) hAd hηB'
    (fun μ x hx => by
      have hb : (μ, x) ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (cube0 𝒢.S m k.1)) :=
        ⟨h40 hx.1, h40 hx.2⟩
      exact (configValue_on 𝒢.S
        (restrictSupport 𝒢.S (fineSet 𝒢.S (cube0 𝒢.S m k.1))
          (AverageHolo.moveC U₁ (aC 𝒢.S • (w : Q4).1))) hb).symm)
    (liftExt σL s) hs'
  have hl := hq.1
  have hFB := hq.2
  clear hq
  have hconv : ∀ (b : ℝ) (V : Config N (SequenceAverages.N0 𝒢.S)) (X : Form1 N (SequenceAverages.N0 𝒢.S)), b = 𝒢.Q.βd →
      FieldBounds 𝒢.S (cube4 𝒢.S m k.1) m V b η X → FieldBounds 𝒢.S (cube4 𝒢.S m k.1) m V 𝒢.Q.βd η X := by
    rintro b V X rfl h; exact h
  have hH := Hf ⟨m, k⟩ hm1 hk0 t (mem_iInter.1 ht ⟨m, k⟩) (w : Q4).1 _ (by exact hwρ) hl
    (hconv _ _ _ H.βF ⟨hFB.sup, hFB.grad, hFB.holder⟩)
  exact (congrArg (fun z => AnalyticAt ℂ (fun q' : Ep × Form1 N (SequenceAverages.N0 (TT)) =>
      (critKf hj 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ gp (AverageHolo.moveC U₁ (aC (TT) • Ff q'.1)) U₁
        (Ff q'.1)) (.inr ⟨m, k⟩) q'.2)
    (t, (fldQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g) Cc (Y₀ \ Cc)
      (Quad.move U₁ (w : Q4)) A z)) hrs').mp hH

end RetainedUnit
end CoreLean
