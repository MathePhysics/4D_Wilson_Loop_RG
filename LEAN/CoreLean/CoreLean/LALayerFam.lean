module

public import CoreLean.LAVIj
public import CoreLean.LAFourthGeom
public import CoreLean.LocalisedActionStatement

@[expose] public section

/-! # One chart for the data of the pairs in the layers near a given one

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), with "(ii): holomorphy": the chart of the datum `(U, A')` of a
pair in the layers serves the data `(U, A₁)` with `A₁` near `A'`, as in `exists_chart_family`: the deviation is defined
and small at them. Their charts have the real part `U₀` of the given one, and the form and the transports are functions of
`A₁` which are holomorphic at `A'`.
* `exists_layer_family`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The fields and the transports of a chart as functions of a form on the fine lattice**: if they are holomorphic at the
restriction of `A` to the bonds of the support, then they are holomorphic at `A` as functions of the form. -/
theorem chart_restrict_analyticAt {G : GaugeGroup N} {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
    {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
    {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG Q P hm Y U V) (A : Form1 N (SequenceAverages.N0 Q))
    (hF : AnalyticAt ℂ (fun A'' => d.fieldAt (supportMove U A'')) (fun b => A b.val.1 b.val.2))
    (hT : ∀ x, AnalyticAt ℂ (fun A'' => ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) (fun b => A b.val.1 b.val.2)) :
    AnalyticAt ℂ (fun A₁ : Form1 N (SequenceAverages.N0 Q) => d.fieldAt (supportMove U fun b => A₁ b.val.1 b.val.2)) A ∧
      ∀ x, AnalyticAt ℂ (fun A₁ : Form1 N (SequenceAverages.N0 Q) =>
        ((d.transportAt (supportMove U fun b => A₁ b.val.1 b.val.2) x : Matˣ) : Mat)) A := by
  have hR : AnalyticAt ℂ (fun A₁ : Form1 N (SequenceAverages.N0 Q) =>
      fun b : supportBondSet (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) => A₁ b.val.1 b.val.2) A :=
    analyticAt_pi_iff.2 fun b => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 Q) => Mat)
      b.val.2).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 Q) → Mat) b.val.1)).analyticAt _
  exact ⟨hF.comp_of_eq hR rfl, fun x => (hT x).comp_of_eq hR rfl⟩

set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC C
set_option hygiene false in
local notation "Ys" => centreYc 𝒢.S n mw hmw' hC C ∩ latSupport 𝒢.S 𝒢.Wp
set_option hygiene false in
local notation "SY" => localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) (Yc) hn hmc hRS
set_option hygiene false in
local notation "TY" => retainedBaseReblock (SY) 𝒢.Q.P.m₁ 𝒢.Q.m₁_le (retained_base_cells 𝒢.Q.m₁_le)

/-- **One chart for the data near a given one** (see the module documentation). -/
theorem exists_layer_family (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdf : ℝ, 0 < cdf ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (mw : ℕ) (hmw' : mw ≤ (oldSeq 𝒢.S n).mM)
      (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) (hn : n < 𝒢.S.k), 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb →
      2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (C : Finset (Tor (ellT 𝒢.S.L 𝒢.S.mT))),
      IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) (centreYc 𝒢.S n mw hmw' hC C) →
    ∀ (c : ℝ), 0 < c → (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (c + c) ≤ cdf →
    ∀ {q : PairOn (N := N) 𝒢.S (centreYc 𝒢.S n mw hmw' hC C)}
      (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hn hmc hRS 𝒢.Wp c C q),
      ∃ (Ff : Form1 N (SequenceAverages.N0 𝒢.S) → Form1 N (SequenceAverages.N0 𝒢.S))
        (Tf : Form1 N (SequenceAverages.N0 𝒢.S) → Site (SequenceAverages.N0 𝒢.S) → Matˣ),
        AnalyticAt ℂ Ff d.A' ∧ (∀ x, AnalyticAt ℂ (fun A₁ => ((Tf A₁ x : Matˣ) : Mat)) d.A') ∧
        ∀ᶠ A₁ in 𝓝 d.A', ∀ (q₁ : PairOn (N := N) 𝒢.S (centreYc 𝒢.S n mw hmw' hC C))
          (d₁ : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hn hmc hRS 𝒢.Wp c C q₁), d₁.U = d.U → d₁.A' = A₁ →
          ∃ d₂ : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hn hmc hRS 𝒢.Wp c C q₁, d₂.U = d₁.U ∧ d₂.A' = d₁.A' ∧ d₂.K = d₁.K ∧
            d₂.ψ = d₁.ψ ∧ d₂.p = d₁.p ∧
            chartReal 𝒢.S n 𝒢.Q hn hmc hRS (centreYc 𝒢.S n mw hmw' hC C) d₂.chart =
              chartReal 𝒢.S n 𝒢.Q hn hmc hRS (centreYc 𝒢.S n mw hmw' hC C) d.chart ∧
            chartField 𝒢.S n 𝒢.Q hn hmc hRS (centreYc 𝒢.S n mw hmw' hC C) d₂.chart = Ff A₁ ∧
            chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hn hmc hRS (centreYc 𝒢.S n mw hmw' hC C) d₂.chart = Tf A₁ := by
  have hh : 1 ≤ hS R₀ := by change 1 ≤ (R₀.L - 1) / 2; omega
  obtain ⟨cdl, Cdl, hcdl, -, HL⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cD, hcD, HD⟩ := supported_data_analyticAt G hG hGc (hS R₀) hh
  obtain ⟨cB, KB, hcB, hKB, HB⟩ := supportDeviation_bound_lieC G hG hGc (hS R₀) hh
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (min cdl cD) (min cB (Real.log 2 / (2 * (KB + 1)))),
    lt_min (lt_min hcdl hcD) (lt_min hcB (div_pos hlog (by linarith only [hKB]))), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 mw hmw' hC hn hϱ hMQ hmc hRS C hY c hc0 hsm q d
  have hSL := 𝒢.L_eq
  have hSame : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hsm1 := hsm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsm2 := hsm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsm3 := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm4 := hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR₂2 : 2 ≤ 𝒢.Q.P.R₂ := by
    obtain ⟨-, -, e, -⟩ := hSame
    obtain ⟨-, -, h, -⟩ := hP₀
    rw [e]; omega
  obtain ⟨hcol, hRM, hmT, hmM2⟩ := layerPair_TY_facts 𝒢.S n 𝒢.Q hn hRS hmc hMQ (Yc) hY _ (layerSupport_inter 𝒢.S 𝒢.nearP _) hR₂2 hϱ
  obtain ⟨hUG, hA'l, hPl₀, hA0₀⟩ := layer_hyps_vi
    (Yt := tilde 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) (Yc) ∩ latSupport 𝒢.S 𝒢.Wp) 𝒢.S n 𝒢.Q hn hmc hRS
    (fun x (hx : x ∈ Ys) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
  have hsum := d.hsum
  have ht := d.ht
  have hn' := d.hn'
  have hγ₀ := d.hγ₀
  have hPl := fun i hi μ ν x hμν hP => (hPl₀ i hi μ ν x hμν hP).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hsum, hn', hγ₀] : d.t ≤ c) (sq_nonneg _))
  have hA0 := fun i hi b hb' => (hA0₀ i hi b hb').trans (by linarith only [hsum, ht, hγ₀] : d.n' ≤ c)
  have hq : ∀ {q₁ : PairOn (N := N) 𝒢.S (Yc)} (d₁ : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hn hmc hRS 𝒢.Wp c C q₁),
      restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) (pairConfig 𝒢.S q₁) =
        supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d₁.U) (fun b => d₁.A' b.val.1 b.val.2) := fun {q₁} d₁ => by
    funext b
    have e1 : pairConfig 𝒢.S q₁ b.val.1 b.val.2 = q₁.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩ :=
      dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _)
    show pairConfig 𝒢.S q₁ b.val.1 b.val.2 = _
    rw [e1, d₁.hq1]
    rfl
  obtain ⟨hPl', hA0'⟩ := layerPair_hyps 𝒢.S n 𝒢.Q hn hRS hmc (Yc) _ _ _ c c hPl hA0
  have hTh : hS (TY) = hS R₀ := by
    change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL1 : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  obtain ⟨sD0, sD1⟩ := chart_small hL1 hmM2 hc0.le hc0.le hsm2
  obtain ⟨sB0, sB1⟩ := chart_small hL1 hmM2 hc0.le hc0.le hsm3
  obtain ⟨-, sL1⟩ := chart_small hL1 hmM2 hc0.le hc0.le hsm4
  have hK2 : KB * ((𝒢.S.L : ℝ) * c) < Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left sL1 hKB
    have h2 : KB * (Real.log 2 / (2 * (KB + 1))) ≤ Real.log 2 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hKB]) two_pos]
      have := mul_nonneg hlog.le (show (0 : ℝ) ≤ 1 from zero_le_one)
      linarith only [this]
    linarith only [h1, h2, hlog]
  have hDan := HD _ hTh hmT _ hcol hRM _ hUG _ hA'l c c hc0.le hc0 sD0 sD1 hPl' hA0'
  obtain ⟨-, -, hBlie⟩ := HB (SY) 𝒢.Q.P 𝒢.Q.m₁_le (Ys) hTh hcol hRM hmT _ hUG _ hA'l c c hc0.le hc0 sB0 sB1 hK2 hPl' hA0'
  have hV := hq d
  obtain ⟨-, hL2⟩ := (HL 𝒢.S n 𝒢.Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ (Yc) hY _ (layerSupport_inter 𝒢.S 𝒢.nearP _) c c hc0 hc0 hsm1 _ _ _ hUG hA'l hV hPl hA0).1
  obtain ⟨-, hTan, -⟩ := hL2 d.chart
  have hBan := chart_deviation_analyticAt d.chart _ hV hDan
  have hFan := chart_field_analyticAt d.chart _ hV (hV ▸ hBlie) hBan
  -- the restriction of the forms to the bonds of `Y`
  have hR : AnalyticAt ℂ (fun A₁ : Form1 N (SequenceAverages.N0 𝒢.S) =>
      fun b : supportBondSet (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) => A₁ b.val.1 b.val.2) d.A' :=
    analyticAt_pi_iff.2 fun b => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 𝒢.S) => Mat)
      b.val.2).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 𝒢.S) → Mat) b.val.1)).analyticAt _
  have hres := chart_restrict_analyticAt d.chart d.A' hFan hTan
  refine ⟨fun A₁ => d.chart.fieldAt (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U)
      fun b => A₁ b.val.1 b.val.2),
    fun A₁ => d.chart.transportAt (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U)
      fun b => A₁ b.val.1 b.val.2),
    hres.1, hres.2, ?_⟩
  -- the deviation is defined and small near `A'`
  have hdef := d.chart.defined
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = 𝒢.Q.P.C_d * d.chart.ε₁ := ⟨_, rfl⟩
  have hsma := d.chart.small.trans_eq he₁.symm
  rw [hV] at hdef hsma
  have hev1 := (hBan.continuousAt.norm.eventually_lt continuousAt_const hsma)
  have hev2 : ∀ᶠ A'' in 𝓝 (fun b : supportBondSet (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) => d.A' b.val.1 b.val.2),
      SupportDeviationDefined hG (SY) 𝒢.Q.P 𝒢.Q.m₁_le (Ys)
        (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U) (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U) A'') := by
    unfold SupportDeviationDefined
    refine Filter.eventually_all.2 fun cb => Filter.eventually_imp_distrib_left.2 fun hcb => ?_
    have hM : ContinuousAt (fun A'' => supportDeviationMatrix hG (SY) 𝒢.Q.P
        𝒢.Q.m₁_le (Ys) (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U) (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' (Ys)) d.U) A'') cb)
        (fun b => d.A' b.val.1 b.val.2) := by
      unfold supportDeviationMatrix
      exact ((hDan cb).mul analyticAt_const).continuousAt
    exact (hM.eventually ((upperHemicontinuous_spectrum (𝕜 := ℂ) (A := Mat)).upperHemicontinuousAt _ _
      (Complex.isOpen_slitPlane.mem_nhdsSet.2 (hdef cb hcb)))).mono fun _ h => subset_of_mem_nhdsSet h
  filter_upwards [hR.continuousAt.eventually (hev1.and hev2)] with A₁ hA₁ q₁ d₁ hU₁ hA₁'
  have hV₁ := hq d₁
  obtain ⟨t₁, n₁, γ₁, ht₁, hn₁, hγ₁, hs₁, U₁, A₁₁, J₁, K₁, ψ₁, p₁, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    d₁⟩ := d₁
  subst hU₁ hA₁'
  refine ⟨⟨t₁, n₁, γ₁, ht₁, hn₁, hγ₁, hs₁, d.U, A₁₁, J₁, K₁, ψ₁, p₁, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    d.chart.retarget (hV₁ ▸ hA₁.2) (hV₁ ▸ he₁ ▸ hA₁.1)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, congrArg d.chart.fieldAt hV₁, congrArg d.chart.transportAt hV₁⟩

end RetainedUnit
end CoreLean

end
