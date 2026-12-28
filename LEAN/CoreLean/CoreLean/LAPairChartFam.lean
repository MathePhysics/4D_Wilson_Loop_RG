module

public import CoreLean.LIIu
public import CoreLean.LASpaceLayer
public import CoreLean.LAPairDef

@[expose] public section

/-! # One chart for the representatives of a pair of the step near a given one

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "the form `𝓗(𝔟_B)` of the critical pair, its
current, and the transports `T` […] at the fixed gauge field `U₀`". The chart of the datum of a representative `(U, A')`
serves the representatives `(U, A₁)` with `A₁` near `A'`: the deviation is defined and small at them
(`SupportChart.retarget`, the spectrum is upper semicontinuous). Their charts then have the real part `U₀` of the given
one, and the form and the transports are functions of `A₁` which are holomorphic at `A'` (`lem:layer-pair`(i),
`chart_field_analyticAt`).
* `exists_chart_family`. -/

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

set_option hygiene false in
local notation "SY" => localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc hRS
set_option hygiene false in
local notation "TY" => retainedBaseReblock (SY) Q.P.m₁ Q.m₁_le (retained_base_cells Q.m₁_le)

/-- **One chart for the representatives near a given one** (see the module documentation). -/
theorem exists_chart_family (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdf : ℝ, 0 < cdf ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      ∀ (hn : n < S.k), S.Ω (n + 2) = ∅ → ∀ (hRS : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM),
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z Y : Set (Tor (ellT S.L S.mT))}, Y ⊆ Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdf →
    ∀ {q : PairOn (N := N) S Z} (c : SpaceChoice hG S n Q hn hmc hRS Y q α₀ α₁),
      ∃ (Ff : (XBonds S Z → Mat) → Form1 N (SequenceAverages.N0 S))
        (Tf : (XBonds S Z → Mat) → Site (SequenceAverages.N0 S) → Matˣ),
        AnalyticAt ℂ Ff c.A'X ∧ (∀ x, AnalyticAt ℂ (fun A₁ => ((Tf A₁ x : Matˣ) : Mat)) c.A'X) ∧
        ∀ᶠ A₁ in 𝓝 c.A'X, ∀ (α₀' α₁' : ℝ) (q₁ : PairOn (N := N) S Z) (c₁ : SpaceChoice hG S n Q hn hmc hRS Y q₁ α₀' α₁'),
          c₁.Ux = c.Ux → c₁.A'X = A₁ → 0 ≤ α₀' →
          ∃ c₂ : SpaceChoice hG S n Q hn hmc hRS Y q₁ α₀' α₁', c₂.Ux = c₁.Ux ∧ c₂.A'X = c₁.A'X ∧ c₂.K = c₁.K ∧
            c₂.ψ = c₁.ψ ∧ c₂.p = c₁.p ∧ chartReal S n Q hn hmc hRS Y c₂.chart = chartReal S n Q hn hmc hRS Y c.chart ∧
            chartField S n Q hn hmc hRS Y c₂.chart = Ff A₁ ∧
            ∀ (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw),
              chartTransport S n mw hmw' hC Q hn hmc hRS Y c₂.chart = Tf A₁ := by
  have hh : 1 ≤ hS R₀ := by change 1 ≤ (R₀.L - 1) / 2; omega
  obtain ⟨cdl, Cdl, hcdl, -, HL⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cD, hcD, HD⟩ := supported_data_analyticAt G hG hGc (hS R₀) hh
  obtain ⟨cB, KB, hcB, hKB, HB⟩ := supportDeviation_bound_lieC G hG hGc (hS R₀) hh
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (min cdl cD) (min cB (Real.log 2 / (2 * (KB + 1)))),
    lt_min (lt_min hcdl hcD) (lt_min hcB (div_pos hlog (by linarith only [hKB]))), ?_⟩
  intro S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ Z Y hYZ hY α₀ α₁ hα₀ hα₁ hsm q c
  have hsm1 := hsm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsm2 := hsm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsm3 := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm4 := hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    obtain ⟨-, -, e, -⟩ := hSame
    obtain ⟨-, -, h, -⟩ := hP₀
    rw [e]; omega
  obtain ⟨hcol, hRM, hmT, hmM2⟩ := layerPair_TY_facts S n Q hn hRS hmc hMQ Y hY _ (layerSupport_self _ _) hR₂2 hϱ
  obtain ⟨hUG, hA'l, hPl, hA0, hrepc⟩ := rep_layer_hyps_S S Q n hn hmc hRS hYZ hα₀.le c.rep
  obtain ⟨hPl', hA0'⟩ := layerPair_hyps S n Q hn hRS hmc Y Y _ _ α₀ α₁ hPl hA0
  have hTh : hS (TY) = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨sD0, sD1⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsm2
  obtain ⟨sB0, sB1⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsm3
  obtain ⟨-, sL1⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsm4
  have hK2 : KB * ((S.L : ℝ) * α₁) < Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_left sL1 hKB
    have h2 : KB * (Real.log 2 / (2 * (KB + 1))) ≤ Real.log 2 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [hKB]) two_pos]
      have := mul_nonneg hlog.le (show (0 : ℝ) ≤ 1 from zero_le_one)
      linarith only [this]
    linarith only [h1, h2, hlog]
  have hDan := HD _ hTh hmT _ hcol hRM _ hUG _ hA'l α₀ α₁ hα₀.le hα₁ sD0 sD1 hPl' hA0'
  obtain ⟨-, -, hBlie⟩ := HB (SY) Q.P Q.m₁_le Y hTh hcol hRM hmT _ hUG _ hA'l α₀ α₁ hα₀.le hα₁ sB0 sB1 hK2 hPl' hA0'
  have hV : restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (pairConfig S q) = supportMove _ _ := funext fun b => (hrepc b).symm
  obtain ⟨-, hL2⟩ := (HL S n Q hSL hSame hϱ hn hΩ2 hRS hmc hMQ Y hY _ (layerSupport_self _ _) α₀ α₁ hα₀ hα₁ hsm1 _ _ _ hUG hA'l hV hPl hA0).1
  obtain ⟨-, hTan, -⟩ := hL2 c.chart
  have hBan := chart_deviation_analyticAt c.chart _ hV hDan
  have hFan := chart_field_analyticAt c.chart _ hV (hV ▸ hBlie) hBan
  -- the restriction of the forms to the bonds of `Y`
  have hR : AnalyticAt ℂ (fun A₁ : XBonds S Z → Mat => fun b : supportBondSet (TY) (SeqDom.ef (TY) ⁻¹' Y) => formValue S Z A₁ b.val.1 b.val.2) c.A'X := by
    refine analyticAt_pi_iff.2 fun b => ?_
    have hb : (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S Z) := ⟨hYZ b.2.1, hYZ b.2.2⟩
    have e : (fun A₁ : XBonds S Z → Mat => formValue S Z A₁ b.val.1 b.val.2) = fun A₁ => A₁ ⟨_, hb⟩ :=
      funext fun A₁ => dite_eq_left hb
    rw [e]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S Z => Mat) ⟨_, hb⟩).analyticAt _
  refine ⟨fun A₁ => c.chart.fieldAt (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux))
      fun b => formValue S Z A₁ b.val.1 b.val.2),
    fun A₁ => c.chart.transportAt (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux))
      fun b => formValue S Z A₁ b.val.1 b.val.2),
    hFan.comp_of_eq hR rfl, fun x => (hTan x).comp_of_eq hR rfl, ?_⟩
  -- the deviation is defined and small near `A'`
  have hdef := c.chart.defined
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = Q.P.C_d * c.chart.ε₁ := ⟨_, rfl⟩
  have hsma := c.chart.small.trans_eq he₁.symm
  rw [hV] at hdef hsma
  have hev1 := (hBan.continuousAt.norm.eventually_lt continuousAt_const hsma)
  have hev2 : ∀ᶠ A'' in 𝓝 (fun b : supportBondSet (TY) (SeqDom.ef (TY) ⁻¹' Y) => formValue S Z c.A'X b.val.1 b.val.2),
      SupportDeviationDefined hG (SY) Q.P Q.m₁_le Y
        (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux)) (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux)) A'') := by
    unfold SupportDeviationDefined
    refine Filter.eventually_all.2 fun cb => Filter.eventually_imp_distrib_left.2 fun hcb => ?_
    have hM : ContinuousAt (fun A'' => supportDeviationMatrix hG (SY) Q.P
        Q.m₁_le Y (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux)) (supportMove (restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (supportedConfigValue S (fineSet S Z) c.Ux)) A'') cb)
        (fun b => formValue S Z c.A'X b.val.1 b.val.2) := by
      unfold supportDeviationMatrix
      exact ((hDan cb).mul analyticAt_const).continuousAt
    exact (hM.eventually ((upperHemicontinuous_spectrum (𝕜 := ℂ) (A := Mat)).upperHemicontinuousAt _ _
      (Complex.isOpen_slitPlane.mem_nhdsSet.2 (hdef cb hcb)))).mono fun _ h => subset_of_mem_nhdsSet h
  filter_upwards [hR.continuousAt.eventually (hev1.and hev2)] with A₁ hA₁ α₀' α₁' q₁ c₁ hU₁ hA₁' hα₀'
  obtain ⟨-, -, -, -, hrep₁⟩ := rep_layer_hyps_S S Q n hn hmc hRS hYZ hα₀' c₁.rep
  have hV₁ : restrictSupport (TY) (SeqDom.ef (TY) ⁻¹' Y) (pairConfig S q₁) = supportMove _ _ :=
    funext fun b => (hrep₁ b).symm
  obtain ⟨U₁, A₁₁, rep₁, box₁, K₁, ψ₁, p₁, div₁, skew₁, d₁⟩ := c₁
  subst hU₁ hA₁'
  refine ⟨⟨c.Ux, A₁₁, rep₁, box₁, K₁, ψ₁, p₁, div₁, skew₁, c.chart.retarget (hV₁ ▸ hA₁.2) (hV₁ ▸ he₁ ▸ hA₁.1)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, congrArg c.chart.fieldAt hV₁, fun mw hmw' hC => congrArg c.chart.transportAt hV₁⟩

end RetainedUnit
end CoreLean

end
