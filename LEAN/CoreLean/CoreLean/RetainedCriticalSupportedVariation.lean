module

public import CoreLean.RetainedCriticalVariation
public import CoreLean.RetainedVariationalSupportedCritical
public import CoreLean.RetainedVariationalMinimum
public import CoreLean.RetainedCubePairOperatorLocality
public import CoreLean.RetainedDivergenceFixedAdjointInput

@[expose] public section

/-! The fixed-data first variation on a supported Dirichlet domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete ConcretePairing
  RetainedGauge BlockFormDirichlet LayerBump WalkLocal SFBounds CompressedInverse Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" S "," hG "]" => lieForms (n := SequenceAverages.N0 S) hG

omit [NeZero N] in
/-- A form in the compressed Dirichlet range vanishes on the exterior bonds. -/
theorem retained_critical_projection_zero_off (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (A : Forms[S]) (hP : piF1 hG W A = A) :
    ∀ μ x, x ∉ bondsOf W μ → A μ x = 0 := by
  intro μ x hx
  have H := congrFun (congrFun hP μ) x
  change (bondsOf W μ).indicator (fun y => piProj hG (A μ y)) x = A μ x at H
  rwa [Set.indicator_of_notMem hx,eq_comm] at H

/-- An identically zero full layer average forces the real variation
to be supported, since a scale-zero row reads its own fine bond. -/
theorem retained_supported_kernel_form (S : SeqDom) (G : GaugeGroup N) (W : Set Fine[S])
    (hW : SupportCollar S W) (U : Cfg[S]) (A : Forms[S]) (hA : ∀ μ x, A μ x ∈ G.lie)
    (hQ : Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A = 0) :
    IsSupportedRealForm S G W A := by
  refine ⟨hA,?_⟩
  intro μ x hx
  have hOut : (μ,x) ∉ supportInteriorBonds S := fun h => hx (support_active_subset S hW h)
  rw [←support_Qseq_exterior S U A μ x hOut,hQ]
  rfl

private theorem action_derivative_zero_of_real (f : ℝ → ℂ) {z : ℂ}
    (hd : HasDerivAt f z 0) (hre : z.re = 0) (him : ∀ᶠ t in 𝓝 0, (f t).im = 0) : z = 0 := by
  have hi : HasDerivAt (fun t : ℝ => (f t).im) z.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hd₀ : HasDerivAt (fun _ : ℝ => (0 : ℝ)) z.im 0 :=
    hi.congr_of_eventuallyEq (him.mono (fun _ ht => ht.symm))
  exact Complex.ext hre (hd₀.unique (hasDerivAt_const 0 (0 : ℝ)))

/-- Supported stationarity annihilates the ambient action derivative
of a real fibre curve whose inactive bonds are fixed. -/
theorem retained_supported_action_derivative_zero (S : SeqDom) (G : GaugeGroup N)
    (W : Set Fine[S]) (hW : SupportCollar S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (U : Cfg[S]) (Γ : ℝ → Cfg[S]) (h₀ : Γ 0 = U)
    (hΓ : ∀ b : supportBondSet S W, ContDiffAt ℝ 1 (fun t => (restrictSupport S W (Γ t) b : Mat)) 0)
    (hStat : StationaryInSupportedDataFibre S G W (restrictSupport S W U))
    (hReal : ∀ᶠ t : ℝ in 𝓝 0, LatticeKappa.IsGField G (Γ t))
    (hData : ∀ᶠ t : ℝ in 𝓝 0, ∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S (Γ t) c = layerData S U c)
    (hOff : ∀ᶠ t : ℝ in 𝓝 0, ∀ μ x, (μ,x) ∉ supportInteriorBonds S → Γ t μ x = U μ x)
    {z : ℂ} (hDer : HasDerivAt (fun t : ℝ => action (Γ t)) z 0) : z = 0 := by
  let ΓW (t : ℝ) := restrictSupport S W (Γ t)
  have hLayer (V : Cfg[S]) (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
      layerData S (supportedConfigValue S W (restrictSupport S W V)) c = layerData S V c :=
    support_layerData_local S hW hRM _ V (fun i x hx => support_config_value_on S W V i x hx) c hc
  have hFibre : ∀ᶠ t : ℝ in 𝓝 0, (∀ b, ΓW t b ∈ G.carrier) ∧
      ΓW t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W (restrictSupport S W U))) := by
    filter_upwards [hReal,hData] with t hG tData
    refine ⟨fun b => hG b.val.1 b.val.2,?_⟩
    intro c hc
    exact (hLayer (Γ t) c hc).trans ((tData c hc).trans (hLayer U c hc).symm)
  have hStat₀ := hStat ΓW (congrArg (restrictSupport S W) h₀) hΓ hFibre
  have hRe : HasDerivAt (fun t : ℝ => (action (Γ t)).re) z.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hDer
  let offset := (action U).re - supportAction S W (restrictSupport S W U)
  have hDerW : HasDerivAt (fun t : ℝ => supportAction S W (ΓW t)) z.re 0 := by
    refine (hRe.sub_const offset).congr_of_eventuallyEq ?_
    filter_upwards [hOff] with t ht
    have H := supportAction_offset_of_eq_off_active S hW U (Γ t) ht
    change supportAction S W (restrictSupport S W (Γ t)) = (action (Γ t)).re - offset
    linarith only [H]
  have hzRe : z.re = 0 := hDerW.deriv.symm.trans hStat₀
  exact action_derivative_zero_of_real _ hDer hzRe (hReal.mono (fun _ hG => action_im_zero_of_real S G hG))

/-- Gauge covariance of stationarity on the physical data fibre of a support. -/
theorem retained_supported_stationary_gauge (S : SeqDom) (G : GaugeGroup N) (W : Set Fine[S])
    (hW : SupportCollar S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg[S])
    (u : Fine[S] → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hStat : StationaryInSupportedDataFibre S G W (restrictSupport S W U)) :
    StationaryInSupportedDataFibre S G W (restrictSupport S W (U.gauge u)) := by
  intro Γ hΓ₀ hΓ hFibre
  let v : Fine[S] → Matˣ := fun x => (u x)⁻¹
  let lift : SupportedConfig S W N → Cfg[S] := supportedConfigValue S W
  let Φ (t : ℝ) := restrictSupport S W ((lift (Γ t)).gauge v)
  have hv (x : Fine[S]) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
  have hPhi₀ : Φ 0 = restrictSupport S W U := by
    let V := lift (restrictSupport S W (U.gauge u))
    have hV : restrictSupport S W (V.gauge v) = restrictSupport S W ((U.gauge u).gauge v) := by
      funext b
      simp only [restrictSupport,Config.gauge,V,lift,support_config_value_on S W (U.gauge u) _ _ b.property]
    change restrictSupport S W ((lift (Γ 0)).gauge v) = restrictSupport S W U
    rw [hΓ₀]
    exact hV.trans (congrArg (restrictSupport S W) (RelativeAverage.gauge_gauge_inv U u))
  have hΦ (b : supportBondSet S W) : ContDiffAt ℝ 1 (fun t => (Φ t b : Mat)) 0 := by
    have hL : ContDiffAt ℝ 1 (fun _ : ℝ => (v b.val.2 : Mat)) 0 := contDiffAt_const
    have hR : ContDiffAt ℝ 1 (fun _ : ℝ => (((v (b.val.2+unit _ b.val.1))⁻¹ : Matˣ) : Mat)) 0 :=
      contDiffAt_const
    have hVal (t : ℝ) : (Φ t b : Mat) = (v b.val.2 : Mat) * (Γ t b : Mat) *
        (((v (b.val.2+unit _ b.val.1))⁻¹ : Matˣ) : Mat) := by
      change (((lift (Γ t)).gauge v b.val.1 b.val.2 : Matˣ) : Mat) = _
      rw [Config.gauge,Units.val_mul,Units.val_mul]
      have H := support_config_restrict S W (Γ t)
      change restrictSupport S W (lift (Γ t)) = Γ t at H
      have hEval : lift (Γ t) b.val.1 b.val.2 = Γ t b := congrFun H b
      rw [hEval]
    have he : (fun t => (Φ t b : Mat)) = fun t => (v b.val.2 : Mat) * (Γ t b : Mat) *
        (((v (b.val.2+unit _ b.val.1))⁻¹ : Matˣ) : Mat) := funext hVal
    rw [he]
    exact (hL.mul (hΓ b)).mul hR
  have hLayer (X : Cfg[S]) (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
      layerData S (lift (restrictSupport S W X)) c = layerData S X c :=
    support_layerData_local S hW hRM _ X (fun i x hx => support_config_value_on S W X i x hx) c hc
  have hΦFibre : ∀ᶠ t : ℝ in 𝓝 0, (∀ b, Φ t b ∈ G.carrier) ∧
      Φ t ∈ SupportedDataFibre S W (layerData S (lift (restrictSupport S W U))) := by
    filter_upwards [hFibre] with t ht
    have hG : LatticeKappa.IsGField G (lift (Γ t)) := supportedConfigValue_isGField S G W (Γ t) ht.1
    refine ⟨fun b => G.carrier.mul_mem (G.carrier.mul_mem (hv _) (hG _ _)) (G.carrier.inv_mem (hv _)),?_⟩
    intro c hc
    have hData : layerData S ((lift (Γ t)).gauge v) c =
        layerData S ((lift (restrictSupport S W (U.gauge u))).gauge v) c := by
      rw [layerData_gauge,layerData_gauge]
      unfold gaugeLayerData
      rw [ht.2 c hc]
    have hBase : layerData S ((lift (restrictSupport S W (U.gauge u))).gauge v) c = layerData S U c := by
      calc
        _ = gaugeLayerData S (layerData S (lift (restrictSupport S W (U.gauge u)))) v c :=
          congrFun (layerData_gauge S _ v) c
        _ = gaugeLayerData S (layerData S (U.gauge u)) v c := by
          unfold gaugeLayerData
          rw [hLayer (U.gauge u) c hc]
        _ = _ := by rw [←layerData_gauge,RelativeAverage.gauge_gauge_inv U u]
    exact (hLayer ((lift (Γ t)).gauge v) c hc).trans (hData.trans (hBase.trans (hLayer U c hc).symm))
  have hAction : (fun t => supportAction S W (Φ t)) = fun t => supportAction S W (Γ t) := by
    funext t
    exact (supportAction_gauge S W (lift (Γ t)) v).trans
      (congrArg (supportAction S W) (support_config_restrict S W (Γ t)))
  exact hAction ▸ hStat Φ hPhi₀ hΦ hΦFibre

/-- The physical relative average agrees with the chart based on the
restriction to the support, on each retained row. -/
theorem retained_relativeAverage_continuation_on_support (S : SeqDom) (W : Set Fine[S])
    (hW : SupportCollar S W) (hWide : WideDom S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Cfg[S]) (A : Forms[S]) (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
    relativeAverage S (supportedConfigValue S W (restrictSupport S W U)) A c = relativeAverage S U A c := by
  let V := supportedConfigValue S W (restrictSupport S W U)
  have hB (μ : Fin 4) (x : Fine[S]) (hx : x ∈ bondsOf W μ) : V μ x = U μ x :=
    support_config_value_on S W U μ x hx
  have hQ := support_Qseq_local S hW hRM V U hB A c hc
  have hR := retained_pair_relative_average_locality W V U hWide (by exact_mod_cast hRM) hn
    (fun μ x hx hy => hB μ x ⟨hx,hy⟩) c
  have hL : RemainderLink.Lseq S (fun _ => True) (fun W => LogM (W : Mat)) V c A =
      RemainderLink.Lseq S (fun _ => True) (fun W => LogM (W : Mat)) U c A := by
    rw [RemainderLink.Lseq_apply,RemainderLink.Lseq_apply,hQ]
  change relativeAverage S V A c = relativeAverage S U A c
  simp only [relativeAverage,RemainderLink.Cseq,hR,hQ,hL]

omit [NeZero N] in
/-- Equal relative data fix the off-active entries of two supported forms. -/
theorem supported_relative_average_eq_off_active (S : SeqDom) (G : GaugeGroup N)
    (W : Set Fine[S]) (U : Cfg[S]) (A B : Forms[S]) (hA : IsSupportedRealForm S G W A)
    (hB : IsSupportedRealForm S G W B)
    (hEq : ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U A c = relativeAverage S U B c)
    (μ : Fin 4) (x : Fine[S]) (hx : (μ,x) ∉ supportInteriorBonds S) : A μ x = B μ x := by
  by_cases hxW : x ∈ bondsOf W μ
  · let c := supportZeroBond S μ x hx
    have hc : c ∈ retainedLayerBonds S (S.ef '' W) := by
      apply (support_zero_row_retained S c rfl).mpr
      change crd S 0 (S.ef x) ∈ bondsOf W μ
      rwa [crd_zero_emb]
    have H := hEq c hc
    rw [relativeAverage_scale_zero U A c rfl,relativeAverage_scale_zero U B c rfl] at H
    change A μ (crd S 0 (S.ef x)) = B μ (crd S 0 (S.ef x)) at H
    rwa [crd_zero_emb] at H
  · rw [hA.2 μ x hxW,hB.2 μ x hxW]

/-- The physical fixed-data variation gives the kernel equation on the
actual support at the linearising transform of a critical field. -/
theorem retained_critical_supported_kernel_variation (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (hU : LatticeKappa.IsGField G U)
    {a₃ ρ ε : ℝ} (hρ : ρ ≤ a₃) (D : Forms[S] → retainedLayerBonds S ΩD → Mat)
    (A δ : Lie[S,hG])
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (hn : ∀ l, 4*hS S+4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) :
    let W := S.ef ⁻¹' ΩD
    let U_W := restrictSupport S W U
    let V := supportedConfigValue S W U_W
    let J := current (aC S) hG U
    let T (B : Forms[S]) := B - retainedLinearisingHpi hG ΩD U J (D B)
    let Q := retainedLinearisingAverage ΩD U
    let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[S,hG] => retainedPotential hG ΩD U J D X.val) A
    SupportCollar S W → WideDom S W →
    IsSupportedRealForm S G W A.val → IsSupportedRealForm S G W δ.val → Q δ.val = 0 →
    landauValueNorm (S := S) (fun _ => 1) (-1) A.val < ρ →
    SupportedConstraintChart hG S W U_W ε → AnalyticAt ℂ T A.val →
    (∀ B : Forms[S], IsSupportedRealForm S G W B → landauValueNorm (S := S) (fun _ => 1) (-1) B < ρ →
      IsSupportedRealForm S G W (T B) ∧ (∀ μ x, vectorBlockSpacing S x * ‖T B μ x‖ < ε) ∧
      retainedLinearisingConstraint ΩD U (T B) = Q B) →
    StationaryInSupportedDataFibre S G W (restrictSupport S W (constraintChartMove S V (T A.val))) →
    RetainedFunctionalAtBackground hG ΩD U J a₃ D →
    AnalyticAt ℂ (fun X : Lie[S,hG] => retainedPotential hG ΩD U J D X.val) A →
    pairForm1 (aC S) A.val (Δ δ.val) = pairForm1 (aC S) δ.val (Δ A.val) →
    pairForm1 (aC S) δ.val (J + Δ A.val + N₀) = 0 := by
  intro W U_W V J T Q Δ N₀ hW hWide hA hδ hQ hAt hChart hTA hT hStation hFunc hN hSym
  let L (t : ℂ) := A.val + t • δ.val
  let Ψ (t : ℝ) := restrictSupport S W (constraintChartMove S V (T (L t)))
  let M (t : ℝ) := AverageHolo.moveC U (aC S • T (L t))
  let z := pairForm1 (aC S) δ.val (J + Δ A.val + N₀)
  have hL₀ : L 0 = A.val := by simp [L]
  have hL : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, landauValueNorm (S := S) (fun _ => 1) (-1) (L t) < ρ := by
    have hF : ContinuousAt (fun t : ℂ => retainedLinearisingFineScale S (L t)) (0 : ℂ) :=
      (retainedLinearisingFineScale S).continuous.continuousAt.comp hL.continuousAt
    have hR : ContinuousAt (fun t : ℝ => ‖retainedLinearisingFineScale S (L t)‖) 0 :=
      (hF.comp_of_eq Complex.ofRealCLM.continuous.continuousAt Complex.ofReal_zero).norm
    have h0 : ‖retainedLinearisingFineScale S (L (0 : ℝ))‖ < ρ := by
      rw [Complex.ofReal_zero,hL₀,retainedLinearisingFineScale_norm]
      exact hAt
    exact (hR.eventually_lt continuousAt_const h0).mono fun t ht =>
      (retainedLinearisingFineScale_norm (L t)) ▸ ht
  have hLreal (t : ℝ) : IsSupportedRealForm S G W (L t) := by
    refine ⟨fun μ x => hG.add_mem _ (hA.1 μ x) _ (G.smul_mem_lie (hδ.1 μ x) t),?_⟩
    intro μ x hx
    simp only [L,Pi.add_apply,Pi.smul_apply,hA.2 μ x hx,hδ.2 μ x hx,smul_zero,add_zero]
  have h₀ := hT A.val hA hAt
  have hId (t : ℝ) (ht : landauValueNorm (S := S) (fun _ => 1) (-1) (L t) < ρ)
      (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W)) :
      relativeAverage S U (T (L t)) c = relativeAverage S U (T A.val) c := by
    have hRet : c ∈ retainedLayerBonds S ΩD :=
      ⟨Set.image_preimage_subset _ _ hc.1,Set.image_preimage_subset _ _ hc.2⟩
    have hLin : Q (L t) = Q A.val := by
      change Q (A.val + (t : ℂ) • δ.val) = Q A.val
      rw [map_add,map_smul,hQ,smul_zero,add_zero]
    have he := ((hT (L t) (hLreal t) ht).2.2.trans (hLin.trans h₀.2.2.symm))
    exact congrFun he ⟨c,hRet⟩
  have hΨ₀ : Ψ 0 = restrictSupport S W (constraintChartMove S V (T A.val)) := by
    simp only [Ψ,Complex.ofReal_zero,hL₀]
  have hΨ (b : supportBondSet S W) : ContDiffAt ℝ 1 (fun t => (Ψ t b : Mat)) 0 := by
    obtain ⟨_,_,_,_,_,hAnalytic,_⟩ := hChart.representative (T A.val) h₀.1 h₀.2.1
    have hC : AnalyticAt ℂ (fun t => (constraintChartMove S V (T (L t)) b.val.1 b.val.2 : Mat)) 0 :=
      (hAnalytic b).comp_of_eq (hTA.comp_of_eq hL hL₀) (congrArg T hL₀)
    have hc : ContDiffAt ℂ 1 (fun t : ℂ => (constraintChartMove S V (T (L t)) b.val.1 b.val.2 : Mat)) 0 :=
      hC.contDiffAt
    have hReal : ContDiffAt ℝ 1 (fun t : ℂ => (constraintChartMove S V (T (L t)) b.val.1 b.val.2 : Mat))
        (Complex.ofRealCLM (0 : ℝ)) := hc.restrict_scalars ℝ
    exact hReal.comp 0 Complex.ofRealCLM.contDiff.contDiffAt
  have hΨfibre : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ b, Ψ t b ∈ G.carrier) ∧
      Ψ t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W
        (restrictSupport S W (constraintChartMove S V (T A.val))))) := by
    filter_upwards [hNear] with t ht
    have H := hT (L t) (hLreal t) ht
    have hΓ := (hChart.representative (T (L t)) H.1 H.2.1).1
    refine ⟨fun b => hΓ b.val.1 b.val.2,?_⟩
    apply (hChart.data_iff (T (L t)) (T A.val) H.1 h₀.1 H.2.1 h₀.2.1).mpr
    intro c hc
    exact (retained_relativeAverage_continuation_on_support S W hW hWide hRM hn U (T (L t)) c hc).trans
      ((hId t ht c hc).trans (retained_relativeAverage_continuation_on_support S W hW hWide hRM hn U (T A.val) c hc).symm)
  have hStat := hStation Ψ hΨ₀ hΨ hΨfibre
  have hDer : HasDerivAt (fun t : ℝ => action (M t)) z 0 := by
    have H := retained_critical_moved_action_first_variation hG ΩD U D A δ (hAt.trans_le hρ) hFunc hN hSym
    have hM (B : Forms[S]) : AverageHolo.moveC U (aC S • B) = expMul (aC S) B U := by
      funext μ x
      simp only [AverageHolo.moveC,expMul,Pi.smul_apply,smul_smul]
    exact H.congr_of_eventuallyEq (Eventually.of_forall (fun t => congrArg action (hM (T (L t)))))
  have hRealDer : HasDerivAt (fun t : ℝ => (action (M t)).re) z.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hDer
  let offset := (action (M 0)).re - supportAction S W (restrictSupport S W (M 0))
  have hSupportDer : HasDerivAt (fun t : ℝ => supportAction S W (Ψ t)) z.re 0 := by
    refine (hRealDer.sub_const offset).congr_of_eventuallyEq ?_
    filter_upwards [hNear] with t ht
    have H := hT (L t) (hLreal t) ht
    have hMoveOff (μ : Fin 4) (x : Fine[S]) (hx : (μ,x) ∉ supportInteriorBonds S) : M t μ x = M 0 μ x := by
      have he := supported_relative_average_eq_off_active S G W U (T (L t)) (T A.val) H.1 h₀.1 (hId t ht) μ x hx
      simp only [M,Complex.ofReal_zero,hL₀,AverageHolo.moveC,Pi.smul_apply,he]
    have hOffset := supportAction_offset_of_eq_off_active S hW (M 0) (M t) hMoveOff
    have hMoveEq : restrictSupport S W (AverageHolo.moveC V (aC S • T (L t))) = restrictSupport S W (M t) := by
      funext b
      change expU (Complex.I • (aC S • T (L t) b.val.1 b.val.2)) * V b.val.1 b.val.2 =
        expU (Complex.I • (aC S • T (L t) b.val.1 b.val.2)) * U b.val.1 b.val.2
      have hB : V b.val.1 b.val.2 = U b.val.1 b.val.2 :=
        support_config_value_on S W U b.val.1 b.val.2 b.property
      rw [hB]
    have hAct := (hChart.representative (T (L t)) H.1 H.2.1).2.2.2.2.2.2
    have hActEq : supportAction S W (Ψ t) = supportAction S W (restrictSupport S W (M t)) :=
      hAct.trans (congrArg (supportAction S W) hMoveEq)
    change supportAction S W (Ψ t) = (action (M t)).re - offset
    linarith only [hOffset,hActEq]
  apply action_derivative_zero_of_real _ hDer (hSupportDer.deriv.symm.trans hStat)
  filter_upwards [hNear] with t ht
  apply action_im_zero_of_real S G
  intro μ x
  exact G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie ((hT (L t) (hLreal t) ht).1.1 μ x) (a0 S)))
    (hU μ x)

/-- The real inverse of the linearising transform on the given support,
with the same Landau constraint and relative data. -/
theorem retained_critical_real_preimage_on_domain (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) {r θ C₅ : ℝ}
    (D : Forms[S] → retainedLayerBonds S ΩD → Mat) (A : Forms[S]) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let K := retainedFunctionalGauge hG ΩD U
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 →
    landauValueNorm (S := S) (fun _ => 1) (-1) A ≤ r/4 →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) →
    (∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    K ∘ₗ H = 0 →
    ∃ B : Forms[S], P B = B ∧ (∀ μ x, B μ x ∈ G.lie) ∧ B - H (D B) = A ∧ K B = 0 ∧
      retainedLinearisingAverage ΩD U B = retainedLinearisingConstraint ΩD U A ∧
      landauValueNorm (S := S) (fun _ => 1) (-1) B ≤ 2*landauValueNorm (S := S) (fun _ => 1) (-1) A ∧
      landauFieldNorm U (fun _ => 1) B ≤ 2*landauFieldNorm U (fun _ => 1) A := by
  intro P J H K hLin hPA hA hGauge hSize hH hRealC hKH
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms[S])) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' ΩD) (0 : Forms[S]) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc,RelativeAverage.moveC_zero]
  have hPre := hLin.2.2.2.2.1
  dsimp only at hPre
  rw [hMove] at hPre
  obtain ⟨B,hB,hBr,hTB,hBv,hBn⟩ := hPre A (fun μ x => G.lie_subset_lieC (hA μ x)) hSize
  have hTransform : B - H (D B) = A := hTB
  have heq := hLin.1
  dsimp only at heq
  rw [hMove] at heq
  have hDB := (heq B hB hBr).2.2.1
  change D B = retainedConstraintRemainder ΩD U (B - H (D B)) at hDB
  have hIdentity := hLin.2.2.1
  dsimp only at hIdentity
  rw [hMove] at hIdentity
  have hQ := (hIdentity B hB hBr).1
  change retainedLinearisingConstraint ΩD U (B - H (D B)) = retainedLinearisingAverage ΩD U B at hQ
  rw [hTransform] at hDB hQ
  have hR : B - H (retainedConstraintRemainder ΩD U A) = A := by
    rw [← hDB]
    exact hTransform
  obtain ⟨hRealB,_,hGB⟩ := retained_real_preimage_of_remainder hG ΩD U J A B hA hH hRealC hR hQ.symm
  have hPB : P B = B := by
    have hBsum := (sub_eq_iff_eq_add).1 hTransform
    rw [hBsum,map_add,hPA]
    exact congrArg (fun W => A + W) (retainedDivergence_Hpi_supported hG ΩD U J (D B))
  exact ⟨B,hPB,hRealB,hTransform,hGB hGauge hKH,hQ.symm,hBv,hBn⟩

/-- Recover the actual zero-map reconstruction from the kernel
variation equation of a supported small real critical configuration. -/
theorem retained_critical_supported_converse_of_variation (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) {r θ C₅ a a₄ B_H q : ℝ} (hBH : 0 ≤ B_H) (hq : 0 ≤ q)
    (ha₃ : a ≤ r/4) (ha₄ : (2+2*q*B_H)*a ≤ a₄)
    (D : Forms[S] → retainedLayerBonds S ΩD → Mat) (F₀ : Lie[S,hG] → Forms[S]) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let H₀ := dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
    let K := retainedFunctionalGauge hG ΩD U
    let Q := Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U
    let Δₐ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let Gc := dirichletGcOperator hG ΩD U J
    let Δ := hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[S,hG] => retainedPotential hG ΩD U J D X.val)
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) → K ∘ₗ H = 0 →
    (∀ A : Forms[S], P A = A → (∀ μ x, A μ x ∈ G.lie) →
      landauValueNorm (S := S) (fun _ => 1) (-1) A ≤ a → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie) →
    (∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) → ∀ c, Q A c ∈ G.lie) →
    (∀ A : Forms[S], P A = A → ∀ c : retainedLayerBonds S ΩD, Q A c.val ∈ G.lieC) →
    (∀ A : Forms[S], retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLinearisingAverage ΩD U A) ≤
      q*landauValueNorm (S := S) (fun _ => 1) (-1) A) →
    (∀ ν, (∀ c, ν c ∈ G.lieC) → landauFieldNorm U (fun _ => 1) (H₀ ν) ≤
      B_H*retainedLinearisingLayerNorm ΩD (fun _ => 1) ν) →
    (∀ B : Lie[S,hG], landauFieldNorm U (fun _ => 1) B.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D B) (F₀ B)) →
    IsUnit (ckern P Δₐ) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U (cinv P Δₐ))) →
    IsUnit (ckern P Gc) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U (cinv P Gc))) →
    (∀ B : Forms[S], P B = B → (∀ μ x, B μ x ∈ G.lie) → landauFieldNorm U (fun _ => 1) B ≤ 2*a →
      SupportedCriticalField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD)
        (AverageHolo.moveC U (aC S • (B - H (D B))))) →
      ∀ δ : Forms[S], (∀ μ x, δ μ x ∈ G.lie) → Q δ = 0 →
        pairForm1 (aC S) δ (J + Δ B + N₀ (retainedLieProjection hG B)) = 0) →
    ∀ A : Forms[S], P A = A → (∀ μ x, A μ x ∈ G.lie) → K A = 0 → landauFieldNorm U (fun _ => 1) A ≤ a →
      SupportedCriticalField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) (AverageHolo.moveC U (aC S • A))) →
      A = retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀ (retainedLinearisingConstraint ΩD U A) := by
  intro P J H H₀ K Q Δₐ Gc Δ N₀ hLin hH hKH hC hQreal hQ hQbound hLift hFixed hUF hLF hUT hLT
    hVariation A hPA hA hGauge hSize hCrit
  have hV : landauValueNorm (S := S) (fun _ => 1) (-1) A ≤ a := (le_max_left _ _).trans hSize
  obtain ⟨B,hPB,hB,hTB,hGB,hQB,hBV,hBN⟩ := retained_critical_real_preimage_on_domain S hG ΩD U D A hLin
    hPA hA hGauge (hV.trans ha₃) hH (hC A hPA hA hV) hKH
  have hBN' : landauFieldNorm U (fun _ => 1) B ≤ 2*a :=
    hBN.trans (mul_le_mul_of_nonneg_left hSize (by norm_num))
  have hBV' : landauValueNorm (S := S) (fun _ => 1) (-1) B ≤ 2*a :=
    hBV.trans (mul_le_mul_of_nonneg_left hV (by norm_num))
  have hBCrit : SupportedCriticalField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD)
      (AverageHolo.moveC U (aC S • (B - H (D B))))) := by rwa [hTB]
  have hOff (X : Forms[S]) (hX : P X = X) (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : Q X c = 0 :=
    retained_landau_Qseq_zero_off_layer hG ΩD hRM hWide U X hX c hc
  obtain ⟨hPB₀,hPW,hMap⟩ := retained_critical_fixed_map_of_variation_on_domain hG ΩD U hOff D B hPB hGB
    hQreal hQ hUF hLF hUT hLT (hVariation B hPB hB hBN' hBCrit)
  let b := retainedLinearisingAverage ΩD U B
  let B₀ := H₀ b
  let W := B - B₀
  let Bₗ := retainedLieProjection hG B₀
  let Wₗ := retainedLieProjection hG W
  let n := landauFieldNorm U (fun _ => 1)
  have ha : 0 ≤ a := (landauFieldNorm_nonneg U _ (fun _ => zero_le_one) A).trans hSize
  have hnb : retainedLinearisingLayerNorm ΩD (fun _ => 1) b ≤ 2*q*a :=
    (hQbound B).trans ((mul_le_mul_of_nonneg_left hBV' hq).trans_eq (by ring))
  have hB₀ : n B₀ ≤ 2*q*B_H*a :=
    (hLift b (hQ B hPB)).trans ((mul_le_mul_of_nonneg_left hnb hBH).trans_eq (by ring))
  have hSum : 2*a+2*q*B_H*a = (2+2*q*B_H)*a := by ring
  have hB₀size : n B₀ ≤ a₄ :=
    hB₀.trans ((le_add_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)).trans (hSum.le.trans ha₄))
  have hWsize : n W ≤ a₄ :=
    (landauFieldNorm_sub_le U _ (fun _ => zero_le_one) B B₀).trans
      ((add_le_add hBN' hB₀).trans (hSum.le.trans ha₄))
  have hLieVal (X : Forms[S]) (hX : P X = X) : (retainedLieProjection hG X).val = X := by
    have hLie : X ∈ lieForms hG := fun i x => hX ▸ QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) X i x
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨X,hLie⟩)
  have hBl : Bₗ.val = B₀ := hLieVal B₀ hPB₀
  have hWl : Wₗ.val = W := hLieVal W hPW
  have hBall := hFixed Bₗ ((congrArg n hBl).trans_le hB₀size)
  have he := hBall.2.2.2.2.1 Wₗ ((congrArg n hWl).trans_le hWsize) (hMap.trans hWl.symm)
  have hW : W = F₀ Bₗ := hWl.symm.trans he
  have hBsum : F₀ Bₗ + B₀ = B := by rw [←hW,sub_add_cancel]
  change A = retainedDivergenceFixedSolution hG ΩD U J D F₀ H₀ (retainedLinearisingConstraint ΩD U A)
  rw [←hQB]
  change A = (F₀ Bₗ+B₀) - H (D (F₀ Bₗ+B₀))
  rw [hBsum,hTB]

end

end CoreLean.RetainedVariational
