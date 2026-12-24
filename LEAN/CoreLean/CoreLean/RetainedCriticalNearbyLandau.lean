module

public import CoreLean.RetainedCriticalSliceLift
public import CoreLean.RetainedLandauGaugeCorrectionAtZero
public import CoreLean.RetainedLandauGaugeConstraintFactory
public import CoreLean.RetainedVariationalNeighbourhood

@[expose] public section

/-! A nearby configuration in the physical fibre has a convergent
Landau representative with the same action and data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedVariational RetainedAxialRepresentative BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A

omit [NeZero N] in
private theorem critical_gauge_gauge (V : Cfg) (u v : Fine → GLN) :
    (V.gauge u).gauge v = V.gauge (fun x => v x * u x) := by
  funext i x
  simp only [Config.gauge, mul_inv_rev]
  group


/-- The full-sequence scalar correction with a residual on the actual Dirichlet domain. -/
theorem retained_critical_full_correction_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (A : Forms) (u : Fine → GLN) {β c_ap C_ap : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ c_ap)
    (hLie : ∀ i x, A i x ∈ G.lie) (hu : ∀ x, u x ∈ G.carrier)
    (hQ : ∀ j ≤ S.k, ∀ i x, S.ef x ∈ S.Ω j →
      let a := sp S.L S.k (min j (S.k - 1))
      a * ‖A i x‖ ≤ β ∧ ∀ ν, a ^ 2 * ‖Dfw (aC S) U ν (A i) x‖ ≤ β)
    (hUadm : RetainedGauge.Admissible S .mean U u)
    (hUax : InAxialGauge S .mean U ((AverageHolo.moveC U (aC S • A)).gauge u))
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) :
    ∃ lam : Scalars,
      let Z := correctedField S U A lam
      (∀ x, lam x ∈ G.lie) ∧ (∀ i x, Z i x ∈ G.lie) ∧
      RetainedGauge.Admissible S .mean U (fun x => u x * expU (Complex.I • lam x)) ∧
      (AverageHolo.moveC U (aC S • A)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) =
        AverageHolo.moveC U (aC S • Z) ∧
      InLandauGauge S hG ΩD U Z ∧
      ‖correctionDiamondMap S U lam‖ ≤ 2 *
        ‖correctionDiamondMap S U (correctionFixedPointMap S hG ΩD U A (admissibilityRemainder S U A) 0)‖ := by
  let T := S.truncate S.k
  let CfgT (R : SeqDom) := Config N (SequenceAverages.N0 R)
  let Dom (R : SeqDom) := Set (Tor (ellT R.L R.mT))
  let FormsT (R : SeqDom) := Form1 N (SequenceAverages.N0 R)
  let GaugeT (R : SeqDom) := Site (SequenceAverages.N0 R) → GLN
  let Adm (R : SeqDom) (V : CfgT R) (B : FormsT R) (v : GaugeT R) :=
    RetainedGauge.Admissible R .mean V v ∧ InAxialGauge R .mean V ((AverageHolo.moveC V (aC R • B)).gauge v)
  let Sol (R : SeqDom) (region : Dom R) (V : CfgT R) (B : FormsT R) (v : GaugeT R) :=
    ∃ lam : Form0 N (SequenceAverages.N0 R),
      let Z := correctedField R V B lam
      (∀ x, lam x ∈ G.lie) ∧ (∀ i x, Z i x ∈ G.lie) ∧
      RetainedGauge.Admissible R .mean V (fun x => v x * expU (Complex.I • lam x)) ∧
      (AverageHolo.moveC V (aC R • B)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) =
        AverageHolo.moveC V (aC R • Z) ∧
      InLandauGauge R hG region V Z ∧
      ‖correctionDiamondMap R V lam‖ ≤ 2 *
        ‖correctionDiamondMap R V
          (correctionFixedPointMap R hG region V B (admissibilityRemainder R V B) 0)‖
  have castAdm {R R' : SeqDom} (e : R = R') (V : CfgT R) (B : FormsT R) (v : GaugeT R)
      (h : Adm R V B v) :
      Adm R' (cast (congrArg CfgT e) V) (cast (congrArg FormsT e) B) (cast (congrArg GaugeT e) v) := by
    cases e
    exact h
  have castSol {R R' : SeqDom} (e : R = R') (region : Dom R) (V : CfgT R) (B : FormsT R) (v : GaugeT R)
      (h : Sol R region V B v) :
      Sol R' (cast (congrArg Dom e) region) (cast (congrArg CfgT e) V) (cast (congrArg FormsT e) B) (cast (congrArg GaugeT e) v) := by
    cases e
    exact h
  have hST : S = T := (SeqDom.truncate_full S).symm
  have hAdm : Adm T U A u := by
    have h := castAdm hST U A u ⟨hUadm, hUax⟩
    have hV : cast (congrArg CfgT hST) U = U := cast_eq _ _
    have hB : cast (congrArg FormsT hST) A = A := cast_eq _ _
    have hv : cast (congrArg GaugeT hST) u = u := cast_eq _ _
    rwa [hV, hB, hv] at h
  have hSol : Sol T ΩD U A u := by
    obtain ⟨lam, hLam, hReal, hAdm', he, hGauge, _, _, _, hRes⟩ :=
      hCorrection A u β hβ hβc hLie hu hQ hAdm.1 hAdm.2
    exact ⟨lam, hLam, hReal, hAdm', he, hGauge, hRes⟩
  have h := castSol hST.symm ΩD U A u hSol
  have hΩ : cast (congrArg Dom hST.symm) ΩD = ΩD := cast_eq _ _
  have hU : cast (congrArg CfgT hST.symm) U = U := cast_eq _ _
  have hA : cast (congrArg FormsT hST.symm) A = A := cast_eq _ _
  have hu' : cast (congrArg GaugeT hST.symm) u = u := cast_eq _ _
  have h' : Sol S ΩD U A u := by rwa [hΩ, hU, hA, hu'] at h
  exact h'

/-- The actual local scalar correction tends to zero at a supported
Landau field and yields nearby Landau representatives with the prescribed gauge. -/
theorem retained_critical_nearby_corrected_fields_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (A₀ : Forms)
    {E : Type*} (F : Filter E) (X : E → Forms) (u : Fine → GLN)
    {β c_ap C_ap : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ c_ap)
    (hβs : (S.L : ℝ)*β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA₀ : 𝑛[U,A₀] < β) (hGauge : retainedFunctionalGauge hG ΩD U A₀ = 0)
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U))
    (hu : ∀ x, u x ∈ G.carrier) (hUadm : RetainedGauge.Admissible S .mean U u)
    (hX : Tendsto X F (𝓝 A₀))
    (hNear : ∀ᶠ e in F, (∀ i x, X e i x ∈ G.lie) ∧
      InAxialGauge S .mean U ((AverageHolo.moveC U (aC S • X e)).gauge u)) :
    let move (A : Forms) := AverageHolo.moveC U (aC S • A)
    ∃ Y : E → Forms, Tendsto Y F (𝓝 A₀) ∧
      ∀ᶠ e in F, (∀ i x, Y e i x ∈ G.lie) ∧ retainedFunctionalGauge hG ΩD U (Y e) = 0 ∧
        ∃ w : Fine → GLN, (∀ x, w x ∈ G.carrier) ∧ RetainedGauge.Admissible S .mean U w ∧
          (move (Y e)).gauge w = (move (X e)).gauge u := by
  intro move
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast (Nat.succ_le_of_lt S.Lpos)
  have hBs : β ≤ (2 : ℝ)⁻¹ ^ 14 := (le_mul_of_one_le_left hβ hL).trans hβs
  have hBound : ∀ᶠ V in F, 𝑛[U, X V] < β :=
    hX.eventually ((landauFieldNorm_one_continuous U).continuousAt.eventually_lt continuousAt_const hA₀)
  let Sol (V : E) (lam : Scalars) : Prop :=
    let Z := correctedField S U (X V) lam
    let w := fun x => u x * expU (Complex.I • lam x)
    (∀ x, lam x ∈ G.lie) ∧ (∀ i x, Z i x ∈ G.lie) ∧ RetainedGauge.Admissible S .mean U w ∧
    (move (X V)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) = move Z ∧
    retainedFunctionalGauge hG ΩD U Z = 0 ∧
    ‖correctionDiamondMap S U lam‖ ≤
      2 * ‖correctionDiamondMap S U (correctionGreen S hG ΩD U (Ds1 (aC S) U (X V)))‖
  have hCandidates : ∀ᶠ V in F, ∃ lam : Scalars, Sol V lam := by
    filter_upwards [hNear, hBound] with V hV hXn
    obtain ⟨hLie,hMoveAx⟩ := hV
    have hReg (j : ℕ) (hj : j ≤ S.k) (i : Fin 4) (x : Fine) (hx : S.ef x ∈ S.Ω j) :
        let a := sp S.L S.k (min j (S.k - 1))
        a * ‖X V i x‖ ≤ β ∧ ∀ ν, a ^ 2 * ‖Dfw (aC S) U ν (X V i) x‖ ≤ β := by
      let a := sp S.L S.k (min j (S.k - 1))
      have ha : a ≤ vectorBlockSpacing S x :=
        (S.sp_mono (min_le_left _ _)).trans (regional_spacing_le hj hx)
      have hv := gauge_field_norm_pointwise U (X V) hXn.le i x
      exact ⟨(mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hv.1,
        fun ν => (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le ha 2)
          (norm_nonneg _)).trans (hv.2 ν)⟩
    obtain ⟨lam, hLam, hZ, hAdm, hMoved, hLandau, hResidual⟩ :=
      retained_critical_full_correction_on_domain hG ΩD U (X V) u hβ hβc hLie hu hReg hUadm hMoveAx hCorrection
    have hZs (i : Fin 4) (x : Fine) : vectorBlockSpacing S x * ‖X V i x‖ ≤ (S.L : ℝ) * β :=
      ((gauge_field_norm_pointwise U (X V) hXn.le i x).1).trans (le_mul_of_one_le_left hβ hL)
    have hZero := correctionFixedPointMap_at_zero S hG ΩD U (X V) hβs hZs
    rw [hZero, map_neg, norm_neg] at hResidual
    exact ⟨lam, hLam, hZ, hAdm, hMoved, hLandau, hResidual⟩
  classical
  let lamChoice (V : E) : Scalars := if h : ∃ lam, Sol V lam then Classical.choose h else 0
  let Y (V : E) := correctedField S U (X V) (lamChoice V)
  have hSol : ∀ᶠ V in F, Sol V (lamChoice V) := hCandidates.mono fun V h => by
    rw [show lamChoice V = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  have h₀ (i : Fin 4) (x : Fine) : vectorBlockSpacing S x * ‖A₀ i x‖ ≤ β :=
    (gauge_field_norm_pointwise U A₀ hA₀.le i x).1
  have hY : Tendsto Y F (𝓝 A₀) := correctedField_tendsto_of_residual S hG ΩD U A₀ X lamChoice
    hBs h₀ hGauge hX (hSol.mono fun _ h => h.2.2.2.2.2)
  refine ⟨Y,hY,?_⟩
  filter_upwards [hSol] with e hs
  obtain ⟨hLam,hReal,hAd,hMove,hLandau,_⟩ := hs
  let v (x : Fine) := expU (Complex.I • lamChoice e x)
  let w (x : Fine) := u x * v x
  have hw (x : Fine) : w x ∈ G.carrier := G.carrier.mul_mem (hu x)
    (RelativeAverage.exp_mem_of_lie G (hLam x))
  refine ⟨hReal,hLandau,w,hw,hAd,?_⟩
  change (move (X e)).gauge (fun x => (v x)⁻¹) = move (Y e) at hMove
  rw [← hMove,critical_gauge_gauge]
  congr 1
  funext x
  change u x * v x * (v x)⁻¹ = u x
  group

/-- The nearby chart and the actual full-sequence scalar correction
give a continuous choice at the center of its data fibre. -/
theorem retained_critical_nearby_landau_fields_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (A₀ : Forms)
    {β c_ap C_ap t : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ c_ap)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA₀ : 𝑛[U, A₀] < β) (hAt : 𝑣[A₀] < t)
    (hGauge : retainedFunctionalGauge hG ΩD U A₀ = 0)
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG ΩD U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) :
    let move (A : Forms) := AverageHolo.moveC U (aC S • A)
    let u := principalAdmissibleTransformation S .mean U (move A₀)
    let W := constraintChartMove S U A₀
    let F := 𝓝[DataFibre S G (layerData S W)] W
    let v (W : Cfg) := axialRepresentative S .mean U W
    let X (W : Cfg) := axialChartCoordinate S U W u
    (∀ x, u x ∈ G.carrier) → RetainedGauge.Admissible S .mean U u →
    Tendsto X F (𝓝 A₀) →
    (∀ᶠ V in F, (∀ i x, X V i x ∈ G.lie) ∧
      V.gauge (v V) = (move (X V)).gauge u ∧ IsAxialRepresentative G S .mean U V (v V) ∧
      layerData S (V.gauge (v V)) = layerData S V) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < t →
      ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → RetainedGauge.Admissible S .mean U w →
      InAxialGauge S .mean U ((move A).gauge w) → constraintChartMove S U A = (move A).gauge w) →
    ∃ Y : Cfg → Forms, Tendsto Y F (𝓝 A₀) ∧
      ∀ᶠ V in F, (∀ i x, Y V i x ∈ G.lie) ∧ retainedFunctionalGauge hG ΩD U (Y V) = 0 ∧
        layerData S (constraintChartMove S U (Y V)) = layerData S W ∧
        action V = action (constraintChartMove S U (Y V)) := by
  intro move u W F v X hu hUadm hX hNear hRecover
  have hNearA : ∀ᶠ V in F, (∀ i x, X V i x ∈ G.lie) ∧
      InAxialGauge S .mean U ((move (X V)).gauge u) :=
    hNear.mono fun V hV => ⟨hV.1,hV.2.1 ▸ hV.2.2.1.2.2⟩
  obtain ⟨Y,hY,hSol⟩ := retained_critical_nearby_corrected_fields_on_domain hG ΩD U A₀ F X u
    hβ hβc hβs hA₀ hGauge hCorrection hu hUadm hX hNearA
  have hYn : ∀ᶠ V in F, 𝑣[Y V] < t := by
    have hc : ContinuousAt (fun A : Forms => 𝑣[A]) A₀ := by
      simp only [← retainedLinearisingFineScale_norm]
      exact (retainedLinearisingFineScale S).continuous.norm.continuousAt
    exact hY.eventually (hc.eventually_lt continuousAt_const hAt)
  have hFibre : ∀ᶠ V in F, V ∈ DataFibre S G (layerData S W) := self_mem_nhdsWithin
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hSol, hNear, hYn, hFibre] with V hs hV ht hF
  obtain ⟨hReal,hLandau,w,hw,hAd,hMove⟩ := hs
  obtain ⟨_,hPrev,hAx,hData⟩ := hV
  have hMoveGauge : (move (Y V)).gauge w = V.gauge (v V) := hMove.trans hPrev.symm
  have hAx' : InAxialGauge S .mean U ((move (Y V)).gauge w) := hMoveGauge.symm ▸ hAx.2.2
  have hEq : constraintChartMove S U (Y V) = V.gauge (v V) :=
    (hRecover _ hReal ht w hw hAd hAx').trans hMoveGauge
  refine ⟨hReal, hLandau, ?_, ?_⟩
  · rw [hEq, hData]
    exact hF.2
  · rw [hEq, action_gauge]

/-- The original nearby-field result on the torus. -/
theorem retained_critical_nearby_landau_fields (hG : G.LieInput) (U : Cfg) (A₀ : Forms)
    {β c_ap C_ap t : ℝ} (hβ : 0 ≤ β) (hβc : β ≤ c_ap)
    (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA₀ : 𝑛[U, A₀] < β) (hAt : 𝑣[A₀] < t)
    (hGauge : retainedFunctionalGauge hG Ω U A₀ = 0)
    (hCorrection : RetainedLandauCorrectionWithResidualAt S hG Ω U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) :
    let move (A : Forms) := AverageHolo.moveC U (aC S • A)
    let u := principalAdmissibleTransformation S .mean U (move A₀)
    let W := constraintChartMove S U A₀
    let F := 𝓝[DataFibre S G (layerData S W)] W
    let v (W : Cfg) := axialRepresentative S .mean U W
    let X (W : Cfg) := axialChartCoordinate S U W u
    (∀ x, u x ∈ G.carrier) → RetainedGauge.Admissible S .mean U u →
    Tendsto X F (𝓝 A₀) →
    (∀ᶠ V in F, (∀ i x, X V i x ∈ G.lie) ∧
      V.gauge (v V) = (move (X V)).gauge u ∧ IsAxialRepresentative G S .mean U V (v V) ∧
      layerData S (V.gauge (v V)) = layerData S V) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < t →
      ∀ w : Fine → GLN, (∀ x, w x ∈ G.carrier) → RetainedGauge.Admissible S .mean U w →
      InAxialGauge S .mean U ((move A).gauge w) → constraintChartMove S U A = (move A).gauge w) →
    ∃ Y : Cfg → Forms, Tendsto Y F (𝓝 A₀) ∧
      ∀ᶠ V in F, (∀ i x, Y V i x ∈ G.lie) ∧ retainedFunctionalGauge hG Ω U (Y V) = 0 ∧
        layerData S (constraintChartMove S U (Y V)) = layerData S W ∧
        action V = action (constraintChartMove S U (Y V)) :=
  retained_critical_nearby_landau_fields_on_domain hG Ω U A₀ hβ hβc hβs hA₀ hAt hGauge hCorrection

end

end CoreLean.WalkLocal
