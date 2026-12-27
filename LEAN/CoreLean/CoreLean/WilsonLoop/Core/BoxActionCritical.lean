module

public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.FreeActionStationary
public import CoreLean.WilsonLoop.Core.WeightedActionGradient

/-!
# The first order of the action at the background of the box

Claim A in the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): at a base `U₀` which is on `Z` a gauge transform of the
minimal configuration `U_{n,Z}(V)` of a critical point `V` of `prop:free-data`, the action `A_Z` has
no first order along the configurations `U(t) = (e^{ia₀𝓗(tB)}U₀)^{w_t}` of `eq:moved-minimiser` for
a second sequence `D`, for rows `B` which vanish on the bonds of the layers with no end in the box
`Λ`.  In terms of the part `K` of the first order of `𝓗` (`DomainSeq.supportBackgroundDeriv`):
`d/dt A_Z(e^{ia₀tK}U₀)|_{t=0} = 0`.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.exists_fderiv_action_supportBackgroundDeriv_eq_zero`.

## Implementation notes

* The Core compares `U(t)` with `U_{n,Z}(V(t))` for the averages `V(t)` of `U(t)`.  The gauge
  transformation `u` with `U₀ = U_{n,Z}(V)^u` is removed first: `U(t)^{u⁻¹}` is a curve through
  `U_{n,Z}(V)`, whose averages off the box are those of `U(t)`, as `u = 1` off `Λ`.  So the critical
  point is `V` itself, and its transform by `u` does not occur.

## References

* Core, `prop:wilson-terms` (step (5b), Claim A), `thm:background-field`(ii), (iii),
  `prop:box-background`(iii), `prop:free-data`.
-/

@[expose] public section

open Finset Filter Asymptotics

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational SupportField SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v ρ B₆ : ℝ} {V₀ : Data G S} {U₀ : GField G S.size}

omit [NeZero N] in
/-- The rows of `e^{iB}V₀` against `V₀` are `B`, for `‖B‖_∞ < log 2`. -/
theorem layerRows_retainedBackgroundMovedData {V : LBond D.toSeqDom → GLN}
    {B : LBond D.toSeqDom → Mat} (hB : ‖B‖ < Real.log 2) :
    WilsonLoop.layerRows (retainedBackgroundMovedData V B) V = B :=
  funext fun c ↦ layerRows_eq_of_eq_expU_mul ((norm_le_pi_norm B c).trans_lt hB) rfl

omit [CompactSpace G.carrier] in
/-- **The action of the moved minimiser** (Core, `eq:moved-minimiser`): a gauge field on `W` with
the values of `(e^{ia₀𝓗(𝔟)}U₀)^w` has the action of `e^{ia₀𝓗(𝔟)}U₀`. -/
theorem ofReal_action_eq_complexAxialForm
    {V : LBond D.toSeqDom → GLN} {U : SupportField G W} (hU : ∀ b (hb : b ∈ bondsIn W),
      (U ⟨b, hb⟩ : GLN) = D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V b.1 b.2) :
    (U.action : ℂ) = plaquetteActionOn W 1 (expMul ((S.spacing 0 : ℝ) : ℂ)
      (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig) := by
  rw [ofReal_action_eq_plaquetteActionOn]
  refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge
    (u := D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) U₀.toConfig) fun b hb ↦ ?_
  rw [RetainedSmallField.SignedPerm.expMul_eq_moveC,
    ← DomainSeq.complexAxialMinimiser_eq_gauge, ← hU b hb]
  exact congrArg Subtype.val (extend_of_mem 1 U hb)

namespace IsSupportBackgroundBase

omit [CompactSpace G.carrier] in
/-- **The background field at the data `e^{iB}V₀` is differentiable at `B = 0`, with the derivative
`K`** (Core, `thm:background-field`(ii), `prop:wilson-terms`, step (3)). -/
theorem hasFDerivAt_complexAxialForm (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hρ : 0 < ρ) :
    ∃ T : (LBond D.toSeqDom → Mat) →L[ℂ] Form1 N S.size,
      (∀ B, T B = D.supportBackgroundDeriv hG W V₀ U₀ ρ B₆ B) ∧
      HasFDerivAt (fun B ↦ D.complexAxialForm hG W V₀ U₀ ρ B₆
        (retainedBackgroundMovedData (V₀.toLayer D) B)) T 0 := by
  have hφ := (h.isLandauFamilyOn_supportBackgroundField.analyticOnNhd 0
    (zero_mem_rowPolydiscC hρ.le)).differentiableAt.hasFDerivAt
  refine ⟨_, fun B ↦ ?_, ((LinearMap.toContinuousLinearMap
    (Form1.castₗ (N := N) D.size_eq_N0.symm).toLinearMap).hasFDerivAt.comp 0
      hφ).congr_of_eventuallyEq ?_⟩
  · rfl
  · filter_upwards [Metric.ball_mem_nhds _ (Real.log_pos one_lt_two)] with B hB
    rw [complexAxialForm, layerRows_retainedBackgroundMovedData (mem_ball_zero_iff.1 hB)]
    rfl

/-- **The minimal configurations along `e^{itB}V₀`** (Core, `thm:background-field`(iii),
`prop:wilson-terms`, step (5b)): for small real `t` the configuration `(e^{ia₀𝓗(tB)}U₀)^{w_t}` of
`eq:moved-minimiser` has its values in `G` on the bonds of `W`, and its averages on the bonds of the
layers in `W` are the data `e^{itB}V₀`. -/
theorem eventually_exists_field {r : ℝ} (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (ha₀ : 0 ≤ a₀v) (hc : a₀v ≤ regAvgSmallConst G r S.L) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hρ : 0 < ρ)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ F : GField G S.size,
      (∀ b ∈ bondsIn W, (F b.1 b.2 : GLN) = D.complexAxialMinimiser hG W V₀ U₀ ρ B₆
        (retainedBackgroundMovedData (V₀.toLayer D) ((t : ℂ) • D.lieRows hG B)) b.1 b.2) ∧
      ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W →
        fieldAverage S hr i hi F b.1 b.2 = Data.expMul hG (t • B) V₀ i b.1 b.2 := by
  set β := D.lieRows hG B with hβ
  have hsmall {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) • β‖ < δ := by
    have : Continuous fun t : ℝ ↦ ‖(t : ℂ) • β‖ :=
      (Complex.continuous_ofReal.smul continuous_const).norm
    exact this.continuousAt.eventually_lt_const (by simpa using hδ)
  filter_upwards [hsmall hρ, hsmall (δ := 1 / 4) (by norm_num),
    hsmall (Real.log_pos one_lt_two)] with t htρ ht₁ ht₂
  have hV : (Data.expMul hG (t • B) V₀).toLayer D =
      retainedBackgroundMovedData (V₀.toLayer D) ((t : ℂ) • β) := by
    rw [toLayer_expMul, map_smul, Complex.coe_smul]
  have hrows : D.dataRows (Data.expMul hG (t • B) V₀) V₀ = (t : ℂ) • β := by
    rw [← layerRows_toLayer, hV, layerRows_retainedBackgroundMovedData ht₂]
  obtain ⟨U, hU, hUval, -⟩ := h.exists_isMinimal_complexAxialMinimiser hr hRM ha₀ hc hW
    (V := Data.expMul hG (t • B) V₀) (by
      rw [hrows, Complex.coe_smul, ← map_smul]
      refine ⟨lieRows_mem_lie _, ?_⟩
      rw [map_smul, ← Complex.coe_smul]
      exact htρ.le) fun c ↦ by
    have hc := (norm_le_pi_norm ((t : ℂ) • β) c).trans ht₁.le
    rw [hV, retainedBackgroundMovedData, mul_inv_cancel_right]
    linarith [norm_expU_I_smul_sub_one_le_two_mul (hc.trans (by norm_num))]
  refine ⟨U.extend (Data.expMul hG (t • B) V₀).background, fun b hb ↦ ?_, fun i hi b hb hbW ↦ ?_⟩
  · rw [extend_of_mem _ U hb, hUval b hb, hV]
  · exact hU.1.2 i hi b hb (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2

end IsSupportBackgroundBase

end DomainSeq

namespace CubeTestParams

/-- **The action has no first order at the background of the box** (Core, `prop:wilson-terms`,
step (5b), Claim A).  There is `c > 0`, depending on `G`, `r` and `L` only, with the following
property.  Let `V` be a critical point of `prop:free-data` at the regions `Z ⊃ Λ`, with
`U_{n,Z}(V)` in `𝔘_Z(α')`, `α' ≤ c`, `α' < a^v_0`, and `U₀` a gauge field which on `Z` is the
transform of `U_{n,Z}(V)` by `u`, `u = 1` off `Λ`.  Let `(V₀, U₀)` be a base of the background field
of a sequence `D` on `Z`, and `B` a field with values in `𝔤` such that a bond of a layer of the
minimal sequence of `Z`, in `Z` and with no end in `Λ`, is a bond of the same layer of `D`, with
`B = 0` there.  Then `d/dt A_Z(e^{ia₀tK}U₀)|_{t=0} = 0` for the part `K` of the first order in `B`
of the background field.  The derivative is that of `A_Z` along `(e^{ia₀𝓗(tB)}U₀)^{w_t}`, by the
gauge invariance. -/
theorem exists_fderiv_action_supportBackgroundDeriv_eq_zero {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {P : CubeTestParams C G}, P.r = r →
      28 ≤ C.L → P.eMc ≤ C.eM₂ → P.M₁ ≤ C.L ^ P.eMc → ∀ {𝔱 : TransportRule G C.toScales} {n : ℕ}
      {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}, C.IsFreeDataRegion n hn Z Λ →
      ∀ {V : GField G (C.cellNum n)}, P.IsFreeActionDifferentiableAt 𝔱 n hn Z V →
      GField.IsCriticalOn (C.bondsMeeting n hn Λ) (P.freeAction 𝔱 n hn Z) V →
      ∀ {α' : ℝ}, α' ≤ c → α' < P.a₀v →
      P.freeMinimiser 𝔱 n hn Z V ∈ regularFields (P.freeSeq n hn Z) Z P.hG α' →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales e he R},
      2 * C.L ≤ R * C.L ^ e → D.HasCollar Z → ∀ {V₀ : Data G C.toScales} {U₀ : GField G C.size}
        {a₀v ρ B₆ : ℝ}, 0 ≤ a₀v → a₀v ≤ regAvgSmallConst G r C.L → 0 < ρ →
      D.IsComplexAxialMinimiserDefined P.hG Z a₀v V₀ U₀ ρ B₆ (V₀.toLayer D) →
      ∀ {u : Site C.size → G.carrier}, (∀ x ∉ Λ, u x = 1) →
      restrict Z U₀ = (P.freeMinimiser 𝔱 n hn Z V).gauge u →
      ∀ {B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace P.hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (P.freeSeq n hn Z).layerBonds i hi, b ∈ C.bondsWithin i hi Z →
        b ∉ C.bondsMeeting i hi Λ → b ∈ D.layerBonds i hi ∧ B i b = 0) →
      fderiv ℂ (fun X ↦ plaquetteActionOn Z 1 (expMul ((C.spacing 0 : ℝ) : ℂ) X U₀.toConfig)) 0
        (D.supportBackgroundDeriv P.hG Z V₀ U₀ ρ B₆ (D.lieRows P.hG B)) = 0 := by
  obtain ⟨c, hc, hstat⟩ := exists_hasDerivAt_action_eq_zero hr L
  refine ⟨c, hc, fun {C} hCL {P} hPr hL hMc hM₁ {𝔱 n hn Z Λ} hR {V} hΦ hV
    {α'} hα'c hα' hreg {e he R} _ {D} hRM hW {V₀ U₀ a₀v ρ B₆} ha₀ ha₀c hρ h {u} hu hU₀ {B} hB ↦ ?_⟩
  have hbase := h.isSupportBackgroundBase
  subst hPr
  set β := D.lieRows P.hG B with hβ
  set 𝒱 : ℂ → LBond D.toSeqDom → GLN := fun z ↦ retainedBackgroundMovedData (V₀.toLayer D) (z • β)
    with h𝒱
  have h𝒱₀ : 𝒱 0 = V₀.toLayer D := by
    funext c
    simp [h𝒱, retainedBackgroundMovedData]
  -- the curve `F(t)` of the minimal configurations, and its transform by `u⁻¹`
  obtain ⟨F, hF⟩ := Filter.skolem.1
    (hbase.eventually_exists_field P.hr hRM ha₀ ha₀c hW hρ B)
  have hF₀ : restrict Z (F 0) = restrict Z U₀ := funext fun b ↦ by
    have := hF.self_of_nhds.1 b.1 b.2
    rw [Complex.ofReal_zero] at this
    change _ = D.complexAxialMinimiser P.hG Z V₀ U₀ ρ B₆ (𝒱 0) _ _ at this
    rw [h𝒱₀, DomainSeq.complexAxialMinimiser_base hbase] at this
    exact Subtype.ext this
  -- the action along the curve
  have hact : ∀ᶠ t : ℝ in 𝓝 0, ((restrict Z ((F t).gauge u⁻¹)).action : ℂ) =
      plaquetteActionOn Z 1 (expMul ((C.spacing 0 : ℝ) : ℂ)
        (D.complexAxialForm P.hG Z V₀ U₀ ρ B₆ (𝒱 t)) U₀.toConfig) := by
    filter_upwards [hF] with t ht
    rw [restrict_gauge, SupportField.action_gauge]
    exact DomainSeq.ofReal_action_eq_complexAxialForm fun b hb ↦ ht.1 b hb
  set T := fderiv ℂ (fun X ↦ plaquetteActionOn Z 1
    (expMul ((C.spacing 0 : ℝ) : ℂ) X U₀.toConfig)) 0
    (D.supportBackgroundDeriv P.hG Z V₀ U₀ ρ B₆ β) with hT
  have hder : HasDerivAt (fun t : ℝ ↦ ((restrict Z ((F t).gauge u⁻¹)).action : ℂ)) T 0 := by
    have h₀ : D.complexAxialForm P.hG Z V₀ U₀ ρ B₆ (𝒱 0) = 0 := by
      rw [h𝒱₀, DomainSeq.complexAxialForm_base hbase]
    have h₁ := ((analyticAt_plaquetteActionOn_expMul Z 1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig
      (0 : Form1 N C.size)).differentiableAt.hasFDerivAt)
    rw [← h₀] at h₁
    obtain ⟨K, hK, hKd⟩ := hbase.hasFDerivAt_complexAxialForm hρ
    have hz : HasDerivAt (fun z : ℂ ↦ z • β) β 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const β
    have h₂ := h₁.comp_hasDerivAt (0 : ℂ)
      (HasFDerivAt.comp_hasDerivAt (0 : ℂ) (by rwa [zero_smul]) hz)
    rw [hK] at h₂
    rw [h₀, ← Complex.ofReal_zero] at h₂
    exact h₂.comp_ofReal.congr_of_eventuallyEq hact
  have hre : HasDerivAt (fun t : ℝ ↦ (restrict Z ((F t).gauge u⁻¹)).action) T.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hder
  have hTre : T = T.re := hder.unique hre.ofReal_comp
  rw [hTre, Complex.ofReal_eq_zero]
  refine hstat hCL rfl hL hMc hM₁ hR hΦ hV hα'c hα' hreg (F := fun t ↦ (F t).gauge u⁻¹)
    ?_ (fun b hb ↦ ?_) ?_ hre
  · rw [restrict_gauge, hF₀, hU₀, SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one]
  · -- the curve moves by `O(t)`
    have han : DifferentiableAt ℂ (fun z ↦
        (D.complexAxialMinimiser P.hG Z V₀ U₀ ρ B₆ (𝒱 z) b.1 b.2 : Mat)) 0 := by
      refine (DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := 𝒱) (h𝒱₀ ▸ h)
        hW.Ω_one_subset (fun c ↦ ?_) hb).differentiableAt
      exact (analyticAt_expU (f := fun z : ℂ ↦ (z • β) c)
        (analyticAt_id.smul analyticAt_const) Complex.I).mul analyticAt_const
    set f : ℂ → Mat := fun z ↦ ((u⁻¹ b.2 : GLN) : Mat) *
      (D.complexAxialMinimiser P.hG Z V₀ U₀ ρ B₆ (𝒱 z) b.1 b.2 : Mat) *
        (((u⁻¹ (b.2 + unit _ b.1))⁻¹ * ((F 0).gauge u⁻¹ b.1 b.2)⁻¹ : G.carrier) : GLN) with hf
    have hfF {t : ℝ} (ht : (F t b.1 b.2 : GLN) =
        D.complexAxialMinimiser P.hG Z V₀ U₀ ρ B₆ (𝒱 t) b.1 b.2) :
        f t = (((F t).gauge u⁻¹ b.1 b.2 * ((F 0).gauge u⁻¹ b.1 b.2)⁻¹ : G.carrier) : GLN) := by
      simp only [hf, ← ht, ← Units.val_mul, ← Subgroup.coe_mul]
      exact congrArg (fun g : G.carrier ↦ ((g : GLN) : Mat)) (by
        simp only [GField.gauge]
        group)
    have hf₀ : f ((0 : ℝ) : ℂ) = 1 := by
      rw [hfF (hF.self_of_nhds.1 b hb), mul_inv_cancel]
      rfl
    have hdf : DifferentiableAt ℂ f ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      exact (han.const_mul _).mul_const _
    have hO := ((hdf.restrictScalars ℝ).comp (0 : ℝ)
      Complex.ofRealCLM.differentiableAt).isBigO_sub
    refine (hO.congr' ?_ (.of_forall fun t ↦ sub_zero t))
    filter_upwards [hF] with t ht
    rw [Function.comp_apply, Function.comp_apply, hf₀, hfF (ht.1 b hb)]
  · filter_upwards [hF] with t ht i hi b hb hbZ hbΛ
    obtain ⟨hbD, hB₀⟩ := hB i hi b hb hbZ hbΛ
    have key {s : ℝ} (hs : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi Z →
        fieldAverage C.toScales P.hr i hi (F s) b.1 b.2 =
          Data.expMul P.hG (s • B) V₀ i b.1 b.2) :
        fieldAverage C.toScales P.hr i hi ((F s).gauge u⁻¹) b.1 b.2 = V₀ i b.1 b.2 := by
      rw [Scales.mem_bondsMeeting, not_or] at hbΛ
      rw [fieldAverage_gauge, GField.gauge]
      simp only [Pi.inv_apply, hu _ hbΛ.1, hs i hi b hbD hbZ, Data.expMul_apply, Pi.smul_apply,
        hB₀, smul_zero, expChart_zero, inv_one, one_mul, inv_inv]
      exact mul_eq_left.2 (hu _ hbΛ.2)
    rw [key ht.2, key hF.self_of_nhds.2]

end CubeTestParams

end CoreLean.WilsonLoop
