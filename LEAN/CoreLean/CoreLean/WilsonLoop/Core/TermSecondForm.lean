module

public import CoreLean.ActionPhi
public import CoreLean.DA4
public import CoreLean.DD2
public import CoreLean.NearChainTwo
public import CoreLean.WilsonLoop.Core.FieldNearBounds
public import CoreLean.WilsonLoop.Core.MinimalDirection
public import CoreLean.WilsonLoop.Core.SecondOrder

/-!
# The second derivative of a term at zero depends on the class of the field only

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field". Let `F(A) = E(X, e^{i a₀ A}, y)` be a term which is regular at the small fields (`HasFieldBounds`). Its first derivative at zero vanishes, since it is invariant under the constant gauge transformations and the group is simple. Hence its second derivative at a direction `u` is determined by the values of `F` on any curve with the tangent `u` at zero, and two curves of fields which are related by gauge transformations have the same second derivative. This gives two facts.

* The second derivative does not change if a gradient `∂λ` is added to the direction.
* The second derivative of `B ↦ F(𝓗(B))`, `𝓗(B)` the field of the minimal configuration, at real data `B` is that of `F` at the derivative of the minimiser in the axial gauge.

With the identity of `MinimalDirection`, the second derivative of `F` at a field `X` differs from that of `B ↦ F(𝓗(B))` at its averages `B` by the terms with the response `P ∂^*∂X` only, and Cauchy's estimate bounds these (`HasFieldBounds.norm_secondForm_sub_le`).
-/

@[expose] public section

open Set Filter Metric
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RetainedSmallField RetainedGauge RetainedVariational PairConcrete GaugeGroup

/-! ### Curves with a tangent at zero -/

/-- A curve with a tangent at zero tends to zero. -/
theorem tendsto_zero_of_tangent {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] {U : ℝ → K} {u : K} (hU : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • U t) (𝓝[≠] 0) (𝓝 u)) : Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  have h := ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds).smul hU
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_smul]

/-- The tangent of a holomorphic curve along the real axis. -/
theorem tendsto_tangent_of_hasDerivAt {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] {g : ℂ → K} {g' : K} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0) : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • g t) (𝓝[≠] 0) (𝓝 g') := by
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.2 ht)
  have h := (hasDerivAt_iff_tendsto_slope_zero.1 hg).comp ht
  refine h.congr fun t ↦ ?_
  simp only [Function.comp_apply, zero_add, h0, sub_zero]

/-- The tangent of `t ↦ g(tv)`. -/
theorem tendsto_tangent_of_differentiableAt {D K : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup K] [NormedSpace ℂ K] {g : D → K} (hg : DifferentiableAt ℂ g 0) (h0 : g 0 = 0) (v : D) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • g ((t : ℂ) • v)) (𝓝[≠] 0) (𝓝 (fderiv ℂ g 0 v)) := by
  have hd : HasDerivAt (fun z : ℂ ↦ g (z • v)) (fderiv ℂ g 0 v) 0 := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h2 : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • v) := by rw [zero_smul]; exact hg.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  exact tendsto_tangent_of_hasDerivAt hd (by rw [zero_smul, h0])

/-- Along a curve with the tangent `u` at zero, `t^{-2}(F(U(t)) - F(0))` tends to half the second derivative of `F` at `u`, if the first derivative of `F` at zero vanishes. -/
theorem tendsto_secondForm_of_curve {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] {F : K → ℂ} (hF : AnalyticAt ℂ F 0) (h1 : fderiv ℂ F 0 = 0) {U : ℝ → K} {u : K}
    (hU : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • U t) (𝓝[≠] 0) (𝓝 u)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ 2 * (F (U t) - F 0)) (𝓝[≠] 0) (𝓝 (1 / 2 * iteratedFDeriv ℂ 2 F 0 ![u, u])) := by
  have hd : ∀ y : K, (![y, y] : Fin 2 → K) = fun _ ↦ y := fun y ↦ by funext i; fin_cases i <;> rfl
  have hfd : fderiv ℂ (fun x ↦ F x - F 0) = fderiv ℂ F := funext fun x ↦ fderiv_sub_const _
  obtain ⟨C, hC⟩ := quad_taylor (f := fun x ↦ F x - F 0) (hF.sub analyticAt_const) (sub_self _) (by rw [hfd, h1])
  have hq : ∀ y, iteratedFDeriv ℂ 2 (fun x ↦ F x - F 0) 0 ![y, y] = iteratedFDeriv ℂ 2 F 0 ![y, y] := fun y ↦ by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd]
  simp only [hq] at hC
  have ht0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝 0) := (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using Complex.ofReal_ne_zero.2 ht
  have hU0 := tendsto_zero_of_tangent hU
  -- the main part
  have hmain : Tendsto (fun t : ℝ ↦ 1 / 2 * iteratedFDeriv ℂ 2 F 0 ![(t : ℂ)⁻¹ • U t, (t : ℂ)⁻¹ • U t]) (𝓝[≠] 0) (𝓝 (1 / 2 * iteratedFDeriv ℂ 2 F 0 ![u, u])) := by
    simp only [hd]
    refine Tendsto.const_mul _ ?_
    exact ((iteratedFDeriv ℂ 2 F 0).cont.tendsto _).comp (tendsto_pi_nhds.2 fun _ ↦ hU)
  -- the remainder
  have hrem : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ 2 * (F (U t) - F 0 - 1 / 2 * iteratedFDeriv ℂ 2 F 0 ![U t, U t])) (𝓝[≠] 0) (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ ↦ C * ‖(t : ℂ)⁻¹ • U t‖ ^ 3 * ‖(t : ℂ)‖) (𝓝[≠] 0) (𝓝 0) := by
      have h := ((hU.norm.pow 3).const_mul C).mul ht0.norm
      rwa [norm_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hne, hU0.eventually hC] with t ht h
    have hn : ‖(t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 ht
    calc ‖(t : ℂ)⁻¹ ^ 2 * (F (U t) - F 0 - 1 / 2 * iteratedFDeriv ℂ 2 F 0 ![U t, U t])‖
        ≤ ‖(t : ℂ)⁻¹ ^ 2‖ * (C * ‖U t‖ ^ 3) := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
      _ = C * ‖(t : ℂ)⁻¹ • U t‖ ^ 3 * ‖(t : ℂ)‖ := by
        rw [norm_smul, norm_pow, norm_inv]
        field_simp
  have h := hmain.add hrem
  rw [add_zero] at h
  refine h.congr fun t ↦ ?_
  have e : iteratedFDeriv ℂ 2 F 0 ![(t : ℂ)⁻¹ • U t, (t : ℂ)⁻¹ • U t] = (t : ℂ)⁻¹ ^ 2 * iteratedFDeriv ℂ 2 F 0 ![U t, U t] := by
    rw [hd, hd, (iteratedFDeriv ℂ 2 F 0).map_smul_univ (fun _ ↦ (t : ℂ)⁻¹) (fun _ ↦ U t), Fin.prod_const, smul_eq_mul]
  rw [e]
  ring

/-- **Two curves with the same values of `F`** give the same second derivative at their tangents, if the first derivative at zero vanishes. -/
theorem iteratedFDeriv_two_eq_of_curves {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] {F : K → ℂ} (hF : AnalyticAt ℂ F 0) (h1 : fderiv ℂ F 0 = 0) {U V : ℝ → K} {u v : K}
    (hU : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • U t) (𝓝[≠] 0) (𝓝 u)) (hV : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • V t) (𝓝[≠] 0) (𝓝 v)) (h : ∀ᶠ t : ℝ in 𝓝[≠] 0, F (V t) = F (U t)) :
    iteratedFDeriv ℂ 2 F 0 ![v, v] = iteratedFDeriv ℂ 2 F 0 ![u, u] := by
  have e := tendsto_nhds_unique (tendsto_secondForm_of_curve hF h1 hV) ((tendsto_secondForm_of_curve hF h1 hU).congr' (h.mono fun t ht ↦ by simp only [ht]))
  exact mul_left_cancel₀ (by norm_num) e

/-! ### The terms -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {Q : PairSetting hG S} {hj : j ≤ S.k} {E : TermFamily (N := N) S} {ρ E₀ κ : ℝ}

/-- The fields near zero are small in the norm of the terms. -/
theorem eventually_xNorm_le (Q : PairSetting hG S) (X : Set (Tor (ellT S.L S.mT))) (hρ : 0 < ρ) : ∀ᶠ A in 𝓝 (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG), xNorm hG X j Q.βd A ≤ ρ := by
  have h : Tendsto (fun A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG ↦ xNormK S j * ‖A‖) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
  filter_upwards [h.eventually (Iio_mem_nhds hρ)] with A hA
  exact (xNorm_le_norm S hG X j Q.βd_pos.le Q.βd_lt_one.le A).trans (le_of_lt hA)

/-- The norm of the terms at the projection of a field with values in `𝔤^c`. -/
theorem xNorm_formProjL {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) (X : Set (Tor (ellT S.L S.mT))) (β : ℝ) : xNorm hG X j β (formProjL S hG A) = xNormF S X j β A :=
  congrArg (xNormF S X j β) (funext fun μ ↦ funext fun x ↦ lieCProj_coe hG (hA μ x))

namespace HasFieldBounds

variable (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ) {y : Site (nn (hS S) S.mT S.k j)} {X : Set (Tor (ellT S.L S.mT))} (hX : X ∈ polDomains S hj (levelPoint S j y))

include h hX in
/-- **The terms at two fields which are related by a gauge transformation with values in `G`** are equal. -/
theorem fieldTerm_eq_of_gauge (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {A A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG} (hA : xNorm hG X j Q.βd A ≤ ρ)
    {w : Site (SequenceAverages.N0 S) → Matˣ} (hw : ∀ x, w x ∈ G.carrier) (hAA : expMul (aC S) (liftForm hG A') (fun _ _ ↦ 1) = (expMul (aC S) (liftForm hG A) (fun _ _ ↦ 1)).gauge w) :
    fieldTerm hG E X (levelPoint S j y) A' = fieldTerm hG E X (levelPoint S j y) A := by
  rw [← h.gauge_eq y X hX A hA w hw]
  refine congrArg (fun q ↦ E X q (levelPoint S j y)) ?_
  refine Eq.trans ?_ (currentPair_gauge S hG X (expMul (aC S) (liftForm hG A) (fun _ _ ↦ 1)) w fun x ↦ AverageHolo.carrier_le_complexified G hGc hconn (hw x)).symm
  exact congrArg (currentPair S hG X) hAA

include h hρ hX in
/-- A term is holomorphic at zero. -/
theorem analyticAt_zero : AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) 0 :=
  h.analyticAt y X hX 0 (eventually_xNorm_le Q X hρ).self_of_nhds

include h hρ hX in
/-- **The first derivative of a term at zero vanishes** (Core, the proof of `lem:cell-energy`, "The fine field"). -/
theorem fderiv_fieldTerm_eq_zero (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) : fderiv ℂ (fieldTerm hG E X (levelPoint S j y)) 0 = 0 := by
  obtain ⟨e, he⟩ : ∃ e : (Fin 4 × Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) ≃L[ℂ] (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG), ∀ A μ x, e A μ x = A (μ, x) :=
    ⟨(LinearEquiv.curry ℂ (G.lieCSubmodule hG) (Fin 4) (Site (SequenceAverages.N0 S))).toContinuousLinearEquiv, fun _ _ _ ↦ rfl⟩
  have hd := (h.analyticAt_zero hρ hX).differentiableAt
  have h0 := fderiv_eq_zero_of_adInvariant hsimple (F := fieldTerm hG E X (levelPoint S j y) ∘ e) ((by rwa [map_zero] : DifferentiableAt ℂ _ (e 0)).comp 0 e.differentiableAt) fun w ↦ by
    have ht : Tendsto (fun B ↦ e (realField hG (Fin 4 × Site (SequenceAverages.N0 S)) B)) (𝓝 0) (𝓝 0) :=
      (e.continuous.comp (realField hG _).continuous).tendsto' 0 0 (by simp)
    filter_upwards [ht.eventually (eventually_xNorm_le (j := j) Q X hρ)] with B hB
    refine h.fieldTerm_eq_of_gauge hX hGc hconn hB (w := fun _ ↦ (w : Matˣ)) (fun _ ↦ w.2) ?_
    refine Eq.trans ?_ (DirectAction.expMul_gauge' (aC S) (fun _ _ ↦ 1) (liftForm hG (e (realField hG _ B))) fun _ ↦ (w : Matˣ))
    have h1 : Config.gauge (fun _ _ ↦ 1 : Config N (SequenceAverages.N0 S)) (fun _ ↦ (w : Matˣ)) = fun _ _ ↦ 1 := by
      funext μ x
      simp [Config.gauge]
    rw [h1]
    refine congrArg (fun A ↦ expMul (aC S) A fun _ _ ↦ 1) ?_
    funext μ x
    show ((e (realField hG _ (adField hG _ w B)) μ x : G.lieCSubmodule hG) : Mat) = Ad (w : Matˣ) ((e (realField hG _ B) μ x : G.lieCSubmodule hG) : Mat)
    rw [he, he]
    rfl
  rw [e.comp_right_fderiv, map_zero] at h0
  ext v : 1
  have h2 := congrArg (fun T : (Fin 4 × Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) →L[ℂ] ℂ ↦ T (e.symm v)) h0
  simpa using h2

include h hρ hX in
/-- **Two curves of fields which are related by gauge transformations**: let `U(t)` be a curve of fields with the tangent `u`, let `C(t)` be the transform of `e^{i a₀ U(t)}` by a gauge transformation with values in `G`, and let `v` be the tangent of the field `(i a₀)^{-1} Log C(t)`. Then a term has the same second derivative at `u` and at `v`. -/
theorem secondForm_eq_of_log (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {U : ℝ → Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG} {u : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (hU : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • U t) (𝓝[≠] 0) (𝓝 u)) {C : ℝ → Config N (SequenceAverages.N0 S)} {v : Form1 N (SequenceAverages.N0 S)}
    (hC : ∀ μ x, Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • ((aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat)))) (𝓝[≠] 0) (𝓝 (v μ x)))
    (hC1 : ∀ μ x, Tendsto (fun t : ℝ ↦ ((C t μ x : Matˣ) : Mat)) (𝓝[≠] 0) (𝓝 1)) (hCG : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ μ x, C t μ x ∈ G.carrier)
    (hg : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ w : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, w x ∈ G.carrier) ∧ C t = (expMul (aC S) (liftForm hG (U t)) (fun _ _ ↦ 1)).gauge w) :
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG v, formProjL S hG v] = iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![u, u] := by
  obtain ⟨r, hr0, hr4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  have hVt : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • formProjL S hG fun μ x ↦ (aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat))) (𝓝[≠] 0) (𝓝 (formProjL S hG v)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • (fun μ x ↦ (aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat)) : Form1 N (SequenceAverages.N0 S))) (𝓝[≠] 0) (𝓝 v) :=
      tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ hC μ x
    refine (((formProjL S hG).continuous.tendsto v).comp h1).congr fun t ↦ ?_
    exact map_smul _ _ _
  refine iteratedFDeriv_two_eq_of_curves (h.analyticAt_zero hρ hX) (h.fderiv_fieldTerm_eq_zero hρ hX hsimple hGc hconn) hU hVt ?_
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ μ x, ‖((C t μ x : Matˣ) : Mat) - 1‖ < r := by
    refine eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ ?_
    filter_upwards [(hC1 μ x).eventually (Metric.ball_mem_nhds _ hr0)] with t ht
    rwa [← dist_eq_norm]
  filter_upwards [hCG, hg, hnear, (tendsto_zero_of_tangent hU).eventually (eventually_xNorm_le (j := j) Q X hρ)] with t hG' ⟨w, hw, hCw⟩ hn hs
  refine h.fieldTerm_eq_of_gauge hX hGc hconn hs hw ?_
  rw [← hCw]
  funext μ x
  refine Units.ext ?_
  have hm : (aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat)) ∈ G.lie := by
    rw [show (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact G.smul_mem_lie (hlog _ (hG' μ x) r (hn μ x).le le_rfl).1 _
  rw [expMul_one_apply]
  have e : liftForm hG (formProjL S hG fun μ x ↦ (aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat))) μ x = (aC S)⁻¹ • ((1 / Complex.I) • LogM ((C t μ x : Matˣ) : Mat)) :=
    lieCProj_coe hG (G.lie_subset_lieC hm)
  rw [e, smul_smul, smul_smul, show Complex.I * aC S * (aC S)⁻¹ * (1 / Complex.I) = 1 by
    have := aC_ne S
    have := Complex.I_ne_zero
    field_simp, one_smul]
  exact exp_LogM ((hn μ x).trans_le (hr4.trans (by norm_num)))

include h hρ hX in
/-- **The second derivative at the minimal configurations** (Core, the proof of `lem:cell-energy`, "The fine field"): at real data `B` the second derivative at zero of the term at the minimal configurations is that of the term at the derivative of the minimiser in the axial gauge. -/
theorem secondForm_nearTerm (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (c : ZoneChart S Q univ j hj) {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG} (hB : ∀ cb, (B cb : Mat) ∈ G.lie) :
    iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B, B] =
      iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)), formProjL S hG (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B))] := by
  have hr : 0 < Q.P.C_d * cubeEps S Q := C_d_mul_cubeEps_pos Q
  have hT : Tendsto (fun t : ℝ ↦ (t : ℂ) • B) (𝓝[≠] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖(t : ℂ) • B‖ < Q.P.C_d * cubeEps S Q := by
    filter_upwards [hT.eventually (Metric.ball_mem_nhds _ hr)] with t ht
    rwa [← dist_zero_right]
  have hZ : AnalyticAt ℂ (zoneHK c) 0 := zoneHK_analyticAt c (by rwa [norm_zero])
  -- the chain rule
  have h1 : iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B, B] = iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![fderiv ℂ (zoneHK c) 0 B, fderiv ℂ (zoneHK c) 0 B] := by
    have he : nearTerm c E X (levelPoint S j y) =ᶠ[𝓝 0] fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c := by
      filter_upwards [Metric.ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) hr] with B' hB'
      exact nearTerm_eq c E X _ (mem_ball_zero_iff.1 hB')
    have hF := h.analyticAt_zero hρ hX
    rw [← zoneHK_zero c] at hF
    rw [show iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B, B] = iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c) 0 ![B, B] by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, he.fderiv.fderiv_eq], iteratedFDeriv_two_comp_analytic hF.eventually_analyticAt hZ.eventually_analyticAt, zoneHK_zero, h.fderiv_fieldTerm_eq_zero hρ hX hsimple hGc hconn]
    exact add_zero _
  rw [h1]
  have hY := (zoneY_hasFDerivAt S Q hj c hr).differentiableAt
  have hTd : ∀ t : ℝ, dataL hG (zoneT S Q univ j hj) ((t : ℂ) • B) = (t : ℂ) • dataL hG _ B := fun t ↦ map_smul _ _ _
  have hreal : ∀ᶠ t : ℝ in 𝓝[≠] 0, (∀ x, zoneU S Q hj c ((t : ℂ) • dataL hG _ B) x ∈ G.carrier) ∧ ∀ μ x, zoneC S Q hj c ((t : ℂ) • dataL hG _ B) μ x ∈ G.carrier := by
    filter_upwards [hsmall] with t ht
    have hBl : ∀ cb, ((t : ℂ) • dataL hG _ B) cb ∈ G.lie := fun cb ↦ G.smul_mem_lie (hB cb) t
    obtain ⟨-, -, hAll⟩ := c.move
    obtain ⟨-, -, -, -, -, -, -, -, hre, -⟩ := hAll ((t : ℂ) • dataL hG _ B) (by rwa [← hTd, norm_dataL]) (fun cb ↦ G.lie_subset_lieC (hBl cb))
    obtain ⟨-, hu, -, hm⟩ := hre hBl
    exact ⟨hu, fun μ x ↦ hm.2.1.1 ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩⟩
  refine (h.secondForm_eq_of_log hρ hX hsimple hGc hconn (U := fun t ↦ zoneHK c ((t : ℂ) • B)) (C := fun t ↦ zoneC S Q hj c ((t : ℂ) • dataL hG _ B)) (tendsto_tangent_of_differentiableAt hZ.differentiableAt (zoneHK_zero c) B) (fun μ x ↦ ?_) (fun μ x ↦ ?_) (hreal.mono fun _ ht ↦ ht.2) ?_).symm
  · exact ((continuous_apply x).comp (continuous_apply μ)).continuousAt.tendsto.comp (tendsto_tangent_of_differentiableAt hY (zoneY_zero S Q hj c) (dataL hG _ B))
  · have hCc := (zoneC_analyticAt S Q hj c hr μ x).continuousAt.tendsto
    rw [zoneC_zero] at hCc
    have hT' : Tendsto (fun t : ℝ ↦ (t : ℂ) • dataL hG (zoneT S Q univ j hj) B) (𝓝[≠] 0) (𝓝 0) :=
      ((Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact hCc.comp hT'
  · filter_upwards [hreal, hsmall] with t ht hs
    refine ⟨_, ht.1, ?_⟩
    have e : liftForm hG (zoneHK c ((t : ℂ) • B)) = zoneH c ((t : ℂ) • dataL hG _ B) := (zoneHK_lift c hs).trans (congrArg (zoneH c) (hTd t))
    rw [e]
    exact congrArg (fun W : Config N (SequenceAverages.N0 S) ↦ W.gauge (zoneU S Q hj c ((t : ℂ) • dataL hG _ B))) (RetainedSmallField.zoneE_eq_expMul S Q hj c ((t : ℂ) • dataL hG _ B))

include h hρ hX in
/-- The second derivative does not change if the gradient of a function with values in `𝔤` is subtracted from a direction with values in `𝔤`. -/
theorem secondForm_sub_gradient (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) {l : Form0 N (SequenceAverages.N0 S)} (hl : ∀ x, l x ∈ G.lie) :
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG (A - D0L (aC S) RelativeAverage.oneC l), formProjL S hG (A - D0L (aC S) RelativeAverage.oneC l)] =
      iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG A, formProjL S hG A] := by
  have ha := aC_ne S
  have hI := Complex.I_ne_zero
  have hexp : ∀ Z : Mat, HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • Z)) Z 0 := fun Z ↦ by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) Z (0 : ℂ)
  -- the transform of `e^{i a₀ zA}` by `e^{i z λ}`
  have hc : ∀ μ x, HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • l x)) * NormedSpace.exp (z • ((Complex.I * aC S) • A μ x)) * NormedSpace.exp (z • -(Complex.I • l (x + unit _ μ))))
      (Complex.I • l x + (Complex.I * aC S) • A μ x - Complex.I • l (x + unit _ μ)) 0 := fun μ x ↦ by
    have h1 := ((hexp (Complex.I • l x)).mul (hexp ((Complex.I * aC S) • A μ x))).mul (hexp (-(Complex.I • l (x + unit _ μ))))
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ NormedSpace.exp (z • (Complex.I • l x)) * NormedSpace.exp (z • ((Complex.I * aC S) • A μ x)) * NormedSpace.exp (z • -(Complex.I • l (x + unit _ μ)))) h1 ?_
    simp [sub_eq_add_neg]
  have hc0 : ∀ μ x, NormedSpace.exp ((0 : ℂ) • (Complex.I • l x)) * NormedSpace.exp ((0 : ℂ) • ((Complex.I * aC S) • A μ x)) * NormedSpace.exp ((0 : ℂ) • -(Complex.I • l (x + unit _ μ))) = 1 := fun μ x ↦ by simp
  have hval : ∀ (t : ℝ) μ x, (((expMul (aC S) (liftForm hG ((t : ℂ) • formProjL S hG A)) (fun _ _ ↦ 1)).gauge (fun x ↦ expU (Complex.I • ((t : ℂ) • l x))) μ x : Matˣ) : Mat) =
      NormedSpace.exp ((t : ℂ) • (Complex.I • l x)) * NormedSpace.exp ((t : ℂ) • ((Complex.I * aC S) • A μ x)) * NormedSpace.exp ((t : ℂ) • -(Complex.I • l (x + unit _ μ))) := fun t μ x ↦ by
    have e : liftForm hG ((t : ℂ) • formProjL S hG A) μ x = (t : ℂ) • A μ x := congrArg ((t : ℂ) • ·) (lieCProj_coe hG (G.lie_subset_lieC (hA μ x)))
    simp only [Config.gauge, Units.val_mul, expU_val, RetainedWard.expU_inv_val]
    rw [expMul_one_apply, e, smul_comm Complex.I (t : ℂ) (l x), smul_comm Complex.I (t : ℂ) (l _), smul_comm (Complex.I * aC S) (t : ℂ), ← smul_neg]
  refine h.secondForm_eq_of_log hρ hX hsimple hGc hconn (U := fun t ↦ (t : ℂ) • formProjL S hG A) (C := fun t ↦ (expMul (aC S) (liftForm hG ((t : ℂ) • formProjL S hG A)) (fun _ _ ↦ 1)).gauge fun x ↦ expU (Complex.I • ((t : ℂ) • l x)))
    ?_ (fun μ x ↦ ?_) (fun μ x ↦ ?_) (Eventually.of_forall fun t μ x ↦ ?_) (Eventually.of_forall fun t ↦ ⟨_, fun x ↦ RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl x) t), rfl⟩)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_smul]
  · simp only [hval]
    have hL : HasFDerivAt (LogM (N := N)) (ContinuousLinearMap.id ℂ Mat) (NormedSpace.exp ((0 : ℂ) • (Complex.I • l x)) * NormedSpace.exp ((0 : ℂ) • ((Complex.I * aC S) • A μ x)) * NormedSpace.exp ((0 : ℂ) • -(Complex.I • l (x + unit _ μ)))) := by
      rw [hc0]
      exact RelativeAverage.hasFDerivAt_LogM_one
    have hd := (((hL.comp_hasDerivAt (0 : ℂ) (hc μ x)).const_smul (1 / Complex.I)).const_smul (aC S)⁻¹)
    have ht := tendsto_tangent_of_hasDerivAt hd (by
      simp only [Pi.smul_apply, Function.comp_apply]
      rw [hc0, LogM_one, smul_zero, smul_zero])
    have e : (A - D0L (aC S) RelativeAverage.oneC l) μ x = (aC S)⁻¹ • ((1 / Complex.I) • (Complex.I • l x + (Complex.I * aC S) • A μ x - Complex.I • l (x + unit _ μ))) := by
      show A μ x - (aC S)⁻¹ • (Ad (1 : Matˣ) (l (x + unit _ μ)) - l x) = _
      rw [Ad_one]
      match_scalars <;> field_simp
    rw [e]
    exact ht
  · simp only [hval]
    have ht := (hc μ x).continuousAt.tendsto.comp ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    rwa [hc0] at ht
  · have h1 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl x) t)
    have h2 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hl (x + unit _ μ)) t)
    have h3 : expMul (aC S) (liftForm hG ((t : ℂ) • formProjL S hG A)) (fun _ _ ↦ 1) μ x ∈ G.carrier := by
      have h4 := RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA μ x) (a0 S * t))
      convert h4 using 1
      refine Units.ext ?_
      have e : liftForm hG ((t : ℂ) • formProjL S hG A) μ x = (t : ℂ) • A μ x := congrArg ((t : ℂ) • ·) (lieCProj_coe hG (G.lie_subset_lieC (hA μ x)))
      rw [expMul_one_apply, e, expU_val, smul_smul, smul_smul]
      congr 2
      push_cast
      rw [mul_assoc]
    exact G.carrier.mul_mem (G.carrier.mul_mem h1 h3) (G.carrier.inv_mem h2)

include h hρ hX in
/-- **The second derivative vanishes at the gradients** of the functions with values in `𝔤^c`. -/
theorem secondForm_gradient_eq_zero (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {l : Form0 N (SequenceAverages.N0 S)} (hl : ∀ x, l x ∈ G.lieC) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) :
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG (D0L (aC S) RelativeAverage.oneC l), formProjL S hG A] = 0 := by
  have hsym : ∀ u v, fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 u v = fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 v u :=
    ((h.analyticAt_zero hρ hX).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have hr : ∀ (l' : Form0 N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)), (∀ x, l' x ∈ G.lie) → (∀ μ x, A' μ x ∈ G.lie) →
      fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 (formProjL S hG (D0L (aC S) RelativeAverage.oneC l')) (formProjL S hG A') = 0 := fun l' A' hl' hA' ↦ by
    have h1 := h.secondForm_sub_gradient hρ hX hsimple hGc hconn hA' hl'
    have h2 := h.secondForm_sub_gradient hρ hX hsimple hGc hconn hA' (l := -l') fun x ↦ by simpa using G.smul_mem_lie (hl' x) (-1)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h1 h2
    rw [map_neg, sub_neg_eq_add] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply] at h1 h2
    have h3 := hsym (formProjL S hG (D0L (aC S) RelativeAverage.oneC l')) (formProjL S hG A')
    linear_combination (1 / 4 : ℂ) * h2 - (1 / 4 : ℂ) * h1 + (1 / 2 : ℂ) * h3
  choose l₁ hl₁ l₂ hl₂ hll using hl
  choose A₁ hA₁ A₂ hA₂ hAA using hA
  have el : l = l₁ + Complex.I • l₂ := funext fun x ↦ hll x
  have eA : A = A₁ + Complex.I • A₂ := funext fun μ ↦ funext fun x ↦ hAA μ x
  rw [iteratedFDeriv_two_apply, el, eA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hr _ _ hl₁ hA₁, hr _ _ hl₁ hA₂, hr _ _ hl₂ hA₁, hr _ _ hl₂ hA₂, smul_zero, add_zero]

include h hρ hX in
/-- **The bound of the second derivative of a term at zero** in the norm of the terms, by Cauchy's estimate. -/
theorem norm_secondForm_le {A A' : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) (hA' : ∀ μ x, A' μ x ∈ G.lieC) :
    ‖iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG A, formProjL S hG A']‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) * (12 / ρ) ^ 2 * (xNormF S X j Q.βd A * xNormF S X j Q.βd A') := by
  have h1 := term_iter_bound (fieldTerm hG E X (levelPoint S j y)) _ (xNorm_isSupOf (S := S) hG X j Q.βd) (fun A ↦ xNormF_nonneg S X j Q.βd _) hρ
    (fun A hA ↦ ⟨h.analyticAt y X hX A hA.le, h.norm_le y X hX A hA.le⟩) 2 0 ((xNorm_isSupOf (S := S) hG X j Q.βd).zero_le.trans (by positivity)) ![formProjL S hG A, formProjL S hG A']
  rw [Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, xNorm_formProjL hA, xNorm_formProjL hA'] at h1
  refine h1.trans_eq ?_
  norm_num

include h hρ hX in
/-- **The second derivative at two fields which differ by a gradient and a field `R`** changes by at most `E₀ e^{-κ d_j(X)} (12/ρ)² ‖R‖_X (2‖A‖_X + ‖R‖_X)`. -/
theorem norm_secondForm_sub_le (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) {A w R : Form1 N (SequenceAverages.N0 S)} {l : Form0 N (SequenceAverages.N0 S)} (hAC : ∀ μ x, A μ x ∈ G.lieC) (hwC : ∀ μ x, w μ x ∈ G.lieC) (hl : ∀ x, l x ∈ G.lieC)
    (hw : A - w = D0L (aC S) RelativeAverage.oneC l + R) :
    ‖iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG A, formProjL S hG A] - iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG w, formProjL S hG w]‖ ≤
      E₀ * Real.exp (-κ * linearSize S j X) * (12 / ρ) ^ 2 * (xNormF S X j Q.βd R * (2 * xNormF S X j Q.βd A + xNormF S X j Q.βd R)) := by
  obtain ⟨g, hg⟩ : ∃ g : Form1 N (SequenceAverages.N0 S), g = D0L (aC S) RelativeAverage.oneC l := ⟨_, rfl⟩
  rw [← hg] at hw
  have hgC : ∀ μ x, g μ x ∈ G.lieC := fun μ x ↦ by
    rw [hg]
    show (aC S)⁻¹ • (Ad (1 : Matˣ) (l (x + unit _ μ)) - l x) ∈ G.lieCSubmodule hG
    rw [Ad_one]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hl _) (hl _))
  have hRe : R = A - w - g := by rw [hw, add_sub_cancel_left]
  have hRC : ∀ μ x, R μ x ∈ G.lieC := fun μ x ↦ by
    rw [hRe]
    exact (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (hAC μ x) (hwC μ x)) (hgC μ x)
  have hwe : w = A - R - g := by rw [hRe]; abel
  have hsym : ∀ u v, fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 u v = fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 v u :=
    ((h.analyticAt_zero hρ hX).contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have g1 := h.secondForm_gradient_eq_zero hρ hX hsimple hGc hconn hl hAC
  have g2 := h.secondForm_gradient_eq_zero hρ hX hsimple hGc hconn hl hRC
  have g3 := h.secondForm_gradient_eq_zero hρ hX hsimple hGc hconn hl hgC
  rw [← hg, iteratedFDeriv_two_apply] at g1 g2 g3
  have b1 := h.norm_secondForm_le hρ hX hRC hAC
  have b2 := h.norm_secondForm_le hρ hX hRC hRC
  rw [iteratedFDeriv_two_apply] at b1 b2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at g1 g2 g3 b1 b2
  have e : iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG A, formProjL S hG A] - iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG w, formProjL S hG w] =
      2 * fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 (formProjL S hG R) (formProjL S hG A) - fderiv ℂ (fderiv ℂ (fieldTerm hG E X (levelPoint S j y))) 0 (formProjL S hG R) (formProjL S hG R) := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hwe]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, ContinuousLinearMap.sub_apply]
    have s1 := hsym (formProjL S hG A) (formProjL S hG R)
    have s2 := hsym (formProjL S hG A) (formProjL S hG g)
    have s3 := hsym (formProjL S hG R) (formProjL S hG g)
    linear_combination s1 + s2 - s3 + 2 * g1 - 2 * g2 - g3
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith only [b1, b2]

include h hρ hX in
/-- **The second derivative of a term at a field and at the minimal configuration of its averages** (Core, the proof of `lem:cell-energy`, "The fine field"): for a field `A` with values in `𝔤` and its averages `B = a_jQ_j(1)A`, the two second derivatives at zero differ by at most `E₀ e^{-κ d_j(X)} (12/ρ)² ‖R‖_X (2‖A‖_X + ‖R‖_X)`, where `R = P f` is the response with zero averages of `f = ∂^*∂A`. -/
theorem norm_secondForm_sub_nearTerm_le (hsimple : G.IsSimple) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (hj1 : 1 ≤ j) (haV : 0 < Q.P.aV0) (c : ZoneChart S Q univ j hj) {K : LandauOperatorsConstants} {γ : ℝ}
    (hK : K.HoldsAt hG (zoneT S Q univ j hj) RelativeAverage.oneC γ) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lie) {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}
    (hB : ∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC cb A = (B cb : Mat))
    {f : Form1 N (SequenceAverages.N0 S)} (hf : f = hessLin (aC S) hG (aC_ne S) RelativeAverage.oneC A) :
    ‖iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![formProjL S hG A, formProjL S hG A] - iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B, B]‖ ≤
      E₀ * Real.exp (-κ * linearSize S j X) * (12 / ρ) ^ 2 * (xNormF S X j Q.βd (landauResponse hG (zoneT S Q univ j hj) f) *
        (2 * xNormF S X j Q.βd A + xNormF S X j Q.βd (landauResponse hG (zoneT S Q univ j hj) f))) := by
  subst hf
  obtain ⟨l, hl, hw⟩ := exists_sub_fderiv_zoneY_eq Q hj hj1 hGc hconn haV c hK hA hB
  have hBl : ∀ cb, (B cb : Mat) ∈ G.lie := fun cb ↦ by
    rw [← hB cb]
    exact G.smul_mem_lie (RetainedUnit.Qseq_oneC_mem_lie hG (zoneT S Q univ j hj) hA cb) _
  rw [h.secondForm_nearTerm hρ hX hsimple hGc hconn c hBl]
  exact h.norm_secondForm_sub_le hρ hX hsimple hGc hconn (fun μ x ↦ G.lie_subset_lieC (hA μ x)) (fun μ x ↦ G.lie_subset_lieC (zoneY_real S Q hj hGc c (C_d_mul_cubeEps_pos Q) B hBl μ x)) hl hw

end HasFieldBounds

end CoreLean.WilsonLoop

end
