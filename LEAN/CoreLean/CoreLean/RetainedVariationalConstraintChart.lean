module

public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedPrincipalLayerConstraintIdentity
public import CoreLean.CubicGradient

@[expose] public section

/-! The action and prescribed data on the principal representative chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RelativeAverage PairConcrete ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "slitLog" => (fun W : GLN => Logarithm.principalLog (W : Mat))

/-- The actual move followed by its admissible principal representative. -/
def constraintChartMove (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) : Cfg[S] :=
  let W := AverageHolo.moveC U (aC S • A)
  W.gauge (principalAdmissibleTransformation S .mean U W)

private theorem principalFactorData_identity (S : SeqDom) (U : Cfg[S]) :
    ∀ j ≤ S.k, (principalAdmissibleFactorData S .mean U U j).2 = fun _ => 1 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hv := ih (Nat.le_of_succ_le hj)
    have hc : (principalAdmissibleFactorData S .mean U U j).1 = averaged S U j := by
      rw [averaged_eq_gauge_factorDataWith S .mean slitLog U U j (Nat.le_of_succ_le hj), hv]
      funext μ x
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    funext y
    change (principalAdmissibleFactorData S .mean U U j).2 (up (hS S) S.mT S.k j y) *
      admissibleStepFactorWith S .mean slitLog U j (principalAdmissibleFactorData S .mean U U j).1 y = 1
    rw [hv, hc]
    simp [admissibleStepFactorWith, expMeanLogWith, Logarithm.principalLog]

@[simp]
theorem principalAdmissibleTransformation_self (S : SeqDom) (U : Cfg[S]) :
    principalAdmissibleTransformation S .mean U U = fun _ => 1 := by
  funext x
  let p := determiningBlockOfFine S x
  unfold principalAdmissibleTransformation admissibleTransformationWith
  change admissibleBlockRepresentativeWith S .mean slitLog U U p 0 x = 1
  unfold admissibleBlockRepresentativeWith
  rw [principalFactorData_identity S U p.val.1 p.property.1]
  symm
  refine Axial.rep_unique (p := RetainedInteriorParentChain.parent S) (fun _ _ => (1 : GLN)) ?_ ?_ 0 x
  · intros
    exact (_root_.inv_one : (1 : GLN)⁻¹ = 1).symm
  · intros
    simp only [one_mul, _root_.inv_one, mul_one]

@[simp]
theorem constraintChartMove_zero (S : SeqDom) (U : Cfg[S]) : constraintChartMove S U 0 = U := by
  unfold constraintChartMove
  simp only [smul_zero, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]
  funext μ x
  simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]

private theorem principalRelativeRatio_zero (S : SeqDom) (U : Cfg[S]) {j : ℕ} (hj : j ≤ S.k)
    (μ : Fin 4) (x : Level[S,j]) : principalRelativeRatio S U 0 j μ x = 1 := by
  have hcfg := averaged_eq_gauge_factorDataWith S .mean slitLog U U j hj
  rw [principalFactorData_identity S U j hj] at hcfg
  have hval := congrFun (congrFun hcfg μ) x
  simp only [Config.gauge, one_mul, _root_.inv_one, mul_one] at hval
  unfold principalRelativeRatio
  rw [smul_zero, RelativeAverage.moveC_zero, ← hval, mul_inv_cancel]

@[simp]
theorem principalRelativeAverage_zero (S : SeqDom) (U : Cfg[S]) :
    principalRelativeAverage S U 0 = 0 := by
  have hz (j : ℕ) (hj : j ≤ S.k) (μ : Fin 4) (x : Level[S,j]) :
      principalScaledRelativeForm S U 0 j μ x = 0 := by
    cases j with
    | zero => simp only [principalScaledRelativeForm, smul_zero, Pi.zero_apply]
    | succ j =>
      simp only [principalScaledRelativeForm, principalRelativeRatio_zero S U hj μ x, Units.val_one]
      simp [Logarithm.principalLog]
  funext c
  unfold principalRelativeAverage
  rw [hz c.scale c.property.1, smul_zero, Pi.zero_apply]

/-- The admissible transformation does not change the action of the move. -/
theorem constraintChartMove_action (S : SeqDom) (U : Cfg[S]) (A : Forms[S]) :
    action (constraintChartMove S U A) = action (AverageHolo.moveC U (aC S • A)) := by
  unfold constraintChartMove
  apply action_gauge

/-- The first variation of the action in the concrete representative chart. -/
theorem constraintChartMove_action_deriv (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg[S]) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (A : Forms[S]) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    HasDerivAt (fun t : ℂ => action (constraintChartMove S U (t • A)))
      (pairForm1 (aC S) A (current (aC S) hG U)) 0 := by
  let Γ (t : ℂ) := AverageHolo.moveC U (aC S • (t • A))
  have hΓ₀ : Γ 0 = U := by simp [Γ, RelativeAverage.moveC_zero]
  have hΓ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      HasDerivAt (fun t : ℂ => (Γ t μ x : Mat))
        (((Complex.I * aC S) • A μ x) * (Γ 0 μ x : Mat)) 0 := by
    let Z := (Complex.I * aC S) • A μ x
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) Z 0).mul_const (U μ x : Mat)
    have hFun : (fun t : ℂ => (Γ t μ x : Mat)) =
        fun t => NormedSpace.exp (t • Z) * (U μ x : Mat) := by
      funext t
      simp only [Γ, Z, AverageHolo.moveC, Units.val_mul, expU_val, Pi.smul_apply, smul_smul]
      rw [← mul_assoc Complex.I (aC S) t, mul_comm (Complex.I * aC S) t]
    rw [hFun, hΓ₀]
    simpa [Z] using h
  have h := hasDerivAt_action_curve (aC S) hG (aC_ne S) Γ (by simpa [hΓ₀] using hU) A hA hΓ
  rw [hΓ₀, ← pairForm1_apply] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => constraintChartMove_action S U (t • A))

/-- The same first variation holds along any differentiable curve in the form chart. -/
theorem constraintChartMove_action_curve (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg[S]) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (A : Forms[S]) (hA : ∀ μ x, A μ x ∈ G.lieC) (γ : ℝ → Forms[S])
    (hγ₀ : γ 0 = 0) (hγ : HasDerivAt γ A 0) :
    HasDerivAt (fun t => action (constraintChartMove S U (γ t)))
      (pairForm1 (aC S) A (current (aC S) hG U)) 0 := by
  let F := fun B : Forms[S] => action (constraintChartMove S U B)
  have he : F = fun B => action (expMul (aC S) B U) := by
    funext B
    change action (constraintChartMove S U B) = _
    rw [constraintChartMove_action]
    congr 1
    funext μ x
    simp only [expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul]
  have hF : AnalyticAt ℂ F 0 := by rw [he]; exact analyticAt_action_expMul (aC S) U 0
  let L := fderiv ℂ F 0
  have hL : HasFDerivAt F L 0 := hF.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ => t • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const A
  have hd := hL.comp_hasDerivAt_of_eq 0 hline (zero_smul ℂ A).symm
  have hValue := hd.unique (constraintChartMove_action_deriv S hG U hU A hA)
  have h := (hL.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  rwa [show (L.restrictScalars ℝ) A = L A from rfl, hValue] at h

private theorem principalConstraintQuotient_injective (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (hEq : ∀ c, constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c =
      constraintQuotientWithFactor S (principalConstraintFactor S V₀) V' V₀ c) : V = V' := by
  let B (j : ℕ) := {c : LBond S // c.scale = j}
  let pack (D : LBond S → GLN) (j : ℕ) (c : B j) := D c.val
  let unpack (D : ∀ j, B j → GLN) (c : LBond S) := D c.scale ⟨c, rfl⟩
  let factor (j : ℕ) (D : ∀ i, B i → GLN) := principalConstraintFactor S V₀ (unpack D) j
  let src (j : ℕ) (c : B j) := c.val.val.2.1
  let tgt (j : ℕ) (c : B j) := S.bend j (src j c) c.val.val.2.2
  have hLower (j : ℕ) (D D' : ∀ i, B i → GLN) (h : ∀ i < j, D i = D' i) :
      factor j D = factor j D' := by
    cases j with
    | zero => rfl
    | succ n =>
      have he := layerConfig_congr_of_layer S (unpack D) (unpack D') n
        (fun c hc => congrFun (h c.scale (by rw [hc]; exact Nat.lt_succ_self n)) ⟨c, rfl⟩)
      funext y
      simp only [factor, principalConstraintFactor, he]
  have hB (j : ℕ) (c : B j) :
      LandauConstraint.bField (id : GLN → GLN) factor src tgt (pack V) (pack V₀) j c =
        LandauConstraint.bField (id : GLN → GLN) factor src tgt (pack V') (pack V₀) j c := by
    obtain ⟨c, hc⟩ := c
    change c.scale = j at hc
    subst j
    exact hEq c
  exact congrArg unpack (LandauConstraint.data_injective (id : GLN → GLN) id factor hLower
    src tgt (pack V) (pack V') (pack V₀) (fun _ _ => rfl) (fun _ _ => rfl) hB)

/-- Equal principal relative averages give equal physical layer data. -/
theorem constraintChartMove_data_eq (S : SeqDom) (U : Cfg[S]) (A B : Forms[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hA : ∀ c, PrincipalRelativeLogDomainAt S U A c)
    (hB : ∀ c, PrincipalRelativeLogDomainAt S U B c)
    (hRel : principalRelativeAverage S U A = principalRelativeAverage S U B) :
    layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B) := by
  apply principalConstraintQuotient_injective S _ _ (layerData S U)
  intro c
  have hA' := (retained_principal_layerConstraintIdentityAt S U A c hRM (hA c)).1
  have hB' := (retained_principal_layerConstraintIdentityAt S U B c hRM (hB c)).1
  rw [hRel] at hA'
  exact hA'.symm.trans hB'

/-- On the stated logarithm chart, the layer data recover the relative average. -/
theorem constraintChartMove_relative_eq (S : SeqDom) (U : Cfg[S]) (A B : Forms[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hA : ∀ c, PrincipalRelativeLogDomainAt S U A c)
    (hB : ∀ c, PrincipalRelativeLogDomainAt S U B c)
    (hSmallA : ∀ c : LBond S, ‖(c.ac : ℂ) • principalRelativeAverage S U A c‖ < Real.log 2)
    (hSmallB : ∀ c : LBond S, ‖(c.ac : ℂ) • principalRelativeAverage S U B c‖ < Real.log 2)
    (hData : layerData S (constraintChartMove S U A) = layerData S (constraintChartMove S U B)) :
    principalRelativeAverage S U A = principalRelativeAverage S U B := by
  funext c
  have hA' := (retained_principal_layerConstraintIdentityAt S U A c hRM (hA c)).2 (hSmallA c)
  have hB' := (retained_principal_layerConstraintIdentityAt S U B c hRM (hB c)).2 (hSmallB c)
  exact hA'.trans ((congrArg (fun V => principalConstraintField S V (layerData S U) c) hData).trans hB'.symm)

/-- The zero set of the relative average is the fibre with the reference data. -/
theorem constraintChartMove_data_iff (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hA : ∀ c, PrincipalRelativeLogDomainAt S U A c)
    (hSmall : ∀ c : LBond S, ‖(c.ac : ℂ) • principalRelativeAverage S U A c‖ < Real.log 2) :
    layerData S (constraintChartMove S U A) = layerData S U ↔ principalRelativeAverage S U A = 0 := by
  have hZero : ∀ c, PrincipalRelativeLogDomainAt S U 0 c := by
    intro c _
    have hj : c.scale ≤ S.k := c.property.1
    have he := principalRelativeRatio_zero S U hj c.val.2.2 (crd S c.scale c.val.2.1)
    rw [he]
    exact Logarithm.principalLog_domain_of_norm_lt_one (by simp : ‖(1 : Mat) - 1‖ < 1)
  have hSize (c : LBond S) : ‖(c.ac : ℂ) • principalRelativeAverage S U 0 c‖ < Real.log 2 := by
    rw [principalRelativeAverage_zero, Pi.zero_apply, smul_zero, norm_zero]
    exact Real.log_pos one_lt_two
  constructor
  · intro he
    have rel := constraintChartMove_relative_eq S U A 0 hRM hA hZero hSmall hSize (by simpa using he)
    rwa [principalRelativeAverage_zero] at rel
  · intro he
    have hh : principalRelativeAverage S U A = principalRelativeAverage S U 0 := by
      rw [he, principalRelativeAverage_zero]
    simpa using constraintChartMove_data_eq S U A 0 hRM hA hZero hh

/-- A zero-layer constraint is exactly the corresponding fine form component. -/
theorem principalRelativeAverage_scale_zero (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    (c : LBond S) (hc : c.scale = 0) :
    principalRelativeAverage S U A c = A c.val.2.2 (crd S 0 c.val.2.1) := by
  obtain ⟨⟨j, y, μ⟩, h⟩ := c
  change j = 0 at hc
  subst j
  let b : LBond S := ⟨(0, y, μ), h⟩
  have ha : (b.ac : ℂ) = aC S := by
    rw [RemainderLink.ac_eq]
    change (S.L : ℂ) ^ 0 * aC S = aC S
    rw [pow_zero, one_mul]
  change (b.ac : ℂ)⁻¹ • (aC S • A μ (crd S 0 y)) = A μ (crd S 0 y)
  rw [ha, smul_smul, inv_mul_cancel₀ (aC_ne S), one_smul]

/-- The admissible chart gauge is the identity on determining blocks at level zero. -/
theorem principalAdmissibleTransformation_scale_zero (S : SeqDom) (U W : Cfg[S])
    (p : BPt S) (hp : p.val.1 = 0) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ S.Δy p.val) : principalAdmissibleTransformation S .mean U W x = 1 := by
  unfold principalAdmissibleTransformation admissibleTransformationWith
  rw [determiningBlockOfFine_eq S x p hx, admissibleBlockRepresentativeWith,
    Axial.rep_of_ge (by omega : p.val.1 ≤ 0)]
  have h (j : ℕ) (z : Level[S,j]) (hj : j = 0) :
      (principalAdmissibleFactorData S .mean U W j).2 z = 1 := by
    subst j
    rfl
  rw [h _ _ hp, _root_.inv_one]

end

end CoreLean.RetainedVariational
