module

public import CoreLean.RetainedNearbyCriticalUniformStatement
public import CoreLean.RetainedNearbyCritical
public import CoreLean.RetainedLandauConstraintDataBound

@[expose] public section

/-! Real nearby layer data in the principal logarithm chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  MultiscaleAverages RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

omit [NeZero N] in
private theorem principalFactor_one (S : SeqDom) (V V₀ : LBond S → Matˣ)
    {j : ℕ} {x : Tor (ellT S.L S.mT)} (hx : x ∈ S.Ω j) :
    principalConstraintFactor S V₀ V j x = 1 := by
  cases j with
  | zero => rfl
  | succ j => simp [principalConstraintFactor, hx]

omit [NeZero N] in
private theorem nearby_principal_quotient (S : SeqDom) (V V₀ : LBond S → Matˣ)
    (hDefined : RetainedNearbyConstraintDefined S V V₀) {r : ℝ}
    (hr : r ≤ 1) (hSmall : nearbyCriticalLayerNorm S (principalConstraintField S V V₀) ≤ r)
    (c : LBond S) :
    ‖(constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c : Mat) - 1‖ ≤ 2 * r := by
  let Q := constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c
  let Z := Logarithm.principalLog (Q : Mat)
  have hZ : Complex.I • ((c.ac : ℂ) • principalConstraintField S V V₀ c) = Z := by
    change Complex.I • ((c.ac : ℂ) • ((Complex.I * (c.ac : ℂ))⁻¹ • Z)) = Z
    have hc : Complex.I * (c.ac : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr c.ac_pos.ne')
    rw [smul_smul Complex.I (c.ac : ℂ), smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hNorm : ‖Z‖ ≤ r := by
    rw [← hZ, norm_smul, Complex.norm_I, one_mul]
    exact (nearbyCritical_layer_sample S _ c).trans hSmall
  change ‖(Q : Mat) - 1‖ ≤ 2 * r
  have hExp : NormedSpace.exp Z = (Q : Mat) := Logarithm.exp_principalLog (hDefined c)
  rw [← hExp]
  exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Z).trans
    (exp_sub_one_le_two_mul (norm_nonneg Z) hNorm hr)

/-- Small principal data of a real reference field give exactly the real
constraint input of the critical-configuration theorem. -/
theorem retained_nearby_critical_data_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cRef rData : ℝ, 0 < cRef ∧ 0 < rData ∧
    ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ cRef → RegularField S hG U α →
    ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
      RetainedNearbyConstraintDefined S V (layerData S U) →
      nearbyCriticalLayerNorm S (principalConstraintField S V (layerData S U)) ≤ rData →
      principalConstraintField S V (layerData S U) = constraintField S .mean V (layerData S U) ∧
      (∀ c, expU (LogM (constraintDataQuotient S V (layerData S U) c : Mat)) =
        constraintDataQuotient S V (layerData S U) c) ∧
      ∀ c, constraintField S .mean V (layerData S U) c ∈ G.lie := by
  obtain ⟨cRef, rLog, hcRef, hrLog, hrLog', hLog, hFactors⟩ :=
    retained_layerConstraintFactors_of_interior_data G hGc h hh
  let rData := min (cRef / 2) (rLog / 2)
  have hrData : 0 < rData := lt_min (half_pos hcRef) (half_pos hrLog)
  have hRef : 2 * rData ≤ cRef := by
    have h : rData ≤ cRef / 2 := min_le_left _ _
    linarith
  have hNear : 2 * rData ≤ rLog := by
    have h : rData ≤ rLog / 2 := min_le_right _ _
    linarith
  have hRadius : rData ≤ 1 := by linarith only [hNear, hrLog']
  refine ⟨cRef, rData, hcRef, hrData, ?_⟩
  intro S hEq hSize hRM U α hα hαc hReg V hV hDefined hSmall
  let V₀ := layerData S U
  have hQ (c : LBond S) := nearby_principal_quotient S V V₀ hDefined hRadius hSmall c
  have hInner (c : LBond S) (hp : c.val.2.1 ∈ S.Ω c.scale)
      (hq : S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.Ω c.scale) :
      ‖((V c * (V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 2 * rData := by
    have hc := hQ c
    unfold constraintQuotientWithFactor at hc
    rw [principalFactor_one S V V₀ hp, principalFactor_one S V V₀ hq, _root_.inv_one, one_mul, mul_one] at hc
    exact hc
  obtain ⟨_, hEach⟩ := hFactors S hEq hSize hRM U V α (2 * rData) hα hαc
    (by positivity) hRef hReg.1 (fun j hj => (hReg.2 j hj).1) hV hInner
  have hRow (c : LBond S) :
      principalConstraintField S V V₀ c = constraintField S .mean V V₀ c ∧
      expU (LogM (constraintDataQuotient S V V₀ c : Mat)) = constraintDataQuotient S V V₀ c ∧
      constraintField S .mean V V₀ c ∈ G.lie := by
    obtain ⟨hV₀, hEndpoint⟩ := hEach c
    obtain ⟨hLeft, _, heLeft⟩ := hEndpoint false
    obtain ⟨hRight, _, heRight⟩ := hEndpoint true
    let Q := constraintDataQuotient S V V₀ c
    have hEqQ : constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c = Q := by
      dsimp only [constraintQuotientWithFactor, Q, constraintDataQuotient]
      exact congrArg₂ (fun x y => x⁻¹ * V c * y * (V₀ c)⁻¹) heLeft heRight
    have hQReal : Q ∈ G.carrier := G.carrier.mul_mem
      (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hLeft) (hV c)) hRight)
      (G.carrier.inv_mem hV₀)
    have hQNear : ‖(Q : Mat) - 1‖ ≤ rLog := by rw [← hEqQ]; exact (hQ c).trans hNear
    have hQOne : ‖(Q : Mat) - 1‖ < 1 := hQNear.trans_lt (hrLog'.trans_lt (by norm_num))
    have he := Logarithm.principalLog_eq_LogM hQOne
    refine ⟨?_, ?_, ?_⟩
    · unfold principalConstraintField
      rw [hEqQ]
      exact congrArg ((Complex.I * (c.ac : ℂ))⁻¹ • ·) he
    · rw [← he]
      apply Units.ext
      rw [expU_val]
      change NormedSpace.exp (Logarithm.principalLog (Q : Mat)) = (Q : Mat)
      apply Logarithm.exp_principalLog
      rw [← hEqQ]
      exact hDefined c
    · have hLie := (hLog Q hQReal rLog hQNear le_rfl).1
      have heScale : (((c.ac⁻¹ : ℝ) : ℂ) * (1 / Complex.I)) = (Complex.I * (c.ac : ℂ))⁻¹ := by
        rw [Complex.ofReal_inv, one_div, mul_inv_rev]
      have hScaled := G.smul_mem_lie hLie c.ac⁻¹
      rw [smul_smul, heScale] at hScaled
      exact hScaled
  exact ⟨funext fun c => (hRow c).1, fun c => (hRow c).2.1, fun c => (hRow c).2.2⟩

end

end CoreLean.RetainedVariational