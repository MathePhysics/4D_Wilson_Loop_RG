module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.RetainedAdmissiblePrincipalLog

/-!
# The constraint field of two moved data

The constraint field `𝖻(e^{iB'}V₀, e^{iB}V₀)` of Core `eq:constraint-field`, with both entries on a
polydisc about regular data `V₀`, is a holomorphic function of `(B', B)` at the pairs with
`B' = B`, where it vanishes.  So its derivative in the first entry is a holomorphic function of `B`.
In Core, `lem:complex-minimisers` this is the derivative `𝔡` of the constraint field along the data,
as a function of the base.

## Main statements

* `CoreLean.RetainedVariational.exists_analyticAt_constraintField_pair`.

## References

* Core `eq:constraint-field`, `thm:background-field`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge LatticePaths
  MultiscaleAverages BlockPaths
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The mean of the logarithms of the ratios `T(e')T(e)⁻¹` is holomorphic at the pairs of equal
entries, where its exponential is `1`. -/
private theorem analyticAt_expMeanLog_ratio {S : SeqDom} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E → Pts (hS S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {e : E}
    (hT : ∀ x, AnalyticAt ℂ (fun e' ↦ (T e' x : Mat)) e) :
    AnalyticAt ℂ (fun q : E × E ↦ (expMeanLog S (fun x ↦ T q.1 x * (T q.2 x)⁻¹) : Mat)) (e, e) ∧
      expMeanLog S (fun x ↦ T e x * (T e x)⁻¹) = 1 := by
  have hratio (x : Pts (hS S)) :
      AnalyticAt ℂ (fun q : E × E ↦ ((T q.1 x * (T q.2 x)⁻¹ : Matˣ) : Mat)) (e, e) := by
    simp only [Units.val_mul]
    exact ((hT x).comp_of_eq analyticAt_fst rfl).mul
      ((RelativeAverage.inv_analyticAt (hT x)).comp_of_eq analyticAt_snd rfl)
  have hsum : AnalyticAt ℂ (fun q : E × E ↦
      ((S.L : ℂ) ^ 4)⁻¹ • ∑ x, LogM ((T q.1 x * (T q.2 x)⁻¹ : Matˣ) : Mat)) (e, e) := by
    refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun x _ ↦ ?_)
    refine (analyticOnNhd_LogM 1 ?_).comp_of_eq (hratio x) ?_
    · simp
    · simp only [mul_inv_cancel, Units.val_one]
  constructor
  · simp only [expMeanLog, expU_val]
    exact (NormedSpace.exp_analytic _).comp_of_eq hsum rfl
  · simp only [expMeanLog, mul_inv_cancel, Units.val_one, LogM_one, Finset.sum_const_zero,
      smul_zero]
    exact Units.ext (by simp)

/-- **The constraint field of two moved data is holomorphic at the pairs of equal entries** (Core,
`eq:constraint-field`), and it vanishes there. -/
theorem exists_analyticAt_constraintField_pair (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B : LBond S → Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ r →
        AnalyticAt ℂ (fun q : (LBond S → Matrix (Fin N) (Fin N) ℂ) ×
            (LBond S → Matrix (Fin N) (Fin N) ℂ) ↦
          constraintField S .mean (retainedBackgroundMovedData V₀ q.1)
            (retainedBackgroundMovedData V₀ q.2)) (B, B) ∧
        constraintField S .mean (retainedBackgroundMovedData V₀ B)
          (retainedBackgroundMovedData V₀ B) = 0 := by
  obtain ⟨ε₀, r, hε₀, hr, htrans⟩ := retained_background_exterior_transport_on G L hL
  refine ⟨ε₀, r, hε₀, hr, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hB
  have hDan (c : LBond S) : AnalyticAt ℂ
      (fun B' : LBond S → Mat ↦ (retainedBackgroundMovedData V₀ B' c : Mat)) B :=
    retained_background_moved_data_analyticAt V₀ B c
  have hfst : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ q.1) (B, B) :=
    analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ q.2) (B, B) :=
    analyticAt_snd
  -- the factor at an end of a bond of a layer
  have hfactor (c : LBond S) (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦
        (constraintFactor S .mean (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2) c.scale p : Mat)) (B, B) ∧
      constraintFactor S .mean (retainedBackgroundMovedData V₀ B) (retainedBackgroundMovedData V₀ B) c.scale p = 1 := by
    cases hc : c.scale with
    | zero => exact ⟨analyticAt_const, rfl⟩
    | succ n =>
      by_cases hin : p ∈ S.Ω (n + 1)
      · simp only [constraintFactor, ite_eq_left hin]
        exact ⟨analyticAt_const, trivial⟩
      · simp only [constraintFactor, ite_eq_right hin]
        have hx (x : Pts (hS S)) := (htrans S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hB c n hc p hp
          hin x).2
        refine analyticAt_expMeanLog_ratio (T := fun (B' : LBond S → Mat) (x : Pts (hS S)) ↦
          blockTransport .mean (layerConfig S (retainedBackgroundMovedData V₀ B') n)
            (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x) fun x ↦ ?_
        refine ((hx x).mul (analyticAt_const (v := ((blockTransport .mean (layerConfig S V₀ n)
          (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x : Matˣ) : Mat)))).congr
            (.of_forall fun B' ↦ ?_)
        simp only [Pi.mul_apply, ← Units.val_mul]
        exact congrArg Units.val (inv_mul_cancel_right _ _)
  have hquot (c : LBond S) : (constraintFactor S .mean (retainedBackgroundMovedData V₀ B) (retainedBackgroundMovedData V₀ B) c.scale c.val.2.1)⁻¹ * retainedBackgroundMovedData V₀ B c *
      constraintFactor S .mean (retainedBackgroundMovedData V₀ B) (retainedBackgroundMovedData V₀ B) c.scale (S.bend c.scale c.val.2.1 c.val.2.2) *
        (retainedBackgroundMovedData V₀ B c)⁻¹ = 1 := by
    rw [(hfactor c _ (Or.inl rfl)).2, (hfactor c _ (Or.inr rfl)).2, inv_one, one_mul, mul_one,
      mul_inv_cancel]
  constructor
  · refine analyticAt_pi_iff.2 fun c ↦ ?_
    simp only [constraintField]
    refine AnalyticAt.fun_const_smul ((analyticOnNhd_LogM 1 ?_).comp_of_eq ?_ ?_)
    · simp
    · simp only [Units.val_mul]
      exact (((RelativeAverage.inv_analyticAt (hfactor c _ (Or.inl rfl)).1).mul
        ((hDan c).comp_of_eq hfst rfl)).mul (hfactor c _ (Or.inr rfl)).1).mul
          ((RelativeAverage.inv_analyticAt (hDan c)).comp_of_eq hsnd rfl)
    · simp only [hquot c, Units.val_one]
  · funext c
    simp only [constraintField, hquot c, Units.val_one, LogM_one, smul_zero, Pi.zero_apply]

end CoreLean.RetainedVariational
