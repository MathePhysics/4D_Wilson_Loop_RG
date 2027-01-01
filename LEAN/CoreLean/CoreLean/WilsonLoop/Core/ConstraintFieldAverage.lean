module

public import CoreLean.WilsonLoop.Core.AverageDerivative
public import CoreLean.WilsonLoop.Core.ConstraintFieldCurve
public import CoreLean.WilsonLoop.Core.ConstraintFieldGaugedMove
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeReal

/-!
# The linear average as the derivative of the constraint field

Let `V` be a complex configuration.  The averages of the gauged move of `V` by `σa₀H` have at `σ = 0` the
logarithmic derivative `Y(c) = m_V(a₀H)(c) + ν(c₋) - Ad_{V(c)}ν(c₊)`, where `m_V` is the derivative of the
averages along a move and `1 + iσν + O(σ²)` is the transformation of the gauged move.  The derivative `𝔏_V`
of the constraint field maps `Y` to `Q(V)H` (Core, `lem:collar-flow`, the identity after
`eq:linear-maps`).

## Main statements

* `CoreLean.WilsonLoop.hasDerivAt_layerData_gaugedConfig`: the derivative of the averages.
* `CoreLean.WilsonLoop.dataDeriv_averageDeriv_eq`: the identity.

## References

* Core `lem:collar-flow`, `eq:linear-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational BlockPaths Filter
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The logarithmic derivative of the averages of a gauged move** (Core, `lem:collar-flow`) at a bond of
a layer: `m_V(a₀H)(c) + ν(c₋) - Ad_{V(c)}ν(c₊)`, for the derivative `ν` of the transformation. -/
def gaugedAverageDeriv (S : SeqDom) (V : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) (c : LBond S) : Matrix (Fin N) (Fin N) ℂ :=
  averageDeriv S V c.scale c.val.2.2 (crd S c.scale c.val.2.1) (aC S • H) +
    moveGaugeDeriv S V H (crd S 0 c.val.2.1) -
    Ad (layerData S V c) (moveGaugeDeriv S V H (crd S 0 (S.bend c.scale c.val.2.1 c.val.2.2)))

/-- The transformation of the gauged move by zero is `1`. -/
theorem gaugedTransform_zero (V : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    gaugedTransform S V 0 x = 1 := by
  rw [gaugedTransform, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]

/-- **The averages of the gauged moves `σH` of `V`** have the derivative `iYV` at `σ = 0`, with `Y` of
`gaugedAverageDeriv`, at a bond below which the averages of `V` are in the domain of the mean. -/
theorem hasDerivAt_layerData_gaugedConfig {V : Config N (SequenceAverages.N0 S)}
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean V V p) {c : LBond S}
    (hV : SFCov.QGood1 (hS S) S.mT S.k V c.scale c.val.2.2 (crd S c.scale c.val.2.1))
    (H : Form1 N (SequenceAverages.N0 S)) :
    HasDerivAt (fun σ : ℂ ↦
        (layerData S (gaugedConfig S V (aC S • (σ • H))) c : Matrix (Fin N) (Fin N) ℂ))
      ((Complex.I • gaugedAverageDeriv S V H c) * (layerData S V c : Matrix (Fin N) (Fin N) ℂ)) 0 := by
  have hsize (j : ℕ) (hj : j < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j :=
    RetainedUnit.four_h_le_nn S hj
  have hline : HasDerivAt (fun σ : ℂ ↦ σ • H) H 0 := by
    have h₁ := (hasDerivAt_id (0 : ℂ)).smul_const H
    rw [one_smul] at h₁
    exact h₁
  -- the transformation of the gauged move
  have hw (x : Site (SequenceAverages.N0 S)) :
      HasDerivAt (fun σ : ℂ ↦ (gaugedTransform S V (aC S • (σ • H)) x : Mat))
        (Complex.I • moveGaugeDeriv S V H x) 0 := by
    have h₁ := (analyticAt_principalAdmissibleTransformation_zero (U := V)
      (fun j hj ↦ (by have := hsize j hj; omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)) hchart
      x).differentiableAt.hasFDerivAt
    have h₂ := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun σ : ℂ ↦ σ • H) (0 : ℂ) h₁ hline
      (zero_smul ℂ H).symm
    rw [moveGaugeDeriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact h₂
  have hw₀ (x : Site (SequenceAverages.N0 S)) : gaugedTransform S V (aC S • ((0 : ℂ) • H)) x = 1 := by
    rw [zero_smul, smul_zero, gaugedTransform_zero]
  -- the average of the move
  have hav : HasDerivAt (fun σ : ℂ ↦ (layerData S (AverageHolo.moveC V (aC S • (σ • H))) c : Mat))
      ((Complex.I • averageDeriv S V c.scale c.val.2.2 (crd S c.scale c.val.2.1) (aC S • H)) *
        (layerData S V c : Mat)) 0 := by
    have h₁ : AnalyticAt ℂ (fun X : Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (AverageHolo.moveC V X) c.scale c.val.2.2 (crd S c.scale c.val.2.1) : Mat)) 0 :=
      SFAnalytic.Mpow_analyticAt_active (h := hS S) (m := S.mT) (k := S.k)
        (fun X : Form1 N (SequenceAverages.N0 S) ↦ AverageHolo.moveC V X) (p₀ := 0)
        (fun μ z ↦ RelativeAverage.moveC_analyticAt V 0 μ z) hsize c.scale c.property.1 c.val.2.2
        (crd S c.scale c.val.2.1) (by rw [RelativeAverage.moveC_zero]; exact hV)
    exact hasDerivAt_averaged_moveC (S := S) (V := V) h₁.differentiableAt
      (K := fun σ : ℂ ↦ aC S • (σ • H)) (K' := aC S • H) (by rw [zero_smul, smul_zero])
      (hline.fun_const_smul (aC S))
  obtain ⟨p, hp⟩ : ∃ p : Site (SequenceAverages.N0 S), p = crd S 0 c.val.2.1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Site (SequenceAverages.N0 S),
      q = crd S 0 (S.bend c.scale c.val.2.1 c.val.2.2) := ⟨_, rfl⟩
  have hfun (σ : ℂ) : (layerData S (gaugedConfig S V (aC S • (σ • H))) c : Mat) =
      (gaugedTransform S V (aC S • (σ • H)) p : Mat) *
        (layerData S (AverageHolo.moveC V (aC S • (σ • H))) c : Mat) *
        (((gaugedTransform S V (aC S • (σ • H)) q)⁻¹ : (Mat)ˣ) : Mat) := by
    rw [gaugedConfig, layerData_gauge, gaugeLayerData, ← hp, ← hq, Units.val_mul, Units.val_mul]
  have hinv : HasDerivAt (fun σ : ℂ ↦ (((gaugedTransform S V (aC S • (σ • H)) q)⁻¹ : (Mat)ˣ) : Mat))
      (-(Complex.I • moveGaugeDeriv S V H q)) 0 := by
    have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (l := Ring.inverse)
      (f := fun σ : ℂ ↦ (gaugedTransform S V (aC S • (σ • H)) q : Mat)) (0 : ℂ)
      (hasFDerivAt_ringInverse (𝕜 := ℂ) (1 : (Mat)ˣ)) (hw q) (by rw [hw₀ q])
    refine (h₁.congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)).congr_deriv ?_
    · exact (Ring.inverse_unit _).symm
    · simp only [inv_one, Units.val_one, neg_apply, ContinuousLinearMap.mulLeftRight_apply, one_mul,
        mul_one]
  have h₁ := ((hw p).mul hav).mul hinv
  refine (h₁.congr_of_eventuallyEq (.of_forall hfun)).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, smul_zero, gaugedTransform_zero, RelativeAverage.moveC_zero, Units.val_one, inv_one,
    one_mul, mul_one]
  rw [gaugedAverageDeriv, ← hp, ← hq]
  obtain ⟨T, hT⟩ : ∃ T : (Mat)ˣ, T = layerData S V c := ⟨_, rfl⟩
  rw [← hT]
  simp only [Ad, smul_sub, smul_add, sub_mul, add_mul, smul_mul_assoc, mul_assoc, Units.inv_mul,
    mul_one, mul_neg, mul_smul_comm]
  abel

/-- **The derivative of the constraint field maps the derivative of the averages to `Q(V)H`** (Core,
`lem:collar-flow`, the identity `𝔏(m_W(A) - ∂Λ_WA) = Q(W)A`), at a complex configuration `V` for which the
constraint field of small gauged moves is the relative average. -/
theorem dataDeriv_averageDeriv_eq {V : Config N (SequenceAverages.N0 S)}
    (hpair : AnalyticAt ℂ (constraintPair (layerData S V)) (0, 0))
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean V V p)
    (hV : ∀ c : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k V c.scale c.val.2.2 (crd S c.scale c.val.2.1)) {c : LBond S}
    (hQ : HasFDerivAt (fun H : Form1 N (SequenceAverages.N0 S) ↦ relativeAverage S V H c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Matrix (Fin N) (Fin N) ℂ) c).comp
        (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V).toContinuousLinearMap) 0)
    (hid : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
      constraintField S .mean (layerData S (gaugedConfig S V (aC S • H))) (layerData S V) c =
        relativeAverage S V H c)
    (H : Form1 N (SequenceAverages.N0 S)) :
    dataDeriv (layerData S V) (gaugedAverageDeriv S V H) 0 c =
      Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V H c := by
  have hline : HasDerivAt (fun σ : ℂ ↦ σ • H) H 0 := by
    have h₁ := (hasDerivAt_id (0 : ℂ)).smul_const H
    rw [one_smul] at h₁
    exact h₁
  have h₁ := hasDerivAt_constraintField_curve (V₀ := layerData S V) hpair (c := c)
    (V := fun σ : ℂ ↦ layerData S (gaugedConfig S V (aC S • (σ • H)))) (Y := gaugedAverageDeriv S V H)
    (fun b _ ↦ by
      simp only [zero_smul, smul_zero, gaugedConfig, RelativeAverage.moveC_zero]
      refine congrFun (congrArg (layerData S) ?_) b
      funext μ x
      simp only [Config.gauge, gaugedTransform_zero, inv_one, one_mul, mul_one])
    (fun b _ ↦ hasDerivAt_layerData_gaugedConfig hchart (hV b) H)
  have h₂ : HasDerivAt (fun σ : ℂ ↦ relativeAverage S V (σ • H) c)
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V H c) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun σ : ℂ ↦ σ • H) (0 : ℂ) hQ hline (zero_smul ℂ H).symm
  have h₃ : Tendsto (fun σ : ℂ ↦ σ • H) (𝓝 0) (𝓝 0) := by
    have := hline.continuousAt.tendsto
    rwa [zero_smul] at this
  exact h₁.unique (h₂.congr_of_eventuallyEq (h₃.eventually hid))

end CoreLean.WilsonLoop
