module

public import CoreLean.PrincipalMatrixLogarithm
public import CoreLean.RetainedLandauConstraintInjectivity

@[expose] public section

/-! Constraint fields on the slit-plane domain of the matrix logarithm. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logUnit" => (fun W : GLN => Logarithm.principalLog (W : Mat))

/-- The endpoint factor formed with the integral logarithm. -/
def principalConstraintFactor (S : SeqDom) (V₀ V : LBond S → GLN)
    (j : ℕ) (y : Tor (ellT S.L S.mT)) : GLN := by
  classical
  exact match j with
  | 0 => 1
  | n + 1 =>
    if y ∈ S.Ω (n + 1) then 1 else
      let z := up (hS S) S.mT S.k n (crd S (n + 1) y)
      expU (((S.L : ℂ) ^ 4)⁻¹ • ∑ x, logUnit
        (blockTransport .mean (layerConfig S V n) z (hS S) x *
          (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹))

/-- The constraint field defined by the integral logarithm. -/
def principalConstraintField (S : SeqDom) (V V₀ : LBond S → GLN) (c : LBond S) : Mat :=
  (Complex.I * (c.ac : ℂ))⁻¹ •
    logUnit (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c)

/-- The two endpoint factors agree when the input ratios lie in the logarithm chart. -/
theorem principalConstraintFactor_eq_of_ratios (S : SeqDom) (V V₀ : LBond S → GLN)
    (n : ℕ) (y : Tor (ellT S.L S.mT))
    (hNear : let z := up (hS S) S.mT S.k n (crd S (n + 1) y)
      ∀ x, ‖((blockTransport .mean (layerConfig S V n) z (hS S) x *
        (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    principalConstraintFactor S V₀ V (n + 1) y = constraintFactor S .mean V V₀ (n + 1) y := by
  by_cases hy : y ∈ S.Ω (n + 1)
  · simp [principalConstraintFactor, constraintFactor, hy]
  · simp only [principalConstraintFactor, constraintFactor, if_neg hy, expMeanLog]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    exact Logarithm.principalLog_eq_LogM (hNear x)

/-- With agreement at both endpoints, the fields agree in the quotient chart. -/
theorem principalConstraintField_eq_on_chart (S : SeqDom) (V V₀ : LBond S → GLN)
    (c : LBond S)
    (h₀ : principalConstraintFactor S V₀ V c.scale c.val.2.1 =
      constraintFactor S .mean V V₀ c.scale c.val.2.1)
    (h₁ : let y := S.bend c.scale c.val.2.1 c.val.2.2
      principalConstraintFactor S V₀ V c.scale y = constraintFactor S .mean V V₀ c.scale y)
    (hNear : ‖(constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V V₀ c : Mat) -
      1‖ < 1) :
    principalConstraintField S V V₀ c = constraintField S .mean V V₀ c := by
  unfold principalConstraintField constraintQuotientWithFactor
  dsimp only at h₁
  rw [h₀, h₁]
  let Q := constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) V V₀ c
  change (Complex.I * (c.ac : ℂ))⁻¹ • logUnit Q =
    (Complex.I * (c.ac : ℂ))⁻¹ • LogM (Q : Mat)
  exact congrArg ((Complex.I * (c.ac : ℂ))⁻¹ • ·) (Logarithm.principalLog_eq_LogM hNear)

/-- The data of a representative are determined by the constraint field
on the full spectral domain of its defining quotients. -/
theorem principalConstraintField_injective (S : SeqDom) (V V' V₀ : LBond S → GLN)
    (hV : ∀ c, spectrum ℂ
      (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c : Mat) ⊆
        Complex.slitPlane)
    (hV' : ∀ c, spectrum ℂ
      (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V' V₀ c : Mat) ⊆
        Complex.slitPlane)
    (hEq : principalConstraintField S V V₀ = principalConstraintField S V' V₀) : V = V' := by
  apply constraintWithFactor_injective S V V' V₀ (principalConstraintFactor S V₀) logUnit
    _ _ _ (congrFun hEq)
  · intro D D' j h
    cases j with
    | zero => rfl
    | succ n =>
      have he := layerConfig_congr_of_layer S D D' n (fun c hc => h c (by rw [hc]; exact Nat.lt_succ_self n))
      funext y
      simp only [principalConstraintFactor, he]
  · intro c
    exact Units.ext (Logarithm.exp_principalLog (hV c))
  · intro c
    exact Units.ext (Logarithm.exp_principalLog (hV' c))

end

end CoreLean.RetainedGauge
