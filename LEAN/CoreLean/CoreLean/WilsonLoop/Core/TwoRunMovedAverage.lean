module

public import CoreLean.RelAvgLie
public import CoreLean.RelativeAverageKernelsUniform
public import CoreLean.RemainderAnalytic
public import CoreLean.RetainedAdmissibleReal
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BlockBoxes
public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# One moved average and the shift of the constraint

Run B starts one step below run A. The first average of run B determines the initial
field of run A and the correction to its constraint.

## Main definitions

* `firstMovedField`, `firstRemainder` and `firstC2` are the dimensionful field `Y`, its
  remainder `r₁` and the polarised quadratic part `r₁⁽²⁾`.
* `levelRelativeAverage`, `levelRemainder` and `levelC2` are the corresponding quantities
  on the full lattice at any order.
* `movedAverageRadius` is the common threshold for plaquettes and the dimensionless
  field. `ZeroBackgroundAt` collects the local conclusions of Core at this threshold.

## Main statements

* `Bseq_succ_firstAverage` shifts the dimensionless recursion. Dividing by the shared
  spacing gives `levelRelativeAverage_succ_firstAverage` and `levelRemainder_succ_firstAverage`.
* `levelC2_succ_firstAverage` gives the bilinear second-order identity.
* `exists_movedAverageAt_of_le` gives the moved configuration, reality and the first two
  estimates at every radius below the common threshold, uniformly in direction and torus.

## Implementation notes

The identification `nn_succ_succ` transports order `j + 1` of B to order `j` of A,
including order zero. The shift is algebraic. We impose analyticity only for taking
second derivatives. The comparison of `c_cube` with `movedAverageRadius` is left to
the application to `lem:two-run-linearising`.

## References

* Supplement `def:two-run-step`, `lem:moved-average`(i), (ii) and the first two estimates
  of (iii), `eq:moved-average-field`.
* Core `def:relative-average`, `prop:relative-average`, `def:relative-average-order`,
  `def:constraint-field`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open MultiscaleAverages RelativeAverage RemainderLink PairConcrete

variable {N h m k : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RemainderLink

/-- The single step of Core `def:relative-average-order` at a coarse bond. -/
@[simp] theorem Phi_apply {j : ℕ} (V : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    (μ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Phi h m k j V B μ y = relLog V B (up h m k j y) μ h := rfl

/-- The one-step relative average of Core `def:relative-average-order` vanishes at zero. -/
@[simp] theorem Phi_zero {j : ℕ} (V : Config N (nn h m k j)) : Phi h m k j V 0 = 0 := by
  funext μ y
  simp only [Phi_apply, relLog_zero, Pi.zero_apply]

end RemainderLink

namespace MultiscaleAverages

variable (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (X : Form1 N (nn h m (k + 1) 0))

/-- The first field `Y(X)` in Supplement `eq:moved-average-field`, at fine spacing `a`. -/
def firstMovedField : Form1 N (nn h m k 0) :=
  (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
    Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U (a • X))

/-- The first remainder `r₁(X)` in Supplement `eq:moved-average-field`. -/
def firstRemainder : Form1 N (nn h m k 0) :=
  (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • Form1.castₗ (nn_succ_succ h m k 0)
    (fun μ y ↦ Crem U (a • X) (up h m (k + 1) 0 y) μ h)

theorem firstMovedField_apply (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstMovedField U a X μ (y.cast (nn_succ_succ h m k 0)) =
      (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • relLog U (a • X) (up h m (k + 1) 0 y) μ h := by
  rw [firstMovedField, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply,
    Form1.cast_apply_cast, Phi_apply]

theorem firstRemainder_apply (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0)) =
      (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ • Crem U (a • X) (up h m (k + 1) 0 y) μ h := by
  rw [firstRemainder, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply, Form1.cast_apply_cast]

@[simp] theorem firstMovedField_zero : firstMovedField U a 0 = 0 := by
  simp only [firstMovedField, smul_zero, Phi_zero, map_zero]

@[simp] theorem firstRemainder_zero : firstRemainder U a 0 = 0 := by
  funext μ y
  rw [firstRemainder, Pi.smul_apply, Pi.smul_apply, Form1.castₗ_apply, Form1.cast_apply_eq,
    smul_zero, Crem_zero, smul_zero]
  rfl

/-- The dimensionless first field of Supplement `eq:moved-average-field`. -/
theorem smul_firstMovedField (ha : a ≠ 0) :
    (((2 * h + 1 : ℕ) : ℂ) * a) • firstMovedField U a X =
      Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U (a • X)) :=
  smul_inv_smul₀ (mul_ne_zero (Lc_ne h) ha) _

/-- The dimensionless first remainder of Supplement `eq:moved-average-field`. -/
theorem smul_firstRemainder (ha : a ≠ 0) :
    (((2 * h + 1 : ℕ) : ℂ) * a) • firstRemainder U a X =
      Form1.castₗ (nn_succ_succ h m k 0)
        (fun μ y ↦ Crem U (a • X) (up h m (k + 1) 0 y) μ h) :=
  smul_inv_smul₀ (mul_ne_zero (Lc_ne h) ha) _

/-- Supplement `eq:moved-average-field` from Core `eq:linear-part` at the fine spacing. -/
theorem firstMovedField_eq (ha : a ≠ 0) :
    firstMovedField U a X = firstQ U X + firstRemainder U a X := by
  apply smul_right_injective _ (mul_ne_zero (Lc_ne h) ha)
  dsimp only
  rw [smul_firstMovedField U a X ha, smul_add, smul_firstRemainder U a X ha, firstQ_apply,
    ← map_smul, ← map_add]
  congr 1
  funext μ y
  rw [Phi_apply, linear_part, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Qstep_apply,
    map_smul, smul_smul]

/-- Supplement `eq:moved-average-field`, solved for the remainder as a function of the field. -/
theorem firstRemainder_eq_sub (ha : a ≠ 0) :
    firstRemainder U a = fun W ↦ firstMovedField U a W - firstQ U W := by
  funext W
  rw [firstMovedField_eq U a W ha, add_sub_cancel_left]

/-- The polarised quadratic part `r₁⁽²⁾` of the first remainder in Supplement
`lem:moved-average`(ii), with the same half-Hessian convention as Core `def:constraint-field`. -/
def firstC2 (Z : Form1 N (nn h m (k + 1) 0)) : Form1 N (nn h m k 0) :=
  (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (firstRemainder U a)) 0 X Z

theorem firstC2_apply (Z : Form1 N (nn h m (k + 1) 0)) :
    firstC2 U a X Z = (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (firstRemainder U a)) 0 X Z := rfl

section

variable {a}

/-- The derivative of the first field at zero (Supplement `eq:moved-average-field`). -/
theorem hasFDerivAt_firstMovedField
    (ha : a ≠ 0) (hU : DiffLevel U h) :
    HasFDerivAt (firstMovedField U a) (LinearMap.toContinuousLinearMap (firstQ U)) 0 := by
  let s : Form1 N (nn h m (k + 1) 0) →L[ℂ] Form1 N (nn h m (k + 1) 0) := a • .id ℂ _
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k 0)).toContinuousLinearEquiv
  have hd := Phi_hasFDerivAt h m (k + 1) 0 hU
  rw [← map_zero s] at hd
  refine ((e.hasFDerivAt.comp 0 (hd.comp 0 s.hasFDerivAt)).const_smul
    (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹).congr_fderiv ?_
  ext W : 1
  change (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
    e (((2 * h + 1 : ℕ) : ℂ) • Qstep h m (k + 1) 0 U (a • W)) = e (Qstep h m (k + 1) 0 U W)
  rw [map_smul, map_smul, map_smul, smul_smul _ a, inv_smul_smul₀ (mul_ne_zero (Lc_ne h) ha)]

/-- The regularity used when taking second-order parts in Supplement `lem:moved-average`(ii). -/
theorem analyticAt_firstMovedField
    (hU : AnLevel U h) (a : ℂ) :
    AnalyticAt ℂ (firstMovedField U a) 0 := by
  let s : Form1 N (nn h m (k + 1) 0) →L[ℂ] Form1 N (nn h m (k + 1) 0) := a • .id ℂ _
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k 0)).toContinuousLinearEquiv
  have hΦ := (Phi_analyticAt h m (k + 1) 0 hU).comp_of_eq (s.analyticAt 0) (map_zero s)
  exact ((e.toContinuousLinearMap.analyticAt _).comp hΦ).const_smul
    (c := (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹)

end

/-- One logarithmic step commutes with the identification of shared lattices
(Core `def:relative-average-order`). -/
theorem castₗ_Phi_succ (j : ℕ) (V : Config N (nn h m (k + 1) (j + 1)))
    (B : Form1 N (nn h m (k + 1) (j + 1))) :
    Form1.castₗ (nn_succ_succ h m k (j + 1)) (Phi h m (k + 1) (j + 1) V B) =
      Phi h m k j (V.cast (nn_succ_succ h m k j)) (Form1.castₗ (nn_succ_succ h m k j) B) :=
  cast_coarsen h (fun _ _ W A x μ ↦ relLog W A x μ h) _ _ V B

end MultiscaleAverages

namespace PairConcrete

variable (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- The iterate at a shared order, in dimensionless units (Supplement `lem:moved-average`(ii)).
The recursion alone suffices, even for a general background averaging rule. -/
theorem Bseq_succ_firstAverage (U : Config N (nn h m (k + 1) 0))
    (B : Form1 N (nn h m (k + 1) 0)) (j : ℕ) :
    Form1.castₗ (nn_succ_succ h m k j) (Bseq h m (k + 1) inN log U B (j + 1)) =
      Bseq h m k inN log (firstAverage inN log U)
        (Form1.castₗ (nn_succ_succ h m k 0) (Phi h m (k + 1) 0 U B)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Form1.castₗ _ (Phi h m (k + 1) (j + 1) (Mpow h m (k + 1) inN log U (j + 1))
      (Bseq h m (k + 1) inN log U B (j + 1))) = _
    rw [castₗ_Phi_succ, Mpow_succ_cast, ih]
    rfl

/-- Core `def:constraint-field`(i), on the full lattice at order `j` with initial spacing `a`. -/
def levelRelativeAverage (U : Config N (nn h m k 0)) (a : ℂ) (j : ℕ)
    (X : Form1 N (nn h m k 0)) : Form1 N (nn h m k j) :=
  (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹ • Bseq h m k inN log U (a • X) j

/-- Core `eq:sequence-average`, solved for the remainder on the full lattice at order `j`. -/
def levelRemainder (U : Config N (nn h m k 0)) (a : ℂ) (j : ℕ)
    (X : Form1 N (nn h m k 0)) : Form1 N (nn h m k j) :=
  levelRelativeAverage inN log U a j X - Qcomp h m k inN log U j X

variable (U : Config N (nn h m (k + 1) 0)) (a : ℂ) (j : ℕ) (X : Form1 N (nn h m (k + 1) 0))

/-- The identity `𝖷ᴮ(X) = 𝖷ᴬ(Y(X))` of Supplement `lem:moved-average`(ii). -/
theorem levelRelativeAverage_succ_firstAverage (ha : a ≠ 0) :
    Form1.castₗ (nn_succ_succ h m k j) (levelRelativeAverage inN log U a (j + 1) X) =
      levelRelativeAverage inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j
        (firstMovedField U a X) := by
  rw [levelRelativeAverage, map_smul, Bseq_succ_firstAverage, levelRelativeAverage,
    smul_firstMovedField U a X ha, pow_succ, mul_assoc]

/-- The shift of the remainder, `𝖢ᴮ(X) = 𝖢ᴬ(Y(X)) + Qᴬr₁(X)`
(Supplement `lem:moved-average`(ii)), including the empty product of run A. -/
theorem levelRemainder_succ_firstAverage (ha : a ≠ 0) :
    Form1.castₗ (nn_succ_succ h m k j) (levelRemainder inN log U a (j + 1) X) =
      levelRemainder inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j
        (firstMovedField U a X) +
      Qcomp h m k inN log (firstAverage inN log U) j (firstRemainder U a X) := by
  rw [levelRemainder, map_sub, levelRelativeAverage_succ_firstAverage inN log U a j X ha,
    castₗ_Qcomp_succ, levelRemainder, firstMovedField_eq U a X ha, map_add]
  abel

/-! ### Second-order parts -/

section Second

variable {inN log} {V : Config N (nn h m k 0)} {a : ℂ} {j : ℕ}

/-- The remainder on a full lattice is analytic at zero (Core `def:relative-average-order`). -/
theorem analyticAt_levelRemainder (hV : ∀ i < j, AnLevel (Mpow h m k inN log V i) h) (a : ℂ) :
    AnalyticAt ℂ (levelRemainder inN log V a j) 0 := by
  let s : Form1 N (nn h m k 0) →L[ℂ] Form1 N (nn h m k 0) := a • .id ℂ _
  have hB := (Bseq_analyticAt h m k inN log V j hV j le_rfl).comp_of_eq
    (s.analyticAt 0) (map_zero s)
  exact (hB.const_smul (c := (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹)).sub
    ((LinearMap.toContinuousLinearMap (Qcomp h m k inN log V j)).analyticAt 0)

/-- The remainder has zero first derivative (Core `eq:composite-linear-part`). -/
theorem fderiv_levelRemainder_zero (ha : a ≠ 0)
    (hV : ∀ i < j, DiffLevel (Mpow h m k inN log V i) h) :
    fderiv ℂ (levelRemainder inN log V a j) 0 = 0 := by
  let s : Form1 N (nn h m k 0) →L[ℂ] Form1 N (nn h m k 0) := a • .id ℂ _
  let Q := LinearMap.toContinuousLinearMap (Qcomp h m k inN log V j)
  have hB := Bseq_hasFDerivAt h m k inN log V j hV j le_rfl
  rw [← map_zero s] at hB
  have hd := ((hB.comp 0 s.hasFDerivAt).const_smul
    (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹).sub (Q.hasFDerivAt (x := 0))
  refine hd.fderiv.trans (sub_eq_zero.mpr ?_)
  ext W : 1
  change (((2 * h + 1 : ℕ) : ℂ) ^ j * a)⁻¹ •
    (((2 * h + 1 : ℕ) : ℂ) ^ j • Q (a • W)) = Q W
  rw [map_smul, smul_smul _ a, inv_smul_smul₀ (mul_ne_zero (pow_ne_zero _ (Lc_ne h)) ha)]

end Second

/-- The bilinear second-order part of the remainder on a full lattice
(Supplement `lem:moved-average`(ii), Core `def:constraint-field`). -/
def levelC2 (V : Config N (nn h m k 0)) (a : ℂ) (j : ℕ) (X Z : Form1 N (nn h m k 0)) :
    Form1 N (nn h m k j) :=
  (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (levelRemainder inN log V a j)) 0 X Z

open Lattices SequenceAverages SequenceIndex

/-- The dimensionless remainder of Core `def:relative-average-order` is the level remainder
multiplied by the spacing at the bond. -/
theorem Cseq_eq_levelRemainder (S : SeqDom) (V : Config N (SequenceAverages.N0 S))
    (c : LBond S) (A : Form1 N (SequenceAverages.N0 S)) :
    Cseq S inN log V c A = (c.ac : ℂ) •
      levelRemainder inN log V (aC S) c.1.1 A c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  rw [Cseq, Lseq_apply, Qseq_apply]
  simp only [levelRemainder, levelRelativeAverage, Pi.sub_apply, Pi.smul_apply, smul_sub,
    ← ac_eq S c, smul_inv_smul₀ hc, remMap]

/-- Core `def:constraint-field` on a layer bond, with the factor `1/2` of `PairConcrete.C2`. -/
theorem C2_eq_levelC2 (S : SeqDom) (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ i < S.k, AnLevel (Mpow (hS S) S.mT S.k inN log V i) (hS S))
    (c : LBond S) (A B : Form1 N (SequenceAverages.N0 S)) :
    C2 S inN log V A B c =
      levelC2 inN log V (aC S) c.1.1 A B c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  let e : Form1 N (nn (hS S) S.mT S.k c.1.1) →L[ℂ] Mat :=
    (c.ac : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ Mat)
      (crd S c.1.1 c.1.2.1)).comp (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 ↦ Site (nn (hS S) S.mT S.k c.1.1) → Mat) c.1.2.2)
  have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
  have he : Cseq S inN log V c = fun W ↦ e (levelRemainder inN log V (aC S) c.1.1 W) := by
    exact funext (Cseq_eq_levelRemainder inN log S V c)
  have h := analyticAt_levelRemainder (j := c.1.1) (fun i hi ↦ hV i (hi.trans_le c.2.1)) (aC S)
  rw [C2_eq_remainder_of_levels S inN log V hV, he,
    e.fderiv_fderiv_comp_left_apply h.contDiffAt]
  simp only [e, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, levelC2, Pi.smul_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **The shift of the second-order part** (Supplement `lem:moved-average`(ii)), polarised.
The diagonal `Z = X` gives the printed identity. -/
theorem levelC2_succ_firstAverage (ha : a ≠ 0) (hU : AnLevel U h)
    (hA : ∀ i < j, AnLevel (Mpow h m k inN log (firstAverage inN log U) i) h)
    (Z : Form1 N (nn h m (k + 1) 0)) :
    Form1.castₗ (nn_succ_succ h m k j) (levelC2 inN log U a (j + 1) X Z) =
      levelC2 inN log (firstAverage inN log U) ((2 * h + 1 : ℕ) * a) j (firstQ U X) (firstQ U Z) +
      Qcomp h m k inN log (firstAverage inN log U) j (firstC2 U a X Z) := by
  let b := ((2 * h + 1 : ℕ) : ℂ) * a
  let R := levelRemainder inN log (firstAverage inN log U) b j
  let Q := LinearMap.toContinuousLinearMap (Qcomp h m k inN log (firstAverage inN log U) j)
  let e := (Form1.castₗ (N := N) (nn_succ_succ h m k j)).toContinuousLinearEquiv
  have hY : ContDiffAt ℂ 2 (firstMovedField U a) 0 := (analyticAt_firstMovedField U hU a).contDiffAt
  have hr : ContDiffAt ℂ 2 (firstRemainder U a) 0 := by
    rw [firstRemainder_eq_sub U a ha]
    exact hY.sub (LinearMap.toContinuousLinearMap (firstQ U)).contDiff.contDiffAt
  have hR : ContDiffAt ℂ 2 R (firstMovedField U a 0) := by
    rw [firstMovedField_zero]
    exact (analyticAt_levelRemainder hA b).contDiffAt
  -- The outer remainder has no linear term, so the Hessian of Y drops out.
  have hD := fderiv_fderiv_comp_apply hR hY X Z
  rw [firstMovedField_zero, (hasFDerivAt_firstMovedField U ha hU.diffLevel).fderiv,
    fderiv_levelRemainder_zero (mul_ne_zero (Lc_ne h) ha)
      (fun i hi ↦ (hA i hi).diffLevel), zero_apply, add_zero] at hD
  -- Transport the Hessian through the cast and use the exact shift.
  have he : e ∘ levelRemainder inN log U a (j + 1) =
      fun W ↦ (R ∘ firstMovedField U a) W + Q (firstRemainder U a W) :=
    funext fun W ↦ levelRemainder_succ_firstAverage inN log U a j W ha
  have hess := (ContinuousLinearEquiv.refl ℂ _).fderiv_fderiv_comp_comp_symm_apply e
    (levelRemainder inN log U a (j + 1)) 0 X Z
  change fderiv ℂ (fderiv ℂ (e ∘ levelRemainder inN log U a (j + 1))) 0 X Z =
    e (fderiv ℂ (fderiv ℂ (levelRemainder inN log U a (j + 1))) 0 X Z) at hess
  rw [he, fderiv_fderiv_add (g := fun W ↦ Q (firstRemainder U a W))
    (hR.comp 0 hY) (Q.contDiff.contDiffAt.comp 0 hr),
    add_apply, add_apply, hD, Q.fderiv_fderiv_comp_left_apply hr] at hess
  rw [levelC2, map_smul, levelC2, firstC2_apply, map_smul, ← smul_add]
  exact congrArg ((2 : ℂ)⁻¹ • ·) hess.symm

end PairConcrete

namespace MultiscaleAverages

open AverageHolo LatticeKappa LatticePaths RegularAverages BlockHolonomies

/-- The derivative at a bond of the rescaled remainder in Supplement
`eq:moved-average-field`, on the differentiability domain of Core `prop:relative-average`. -/
theorem hasFDerivAt_firstRemainder_apply (U : Config N (nn h m (k + 1) 0)) (a : ℂ)
    (X : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1))
    (hd : DifferentiableAt ℂ (fun B ↦ relLog U B (up h m (k + 1) 0 y) μ h) (a • X)) :
    HasFDerivAt (fun W ↦ firstRemainder U a W μ (y.cast (nn_succ_succ h m k 0)))
      ((((2 * h + 1 : ℕ) : ℂ) * a)⁻¹ •
        (fderiv ℂ (fun B ↦ Crem U B (up h m (k + 1) 0 y) μ h) (a • X)).comp
          (a • ContinuousLinearMap.id ℂ _)) X := by
  have hC : DifferentiableAt ℂ (fun W ↦ Crem U W (up h m (k + 1) 0 y) μ h) (a • X) :=
    hd.sub ((Qlin U _ μ h).differentiableAt.const_smul ((2 * h + 1 : ℕ) : ℂ))
  simp_rw [firstRemainder_apply]
  exact (hC.hasFDerivAt.comp X ((hasFDerivAt_id X).const_smul a)).const_smul
    (((2 * h + 1 : ℕ) : ℂ) * a)⁻¹

/-! ### The common radius of the relative average -/

/-- Common smallness radius for the plaquette bound and the dimensionless field in
Supplement `lem:moved-average`. This is the minimum of the radii for Core
`prop:relative-average` at zero background perturbation and the two site-factor thresholds,
over all four directions. The consumer `lem:two-run-linearising` must check
`c_cube ≤ movedAverageRadius G hG h` when using admissibility in `def:two-run-step`(ii).
The plaquette estimate in (iv) alone gives no such comparison. -/
def movedAverageRadius [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) : ℝ :=
  let L : ℝ := (2 * h + 1 : ℕ)
  let δ := (RetainedGauge.siteFactor_mem_of_real G hG).choose
  min (relAvg_near_uniform (N := N) h).choose <|
  min (relative_average_box_uniform (N := N) h).choose <|
  min (δ / (200 * Real.sqrt N * L ^ 2)) <|
  min (δ / (48 * Real.pi * L)) <|
  Finset.univ.inf' Finset.univ_nonempty fun μ ↦
    min (relative_average_lie G hG h μ).choose <|
    min (relative_average_lieC G hG h μ).choose
      (relLog_core_differentiableAt (N := N) h μ).choose

/-- Comparing a proposed radius with all the bounds needed in `lem:moved-average`(i),(iii). -/
theorem le_movedAverageRadius_iff [NeZero N] {G : GaugeGroup N} {hG : IsClosed G.mats} {c : ℝ} :
    c ≤ movedAverageRadius G hG h ↔
      c ≤ (relAvg_near_uniform (N := N) h).choose ∧
      c ≤ (relative_average_box_uniform (N := N) h).choose ∧
      c ≤ (RetainedGauge.siteFactor_mem_of_real G hG).choose /
        (200 * Real.sqrt N * ((2 * h + 1 : ℕ) : ℝ) ^ 2) ∧
      c ≤ (RetainedGauge.siteFactor_mem_of_real G hG).choose /
        (48 * Real.pi * (2 * h + 1 : ℕ)) ∧
      ∀ μ, c ≤ (relative_average_lie G hG h μ).choose ∧
        c ≤ (relative_average_lieC G hG h μ).choose ∧
        c ≤ (relLog_core_differentiableAt (N := N) h μ).choose := by
  simp only [movedAverageRadius, le_min_iff, Finset.le_inf'_iff, Finset.mem_univ,
    forall_true_left]

/-- The common radius of Supplement `lem:moved-average` is positive independently of the torus. -/
theorem movedAverageRadius_pos [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) :
    0 < movedAverageRadius G hG h := by
  have hN := NeZero.pos N
  have hδ := (RetainedGauge.siteFactor_mem_of_real G hG).choose_spec.1
  have hπ := Real.pi_pos
  refine lt_min (relAvg_near_uniform (N := N) h).choose_spec.1 ?_
  obtain ⟨_, _, _, _, hc, _⟩ := (relative_average_box_uniform (N := N) h).choose_spec
  refine lt_min hc (lt_min (by positivity) (lt_min (by positivity) ?_))
  exact (Finset.lt_inf'_iff _).2 fun μ _ ↦
    lt_min (relative_average_lie G hG h μ).choose_spec.1
      (lt_min (relative_average_lieC G hG h μ).choose_spec.1
        (relLog_core_differentiableAt (N := N) h μ).choose_spec.1)

/-- Core `prop:relative-average` at one bond with `A' = 0`. The analytic conclusions only
require a gauge field. The Lie algebra and site-factor conclusions use its values in `G`. -/
structure ZeroBackgroundAt {n : ℕ} [NeZero n] (G : GaugeGroup N) (U : Config N n)
    (B : Form1 N n) (w : Site n) (μ : Fin 4) (h : ℕ) [DecidablePred (InBoxB w h μ)]
    (C₂ C₃ : ℝ) : Prop where
  near : ‖(relAvg U B w μ h : Mat) - 1‖ < 1
  diff : DifferentiableAt ℂ (fun W ↦ relLog U W w μ h) B
  norm_le : ‖Crem U B w μ h‖ ≤ C₂ * ‖restrictF B (InBoxB w h μ)‖ ^ 2
  deriv_le : ∀ Z, ‖fderiv ℂ (fun W ↦ Crem U W w μ h) B Z‖ ≤
    C₃ * ‖restrictF B (InBoxB w h μ)‖ * ‖restrictF Z (InBoxB w h μ)‖
  complex : IsGField G U → (∀ ρ z, B ρ z ∈ G.lieC) → relLog U B w μ h ∈ G.lieC
  real : IsGField G U → (∀ ρ z, B ρ z ∈ G.lie) → relLog U B w μ h ∈ G.lie
  site : 1 ≤ h → IsGField G U → (∀ ρ z, B ρ z ∈ G.lie) →
    siteFactor U B w h ∈ G.carrier ∧ siteFactor U B (cPlus w μ h) h ∈ G.carrier

/-- Core `eq:site-factor` at the two endpoints of the bond. Only bonds with both ends
in the box contribute to the smallness hypothesis. -/
private theorem siteFactor_mem_ends [NeZero N] {G : GaugeGroup N} (hG : IsClosed G.mats)
    {n : ℕ} [NeZero n] {U : Config N n} {B : Form1 N n} {w : Site n} {μ : Fin 4}
    [DecidablePred (InBoxB w h μ)] (hn : 4 * h + 2 ≤ n)
    (hbox : PlaqBoundHS U (boxR w (loD h) (hiD h μ μ)) (movedAverageRadius G hG h))
    (hB : ‖restrictF B (InBoxB w h μ)‖ < movedAverageRadius G hG h)
    (hh : 1 ≤ h) (hU : IsGField G U) (hBr : ∀ ρ z, B ρ z ∈ G.lie) :
    siteFactor U B w h ∈ G.carrier ∧ siteFactor U B (cPlus w μ h) h ∈ G.carrier := by
  obtain ⟨-, -, hp, hb, -⟩ := le_movedAverageRadius_iff.mp
    (le_refl (movedAverageRadius G hG h))
  have bm (x : Site n) {z : Site n} (hz : z ∈ RegB x h) : AxialReference.Bm x h z := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact AxialReference.bm_ofs hn hv
  have hv (x : Site n) (hx : RegB x h ⊆ boxR w (loD h) (hiD h μ μ))
      (hi : ∀ z ∈ RegB x h, InBoxB w h μ z) : siteFactor U B x h ∈ G.carrier := by
    apply (RetainedGauge.siteFactor_mem_of_real G hG).choose_spec.2 U hU B hBr x h hh
      (hbox.mono hx hp)
    intro ρ z hz hz'
    rw [← restrictF_box_apply B (show BoxBond w h μ ρ z from ⟨hi z hz, hi _ hz'⟩)]
    exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)).trans (hB.le.trans hb)
  exact ⟨hv w (regB_subset_boxR w μ) (fun _ hz ↦ Or.inl (bm w hz)),
    hv _ (regB_cPlus_subset_boxR w μ) (fun _ hz ↦ Or.inr (bp_of_bm_plus hn (bm _ hz)))⟩

/-- The zero-background kernels of Core `prop:relative-average` on any box. The same
constants work in every direction and on every torus that holds the box. -/
theorem exists_zeroBackgroundAt [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n →
      ∀ (w : Site n) (μ : Fin 4) [DecidablePred (InBoxB w h μ)],
        PlaqBoundHS U (boxR w (loD h) (hiD h μ μ)) (movedAverageRadius G hG h) →
      ∀ B : Form1 N n, ‖restrictF B (InBoxB w h μ)‖ < movedAverageRadius G hG h →
        ZeroBackgroundAt G U B w μ h C₂ C₃ := by
  let c := movedAverageRadius G hG h
  have hc := (movedAverageRadius_pos G hG h).le
  obtain ⟨hc₁, hc₂, -, -, hμ⟩ := le_movedAverageRadius_iff.mp (le_refl c)
  obtain ⟨_, _, C₂, C₃, _, -, -, h₂, h₃, bound⟩ :=
    (relative_average_box_uniform (N := N) h).choose_spec
  refine ⟨C₂, C₃, h₂, h₃, ?_⟩
  intro n _ U hU hn w μ _ hbox B hB
  obtain ⟨hr, hr', hd⟩ := hμ μ
  have hz : ∀ ρ z, BoxBond w h μ ρ z → ‖(0 : Form1 N n) ρ z‖ ≤ 0 :=
    fun _ _ _ ↦ norm_zero.le
  have near := (relAvg_near_uniform (N := N) h).choose_spec.2 μ U hU hn w c 0 hc le_rfl
    hc₁ (hc.trans hc₁) hbox 0 hz B (hB.trans_le hc₁)
  have diff := (relLog_core_differentiableAt (N := N) h μ).choose_spec.2 U hU hn w c 0
    hc le_rfl hd (hc.trans hd) hbox 0 hz B (hB.trans_le hd)
  have bd := (bound μ U hU hn w c 0 hc le_rfl hc₂ (hc.trans hc₂) hbox 0 hz B).2.2
    (hB.trans_le hc₂)
  rw [RelativeAverage.moveC_zero] at near diff bd
  refine ⟨near, diff, bd.1, bd.2, ?_, ?_, siteFactor_mem_ends hG (by omega) hbox hB⟩
  · intro hV hC
    let 𝔤 := G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG)
    simpa only [RelativeAverage.moveC_zero] using
      (relative_average_lieC G hG h μ).choose_spec.2 U hV hn w c 0 hc le_rfl hr' (hc.trans hr')
        hbox 0 (fun _ _ ↦ 𝔤.zero_mem) hz B hC (hB.trans_le hr')
  · intro hV hR
    simpa only [RelativeAverage.moveC_zero] using
      (relative_average_lie G hG h μ).choose_spec.2 U hV hn w c 0 hc le_rfl hr (hc.trans hr)
        hbox 0 (fun _ _ ↦ G.zero_mem_lie) hz B hR (hB.trans_le hr)

section

local notation "toRunA" => Site.cast (nn_succ_succ h m k 0)
local notation "fineSite" => up h m (k + 1) 0
local notation "canonicalAverage" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

open Classical in
/-- The one-bond conclusions of Supplement `lem:moved-average`(i) and the first two bounds
of (iii). The background average uses the holomorphic rule of Core `eq:average-of-product`.
Here `a` and `t` denote `a_{-1}` and `a_n`. We retain the sharper factor `L⁻²` in the proof.
The derivative is evaluated on the bond before taking the supremum. -/
structure MovedAverageAt (G : GaugeGroup N) (U : Config N (nn h m (k + 1) 0))
    (a t : ℝ) (X : Form1 N (nn h m (k + 1) 0)) (μ : Fin 4) (y : Site (nn h m (k + 1) 1))
    (C₂ C₃ : ℝ) : Prop where
  move :
    canonicalAverage (moveC U ((a : ℂ) • X)) μ (toRunA y) =
      siteFactor U ((a : ℂ) • X) (fineSite y) h *
        expU (Complex.I • ((((2 * h + 1 : ℕ) : ℂ) * a) •
          firstMovedField U a X μ (toRunA y))) *
        canonicalAverage U μ (toRunA y) *
        (siteFactor U ((a : ℂ) • X) (cPlus (fineSite y) μ h) h)⁻¹
  complex : (∀ ν z, X ν z ∈ G.lieC) →
    firstMovedField U a X μ (toRunA y) ∈ G.lieC
  real : (∀ ν z, X ν z ∈ G.lie) →
    firstMovedField U a X μ (toRunA y) ∈ G.lie ∧
    siteFactor U ((a : ℂ) • X) (fineSite y) h ∈ G.carrier ∧
    siteFactor U ((a : ℂ) • X) (cPlus (fineSite y) μ h) h ∈ G.carrier
  norm_le :
    t * ‖firstRemainder U a X μ (toRunA y)‖ ≤
      C₂ * (((2 * h + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ((2 * h + 1 : ℕ) * a / t) *
        (t * ‖restrictBoxL (fineSite y) h μ X‖) ^ 2
  diff : DifferentiableAt ℂ
    (fun W ↦ firstRemainder U a W μ (toRunA y)) X
  deriv_le : ∀ Z,
    t * ‖fderiv ℂ (fun W ↦ firstRemainder U a W μ (toRunA y)) X Z‖ ≤
      C₃ * ((2 * h + 1 : ℕ) * a / t) * (t * ‖X‖) * (t * ‖Z‖)

end

/-- Rescaling the quadratic and derivative estimates in Supplement `lem:moved-average`(iii). -/
private theorem rescale_firstRemainder {l : ℕ} (hl : 0 < l) {a t C x z : ℝ} (ha : 0 < a)
    (ht : 0 < t) {M : Mat} (hM : ‖M‖ ≤ C * (a * x) * (a * z)) :
    t * ‖((l : ℂ) * a)⁻¹ • M‖ ≤ C * ((l : ℝ)⁻¹) ^ 2 * (l * a / t) * (t * x) * (t * z) := by
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by positivity)) ht.le).trans ?_
  exact le_of_eq (by field_simp)

open Classical in
/-- Supplement `lem:moved-average`(i) and the first two estimates of (iii) for any
radius at most `movedAverageRadius`, testing only the bonds of the box of the average. -/
theorem exists_movedAverageAt_of_restrictF [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) {c : ℝ} (hc : c ≤ movedAverageRadius G hG h) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {m k : ℕ}, 1 ≤ m + k → ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (R : Set (Site (nn h m (k + 1) 0))) (ω : ℝ), PlaqBoundHS U R ω → ω ≤ c →
      ∀ (a t : ℝ), 0 < a → 0 < t → ∀ X : Form1 N (nn h m (k + 1) 0),
      ∀ (μ : Fin 4) (y : Site (nn h m (k + 1) 1)),
        ‖restrictF ((a : ℂ) • X) (InBoxB (up h m (k + 1) 0 y) h μ)‖ < c →
        boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ μ) ⊆ R → MovedAverageAt G U a t X μ y C₂ C₃ := by
  classical
  let L : ℝ := (2 * h + 1 : ℕ)
  obtain ⟨C₂, C₃, h₂, h₃, kernel⟩ := exists_zeroBackgroundAt G hG h
  refine ⟨C₂, C₃ * (L⁻¹) ^ 2, h₂, by positivity, ?_⟩
  intro m k hmk U hU R ω hP hω a t ha ht X μ y hX hy
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  let w := up h m (k + 1) 0 y
  have H := kernel U hU.gauge hn w μ (hP.mono hy (hω.trans hc)) ((a : ℂ) • X)
    (hX.trans_le hc)
  have hD := hasFDerivAt_firstRemainder_apply U a X μ y H.diff
  refine ⟨?_, ?_, ?_, ?_, hD.differentiableAt, ?_⟩
  · rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM, firstAverage, Config.cast_apply_cast,
      Mcfg_LogM, firstMovedField_apply,
      smul_inv_smul₀ (mul_ne_zero (Lc_ne h) (Complex.ofReal_ne_zero.mpr ha.ne'))]
    exact avgM_moveC _ _ _ _ _ H.near
  · intro hcomplex
    let 𝔤 := G.lieCSubmodule (GaugeGroup.lieInput_of_isClosed hG)
    rw [firstMovedField_apply]
    exact 𝔤.smul_mem _ (H.complex hU fun ρ z ↦ 𝔤.smul_mem (a : ℂ) (hcomplex ρ z))
  · intro hreal
    have hBr : ∀ ρ z, ((a : ℂ) • X) ρ z ∈ G.lie := fun ρ z ↦ G.smul_mem_lie (hreal ρ z) a
    refine ⟨?_, H.site hh hU hBr⟩
    rw [firstMovedField_apply]
    simpa only [L, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast] using
      G.smul_mem_lie (H.real hU hBr) (L * a)⁻¹
  · rw [firstRemainder_apply, sq (t * _), ← mul_assoc]
    apply rescale_firstRemainder (by omega) ha ht
    simpa only [← restrictBoxL_apply, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, sq, mul_assoc] using H.norm_le
  · intro Z
    rw [hD.fderiv]
    apply rescale_firstRemainder (l := 2 * h + 1) (by omega) ha ht
    have hZ := (H.deriv_le ((a : ℂ) • Z)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_restrictF_le _ _) h₃)
        (norm_restrictF_le _ _) (norm_nonneg _) (by positivity))
    simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hZ
    exact hZ

/-- Supplement `lem:moved-average`(i) and the first two estimates of (iii) for any
radius at most `movedAverageRadius`. -/
theorem exists_movedAverageAt_of_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) {c : ℝ} (hc : c ≤ movedAverageRadius G hG h) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {m k : ℕ}, 1 ≤ m + k → ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (R : Set (Site (nn h m (k + 1) 0))) (ω : ℝ), PlaqBoundHS U R ω → ω ≤ c →
      ∀ (a t : ℝ), 0 < a → 0 < t → ∀ X : Form1 N (nn h m (k + 1) 0), ‖(a : ℂ) • X‖ < c →
      ∀ (μ : Fin 4) (y : Site (nn h m (k + 1) 1)),
        boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ μ) ⊆ R → MovedAverageAt G U a t X μ y C₂ C₃ := by
  classical
  obtain ⟨C₂, C₃, h₂, h₃, H⟩ := exists_movedAverageAt_of_restrictF G hG h hh hc
  refine ⟨C₂, C₃, h₂, h₃, ?_⟩
  intro m k hmk U hU R ω hP hω a t ha ht X hX μ y hy
  exact H hmk U hU R ω hP hω a t ha ht X μ y ((norm_restrictF_le _ _).trans_lt hX) hy

/-- **One moved average**, Supplement `lem:moved-average`(i) and the first two estimates
of (iii). The Core `prop:relative-average` radius `movedAverageRadius G hG h` works at
every bond in the region `R`. For `ω = α(a/t)²` from `def:two-run-step`(iv), the consumer
must verify `ω ≤ movedAverageRadius G hG h`.
Only the plaquettes in the box of the bond are used. The torus condition includes
`m = 0` when run A has at least one averaging level. -/
theorem exists_movedAverageAt [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C₂ C₃ : ℝ, 0 < c ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {m k : ℕ}, 1 ≤ m + k → ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (R : Set (Site (nn h m (k + 1) 0))) (ω : ℝ), PlaqBoundHS U R ω → ω ≤ c →
      ∀ (a t : ℝ), 0 < a → 0 < t → ∀ X : Form1 N (nn h m (k + 1) 0), ‖(a : ℂ) • X‖ < c →
      ∀ (μ : Fin 4) (y : Site (nn h m (k + 1) 1)),
        boxR (up h m (k + 1) 0 y) (loD h) (hiD h μ μ) ⊆ R → MovedAverageAt G U a t X μ y C₂ C₃ := by
  obtain ⟨C₂, C₃, h₂, h₃, H⟩ := exists_movedAverageAt_of_le G hG h hh le_rfl
  exact ⟨_, C₂, C₃, movedAverageRadius_pos G hG h, h₂, h₃, H⟩

variable {G : GaugeGroup N} {U : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ : ℝ}
  {X : Form1 N (nn h m (k + 1) 0)}

open Classical in
/-- The looser `L²` bound printed in Supplement `lem:moved-average`(iii). -/
theorem MovedAverageAt.norm_le_sq {μ : Fin 4} {y : Site (nn h m (k + 1) 1)}
    (H : MovedAverageAt G U a t X μ y C₂ C₃) (ha : 0 < a) (ht : 0 < t) (hC : 0 ≤ C₂) :
    t * ‖firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0))‖ ≤
      C₂ * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * ((2 * h + 1 : ℕ) * a / t) *
        (t * ‖restrictBoxL (up h m (k + 1) 0 y) h μ X‖) ^ 2 := by
  have hl : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hle := (inv_le_one_of_one_le₀ hl).trans hl
  refine H.norm_le.trans ?_
  gcongr

/-- The derivative estimate of Supplement `lem:moved-average`(iii), in the supremum norm. -/
theorem norm_fderiv_firstRemainder (H : ∀ μ y, MovedAverageAt G U a t X μ y C₂ C₃)
    (ht : 0 < t) (Z : Form1 N (nn h m (k + 1) 0)) :
    t * ‖fderiv ℂ (firstRemainder U a) X Z‖ ≤
      C₃ * ((2 * h + 1 : ℕ) * a / t) * (t * ‖X‖) * (t * ‖Z‖) := by
  have hd (μ : Fin 4) (y : Site (nn h m k 0)) :
      DifferentiableAt ℂ (fun W ↦ firstRemainder U a W μ y) X := by
    obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
    exact (H μ z).diff
  rw [← le_div_iff₀' ht, pi_norm_le_iff_of_nonempty]
  intro μ
  rw [pi_norm_le_iff_of_nonempty]
  intro y
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) y
  have hd' (ν : Fin 4) : DifferentiableAt ℂ (fun W ↦ firstRemainder U a W ν) X :=
    differentiableAt_pi.mpr (hd ν)
  change ‖fderiv ℂ (fun W ν ↦ firstRemainder U a W ν) X Z μ _‖ ≤ _
  rw [fderiv_pi hd', ContinuousLinearMap.pi_apply, fderiv_pi (hd μ),
    ContinuousLinearMap.pi_apply, le_div_iff₀' ht]
  exact (H μ z).deriv_le Z

end MultiscaleAverages
end CoreLean
