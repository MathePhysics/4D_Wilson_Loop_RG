module

public import CoreLean.WilsonLoop.Core.ActivityTerm

/-!
# Interpolated conditioning operators — Supplement `def:interpolated-data`

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `def:interpolated-data`)
interpolates between the operators of two runs with a complex parameter `z`:
`Q_z = Q + z(Q' - Q)` and `B_z = B + z(B' - B)` in the place of `Q(s)` and
`B(s) = 1_{S₀} Γ(s) 1_{S₁} T(s)` of the Core's `eq:conditioned-term`, and reruns the proof of the
Core's `lem:activity-term` with them (`lem:interpolated-activities`).  The conditioned term reads
its operators only through `Q` and the source `B` (`ConditioningOperators.condTerm_def`), but an
affine pair `(Q_z, B_z)` is in general not the pair of one set of operators on the same fibre: the
source `1_{S₀} Γ 1_{S₁} T` has rank at most that of the functions on `S₁`.  It is the pair of one
set of operators **on the doubled fibre** `W × W`, with the block-diagonal operators
`diag((1 - z)Γ, zΓ')`, `diag(T, T')`, `diag((1 - z)Γ₀, zΓ₀')` and the pairing
`tr((Z₁, Z₂), (Z₁', Z₂')) = tr(Z₁, Z₁') + tr(Z₂, Z₂')` of the real values embedded diagonally.
Then everything proved for abstract operators (the bounds of `lem:activity-term`,
`IsActivityTermConstants`) applies to the interpolated operators unchanged.

## Main definitions

* `FibrePairing.double`: the doubled fibre `W × W` with the diagonal embedding and the sum of the
  pairings.
* `fieldFst`, `fieldSnd`, `fieldInl`, `fieldInr`: the components of the functions with values in
  `W × W` and the functions with one zero component; `diagOp A B`: the block-diagonal operator.
* `ConditioningOperators.lineMap O O' z`: the interpolated operators on the doubled fibre;
  `interpolatedOperators O O'`: the family of them in the parameters `(λ, z)`.
* `ConditioningOperators.IsOpClose O O' c S₀ δ`: `Q'` and `Q`, `B'` and `B` differ by at most `δ`
  in the bilinear norms (the Supplement's `η_op`, which bounds the operator norms, is one such `δ`).

## Main statements

* `ConditioningOperators.condForm_lineMap`, `ConditioningOperators.source_lineMap`:
  `Q_z = Q + z(Q' - Q)` and `B_z = B + z(B' - B)`, the spec of `lineMap`.
* `ConditioningOperators.condTerm_lineMap`: the conditioned term of the interpolated operators,
  and its values at `z = 0` (the operators `O`) and `z = 1` (the operators `O'`), also for the
  integrals `condIntegral`, `paramIntegral` and their convergence; they rest on
  `ConditioningOperators.condTerm_congr_fibre` (`condTerm_congr` across two fibres).
* `differentiableOn_diagOp`: the block-diagonal operator is holomorphic in its blocks.
* `ConditioningOperators.IsOpClose.of_isWalkBounded`: operators bounded by `C_B` and `C_B'` are at
  distance at most `C_B + C_B'` (so the closeness is met wherever the bounds are).
* `ConditioningOperators.IsWalkBounded.lineMap`: the bounds (A)–(C) of `lem:activity-term` for the
  interpolated operators, with `γ - 4|z|δ`, `η + |z|δ`, `C_B + |z|δ` (Supplement, the proof of
  `lem:interpolated-activities`); `ConditioningOperators.IsWalkBoundedOn.lineMap` and
  `IsActivityOperators.lineMap`: the same jointly in the parameters and `z` in a disc, with the
  holomorphy.

## References

* Supplement, `def:interpolated-data`, `lem:interpolated-activities` and its proof.
* Core, `def:fluctuation-activities`(iii),(iv), `eq:conditioned-term`, `lem:activity-term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Metric Set

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Block-diagonal operators on the functions with values in `W × W` -/

section Diag

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

variable (T W) in
/-- The first component `b ↦ (μ b).1` of a function with values in `W × W`. -/
def fieldFst : (T → W × W) →L[ℂ] (T → W) :=
  ContinuousLinearMap.piMap fun _ ↦ fst ℂ W W

variable (T W) in
/-- The second component `b ↦ (μ b).2` of a function with values in `W × W`. -/
def fieldSnd : (T → W × W) →L[ℂ] (T → W) :=
  ContinuousLinearMap.piMap fun _ ↦ snd ℂ W W

variable (T W) in
/-- The function `b ↦ (μ b, 0)` with values in `W × W`. -/
def fieldInl : (T → W) →L[ℂ] (T → W × W) :=
  ContinuousLinearMap.piMap fun _ ↦ inl ℂ W W

variable (T W) in
/-- The function `b ↦ (0, μ b)` with values in `W × W`. -/
def fieldInr : (T → W) →L[ℂ] (T → W × W) :=
  ContinuousLinearMap.piMap fun _ ↦ inr ℂ W W

@[simp]
theorem fieldFst_apply (μ : T → W × W) (b : T) : fieldFst T W μ b = (μ b).1 :=
  rfl

@[simp]
theorem fieldSnd_apply (μ : T → W × W) (b : T) : fieldSnd T W μ b = (μ b).2 :=
  rfl

@[simp]
theorem fieldInl_apply (μ : T → W) (b : T) : fieldInl T W μ b = (μ b, 0) :=
  rfl

@[simp]
theorem fieldInr_apply (μ : T → W) (b : T) : fieldInr T W μ b = (0, μ b) :=
  rfl

/-- **The block-diagonal operator** `diag(A, B)` on the functions with values in `W × W`: `A` on
the first components and `B` on the second. -/
def diagOp (A B : (T → W) →L[ℂ] (T → W)) : (T → W × W) →L[ℂ] (T → W × W) :=
  (fieldInl T W ∘L A) ∘L fieldFst T W + (fieldInr T W ∘L B) ∘L fieldSnd T W

@[simp]
theorem diagOp_apply (A B : (T → W) →L[ℂ] (T → W)) (μ : T → W × W) (b : T) :
    diagOp A B μ b = (A (fieldFst T W μ) b, B (fieldSnd T W μ) b) := by
  simp [diagOp]

@[simp]
theorem fieldFst_diagOp (A B : (T → W) →L[ℂ] (T → W)) (μ : T → W × W) :
    fieldFst T W (diagOp A B μ) = A (fieldFst T W μ) :=
  funext fun b ↦ by simp

@[simp]
theorem fieldSnd_diagOp (A B : (T → W) →L[ℂ] (T → W)) (μ : T → W × W) :
    fieldSnd T W (diagOp A B μ) = B (fieldSnd T W μ) :=
  funext fun b ↦ by simp

@[simp]
theorem fieldFst_restrictBonds (S : Finset T) (μ : T → W × W) :
    fieldFst T W (restrictBonds ℂ (W × W) S μ) = restrictBonds ℂ W S (fieldFst T W μ) := by
  classical
  ext b
  by_cases hb : b ∈ S <;> simp [hb]

@[simp]
theorem fieldSnd_restrictBonds (S : Finset T) (μ : T → W × W) :
    fieldSnd T W (restrictBonds ℂ (W × W) S μ) = restrictBonds ℂ W S (fieldSnd T W μ) := by
  classical
  ext b
  by_cases hb : b ∈ S <;> simp [hb]

/-- **The block-diagonal operator is holomorphic** in its blocks. -/
theorem differentiableOn_diagOp [Finite T] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A B : X → (T → W) →L[ℂ] (T → W)} {U : Set X} (hA : DifferentiableOn ℂ A U)
    (hB : DifferentiableOn ℂ B U) : DifferentiableOn ℂ (fun x ↦ diagOp (A x) (B x)) U := by
  cases nonempty_fintype T
  unfold diagOp
  fun_prop (disch := assumption)

end Diag

/-! ### The doubled fibre -/

namespace FibrePairing

variable {T F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] (c : FibrePairing F W)

/-- **The doubled fibre** (Supplement, `def:interpolated-data`, the operators of two runs side by
side): the real values embedded diagonally, `X ↦ (incl X, incl X)`, and the sum of the pairings of
the two components, `tr((Z₁, Z₂), (Z₁', Z₂')) = tr(Z₁, Z₁') + tr(Z₂, Z₂')`. -/
def double : FibrePairing F (W × W) where
  incl := c.incl.prod c.incl
  form := c.form.bilinearComp (fst ℂ W W) (fst ℂ W W) +
    c.form.bilinearComp (snd ℂ W W) (snd ℂ W W)

@[simp]
theorem double_incl (X : F) : c.double.incl X = (c.incl X, c.incl X) :=
  rfl

@[simp]
theorem double_form_apply (Z Z' : W × W) :
    c.double.form Z Z' = c.form Z.1 Z'.1 + c.form Z.2 Z'.2 :=
  rfl

@[simp]
theorem double_pair_apply (X : F) (Z : W × W) : c.double.pair X Z = c.pair X Z.1 + c.pair X Z.2 :=
  rfl

/-- The pairing of a real field with a complex one is complex linear in the complex one. -/
theorem fieldPairing_smul [Fintype T] (A : T → F) (z : ℂ) (μ : T → W) :
    c.fieldPairing A (z • μ) = z * c.fieldPairing A μ := by
  simp [Finset.mul_sum]

/-- The pairing of a real field with a function with values in `W × W` is the sum of the pairings
with its two components. -/
theorem double_fieldPairing_apply [Fintype T] (A : T → F) (μ : T → W × W) :
    c.double.fieldPairing A μ =
      c.fieldPairing A (fieldFst T W μ) + c.fieldPairing A (fieldSnd T W μ) := by
  simp [Finset.sum_add_distrib]

end FibrePairing

/-! ### The interpolated operators -/

namespace ConditioningOperators

section Def

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The interpolated operators** (Supplement, `def:interpolated-data`) of two sets `O`, `O'` of
the conditioning operators, at `z ∈ ℂ`, on the doubled fibre `W × W`:
`Γ_z = diag((1 - z)Γ, zΓ')`, `T_z = diag(T, T')`, `Γ₀,z = diag((1 - z)Γ₀, zΓ₀')`.  With the
pairing `FibrePairing.double` their form and source are `Q + z(Q' - Q)` and `B + z(B' - B)`
(`condForm_lineMap`, `source_lineMap`). -/
def lineMap (O O' : ConditioningOperators T W) (z : ℂ) : ConditioningOperators T (W × W) where
  gamma := diagOp ((1 - z) • O.gamma) (z • O'.gamma)
  invSqrt := diagOp O.invSqrt O'.invSqrt
  gammaZero := diagOp ((1 - z) • O.gammaZero) (z • O'.gammaZero)

@[simp]
theorem lineMap_gamma (O O' : ConditioningOperators T W) (z : ℂ) :
    (O.lineMap O' z).gamma = diagOp ((1 - z) • O.gamma) (z • O'.gamma) :=
  rfl

@[simp]
theorem lineMap_invSqrt (O O' : ConditioningOperators T W) (z : ℂ) :
    (O.lineMap O' z).invSqrt = diagOp O.invSqrt O'.invSqrt :=
  rfl

@[simp]
theorem lineMap_gammaZero (O O' : ConditioningOperators T W) (z : ℂ) :
    (O.lineMap O' z).gammaZero = diagOp ((1 - z) • O.gammaZero) (z • O'.gammaZero) :=
  rfl

end Def

variable {T F W : Type*} [Fintype T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (O O' : ConditioningOperators T W)
  (c : FibrePairing F W) (S₀ : Finset T)

omit [Fintype T] in
@[simp]
theorem fieldFst_fieldIncl_double (X : T → F) :
    fieldFst T W (c.double.fieldIncl X) = c.fieldIncl X :=
  rfl

omit [Fintype T] in
@[simp]
theorem fieldSnd_fieldIncl_double (X : T → F) :
    fieldSnd T W (c.double.fieldIncl X) = c.fieldIncl X :=
  rfl

/-- The form `⟨A, Γ₀,z A'⟩` of the interpolated operators is `(1 - z)⟨A, Γ₀ A'⟩ + z⟨A, Γ₀' A'⟩`. -/
theorem gammaForm_lineMap (z : ℂ) :
    (O.lineMap O' z).gammaForm c.double S₀ =
      (1 - z) • O.gammaForm c S₀ + z • O'.gammaForm c S₀ := by
  ext A A'
  simp [gammaForm_apply, Finset.sum_add_distrib, Finset.mul_sum]

/-- **`Q_z = Q + z(Q' - Q)`** (Supplement, `def:interpolated-data`): the form of the interpolated
operators. -/
theorem condForm_lineMap (z : ℂ) :
    (O.lineMap O' z).condForm c.double S₀ =
      O.condForm c S₀ + z • (O'.condForm c S₀ - O.condForm c S₀) := by
  ext A A'
  simp only [condForm_apply, gammaForm_lineMap, add_apply, smul_apply, sub_apply, smul_eq_mul]
  simp only [Complex.real_smul]
  ring

@[simp]
theorem condForm_lineMap_zero :
    (O.lineMap O' 0).condForm c.double S₀ = O.condForm c S₀ := by
  simp [condForm_lineMap]

@[simp]
theorem condForm_lineMap_one :
    (O.lineMap O' 1).condForm c.double S₀ = O'.condForm c S₀ := by
  simp [condForm_lineMap]

variable [DecidableEq T]

/-- The first component of the source vector of the interpolated operators is `(1 - z) v(X)`. -/
@[simp]
theorem fieldFst_sourceVec_lineMap (z : ℂ) (X : T → F) :
    fieldFst T W ((O.lineMap O' z).sourceVec c.double S₀ X) = (1 - z) • O.sourceVec c S₀ X := by
  simp [sourceVec_apply]

/-- The second component of the source vector of the interpolated operators is `z v'(X)`. -/
@[simp]
theorem fieldSnd_sourceVec_lineMap (z : ℂ) (X : T → F) :
    fieldSnd T W ((O.lineMap O' z).sourceVec c.double S₀ X) = z • O'.sourceVec c S₀ X := by
  simp [sourceVec_apply]

/-- **`B_z = B + z(B' - B)`** (Supplement, `def:interpolated-data`): the source of the interpolated
operators. -/
theorem source_lineMap (z : ℂ) :
    (O.lineMap O' z).source c.double S₀ =
      O.source c S₀ + z • (O'.source c S₀ - O.source c S₀) := by
  ext X A
  rw [source_apply, FibrePairing.double_fieldPairing_apply, fieldFst_sourceVec_lineMap,
    fieldSnd_sourceVec_lineMap, FibrePairing.fieldPairing_smul, FibrePairing.fieldPairing_smul]
  simp only [add_apply, smul_apply, sub_apply, source_apply, smul_eq_mul]
  ring


@[simp]
theorem source_lineMap_zero : (O.lineMap O' 0).source c.double S₀ = O.source c S₀ := by
  simp [source_lineMap]

@[simp]
theorem source_lineMap_one : (O.lineMap O' 1).source c.double S₀ = O'.source c S₀ := by
  simp [source_lineMap]

/-! ### The conditioned terms of the interpolated operators -/

section Terms

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {W' : Type*} [NormedAddCommGroup W']
  [NormedSpace ℂ W']

variable {O c S₀} in
/-- **`𝖦` reads the operators and the fibre through `Q` and the source only**: operators on two
fibres with the same form and source have the same conditioned term (`condTerm_congr` for one
fibre). -/
theorem condTerm_congr_fibre {O₁ : ConditioningOperators T W'} {c₁ : FibrePairing F W'}
    (hQ : O.condForm c S₀ = O₁.condForm c₁ S₀) (hv : O.source c S₀ = O₁.source c₁ S₀)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    O.condTerm c S₀ a Φ X = O₁.condTerm c₁ S₀ a Φ X := by
  rw [condTerm_def, condTerm_def, hQ, hv]

variable {O c S₀} in
/-- `f` reads the operators and the fibre through `Q` and the source only. -/
theorem condIntegral_congr_fibre {O₁ : ConditioningOperators T W'} {c₁ : FibrePairing F W'}
    (hQ : O.condForm c S₀ = O₁.condForm c₁ S₀) (hv : O.source c S₀ = O₁.source c₁ S₀)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.condIntegral c S₀ a Φ = O₁.condIntegral c₁ S₀ a Φ := by
  simp_rw [condIntegral_def, condTerm_congr_fibre hQ hv]

variable {O c S₀} in
/-- The convergence of the integrals of `f` reads the operators and the fibre through `Q` and the
source only. -/
theorem isCondIntegrable_congr_fibre {O₁ : ConditioningOperators T W'} {c₁ : FibrePairing F W'}
    (hQ : O.condForm c S₀ = O₁.condForm c₁ S₀) (hv : O.source c S₀ = O₁.source c₁ S₀)
    (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    O.IsCondIntegrable c S₀ a Φ ↔ O₁.IsCondIntegrable c₁ S₀ a Φ := by
  simp_rw [IsCondIntegrable, condTerm_congr_fibre hQ hv, hQ, hv]

/-- **The conditioned term of the interpolated data** (Supplement, `def:interpolated-data`: `Q_z`
and `B_z` in the place of `Q(s)` and `B(s)` in the Core's `eq:conditioned-term`), with a mean. -/
theorem condTerm_lineMap (z : ℂ) (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    (O.lineMap O' z).condTerm c.double S₀ a Φ X =
      complexGaussianTiltedIntegral volume
        (O.condForm c S₀ + z • (O'.condForm c S₀ - O.condForm c S₀))
        ((O.source c S₀ + z • (O'.source c S₀ - O.source c S₀)) X +
          (O.condForm c S₀ + z • (O'.condForm c S₀ - O.condForm c S₀)).complexDualMap a) Φ := by
  rw [condTerm_def, condForm_lineMap, source_lineMap]

/-- At `z = 0` the conditioned term of the interpolated operators is that of `O`. -/
@[simp]
theorem condTerm_lineMap_zero (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    (O.lineMap O' 0).condTerm c.double S₀ a Φ X = O.condTerm c S₀ a Φ X :=
  condTerm_congr_fibre (O.condForm_lineMap_zero O' c S₀) (O.source_lineMap_zero O' c S₀) a Φ X

/-- At `z = 1` the conditioned term of the interpolated operators is that of `O'`. -/
@[simp]
theorem condTerm_lineMap_one (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') (X : T → F) :
    (O.lineMap O' 1).condTerm c.double S₀ a Φ X = O'.condTerm c S₀ a Φ X :=
  condTerm_congr_fibre (O.condForm_lineMap_one O' c S₀) (O.source_lineMap_one O' c S₀) a Φ X

/-- At `z = 0` the integral `f` of the interpolated operators is that of `O`. -/
@[simp]
theorem condIntegral_lineMap_zero (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    (O.lineMap O' 0).condIntegral c.double S₀ a Φ = O.condIntegral c S₀ a Φ :=
  condIntegral_congr_fibre (O.condForm_lineMap_zero O' c S₀) (O.source_lineMap_zero O' c S₀) a Φ

/-- At `z = 1` the integral `f` of the interpolated operators is that of `O'`. -/
@[simp]
theorem condIntegral_lineMap_one (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    (O.lineMap O' 1).condIntegral c.double S₀ a Φ = O'.condIntegral c S₀ a Φ :=
  condIntegral_congr_fibre (O.condForm_lineMap_one O' c S₀) (O.source_lineMap_one O' c S₀) a Φ

/-- At `z = 0` the integrals of the interpolated operators converge iff those of `O` do. -/
@[simp]
theorem isCondIntegrable_lineMap_zero_iff (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    (O.lineMap O' 0).IsCondIntegrable c.double S₀ a Φ ↔ O.IsCondIntegrable c S₀ a Φ :=
  isCondIntegrable_congr_fibre (O.condForm_lineMap_zero O' c S₀) (O.source_lineMap_zero O' c S₀)
    a Φ

/-- At `z = 1` the integrals of the interpolated operators converge iff those of `O'` do. -/
@[simp]
theorem isCondIntegrable_lineMap_one_iff (a : (S₀ → F) × (S₀ → F)) (Φ : (S₀ → F) → E') :
    (O.lineMap O' 1).IsCondIntegrable c.double S₀ a Φ ↔ O'.IsCondIntegrable c S₀ a Φ :=
  isCondIntegrable_congr_fibre (O.condForm_lineMap_one O' c S₀) (O.source_lineMap_one O' c S₀)
    a Φ

end Terms

/-! ### Closeness and the bounds of the interpolated operators -/

/-- **Two sets of conditioning operators at distance at most `δ`** (Supplement,
`def:interpolated-data`, `η_op`): `|Q'(A, A') - Q(A, A')| ≤ δ ‖A‖ ‖A'‖` and
`|⟨A, v'(Y)⟩ - ⟨A, v(Y)⟩| ≤ δ ‖Y‖ ‖A‖`, in the norms `‖A‖² = Σ_b |A(b)|²` of the bounds of the
walk expansions (`IsWalkBounded`).  The Supplement's `η_op`, the sum of the operator norms of
`Q̃^B - Q^A` and `B̃^B - B^A`, is such a `δ`. -/
structure IsOpClose (O O' : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)
    (δ : ℝ) : Prop where
  /-- `‖Q' - Q‖ ≤ δ`. -/
  norm_condForm_sub_le : ∀ A A' : S₀ → F,
    ‖O'.condForm c S₀ A A' - O.condForm c S₀ A A'‖ ≤ δ * ‖WithLp.toLp 2 A‖ * ‖WithLp.toLp 2 A'‖
  /-- `‖B' - B‖ ≤ δ`. -/
  norm_source_sub_le : ∀ (Y : T → F) (A : S₀ → F),
    ‖O'.source c S₀ Y A - O.source c S₀ Y A‖ ≤ δ * ‖WithLp.toLp 2 Y‖ * ‖WithLp.toLp 2 A‖

namespace IsOpClose

variable {O O' c S₀} {δ δ' : ℝ}

/-- Operators are at distance `0` of themselves. -/
theorem refl : O.IsOpClose O c S₀ 0 :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Closeness is symmetric. -/
theorem symm (h : O.IsOpClose O' c S₀ δ) : O'.IsOpClose O c S₀ δ :=
  ⟨fun A A' ↦ norm_sub_rev (O.condForm c S₀ A A') _ ▸ h.norm_condForm_sub_le A A',
    fun Y A ↦ norm_sub_rev (O.source c S₀ Y A) _ ▸ h.norm_source_sub_le Y A⟩

/-- Operators at distance `δ` are at every larger distance. -/
theorem mono (h : O.IsOpClose O' c S₀ δ) (hδ : δ ≤ δ') : O.IsOpClose O' c S₀ δ' where
  norm_condForm_sub_le A A' := (h.norm_condForm_sub_le A A').trans <| by gcongr
  norm_source_sub_le Y A := (h.norm_source_sub_le Y A).trans <| by gcongr

/-- **Operators bounded by `C_B` and `C_B'` are at distance at most `C_B + C_B'`.** -/
theorem of_isWalkBounded {γ η CB γ' η' CB' : ℝ} (h : O.IsWalkBounded c S₀ γ η CB)
    (h' : O'.IsWalkBounded c S₀ γ' η' CB') : O.IsOpClose O' c S₀ (CB + CB') where
  norm_condForm_sub_le A A' := (norm_sub_le _ _).trans <| by
    linarith [h.norm_condForm_le A A', h'.norm_condForm_le A A']
  norm_source_sub_le Y A := (norm_sub_le _ _).trans <| by
    linarith [h.norm_source_le Y A, h'.norm_source_le Y A]

end IsOpClose

/-- The three bounds of a perturbation `w + z d` of a complex number `w`, `|d| ≤ δ r`: of its real
part from below, of its imaginary part and of its norm from above, with `|z| δ r`. -/
private theorem bounds_add_smul {w d z : ℂ} {δr : ℝ} (hd : ‖d‖ ≤ δr) :
    w.re - ‖z‖ * δr ≤ (w + z * d).re ∧ |(w + z * d).im| ≤ |w.im| + ‖z‖ * δr ∧
      ‖w + z * d‖ ≤ ‖w‖ + ‖z‖ * δr := by
  have h : ‖z * d‖ ≤ ‖z‖ * δr := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg z)
  refine ⟨?_, ?_, (norm_add_le _ _).trans (by linarith)⟩
  · have := Complex.abs_re_le_norm (z * d)
    rw [Complex.add_re]
    linarith [neg_abs_le (z * d).re]
  · rw [Complex.add_im]
    exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm (z * d)])

/-- **The bounds of the walk expansions for the interpolated operators** (Supplement, the proof of
`lem:interpolated-activities`): if `O` has the bounds (A)–(C) with `γ`, `η`, `C_B`, and `O'` is at
distance `δ` from `O`, the interpolated operators at `z` have them with `γ - 4|z|δ`, `η + |z|δ` and
`C_B + |z|δ`: `Re Q_z ≥ Re Q - |z|δ`, and the imaginary parts and the norms grow by at most
`|z|δ`. -/
theorem IsWalkBounded.lineMap {O O' : ConditioningOperators T W} {c : FibrePairing F W}
    {S₀ : Finset T} {γ η CB δ : ℝ} {z : ℂ} (h : O.IsWalkBounded c S₀ γ η CB)
    (h' : O.IsOpClose O' c S₀ δ) :
    (O.lineMap O' z).IsWalkBounded c.double S₀ (γ - 4 * (‖z‖ * δ)) (η + ‖z‖ * δ)
      (CB + ‖z‖ * δ) := by
  have hQ (A A' : S₀ → F) := bounds_add_smul (w := O.condForm c S₀ A A') (z := z)
    (h'.norm_condForm_sub_le A A')
  have hB (Y : T → F) (A : S₀ → F) := bounds_add_smul (w := O.source c S₀ Y A) (z := z)
    (h'.norm_source_sub_le Y A)
  have eQ (A A' : S₀ → F) : (O.lineMap O' z).condForm c.double S₀ A A' =
      O.condForm c S₀ A A' + z * (O'.condForm c S₀ A A' - O.condForm c S₀ A A') := by
    simp [condForm_lineMap]
  have eB (Y : T → F) (A : S₀ → F) : (O.lineMap O' z).source c.double S₀ Y A =
      O.source c S₀ Y A + z * (O'.source c S₀ Y A - O.source c S₀ Y A) := by
    simp [source_lineMap]
  refine ⟨fun A ↦ ?_, fun A A' ↦ ?_, fun A A' ↦ ?_, fun Y A ↦ ?_, fun Y A ↦ ?_⟩ <;>
    simp only [eQ, eB]
  · have := h.re_condForm_ge A
    have := (hQ A A).1
    nlinarith
  · linarith [(hQ A A').2.1, h.abs_im_condForm_le A A']
  · linarith [(hQ A A').2.2, h.norm_condForm_le A A']
  · linarith [(hB Y A).2.2, h.norm_source_le Y A]
  · linarith [(hB Y A).2.1, h.abs_im_source_le Y A]


/-- **The bounds of the walk expansions for the interpolated operators, with the holomorphy**
(Supplement, the proof of `lem:interpolated-activities`): for families `O`, `O'` of the operators
on a set `U` of parameters, `O` with the bounds (A)–(C) and holomorphic on `U`, `O'` holomorphic on
`U` and at distance `δ ≥ 0` from `O`, the interpolated operators `(O x).lineMap (O' x) z` have the
bounds with `γ - 4Rδ`, `η + Rδ`, `C_B + Rδ` and are holomorphic in `(x, z)` on `U × {|z| < R}`. -/
theorem IsWalkBoundedOn.lineMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {c : FibrePairing F W} {S₀ : Finset T} {O O' : X → ConditioningOperators T W} {U : Set X}
    {γ η CB δ R : ℝ} (h : IsWalkBoundedOn c S₀ O U γ η CB)
    (hO' : DifferentiableOn ℂ (fun x ↦ ((O' x).gamma, (O' x).invSqrt, (O' x).gammaZero)) U)
    (hclose : ∀ x ∈ U, (O x).IsOpClose (O' x) c S₀ δ) (hδ : 0 ≤ δ) :
    IsWalkBoundedOn c.double S₀ (fun p : X × ℂ ↦ (O p.1).lineMap (O' p.1) p.2) (U ×ˢ ball 0 R)
      (γ - 4 * (R * δ)) (η + R * δ) (CB + R * δ) := by
  have hmaps : MapsTo Prod.fst (U ×ˢ ball (0 : ℂ) R) U := fun _ hp ↦ hp.1
  have hfst {A : X → (T → W) →L[ℂ] (T → W)} (hA : DifferentiableOn ℂ A U) :
      DifferentiableOn ℂ (fun p : X × ℂ ↦ A p.1) (U ×ˢ ball 0 R) :=
    hA.comp differentiableOn_fst hmaps
  have hsub : DifferentiableOn ℂ (fun p : X × ℂ ↦ 1 - p.2) (U ×ˢ ball 0 R) :=
    (differentiableOn_const 1).sub differentiableOn_snd
  refine ⟨?_, ?_, ?_, fun p hp ↦ ?_⟩
  · exact differentiableOn_diagOp (hsub.smul (hfst h.differentiableOn_gamma))
      (differentiableOn_snd.smul (hfst hO'.fst))
  · exact differentiableOn_diagOp (hfst h.differentiableOn_invSqrt) (hfst hO'.snd.fst)
  · exact differentiableOn_diagOp (hsub.smul (hfst h.differentiableOn_gammaZero))
      (differentiableOn_snd.smul (hfst hO'.snd.snd))
  · have hz : ‖p.2‖ * δ ≤ R * δ :=
      mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hp.2).le hδ
    exact ((h.isWalkBounded p.1 hp.1).lineMap (hclose p.1 hp.1)).mono_consts (by linarith)
      (by linarith) (by linarith)

end ConditioningOperators

/-! ### The interpolated families of `lem:activity-term` -/

section Interpolated

variable {T W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The interpolated operators** (Supplement, `def:interpolated-data`) as a family in the
parameters `(λ, z)` of the interpolated data: at `(λ, z)`, the union `Z₀` and the parameters `s`,
the operators `(O λ Z₀ s).lineMap (O' λ Z₀ s) z` on the doubled fibre, whose form and source are
`Q_z = Q + z(Q' - Q)` and `B_z = B + z(B' - B)` (`ConditioningOperators.condForm_lineMap`,
`ConditioningOperators.source_lineMap`). -/
def interpolatedOperators {P Q Q' : Type*}
    (O O' : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) :
    P × ℂ → Finset Q → (Q' → ℂ) → ConditioningOperators T (W × W) :=
  fun p Z₀ s ↦ (O p.1 Z₀ s).lineMap (O' p.1 Z₀ s) p.2

@[simp]
theorem interpolatedOperators_apply {P Q Q' : Type*}
    (O O' : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (p : P × ℂ) (Z₀ : Finset Q)
    (s : Q' → ℂ) : interpolatedOperators O O' p Z₀ s = (O p.1 Z₀ s).lineMap (O' p.1 Z₀ s) p.2 :=
  rfl

end Interpolated

section Families

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The interpolated operators satisfy the hypotheses of `lem:activity-term` on a disc**
(Supplement, the proof of `lem:interpolated-activities`): if the operators `O` of run A have the
bounds of the walk expansions on the domain of `lem:activity-term` (`IsActivityOperators`), and the
operators `O'` of run B (scaled) are holomorphic there and at distance `δ ≥ 0` from `O`, then the
interpolated operators `interpolatedOperators O O'`, with the parameters `(λ, z)` on
`𝓛 × {|z| < R}`, have the bounds with `γ - 4Rδ`, `η + Rδ`, `C_B + Rδ` on the doubled fibre. -/
theorem IsActivityOperators.lineMap {n : ℕ} [NeZero n] {g G : CubeGrid n} {ι 𝔊 P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P] {c : FibrePairing F W}
    {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {O O' : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
    {σ : Finset G.Idx} {κ₁ : ℝ} {𝓛 : Set P} {γ η CB δ R : ℝ}
    (h : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB)
    (hO' : DifferentiableOn ℂ (fun p : (G.Idx → ℂ) × P ↦
      ((O' p.2 Z₀ p.1).gamma, (O' p.2 Z₀ p.1).invSqrt, (O' p.2 Z₀ p.1).gammaZero))
      (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛))
    (hclose : ∀ p ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛,
      (O p.2 Z₀ p.1).IsOpClose (O' p.2 Z₀ p.1) c (K.bondsIn Z₀) δ) (hδ : 0 ≤ δ) :
    IsActivityOperators c.double K (interpolatedOperators O O') Z₀ σ κ₁ (𝓛 ×ˢ ball 0 R)
      (γ - 4 * (R * δ)) (η + R * δ) (CB + R * δ) :=
  (ConditioningOperators.IsWalkBoundedOn.lineMap (R := R) h hO' hclose hδ).comp
    (ψ := fun q : (G.Idx → ℂ) × P × ℂ ↦ ((q.1, q.2.1), q.2.2)) (by fun_prop)
    fun _ hq ↦ ⟨⟨hq.1, hq.2.1⟩, hq.2.2⟩

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {ι 𝔊 Q Q' E' : Type*}
  [DecidableEq Q] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- At `z = 0` the integral `f(Z₀; s)` of the interpolated operators is that of `O`. -/
@[simp]
theorem paramIntegral_lineMap_zero (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O O' : Finset Q → (Q' → ℂ) → ConditioningOperators T W) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ) :
    paramIntegral K c.double (fun Z s ↦ (O Z s).lineMap (O' Z s) 0) a Z₀ Φ s =
      paramIntegral K c O a Z₀ Φ s :=
  ConditioningOperators.condIntegral_lineMap_zero ..

/-- At `z = 1` the integral `f(Z₀; s)` of the interpolated operators is that of `O'`. -/
@[simp]
theorem paramIntegral_lineMap_one (K : FluctuationGeometry T ι 𝔊 Q) (c : FibrePairing F W)
    (O O' : Finset Q → (Q' → ℂ) → ConditioningOperators T W) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (Φ : (T → F) → E') (s : Q' → ℂ) :
    paramIntegral K c.double (fun Z s ↦ (O Z s).lineMap (O' Z s) 1) a Z₀ Φ s =
      paramIntegral K c O' a Z₀ Φ s :=
  ConditioningOperators.condIntegral_lineMap_one ..

end Families

end CoreLean.WilsonLoop
