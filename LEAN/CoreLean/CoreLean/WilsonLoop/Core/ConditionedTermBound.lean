module

public import CoreLean.WilsonLoop.Core.ActivityTerm
public import CoreLean.WilsonLoop.Core.ComplexGaussianBound
public import CoreLean.WilsonLoop.Core.StdGaussianExp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Domination

/-!
# The bound of the conditioned integral: `lem:activity-term`, step E

The function `f = ∫ 𝖦(X) dμ₀(X)` of Core `def:fluctuation-activities`(iv)
(`ConditioningOperators.condIntegral`) is a Gaussian integral over the real fields `A` on `S₀`, with
the complex form `Q` and the source `B X`, averaged over the real fields `X` on all the bonds
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  For an integrand with `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}` and
operators with the bounds of the walk expansions (`ConditioningOperators.IsWalkBounded`: `Re Q ≥
γ/4`, the imaginary parts at most `η`, the norms at most `C_B`), the step E of the proof of
`lem:activity-term` gives `‖f‖ ≤ W e^{ϱ dim}`, with `dim` the dimension of the space of the fields
on `S₀`, and not on all the bonds, and `ϱ` small with `α` and `η`.  This file proves it with a mean
`μ₀ + iν₀` (`def:data-mean`(ii)), which `lem:data-mean`(iii) needs: the bound has the further factor
`e^{ϱ_m ‖ν₀‖²}`.  Both lemmas use the one bound.

## Main definitions

* `sourceRate γ α η CB`: the number `ϱ_s = 2βC_B² + (2β + 1/q)η²`, `q = γ/4`, `β = (α + η/2)/q²`:
  the conditioned term `𝖦(X)` is at most a constant times `e^{ϱ_s‖X‖²}`.
* `condRate γ α η CB`: the number `ϱ = (α + η)/q + 4ϱ_s`: it is linear in `α`, `η` near `0`, so of
  the order `c_A M⁻⁴` for `α, η ≤ C c_A M⁻⁴`.
* `meanRate γ α η CB`: the number `ϱ_m = (4β + 1/q)C_B²`.
* `IsCondRange γ α η CB`: the numbers for which `𝖦(X)` is bounded; `IsCondSmall γ α η CB`: and
  `ϱ_s ≤ 1/4`, for which the integral over `X` is.

## Main statements

* `ConditioningOperators.IsWalkBounded.norm_re_source_comp_le`, `norm_im_source_comp_le`: the
  norms of the real and the imaginary part of the source `B X`, a functional in the Euclidean norm
  of the fields, are at most `C_B‖X‖` and `η‖X‖`.
* `ConditioningOperators.IsWalkBounded.isGaussianBounded`: the bounds of the integral which defines
  the conditioned term `𝖦(X)`, for the theorems on limits and on holomorphic families.
* `ConditioningOperators.IsWalkBounded.norm_condTerm_le`: the bound of `𝖦(X)`, with any mean;
  `norm_condTerm_le_exp_sourceRate`: `‖𝖦(X)‖` is at most a constant times `e^{ϱ_s‖X‖²}`, the
  function which dominates `𝖦` uniformly in the parameters.
* `ConditioningOperators.IsWalkBounded.isCondIntegrable`: the integrals of `f` converge.
* `ConditioningOperators.IsWalkBounded.norm_condIntegral_le`:
  **`‖f‖ ≤ W e^{ϱ dim} e^{ϱ_m‖ν₀‖²}`**, if `Φ(· - μ₀)` has the bound of `Φ`.

## Implementation notes

* The mean enters twice.  A real part `μ₀` is a translation (`condIntegral_mean`), after which only
  `ν₀` contributes, which gives the bound of `f`; the convergence of the integrals is read in the
  original variable, with the source `B X + Q(μ₀ + iν₀)`, so that nothing is asked of the
  translate.

## References

* Core, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii), `lem:complex-gaussian`(ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Module

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The exponent `ϱ_s` of the source** (Core, `lem:activity-term`, the proof, step E, where it is
the bound `C(α' + η + η'²)` of `‖𝒦‖`): `2βC_B² + (2β + 1/q)η²`, with `q = γ/4`,
`β = (α + η/2)/q²`. -/
def sourceRate (γ α η CB : ℝ) : ℝ :=
  2 * ((α + η / 2) / (γ / 4) ^ 2) * CB ^ 2 +
    (2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) * η ^ 2

/-- **The exponent `ϱ` of the conditioned integral per dimension** (Core, `lem:activity-term`, the
proof, step E): `(α + η)/q`, `q = γ/4`, from the determinants, and `4ϱ_s` (`sourceRate`) from the
average over `X` of the exponential of the source. -/
def condRate (γ α η CB : ℝ) : ℝ :=
  (α + η) / (γ / 4) + 4 * sourceRate γ α η CB

/-- **The exponent `ϱ_m` of the imaginary part of the mean** (Core, `lem:data-mean`(iii), the
proof): `(4β + 1/q)C_B²`, with `q = γ/4`, `β = (α + η/2)/q²`. -/
def meanRate (γ α η CB : ℝ) : ℝ :=
  (4 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) * CB ^ 2

/-- **The numbers of the bound of the conditioned term** (Core, `lem:activity-term`, the proof,
step E): `γ` and `η`, `C_B` of the operators (`ConditioningOperators.IsWalkBounded`) and the
exponent `α` of the integrand, `‖Φ(A)‖ ≤ V e^{α‖A‖²/2}`. -/
structure IsCondRange (γ α η CB : ℝ) : Prop where
  /-- `γ > 0`: the Core's `γ_f`, with `Re Q ≥ γ/4` (step A). -/
  γ_pos : 0 < γ
  /-- `η ≥ 0`, the bound of the imaginary parts of `Q` and `B` (step C). -/
  η_nonneg : 0 ≤ η
  /-- `C_B ≥ 0`, the bound of the norm of `B` (step B). -/
  CB_nonneg : 0 ≤ CB
  /-- `α ≥ 0`: the Core's `α'` (step D). -/
  α_nonneg : 0 ≤ α
  /-- `α ≤ γ/8` (step E: "`α' ≤ ⅛γ_f` for `c_A` small"). -/
  α_le : α ≤ γ / 8

/-- **The smallness condition of the conditioned integral** (Core, `lem:activity-term`, the proof,
step E): the numbers of `IsCondRange`, with an exponent of the source for which the Gaussian
integral over `X` converges and is bounded by its rank. -/
structure IsCondSmall (γ α η CB : ℝ) : Prop extends IsCondRange γ α η CB where
  /-- `ϱ_s ≤ 1/4` (the Core's `‖2𝒦‖ ≤ ½`). -/
  sourceRate_le : sourceRate γ α η CB ≤ 1 / 4

namespace ConditioningOperators.IsWalkBounded

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {S₀ : Finset T} {O : ConditioningOperators T W} {γ η CB α V : ℝ}

/-- The fields on `S₀` with the Euclidean norm `‖A‖² = Σ_b ‖A(b)‖²` of the bounds. -/
private abbrev euc (S₀ : Finset T) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    (S₀ → F) ≃L[ℝ] PiLp 2 fun _ : S₀ ↦ F :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).symm

/-! ### The norms of the source -/

/-- **`‖Re B X‖ ≤ C_B ‖X‖`** (Core, `lem:activity-term`, step B), as a functional in the Euclidean
norm of the fields on `S₀`. -/
theorem norm_re_source_comp_le (h : O.IsWalkBounded c S₀ γ η CB) (hCB : 0 ≤ CB)
    (Y : T → F) : ‖Complex.reCLM ∘L O.source c S₀ Y ∘L
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap‖ ≤
        CB * ‖WithLp.toLp 2 Y‖ :=
  opNorm_le_bound _ (by positivity) fun A ↦
    (Complex.abs_re_le_norm _).trans (h.norm_source_le Y (WithLp.ofLp A))

/-- **`‖Im B X‖ ≤ η ‖X‖`** (Core, `lem:activity-term`, step C), as a functional in the Euclidean
norm of the fields on `S₀`. -/
theorem norm_im_source_comp_le (h : O.IsWalkBounded c S₀ γ η CB) (hη : 0 ≤ η)
    (Y : T → F) : ‖Complex.imCLM ∘L O.source c S₀ Y ∘L
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap‖ ≤
        η * ‖WithLp.toLp 2 Y‖ :=
  opNorm_le_bound _ (by positivity) fun A ↦ h.abs_im_source_le Y (WithLp.ofLp A)

/-- The functional `Q(μ₀ + iν₀)` of a mean is at most `C_B (‖μ₀‖ + ‖ν₀‖)` (Core,
`lem:data-mean`(iii), the proof: "`‖Q‖₂ ≤ C`"). -/
theorem norm_complexDualMap_condForm_le (h : O.IsWalkBounded c S₀ γ η CB)
    (a : (S₀ → F) × (S₀ → F)) (A : S₀ → F) :
    ‖(O.condForm c S₀).complexDualMap a A‖ ≤
      CB * (‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖) * ‖WithLp.toLp 2 A‖ := by
  rw [complexDualMap_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith [h.norm_condForm_le A a.1, h.norm_condForm_le A a.2]

/-- The functional `B Y + Q(μ₀ + iν₀)` of the conditioned term, for a mean with
`‖μ₀‖ + ‖ν₀‖ ≤ d`, is at most `C_B ‖Y‖ + C_B d` (Core, `lem:activity-term`, step B). -/
theorem norm_source_add_complexDualMap_le (h : O.IsWalkBounded c S₀ γ η CB) (hCB : 0 ≤ CB)
    {a : (S₀ → F) × (S₀ → F)} {d : ℝ} (hd : ‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖ ≤ d)
    (Y : T → F) (A : S₀ → F) :
    ‖(O.source c S₀ Y + (O.condForm c S₀).complexDualMap a) A‖ ≤
      (CB * ‖WithLp.toLp 2 Y‖ + CB * d) * ‖WithLp.toLp 2 A‖ := by
  rw [add_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h.norm_source_le Y A)
    ((h.norm_complexDualMap_condForm_le a A).trans ?_))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hCB) (norm_nonneg _)

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Φ : (S₀ → F) → E'}

/-! ### The conditioned term -/

omit [NormedSpace ℂ E'] in
/-- The integral which defines the conditioned term `𝖦(Y)` has the bounds `IsGaussianBounded`, with
numbers which depend on the bounds of the operators, of the mean and of the integrand only. -/
theorem isGaussianBounded (h : O.IsWalkBounded c S₀ γ η CB) (hCB : 0 ≤ CB)
    {a : (S₀ → F) × (S₀ → F)} {d : ℝ} (hd : ‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖ ≤ d)
    (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ A, ‖Φ A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) (Y : T → F) :
    IsGaussianBounded volume (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).symm
      (O.condForm c S₀) (O.source c S₀ Y + (O.condForm c S₀).complexDualMap a) Φ (γ / 4) α
      (CB * ‖WithLp.toLp 2 Y‖ + CB * d) V where
  re_form_ge := h.re_condForm_ge
  norm_functional_le := h.norm_source_add_complexDualMap_le hCB hd Y
  aestronglyMeasurable := hΦm
  norm_integrand_le := hΦ

/-- **The bound of the conditioned term `𝖦(X)`** (Core, `lem:activity-term`, step E, and
`lem:data-mean`(iii)), with a mean `μ₀ + iν₀`: for `‖Φ(A)‖ ≤ V e^{α‖A‖²/2}`, `0 ≤ α ≤ γ/8`,
`‖𝖦(X)‖ ≤ V e^{dim (α + η)/q} e^{ϱ_m(‖μ₀‖ + ‖ν₀‖)²} e^{2β‖Re B X‖² + (2β + 1/q)‖Im B X‖²}`,
`q = γ/4`, `β = (α + η/2)/q²`. -/
theorem norm_condTerm_le (h : O.IsWalkBounded c S₀ γ η CB) (hn : IsCondRange γ α η CB)
    (hΦ : ∀ A, ‖Φ A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2))
    (a : (S₀ → F) × (S₀ → F)) (Y : T → F) :
    ‖O.condTerm c S₀ a Φ Y‖ ≤
      V * Real.exp (finrank ℝ (S₀ → F) * ((α + η) / (γ / 4))) *
        Real.exp (meanRate γ α η CB * (‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖) ^ 2) *
          Real.exp (2 * ((α + η / 2) / (γ / 4) ^ 2) * ‖Complex.reCLM ∘L O.source c S₀ Y ∘L
              (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap‖ ^ 2 +
            (2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) *
              ‖Complex.imCLM ∘L O.source c S₀ Y ∘L
                (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap‖ ^ 2) := by
  obtain ⟨hγ, hη, hCB, hα, hαγ⟩ := hn
  have hV : 0 ≤ V := by simpa using (norm_nonneg _).trans (hΦ 0)
  have hq : 0 < γ / 4 := by positivity
  set J := (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap
  set B := O.source c S₀ Y
  set w := (O.condForm c S₀).complexDualMap a
  set d := ‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖
  have hd : 0 ≤ d := by positivity
  have hw : ∀ A, ‖w A‖ ≤ CB * d * ‖WithLp.toLp 2 A‖ := h.norm_complexDualMap_condForm_le a
  -- the norms of the real and the imaginary part of the functional `B X + Q(μ₀ + iν₀)`
  have hsq : ∀ {r s y : ℝ}, 0 ≤ r → r ≤ s + y → r ^ 2 ≤ 2 * s ^ 2 + 2 * y ^ 2 :=
    fun {r s y} hr hrs ↦ (pow_le_pow_left₀ hr hrs 2).trans (by nlinarith [sq_nonneg (s - y)])
  have h₁ : ‖Complex.reCLM ∘L (B + w) ∘L J‖ ^ 2 ≤
      2 * ‖Complex.reCLM ∘L B ∘L J‖ ^ 2 + 2 * (CB * d) ^ 2 := by
    refine hsq (norm_nonneg _) ?_
    rw [add_comp, comp_add]
    exact (norm_add_le _ _).trans <| add_le_add_right (opNorm_le_bound _ (by positivity) fun A ↦
      (Complex.abs_re_le_norm _).trans (hw (WithLp.ofLp A))) _
  have h₂ : ‖Complex.imCLM ∘L (B + w) ∘L J‖ ^ 2 ≤
      2 * ‖Complex.imCLM ∘L B ∘L J‖ ^ 2 + 2 * (CB * d) ^ 2 := by
    refine hsq (norm_nonneg _) ?_
    rw [add_comp, comp_add]
    exact (norm_add_le _ _).trans <| add_le_add_right (opNorm_le_bound _ (by positivity) fun A ↦
      (Complex.abs_im_le_norm _).trans (hw (WithLp.ofLp A))) _
  have hmain := norm_complexGaussianTiltedIntegral_le volume (euc S₀ F)
    (O.isSymmForm_condForm c S₀) hq h.re_condForm_ge hα (by linarith) hη
    h.abs_im_condForm_le hΦ (B + w)
  refine hmain.trans ?_
  rw [mul_assoc (V * _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  change (α + η / 2) / (γ / 4) ^ 2 * (‖Complex.reCLM ∘L (B + w) ∘L J‖ ^ 2 +
    ‖Complex.imCLM ∘L (B + w) ∘L J‖ ^ 2) + ‖Complex.imCLM ∘L (B + w) ∘L J‖ ^ 2 / (2 * (γ / 4)) ≤ _
  have hβ : 0 ≤ (α + η / 2) / (γ / 4) ^ 2 := by positivity
  have hq' : 0 ≤ 1 / (γ / 4) := by positivity
  have e : ∀ r : ℝ, r / (2 * (γ / 4)) = 1 / (γ / 4) * r / 2 := fun r ↦ by field_simp
  rw [meanRate, e]
  generalize (α + η / 2) / (γ / 4) ^ 2 = β at hβ ⊢
  generalize 1 / (γ / 4) = p at hq' ⊢
  linarith [mul_le_mul_of_nonneg_left h₁ hβ, mul_le_mul_of_nonneg_left h₂ hβ,
    mul_le_mul_of_nonneg_left h₂ hq']

/-- **The dominating function of the conditioned term** (Core, `lem:activity-term`, the proof: "the
bounds just obtained hold uniformly"): for `‖Φ(A)‖ ≤ V e^{α‖A‖²/2}` and a mean with
`‖μ₀‖ + ‖ν₀‖ ≤ d`, `‖𝖦(X)‖ ≤ V e^{dim (α + η)/q} e^{ϱ_m d²} e^{ϱ_s‖X‖²}`, `q = γ/4`.  The right side
depends on the operators, the mean and the integrand through the numbers only. -/
theorem norm_condTerm_le_exp_sourceRate (h : O.IsWalkBounded c S₀ γ η CB)
    (hn : IsCondRange γ α η CB)
    (hΦ : ∀ A, ‖Φ A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2))
    {a : (S₀ → F) × (S₀ → F)} {d : ℝ} (ha : ‖WithLp.toLp 2 a.1‖ + ‖WithLp.toLp 2 a.2‖ ≤ d)
    (Y : T → F) :
    ‖O.condTerm c S₀ a Φ Y‖ ≤
      V * Real.exp (finrank ℝ (S₀ → F) * ((α + η) / (γ / 4))) *
        Real.exp (meanRate γ α η CB * d ^ 2) *
          Real.exp (sourceRate γ α η CB * ‖WithLp.toLp 2 Y‖ ^ 2) := by
  have hV : 0 ≤ V := by simpa using (norm_nonneg _).trans (hΦ 0)
  refine (h.norm_condTerm_le hn hΦ a Y).trans ?_
  obtain ⟨hγ, hη, hCB, hα, -⟩ := hn
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h.norm_re_source_comp_le hCB Y) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.norm_im_source_comp_le hη Y) 2
  have hm : 0 ≤ meanRate γ α η CB := by unfold meanRate; positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ha 2) hm)) (by positivity)) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans_eq ?_
  rw [sourceRate]
  ring

/-! ### The average over the fields on all the bonds -/

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A real part `L ∘ B X` of the source, as a linear map of `X` in the Euclidean norms. -/
private def sourcePart (O : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)
    (L : ℂ →L[ℝ] ℝ) : (PiLp 2 fun _ : T ↦ F) →L[ℝ] StrongDual ℝ (PiLp 2 fun _ : S₀ ↦ F) :=
  (compL ℝ (PiLp 2 fun _ : S₀ ↦ F) ℂ ℝ L).comp
    (((compL ℝ (PiLp 2 fun _ : S₀ ↦ F) (S₀ → F) ℂ).flip
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap).comp
        ((O.source c S₀).comp (PiLp.continuousLinearEquiv 2 ℝ fun _ : T ↦ F).toContinuousLinearMap))

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private theorem sourcePart_apply (O : ConditioningOperators T W) (L : ℂ →L[ℝ] ℝ)
    (Y : PiLp 2 fun _ : T ↦ F) : sourcePart O c S₀ L Y = L ∘L O.source c S₀ (WithLp.ofLp Y) ∘L
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).toContinuousLinearMap :=
  rfl

/-- The integral over `X` of the bound of `norm_condTerm_le` converges and is bounded by the
dimension of the space of the fields on `S₀`. -/
private theorem integrable_bound (h : O.IsWalkBounded c S₀ γ η CB) (hη : 0 ≤ η)
    (hCB : 0 ≤ CB) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hϱ : a₁ * CB ^ 2 + a₂ * η ^ 2 ≤ 1 / 4) :
    Integrable (fun Y ↦ Real.exp (a₁ * ‖sourcePart O c S₀ Complex.reCLM Y‖ ^ 2 +
        a₂ * ‖sourcePart O c S₀ Complex.imCLM Y‖ ^ 2))
        (stdGaussian (PiLp 2 fun _ : T ↦ F)) ∧
      ∫ Y, Real.exp (a₁ * ‖sourcePart O c S₀ Complex.reCLM Y‖ ^ 2 +
        a₂ * ‖sourcePart O c S₀ Complex.imCLM Y‖ ^ 2) ∂stdGaussian (PiLp 2 fun _ : T ↦ F) ≤
          Real.exp (4 * (a₁ * CB ^ 2 + a₂ * η ^ 2) * finrank ℝ (S₀ → F)) := by
  have h₁ : ∀ Y, ‖sourcePart O c S₀ Complex.reCLM Y‖ ≤ CB * ‖Y‖ := fun Y ↦ by
    rw [sourcePart_apply]
    exact h.norm_re_source_comp_le hCB (WithLp.ofLp Y)
  have h₂ : ∀ Y, ‖sourcePart O c S₀ Complex.imCLM Y‖ ≤ η * ‖Y‖ := fun Y ↦ by
    rw [sourcePart_apply]
    exact h.norm_im_source_comp_le hη (WithLp.ofLp Y)
  refine ⟨integrable_exp_norm_sq_add_norm_sq_stdGaussian ha₁ ha₂ h₁ h₂ (by linarith),
    (integral_exp_norm_sq_add_norm_sq_stdGaussian_le ha₁ ha₂ h₁ h₂ hϱ).trans_eq ?_⟩
  rw [(euc S₀ F).toLinearEquiv.finrank_eq]

/-- **The integrals of `f(Z₀; s)` converge** (Core, `lem:activity-term`: "`f_{𝐃,P}(s)` is
defined"), with any mean: for a Borel integrand with `‖Φ(A)‖ ≤ V e^{α‖A‖²/2}` and numbers with
`IsCondSmall`. -/
theorem isCondIntegrable (h : O.IsWalkBounded c S₀ γ η CB) (hn : IsCondSmall γ α η CB)
    (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ A, ‖Φ A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2))
    (a : (S₀ → F) × (S₀ → F)) : O.IsCondIntegrable c S₀ a Φ := by
  refine ⟨fun Y ↦ .of_norm_le_exp_equiv volume (euc S₀ F) (by linarith [hn.γ_pos])
    h.re_condForm_ge (by linarith [hn.γ_pos, hn.α_le]) hΦm hΦ _, ?_⟩
  refine ((integrable_exp_mul_norm_sq_stdGaussian
    (hn.sourceRate_le.trans_lt (by norm_num))).const_mul _).mono' ?_ (.of_forall fun Y ↦
      h.norm_condTerm_le_exp_sourceRate hn.toIsCondRange hΦ le_rfl (WithLp.ofLp Y))
  refine aestronglyMeasurable_complexGaussianTiltedIntegral volume _ _ ?_ hΦm
  exact ((O.source c S₀).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : T ↦ F).continuous).add continuous_const

/-- **The bound of the conditioned integral** (Core, `lem:activity-term`, the proof, step E, and
`lem:data-mean`(iii)): `‖f‖ ≤ V e^{ϱ dim} e^{ϱ_m‖ν₀‖²}` with a mean `μ₀ + iν₀`, if
`‖Φ(A - μ₀)‖ ≤ V e^{α‖A‖²/2}` and the numbers have `IsCondSmall`, `dim` the dimension of the space
of the fields on `S₀`, `ϱ = condRate γ α η C_B`, `ϱ_m = meanRate γ α η C_B`. -/
theorem norm_condIntegral_le (h : O.IsWalkBounded c S₀ γ η CB) (hn : IsCondSmall γ α η CB)
    (a : (S₀ → F) × (S₀ → F))
    (hΦ : ∀ A, ‖Φ (A - a.1)‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) :
    ‖O.condIntegral c S₀ a Φ‖ ≤ V * Real.exp (condRate γ α η CB * finrank ℝ (S₀ → F)) *
      Real.exp (meanRate γ α η CB * ‖WithLp.toLp 2 a.2‖ ^ 2) := by
  have hV : 0 ≤ V := by simpa using (norm_nonneg _).trans (hΦ 0)
  obtain ⟨⟨hγ, hη, hCB, hα, -⟩, hϱ⟩ := id hn
  obtain ⟨hi, hle⟩ := h.integrable_bound hη hCB (a₁ := 2 * ((α + η / 2) / (γ / 4) ^ 2))
    (a₂ := 2 * ((α + η / 2) / (γ / 4) ^ 2) + 1 / (γ / 4)) (by positivity) (by positivity) hϱ
  rw [condIntegral_mean _ _ _ (h.condForm_mem_complexGaussianForms hγ), condIntegral_def]
  refine (norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun Y ↦
    h.norm_condTerm_le hn.toIsCondRange hΦ (0, a.2) (WithLp.ofLp Y))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [mul_right_comm, mul_assoc V, ← Real.exp_add, condRate, sourceRate]
  simp only [WithLp.toLp_zero, norm_zero, zero_add]
  ring_nf

end ConditioningOperators.IsWalkBounded

end CoreLean.WilsonLoop
