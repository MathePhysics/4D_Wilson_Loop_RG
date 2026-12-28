module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CoreLean.WilsonLoop.Core.SecondOrderVanishing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Asymptotics.AffinePart
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.SignedPerm

/-!
# The affine part of a transverse covariant symbol vanishes

Supplement, the remark after `S-lem:angular-coefficient` ("The affine part of `Ψ_F` vanishes"):
"The steps of the proof of Lemma `S-lem:second-order-vanishing`(a) which determine `T(0)` and
`∇T(0)` use `v` only through `v(0) = 0` and `∂_μ v(0) = i e_μ`, … and applied to the affine part
`a₀ + a₁ ξ` of `Ψ_F`, the logarithmic part being covariant and annihilating `v̌` up to
`O(|ξ|⁵ ln)` and the rest being `O(|ξ|²)`, they give `a₀ = 0` and `a₁ = 0`."

Let `T(p)` be operators on `ℂ^ι ⊗ W` with an affine part `a₀ + a₁ p` at `0`
(`Asymptotics.HasAffinePart`, along `p → 0`, `p ≠ 0`).  Then:

* if `T(p)` annihilates the pure gauge amplitudes `v(p) ⊗ w` (`pureGaugeAmplitude`) to first
  order, `T(p)(v(p) ⊗ w) = o(|p|)`, then `a₀ = 0`
  (`Asymptotics.HasAffinePart.eq_zero_of_isLittleO_apply_pureGaugeAmplitude`): along the axis
  `μ`, `v(s e_μ) = (e^{is} - 1) e_μ` with `|e^{is} - 1| ≥ (2/π) s`;
* if `a₀ = 0` and `T` is covariant under the reflections of the axes to first order,
  `T(R_λ p) ρ_λ(p) - ρ_λ(p) T(p) = o(|p|)` with `ρ_λ` continuous at `0` and `ρ_λ(0)` the
  reflection, then `a₁ = 0` (`Asymptotics.HasAffinePart.eq_zero_of_isLittleO_reflection`): the
  linear map `p ↦ a₁(R_λ p) ρ_λ(0) - ρ_λ(0) a₁(p)` is `o(|p|)`, hence `0`, and a linear symbol
  covariant under the reflections vanishes (`eq_zero_of_apply_reflection_mul_eq`).

Both hypotheses are stable under the sums and the changes by `o(|p|)` (for the transversality)
or `O(|p|)` (for the covariance, `ρ_λ(p) - ρ_λ(0) → 0`) which the source uses: the symbol need be
neither transverse nor covariant exactly, nor regular at `0`.  The matrix form
(`Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO_mulVec`) reads `4 × 4` symbols as
operators on `ℂ⁴` (`Matrix.toEuclideanCLM`), with the reflections as signed permutation matrices
(`SignedPerm.toMatrix`).

## Main statements

* `Asymptotics.HasAffinePart.eq_zero_of_isLittleO_apply_pureGaugeAmplitude`: `a₀ = 0`.
* `Asymptotics.HasAffinePart.eq_zero_of_isLittleO_reflection`: `a₁ = 0` when `a₀ = 0`.
* `Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO`: both, for operators on
  `ℂ^ι ⊗ W`.
* `Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO_mulVec`: both, for matrices.

## References

* Supplement `S-lem:second-order-vanishing`(a) and its proof, the remark after
  `S-lem:angular-coefficient`.
-/

@[expose] public section

open Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- `(2/π) s ≤ |e^{is} - 1|` for `0 ≤ s ≤ π` (Jordan's inequality). -/
private theorem mul_le_norm_cexp_I_mul_sub_one {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ Real.pi) :
    2 / Real.pi * s ≤ ‖cexp (I * s) - 1‖ := by
  rw [norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith)))]
  have := Real.mul_le_sin (x := s / 2) (by linarith) (by linarith)
  have hπ := Real.pi_pos
  calc 2 / Real.pi * s = 2 * (2 / Real.pi * (s / 2)) := by ring
    _ ≤ 2 * Real.sin (s / 2) := by linarith

omit [Fintype ι] in
/-- Along the axis `μ`, `s ↦ s e_μ` tends to `0` from `p ≠ 0` as `s → 0⁺`. -/
private theorem tendsto_single_nhdsGT [Finite ι] (μ : ι) :
    Tendsto (fun s : ℝ ↦ EuclideanSpace.single μ s) (𝓝[>] 0)
      (𝓝[≠] (0 : EuclideanSpace ℝ ι)) := by
  have := Fintype.ofFinite ι
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa using (continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simpa using hs.ne'

omit [DecidableEq ι] in
/-- A signed permutation maps `p → 0`, `p ≠ 0` to itself. -/
private theorem tendsto_signedPerm_nhdsNE (R : SignedPerm ι) :
    Tendsto (R.linearIsometryEquiv 2 ℝ ℝ) (𝓝[≠] (0 : EuclideanSpace ℝ ι)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using ((R.linearIsometryEquiv 2 ℝ ℝ).continuous.tendsto 0).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0)
    simpa using hp

variable {T : EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
  {a₀ : PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
  {a₁ : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}

omit [DecidableEq ι] in
/-- **The constant term of the affine part of a transverse symbol vanishes** (Supplement,
`S-lem:second-order-vanishing`, proof of (a), "Differentiating `T(p)v(p) = 0` at `0` in the
direction `e_μ` … gives `i t e_μ = 0`", applied to the affine part as in the remark after
`S-lem:angular-coefficient`): if `T` has the affine part `a₀ + a₁ p` at `0` along `p → 0`,
`p ≠ 0`, and annihilates the pure gauge amplitudes to first order, `T(p)(v(p) ⊗ w) = o(|p|)`
for every `w`, then `a₀ = 0`.  Along the axis `μ`, `v(s e_μ) ⊗ w = (e^{is} - 1) e_μ ⊗ w`
(`pureGaugeAmplitude_single`) with `|e^{is} - 1| ≥ (2/π) s`, so that `T(s e_μ)(e_μ ⊗ w) → 0`,
and `T(s e_μ) → a₀`. -/
theorem _root_.Asymptotics.HasAffinePart.eq_zero_of_isLittleO_apply_pureGaugeAmplitude
    (hT : HasAffinePart T a₀ a₁ 0 (𝓝[≠] 0))
    (hv : ∀ w, (fun p ↦ T p (pureGaugeAmplitude p w)) =o[𝓝[≠] 0] fun p ↦ p) : a₀ = 0 := by
  classical
  refine PiLp.continuousLinearMap_ext fun μ w ↦ ?_
  have hs := tendsto_single_nhdsGT (ι := ι) μ
  -- `T(s e_μ)(e_μ ⊗ w) → a₀ (e_μ ⊗ w)`
  have hlim : Tendsto (fun s : ℝ ↦ T (EuclideanSpace.single μ s) (PiLp.single 2 μ w)) (𝓝[>] 0)
      (𝓝 (a₀ (PiLp.single 2 μ w))) :=
    ((continuous_eval_const (PiLp.single 2 μ w : PiLp 2 (fun _ : ι ↦ W))).tendsto a₀).comp
      ((hT.tendsto nhdsWithin_le_nhds).comp hs)
  -- `T(s e_μ)(e_μ ⊗ w) → 0`
  have hzero : Tendsto (fun s : ℝ ↦ T (EuclideanSpace.single μ s) (PiLp.single 2 μ w)) (𝓝[>] 0)
      (𝓝 0) := by
    refine isLittleO_one_iff ℝ |>.1 <| IsLittleO.of_bound fun c hc ↦ ?_
    have hb := ((hv w).comp_tendsto hs).bound (c := 2 / Real.pi * c) (by positivity)
    filter_upwards [hb, Ioo_mem_nhdsGT Real.pi_pos] with s hs' hsπ
    have hpos : 0 < 2 / Real.pi * s := by have := hsπ.1; positivity
    simp only [Function.comp_apply, pureGaugeAmplitude_single, map_smul, norm_smul,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hsπ.1] at hs'
    rw [norm_one, mul_one]
    refine le_of_mul_le_mul_left ?_ hpos
    calc 2 / Real.pi * s * ‖T (EuclideanSpace.single μ s) (PiLp.single 2 μ w)‖
        ≤ ‖cexp (I * s) - 1‖ * ‖T (EuclideanSpace.single μ s) (PiLp.single 2 μ w)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_norm_cexp_I_mul_sub_one hsπ.1.le hsπ.2.le)
            (norm_nonneg _)
      _ ≤ 2 / Real.pi * c * s := hs'
      _ = 2 / Real.pi * s * c := by ring
  exact tendsto_nhds_unique hlim hzero

/-- **The linear term of the affine part of a covariant symbol vanishes** (Supplement,
`S-lem:second-order-vanishing`, proof of (a): "Differentiating the covariance under the reflection
`R_λ` … at `p = 0`, where `T(0) = 0` makes the derivatives of `ρ(R_λ, ·)` drop out, gives
`(a_ϱ)_{μν} = (-1)^{[ϱ = λ] + [μ = λ] + [ν = λ]} (a_ϱ)_{μν}`", applied to the affine part as in
the remark after `S-lem:angular-coefficient`): if `T` has the affine part `a₁ p` at `0` along
`p → 0`, `p ≠ 0`, and is covariant under the reflection `R_λ` of each axis to first order,
`T(R_λ p) ρ_λ(p) - ρ_λ(p) T(p) = o(|p|)`, with `ρ_λ` continuous at `0` and `ρ_λ(0)` the
reflection of `ℂ^ι ⊗ W`, then `a₁ = 0`.

The linear map `p ↦ a₁(R_λ p) ρ_λ(0) - ρ_λ(0) a₁(p)` differs from `T(R_λ p) ρ_λ(p) - ρ_λ(p) T(p)`
by `O(|p|²) + O(|p|) (ρ_λ(p) - ρ_λ(0)) = o(|p|)`, so it is `o(|p|)`, hence `0`
(`LinearMap.eq_zero_of_isLittleO`), and `a₁` is a linear symbol covariant under the
reflections (`eq_zero_of_apply_reflection_mul_eq`). -/
theorem _root_.Asymptotics.HasAffinePart.eq_zero_of_isLittleO_reflection
    (hT : HasAffinePart T 0 a₁ 0 (𝓝[≠] 0))
    {ρ : ι → EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (hρ : ∀ l, ContinuousAt (ρ l) 0)
    (hρ₀ : ∀ l, ρ l 0 = ((SignedPerm.reflection l).linearIsometryEquiv 2 ℂ W :
      PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)))
    (hcov : ∀ l, (fun p ↦ T ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ p) * ρ l p -
      ρ l p * T p) =o[𝓝[≠] 0] fun p ↦ p) : a₁ = 0 := by
  refine eq_zero_of_apply_reflection_mul_eq fun l ↦ ?_
  set R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    (SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ
  set r := ρ l 0
  -- the remainders `T(p) - a₁ p` and `T(R p) - a₁ (R p)` are `o(|p|)`
  have hsq : (fun p : EuclideanSpace ℝ ι ↦ ‖p‖ ^ 2) =o[𝓝[≠] 0] fun p ↦ p := by
    refine (isLittleO_norm_pow_id one_lt_two).mono nhdsWithin_le_nhds |>.congr_left fun p ↦ ?_
    rfl
  have hT' : (fun p ↦ T p - a₁ p) =o[𝓝[≠] 0] fun p ↦ p :=
    ((hasAffinePart_at_zero_iff.1 hT).trans_isLittleO hsq).congr_left fun p ↦ by simp
  have hTR : (fun p ↦ T (R p) - a₁ (R p)) =o[𝓝[≠] 0] fun p ↦ p :=
    (hT'.comp_tendsto (tendsto_signedPerm_nhdsNE _)).trans_isBigO
      (isBigO_of_le _ fun p ↦ by simp)
  -- `ρ_λ(p)` is bounded and `ρ_λ(p) - ρ_λ(0) → 0`
  have hρb : (ρ l) =O[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
    ((hρ l).norm.isBoundedUnder_le.isBigO_one ℝ).mono nhdsWithin_le_nhds
  have hρo : (fun p ↦ ρ l p - r) =o[𝓝[≠] 0] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 <| (tendsto_sub_nhds_zero_iff.2 (hρ l)).mono_left nhdsWithin_le_nhds
  -- the linear map `p ↦ a₁(R p) r - r a₁(p)` is `o(|p|)`
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W) :=
    { toFun p := a₁ (R p) * r - r * a₁ p
      map_add' p q := by simp only [map_add, add_mul, mul_add]; abel
      map_smul' c p := by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_sub,
        RingHom.id_apply] }
  have ha₁ : (a₁ : EuclideanSpace ℝ ι → _) =O[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    isBigO_of_le' _ fun p ↦ by simpa using a₁.le_opNorm p
  have ha₁R : (fun p ↦ a₁ (R p)) =O[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    isBigO_of_le' _ fun p ↦ by simpa using a₁.le_opNorm (R p)
  have h1 : (fun p ↦ (T (R p) - a₁ (R p)) * ρ l p) =o[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    (hTR.norm_right.mul_isBigO hρb).congr_right fun p ↦ by simp
  have h2 : (fun p ↦ ρ l p * (T p - a₁ p)) =o[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    (hρb.mul_isLittleO hT'.norm_right).congr_right fun p ↦ by simp
  have h3 : (fun p ↦ a₁ (R p) * (ρ l p - r)) =o[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    (ha₁R.mul_isLittleO hρo).congr_right fun p ↦ by simp
  have h4 : (fun p ↦ (ρ l p - r) * a₁ p) =o[𝓝[≠] 0] fun p ↦ ‖p‖ :=
    (hρo.mul_isBigO ha₁).congr_right fun p ↦ by simp
  have hL : (L : EuclideanSpace ℝ ι → _) =o[𝓝[≠] 0] fun p ↦ p := by
    refine IsLittleO.of_norm_right ((((((hcov l).norm_right.sub h1).add h2).sub h3).add
      h4).congr_left fun p ↦ ?_)
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    noncomm_ring
  intro v
  have h0 := congrArg (· v) (L.eq_zero_of_isLittleO hL)
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, sub_eq_zero] at h0
  rwa [← hρ₀]

/-- **The affine part of a transverse covariant symbol vanishes** (Supplement, the remark after
`S-lem:angular-coefficient`, with the proof of `S-lem:second-order-vanishing`(a)): if `T` has the
affine part `a₀ + a₁ p` at `0` along `p → 0`, `p ≠ 0`, annihilates the pure gauge amplitudes to
first order, `T(p)(v(p) ⊗ w) = o(|p|)`, and is covariant under the reflections of the axes to
first order, `T(R_λ p) ρ_λ(p) - ρ_λ(p) T(p) = o(|p|)`, with `ρ_λ` continuous at `0` and `ρ_λ(0)`
the reflection, then `a₀ = 0` and `a₁ = 0`
(`Asymptotics.HasAffinePart.eq_zero_of_isLittleO_apply_pureGaugeAmplitude`,
`Asymptotics.HasAffinePart.eq_zero_of_isLittleO_reflection`).

The source asks the covariance under all signed permutations, exactly; only the reflections are
used, to first order. -/
theorem _root_.Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO
    (hT : HasAffinePart T a₀ a₁ 0 (𝓝[≠] 0))
    (hv : ∀ w, (fun p ↦ T p (pureGaugeAmplitude p w)) =o[𝓝[≠] 0] fun p ↦ p)
    {ρ : ι → EuclideanSpace ℝ ι → PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)}
    (hρ : ∀ l, ContinuousAt (ρ l) 0)
    (hρ₀ : ∀ l, ρ l 0 = ((SignedPerm.reflection l).linearIsometryEquiv 2 ℂ W :
      PiLp 2 (fun _ : ι ↦ W) →L[ℂ] PiLp 2 (fun _ : ι ↦ W)))
    (hcov : ∀ l, (fun p ↦ T ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ p) * ρ l p -
      ρ l p * T p) =o[𝓝[≠] 0] fun p ↦ p) : a₀ = 0 ∧ a₁ = 0 := by
  obtain rfl := hT.eq_zero_of_isLittleO_apply_pureGaugeAmplitude hv
  exact ⟨rfl, hT.eq_zero_of_isLittleO_reflection hρ hρ₀ hcov⟩

/-! ### Matrix symbols -/

section Matrix

variable (ι) in
/-- The matrices read as operators on `ℂ^ι` (`Matrix.toEuclideanCLM`), as a real continuous
linear map, an isometry for the `L²` operator norm. -/
private def toEuclideanCLMReal :
    Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ) 1
    fun A ↦ by simp [l2_opNorm_toEuclideanCLM]

private theorem toEuclideanCLMReal_apply (A : Matrix ι ι ℂ) :
    toEuclideanCLMReal ι A = toEuclideanCLM (n := ι) (𝕜 := ℂ) A :=
  rfl

/-- **The affine part of a transverse covariant matrix symbol vanishes** (Supplement, the remark
after `S-lem:angular-coefficient`, with the proof of `S-lem:second-order-vanishing`(a)): let
`f(ξ)` be `ι × ι` matrices with the affine part `a₀ + a₁ ξ` at `0` along `ξ → 0`, `ξ ≠ 0`, which
annihilate `v(ξ) = (e^{iξ_μ} - 1)_μ` to first order, `f(ξ) v(ξ) = o(|ξ|)`, and which are covariant
under the reflections `R_λ` of the axes to first order,
`f(R_λ ξ) ρ_λ(ξ) - ρ_λ(ξ) f(ξ) = o(|ξ|)`, with `ρ_λ` continuous at `0` and `ρ_λ(0)` the signed
permutation matrix of `R_λ`.  Then `a₀ = 0` and `a₁ = 0`.

This is `Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO` for the operators
`f(ξ) ⊗ 1` on `ℂ^ι` (`Matrix.toEuclideanCLM`, an isometric `*`-isomorphism for the `L²` operator
norm), the signed permutation matrices acting as the signed permutations
(`SignedPerm.toEuclideanCLM_toMatrix`). -/
theorem _root_.Asymptotics.HasAffinePart.eq_zero_and_eq_zero_of_isLittleO_mulVec
    {f : EuclideanSpace ℝ ι → Matrix ι ι ℂ} {a₀ : Matrix ι ι ℂ}
    {a₁ : EuclideanSpace ℝ ι →L[ℝ] Matrix ι ι ℂ} (hf : HasAffinePart f a₀ a₁ 0 (𝓝[≠] 0))
    (hv : (fun ξ ↦ f ξ *ᵥ fun μ ↦ cexp (I * ξ μ) - 1) =o[𝓝[≠] 0] fun ξ ↦ ξ)
    {ρ : ι → EuclideanSpace ℝ ι → Matrix ι ι ℂ} (hρ : ∀ l, ContinuousAt (ρ l) 0)
    (hρ₀ : ∀ l, ρ l 0 = (SignedPerm.reflection l).toMatrix)
    (hcov : ∀ l, (fun ξ ↦ f ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ ξ) * ρ l ξ -
      ρ l ξ * f ξ) =o[𝓝[≠] 0] fun ξ ↦ ξ) : a₀ = 0 ∧ a₁ = 0 := by
  set Φ := toEuclideanCLMReal ι
  have hinj (A : Matrix ι ι ℂ) (h : Φ A = 0) : A = 0 :=
    (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective (h.trans (map_zero _).symm)
  have hT := hf.map Φ
  -- the transversality of `f(ξ) ⊗ 1`
  have hv' (w : ℂ) : (fun ξ ↦ Φ (f ξ) (pureGaugeAmplitude ξ w)) =o[𝓝[≠] 0] fun ξ ↦ ξ := by
    have hE := (EuclideanSpace.equiv ι ℂ).symm.toContinuousLinearMap.isBigO_comp
      (fun ξ : EuclideanSpace ℝ ι ↦ f ξ *ᵥ fun μ ↦ cexp (I * ξ μ) - 1) (𝓝[≠] 0)
    refine ((hE.trans_isLittleO hv).const_smul_left w).congr_left fun ξ ↦ ?_
    ext ν
    simp [Φ, toEuclideanCLMReal_apply, EuclideanSpace.equiv, mulVec, dotProduct, Finset.sum_mul,
      mul_assoc, mul_comm w]
  -- the covariance of `f(ξ) ⊗ 1`
  have hcov' (l : ι) : (fun ξ ↦ Φ (f ((SignedPerm.reflection l).linearIsometryEquiv 2 ℝ ℝ ξ)) *
      Φ (ρ l ξ) - Φ (ρ l ξ) * Φ (f ξ)) =o[𝓝[≠] 0] fun ξ ↦ ξ := by
    refine ((hcov l).norm_left.congr_left fun ξ ↦ ?_).of_norm_left
    simp only [Φ, toEuclideanCLMReal_apply, ← map_mul, ← map_sub, l2_opNorm_toEuclideanCLM]
  obtain ⟨h₀, h₁⟩ := hT.eq_zero_and_eq_zero_of_isLittleO hv'
    (fun l ↦ Φ.continuous.continuousAt.comp (hρ l))
    (fun l ↦ by simp [Φ, toEuclideanCLMReal_apply, hρ₀, SignedPerm.toEuclideanCLM_toMatrix])
    hcov'
  refine ⟨hinj _ h₀, ContinuousLinearMap.ext fun ξ ↦ hinj _ ?_⟩
  simpa using congrArg (· ξ) h₁

end Matrix

end CoreLean.WilsonLoop
