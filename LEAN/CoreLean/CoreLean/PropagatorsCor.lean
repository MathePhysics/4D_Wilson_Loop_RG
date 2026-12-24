/-
`cor:propagators` of BALABAN_CORE.tex, the steps of its proof in abstract form:

* `eigen_pos`, `G_pos_def` ((i), "the positivity of `G`"): on a finite-dimensional real inner product space (the forms with
  values in `𝔤`, with the real pairing), if `G` is symmetric, `G(I - R_G) = G_0` with `G_0` positive definite, and
  `‖R_G‖ < 1` in `L²`, then every eigenvalue of `G` is positive (`A₁ = (I - R_G)^{-1}A₀`,
  `⟨A₁, G_0A₁⟩ = κ⟨A₁, (I - R_G)A₁⟩`, `⟨A₁, (I - R_G)A₁⟩ ≥ (1 - ‖R_G‖)‖A₁‖²`), and `G` is positive definite (the spectral
  theorem: `⟨A, GA⟩ = Σ_i κ_i⟨e_i, A⟩²`);
* `apply_eq_zero_of_inner`, `posdef_of_nonneg` ((i), "an invertible symmetric operator with a nonnegative form is positive
  definite, and so is its inverse": `Δ'_𝖺`, `G'`, `Q'G'^2Q'^*` and its inverse);
* `analyticAt_inverse_comp` ((ii)): the inverse of an invertible operator depending analytically on a parameter is analytic
  there (`analyticAt_inverse`);
* `neumann_analytic` (`prop:landau-divergence`(ii), the holomorphy of the series in the forms of the second entry);
* `inverse_conj` ((iii)): `(uAu^{-1})^{-1} = uA^{-1}u^{-1}`, also when `A` is not invertible (both sides vanish);
* `walk_sum_le` ((iv)–(vi) for `G'`): `Σ_n 48xⁿ ≤ 96` for `0 ≤ x ≤ ½`, so that the constants `24C` of the walk terms become
  `2304C`;
* `ratio_vii` ((vii), the projections): `a_j^pa_{j'}^{p'}a_{j(y₁)}^{-4}a_{j(y₂)}^{-4} ≤
  L^{10}a_j^{p+p'-4}a_{j'}^{-4}e^{6ε(d(y, y₁) + d(y₁, y₂) + d(y₂, y'))}` from the three bounds of the ratios of the spacings
  with `ε = 2^{-20}δ` (`6ε ≤ 2^{-17}δ`), for `p' ≤ 2`; `chain3`: the chain of the three kernels.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open scoped InnerProductSpace

noncomputable section

namespace CoreLean
namespace PropagatorsCor

section Pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **An eigenvalue of `G` is positive.** -/
theorem eigen_pos (G G0 R : E →L[ℝ] E) (hGR : G * (1 - R) = G0) (hG0 : ∀ A, A ≠ 0 → 0 < ⟪A, G0 A⟫_ℝ)
    (hR : ‖R‖ < 1) {A₀ : E} (hA₀ : A₀ ≠ 0) {κ : ℝ} (hκ : G A₀ = κ • A₀) : 0 < κ := by
  have hu : IsUnit (1 - R) := (Units.oneSub R hR).isUnit
  set A₁ := Ring.inverse (1 - R) A₀ with hA₁d
  have hA₁ : (1 - R) A₁ = A₀ := by
    rw [hA₁d, ← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]
  have hA₁0 : A₁ ≠ 0 := fun h => hA₀ (by rw [← hA₁, h, map_zero])
  have hG0A : G0 A₁ = κ • (1 - R) A₁ := by
    rw [← hGR, ContinuousLinearMap.mul_apply, hA₁, hκ]
  have h1 := hG0 A₁ hA₁0
  rw [hG0A, inner_smul_right] at h1
  have h2 : 0 < ⟪A₁, (1 - R) A₁⟫_ℝ := by
    have e : ⟪A₁, (1 - R) A₁⟫_ℝ = ‖A₁‖ ^ 2 - ⟪A₁, R A₁⟫_ℝ := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right, real_inner_self_eq_norm_sq]
    have h3 : ⟪A₁, R A₁⟫_ℝ ≤ ‖R‖ * ‖A₁‖ ^ 2 := by
      calc ⟪A₁, R A₁⟫_ℝ ≤ ‖A₁‖ * ‖R A₁‖ := real_inner_le_norm _ _
        _ ≤ ‖A₁‖ * (‖R‖ * ‖A₁‖) := mul_le_mul_of_nonneg_left (R.le_opNorm A₁) (norm_nonneg _)
        _ = ‖R‖ * ‖A₁‖ ^ 2 := by ring
    have h4 : 0 < ‖A₁‖ := norm_pos_iff.2 hA₁0
    rw [e]
    nlinarith [pow_pos h4 2]
  by_contra hk
  push Not at hk
  nlinarith

/-- **`G` is positive definite.** -/
theorem G_pos_def (G G0 R : E →L[ℝ] E) (hsym : (G : E →ₗ[ℝ] E).IsSymmetric) (hGR : G * (1 - R) = G0)
    (hG0 : ∀ A, A ≠ 0 → 0 < ⟪A, G0 A⟫_ℝ) (hR : ‖R‖ < 1) (A : E) (hA : A ≠ 0) : 0 < ⟪A, G A⟫_ℝ := by
  set n := Module.finrank ℝ E
  set b := hsym.eigenvectorBasis (rfl : Module.finrank ℝ E = n)
  set κ := hsym.eigenvalues (rfl : Module.finrank ℝ E = n)
  have hκ : ∀ i, 0 < κ i := fun i => by
    refine eigen_pos G G0 R hGR hG0 hR (b.orthonormal.ne_zero i) ?_
    exact hsym.apply_eigenvectorBasis (rfl : Module.finrank ℝ E = n) i
  have hrep : ∀ i, b.repr (G A) i = κ i * b.repr A i := fun i =>
    hsym.eigenvectorBasis_apply_self_apply (rfl : Module.finrank ℝ E = n) A i
  have e : ⟪A, G A⟫_ℝ = ∑ i, κ i * (b.repr A i) ^ 2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrep i]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [e]
  obtain ⟨i, hi⟩ : ∃ i, b.repr A i ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (b.repr.injective (by ext i; simp [h i]))
  refine lt_of_lt_of_le (mul_pos (hκ i) (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _))) ?_
  exact Finset.single_le_sum (f := fun i => κ i * (b.repr A i) ^ 2)
    (fun j _ => mul_nonneg (hκ j).le (sq_nonneg _)) (Finset.mem_univ i)

/-- For a symmetric operator with a nonnegative form, `⟨x, Tx⟩ = 0` forces `Tx = 0`. -/
theorem apply_eq_zero_of_inner (T : E →L[ℝ] E) (hsym : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) {x : E} (hx : ⟪x, T x⟫_ℝ = 0) : T x = 0 := by
  set y := T x
  set s := ⟪y, y⟫_ℝ
  set q := ⟪y, T y⟫_ℝ
  have hs : 0 ≤ s := real_inner_self_nonneg
  have hq : 0 ≤ q := hpos y
  have hxy : ⟪x, T y⟫_ℝ = s := by
    have := hsym x y
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this]
  have key : ∀ t : ℝ, 0 ≤ 2 * t * s + t ^ 2 * q := fun t => by
    have h := hpos (x + t • y)
    have e : ⟪x + t • y, T (x + t • y)⟫_ℝ = ⟪x, T x⟫_ℝ + 2 * t * s + t ^ 2 * q := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_left, hxy]
      simp only [conj_trivial]
      change ⟪x, T x⟫_ℝ + t * s + (t * s + t * (t * q)) = _
      ring
    rw [e, hx] at h
    linarith
  have h1 := key (-(s / (q + 1)))
  have hq1 : 0 < q + 1 := by linarith
  have h2 : s = 0 := by
    have e : 2 * -(s / (q + 1)) * s + (-(s / (q + 1))) ^ 2 * q = -(s ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at h1
    have : s ^ 2 * (q + 2) ≤ 0 := by
      have h3 := div_nonneg_iff.1 h1
      rcases h3 with ⟨h4, -⟩ | ⟨-, h5⟩
      · linarith
      · nlinarith [pow_pos hq1 2]
    nlinarith [sq_nonneg s]
  exact inner_self_eq_zero.1 h2

/-- **An invertible symmetric operator with a nonnegative form is positive definite, and so is its inverse.** -/
theorem posdef_of_nonneg (T Ti : E →L[ℝ] E) (hsym : (T : E →ₗ[ℝ] E).IsSymmetric) (hpos : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    (hTi : T * Ti = 1) (hiT : Ti * T = 1) :
    (∀ x, x ≠ 0 → 0 < ⟪x, T x⟫_ℝ) ∧ (∀ y, y ≠ 0 → 0 < ⟪y, Ti y⟫_ℝ) := by
  have hinj : ∀ x, T x = 0 → x = 0 := fun x h => by
    have := congrArg (fun F : E →L[ℝ] E => F x) hiT
    simp only [ContinuousLinearMap.mul_apply, h, map_zero, ContinuousLinearMap.one_apply] at this
    exact this.symm
  have hpd : ∀ x, x ≠ 0 → 0 < ⟪x, T x⟫_ℝ := fun x hx => by
    rcases (hpos x).lt_or_eq with h | h
    · exact h
    · exact absurd (hinj x (apply_eq_zero_of_inner T hsym hpos h.symm)) hx
  refine ⟨hpd, fun y hy => ?_⟩
  set x := Ti y
  have hTx : T x = y := by
    have := congrArg (fun F : E →L[ℝ] E => F y) hTi
    simpa using this
  have hx : x ≠ 0 := fun h => hy (by rw [← hTx, h, map_zero])
  have := hpd x hx
  rw [← hTx, real_inner_comm]
  exact this

end Pos

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [HasSummableGeomSeries A]

/-- **The inverse of an analytic family of invertible operators is analytic.** -/
theorem analyticAt_inverse_comp {f : E → A} {x : E} (hf : AnalyticAt 𝕜 f x) (hu : IsUnit (f x)) :
    AnalyticAt 𝕜 (fun y => Ring.inverse (f y)) x := by
  have h := analyticAt_inverse (𝕜 := 𝕜) hu.unit
  rw [hu.unit_spec] at h
  exact h.comp hf

/-- **The Neumann series depends analytically on a linear parameter** (`prop:landau-divergence`(ii), "the operator `𝒦` is
linear in `(K, ψ, p)`, and the series converges uniformly … which gives the holomorphy"): for a continuous linear `L` and
`‖Lx‖ < 1`, `y ↦ (I - Ly)^{-1}` is analytic at `x`, and `(I - Lx)^{-1} = Σ_n(Lx)ⁿ`. -/
theorem neumann_analytic (L : E →L[𝕜] A) {x : E}
    (hx : ‖L x‖ < 1) :
    AnalyticAt 𝕜 (fun y => Ring.inverse (1 - L y)) x ∧ Ring.inverse (1 - L x) = ∑' n : ℕ, L x ^ n := by
  have hu : IsUnit (1 - L x) := (Units.oneSub (L x) hx).isUnit
  refine ⟨analyticAt_inverse_comp (analyticAt_const.sub (L.analyticAt x)) hu, ?_⟩
  rw [NormedRing.inverse_one_sub _ hx]
  rfl

end Analytic

/-- **Conjugation and inversion commute.** -/
theorem inverse_conj {R : Type*} [Ring R] (u : Rˣ) (A : R) :
    Ring.inverse ((u : R) * A * (u⁻¹ : Rˣ)) = (u : R) * Ring.inverse A * (u⁻¹ : Rˣ) := by
  by_cases hA : IsUnit A
  · obtain ⟨a, rfl⟩ := hA
    have : (u : R) * a * (u⁻¹ : Rˣ) = ((u * a * u⁻¹ : Rˣ) : R) := by simp
    rw [this, Ring.inverse_unit, Ring.inverse_unit]
    simp [mul_assoc]
  · have hB : ¬IsUnit ((u : R) * A * (u⁻¹ : Rˣ)) := fun h => hA (by
      have e : A = ((u⁻¹ : Rˣ) : R) * ((u : R) * A * (u⁻¹ : Rˣ)) * u := by simp [mul_assoc]
      rw [e]
      exact ((u⁻¹ : Rˣ).isUnit.mul h).mul u.isUnit)
    rw [Ring.inverse_non_unit _ hA, Ring.inverse_non_unit _ hB, mul_zero, zero_mul]

/-- **The sum over the lengths of the walks**: `Σ_n 48xⁿ ≤ 96` for `0 ≤ x ≤ ½`. -/
theorem walk_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : ∑' n : ℕ, 48 * x ^ n ≤ 96 := by
  have hx1 : x < 1 := by linarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  have : (1 - x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- **The ratios of the spacings in (vii).** -/
theorem ratio_vii {L aj aj' a1 a2 ε d1 d2 d3 dyy : ℝ} (p p' : ℕ) (hp' : p' ≤ 2) (hL : 1 ≤ L) (haj : 0 < aj)
    (haj' : 0 < aj') (ha1 : 0 < a1) (ha2 : 0 < a2) (hε : 0 ≤ ε) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (h1 : a1⁻¹ ≤ L * aj⁻¹ * Real.exp (ε * d1)) (h2 : a2⁻¹ ≤ L * aj'⁻¹ * Real.exp (ε * d3))
    (h3 : aj⁻¹ ≤ L * aj'⁻¹ * Real.exp (ε * dyy)) (hd : dyy ≤ d1 + d2 + d3) (hdyy : 0 ≤ dyy) :
    aj ^ p * aj' ^ p' * a1⁻¹ ^ 4 * a2⁻¹ ^ 4 ≤
      L ^ 10 * (aj ^ p * aj ^ p' * aj⁻¹ ^ 4) * aj'⁻¹ ^ 4 * Real.exp (6 * ε * (d1 + d2 + d3)) := by
  have hL0 : 0 < L := by linarith
  -- `a_{j'} ≤ La_je^{εd(y, y')}`
  have h3' : aj' ≤ L * aj * Real.exp (ε * dyy) := by
    have h := mul_le_mul_of_nonneg_left h3 (mul_pos haj haj').le
    have e1 : aj * aj' * aj⁻¹ = aj' := by rw [mul_comm aj aj', mul_assoc, mul_inv_cancel₀ haj.ne', mul_one]
    have e2 : aj * aj' * (L * aj'⁻¹ * Real.exp (ε * dyy)) = L * aj * Real.exp (ε * dyy) := by
      calc aj * aj' * (L * aj'⁻¹ * Real.exp (ε * dyy)) = L * aj * Real.exp (ε * dyy) * (aj' * aj'⁻¹) := by ring
        _ = L * aj * Real.exp (ε * dyy) := by rw [mul_inv_cancel₀ haj'.ne', mul_one]
    rw [e1, e2] at h
    exact h
  have hp1 : aj' ^ p' ≤ (L * aj * Real.exp (ε * dyy)) ^ p' := pow_le_pow_left₀ haj'.le h3' p'
  have hq1 : a1⁻¹ ^ 4 ≤ (L * aj⁻¹ * Real.exp (ε * d1)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have hq2 : a2⁻¹ ^ 4 ≤ (L * aj'⁻¹ * Real.exp (ε * d3)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have hLp : L ^ p' ≤ L ^ 2 := pow_le_pow_right₀ hL hp'
  have hEp : Real.exp (ε * dyy) ^ p' ≤ Real.exp (ε * dyy) ^ 2 :=
    pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hp'
  have hexp : Real.exp (ε * dyy) ^ 2 * Real.exp (ε * d1) ^ 4 * Real.exp (ε * d3) ^ 4 ≤
      Real.exp (6 * ε * (d1 + d2 + d3)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hd hε, mul_nonneg hε hd2, mul_nonneg hε hd1, mul_nonneg hε hd3]
  calc aj ^ p * aj' ^ p' * a1⁻¹ ^ 4 * a2⁻¹ ^ 4
      ≤ aj ^ p * (L * aj * Real.exp (ε * dyy)) ^ p' * (L * aj⁻¹ * Real.exp (ε * d1)) ^ 4 *
          (L * aj'⁻¹ * Real.exp (ε * d3)) ^ 4 := by gcongr
    _ = (L ^ p' * Real.exp (ε * dyy) ^ p') * L ^ 8 * (aj ^ p * aj ^ p' * aj⁻¹ ^ 4) * aj'⁻¹ ^ 4 *
          (Real.exp (ε * d1) ^ 4 * Real.exp (ε * d3) ^ 4) := by ring
    _ ≤ (L ^ 2 * Real.exp (ε * dyy) ^ 2) * L ^ 8 * (aj ^ p * aj ^ p' * aj⁻¹ ^ 4) * aj'⁻¹ ^ 4 *
          (Real.exp (ε * d1) ^ 4 * Real.exp (ε * d3) ^ 4) := by gcongr
    _ = L ^ 10 * (aj ^ p * aj ^ p' * aj⁻¹ ^ 4) * aj'⁻¹ ^ 4 *
          (Real.exp (ε * dyy) ^ 2 * Real.exp (ε * d1) ^ 4 * Real.exp (ε * d3) ^ 4) := by ring
    _ ≤ _ := by gcongr

/-- **The chain of three kernels** ((vii), "with \eqref{eq:chain-summation} for `n = 3`, the rate `2^{-6}δ`, and
`α = ½`, the sum is at most `c_Σ²e^{-2^{-7}δd(y, y')}`"):
`Σ_{y₁, y₂} e^{-r(d(y, y₁) + d(y₁, y₂) + d(y₂, y'))} ≤ c²e^{-(r/2)d(y, y')}` when `Σ_z e^{-(r/4)d(y, z)} ≤ c`. -/
theorem chain3 {β : Type*} [Fintype β] {d : β → β → ℝ} (hd : ∀ y z, 0 ≤ d y z)
    (htri : ∀ y z y', d y y' ≤ d y z + d z y') {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hsum : ∀ y, ∑ z, Real.exp (-(r / 4 * d y z)) ≤ c) (y y' : β) :
    ∑ y₁, ∑ y₂, Real.exp (-(r * (d y y₁ + d y₁ y₂ + d y₂ y'))) ≤ c ^ 2 * Real.exp (-(r / 2 * d y y')) := by
  have hterm : ∀ y₁ y₂, Real.exp (-(r * (d y y₁ + d y₁ y₂ + d y₂ y'))) ≤
      Real.exp (-(r / 2 * d y y')) * (Real.exp (-(r / 4 * d y y₁)) * Real.exp (-(r / 4 * d y₁ y₂))) := by
    intro y₁ y₂
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := htri y y₁ y'
    have h2 := htri y₁ y₂ y'
    have := hd y y₁; have := hd y₁ y₂; have := hd y₂ y'
    nlinarith [mul_nonneg hr (hd y y₁), mul_nonneg hr (hd y₁ y₂), mul_nonneg hr (hd y₂ y'),
      mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr]
  calc ∑ y₁, ∑ y₂, Real.exp (-(r * (d y y₁ + d y₁ y₂ + d y₂ y')))
      ≤ ∑ y₁, ∑ y₂, Real.exp (-(r / 2 * d y y')) * (Real.exp (-(r / 4 * d y y₁)) * Real.exp (-(r / 4 * d y₁ y₂))) :=
        Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => hterm y₁ y₂
    _ = Real.exp (-(r / 2 * d y y')) * ∑ y₁, Real.exp (-(r / 4 * d y y₁)) * ∑ y₂, Real.exp (-(r / 4 * d y₁ y₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ Real.exp (-(r / 2 * d y y')) * ∑ y₁, Real.exp (-(r / 4 * d y y₁)) * c := by
        gcongr with y₁ _
        exact hsum y₁
    _ = Real.exp (-(r / 2 * d y y')) * ((∑ y₁, Real.exp (-(r / 4 * d y y₁))) * c) := by rw [Finset.sum_mul]
    _ ≤ Real.exp (-(r / 2 * d y y')) * (c * c) := by gcongr; exact hsum y
    _ = c ^ 2 * Real.exp (-(r / 2 * d y y')) := by ring

end PropagatorsCor
end CoreLean

end
