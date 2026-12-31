module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.StepGaussianCoordinates
public import CoreLean.WilsonLoop.Core.CutoffIntegral

/-!
# The cut-off density of a torus step

## Main statements

* `IsWalkSupport.eq_univ_of_domain_eq_univ`: a support of a step whose Dirichlet domain is
  the torus is the whole torus.
* `FluctStep.integral_eq_gaussianOfForm` transports the integral to the free bonds
  when the density exponents agree on the support of the cut-off.
* `FluctStep.prefactor`: the prefactor `(γ_r/2π)^{N/2} (L^{-3d})^{N_c} ∏_c |det(L q_c)|⁻¹` of
  Core `eq:step-torus-identity`.
* `FluctStep.exp_zeroTotal_eq`, `FluctStep.exp_zeroIdentity_eq` identify the prefactor of the
  step, times its Gaussian integral, with the exponential of the order-zero sum.
* `StepTheorem.exp_newE_eq`, `StepTheorem.stepIdentities`: Core `thm:small-field-step`(iii) at
  other data, with the prefactor as the exponential of `zeroTotal`.

## Proof

The change of coordinates preserves Euclidean volume. Writing both Gaussian measures
as densities makes the cancellation of the quadratic form explicit. No identification
of the moved minimisers is needed where the cut-off vanishes.

## References

Core `eq:fluctuation-weight`, `eq:step-torus-identity`, [WL] `eq:zero-coupling-family`.
-/

@[expose] public section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational ComplexGauss ConjAlgebra JacReal JacZ ParamExp

open GaugeGroup WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- A support of a step whose Dirichlet domain is the torus is the whole torus: every site is
at distance zero from its own point of the domain. -/
theorem IsWalkSupport.eq_univ_of_domain_eq_univ {S : SeqDom} {n mw RW : ℕ}
    {W : Set (Site (SequenceAverages.N0 S))} (h : IsWalkSupport S n mw RW univ W) : W = univ :=
  eq_univ_of_forall fun x ↦ h.near_domain x (S.ef x) (mem_univ _) <| by
    rw [dist_self]
    have := (Lattices.sp_pos S.Lpos 0 (k := S.k)).le
    positivity

namespace FluctStep

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

variable (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

section Density

variable {m : ℕ} [NeZero m] {T : Finset (Fin 4 × Site m)}
  {e : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = m} {χ : ℝ → ℝ}

omit [NeZero m] in
open Classical in
/-- The two cut-offs in Core `eq:step-torus-identity` agree, including at the boundary.
Both use the matrix norm of the value of the field. -/
theorem cutP_eq_fluctCutoff (hχ : ∀ b, X.cut.χ b = χ)
    (hT : ∀ b : Bd 𝒢.S n, b ∈ 𝒢.bs ↔ (b.1, b.2.cast e) ∈ T)
    (x) (A : T → LieSpace hG) (hA : Form1.cast e (X.field x) = lieForm hG T A) :
    X.cutP x = fluctCutoff hG χ 𝒞.g A := by
  have hv (b : T) : LieSpace.val (A b) = lieForm hG T A b.val.1 b.val.2 :=
    (lieForm_apply_of_mem A b.property).symm
  unfold cutP fluctCutoff
  simp_rw [hv]
  rw [Finset.prod_coe_sort T (fun b ↦ χ (𝒞.g * ‖lieForm hG T A b.1 b.2‖))]
  refine Finset.prod_equiv (Site.bondCastEquiv e)
    (fun b ↦ by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ b)]; exact hT b) ?_
  intro b _
  change X.cut.χ b _ = χ (𝒞.g * ‖lieForm hG T A b.1 (b.2.cast e)‖)
  rw [hχ, ← hA, Form1.cast_apply_cast]

open Classical in
private lemma real_of_cutP_ne_zero (x) (hx : X.cutP x ≠ 0) :
    𝒢.IsRealField 𝒞.g 𝔫.εf (X.field x) := by
  refine X.field_real x fun b hb ↦ lt_of_not_ge fun h ↦ hx ?_
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩) (X.cut.zero b _ h)

open Classical in
/-- **The fluctuation integral in free-bond coordinates** (Core
`eq:step-torus-identity`). In the density with respect to volume the exponent is
`-Q/2 + R`, so only `R` remains against the probability measure of `Q`. The moved
minimiser `Un` of `hR` is minimal on the support `𝒢.W` of the step, as in upstream's density
`FluctStep.dens_eq`. On the torus a minimal configuration of the torus qualifies
(`supportedMinimalField_of_univ`, `IsWalkSupport.eq_univ_of_domain_eq_univ`). -/
theorem integral_eq_gaussianOfForm (hχ₀ : IsStepCutoff χ 𝔫.εf) (hχ : ∀ b, X.cut.χ b = χ)
    (hT : ∀ b : Bd 𝒢.S n, b ∈ 𝒢.bs ↔ (b.1, b.2.cast e) ∈ T)
    (Q : QuadraticForm ℝ (T → LieSpace hG)) (R : (T → LieSpace hG) → ℂ)
    (hQ : X.gauss = ∫ A, Real.exp (-Q A / 2))
    (hR : ∀ σ : CoordSetting G (r0 (hS 𝒢.S) 𝔫.rM) (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n,
      σ.Vref = 𝒢.D.Vn n → (∀ c, c ∈ σ.cset ↔ c ∈ cO 𝒢.S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ bO 𝒢.S n) →
      ∀ A ∈ fluctDomain hG 𝒞.g 𝔫.εf, ∀ B, Form1.cast e B = lieForm hG T A →
      ∃ Un, SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0
          (movedData 𝒢.S n 𝒢.D.U (Bprime σ ((𝒞.g : ℂ) • B)))
          (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un) ∧
        𝒢.dExp 𝒞 σ B Un = ((-Q A / 2 : ℝ) : ℂ) + R A) :
    X.integral 𝒱 = ∫ A, (fluctCutoff hG χ 𝒞.g A : ℂ) * Complex.exp (R A)
      ∂gaussianOfForm Q := by
  obtain ⟨φ, hφ⟩ := exists_fldR_isometry hG (hmw := X.hmw) (hC := X.hC)
    𝒢.step.lt_k X.bs_sub e T hT
  obtain ⟨σ, href, hc, hb, -, hd⟩ := X.dens_eq 𝒱
  have hpos := (X.sum_Ed (Br := 1) le_rfl).1
  have hne := Complex.ofReal_ne_zero.mpr hpos.ne'
  apply mul_left_cancel₀ hne
  rw [X.gauss_mul_integral, integral_gaussianOfForm, ← hQ, ← integral_const_mul]
  let f (A : T → LieSpace hG) := (X.gauss : ℂ) *
    ((Real.exp (-Q A / 2) / X.gauss) • ((fluctCutoff hG χ 𝒞.g A : ℂ) * Complex.exp (R A)))
  let F (y : PiLp 2 fun _ : T ↦ LieSpace hG) := f (WithLp.ofLp y)
  refine Eq.trans ?_ ((φ.measurePreserving.integral_comp
    φ.toHomeomorph.measurableEmbedding F).trans
      (PiLp.volume_preserving_toLp_pi.integral_comp
        (MeasurableEquiv.toLp 2 (T → LieSpace hG)).measurableEmbedding F).symm)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  let A := WithLp.ofLp (φ x)
  change X.dens 𝒱 x = f A
  have hcut := X.cutP_eq_fluctCutoff hχ hT x A (hφ x)
  unfold f
  rw [← hcut, Complex.real_smul, Complex.ofReal_div]
  by_cases hx : X.cutP x = 0
  · simp only [dens, hx, Complex.ofReal_zero, zero_mul, mul_zero]
  have hA : A ∈ fluctDomain hG 𝒞.g 𝔫.εf :=
    support_fluctCutoff_subset hχ₀ (show fluctCutoff hG χ 𝒞.g A ≠ 0 by rwa [← hcut])
  obtain ⟨Un, hUn, he⟩ := hR σ href hc hb A hA (X.field x) (hφ x)
  rw [hd x (X.real_of_cutP_ne_zero x hx) Un hUn, he, Complex.exp_add, ← Complex.ofReal_exp]
  field_simp

end Density

/-- **The prefactor of Core `eq:step-torus-identity`** at `σ₀ = 1` (it cancels at each coarse
bond): `c_N ∏_c |det(L q_c)|⁻¹` with `c_N = (γ_r/2π)^{N/2} (L^{-3d})^{N_c}`, for `N` the dimension
of the free field and `N_c` the number of the coarse bonds. -/
def prefactor (hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie) :
    ℝ :=
  (𝔫.F.γr / (2 * Real.pi)) ^ (((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2) *
    ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹ ^ Fintype.card (Bd 𝒢.S (n + 1)) *
    ∏ c : Bd 𝒢.S (n + 1), |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S))
      (JacF.Lq_mem_lie (hq c)))|⁻¹

/-- The factor of Core `thm:small-field-step`(iii) (`StepTheorem.identity`) at `σ₀ = 1` is the
prefactor. -/
theorem ofReal_prefactor_eq
    (hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie) :
    (((𝔫.F.γr / (2 * Real.pi)) ^ (((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2) *
        (1 * ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹) ^
          Fintype.card (Bd 𝒢.S (n + 1)) : ℝ) : ℂ) *
        ((∏ c : Bd 𝒢.S (n + 1),
          (1 * |LinearMap.det (restrR hG (JacF.Lq X.avg (X.bot c) c.1 (hS 𝒢.S))
            (JacF.Lq_mem_lie (hq c)))|)⁻¹ : ℝ) : ℂ) = X.prefactor hq := by
  simp only [one_mul, prefactor, Finset.prod_inv_distrib]
  push_cast
  ring

/-- **The prefactor of Core `eq:step-torus-identity`** times the Gaussian integral of the step is
the exponential of `zeroTotal`, the value of the order-zero sum ([WL] `eq:zero-coupling-family`),
with no family. -/
theorem exp_zeroTotal_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hΛ : 𝒢.Λ = univ)
    (hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie) :
    Complex.exp X.zeroTotal = X.prefactor hq * X.gauss := by
  rw [← X.ofReal_prefactor_eq hq]
  obtain ⟨_, hJ⟩ := X.exp_zc G.isClosed_mats G.isConnected_carrier hΛ
  have hγ : 0 < 𝔫.F.γr := X.walks.2.2.2.2
  have hπ : 0 < 2 * Real.pi := by positivity
  have hdet (d : ℝ) : Real.exp (Real.log X.gauss - d * Real.log (2 * Real.pi / 𝔫.F.γr)) =
      (𝔫.F.γr / (2 * Real.pi)) ^ d * X.gauss := by
    rw [sub_eq_neg_add, Real.exp_add, Real.exp_log (X.sum_Ed le_rfl).1,
      Real.rpow_def_of_pos (div_pos hγ hπ), ← inv_div (2 * Real.pi), Real.log_inv]
    ring_nf
  rw [zeroTotal, Complex.exp_add, ← Complex.ofReal_exp, hdet, Complex.exp_sum]
  simp_rw [fun c ↦ (hJ c).2 1 one_pos]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  ring

/-- **The prefactor of Core `eq:step-torus-identity`** is the exponential of the
order-zero sum ([WL] `eq:zero-coupling-family`) (`exp_zeroTotal_eq`). -/
theorem exp_zeroIdentity_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hΛ : 𝒢.Λ = univ) {E : TermFamily (N := N) 𝒢.S} (hid : X.ZeroIdentity E)
    (hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X.avg (X.bot c) c.1 (hS 𝒢.S) B ∈ G.lie) :
    Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
        regularSumAt hG (n + 1) E 𝒢.D.U z) = X.prefactor hq * X.gauss := by
  rw [hid.total_eq_zeroTotal]
  exact X.exp_zeroTotal_eq hΛ hq

/-- The two identities needed at a new background in Core `eq:step-torus-identity`.
The order-zero sum accounts for all factors outside the normalised integral. -/
structure StepIdentities (Ezero E : TermFamily (N := N) 𝒢.S) : Prop where
  /-- The order-zero formula in step coordinates. -/
  zero : X.ZeroIdentity Ezero
  /-- The full family at the same background. -/
  full : Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) E 𝒢.D.U z) =
    Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) Ezero 𝒢.D.U z) * X.integral 𝒱

end FluctStep

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **Core `thm:small-field-step`(iii) with the prefactor as an exponential** ([WL]
`eq:zero-coupling-family`): at other data `D` on the torus, with a step `Y` of the same cut-off,
`exp Σ_z 𝐄^{(n+1)}(U, z) = exp(zeroTotal Y) · ∫ … ` for the new family of `X` at the background
`U = D.U`. No family of order zero enters (`exp_zeroTotal_eq`). -/
theorem StepTheorem.exp_newE_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {X : FluctStep 𝔫 𝒢 𝒞}
    {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
    (hs : StepTheorem X 𝒱) (hΛ : 𝒢.Λ = univ)
    {D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h : B₃ * D.ε₁ ≤ cloc}
    (Y : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h)) (hcut : Y.cut = X.cut) :
    Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
        regularSumAt hG (n + 1) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) D.U z) =
      Complex.exp Y.zeroTotal * Y.integral 𝒱 := by
  obtain ⟨hq, hfull⟩ := hs.identity D h Y hcut
  rw [hfull 1 one_pos, Y.exp_zeroTotal_eq hΛ hq, ← Y.ofReal_prefactor_eq hq]

/-- **Core `thm:small-field-step`(iii) and [WL] `eq:zero-coupling-family` at the
same data.** The two families are fixed at the original step. The new step supplies
the Gaussian and the integral for the new background. -/
theorem StepTheorem.stepIdentities [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {X : FluctStep 𝔫 𝒢 𝒞}
    {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
    (hs : StepTheorem X 𝒱) (hz : X.ZeroOrderStep) (hΛ : 𝒢.Λ = univ)
    {D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h : B₃ * D.ε₁ ≤ cloc}
    (Y : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h)) (hcut : Y.cut = X.cut) :
    Y.StepIdentities 𝒱 (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) := by
  have hzero := hz.identity D h Y
  refine ⟨hzero, (hs.exp_newE_eq hΛ Y hcut).trans ?_⟩
  rw [hzero.total_eq_zeroTotal]

end CoreLean.WalkFamilies
