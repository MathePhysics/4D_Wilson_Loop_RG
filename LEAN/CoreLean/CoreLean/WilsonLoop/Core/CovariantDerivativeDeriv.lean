module

public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.HessianDefectBracket
public import CoreLean.WilsonLoop.Core.LandauLiftKernel
public import CoreLean.WilsonLoop.Core.LevelFeynmanVertexFamilies
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.GaugeGroup.AdExp

/-!
# The derivative of the covariant derivative in the background

Supplement `S-prop:top-level`(c), "First order in `J` and in `U`": in the units of the level the
derivative of `D_U` in the field at `U = 1` is the bracket with the linearisation of the background,
`(DD_U[b] λ)(μ, x) = ⁅b(μ, x), λ(x + e_μ)⁆`, a map without a difference; it is bounded from `ℓ²` to
`ℓ²` by the supremum of `b`.  Along the background `U(B)` the linearisation `A₁` is at most
`C L^{-(n+1)} ‖B‖_∞` (`exists_eventually_norm_fderiv_landauLift_le`), and in the units of the level
the derivative of the covariant derivative is bounded uniformly.

## Main statements

* `GaugeGroup.LieSpace.norm_lie_le`, `GaugeGroup.LieSpace.norm_lieL2_le`: the bracket of `𝔤`, and
  the pointwise bracket of the `𝔤`-valued `ℓ²` functions with a bounded function.
* `WilsonLoop.fderiv_configFamily_covariantDerivative_expField`: the derivative of `b ↦ D_{e^{ib}}`.
* `ZeroCouplingSetting.exists_eventually_norm_fderiv_levelUnitGaugeAction_le`: **the derivative of
  the covariant derivative along the background is bounded** in the units of the level.

## References

* Supplement `S-prop:top-level`(c), `S-lem:top-taylor`(i); Core `def:differences`(i).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

variable {hG}

omit [NeZero N] in
/-- **The bracket of `𝔤` is bounded**: `‖⁅X, Y⁆‖ ≤ 2√N ‖X‖ ‖Y‖` in the norm of the form of trace. -/
theorem norm_lie_le (X Y : LieSpace hG) : ‖⁅X, Y⁆‖ ≤ 2 * √N * ‖X‖ * ‖Y‖ := by
  have h (A B : LieSpace hG) : hs (val A * val B) ≤ √N * ‖A‖ * ‖B‖ := by
    refine (hs_mul_le_opNorm_mul_hs _ _).trans ?_
    rw [← norm_eq_hs]
    exact mul_le_mul_of_nonneg_right (norm_val_le A) (norm_nonneg _)
  rw [norm_eq_hs, val_lie, RegularAverages.hs_smul, Complex.norm_I, one_mul]
  refine (RegularAverages.hs_sub_le' _ _).trans ((add_le_add (h X Y) (h Y X)).trans_eq ?_)
  ring

omit [NeZero N] in
/-- **The pointwise bracket with a bounded function** is bounded on the `𝔤`-valued `ℓ²` functions:
`‖⁅j, A⁆‖₂ ≤ 2√N r ‖A‖₂` if `‖j(i)‖ ≤ r`. -/
theorem norm_lieL2_le {ι : Type*} [Fintype ι] {j : L2 hG ι} {r : ℝ} (hr : 0 ≤ r)
    (hj : ∀ i, ‖j.ofLp i‖ ≤ r) (A : L2 hG ι) : ‖lieL2 hG ι j A‖ ≤ 2 * √N * r * ‖A‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ofLp_lieL2_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_lie_le _ _).trans ?_) 2
  gcongr
  exact hj i

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup SequenceOperators

variable {n : ℕ} [NeZero n]

omit [NeZero N] in
/-- **The covariant derivative along the exponential chart** (Core `def:differences`(i)):
`(D_{e^{ib}} λ)(μ, x) = Ad(e^{ib(μ, x)}) λ(x + e_μ) - λ(x)` at the spacing `1`. -/
theorem ofLp_covariantDerivative_expField (b : Fin 4 × Site n → LieSpace hG)
    (l : LieSpace.L2 hG (Site n)) (c : Fin 4 × Site n) :
    (covariantDerivative hG 1 (expField hG 1 b).toConfig l).ofLp c =
      LieSpace.adExp hG (b c) (l.ofLp (c.2 + unit n c.1)) - l.ofLp c.2 := by
  rw [← Complex.ofReal_one, ofLp_covariantDerivative_apply hG (GField.isGField_toConfig _),
    inv_one, one_smul]
  congr 1
  apply LieSpace.ext
  simp [expField_apply, GField.toConfig_apply]

omit [NeZero N] in
/-- The covariant derivative along the exponential chart is real analytic. -/
theorem analyticAt_configFamily_covariantDerivative_expField (b₀ : Fin 4 × Site n → LieSpace hG) :
    AnalyticAt ℝ (configFamily (fun b ↦ (expField hG 1 b).toConfig) (covariantDerivative hG 1))
      b₀ := by
  refine analyticAt_toContinuousLinearMap_iff.2 fun l ↦ ?_
  refine ((PiLp.continuousLinearEquiv 2 ℝ _).symm.analyticAt _).comp
    (f := fun b ↦ (covariantDerivative hG 1 (expField hG 1 b).toConfig l).ofLp) ?_
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  simp only [ofLp_covariantDerivative_expField]
  exact (((LieSpace.analyticAt_adExp _).comp (f := fun b : Fin 4 × Site n → LieSpace hG ↦ b c)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Site n ↦ LieSpace hG)
      c).analyticAt b₀)).clm_apply analyticAt_const).sub analyticAt_const

omit [NeZero N] in
/-- **The derivative of the covariant derivative at `U = 1`** (Supplement `S-prop:top-level`(c)):
`(DD[b] λ)(μ, x) = ⁅b(μ, x), λ(x + e_μ)⁆`. -/
theorem fderiv_configFamily_covariantDerivative_expField (b : Fin 4 × Site n → LieSpace hG)
    (l : LieSpace.L2 hG (Site n)) :
    fderiv ℝ (configFamily (fun b ↦ (expField hG 1 b).toConfig) (covariantDerivative hG 1)) 0 b l =
      LieSpace.lieL2 hG _ (WithLp.toLp 2 b)
        (LieSpace.funLeftL2 hG (fun c : Fin 4 × Site n ↦ c.2 + unit n c.1) l) := by
  have hF := (analyticAt_configFamily_covariantDerivative_expField hG (n := n) 0).differentiableAt
  ext c : 1
  let Φ : (LieSpace.L2 hG (Site n) →L[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) →L[ℝ] LieSpace hG :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 × Site n ↦ LieSpace hG) c).comp
      (ContinuousLinearMap.apply ℝ _ l)
  have e : Φ ∘ configFamily (fun b ↦ (expField hG 1 b).toConfig) (covariantDerivative hG 1) =
      fun b' ↦ LieSpace.adExp hG (b' c) (l.ofLp (c.2 + unit n c.1)) - l.ofLp c.2 :=
    funext fun b' ↦ ofLp_covariantDerivative_expField hG b' l c
  have h := (Φ.hasFDerivAt.comp (0 : Fin 4 × Site n → LieSpace hG) hF.hasFDerivAt).fderiv
  rw [e] at h
  have h' : HasFDerivAt (fun b' : Fin 4 × Site n → LieSpace hG ↦
      LieSpace.adExp hG (b' c) (l.ofLp (c.2 + unit n c.1)) - l.ofLp c.2)
        (((fderiv ℝ (LieSpace.adExp hG) 0).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 × Site n ↦ LieSpace hG) c)).flip (l.ofLp (c.2 + unit n c.1))) 0 := by
    have ha : HasFDerivAt (LieSpace.adExp hG) (fderiv ℝ (LieSpace.adExp hG) 0)
        ((0 : Fin 4 × Site n → LieSpace hG) c) :=
      (LieSpace.analyticAt_adExp (hG := hG) 0).differentiableAt.hasFDerivAt
    simpa using ((ha.comp (0 : Fin 4 × Site n → LieSpace hG) (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 × Site n ↦ LieSpace hG) c).hasFDerivAt).clm_apply
        (hasFDerivAt_const (l.ofLp (c.2 + unit n c.1)) _)).sub_const (l.ofLp c.2)
  refine (congrArg (fun T ↦ T b) (h.symm.trans h'.fderiv)).trans ?_
  exact LieSpace.fderiv_adExp_zero_apply (b c) _

omit [NeZero N] in
/-- **The derivative of the covariant derivative at `U = 1` is bounded by the supremum of the
field** (Supplement `S-prop:top-level`(c)). -/
theorem norm_fderiv_configFamily_covariantDerivative_expField_le :
    ‖fderiv ℝ (configFamily (fun b ↦ (expField hG (1 : GField G n) b).toConfig)
      (covariantDerivative hG 1)) 0‖ ≤ 4 * √N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun l ↦ ?_
  rw [fderiv_configFamily_covariantDerivative_expField]
  refine (LieSpace.norm_lieL2_le (norm_nonneg b) (fun c ↦ norm_le_pi_norm b c) _).trans ?_
  have hs : ‖LieSpace.funLeftL2 hG (fun c : Fin 4 × Site n ↦ c.2 + unit n c.1) l‖ = 2 * ‖l‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have h (μ : Fin 4) : ∑ x, ‖(LieSpace.funLeftL2 hG (fun c : Fin 4 × Site n ↦ c.2 + unit n c.1)
        l).ofLp (μ, x)‖ ^ 2 = ∑ x, ‖l.ofLp x‖ ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unit n μ)) fun x ↦ ‖l.ofLp x‖ ^ 2
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hs]
  exact le_of_eq (by ring)

omit [NeZero N] in
/-- **The derivative of the covariant derivative along a family of fields** which vanishes at the
base point, read on a lattice of the same size: it is bounded by the derivative of the family. -/
theorem exists_hasFDerivAt_configFamily_covariantDerivative_cast {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n' : ℕ} [NeZero n'] (h : n = n') {X : E → Fin 4 × Site n → LieSpace hG}
    {x₀ : E} (hX : DifferentiableAt ℝ X x₀) (h₀ : X x₀ = 0) :
    ∃ F' : E →L[ℝ] LieSpace.L2 hG (Site n') →L[ℝ] LieSpace.L2 hG (Fin 4 × Site n'),
      HasFDerivAt (configFamily (fun x ↦ (expField hG 1 (X x)).toConfig.cast h)
        (covariantDerivative hG 1)) F' x₀ ∧ ‖F'‖ ≤ 4 * √N * ‖fderiv ℝ X x₀‖ := by
  subst h
  have hF : HasFDerivAt (configFamily (fun b : Fin 4 × Site n → LieSpace hG ↦
      (expField hG 1 b).toConfig) (covariantDerivative hG 1)) (fderiv ℝ (configFamily
        (fun b : Fin 4 × Site n → LieSpace hG ↦ (expField hG 1 b).toConfig)
          (covariantDerivative hG 1)) 0) (X x₀) := by
    rw [h₀]
    exact (analyticAt_configFamily_covariantDerivative_expField hG 0).differentiableAt.hasFDerivAt
  refine ⟨_, hF.comp x₀ hX.hasFDerivAt, (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (norm_fderiv_configFamily_covariantDerivative_expField_le hG)
    (norm_nonneg _)

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

/-- **The derivative of the covariant derivative along the background is bounded** (Supplement
`S-prop:top-level`(c), `S-lem:top-taylor`(i)): in the regime, for every step `n + 1` and on every
torus of the chain, the derivative of `B ↦ D_{U(B)}` at `B = 0`, in the units of the level `n + 1`,
is bounded, from the norm of the supremum to the operator norm, by a constant which depends on `G`
and `L` only. -/
theorem exists_eventually_norm_fderiv_levelUnitGaugeAction_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      DifferentiableAt ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelUnitGaugeAction n m U (n + 1)) 0 ∧
      ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelUnitGaugeAction n m U (n + 1)) 0‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_eventually_norm_fderiv_landauLift_le (G := G) (L := L)
  refine ⟨4 * √N * C, by positivity, ?_⟩
  filter_upwards [h, eventually_analyticAt_landauLift, eventually_landauLift_zero,
    eventually_toConfig_expField_landauLift] with P hP hA h0 hU n m
  obtain ⟨F', hF', hn⟩ := exists_hasFDerivAt_configFamily_covariantDerivative_cast
    G.lieInput_of_compactSpace (P.chainScales n m).size_eq_nn (X := P.landauLift n m)
    (hA n m).differentiableAt (h0 n m)
  have e : (configFamily (P.chainLandauConfig n m) fun U ↦ P.levelUnitGaugeAction n m U (n + 1))
      =ᶠ[𝓝 0] (L : ℝ) ^ (n + 1) • configFamily (fun B ↦ (expField G.lieInput_of_compactSpace 1
        (P.landauLift n m B)).toConfig.cast (P.chainScales n m).size_eq_nn)
          (covariantDerivative G.lieInput_of_compactSpace 1) := by
    filter_upwards [hU n m] with B hB
    refine ContinuousLinearMap.ext fun l ↦ ?_
    change (L : ℝ) ^ (n + 1) • P.chainLevelGaugeAction n m (P.chainLandauConfig n m B) 0 l =
      (L : ℝ) ^ (n + 1) • covariantDerivative G.lieInput_of_compactSpace 1 _ l
    rw [P.chainLevelGaugeAction_zero, ← hB]
  have hd := (hF'.const_smul ((L : ℝ) ^ (n + 1))).congr_of_eventuallyEq e
  refine ⟨hd.differentiableAt, ?_⟩
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (n + 1) := by positivity
  rw [hd.fderiv, norm_smul, Real.norm_of_nonneg hL]
  calc _ ≤ (L : ℝ) ^ (n + 1) * (4 * √N * ‖fderiv ℝ (P.landauLift n m) 0‖) :=
        mul_le_mul_of_nonneg_left hn hL
    _ = 4 * √N * ((L : ℝ) ^ (n + 1) * ‖fderiv ℝ (P.landauLift n m) 0‖) := by ring
    _ ≤ 4 * √N * C := mul_le_mul_of_nonneg_left (hP n m) (by positivity)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
