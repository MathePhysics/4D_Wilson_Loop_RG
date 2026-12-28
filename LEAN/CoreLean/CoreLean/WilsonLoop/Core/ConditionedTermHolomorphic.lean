module

public import CoreLean.WilsonLoop.Core.ComplexGaussianHolomorphic
public import CoreLean.WilsonLoop.Core.ConditionedTermBound

/-!
# The conditioned integral is holomorphic: `lem:activity-term`

The function `f = ∫ 𝖦(X) dμ₀(X)` of Core `def:fluctuation-activities`(iv)
(`ConditioningOperators.condIntegral`) is holomorphic in the parameters on which the conditioning
operators, the mean and the integrand depend (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:activity-term`, "holomorphic in `(s, λ)`", and `lem:data-mean`(iii)).  The form `Q` is complex
linear in `Γ₀`, the source `B` is complex multilinear in `(Γ, T)`, and a mean `ã = μ₀ + iν₀` enters
through `Q ã = ½(⟨·, Γ₀ã⟩ + ⟨ã, Γ₀ ·⟩)`, complex linear in `Γ₀` and in the function
`incl μ₀ + i incl ν₀` with values in `W`, since the pairing is the restriction of a complex bilinear
form (`FibrePairing.form`).  The conditioned term is then a Gaussian integral of a holomorphic
family (`ProbabilityTheory.differentiableOn_complexGaussianTiltedIntegral`), and
`norm_condTerm_le_exp_sourceRate` dominates it locally uniformly.

## Main definitions

* `FibrePairing.IsHolomorphicMean c U a`: a family of means `ã = μ₀ + iν₀` with a
  holomorphic complex extension, locally bounded;
* `IsHolomorphicIntegrand U α Φ`: a holomorphic family of Borel integrands,
  `‖Φ_x(A)‖ ≤ V e^{α‖A‖²/2}` with a locally bounded `V`.

Both have constructors `of_forall_norm_le` from one bound for all the parameters.

## Main statements

* `FibrePairing.differentiableOn_fieldPairing`, `ConditioningOperators.differentiableOn_condForm`,
  `differentiableOn_source`, `differentiableOn_complexDualMap_condForm`: the form, the source and
  the functional of the mean are holomorphic where the operators and the mean are.
* `ConditioningOperators.IsWalkBoundedOn.differentiableOn_condTerm`: `𝖦(X)` is holomorphic.
* `ConditioningOperators.IsWalkBoundedOn.differentiableOn_condIntegral`: **`f` is holomorphic**, on
  an open set of parameters; `differentiableOn_condIntegral_of_retraction`: on a set with a
  holomorphic retraction, such as the polydisc of the lemma.

## Implementation notes

* The bounds of the operators (`IsWalkBoundedOn`) and the exponent `α` are uniform on the set of
  parameters; the bounds of the mean and of the integrand are locally uniform.  The parameters are
  in a complex normed space of any dimension: the space `P` of the parameters of the data of a
  fluctuation integral (`FluctuationData`) is not assumed to be of finite dimension.

## References

* Core, `lem:activity-term`, `lem:data-mean`(iii), `def:fluctuation-activities`(iii),(iv),
  `eq:conditioned-term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {X T F W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {U : Set X}

/-- The pairing of a real field with a holomorphic family of complex fields is holomorphic. -/
theorem FibrePairing.differentiableOn_fieldPairing (A : T → F) {v : X → T → W}
    (hv : DifferentiableOn ℂ v U) : DifferentiableOn ℂ (fun x ↦ c.fieldPairing A (v x)) U := by
  simp only [fieldPairing_apply, pair_apply]
  exact DifferentiableOn.fun_sum fun b _ ↦
    (c.form (c.incl (A b))).differentiable.comp_differentiableOn (differentiableOn_pi.1 hv b)

/-! ### Holomorphic families of means and of integrands -/

section Families

variable {S₀ : Finset T}

/-- **A holomorphic family of means** `ã(x) = μ₀(x) + iν₀(x)` on the fields on `S₀` (Core,
`def:data-mean`: "holomorphic in `λ`", with bounded parts). -/
structure FibrePairing.IsHolomorphicMean (c : FibrePairing F W) (U : Set X)
    (a : X → (S₀ → F) × (S₀ → F)) : Prop where
  /-- The complex extension `incl μ₀ + i incl ν₀` is holomorphic. -/
  differentiableOn :
    DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U
  /-- The parts are locally bounded. -/
  exists_norm_le : ∀ x ∈ U, ∃ d, ∀ᶠ y in 𝓝[U] x,
    ‖WithLp.toLp 2 (a y).1‖ + ‖WithLp.toLp 2 (a y).2‖ ≤ d

/-- **A holomorphic family of integrands of the conditioned integral** on the fields on `S₀` (Core,
`lem:activity-term`, the proof, step D: `‖Φ(A)‖ ≤ W e^{½α'‖A‖²}`, and step E: "holomorphic in
`λ`"). -/
structure IsHolomorphicIntegrand {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (U : Set X) (α : ℝ)
    (Φ : X → (S₀ → F) → E') : Prop where
  /-- The integrand is holomorphic in the parameters at every field. -/
  differentiableOn : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U
  /-- The integrand is a Borel function of the field, up to a null set. -/
  aestronglyMeasurable : ∀ x ∈ U, AEStronglyMeasurable (Φ x) volume
  /-- The integrand has the Gaussian growth `α`, locally uniformly. -/
  exists_norm_le : ∀ x ∈ U, ∃ V, ∀ᶠ y in 𝓝[U] x, ∀ A,
    ‖Φ y A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {a : X → (S₀ → F) × (S₀ → F)} {α : ℝ} {Φ : X → (S₀ → F) → E'}

variable {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℂ X'] {U' : Set X'} {π : X' → X}

omit [Fintype T] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A family of means with a holomorphic complex extension and bounded parts is holomorphic. -/
theorem FibrePairing.IsHolomorphicMean.of_forall_norm_le {d : ℝ}
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (hd : ∀ x ∈ U, ‖WithLp.toLp 2 (a x).1‖ + ‖WithLp.toLp 2 (a x).2‖ ≤ d) :
    c.IsHolomorphicMean U a :=
  ⟨ha, fun _ _ ↦ ⟨d, eventually_nhdsWithin_of_forall hd⟩⟩

omit [Fintype T] in
/-- A family of Borel integrands which is holomorphic at every field and has one bound of the growth
`α` for all the parameters is a holomorphic family of integrands. -/
theorem IsHolomorphicIntegrand.of_forall_norm_le {V : ℝ}
    (hd : ∀ A, DifferentiableOn ℂ (fun x ↦ Φ x A) U)
    (hm : ∀ x ∈ U, AEStronglyMeasurable (Φ x) volume)
    (hV : ∀ x ∈ U, ∀ A, ‖Φ x A‖ ≤ V * Real.exp (α * ‖WithLp.toLp 2 A‖ ^ 2 / 2)) :
    IsHolomorphicIntegrand U α Φ :=
  ⟨hd, hm, fun _ _ ↦ ⟨V, eventually_nhdsWithin_of_forall hV⟩⟩

omit [Fintype T] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A holomorphic family of means along a holomorphic map of the parameters. -/
theorem FibrePairing.IsHolomorphicMean.comp (h : c.IsHolomorphicMean U a)
    (hπ : DifferentiableOn ℂ π U') (hmaps : Set.MapsTo π U' U) :
    c.IsHolomorphicMean U' (a ∘ π) where
  differentiableOn := h.differentiableOn.comp hπ hmaps
  exists_norm_le x hx := (h.exists_norm_le _ (hmaps hx)).imp fun _ hd ↦
    ((hπ.continuousOn x hx).tendsto_nhdsWithin hmaps).eventually hd

omit [Fintype T] in
/-- A holomorphic family of integrands along a holomorphic map of the parameters. -/
theorem IsHolomorphicIntegrand.comp
    (h : IsHolomorphicIntegrand U α Φ) (hπ : DifferentiableOn ℂ π U')
    (hmaps : Set.MapsTo π U' U) : IsHolomorphicIntegrand U' α (Φ ∘ π) where
  differentiableOn A := (h.differentiableOn A).comp hπ hmaps
  aestronglyMeasurable _ hx := h.aestronglyMeasurable _ (hmaps hx)
  exists_norm_le x hx := (h.exists_norm_le _ (hmaps hx)).imp fun _ hV ↦
    ((hπ.continuousOn x hx).tendsto_nhdsWithin hmaps).eventually hV

omit [Fintype T] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- A holomorphic family of means is one on every smaller set of parameters. -/
theorem FibrePairing.IsHolomorphicMean.mono {V : Set X} (h : c.IsHolomorphicMean U a) (hV : V ⊆ U) :
    c.IsHolomorphicMean V a :=
  h.comp (π := id) differentiableOn_id hV

omit [Fintype T] in
/-- A holomorphic family of integrands is one on every smaller set of parameters. -/
theorem IsHolomorphicIntegrand.mono {V : Set X} (h : IsHolomorphicIntegrand U α Φ) (hV : V ⊆ U) :
    IsHolomorphicIntegrand V α Φ :=
  h.comp (π := id) differentiableOn_id hV

end Families

namespace ConditioningOperators

variable {S₀ : Finset T} {O : X → ConditioningOperators T W}

/-- `⟨A, Γ₀ A'⟩` is holomorphic where `Γ₀` is. -/
theorem differentiableOn_gammaForm (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U)
    (A A' : S₀ → F) : DifferentiableOn ℂ (fun x ↦ (O x).gammaForm c S₀ A A') U := by
  simp only [gammaForm_apply]
  exact c.differentiableOn_fieldPairing _ (h.clm_apply (differentiableOn_const _))

/-- `⟨A, Q A'⟩` is holomorphic where `Γ₀` is. -/
theorem differentiableOn_condForm (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U)
    (A A' : S₀ → F) : DifferentiableOn ℂ (fun x ↦ (O x).condForm c S₀ A A') U := by
  simp only [condForm_apply]
  exact ((differentiableOn_gammaForm h A A').add
    (differentiableOn_gammaForm h A' A)).const_smul (2⁻¹ : ℝ)

/-- **The functional of a mean, read in the complex extension of the mean**: with
`ã = incl μ₀ + i incl ν₀`, extended by zero to the bonds,
`Q(A, μ₀) + iQ(A, ν₀) = ½(⟨A, Γ₀ ã⟩ + Σ_b tr ã(b) (Γ₀ A)(b))`. -/
theorem complexDualMap_condForm_apply (O : ConditioningOperators T W)
    (a : (S₀ → F) × (S₀ → F)) (A : S₀ → F) :
    (O.condForm c S₀).complexDualMap a A = (2⁻¹ : ℝ) •
      (c.fieldPairing (extendByZero ℝ F (↑) A) (O.gammaZero
          (extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl a.1 + Complex.I • c.fieldIncl a.2))) +
        ∑ b, c.form (extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl a.1 + Complex.I •
          c.fieldIncl a.2) b) (O.gammaZero (c.fieldIncl (extendByZero ℝ F (↑) A)) b)) := by
  classical
  have hincl : ∀ A : S₀ → F, extendByZero ℂ W ((↑) : S₀ → T) (c.fieldIncl A) =
      c.fieldIncl (extendByZero ℝ F ((↑) : S₀ → T) A) := fun A ↦ by
    ext b
    by_cases hb : b ∈ S₀ <;> simp [hb]
  simp only [complexDualMap_apply, condForm_apply, gammaForm_apply, map_add, map_smul, hincl,
    FibrePairing.fieldPairing_apply, FibrePairing.pair_apply, FibrePairing.fieldIncl_apply,
    Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.real_smul,
    smul_eq_mul]
  ring

/-- **The functional `Q ã` of a mean is holomorphic** where `Γ₀` and the complex extension
`ã = incl μ₀ + i incl ν₀` of the mean are (Core, `def:data-mean`(ii)). -/
theorem differentiableOn_complexDualMap_condForm
    (h : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U) {a : X → (S₀ → F) × (S₀ → F)}
    (ha : DifferentiableOn ℂ (fun x ↦ c.fieldIncl (a x).1 + Complex.I • c.fieldIncl (a x).2) U)
    (A : S₀ → F) :
    DifferentiableOn ℂ (fun x ↦ ((O x).condForm c S₀).complexDualMap (a x) A) U := by
  have hext := (extendByZero ℂ W ((↑) : S₀ → T)).differentiable.comp_differentiableOn ha
  simp only [complexDualMap_condForm_apply]
  have h₁ := c.differentiableOn_fieldPairing (extendByZero ℝ F (↑) A) (h.clm_apply hext)
  have hA := h.clm_apply (differentiableOn_const (c.fieldIncl (extendByZero ℝ F (↑) A)))
  exact (h₁.add (DifferentiableOn.fun_sum fun b _ ↦
    (c.form.differentiable.comp_differentiableOn (differentiableOn_pi.1 hext b)).clm_apply
      (differentiableOn_pi.1 hA b))).const_smul (2⁻¹ : ℝ)

variable [DecidableEq T]

/-- The source `⟨A, v(Y)⟩`, `v(Y) = 1_{S₀} Γ 1_{S₁} T Y`, is holomorphic where `Γ` and `T` are. -/
theorem differentiableOn_source (hΓ : DifferentiableOn ℂ (fun x ↦ (O x).gamma) U)
    (hT : DifferentiableOn ℂ (fun x ↦ (O x).invSqrt) U) (Y : T → F) (A : S₀ → F) :
    DifferentiableOn ℂ (fun x ↦ (O x).source c S₀ Y A) U := by
  simp only [source_apply, sourceVec_apply]
  exact c.differentiableOn_fieldPairing _ <|
    (restrictBonds ℂ W S₀).differentiable.comp_differentiableOn <| hΓ.clm_apply <|
      (restrictBonds ℂ W S₀ᶜ).differentiable.comp_differentiableOn <|
        hT.clm_apply (differentiableOn_const _)

namespace IsWalkBoundedOn

variable {γ η CB α : ℝ} [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Φ : X → (S₀ → F) → E'}
  {a : X → (S₀ → F) × (S₀ → F)}

/-- **The conditioned term `𝖦(X)` is holomorphic** in the parameters (Core, `lem:activity-term`,
the proof): on an open set with the bounds of the operators, for a holomorphic mean and a
holomorphic family of integrands of the growth `α < γ/4`. -/
theorem differentiableOn_condTerm (h : IsWalkBoundedOn c S₀ O U γ η CB) (hU : IsOpen U)
    (hγ : 0 < γ) (hCB : 0 ≤ CB) (hαγ : α < γ / 4) (ha : c.IsHolomorphicMean U a)
    (hΦ : IsHolomorphicIntegrand U α Φ) (Y : T → F) :
    DifferentiableOn ℂ (fun x ↦ (O x).condTerm c S₀ (a x) (Φ x) Y) U := by
  refine differentiableOn_complexGaussianTiltedIntegral volume
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : S₀ ↦ F).symm
    hU (fun A ↦ differentiableOn_condForm h.differentiableOn_gammaZero A A)
    (fun A ↦ (differentiableOn_source h.differentiableOn_gamma h.differentiableOn_invSqrt Y A).add
      (differentiableOn_complexDualMap_condForm h.differentiableOn_gammaZero ha.differentiableOn A))
    hΦ.differentiableOn (fun x _ ↦ (O x).isSymmForm_condForm c S₀) (by positivity : 0 < γ / 4) hαγ
    fun x hx ↦ ?_
  obtain ⟨d, hd⟩ := ha.exists_norm_le x hx
  obtain ⟨V, hV⟩ := hΦ.exists_norm_le x hx
  refine ⟨CB * ‖WithLp.toLp 2 Y‖ + CB * d, V, ?_⟩
  filter_upwards [hd, hV, self_mem_nhdsWithin] with y hy hyV hyU
  exact (h.isWalkBounded y hyU).isGaussianBounded hCB hy (hΦ.aestronglyMeasurable y hyU) hyV Y

/-- **The conditioned integral `f` is holomorphic** in the parameters (Core, `lem:activity-term`
and `lem:data-mean`(iii)): under the hypotheses of `differentiableOn_condTerm`, for numbers with
`IsCondSmall`; the bound of `norm_condTerm_le_exp_sourceRate` dominates the conditioned term
locally uniformly. -/
theorem differentiableOn_condIntegral (h : IsWalkBoundedOn c S₀ O U γ η CB) (hU : IsOpen U)
    (hn : IsCondSmall γ α η CB) (ha : c.IsHolomorphicMean U a)
    (hΦ : IsHolomorphicIntegrand U α Φ) :
    DifferentiableOn ℂ (fun x ↦ (O x).condIntegral c S₀ (a x) (Φ x)) U := by
  simp only [condIntegral_def]
  refine differentiableOn_integral_of_dominated hU (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (.of_forall fun Y ↦ h.differentiableOn_condTerm hU hn.γ_pos hn.CB_nonneg
      (by linarith [hn.γ_pos, hn.α_le]) ha hΦ _)
  · obtain ⟨V, hV⟩ := hΦ.exists_norm_le x hx
    exact ((h.isWalkBounded x hx).isCondIntegrable hn (hΦ.aestronglyMeasurable x hx)
      (hV.self_of_nhdsWithin hx) (a x)).2.1
  · obtain ⟨V, hV⟩ := hΦ.exists_norm_le x hx
    obtain ⟨d, hd⟩ := ha.exists_norm_le x hx
    have hs := (hV.and hd).and self_mem_nhdsWithin
    rw [hU.nhdsWithin_eq hx] at hs
    exact ⟨_, hs, _, (integrable_exp_mul_norm_sq_stdGaussian
      (hn.sourceRate_le.trans_lt (by norm_num))).const_mul _, .of_forall fun Y y hy ↦
        (h.isWalkBounded y hy.2).norm_condTerm_le_exp_sourceRate hn.toIsCondRange hy.1.1 hy.1.2
          (WithLp.ofLp Y)⟩

/-- **The conditioned integral is holomorphic on a retract**: as `differentiableOn_condIntegral`,
for a set `U` which need not be open but whose preimage under a holomorphic retraction `π` onto `U`
is.  The polydisc of `lem:activity-term` is such a set: its parameters `s_Δ` vanish off `σ`, and `π`
is the projection to the other coordinates. -/
theorem differentiableOn_condIntegral_of_retraction (h : IsWalkBoundedOn c S₀ O U γ η CB)
    {π : X → X} (hπ : Differentiable ℂ π) (hU : IsOpen (π ⁻¹' U)) (hπU : ∀ x ∈ U, π x = x)
    (hn : IsCondSmall γ α η CB) (ha : c.IsHolomorphicMean U a)
    (hΦ : IsHolomorphicIntegrand U α Φ) :
    DifferentiableOn ℂ (fun x ↦ (O x).condIntegral c S₀ (a x) (Φ x)) U := by
  have hmaps := Set.mapsTo_preimage π U
  have h' := (h.comp hπ.differentiableOn hmaps).differentiableOn_condIntegral hU hn
    (ha.comp hπ.differentiableOn hmaps) (hΦ.comp hπ.differentiableOn hmaps)
  refine (h'.mono fun x hx ↦ by rwa [Set.mem_preimage, hπU x hx]).congr fun x hx ↦ ?_
  simp only [Function.comp_apply, hπU x hx]

end IsWalkBoundedOn

end ConditioningOperators

end CoreLean.WilsonLoop
