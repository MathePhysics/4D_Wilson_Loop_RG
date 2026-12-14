import CoreLean.WilsonLoop.Core.LevelBlockOperators
import CoreLean.WilsonLoop.Core.WindowIdentity
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockNorm

/-!
# The term of the cosets `ℤp` of the window identity

In the window identity of Supplement `S-prop:one-loop-window` the cosets of the translations
`T_p` of `T^{(k)}` which fix the plane wave of the momentum `p` are the cosets of the subgroup
`ℤψ_q` of the characters, `ψ_q` the plane wave of a label `q` of momentum `p`.  The cosets
`𝒪 ≠ ℤp` carry the functionals of the levels, and the coset `ℤp` itself the term
`Π^{(m)}_{ℤp}` (`ZeroCouplingSetting.windowCosetTerm`), which tends to zero along the chain:
"the block of the cosets `ℤp₀` is regular, its fibres are the points of `ℤp₀` modulo `2π`, whose
number does not depend on `m`, and its polarisation divided by `|T^{(k)}|` is at most a constant
times this number divided by `ℓ_{𝕋_m}^4`" (Step 2).

**The fibres.**  The characters of the coset `ℤψ_q` are the plane waves of the multiples of `q`
(`planeWave_mem_zmultiples_iff`), and their number is the order of `q`, which is the order of the
momentum `p` in the group `(ℝ/2πℤ)^d` of the angles (`addOrderOf_coe_momentum`): it depends on
`p` only, not on the torus (`card_zmultiples_planeWave`).

**The bound.**  At the plane wave `B = c e^{ip·y}` the symbol of the term is `|T^{(k)}|⁻¹` times
its polarisation (`star_dotProduct_planeWaveSymbol_mulVec`), `|T^{(k)}| = K^4` for the side `K` of
the top lattice, which is `ℓ_{𝕋_m}^4` in the units of `T^{(k)}`.  The statement of the source is
`exists_windowCosetTerm_polarisationForm_le`: the polarisation at the plane wave is at most a
constant times the number of fibres times `|c|²`, uniformly in `m`; it follows from the bound of
the second derivative of the term by the number of the fibres
(`exists_norm_polarisation_windowCosetTerm_le`), the form of the source's argument.  That bound
is a sum over the levels (`norm_polarisation_levelBlochLogNormalisation_le`): on each level the
polarisation of `-log det` of the block of the central bonds and of the logarithm of the Gaussian
integral of the block of `Γ` is bounded by the dimension of the block, the inverses at `0` and
the first two derivatives of the operators (`LevelBlockOperators`); it rests on the two sorried
statements there, the derivative bounds of `S-lem:top-taylor` and the dimension of the blocks.  The
convergence of the term to zero, `ZeroCouplingSetting.exists_windowCosetTerm_symbol_le`, follows
as `K → ∞` along the chain
(`ZeroCouplingSetting.exists_windowCosetTerm_symbol_le_of_polarisationForm_le`).

## Main statements

* `coe_intCast_mul_momentum_apply_eq_zero_iff`, `nsmul_coe_momentum_eq_zero_iff`:
  `r p ≡ 0` modulo `2π` iff `r q = 0`, for the momentum `p` of a label `q`.
* `addOrderOf_coe_momentum`: the order of the momentum modulo `2π` is the order of the label.
* `card_zmultiples_planeWave`: the coset `ℤψ_q` has as many characters as the order of the
  momentum of `q` modulo `2π`.
* `sq_norm_planeWaveField_le`: the plane wave of amplitude `c` has supremum norm at most `|c|`.
* `ZeroCouplingSetting.norm_polarisation_levelBlochLogNormalisation_le`: the polarisation of the
  logarithm of the normalisation of one level along a contraction, by the dimensions of the blocks
  and the bounds of the operators of the level.
* `ZeroCouplingSetting.exists_norm_polarisation_windowCosetTerm_le`: the second derivative of the
  term is at most a constant times the number of the fibres, the argument of the source (Step 2),
  from `S-lem:top-taylor`(ii) and the dimension of the blocks
  (`ZeroCouplingSetting.exists_norm_fderiv_levelOperators_le`,
  `ZeroCouplingSetting.exists_finrank_levelBlock_le`, both sorried).
* `ZeroCouplingSetting.exists_windowCosetTerm_polarisationForm_le`: **the bound of the term of the
  cosets `ℤp`** of the source (Step 2), from the bound of the second derivative.
* `ZeroCouplingSetting.exists_windowCosetTerm_symbol_le_of_polarisationForm_le`: the bound gives
  the convergence of the symbol to zero.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-sec:symbols`
  ("Cosets"), `S-lem:top-taylor`, `S-lem:coercive-step`.
-/

open Filter Finset Matrix Representation
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The fibres of the coset `ℤp` -/

section Fibres

variable {d K : ℕ} [NeZero K]

/-- A component of an integer multiple of the momentum of a label is `0` modulo `2π` exactly when
the multiple of the component of the label is `0`. -/
theorem coe_intCast_mul_momentum_apply_eq_zero_iff (r : ℤ) {q : Fin d → ZMod K} {i : Fin d} :
    (((r : ℝ) * momentum q i : ℝ) : Real.Angle) = 0 ↔ (r : ZMod K) * q i = 0 := by
  have h : (r : ℝ) * momentum q i = 2 * Real.pi * ((r * (q i).valMinAbs : ℤ) : ℝ) / K := by
    rw [momentum]
    push_cast
    ring
  rw [h, coe_two_pi_mul_div_eq_zero_iff]
  push_cast [ZMod.coe_valMinAbs]
  exact Iff.rfl

/-- **A multiple of the momentum of a label is `0` modulo `2π` exactly when the multiple of the
label is `0`**: `r p ≡ 0` iff `r q = 0`, for `p = momentum q`. -/
theorem nsmul_coe_momentum_eq_zero_iff (r : ℕ) {q : Fin d → ZMod K} :
    r • (fun i ↦ (momentum q i : Real.Angle)) = 0 ↔ r • q = 0 := by
  simp only [funext_iff, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  rw [← Real.Angle.coe_nsmul, nsmul_eq_mul]
  exact_mod_cast coe_intCast_mul_momentum_apply_eq_zero_iff (r : ℤ)

/-- **The order of the momentum of a label modulo `2π` is the order of the label**: the number of
the points of `ℤp` modulo `2π` is the order of `q` in `(ℤ/K)^d`. -/
theorem addOrderOf_coe_momentum (q : Fin d → ZMod K) :
    addOrderOf (fun i ↦ (momentum q i : Real.Angle)) = addOrderOf q :=
  addOrderOf_eq_addOrderOf_iff.2 fun r ↦ nsmul_coe_momentum_eq_zero_iff r

/-- **The fibres of the coset `ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "its fibres
are the points of `ℤp₀` modulo `2π`, whose number does not depend on `m`"): the subgroup `ℤψ_q` of
the characters of the torus generated by the plane wave of `q` has as many elements as the order
of the momentum `p` of `q` modulo `2π`, a number which depends on `p` only. -/
theorem card_zmultiples_planeWave (q : Fin d → ZMod K) :
    Nat.card (AddSubgroup.zmultiples (planeWave q)) =
      addOrderOf (fun i ↦ (momentum q i : Real.Angle)) := by
  rw [Nat.card_zmultiples, addOrderOf_coe_momentum, ← planeWaveAddEquiv_apply,
    AddEquiv.addOrderOf_eq]

end Fibres

/-- **A plane wave of amplitude `c` has supremum norm at most `|c|`**: its values are
`c_μ e^{ip·y}`, `|e^{ip·y}| = 1`. -/
theorem sq_norm_planeWaveField_le {K : ℕ} [NeZero K] (q : Site K) (c : Fin 4 → ℂ) :
    ‖planeWaveField q c‖ ^ 2 ≤ CoreLean.MomentumMinimal.nsq c := by
  have h : ‖planeWaveField q c‖ ≤ √(CoreLean.MomentumMinimal.nsq c) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b ↦ by
      rw [planeWaveField, norm_mul, AddChar.norm_apply, mul_one, ← abs_norm]
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun μ ↦ ‖c μ‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b.1))
  calc _ ≤ √(CoreLean.MomentumMinimal.nsq c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (CoreLean.MomentumMinimal.nsq_nonneg c)

/-! ### The bound of the term of the cosets `ℤp` -/

open _root_.CoreLean.GaugeGroup CoreLean.MomentumMinimal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **The polarisation of `log Z^{(j)}_𝒪(U(ℓ B))` is bounded by the dimensions of the blocks and
the bounds of the operators of the level** (Supplement `S-prop:one-loop-window`, Step 2, on one
level): for a continuous linear map `ℓ` of the fields of `T^{(n+1)}` of norm at most `1` (the
average over `T_p`, `norm_planeWaveAverage_le`), if the map of the central bonds and the form `Γ`
of the level are analytic at `0`, the first is `L⁻³` and the second `γ`-coercive at `0`, the
second is positive near `0`, and their first two derivatives at `0` are at most `C`, then the
polarisation of `B ↦ log Z^{(j)}_𝒪(U(ℓ B))` is at most
`dim X^𝖼_𝒪 (L³ C + L⁶ C²) + ½ dim X^{𝖻*}_𝒪 (γ⁻¹ C + γ⁻² C²)`
(`Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le_of_coercive`,
`Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le_of_coercive`). -/
theorem norm_polarisation_levelBlochLogNormalisation_le (P : ZeroCouplingSetting G L) {n m : ℕ}
    (j : Fin (n + 1)) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    (ℓ : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) →L[ℝ]
        Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (hℓ : ‖ℓ‖ ≤ 1) {γ C : ℝ} (hγ : 0 < γ)
    (hc : AnalyticAt ℝ (P.levelCentralOperator n m j) 0)
    (hs : AnalyticAt ℝ (P.levelGammaOperator n m j) 0)
    (hc0 : P.levelCentralOperator n m j 0 = ((L : ℝ) ^ 3)⁻¹ • 1)
    (hs0 : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪v, P.levelGammaOperator n m j 0 v⟫)
    (hpos : ∀ᶠ B in 𝓝 0, (P.levelGammaOperator n m j B).toLinearMap.IsPositive)
    (hC : ‖fderiv ℝ (P.levelCentralOperator n m j) 0‖ ≤ C ∧
      ‖polarisation (P.levelCentralOperator n m j)‖ ≤ C ∧
      ‖fderiv ℝ (P.levelGammaOperator n m j) 0‖ ≤ C ∧
      ‖polarisation (P.levelGammaOperator n m j)‖ ≤ C) :
    ‖polarisation fun B ↦
        P.levelBlochLogNormalisation n m j j.is_le φ ψ₀ (P.chainLandauConfig n m (ℓ B)) O‖ ≤
      Module.finrank ℝ ((P.levelCoarseRep n m j j.is_le φ).blochBlock ψ₀ O) *
          ((L : ℝ) ^ 3 * C + ((L : ℝ) ^ 3) ^ 2 * C ^ 2) +
        2⁻¹ * (Module.finrank ℝ ((P.levelStarRep n m j j.is_le φ).blochBlock ψ₀ O) *
          (γ⁻¹ * C + γ⁻¹ ^ 2 * C ^ 2)) := by
  obtain ⟨hc1, hc2, hs1, hs2⟩ := hC
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have := (P.chainScales n m).odd_L.pos
    rw [chainScales_L] at this
    positivity
  -- the families along `ℓ`: of class `C²`, with the bounds of the families
  have hcℓ : ContDiffAt ℝ 2 (P.levelCentralOperator n m j ∘ ℓ) 0 :=
    (hc.comp_of_eq (ℓ.analyticAt 0) (map_zero ℓ)).contDiffAt
  have hsℓ : ContDiffAt ℝ 2 (P.levelGammaOperator n m j ∘ ℓ) 0 :=
    (hs.comp_of_eq (ℓ.analyticAt 0) (map_zero ℓ)).contDiffAt
  have hℓ₂ : ‖ℓ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hℓ
  have hc1' : ‖fderiv ℝ (P.levelCentralOperator n m j ∘ ℓ) 0‖ ≤ C :=
    (norm_fderiv_comp_le hc.differentiableAt ℓ).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hℓ).trans hc1)
  have hs1' : ‖fderiv ℝ (P.levelGammaOperator n m j ∘ ℓ) 0‖ ≤ C :=
    (norm_fderiv_comp_le hs.differentiableAt ℓ).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hℓ).trans hs1)
  have hc2' : ‖fderiv ℝ (fderiv ℝ (P.levelCentralOperator n m j ∘ ℓ)) 0‖ ≤ C :=
    (norm_polarisation_comp_le hc.contDiffAt ℓ).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hℓ₂).trans hc2)
  have hs2' : ‖fderiv ℝ (fderiv ℝ (P.levelGammaOperator n m j ∘ ℓ)) 0‖ ≤ C :=
    (norm_polarisation_comp_le hs.contDiffAt ℓ).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hℓ₂).trans hs2)
  -- the operators at `0`
  have hc' : ∀ v, ((L : ℝ) ^ 3)⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, (P.levelCentralOperator n m j ∘ ℓ) 0 v⟫ :=
    fun v ↦ by
      rw [Function.comp_apply, map_zero, hc0, smul_apply, one_apply_eq_self,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs' : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪v, (P.levelGammaOperator n m j ∘ ℓ) 0 v⟫ := fun v ↦ by
    rw [Function.comp_apply, map_zero]
    exact hs0 v
  have hpos' : ∀ᶠ x in 𝓝 0, (blochBlockMap (P.levelStarRep n m j j.is_le φ)
      (P.levelStarRep n m j j.is_le φ) ψ₀
        ((P.levelGammaOperator n m j ∘ ℓ) x : _ →ₗ[ℝ] _) O).IsPositive :=
    ((ℓ.continuous.tendsto' 0 0 (map_zero ℓ)).eventually hpos).mono fun _ hx ↦
      isPositive_blochBlockMap hx O
  have hu := isUnit_blochBlockMapL_of_forall_mul_sq_le_inner
    (ρ := P.levelCoarseRep n m j j.is_le φ) (ψ₀ := ψ₀) (j := O) (inv_pos.2 hL) hc'
  have hu' := isUnit_blochBlockMapL_of_forall_mul_sq_le_inner
    (ρ := P.levelStarRep n m j j.is_le φ) (ψ₀ := ψ₀) (j := O) hγ hs'
  -- `log Z^{(j)}_𝒪 = -log det (L q)_𝒪 + log ∫ e^{-⟨B̃, Γ_𝒪 B̃⟩/2}`
  have e := polarisation_add (contDiffAt_log_det_blochBlockMap
    (ρ := P.levelCoarseRep n m j j.is_le φ) (ψ₀ := ψ₀) (j := O) hcℓ hu).neg
    (contDiffAt_log_blochGaussianIntegral (ρ := P.levelStarRep n m j j.is_le φ) (ψ₀ := ψ₀)
      (j := O) hsℓ hpos' hu')
  rw [polarisation_neg] at e
  refine (congrArg (‖·‖) ((congrArg polarisation (funext fun B ↦ ?_)).trans e)).trans_le
    ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · exact P.levelBlochLogNormalisation_chainLandauConfig n m j φ ψ₀ (ℓ B) O
  · rw [norm_neg]
    have h := norm_fderiv_fderiv_log_det_blochBlockMapL_le_of_coercive
      (ρ := P.levelCoarseRep n m j j.is_le φ) (ψ₀ := ψ₀) (j := O) hcℓ (inv_pos.2 hL) hc' hc1' hc2'
    rwa [inv_inv] at h
  · exact norm_fderiv_fderiv_log_blochGaussianIntegral_le_of_coercive
      (ρ := P.levelStarRep n m j j.is_le φ) hsℓ hpos' hγ hs' hs1' hs2'

/-- **The polarisation of the term of the cosets `ℤp` is at most a constant times the number of
the fibres** (Supplement `S-prop:one-loop-window`, Step 2, the argument of the source): in the
regime, for every step `n + 1` and every momentum `p`, there is a constant `C` such that for every
torus `𝕋_m` of the chain which admits the step and every label `q` of momentum `p`, the second
derivative at `0` of `windowCosetTerm`, with the supremum norm of the fields, is at most `C` times
the number of the fibres (the order of `p` modulo `2π`, `card_zmultiples_planeWave`).  The source
takes `p ≢ 0` modulo `2π`; the argument does not use it.

The source's argument: the quadratic forms of the factors `Z^{(j)}` contain no factor
`(D^T D)⁻¹`, the forms `C^{(j)}(1)⁻¹` are invertible on the whole torus (`S-lem:coercive-step`),
and the Jacobian is a product of local factors; so on the coset `ℤp` the polarisation is a sum
over the levels of second derivatives of `log det` of blocks of bounded inverse and with bounded
first two derivatives (`norm_polarisation_levelBlochLogNormalisation_le`): the map of the central
bonds is `L⁻³` at `0` (`eventually_levelCentralOperator_zero`), the form `Γ` is coercive at `0`
with a constant uniform in the torus (`exists_mul_sq_le_inner_levelGammaOperator_zero`), the
derivatives of both are bounded uniformly in the torus (`exists_norm_fderiv_levelOperators_le`,
`S-lem:top-taylor`(ii), sorried), and the blocks have dimension at most a constant times the
number of the fibres (`exists_finrank_levelBlock_le`, sorried).  The norm of the second
derivative, in the supremum norm of the fields, is the form in which that argument bounds it: the
derivatives of the operators are bounded in this norm by the source's proof of
`S-lem:top-taylor`(ii), which uses only the supremum norm of the field.

The constant may depend on `p`: the source's argument suggests a constant uniform in `p` as well,
which depends on details of the coercivity which are not checked here. -/
theorem exists_norm_polarisation_windowCosetTerm_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ, ∃ C : ℝ,
      ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
          ‖polarisation (P.windowCosetTerm n m q)‖ ≤
            C * addOrderOf (fun i ↦ (p i : Real.Angle)) := by
  obtain ⟨γ₀, hγ₀, hcoer⟩ := exists_mul_sq_le_inner_levelGammaOperator_zero (G := G) (L := L)
  filter_upwards [hcoer, exists_norm_fderiv_levelOperators_le, eventually_levelCentralOperator_zero,
    eventually_analyticAt_levelCentralOperator, eventually_analyticAt_levelGammaOperator,
    eventually_isPositive_levelGammaOperator,
    eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig]
    with P hγ hC₁ hc0 hc hs hpos han n p
  obtain ⟨C₁, hC₁⟩ := hC₁ n
  obtain ⟨C₃, hC₃⟩ := P.exists_finrank_levelBlock_le n
  refine ⟨(n + 1) * (C₃ * ((L : ℝ) ^ 3 * C₁ + ((L : ℝ) ^ 3) ^ 2 * C₁ ^ 2 +
    (γ₀⁻¹ * C₁ + γ₀⁻¹ ^ 2 * C₁ ^ 2))), fun m hm q hq ↦ ?_⟩
  have hN : (Nat.card (AddSubgroup.zmultiples (planeWave q)) : ℝ) =
      addOrderOf (fun i ↦ (p i : Real.Angle)) := by
    rw [card_zmultiples_planeWave, hq]
  have hO : (planeWave q).blochPair 0 ∈ univ.image (planeWave q).blochPair :=
    mem_image_of_mem _ (mem_univ 0)
  -- the bound on each level
  have hj : ∀ j : Fin (n + 1), ‖polarisation fun B ↦ P.levelBlochLogNormalisation n m j j.is_le
      (P.levelTranslationHom n m j) (planeWave q)
        (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))
        ((planeWave q).blochPair 0)‖ ≤
      C₃ * ((L : ℝ) ^ 3 * C₁ + ((L : ℝ) ^ 3) ^ 2 * C₁ ^ 2 + (γ₀⁻¹ * C₁ + γ₀⁻¹ ^ 2 * C₁ ^ 2)) *
        addOrderOf (fun i ↦ (p i : Real.Angle)) := fun j ↦ by
    obtain ⟨hc3, hs3⟩ := hC₃ m hm j q
    rw [hN] at hc3 hs3
    have hC : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ m hm j).1
    have hKc : 0 ≤ (L : ℝ) ^ 3 * C₁ + ((L : ℝ) ^ 3) ^ 2 * C₁ ^ 2 := by positivity
    have hKs : 0 ≤ γ₀⁻¹ * C₁ + γ₀⁻¹ ^ 2 * C₁ ^ 2 := by positivity
    refine (P.norm_polarisation_levelBlochLogNormalisation_le j _ _ _ _
      (norm_planeWaveAverage_le q) hγ₀ (hc n m hm j) (hs n m hm j) (hc0 n m hm j) (hγ n m hm j)
      (hpos n m hm j) (hC₁ m hm j)).trans ?_
    have hds : (0 : ℝ) ≤ Module.finrank ℝ ((P.levelStarRep n m j j.is_le
      (P.levelTranslationHom n m j)).blochBlock (planeWave q) ((planeWave q).blochPair 0)) :=
      Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hc3 hKc, mul_le_mul_of_nonneg_right hs3 hKs,
      mul_nonneg hds hKs]
  calc ‖polarisation (P.windowCosetTerm n m q)‖
      = ‖∑ j : Fin (n + 1), polarisation fun B ↦ P.levelBlochLogNormalisation n m j j.is_le
          (P.levelTranslationHom n m j) (planeWave q)
          (P.chainLandauConfig n m (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q B))
            ((planeWave q).blochPair 0)‖ := by
        rw [← polarisation_sum _ fun (j : Fin (n + 1)) _ ↦
          (han n m hm _ (j : ℕ) j.is_le _ _ _ hO).contDiffAt]
        rfl
    _ ≤ ∑ _j : Fin (n + 1), C₃ * ((L : ℝ) ^ 3 * C₁ + ((L : ℝ) ^ 3) ^ 2 * C₁ ^ 2 +
          (γ₀⁻¹ * C₁ + γ₀⁻¹ ^ 2 * C₁ ^ 2)) * addOrderOf (fun i ↦ (p i : Real.Angle)) :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ hj j)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The bound of the term of the cosets `ℤp`** (Supplement `S-prop:one-loop-window`, Step 2:
"the block of the cosets `ℤp₀` is regular, its fibres are the points of `ℤp₀` modulo `2π`, whose
number does not depend on `m`, and its polarisation divided by `|T^{(k)}|` is at most a constant
times this number divided by `ℓ_{𝕋_m}^4`"): in the regime, for every step `n + 1` and every
momentum `p ≢ 0` modulo `2π`, there is a constant `C` such that for every torus `𝕋_m` of the
chain which admits the step, every label `q` of momentum `p` and every `c`, the polarisation of
`windowCosetTerm` at the plane wave `B = c e^{ip·y}` is at most `C` times the number of the fibres
(the order of `p` modulo `2π`, `card_zmultiples_planeWave`) times `|c|²`.  Divided by
`|T^{(k)}| = K^4`, `K` the side of the top lattice, which is `ℓ_{𝕋_m}` in the units of `T^{(k)}`,
it is the bound of the source.  The form is at most `4 ‖D²F(0)‖ ‖V‖²`
(`norm_polarisationForm_le`), `‖V‖² ≤ |c|²` for the plane wave (`sq_norm_planeWaveField_le`),
and the second derivative is bounded by `exists_norm_polarisation_windowCosetTerm_le`.

The constant may depend on `p`; the uniformity in `m` is what the convergence of the term to zero
needs (`exists_windowCosetTerm_symbol_le_of_polarisationForm_le`). -/
theorem exists_windowCosetTerm_polarisationForm_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      (fun i ↦ (p i : Real.Angle)) ≠ 0 → ∃ C : ℝ,
        ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
            ‖polarisationForm (P.windowCosetTerm n m q) (planeWaveField q c)‖ ≤
              C * addOrderOf (fun i ↦ (p i : Real.Angle)) * nsq c := by
  filter_upwards [exists_norm_polarisation_windowCosetTerm_le (L := L)] with P hP n p hp
  obtain ⟨C, hC⟩ := hP n p
  refine ⟨4 * C, fun m hm q hq c ↦ ?_⟩
  have hC' := hC m hm q hq
  calc _ ≤ 4 * ‖polarisation (P.windowCosetTerm n m q)‖ * ‖planeWaveField q c‖ ^ 2 :=
        norm_polarisationForm_le _ _
    _ ≤ 4 * (C * addOrderOf (fun i ↦ (p i : Real.Angle))) * nsq c :=
        mul_le_mul (by gcongr) (sq_norm_planeWaveField_le q c) (sq_nonneg _)
          (by linarith [(norm_nonneg _).trans hC'])
    _ = _ := by ring

/-- **The bound of the term of the cosets `ℤp` gives its convergence to zero** (Supplement
`S-prop:one-loop-window`, Step 2): if the polarisation at the plane wave is at most `C N_p |c|²`
uniformly in `m` (`exists_windowCosetTerm_polarisationForm_le`, `N_p` the number of the fibres),
then the symbol is at most `ε(m) |c|²` with `ε(m) = C N_p / K_m^4 → 0`, `K_m` the side of the top
lattice of `𝕋_m`, which grows along the chain (`tendsto_chainScales_cellNum`). -/
theorem exists_windowCosetTerm_symbol_le_of_polarisationForm_le (P : ZeroCouplingSetting G L)
    {n : ℕ} {p : Fin 4 → ℝ} {C : ℝ}
    (hC : ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
        ‖polarisationForm (P.windowCosetTerm n m q) (planeWaveField q c)‖ ≤
          C * addOrderOf (fun i ↦ (p i : Real.Angle)) * nsq c) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
          ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCosetTerm n m q) q *ᵥ c)‖ ≤ ε m * nsq c := by
  set K : ℕ → ℕ := fun m ↦ (P.chainScales n m).cellNum (n + 1)
  refine ⟨fun m ↦ C * addOrderOf (fun i ↦ (p i : Real.Angle)) / (K m : ℝ) ^ 4, ?_,
    fun m hm q hq c ↦ ?_⟩
  · have hK : Tendsto (fun m ↦ (K m : ℝ) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.comp (P.tendsto_chainScales_cellNum n (n + 1)))
    exact hK.const_div_atTop _
  · have hK0 : (K m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have hK : (0 : ℝ) < (K m : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 4
    rw [star_dotProduct_planeWaveSymbol_mulVec, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      inv_mul_le_iff₀ hK]
    calc _ ≤ C * addOrderOf (fun i ↦ (p i : Real.Angle)) * nsq c := hC m hm q hq c
      _ = _ := by field_simp

end ZeroCouplingSetting

end CoreLean.WilsonLoop
