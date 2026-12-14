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
(`exists_norm_polarisation_windowCosetTerm_le`), the form of the source's argument.  The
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
* `ZeroCouplingSetting.exists_norm_polarisation_windowCosetTerm_le`: the second derivative of the
  term is at most a constant times the number of the fibres, the argument of the source (Step 2);
  **sorried**.
* `ZeroCouplingSetting.exists_windowCosetTerm_polarisationForm_le`: **the bound of the term of the
  cosets `ℤp`** of the source (Step 2), from the bound of the second derivative.
* `ZeroCouplingSetting.exists_windowCosetTerm_symbol_le_of_polarisationForm_le`: the bound gives
  the convergence of the symbol to zero.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-sec:symbols`
  ("Cosets").
-/

open Filter Finset Matrix
open scoped Topology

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

/-- **The polarisation of the term of the cosets `ℤp` is at most a constant times the number of
the fibres** (Supplement `S-prop:one-loop-window`, Step 2, the argument of the source): in the
regime, for every step `n + 1` and every momentum `p ≢ 0` modulo `2π`, there is a constant `C`
such that for every torus `𝕋_m` of the chain which admits the step and every label `q` of momentum
`p`, the second derivative at `0` of `windowCosetTerm`, with the supremum norm of the fields, is at
most `C` times the number of the fibres (the order of `p` modulo `2π`, `card_zmultiples_planeWave`).

The source's argument: the quadratic forms of the factors `Z^{(j)}` contain no factor
`(D^T D)⁻¹`, the forms `C^{(j)}(1)⁻¹` are invertible on the whole torus (`S-lem:coercive-step`),
and the Jacobian is a product of local factors; so on the coset `ℤp` the polarisation is a sum
over the fibres of second derivatives of `log det` of blocks of bounded inverse and with bounded
first two derivatives.  The norm of the second derivative is the form in which that argument
bounds it.  Proved: the bounds of the second derivatives of `log det` of a block and of the
logarithm of its Gaussian integral (`Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le`,
`Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le`); the invertibility of the block
of a coercive operator and the bound `c⁻¹` of its inverse
(`Representation.isUnit_blochBlockMapL_of_forall_mul_sq_le_inner`,
`Representation.norm_ringInverse_blochBlockMapL_le`); and the coercivity of `Γ` at
`U_{j+1}(e^{iB})`, `B` near `0`, with a constant uniform in the torus
(`exists_eventually_mul_sum_norm_sq_le_unitRealForm`, from Core `thm:unit-lattice`(i), the
inequality in the proof of `S-lem:coercive-step`; `UnitFormData.mul_norm_sq_le_inner_starGamma`).
Owed: the bounds of the first two derivatives of the families of operators along the chain,
uniform in `m` (`S-lem:top-taylor`), the inverse of the central block, and the dimensions of the
blocks of the coset `ℤp` (a constant times the number of the fibres).

The constant may depend on `p`: the source's argument suggests a constant uniform in `p` as well,
which depends on details of the coercivity which are not checked here. -/
theorem exists_norm_polarisation_windowCosetTerm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      (fun i ↦ (p i : Real.Angle)) ≠ 0 → ∃ C : ℝ,
        ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
            ‖polarisation (P.windowCosetTerm n m q)‖ ≤
              C * addOrderOf (fun i ↦ (p i : Real.Angle)) := by
  -- the estimates of the source's argument, for the proof (owed: the bounds of `S-lem:top-taylor`
  -- along the chain, the central block, the dimensions of the blocks of `ℤp`)
  have _ := @Representation.norm_fderiv_fderiv_log_det_blochBlockMapL_le.{0, 0, 0}
  have _ := @Representation.norm_fderiv_fderiv_log_blochGaussianIntegral_le.{0, 0, 0}
  have _ := @Representation.isUnit_blochBlockMapL_of_forall_mul_sq_le_inner.{0, 0}
  have _ := @Representation.norm_ringInverse_blochBlockMapL_le.{0, 0}
  have _ := @UnitFormData.mul_norm_sq_le_inner_starGamma
  have _ := @exists_eventually_mul_sum_norm_sq_le_unitRealForm
  have _ := @card_zmultiples_planeWave
  sorry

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
theorem exists_windowCosetTerm_polarisationForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      (fun i ↦ (p i : Real.Angle)) ≠ 0 → ∃ C : ℝ,
        ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
            ‖polarisationForm (P.windowCosetTerm n m q) (planeWaveField q c)‖ ≤
              C * addOrderOf (fun i ↦ (p i : Real.Angle)) * nsq c := by
  filter_upwards [exists_norm_polarisation_windowCosetTerm_le (L := L) hsimple] with P hP n p hp
  obtain ⟨C, hC⟩ := hP n p hp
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
