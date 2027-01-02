module

public import CoreLean.WilsonLoop.Proof.RecoverySmallness
public import CoreLean.WilsonLoop.Proof.RecoveryOfGases
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# Recovery of the step factor at the constants of the run

## Main statements

* The `DressedRunConstants.monotone_*` lemmas give monotonicity of the nine projections ordered
  by `DressedRunConstants.AmplitudeLE`. The three `monotoneOn_*` lemmas apply them to families.
* `PreCouplingConstants.exists_stoppingCouplingBound_recovery_log_bounds_of_runConstants`
  chooses one stopping bound for the two principal logarithms in [WL] `eq:recover-step`.
* `PreCouplingConstants.exists_stoppingCouplingBound_isFlatOnGrid` applies it to the line
  gases and the circuit and square data in `LoopFunctional.HasGridRemainders`.

## Implementation notes

The order of `DressedRunConstants` preserves the rates and orders the amplitudes. Its projections
supply the monotonicity required for the class parameters, remainder constants and ordinary root
constant. The constant for the 𝐑-operation is supplied separately.

The projection lemmas belong with `DressedRunConstants.le_def`. We keep them here to avoid
changing the upstream module `DressedLoopRun` and rebuilding its importers.

## References

* [WL] `def:dressed-loop`(v), `app:constants`, `lem:root-bound`, `lem:coefficients`,
  `eq:operation-root` and the paragraphs before `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop

namespace DressedRunConstants

/-! ### Monotone projections of the run constants

At fixed reserve and rates, each amplitude comparison in `le_def` gives a monotone projection
for the uniformity in [WL] `def:dressed-loop`(v) and `app:constants`.
-/

variable {Λ A₁ p₀ : ℝ}

/-- The class parameters are monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_params :
    Monotone (params : DressedRunConstants Λ A₁ p₀ → ClassParameterConstants A₁ p₀) :=
  fun _ _ h ↦ (le_def.1 h).params_le

/-- The remainder constants are monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_remainder :
    Monotone (remainder : DressedRunConstants Λ A₁ p₀ → StepRemainderConstants) :=
  fun _ _ h ↦ (le_def.1 h).remainder_le

/-- The local term constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_Clt : Monotone (Clt : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).Clt_le

/-- The deviation constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_Cχ : Monotone (Cχ : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).Cχ_le

/-- The attachment constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_Catt : Monotone (Catt : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).Catt_le

/-- The marks constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_Cmark : Monotone (Cmark : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).Cmark_le

/-- The ordinary root constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_CS' : Monotone (CS' : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).CS'_le

/-- The 𝐑-cross constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_CRcr : Monotone (CRcr : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).CRcr_le

/-- The supremum constant is monotone ([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotone_Cc : Monotone (Cc : DressedRunConstants Λ A₁ p₀ → ℝ) :=
  fun _ _ h ↦ (le_def.1 h).Cc_le

variable {s : Set ℝ} {c : ℝ → DressedRunConstants Λ A₁ p₀}

/-- The class parameters of a monotone family of run constants are monotone at fixed rates
([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotoneOn_params (hc : MonotoneOn c s) : MonotoneOn (fun z ↦ (c z).params) s :=
  monotone_params.comp_monotoneOn hc

/-- The remainder constants of a monotone family of run constants are monotone at fixed rates
([WL] `def:dressed-loop`(v), `app:constants`). -/
theorem monotoneOn_remainder (hc : MonotoneOn c s) : MonotoneOn (fun z ↦ (c z).remainder) s :=
  monotone_remainder.comp_monotoneOn hc

/-- The root constant `C_{S'}` of [WL] `lem:root-bound` is monotone along a monotone family
of run constants (`app:constants`). -/
theorem monotoneOn_CS' (hc : MonotoneOn c s) : MonotoneOn (fun z ↦ (c z).CS') s :=
  monotone_CS'.comp_monotoneOn hc

end DressedRunConstants

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- The square and circuit bounds before [WL] `eq:recover-step` at a monotone family of run
constants (`def:dressed-loop`(v), `app:constants`), with `U = C_{S'}` of `lem:root-bound`.
The stopping bound is uniform in the choice of `γ` and history. Monotonicity of the constant
`V` for `eq:operation-root` is assumed here (expected from `app:constants`). -/
theorem exists_stoppingCouplingBound_recovery_log_bounds_of_runConstants (hp : 1 / 2 < C.p₀)
    {Λ : ℝ} (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) (hc : MonotoneOn c (Set.Ici 0))
    {p : ℝ} (hp' : 1 < p) (V : ℝ → ℝ) (hV : MonotoneOn V (Set.Ici 0)) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z → ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      ∀ j : ℕ, j + 1 ≤ S.k → S.ref (j + 1) ≤ s z →
        ((C.toParameterConstants γ hγ).squareUnit S.tube S.K (j + 1) : ℝ) *
          (4 * ((c z).CS' * (c z).params.amplitude (S.parameterSystem x).coupling (j + 1) +
            V z * rAmplitude (c z).remainder.cstar p
              ((S.parameterSystem x).coupling (j + 1)))) < Real.pi ∧
        4 * (c z).remainder.CEK * (c z).params.amplitude (S.parameterSystem x).coupling (j + 1) /
            (c z).remainder.cET +
          12 * L * (c z).remainder.CZ *
            (c z).params.amplitude (S.parameterSystem x).coupling (j + 1) / (c z).remainder.cZ +
          12 * (c z).remainder.CER * ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1)) ^ 2 *
            rAmplitude (c z).remainder.cstar p ((S.parameterSystem x).coupling (j + 1)) /
              (c z).remainder.cER < Real.pi / (L + 1) :=
  C.exists_stoppingCouplingBound_recovery_log_bounds hp (fun z ↦ (c z).params)
    (fun z ↦ (c z).remainder) hp' (fun z ↦ (c z).CS') V
    (DressedRunConstants.monotoneOn_params hc) (DressedRunConstants.monotoneOn_remainder hc)
    (DressedRunConstants.monotoneOn_CS' hc) hV (c 0).CS'_nonneg

/-- The grid factorisation in the paragraphs before [WL] `eq:recover-step`, at steps with
`ĝ_{j+1} ≤ γ_♯(c_𝒞)`. The square unit is `L⁴ M R_j` and the remainder scale is `M R_{j+1}`.
As in `LoopFunctional.isFlatOnGrid_of_gases`, we assume control of the line gases (root bounds
expected from `lem:root-bound` and `eq:operation-root`), the flat identities and remainder bounds
(`thm:flat-part`, `prop:r-flat-part`) and the limit on each sufficiently large fixed square
(`prop:torus-consistency`). We assume that the constant `V` in the 𝐑-line bound `V 𝔢̄(g_{j+1})`
is nondecreasing on `[0, ∞)` with `V 0 ≥ 0` (`app:constants`, `eq:operation-root`).

Both root bounds omit the exponential weight. The 𝐑-line bound `V 𝔢̄(g_{j+1})` is also weaker
at the source exponent than the bound `C h_j` of `eq:operation-root` (with step index `j` there).
Indeed `h_j = exp(-3 c_⋆ ℓ_j^{p_⋆}/32)` with `ℓ_j = log ĝ_j⁻²`. In the tube `g_j⁻² ≤ ĝ_j⁻²`,
so where `g_j⁻² ≥ 1` we have `0 ≤ log g_j⁻² ≤ ℓ_j` and hence `h_j ≤ 𝔢̄(g_j)`. Thus `V = C` and
`p = p_⋆` supply the bound. Here any `p > 1` is allowed. -/
theorem exists_stoppingCouplingBound_isFlatOnGrid (hp : 1 / 2 < C.p₀)
    {Λ : ℝ} (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) (hc : MonotoneOn c (Set.Ici 0))
    {p : ℝ} (hp' : 1 < p) (V : ℝ → ℝ) (hV : MonotoneOn V (Set.Ici 0)) (hV₀ : 0 ≤ V 0) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z → ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      ∀ j : ℕ, j + 1 ≤ S.k → S.ref (j + 1) ≤ s z →
      ∀ {per : ℕ}, 0 < per → ∀ {K K' KR KR' : Type*}
        (G : StepReferenceGases (Fin 4 × Bool) K K')
        {R : Option (StepReferenceGases (Fin 4 × Bool) KR KR')} {ε ε' : Fin 4 × Bool → ℕ → ℝ},
        (∀ v, (G.line v).Controlled (ε v) 0
          ((c z).CS' * (c z).params.amplitude (S.parameterSystem x).coupling (j + 1))) →
        (∀ SR ∈ R, ∀ v, (SR.line v).Controlled (ε' v) 0
          (V z * rAmplitude (c z).remainder.cstar p ((S.parameterSystem x).coupling (j + 1)))) →
      ∀ (D E : LoopFunctional) (a : Fin 4 × Bool → ℂ) (ζ : Fin 4 × Bool → Fin 4 × Bool → ℂ),
        a = (StepCoefficients.ofGases G R).stepMass →
        D.HasGridRemainders E L ((C.toParameterConstants γ hγ).squareUnit S.tube S.K (j + 1)) per
          a ζ (c z).remainder ((c z).params.amplitude (S.parameterSystem x).coupling (j + 1))
          ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1))
          (rAmplitude (c z).remainder.cstar p ((S.parameterSystem x).coupling (j + 1))) →
        D.IsFlatOnGrid L
          ((C.toParameterConstants γ hγ).squareUnit S.tube S.K (j + 1)) per a ζ E := by
  obtain ⟨s, hs⟩ :=
    C.exists_stoppingCouplingBound_recovery_log_bounds_of_runConstants hp c hc hp' V hV
  refine ⟨s, ?_⟩
  intro z hz γ hγ S x hx j hj href per hper K K' KR KR' G R ε ε' hG hR D E a ζ ha h
  obtain ⟨hπ₀, hcirc⟩ := hs z hz γ hγ S x hx j hj href
  have hM : 0 < S.cubeSystem.M := pow_pos S.cubeSystem.L_pos _
  have hRad : 0 < S.cubeSystem.R (j + 1) := pow_pos S.cubeSystem.L_pos _
  refine LoopFunctional.isFlatOnGrid_of_gases (le_trans (by norm_num) C.three_le_L)
    ((C.toParameterConstants γ hγ).squareUnit_pos _ _ _) hper G hG hR ?_ ha
    ((c z).params.amplitude_nonneg _ (j + 1))
    (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hRad)) (rAmplitude_nonneg _ _ _) hcirc h
  -- Without the 𝐑-operation the square exponent omits a nonnegative summand.
  refine lt_of_le_of_lt ?_ hπ₀
  gcongr
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hV₀.trans (hV Set.self_mem_Ici hz hz)) (rAmplitude_nonneg _ _ _)

end PreCouplingConstants

end CoreLean.WilsonLoop
