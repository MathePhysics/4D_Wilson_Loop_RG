module

public import CoreLean.AverageHoloLogRel
public import CoreLean.SFAnalyticG

@[expose] public section

/-!
# The covariant differences and the Hessian are continuous in the configuration

Upstream's operators of a configuration `U` of the torus (the covariant differences
`D_{U,μ}`, `D^*_{U,μ}` and `D_U` on the `1`-forms, the covariant Laplacian, and the Hessian
`Δ(U) = D^*_U D_U + Δ'(U)` of the Wilson action, Core `def:differences`, `def:hessian`) are
continuous in `U`: they are built from the values `U(b)`, their inverses and the holonomies of
the plaquettes by finitely many sums and products.  Upstream proves analyticity of the Hessian
along analytic families of links (`SFAnalytic.hessOp_analyticAt_of_links`); this file gives the
continuity in the configuration itself, along any continuous family `U : X → Config N n`, in the
form used by `fun_prop`.

## Main statements

* `Continuous.Ad`, `CoreLean.continuous_reW`, `CoreLean.continuous_imW`,
  `CoreLean.continuous_ntr`: the adjoint action, the real and imaginary parts of a unit and the
  normalised trace are continuous.
* `CoreLean.continuous_Dfw_apply`, `CoreLean.continuous_Dbw_apply`, `CoreLean.continuous_Dfw`,
  `CoreLean.continuous_Lap`, `CoreLean.continuous_D1`: the differences and the Laplacian.
* `CoreLean.continuous_hessBil`: the bilinear form `β(A, B)` of `Δ'(U)`.
* `CoreLean.continuous_hessOp`: **the Hessian `Δ(U)A` is continuous in `U`.**

## References

* Core `def:differences`, `def:hessian`.
-/

noncomputable section

/-- **The adjoint action `Ad_W X = WXW⁻¹` is continuous** in the invertible matrix and the
matrix. -/
@[fun_prop]
theorem Continuous.Ad {X : Type*} [TopologicalSpace X] {N : ℕ}
    {W : X → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : X → Matrix (Fin N) (Fin N) ℂ} (hW : Continuous W)
    (hA : Continuous A) : Continuous fun x ↦ CoreLean.Ad (W x) (A x) :=
  ((Units.continuous_val.comp hW).mul hA).mul (Units.continuous_coe_inv.comp hW)

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {X : Type*} [TopologicalSpace X]

/-- **The real part `reW W = (W + W⁻¹)/2` of a unit is continuous** in the unit. -/
@[fun_prop]
theorem continuous_reW {W : X → GLN} (hW : Continuous W) : Continuous fun p ↦ reW (W p) :=
  ((Units.continuous_val.comp hW).add (Units.continuous_coe_inv.comp hW)).const_smul (1 / 2 : ℂ)

/-- **The imaginary part `imW W = (W - W⁻¹)/2i` of a unit is continuous** in the unit. -/
@[fun_prop]
theorem continuous_imW {W : X → GLN} (hW : Continuous W) : Continuous fun p ↦ imW (W p) :=
  ((Units.continuous_val.comp hW).sub (Units.continuous_coe_inv.comp hW)).const_smul
    (1 / (2 * Complex.I) : ℂ)

/-- **The normalised trace is continuous.** -/
@[fun_prop]
theorem continuous_ntr : Continuous (ntr : Mat → ℂ) := by
  have h : (ntr : Mat → ℂ) = ntrL := funext fun X ↦ (ntrL_apply X).symm
  rw [h]
  exact ntrL.continuous

variable (a : ℂ)

/-- **The forward difference `(D_{U,μ}λ)(x)` is continuous in the configuration and the
`0`-form.** -/
@[fun_prop]
theorem continuous_Dfw_apply {U : X → Config N n} (hU : Continuous U) {f : X → Form0 N n}
    (hf : Continuous f) (μ : Fin 4) (x : Site n) :
    Continuous fun p ↦ Dfw a (U p) μ (f p) x := by
  have h := (continuous_apply_apply μ x).comp hU
  unfold Dfw
  fun_prop

/-- **The forward difference `(D_{U,μ}λ)(x)` is continuous in the configuration.** -/
theorem continuous_Dfw (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Continuous fun U : Config N n ↦ Dfw a U μ l x :=
  continuous_Dfw_apply a continuous_id continuous_const μ x

/-- **The backward difference `(D^*_{U,μ}λ)(x)` is continuous in the configuration and the
`0`-form.** -/
@[fun_prop]
theorem continuous_Dbw_apply {U : X → Config N n} (hU : Continuous U)
    {f : X → Form0 N n} (hf : Continuous f) (μ : Fin 4) (x : Site n) :
    Continuous fun p ↦ Dbw a (U p) μ (f p) x := by
  have h := (RetainedUnit.continuous_val ⟨x, μ, false⟩).comp hU
  unfold Dbw
  fun_prop

/-- **The covariant Laplacian `(Δ_Uλ)(x)` is continuous in the configuration.** -/
theorem continuous_Lap (l : Form0 N n) (x : Site n) :
    Continuous fun U : Config N n ↦ Lap a U l x :=
  continuous_finsetSum _ fun μ _ ↦ continuous_Dbw_apply a continuous_id
    (continuous_pi fun y ↦ continuous_Dfw a μ l y) μ x

/-- **The covariant derivative `D_U A` of a `1`-form is continuous in the configuration.** -/
@[fun_prop]
theorem continuous_D1 {U : X → Config N n} (hU : Continuous U) (A : Form1 N n) :
    Continuous fun p ↦ D1 a (U p) A :=
  continuous_pi fun μ ↦ continuous_pi fun ν ↦ continuous_pi fun x ↦
    (continuous_Dfw_apply a hU continuous_const μ x).sub
      (continuous_Dfw_apply a hU continuous_const ν x)

variable [NeZero n]

/-- **The bilinear form `β(A, B)` of `Δ'(U)` is continuous in the configuration** (Core
`def:hessian`, `eq:hessian-form`): its terms are polynomials in the curvatures `D_U A`, `D_U B`,
the transported exponents of the plaquettes, and the real and imaginary parts of the
holonomies of the plaquettes. -/
@[fun_prop]
theorem continuous_hessBil {U : X → Config N n} (hU : Continuous U) (A B : Form1 N n) :
    Continuous fun p ↦ hessBil a A B (U p) := by
  unfold hessBil
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · have hpl : Continuous fun p ↦ plaq (U p) μ ν x := (RetainedUnit.continuous_hol _).comp hU
    have hpe : ∀ (C : Form1 N n) k, Continuous fun p ↦ pexp C (U p) μ ν x k := fun C k ↦ by
      fin_cases k <;> simp only [pexp] <;> fun_prop
    have hc : Continuous fun p ↦ commPBil (pexp A (U p) μ ν x) (pexp B (U p) μ ν x) := by
      simp only [commPBil, plaqPairs, brk, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      fun_prop
    unfold hessTermBil
    fun_prop
  · exact continuous_const

/-- **The Hessian `Δ(U)A` is continuous in the configuration** (Core `def:hessian`):
`Δ(U) = D^*_U D_U + Δ'(U)`, and `Δ'(U)A` is a fixed combination of the values `β(A, δ_b e_k)`
(`SFAnalytic.hessOp'_basis`), which are continuous in `U` (`continuous_hessBil`). -/
theorem continuous_hessOp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {U : X → Config N n}
    (hU : Continuous U) (A : Form1 N n) : Continuous fun p ↦ hessOp a hG (U p) A := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  simp only [hessOp, Pi.add_apply, SFAnalytic.hessOp'_basis hG a _ A μ x]
  refine Continuous.add ?_ (by fun_prop)
  refine continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs <;> fun_prop

end CoreLean
