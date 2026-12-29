module

public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.StencilSymbol
public import CoreLean.WilsonLoop.Core.SymbolsAtOne

/-!
# The families of the bare functional through the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Steps 1–2, `S-eq:one-determinant` and
`S-eq:feynman-functional`: on each coset `𝒪 ≠ ℤp` of the momentum `p` of the bare torus
`(ℤ/K)^4`, the functional of the level `0` is, near `U = 1`,
`-½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 + ½ log det(1 + S_D 𝒲)_𝒪 + log det Γ̃_𝒪`
(`Core/BareFeynmanGaugeIntegrand.lean`).  This file sets up the families `b ↦ A(e^{ib})` of the
bare torus (`bareFamily`) of these operators of the cosets, and the symbols of their propagators
on the labels of the tori (`IsTorusSymbolOf`): `s(p')⁻¹` for the Feynman gauge and the ghost,
from the symbols `s(p')` of `𝐇(1) + ∂ ∂^T` and `∂^T ∂`
(`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`,
`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`, `Core/SymbolsAtOne.lean`),
and `1` for the factor, which is `1` at `b = 0` (`cosetFeynmanGaugeFactor_one`).  The symbols of
their vertices are in `Core/BareFeynmanGaugeVertices.lean`.

## Main definitions

* `bareFeynmanGaugeFamily hG q`, `bareFeynmanGaugeFactorFamily hG q`,
  `bareSchurHessianFamily hG q`: the families of the Feynman gauge operator `𝐇 + D Dᵀ + Q₀` of
  the cosets, of the factor `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`, and of the Schur Hessian `𝐇̃_S`.

## Main statements

* `bareFeynmanGaugeFactorFamily_zero`, `bareFeynmanGaugeFactorFamily_eq`: the factor family is `1`
  at `b = 0`, and it is `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1`.
* `analyticAt_bareSchurHessianFamily`: the Schur Hessian family is analytic at `b = 0`.
* `isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`: the propagator of a
  lattice Laplacian regularised on the coset `ℤψ_q` has the symbol `s(p')⁻¹`.
* `isTorusSymbolOf_bareFeynmanGaugePropagator`, `isTorusSymbolOf_bareGhostPropagator`,
  `isTorusSymbolOf_bareFeynmanGaugeFactorPropagator`: the symbols of the propagators, `s(p')⁻¹`
  for the Feynman gauge and the ghost, `1` for the factor.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–2), `S-eq:one-determinant`,
  `S-eq:feynman-functional`, `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Finset Function Representation CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-! ### The families -/

/-- **The Feynman gauge family of the bare functional at `q`**: `b ↦ 𝐇 + D Dᵀ + Q₀` at `e^{ib}`,
the family of the Feynman gauge operator of the cosets of the plane wave of `q`
(`cosetFeynmanGaugeOperator`). -/
abbrev bareFeynmanGaugeFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2B →L[ℝ] L2B :=
  bareFamily hG (cosetFeynmanGaugeOperator hG (AddMonoidHom.id _) (planeWave q))

/-- **The factor family of the bare functional at `q`**: `b ↦ 1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` at `e^{ib}`,
the family of the factor of the Feynman gauge determinant on the `0`-forms
(`cosetFeynmanGaugeFactor`) of the cosets of the plane wave of `q`. -/
abbrev bareFeynmanGaugeFactorFamily (q : Site K) :
    (Fin 4 × Site K → LieSpace hG) → L2S →L[ℝ] L2S :=
  bareFamily hG (cosetFeynmanGaugeFactor hG (AddMonoidHom.id _) (planeWave q))

/-- The factor family of the bare functional is `1` at `b = 0` (`cosetFeynmanGaugeFactor_one`). -/
theorem bareFeynmanGaugeFactorFamily_zero (q : Site K) :
    bareFeynmanGaugeFactorFamily hG q 0 = 1 := by
  rw [bareFeynmanGaugeFactorFamily, bareFamily_zero, cosetFeynmanGaugeFactor_one]
  rfl

/-- **The Schur Hessian family of the bare functional at `q`**: `b ↦ 𝐇̃_S(e^{ib})`, the family of
the Schur Hessian of the cosets `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇` of the plane wave of `q`
(`cosetSchurHessian`). -/
abbrev bareSchurHessianFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2B →L[ℝ] L2B :=
  bareFamily hG (cosetSchurHessian hG (AddMonoidHom.id _) (planeWave q))

/-- The Schur Hessian family is analytic at `b = 0` (`analyticAt_cosetSchurHessian_apply`). -/
theorem analyticAt_bareSchurHessianFamily (q : Site K) :
    AnalyticAt ℝ (bareSchurHessianFamily hG q) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 fun f ↦ analyticAt_cosetSchurHessian_apply hG _ _
    (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0) (by simp; rfl) f

/-- **The factor family is `b ↦ Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D + 1`** at `e^{ib}`, the composite of the
inverses of the ghost family, the families of the covariant derivative and of its adjoint, and the
Schur Hessian family (`cosetFeynmanGaugeFactor`; `Module.End.toContinuousLinearMap` is an algebra
equivalence, so it maps `Ring.inverse` to `Ring.inverse`). -/
theorem bareFeynmanGaugeFactorFamily_eq (q : Site K) :
    bareFeynmanGaugeFactorFamily hG q = fun b ↦
      (Ring.inverse (bareGhostFamily hG q b)).comp ((Ring.inverse (bareGhostFamily hG q b)).comp
        ((bareAdjointCovariantDerivativeFamily hG b).comp
          ((bareSchurHessianFamily hG q b).comp (bareCovariantDerivativeFamily hG b)))) + 1 := by
  funext b
  have hR : ((Ring.inverse (bareGhostFamily hG q b) : L2S →L[ℝ] L2S) : L2S →ₗ[ℝ] L2S) =
      Ring.inverse (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q)
        (expField hG 1 b).toConfig) :=
    ContinuousLinearMap.coe_ringInverse _
  refine ContinuousLinearMap.coe_injective ?_
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp, hR, add_comm]
  rfl

attribute [local instance] AddAction.prodSnd

/-! ### The propagators -/

section Laplacian

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))] [IsModuleTopology ℂ (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {k : α → ℕ} [∀ a, NeZero (k a)]
  {Y V : α → Type*} [∀ a, AddAction (Site (k a)) (Y a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module ℝ (V a)]

omit [NeZero N] in
/-- **The propagator of a lattice Laplacian regularised on the coset of `ℤψ_q`** (Supplement
`S-eq:feynman-functional`: "the propagator is `s(ℓ)⁻¹`"): on a family of tori along a filter, if
the complex extensions of `T_a` have the fibre symbol `s(p) · 1`, `s(p) = Σ_μ |e^{ip_μ} - 1|²`
(`Del0`), then the fibres off `ℤψ_q` of the complex extension of `(T_a + P_a(q))⁻¹` have the
symbol `s(p')⁻¹ · 1` (`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`): `s` is
periodic and positive off `2πℤ⁴` (`Del0_ofLp_add_of_mem_cubicLattice`, `Del0_ofLp_pos`). -/
theorem isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0
    (c : ∀ a, AddAction.FundamentalChart (Site (k a)) D (Y a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (k a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')}
    (hρσ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (k a)) (Y a)))
    {T : ∀ a, Module.End ℝ (V a)}
    (hT : ∀ (a : α) (q : Site (k a)), (ρ a).IsIntertwiningMap (ρ a)
      (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (hU : ∀ (a : α) (q : Site (k a)),
      IsUnit (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (hs : HasFibreSymbol l c c (fun a ↦ (e a).extend (T a)) fun p ↦ (Del0 p.ofLp : ℂ) • 1) :
    IsTorusSymbolAlong l k {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q')
      ((e a).extend
        (Ring.inverse (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 := by
  have hne {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) : (Del0 p.ofLp : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Del0_ofLp_pos hp).ne'
  refine isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj c hρσ hT hU hs
    (fun p hp ↦ by rw [smul_mul_smul_comm, inv_mul_cancel₀ (hne hp), one_smul, mul_one])
    (fun ℓ hℓ p ↦ by rw [Del0_ofLp_add_of_mem_cubicLattice p hℓ]) ?_
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_Del0.comp (PiLp.continuous_ofLp 2 _))
  exact (hc.continuousOn.inv₀ fun p hp ↦ hne hp).smul continuousOn_const

end Laplacian

/-- **The propagator of the Feynman gauge is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`: "the propagator is `s(ℓ)⁻¹`"; `S-sec:symbols`, "Symbols"): on the
labels of the tori, the fibre at `ψ_{q'}`, `q' ∉ ℤq`, of the complex extension of the inverse of
`𝐇(1) + D D^T + Q₀` is `s(p')⁻¹ · 1`, with `s(p') = Σ_μ |e^{ip'_μ} - 1|²` (`Del0`): the
projection `Q₀` onto the coset `ℤψ_q` vanishes on the fibres off `ℤψ_q`, and `𝐇(1) + ∂ ∂^T` has
the symbol `s(p') · 1`
(`hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one`,
`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`). -/
theorem isTorusSymbolOf_bareFeynmanGaugePropagator
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
        ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) (planeWave q')
        ((RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFeynmanGaugeFamily hG q 0) :
              LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Fin 4 × Site K) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0 _
    (fun (K : ℕ+) ↦ isComplexification_bondTranslationRep_id hG (K := K))
    (T := fun K ↦ levelHessian hG (1 : Config N K) + covariantDerivative hG 1 (1 : Config N K) ∘ₗ
      (covariantDerivative hG 1 (1 : Config N K)).adjoint)
    (fun _ q ↦ (isTranslationCovariant_cosetFeynmanGaugeOperator hG _
      (planeWave q)).isIntertwiningMap_apply_one)
    (fun _ q ↦ isUnit_cosetFeynmanGaugeOperator_one hG _ (planeWave q))
    (hasFibreSymbol_extend_levelHessian_add_covariantDerivative_comp_adjoint_one hG atTop)).congr
    (fun _ _ _ ↦ by rw [coe_ringInverse_bareFamily_zero]; rfl) fun _ _ ↦ rfl

omit [NeZero N] in
/-- **The propagator of the ghost is the lattice Laplacian** (Supplement
`S-eq:feynman-functional`; `S-sec:symbols`, "Symbols"): on the labels of the tori, the fibre at
`ψ_{q'}`, `q' ∉ ℤq`, of the complex extension of the inverse of `D(1)ᵀ D(1) + P₀` is
`s(p')⁻¹ · 1`: the projection `P₀` onto the coset `ℤψ_q` vanishes on the fibres off `ℤψ_q`, and
`∂^T ∂` has the symbol `s(p') · 1` (`hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one`;
`isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0`). -/
theorem isTorusSymbolOf_bareGhostPropagator
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareGhostFamily hG q 0) : LieSpace.L2 hG (Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Site K) →ₗ[ℝ] LieSpace.L2 hG (Site K))))
      fun p' _ ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1 :=
  (isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj_of_Del0 _
    (fun (K : ℕ+) ↦ isComplexification_siteTranslationRep_id hG (K := K))
    (T := fun K ↦ (covariantDerivative hG 1 (1 : Config N K)).adjoint ∘ₗ
      covariantDerivative hG 1 (1 : Config N K))
    (fun _ q ↦ (isTranslationCovariant_cosetGhostOperator hG _
      (planeWave q)).isIntertwiningMap_apply_one)
    (fun _ q ↦ isUnit_cosetGhostOperator_one hG _ (planeWave q))
    (by simpa using hasFibreSymbol_extend_adjoint_comp_covariantDerivative_one hG 1 atTop)).congr
    (fun _ _ _ ↦ by rw [coe_ringInverse_bareFamily_zero]; rfl) fun _ _ ↦ rfl

/-- **The propagator of the factor on the `0`-forms is `1`** (Supplement
`S-prop:bare-polarisation`, Step 2: the factor `1 + S_D 𝒲` is `1` at `U = 1`, since `𝒲₀ = 0`):
the inverse of the factor family at `b = 0` is `1` (`bareFeynmanGaugeFactorFamily_zero`), whose
fibres are `1`. -/
theorem isTorusSymbolOf_bareFeynmanGaugeFactorPropagator
    [TopologicalSpace (Module.End ℂ (Unit → G.lieCSubmodule hG))] :
    IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (AddAction.FundamentalChart.self (Site K))
        (AddAction.FundamentalChart.self (Site K)) (planeWave q')
        ((RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2).extend
          ((Ring.inverse (bareFeynmanGaugeFactorFamily hG q 0) : LieSpace.L2 hG (Site K) →L[ℝ] _) :
            LieSpace.L2 hG (Site K) →ₗ[ℝ] LieSpace.L2 hG (Site K))))
      fun _ _ ↦ 1 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun K q q' _ ↦ by
    simp only [bareFeynmanGaugeFactorFamily_zero, Ring.inverse_one,
      ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, RealForm.extend_id, blochFibre_id]

end CoreLean.WilsonLoop
