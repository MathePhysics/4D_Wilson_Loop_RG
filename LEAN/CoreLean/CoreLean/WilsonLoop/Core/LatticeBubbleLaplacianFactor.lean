module

public import CoreLean.WilsonLoop.Core.OneLoopAffinePart

/-!
# Lattice bubbles whose numerator carries a factor `s(ℓ) - s(ℓ + ξ)`

Supplement `S-lem:infrared` (last assertion), `S-eq:chart-change` and `S-lem:angular-coefficient`,
step "Expansion": a lattice bubble `∫ N(ℓ, ξ) / (s(ℓ) s(ℓ + ξ))` whose numerator is
`N(ℓ, ξ) = (s(ℓ) - s(ℓ + ξ)) g(ℓ, ξ)` has one propagator cancelled in each of its two terms:

`(s(ℓ) - s(ℓ + ξ)) / (s(ℓ) s(ℓ + ξ)) = 1 / s(ℓ + ξ) - 1 / s(ℓ)`,

and for `g` periodic in `ℓ` modulo `2π ℤ⁴` the substitution `ℓ ↦ ℓ - ξ` on the Brillouin zone
moves the propagator of the first term to `ℓ`.  So the bubble is the difference of the two
integrals with one propagator `∫ g(ℓ - ξ, ξ) / s(ℓ)` and `∫ g(ℓ, ξ) / s(ℓ)`
(`latticeBubble_laplacianDiff_smul`), and has an affine part at `0` when `g` is of class `C²`
(`admitsAffinePart_latticeBubble_laplacianDiff_smul`, from `hasAffinePart_latticeTadpole`).
This is how the change of chart `S-eq:chart-change` enters the bubble of the Feynman gauge
functional: its term of first order carries the factor `s(ℓ) - s(ℓ + ξ)` ("a term with one
propagator", which carries no logarithm).

## Main statements

* `latticeBubble_add`: a lattice bubble is additive in its numerator, for integrable integrands.
* `setIntegral_cube_inv_Del0_add_smul`: `∫ g(ℓ) / s(ℓ + ξ) = ∫ g(ℓ - ξ) / s(ℓ)` over the
  Brillouin zone, for `g` periodic.
* `latticeBubbleIntegrand_laplacianDiff_smul_eq`: the integrand is
  `g / s(ℓ + ξ) - g / s(ℓ)` off the lattice points.
* `integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul`: it is integrable on the
  Brillouin zone, for every `ξ`.
* `latticeBubble_laplacianDiff_smul`: the bubble is a difference of two integrals with one
  propagator.
* `admitsAffinePart_latticeBubble_laplacianDiff_smul`: it has an affine part at `0`.

## References

* Supplement `S-lem:infrared` (last assertion), `S-eq:chart-change`, `S-lem:angular-coefficient`
  (step "Expansion").
-/

@[expose] public section

open Filter Asymptotics MeasureTheory EuclideanSpace CoreLean.MomentumSymbols
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A lattice bubble is additive in its numerator** where the two integrands are integrable on
the Brillouin zone: `I_{N + M}(ξ) = I_N(ξ) + I_M(ξ)`. -/
theorem latticeBubble_add {N M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}
    {ξ : EuclideanSpace ℝ (Fin 4)}
    (hN : IntegrableOn (latticeBubbleIntegrand N · ξ) (EuclideanSpace.cube (Fin 4) π))
    (hM : IntegrableOn (latticeBubbleIntegrand M · ξ) (EuclideanSpace.cube (Fin 4) π)) :
    latticeBubble (fun ℓ ξ ↦ N ℓ ξ + M ℓ ξ) ξ = latticeBubble N ξ + latticeBubble M ξ := by
  rw [latticeBubble_eq, latticeBubble_eq, latticeBubble_eq, ← smul_add, ← integral_add hN hM]
  simp only [latticeBubbleIntegrand, smul_add]

/-- **The periodic shift of a propagator** (Supplement, proof of `S-lem:infrared`): for `g`
periodic modulo `2π ℤ⁴`, `∫ g(ℓ) / s(ℓ + ξ) = ∫ g(ℓ - ξ) / s(ℓ)` over the Brillouin zone, `s`
being periodic (`Del0_ofLp_add_of_mem_cubicLattice`, `setIntegral_cube_comp_add`). -/
theorem setIntegral_cube_inv_Del0_add_smul {g : EuclideanSpace ℝ (Fin 4) → V}
    (hg : ∀ ℓ, ∀ γ ∈ cubicLattice (Fin 4) π, g (ℓ + γ) = g ℓ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 (ℓ + ξ).ofLp)⁻¹ • g ℓ =
      ∫ ℓ in EuclideanSpace.cube (Fin 4) π, (Del0 ℓ.ofLp)⁻¹ • g (ℓ - ξ) := by
  have h := setIntegral_cube_comp_add Real.pi_pos
    (f := fun ℓ ↦ (Del0 ℓ.ofLp)⁻¹ • g (ℓ - ξ)) (fun γ hγ ℓ ↦ ?_) ξ
  · simpa only [add_sub_cancel_right] using h
  · rw [add_comm γ ℓ, Del0_ofLp_add_of_mem_cubicLattice ℓ hγ, add_sub_right_comm, hg _ γ hγ]

variable {g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V}

/-- **The factor `s(ℓ) - s(ℓ + ξ)` cancels one propagator in each term**: off the points where
`s(ℓ) s(ℓ + ξ) = 0`, the integrand of the bubble of `(s(ℓ) - s(ℓ + ξ)) g(ℓ, ξ)` is
`g(ℓ, ξ) / s(ℓ + ξ) - g(ℓ, ξ) / s(ℓ)`. -/
theorem latticeBubbleIntegrand_laplacianDiff_smul_eq {ℓ ξ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : Del0 ℓ.ofLp ≠ 0) (hℓξ : Del0 (ℓ + ξ).ofLp ≠ 0) :
    latticeBubbleIntegrand (fun ℓ ξ ↦ (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • g ℓ ξ) ℓ ξ =
      (Del0 (ℓ + ξ).ofLp)⁻¹ • g ℓ ξ - (Del0 ℓ.ofLp)⁻¹ • g ℓ ξ := by
  rw [latticeBubbleIntegrand, smul_smul, ← sub_smul]
  congr 1
  field_simp

/-- Off the lattice points of `ℓ` and of `ℓ + ξ`, for almost every `ℓ` of the Brillouin zone,
`s(ℓ) ≠ 0` and `s(ℓ + ξ) ≠ 0`. -/
private theorem ae_restrict_cube_Del0_ne_zero (ξ : EuclideanSpace ℝ (Fin 4)) :
    ∀ᵐ ℓ ∂volume.restrict (EuclideanSpace.cube (Fin 4) π),
      Del0 ℓ.ofLp ≠ 0 ∧ Del0 (ℓ + ξ).ofLp ≠ 0 := by
  filter_upwards [ae_restrict_cube_momentumDist_add_pos (0 : EuclideanSpace ℝ (Fin 4)),
    ae_restrict_cube_momentumDist_add_pos ξ] with ℓ h₀ hξ
  rw [add_zero] at h₀
  exact ⟨(Del0_ofLp_pos h₀).ne', (Del0_ofLp_pos hξ).ne'⟩

variable (hg : Continuous (Function.uncurry g))
  (hper : ∀ ℓ ξ, ∀ γ ∈ cubicLattice (Fin 4) π, g (ℓ + γ) ξ = g ℓ ξ)
include hg hper

/-- The two integrands with one propagator, `g(ℓ, ξ) / s(ℓ + ξ)` and `g(ℓ, ξ) / s(ℓ)`, are
integrable on the Brillouin zone. -/
private theorem integrableOn_cube_inv_Del0_smul_pair (ξ : EuclideanSpace ℝ (Fin 4)) :
    IntegrableOn (fun ℓ ↦ (Del0 (ℓ + ξ).ofLp)⁻¹ • g ℓ ξ) (EuclideanSpace.cube (Fin 4) π) ∧
      IntegrableOn (fun ℓ ↦ (Del0 ℓ.ofLp)⁻¹ • g ℓ ξ) (EuclideanSpace.cube (Fin 4) π) := by
  have hc (η : EuclideanSpace ℝ (Fin 4)) : Continuous fun ℓ ↦ g (ℓ - η) ξ :=
    hg.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  refine ⟨?_, by simpa using integrableOn_cube_inv_Del0_smul (hc 0)⟩
  have h := (integrableOn_cube_comp_add_iff Real.pi_pos
    (f := fun ℓ ↦ (Del0 ℓ.ofLp)⁻¹ • g (ℓ - ξ) ξ) (fun γ hγ ℓ ↦ ?_) ξ).2
    (integrableOn_cube_inv_Del0_smul (hc ξ))
  · simpa only [add_sub_cancel_right] using h
  · rw [add_comm γ ℓ, Del0_ofLp_add_of_mem_cubicLattice ℓ hγ, add_sub_right_comm, hper _ ξ γ hγ]

/-- **The integrand of the bubble of `(s(ℓ) - s(ℓ + ξ)) g(ℓ, ξ)` is integrable on the Brillouin
zone** for every `ξ`: it is `g / s(ℓ + ξ) - g / s(ℓ)` almost everywhere
(`latticeBubbleIntegrand_laplacianDiff_smul_eq`), and `s⁻¹` is integrable
(`integrableOn_cube_inv_Del0`). -/
theorem integrableOn_cube_latticeBubbleIntegrand_laplacianDiff_smul
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    IntegrableOn (fun ℓ ↦
      latticeBubbleIntegrand (fun ℓ ξ ↦ (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • g ℓ ξ) ℓ ξ)
      (EuclideanSpace.cube (Fin 4) π) := by
  obtain ⟨h₁, h₂⟩ := integrableOn_cube_inv_Del0_smul_pair hg hper ξ
  refine (h₁.sub h₂).congr ?_
  filter_upwards [ae_restrict_cube_Del0_ne_zero ξ] with ℓ hℓ
  exact (latticeBubbleIntegrand_laplacianDiff_smul_eq hℓ.1 hℓ.2).symm

/-- **A bubble whose numerator carries the factor `s(ℓ) - s(ℓ + ξ)` is a difference of two
integrals with one propagator** (Supplement `S-eq:chart-change`, `S-lem:infrared`): for `g`
continuous and periodic in `ℓ` modulo `2π ℤ⁴`,
`I_{(s(ℓ) - s(ℓ + ξ)) g}(ξ) = ∫ g(ℓ - ξ, ξ) / s(ℓ) - ∫ g(ℓ, ξ) / s(ℓ)`
(`latticeTadpole`), by `(s(ℓ) - s(ℓ + ξ)) / (s(ℓ) s(ℓ + ξ)) = 1/s(ℓ + ξ) - 1/s(ℓ)` and the
periodic shift `ℓ ↦ ℓ - ξ` (`setIntegral_cube_inv_Del0_add_smul`). -/
theorem latticeBubble_laplacianDiff_smul (ξ : EuclideanSpace ℝ (Fin 4)) :
    latticeBubble (fun ℓ ξ ↦ (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • g ℓ ξ) ξ =
      latticeTadpole (fun ℓ ξ ↦ g (ℓ - ξ) ξ) ξ - latticeTadpole g ξ := by
  obtain ⟨h₁, h₂⟩ := integrableOn_cube_inv_Del0_smul_pair hg hper ξ
  rw [latticeBubble_eq, latticeTadpole, latticeTadpole, infiniteVolumeIntegral,
    infiniteVolumeIntegral, ← smul_sub, Fintype.card_fin]
  congr 1
  rw [integral_congr_ae ?_, integral_sub h₁ h₂,
    setIntegral_cube_inv_Del0_add_smul (fun ℓ γ hγ ↦ hper ℓ ξ γ hγ)]
  · rfl
  · filter_upwards [ae_restrict_cube_Del0_ne_zero ξ] with ℓ hℓ
    exact latticeBubbleIntegrand_laplacianDiff_smul_eq hℓ.1 hℓ.2

omit hg hper in
/-- **A bubble whose numerator carries the factor `s(ℓ) - s(ℓ + ξ)` has an affine part at `0`**
(Supplement `S-lem:infrared`, last assertion: "the terms with one propagator … are `C^∞` in `ξ`
and carry no logarithm"): for `g` of class `C²` and periodic in `ℓ` modulo `2π ℤ⁴`, the bubble is
a difference of two integrals with one propagator and `C²` numerators
(`latticeBubble_laplacianDiff_smul`), each with an affine part (`hasAffinePart_latticeTadpole`). -/
theorem admitsAffinePart_latticeBubble_laplacianDiff_smul [CompleteSpace V]
    (hper : ∀ ℓ ξ, ∀ γ ∈ cubicLattice (Fin 4) π, g (ℓ + γ) ξ = g ℓ ξ)
    (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    AdmitsAffinePart ℝ
      (latticeBubble fun ℓ ξ ↦ (Del0 ℓ.ofLp - Del0 (ℓ + ξ).ofLp) • g ℓ ξ) 0 (𝓝 0) := by
  have hshift : ContDiff ℝ 2 (Function.uncurry fun ℓ ξ ↦ g (ℓ - ξ) ξ) :=
    hg.comp ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd)
  refine ((hasAffinePart_latticeTadpole hshift).admitsAffinePart.sub
    (hasAffinePart_latticeTadpole hg).admitsAffinePart).congr' (.of_forall fun ξ ↦ ?_)
  exact (latticeBubble_laplacianDiff_smul hg.continuous hper ξ).symm

end CoreLean.WilsonLoop
