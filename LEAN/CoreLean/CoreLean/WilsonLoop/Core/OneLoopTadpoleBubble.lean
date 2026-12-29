module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeBounds
public import CoreLean.WilsonLoop.Core.LatticeBubble

/-!
# The one-loop integrand with a scalar propagator: a tadpole and a lattice bubble

Supplement `S-lem:angular-coefficient`, step "Expansion", `S-eq:bubble` and `S-lem:infrared`
(last assertion): with the propagator `s(p')⁻¹ · 1` of the lattice Laplacian, the one-loop
integrand `oneLoopSymbol` of a family with vertex symbols `s₁`, `s₁'`, `s₂` is the sum of a term
with one propagator, the tadpole `T(p', p) / s(p')`, and of a lattice bubble
`N(p', p) / (s(p') s(p' + p))` (`oneLoopSymbol_inv_Del0_smul_one`), with the fibre traces of the
vertices as numerators:

* `T(p', p)_{μν} = (dim E)⁻¹ Σ_a tr s₂(p', p)_{μνa}` (`oneLoopTadpoleNumerator`), the trace
  `Tr(G V²)` of the step "Expansion";
* `N(p', p)_{μν} = (dim E)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})`
  (`oneLoopBubbleNumerator`), the numerator of `Tr(G V¹ G V¹)` of `S-eq:bubble`.

For continuous vertex symbols both terms are integrands of `S-lem:infinite-volume` of degree `2`,
and the integral of the one-loop integrand is the integral with one propagator minus the lattice
bubble (`S-eq:bubble-integral`) of the fibre traces
(`VertexSymbols.IsContinuous.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one`).

## Main definitions

* `oneLoopTadpoleNumerator s₂`, `oneLoopBubbleNumerator s₁ s₁'`: the fibre traces of the vertices.
* `latticeTadpoleIntegrand T`, `latticeTadpole T`: the integral `∫ T(ℓ, ξ) / s(ℓ) d⁴ℓ/(2π)⁴` with
  one propagator of `S-lem:infrared`, the twin of `latticeBubble`.

## Main statements

* `oneLoopSymbol_smul_one`, `oneLoopSymbol_inv_Del0_smul_one`: the one-loop integrand with a
  scalar propagator is a tadpole minus a bubble.
* `oneLoopSymbol_one`: with the propagator `1`, the one-loop integrand is `T - N`.
* `oneLoopSymbol_add_s₂`, `oneLoopTadpoleNumerator_eq_oneLoopSymbol`: the one-loop integrand is
  additive in the vertex of second order, and the tadpole is the integrand of that vertex alone.
* `continuousOn_oneLoopTadpoleNumerator`, `continuousOn_oneLoopBubbleNumerator`: the fibre traces
  are continuous where the vertices are.
* `isInfiniteVolumeIntegrand_latticeTadpoleIntegrand`,
  `isInfiniteVolumeIntegrand_latticeBubbleIntegrand`: with continuous numerators, the integrands
  with one and two propagators have singularities of degree `2`.
* `VertexSymbols.IsContinuous.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one`,
  `VertexSymbols.IsContinuous.infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one`: for
  continuous vertex symbols, the one-loop integrand is an integrand of `S-lem:infinite-volume` of
  degree `2`, and its integral is `latticeTadpole T - latticeBubble N`.
* `infiniteVolumeIntegral_add`, `infiniteVolumeIntegral_sub`, `infiniteVolumeIntegral_smul`: the
  integral of `S-lem:infinite-volume` is linear on the integrable integrands.
* `weaklyContDiff_uncurry_oneLoopTadpoleNumerator`: the tadpole numerator of `C^n` vertices of
  second order is `C^n`.
* `contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols`,
  `contDiff_oneLoopTadpoleNumerator_bareGhostSymbols`: the numerators of the tadpoles of the
  Feynman gauge and ghost families are smooth (`S-lem:naive-continuum`; the integrands of the
  integrals with one propagator of `S-lem:infrared`, last assertion).

## References

* Supplement `S-lem:angular-coefficient` (step "Expansion"), `S-eq:bubble`,
  `S-eq:bubble-integral`, `S-lem:infrared`, `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Module CoreLean.MomentumSymbols
open scoped Real Topology LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Linearity of the integral -/

section Linear

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} {p : EuclideanSpace ℝ ι}

/-- The integral of `S-lem:infinite-volume` is additive on the integrands integrable on the
Brillouin zone. -/
theorem infiniteVolumeIntegral_add (hM : IntegrableOn (M · p) (EuclideanSpace.cube ι π))
    (hM' : IntegrableOn (M' · p) (EuclideanSpace.cube ι π)) :
    infiniteVolumeIntegral (M + M') p =
      infiniteVolumeIntegral M p + infiniteVolumeIntegral M' p := by
  simp only [infiniteVolumeIntegral, Pi.add_apply, integral_add hM hM', smul_add]

/-- The integral of `S-lem:infinite-volume` commutes with differences of integrands integrable
on the Brillouin zone. -/
theorem infiniteVolumeIntegral_sub (hM : IntegrableOn (M · p) (EuclideanSpace.cube ι π))
    (hM' : IntegrableOn (M' · p) (EuclideanSpace.cube ι π)) :
    infiniteVolumeIntegral (M - M') p =
      infiniteVolumeIntegral M p - infiniteVolumeIntegral M' p := by
  simp only [infiniteVolumeIntegral, Pi.sub_apply, integral_sub hM hM', smul_sub]

/-- The integral of `S-lem:infinite-volume` commutes with scalar multiples. -/
theorem infiniteVolumeIntegral_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E)
    (p : EuclideanSpace ℝ ι) :
    infiniteVolumeIntegral (c • M) p = c • infiniteVolumeIntegral M p := by
  simp only [infiniteVolumeIntegral, Pi.smul_apply, integral_smul]
  exact smul_comm _ _ _

end Linear

/-! ### The tadpole and the bubble of the one-loop integrand -/

section Formula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [Add P] [AddCommGroup W] [Module ℂ W]

/-- **The numerator of the tadpole of the one-loop integrand** (Supplement
`S-lem:angular-coefficient`, step "Expansion": the term `Tr(G V²)` with one propagator): the fibre
trace `T(p', p)_{μν} = (dim E)⁻¹ Σ_a tr s₂(p', p)_{μνa}` of the vertex of second order, `a`
running over the orthonormal basis of `E`. -/
def oneLoopTadpoleNumerator (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ *
    ∑ a, LinearMap.trace ℂ W (s₂ p' p μ ν (stdOrthonormalBasis ℝ E a))

/-- **The numerator of the bubble of the one-loop integrand** (Supplement `S-eq:bubble`: the
numerator of `Tr(G V¹ G V¹)`, the fibre trace of the two vertices of first order): the matrix
`N(p', p)_{μν} = (dim E)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})`, `a` running over the
orthonormal basis of `E`. -/
def oneLoopBubbleNumerator (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ * ∑ a, LinearMap.trace ℂ W
    (s₁' (p' + p) p μ (stdOrthonormalBasis ℝ E a) * s₁ p' p ν (stdOrthonormalBasis ℝ E a))

/-- **The one-loop integrand with a scalar propagator is a tadpole minus a bubble** (Supplement
`S-lem:angular-coefficient`, step "Expansion": `Tr G V² - ½ Tr(G V¹ G V¹)`, here with the factor
of the polarisation): with the propagator `c(p') · 1`,
`oneLoopSymbol = c(p') T(p', p) - c(p') c(p' + p) N(p', p)`. -/
theorem oneLoopSymbol_smul_one (c : P → ℂ) (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W)
    (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    oneLoopSymbol (fun p' ↦ c p' • 1) s₁ s₁' s₂ p' p =
      c p' • oneLoopTadpoleNumerator s₂ p' p -
        (c p' * c (p' + p)) • oneLoopBubbleNumerator s₁ s₁' p' p := by
  ext μ ν
  simp only [oneLoopSymbol, oneLoopTadpoleNumerator, oneLoopBubbleNumerator, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, map_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- **The one-loop integrand is additive in the vertex of second order** (Supplement
`S-lem:angular-coefficient`, step "Expansion": the term `Tr(G V²)` is linear in `V²`): the added
vertex contributes its term with one propagator, the integrand of the vertex alone. -/
theorem oneLoopSymbol_add_s₂ (s₀ : P → Module.End ℂ W)
    (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W)
    (s₂ t₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    oneLoopSymbol s₀ s₁ s₁' (s₂ + t₂) p' p =
      oneLoopSymbol s₀ s₁ s₁' s₂ p' p + oneLoopSymbol s₀ 0 0 t₂ p' p := by
  ext μ ν
  simp only [oneLoopSymbol, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Pi.zero_apply,
    mul_add, map_add, mul_zero, zero_mul, map_zero, sub_zero]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  ring

/-- **The one-loop integrand with the propagator `1` is the tadpole minus the bubble**
(`oneLoopSymbol_smul_one` at `c = 1`). -/
theorem oneLoopSymbol_one (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W)
    (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    oneLoopSymbol (fun _ ↦ 1) s₁ s₁' s₂ p' p =
      oneLoopTadpoleNumerator s₂ p' p - oneLoopBubbleNumerator s₁ s₁' p' p := by
  simpa using oneLoopSymbol_smul_one (fun _ ↦ (1 : ℂ)) s₁ s₁' s₂ p' p

/-- `oneLoopSymbol_add_s₂` for vertices between the cells `D → V'`, with the sum taken in the
linear maps between the cells (the instances of `VertexSymbols`), so that it rewrites the vertex
symbols without the kernel comparing two instance paths of `D → V'`. -/
theorem oneLoopSymbol_add_s₂_cells {D V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (s₀ : P → Module.End ℂ (D → V')) (s₁ s₁' : P → P → Fin 4 → E → (D → V') →ₗ[ℂ] (D → V'))
    (s₂ t₂ : P → P → Fin 4 → Fin 4 → E → (D → V') →ₗ[ℂ] (D → V')) (p' p : P) :
    oneLoopSymbol s₀ s₁ s₁' (s₂ + t₂) p' p =
      oneLoopSymbol s₀ s₁ s₁' s₂ p' p + oneLoopSymbol s₀ 0 0 t₂ p' p :=
  oneLoopSymbol_add_s₂ s₀ s₁ s₁' s₂ t₂ p' p

/-- **The tadpole is the one-loop integrand of the vertex of second order alone**, with the
propagator `1` and no vertices of first order. -/
theorem oneLoopTadpoleNumerator_eq_oneLoopSymbol
    (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) :
    oneLoopTadpoleNumerator s₂ p' p = oneLoopSymbol (fun _ ↦ 1) 0 0 s₂ p' p := by
  ext μ ν
  simp [oneLoopSymbol, oneLoopTadpoleNumerator]

end Formula

/-! ### The integrals with one and two propagators -/

section Integrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The integrand with one propagator** (Supplement `S-lem:infrared`, last assertion):
`T(ℓ, ξ) / s(ℓ)`, with the symbol `s(ℓ) = Σ_μ 4 sin²(ℓ_μ/2)` of the lattice Laplacian (`Del0`);
the twin of `latticeBubbleIntegrand`. -/
def latticeTadpoleIntegrand (T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (ℓ ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  (Del0 ℓ.ofLp)⁻¹ • T ℓ ξ

/-- **The integral with one propagator** (Supplement `S-lem:infrared`, last assertion):
`∫_{[-π, π]^4} T(ℓ, ξ) / s(ℓ) d⁴ℓ/(2π)⁴`, the twin of `latticeBubble`. -/
def latticeTadpole (T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V)
    (ξ : EuclideanSpace ℝ (Fin 4)) : V :=
  infiniteVolumeIntegral (latticeTadpoleIntegrand T) ξ

/-- `‖T / s‖ ≤ (π² / 4) d(ℓ)⁻² ‖T‖`. -/
private theorem norm_latticeTadpoleIntegrand_le
    (T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V) (ℓ ξ : EuclideanSpace ℝ (Fin 4)) :
    ‖latticeTadpoleIntegrand T ℓ ξ‖ ≤ π ^ 2 / 4 * momentumDist ℓ ^ (-2 : ℝ) * ‖T ℓ ξ‖ := by
  rw [latticeTadpoleIntegrand, norm_smul, norm_inv, Real.norm_of_nonneg (Del0_nonneg _),
    Real.rpow_neg (momentumDist_nonneg _), Real.rpow_two]
  exact mul_le_mul_of_nonneg_right (inv_Del0_ofLp_le ℓ) (norm_nonneg _)

/-- **The integrand with one propagator and a continuous numerator has a singularity of degree
`2`** at `ℓ ≡ 0`: an integrand of `S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand.of_pair_rpow`
with the degrees `2` and `0`). -/
theorem isInfiniteVolumeIntegrand_latticeTadpoleIntegrand
    {T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V} (hT : Continuous (uncurry T)) :
    IsInfiniteVolumeIntegrand {0, 1} 2 (latticeTadpoleIntegrand T) := by
  refine .of_pair_rpow le_rfl zero_le_two (fun x hx ↦ ?_) fun L hL hL₀ ↦ ?_
  · have h : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (Del0 x.1.ofLp)⁻¹) x :=
      ((continuous_Del0.comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).continuousAt).inv₀
        (Del0_ofLp_pos hx.1).ne'
    exact (h.smul hT.continuousAt).continuousWithinAt
  · obtain ⟨C, hC⟩ := (EuclideanSpace.isCompact_cube.prod hL).exists_bound_of_continuousOn
      hT.continuousOn
    refine ⟨π ^ 2 / 4 * C, fun p hp q hq _ _ ↦ ?_⟩
    refine (norm_latticeTadpoleIntegrand_le T q p).trans ?_
    rw [neg_zero, Real.rpow_zero, mul_one, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC (q, p) ⟨hq, hp⟩)
      (by positivity)) (Real.rpow_nonneg (momentumDist_nonneg _) _)

/-- **The lattice bubble with a continuous numerator has singularities of degree `2`** at `ℓ ≡ 0`
and `ℓ ≡ -ξ`: an integrand of `S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand.of_pair_rpow`
with the degrees `2` and `2`). -/
theorem isInfiniteVolumeIntegrand_latticeBubbleIntegrand
    {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → V} (hN : Continuous (uncurry N)) :
    IsInfiniteVolumeIntegrand {0, 1} 2 (latticeBubbleIntegrand N) := by
  refine .of_pair_rpow le_rfl le_rfl (fun x hx ↦ ?_) fun L hL hL₀ ↦ ?_
  · have h : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        (Del0 x.1.ofLp * Del0 (x.1 + x.2).ofLp)⁻¹) x :=
      (((continuous_Del0.comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).mul
        (continuous_Del0.comp ((PiLp.continuous_ofLp 2 _).comp
          (continuous_fst.add continuous_snd)))).continuousAt).inv₀
        (mul_pos (Del0_ofLp_pos hx.1) (Del0_ofLp_pos hx.2.1)).ne'
    exact (h.smul hN.continuousAt).continuousWithinAt
  · obtain ⟨C, hC⟩ := (EuclideanSpace.isCompact_cube.prod hL).exists_bound_of_continuousOn
      hN.continuousOn
    refine ⟨(π ^ 2 / 4) ^ 2 * C, fun p hp q hq _ _ ↦ ?_⟩
    have h₁ := inv_Del0_ofLp_le q
    have h₂ := inv_Del0_ofLp_le (q + p)
    rw [latticeBubbleIntegrand, norm_smul, mul_inv, norm_mul, norm_inv, norm_inv,
      Real.norm_of_nonneg (Del0_nonneg _), Real.norm_of_nonneg (Del0_nonneg _),
      Real.rpow_neg (momentumDist_nonneg _), Real.rpow_neg (momentumDist_nonneg _), Real.rpow_two,
      Real.rpow_two]
    calc (Del0 q.ofLp)⁻¹ * (Del0 (q + p).ofLp)⁻¹ * ‖N q p‖
        ≤ π ^ 2 / 4 * (momentumDist q ^ 2)⁻¹ * (π ^ 2 / 4 * (momentumDist (q + p) ^ 2)⁻¹) * C :=
          mul_le_mul (mul_le_mul h₁ h₂ (inv_nonneg.2 (Del0_nonneg _)) (by positivity))
            (hC (q, p) ⟨hq, hp⟩) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end Integrals

/-! ### Continuous vertex symbols -/

section Continuous

variable {E D V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite D] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  {σ : VertexSymbols E D V' D V'}

omit [Finite D] [FiniteDimensional ℂ V'] in
/-- **The fibre trace of the vertex of second order is continuous where the vertex is**: if the
vertices `s₂(p', p)_{μνX}` are continuous on a set of pairs `(p', p)`, so is `T(p', p)`. -/
theorem continuousOn_oneLoopTadpoleNumerator
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    {S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    (h : ∀ μ ν X, ContinuousOn (fun x ↦ s₂ x.1 x.2 μ ν X) S) :
    ContinuousOn (uncurry (oneLoopTadpoleNumerator s₂)) S := by
  have htr : Continuous (LinearMap.trace ℂ (D → V')) := IsModuleTopology.continuous_of_linearMap _
  refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun ν ↦
    continuousOn_const.mul (continuousOn_finsetSum _ fun a _ ↦ ?_)
  exact htr.comp_continuousOn (h μ ν _)

/-- **The fibre trace of the vertices of first order is continuous where the vertices are**: if
`s₁(p', p)_{νX}` and `s₁'(p' + p, p)_{μX}` are continuous on a set of pairs `(p', p)`, so is
`N(p', p)`. -/
theorem continuousOn_oneLoopBubbleNumerator
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D → V')}
    {S : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    (h₁ : ∀ ν X, ContinuousOn (fun x ↦ s₁ x.1 x.2 ν X) S)
    (h₁' : ∀ μ X, ContinuousOn (fun x ↦ s₁' (x.1 + x.2) x.2 μ X) S) :
    ContinuousOn (uncurry (oneLoopBubbleNumerator s₁ s₁')) S := by
  have htr : Continuous (LinearMap.trace ℂ (D → V')) := IsModuleTopology.continuous_of_linearMap _
  refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun ν ↦
    continuousOn_const.mul (continuousOn_finsetSum _ fun a _ ↦ ?_)
  exact htr.comp_continuousOn
    (LinearMap.continuous_uncurry_comp.comp_continuousOn ((h₁' μ _).prodMk (h₁ ν _)))

namespace VertexSymbols.IsContinuous

omit [Finite D] [FiniteDimensional ℂ V'] in
/-- The fibre trace of the vertex of second order of continuous vertex symbols is continuous. -/
theorem continuous_oneLoopTadpoleNumerator (hσ : σ.IsContinuous) :
    Continuous (uncurry (oneLoopTadpoleNumerator σ.s₂)) :=
  continuousOn_univ.1 <| continuousOn_oneLoopTadpoleNumerator fun μ ν X ↦
    (hσ.continuous_s₂ μ ν X).continuousOn

/-- The fibre trace of the vertices of first order of continuous vertex symbols is continuous. -/
theorem continuous_oneLoopBubbleNumerator (hσ : σ.IsContinuous) :
    Continuous (uncurry (oneLoopBubbleNumerator σ.s₁ σ.s₁')) :=
  continuousOn_univ.1 <| continuousOn_oneLoopBubbleNumerator
    (fun ν X ↦ (hσ.continuous_s₁ ν X).continuousOn) fun μ X ↦
      ((hσ.continuous_s₁' μ X).comp ((continuous_fst.add continuous_snd).prodMk
        continuous_snd)).continuousOn

end VertexSymbols.IsContinuous

end Continuous

/-! ### The one-loop integrand with the propagator of the lattice Laplacian -/

section Laplacian

open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The one-loop integrand with the propagator `s⁻¹ · 1` of the lattice Laplacian** (Supplement
`S-lem:angular-coefficient`, step "Expansion", and `S-eq:bubble`): the integrand with one
propagator of the fibre trace `T` of the vertex of second order minus the lattice bubble of the
fibre trace `N` of the vertices of first order,
`oneLoopSymbol = T(p', p) / s(p') - N(p', p) / (s(p') s(p' + p))`. -/
theorem oneLoopSymbol_inv_Del0_smul_one_apply
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Module.End ℂ W)
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ W) (p' p : EuclideanSpace ℝ (Fin 4)) :
    oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) s₁ s₁' s₂ p' p =
      latticeTadpoleIntegrand (oneLoopTadpoleNumerator s₂) p' p -
        latticeBubbleIntegrand (oneLoopBubbleNumerator s₁ s₁') p' p := by
  rw [oneLoopSymbol_smul_one, latticeTadpoleIntegrand, latticeBubbleIntegrand, mul_inv,
    ← Complex.coe_smul, ← Complex.coe_smul]
  push_cast
  rfl

/-- **The one-loop integrand with the propagator `s⁻¹ · 1` is a tadpole minus a lattice bubble**,
as functions (`oneLoopSymbol_inv_Del0_smul_one_apply`). -/
theorem oneLoopSymbol_inv_Del0_smul_one
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Module.End ℂ W)
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ W) :
    oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) s₁ s₁' s₂ =
      latticeTadpoleIntegrand (oneLoopTadpoleNumerator s₂) -
        latticeBubbleIntegrand (oneLoopBubbleNumerator s₁ s₁') :=
  funext₂ (oneLoopSymbol_inv_Del0_smul_one_apply s₁ s₁' s₂)

variable {D V' : Type*} [Finite D] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  {σ : VertexSymbols E D V' D V'}

namespace VertexSymbols.IsContinuous

/-- **The one-loop integrand of continuous vertex symbols with the propagator `s⁻¹ · 1` has
singularities of degree `2`** at `p' ≡ 0` and `p' ≡ -p`: the tadpole and the bubble of
`oneLoopSymbol_inv_Del0_smul_one` have continuous numerators
(`isInfiniteVolumeIntegrand_latticeTadpoleIntegrand`,
`isInfiniteVolumeIntegrand_latticeBubbleIntegrand`). -/
theorem isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one (hσ : σ.IsContinuous) :
    IsInfiniteVolumeIntegrand {0, 1} 2
      (oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) σ.s₁ σ.s₁' σ.s₂) := by
  rw [oneLoopSymbol_inv_Del0_smul_one]
  exact (isInfiniteVolumeIntegrand_latticeTadpoleIntegrand
    hσ.continuous_oneLoopTadpoleNumerator).sub
    (isInfiniteVolumeIntegrand_latticeBubbleIntegrand hσ.continuous_oneLoopBubbleNumerator)

/-- **The integral of the one-loop integrand of continuous vertex symbols with the propagator
`s⁻¹ · 1` is the integral with one propagator minus the lattice bubble of the fibre traces**
(Supplement `S-lem:angular-coefficient`, step "Expansion", `S-eq:bubble`): for `p ≢ 0`,
`∫ oneLoopSymbol(p', p) dp'/(2π)⁴ = latticeTadpole T p - latticeBubble N p`. -/
theorem infiniteVolumeIntegral_oneLoopSymbol_inv_Del0_smul_one (hσ : σ.IsContinuous)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) :
    infiniteVolumeIntegral
        (oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) σ.s₁ σ.s₁' σ.s₂) p =
      latticeTadpole (oneLoopTadpoleNumerator σ.s₂) p -
        latticeBubble (oneLoopBubbleNumerator σ.s₁ σ.s₁') p := by
  have hs : (2 : ℝ) < Fintype.card (Fin 4) := by norm_num
  rw [oneLoopSymbol_inv_Del0_smul_one]
  exact infiniteVolumeIntegral_sub
    ((isInfiniteVolumeIntegrand_latticeTadpoleIntegrand
      hσ.continuous_oneLoopTadpoleNumerator).integrableOn_cube hs hp)
    ((isInfiniteVolumeIntegrand_latticeBubbleIntegrand
      hσ.continuous_oneLoopBubbleNumerator).integrableOn_cube hs hp)

end VertexSymbols.IsContinuous

end Laplacian

/-! ### The numerators of the tadpoles -/

section Tadpole

open scoped ContDiff Matrix.Norms.L2Operator

variable {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup W]
  [Module ℂ W]

/-- **The tadpole numerator of `C^n` vertices of second order is `C^n`**: its entries are traces
of the vertices, linear forms of them. -/
theorem weaklyContDiff_uncurry_oneLoopTadpoleNumerator
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    (hs : ∀ μ ν X, WeaklyContDiff ℂ n fun x : P × P ↦ s₂ x.1 x.2 μ ν X) :
    WeaklyContDiff ℂ n (Function.uncurry (oneLoopTadpoleNumerator s₂)) := by
  refine weaklyContDiff_pi.2 fun μ ↦ weaklyContDiff_pi.2 fun ν ↦ ContDiff.weaklyContDiff ?_
  exact contDiff_const.mul (ContDiff.sum fun a _ ↦ hs μ ν _ (LinearMap.trace ℂ W))

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The numerator of the tadpole of the Feynman gauge family is smooth** (Supplement
`S-lem:naive-continuum`: "The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`"): the fibre trace `T(p', p)` of the vertices of second order of `𝐇 + D Dᵀ`
(`oneLoopTadpoleNumerator`, `bareFeynmanGaugeSymbols`) is `C^∞` in `(p', p)`
(`isContDiff_bareFeynmanGaugeSymbols`). -/
theorem contDiff_oneLoopTadpoleNumerator_bareFeynmanGaugeSymbols :
    ContDiff ℝ ∞ (Function.uncurry (oneLoopTadpoleNumerator (bareFeynmanGaugeSymbols hG).s₂)) :=
  (weaklyContDiff_uncurry_oneLoopTadpoleNumerator
    (isContDiff_bareFeynmanGaugeSymbols hG).weaklyContDiff_s₂).contDiff

/-- **The numerator of the tadpole of the ghost family is smooth** (Supplement
`S-lem:naive-continuum`): the fibre trace `T(p', p)` of the vertices of second order of `Dᵀ D`
(`oneLoopTadpoleNumerator`, `bareGhostSymbols`) is `C^∞` in `(p', p)`
(`isContDiff_bareGhostSymbols`). -/
theorem contDiff_oneLoopTadpoleNumerator_bareGhostSymbols :
    ContDiff ℝ ∞ (Function.uncurry (oneLoopTadpoleNumerator (bareGhostSymbols hG).s₂)) :=
  (weaklyContDiff_uncurry_oneLoopTadpoleNumerator
    (isContDiff_bareGhostSymbols hG).weaklyContDiff_s₂).contDiff

end Tadpole

end CoreLean.WilsonLoop
