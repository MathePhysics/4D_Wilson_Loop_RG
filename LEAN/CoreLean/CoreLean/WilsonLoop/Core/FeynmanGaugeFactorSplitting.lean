module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorInner
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorOuter
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorSecondOrderPart
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeIntegrand
public import CoreLean.WilsonLoop.Core.FeynmanGaugeIntegrand
public import CoreLean.WilsonLoop.Core.QuadraticInfraredSplittingTaylor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder

/-!
# The integrand of the factor `1 + S_D 𝒲` and the splitting of Step 3

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the
one-loop integrand of the factor `½ log det(1 + S_D 𝒲)` of the Feynman gauge determinant
(`feynmanGaugeFactorIntegrandSymbol`), the fibre trace at the line of `0`-forms, and the route of
Step 3 to `Ψ_0 - Ψ_F = O(|ξ|²)`: this integrand splits at small `ξ` into an inner part, an outer
remainder and total derivatives with the bounds of Step 3 (`QuadraticInfraredSplitting`), with
the three singular points `ℓ ≡ 0, ±ξ`.  The bound itself,
`isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol`, is in
`Core/FeynmanGaugePolarisation.lean`.

The splitting is built from the Taylor expansion of the integrand in `ξ` at `0`
(`QuadraticInfraredSplitting.ofTaylor`) and five properties of the integrand stated by the
source:

* the bound of the inner region (`exists_norm_feynmanGaugeFactorIntegrandSymbol_le_inner`), from
  the five terms of Step 2 with the vertices which vanish at zero momenta
  (`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_inner`);
* the smoothness off the singular points (`contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol`),
  from the smoothness of the symbols of the factor off `2πℤ⁴`
  (`isContDiffOff_bareFeynmanGaugeFactorSymbols`);
* the vanishing to the second order at `ξ = 0` (`isBigO_feynmanGaugeFactorIntegrandSymbol_sq`):
  by the smoothness, from the vanishing of the integrand at `ξ = 0`
  (`feynmanGaugeFactorIntegrandSymbol_zero_right`, proved from the vanishing of the vertices of
  the factor at `ξ = 0`, where `𝐇 D = 0`, without `Tr ad = 0`) and of its derivative in `ξ` at
  `ξ = 0` (`hasFDerivAt_feynmanGaugeFactorIntegrandSymbol_zero`: the bubble from the same
  vanishing, the tadpole from `|Ĵ₁| ≤ C|ξ|²`, through
  `vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`);
* the bound `C |ℓ|⁻⁵` of the third derivative in `ξ`
  (`exists_norm_iteratedFDeriv_feynmanGaugeFactorIntegrandSymbol_le`): "a derivative in `ξ` costs
  at most one factor `a⁻¹`", from the jet bounds of the integrand on the outer region
  (`isBigOJet_feynmanGaugeFactorIntegrandSymbol_outer`, through the bounds of the derivatives of
  the vertices of `S_D 𝒲`, `isBigOJet_bareFeynmanGaugeFactorSymbols_s₁_outer` and its twins);
* the part of second order in `ξ` is a sum of total derivatives of periodic potentials of degree
  `3` (`nonempty_quadraticInfraredDivergence_feynmanGaugeFactorIntegrandSymbol`): it is the
  tadpole of the vertices at the constant fields of the factor family with the current of symbol
  `½ D² 𝐇₀(0)(ξ, ξ)` (`fderiv_fderiv_feynmanGaugeFactorIntegrandSymbol_zero`), and
  that tadpole is a sum of total derivatives by the gauge covariance of `D_U` at a constant
  background, in the form of the Ward identity of the vertex symbols
  (`nonempty_quadraticInfraredDivergence_bareQuadraticTadpole`).

## Main definitions

* `feynmanGaugeFactorIntegrandSymbol hG`: the symbol `½ 𝓜_{1 + S_D 𝒲}` of the one-loop integrand
  of `½ log det(1 + S_D 𝒲)`.

## Main statements

* `feynmanGaugeFactorIntegrandSymbol_eq`: the integrand is half the trace formula with the
  channel of the vertex of second order at `p' + p`, plus half the tadpole of the channel at
  `p' - p`.
* `isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol`: it is an integrand of
  `S-lem:infinite-volume` of degree `3`.
* `nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol`: Step 3 of the source,
  the splitting of the integrand, with the singular points `ℓ ≡ 0, ±ξ`, from the five properties
  above; it gives `isBigO_infiniteVolumeIntegral_feynmanGaugeFactorIntegrandSymbol` in
  `Core/FeynmanGaugePolarisation.lean`.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

@[expose] public section

open Filter Asymptotics CoreLean.MomentumSymbols
open scoped Topology Real ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ}

/-- **The symbol of the one-loop integrand of the factor** `½ log det(1 + S_D 𝒲)` (Supplement
`S-prop:bare-polarisation`, Step 2, `S-eq:one-determinant`): `½ 𝓜_{1 + S_D 𝒲}`, the trace formula
of the factor family with the propagator `1`: the source's integrand `I(ℓ, ξ)` of `-F_0 - B_F`,
the fibre trace with the loop momentum of the line of `0`-forms.  It is read off the symmetric
vertex `D²F(0)[B̄, B]`, so its singularities sit at `p' ∈ {0, ±p}` (`bareFeynmanGaugeIntegrand`;
see `nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol` on the source's
`ℓ = 0, -ξ`).  The bubble `-¼ Tr(S_D 𝒲₁ S_D 𝒲₁)` enters in one ordering, the vertex at the plane
wave `B` acting first and that at `B̄` second (`oneLoopBubbleNumerator`); by the cyclicity of the
trace the other ordering is the same fibre trace with the loop momentum shifted by `ξ`, so the
symmetrised bubble has the same integral over the Brillouin zone. -/
def feynmanGaugeFactorIntegrandSymbol {G : GaugeGroup N} (hG : G.LieInput)
    (p' p : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℝ) • oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
    (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' p

section Decomposition

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The integrand of `-F_0` is that of `B_F` plus that of the factor** (Supplement
`S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`:
`-F_0 = B_F + ½ log det(1 + S_D 𝒲)`). -/
theorem bareFeynmanGaugeIntegrandSymbol_apply (p' p : EuclideanSpace ℝ (Fin 4)) :
    bareFeynmanGaugeIntegrandSymbol hG p' p =
      feynmanGaugeIntegrandSymbol hG p' p + feynmanGaugeFactorIntegrandSymbol hG p' p := by
  rw [bareFeynmanGaugeIntegrandSymbol, feynmanGaugeIntegrandSymbol,
    feynmanGaugeFactorIntegrandSymbol]
  abel

/-- The integrand of `-F_0` is that of `B_F` plus that of the factor, as functions
(`bareFeynmanGaugeIntegrandSymbol_apply`). -/
theorem bareFeynmanGaugeIntegrandSymbol_eq_add :
    bareFeynmanGaugeIntegrandSymbol hG =
      feynmanGaugeIntegrandSymbol hG + feynmanGaugeFactorIntegrandSymbol hG :=
  funext₂ (bareFeynmanGaugeIntegrandSymbol_apply hG)

end Decomposition

variable {G : GaugeGroup N} (hG : G.LieInput) in
/-- **The integrand by channels** (Supplement `S-prop:bare-polarisation`, Step 2): with the
propagator `1`, the trace formula of the factor family is the trace formula with the channel of
the vertex of second order at `p' + p` (singular at `p' ≡ 0, -p`) plus the tadpole of the channel
at `p' - p` (singular at `p' ≡ 0, p`) (`bareFeynmanGaugeFactorSymbols_s₂_eq_add`,
`oneLoopSymbol_add_s₂`).  Their bounds are
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexAdd` and
`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorVertexSub`. -/
theorem feynmanGaugeFactorIntegrandSymbol_eq :
    feynmanGaugeFactorIntegrandSymbol hG = (1 / 2 : ℝ) • (oneLoopSymbol (fun _ ↦ 1)
      (bareFeynmanGaugeFactorSymbols hG).s₁ (bareFeynmanGaugeFactorSymbols hG).s₁'
        (bareFeynmanGaugeFactorVertexAdd hG) +
      oneLoopTadpoleNumerator (bareFeynmanGaugeFactorVertexSub hG)) := by
  have hs : (bareFeynmanGaugeFactorSymbols hG).s₂ =
      bareFeynmanGaugeFactorVertexAdd hG + bareFeynmanGaugeFactorVertexSub hG := by
    funext p' p μ ν X
    exact bareFeynmanGaugeFactorSymbols_s₂_eq_add hG p' p μ ν X
  ext p' p : 2
  rw [feynmanGaugeFactorIntegrandSymbol]
  -- the symbols stay opaque, so that the kernel does not unfold them
  generalize bareFeynmanGaugeFactorSymbols hG = W at hs ⊢
  generalize bareFeynmanGaugeFactorVertexAdd hG = A at hs ⊢
  generalize bareFeynmanGaugeFactorVertexSub hG = B at hs ⊢
  rw [hs, oneLoopSymbol_add_s₂_cells, ← oneLoopTadpoleNumerator_eq_oneLoopSymbol]
  rfl

/-! ### The integrand is an integrand of `S-lem:infinite-volume` -/

section Integrable

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The integrand of the factor has singularities of degree at most `3`** (Supplement
`S-prop:bare-polarisation`, Step 2): it is the integrand of `-F_0` through the Feynman gauge
determinant (`isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol`) minus the bubbles of the
Feynman gauge and ghost families, the integrand of `B_F`
(`isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol`). -/
theorem isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 (feynmanGaugeFactorIntegrandSymbol hG) := by
  rw [eq_sub_of_add_eq' (bareFeynmanGaugeIntegrandSymbol_eq_add hG).symm]
  exact (isInfiniteVolumeIntegrand_bareFeynmanGaugeIntegrandSymbol hG).sub
    (isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol hG)

end Integrable

/-! ### The properties of the integrand at small momenta -/

section Properties

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The bound of the inner region** (Supplement `S-prop:bare-polarisation`, Step 3: "In the
inner region `|ℓ| < 2|ξ|`, where `a + a' ≤ 5|ξ|`, the bounds of Step 2 apply"): for small `ξ ≠ 0`
and `ℓ` in the cube `[-2|ξ|, 2|ξ|]^4` off the singular points,
`‖½ 𝓜(ℓ, ξ)‖ ≤ C |ξ| Σ_{k ∈ {0, ±1}} |ℓ + kξ|⁻³`.

The five terms of Step 2 are bounded by `C a⁻²`, `C (a + a')² a⁻² a'⁻²`, `C (a + a') a⁻³`,
`C (a + a')² (a⁻¹ a'⁻³ + a⁻³ a'⁻¹)` and `C (a + a')² a⁻² a'⁻²`, from `|D₀| ≤ a`,
`s ≥ (4/π²) a²`, `|𝐇₂| ≤ C`, `|(DᵀD)₁| ≤ C (a + a')`, `|𝐇₁| ≤ C (a + a')` (the vertices
vanishing at zero momenta) and `𝐇₀ D₀ = 0`, with constants uniform in `ξ`; `a'` is `|ℓ + ξ|` in
the products with internal lines at `ℓ + ξ` and `|ℓ - ξ|` in those with internal lines at
`ℓ - ξ` (`feynmanGaugeFactorIntegrandSymbol_eq`).  As `max(a, a') ≥ |ξ|/2` and `a, a' ≤ 5|ξ|`
on the inner cube, each is at most `C |ξ| (a⁻³ + a'⁻³)`.

The bound is `isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_inner` on the inner regular
pairs near `0`, read on the inner cube with `ξ` small, where `ℓ + kξ` lies in the Brillouin zone
and `d(ℓ + kξ) = |ℓ + kξ|`. -/
theorem exists_norm_feynmanGaugeFactorIntegrandSymbol_le_inner :
    ∃ r > 0, ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin 4), 0 < ‖ξ‖ → ‖ξ‖ ≤ r →
      ∀ ℓ ∈ EuclideanSpace.cube (Fin 4) (2 * ‖ξ‖),
        (∀ k ∈ ({-1, 0, 1} : Finset ℤ), ℓ + k • ξ ≠ 0) →
          ‖feynmanGaugeFactorIntegrandSymbol hG ℓ ξ‖ ≤
            C * ‖ξ‖ * ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ‖ℓ + k • ξ‖ ^ (-3 : ℝ) := by
  obtain ⟨C, hC⟩ :=
    ((isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_inner hG 2).const_smul_left
      (1 / 2 : ℝ)).bound
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hC)
  refine ⟨min (ε / 8) (1 / 2), by positivity, C, fun ξ hξ hξr ℓ hℓ hreg ↦ ?_⟩
  have hξε : ‖ξ‖ ≤ ε / 8 := hξr.trans (min_le_left _ _)
  have hξ₁ : ‖ξ‖ ≤ 1 / 2 := hξr.trans (min_le_right _ _)
  -- the inner cube lies in the ball of radius `4|ξ|`, and `ℓ + kξ` in the Brillouin zone
  have hℓ₄ : ‖ℓ‖ ≤ 4 * ‖ξ‖ := by
    have h := mem_closedBall_zero_iff.1 (EuclideanSpace.cube_subset_closedBall hℓ)
    have h4 : √((Fintype.card (Fin 4) : ℕ) : ℝ) = 2 := by
      rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h4] at h
    linarith
  have hdist : ∀ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (ℓ + k • ξ) = ‖ℓ + k • ξ‖ := by
    intro k hk
    have hk₁ : ‖k • ξ‖ ≤ ‖ξ‖ := by
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> norm_num
    refine momentumDist_of_mem_cube (EuclideanSpace.mem_cube_of_norm_le ?_)
    linarith [norm_add_le ℓ (k • ξ), Real.pi_gt_three]
  have hmem : (ℓ, ξ) ∈ innerRegularPairs {-1, 0, 1} 2 :=
    mem_innerRegularPairs.2 ⟨norm_pos_iff.1 hξ, fun k hk ↦ by
      rw [hdist k hk]
      exact norm_pos_iff.2 (hreg k hk), hℓ⟩
  have hball : dist (ℓ, ξ) 0 < ε := by
    rw [dist_zero_right]
    refine (norm_prod_le_iff.2 ⟨?_, ?_⟩ : ‖(ℓ, ξ)‖ ≤ ε / 2).trans_lt (by linarith) <;>
      dsimp only <;> linarith
  have key := hεC hball hmem
  dsimp only at key
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [hdist k hk], Real.norm_of_nonneg (mul_nonneg
    (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    ← mul_assoc] at key
  exact key

/-- **The integrand is smooth off its singular points** (Supplement `S-prop:bare-polarisation`,
Step 3: "`θ₁(ℓ, ξ) - θ₁(ℓ, 0)` … a derivative in `ξ`"; `S-lem:naive-continuum`: the symbols of the
vertices are trigonometric polynomials): at the pairs `(ℓ, ξ)` with `ℓ + kξ ≢ 0` for
`k ∈ {0, ±1}`, the integrand is smooth in `(ℓ, ξ)`.  Its factors are trigonometric polynomials
and the inverses of the symbols `s(ℓ + kξ)` of `Dᵀ D` and of `h_⊥` at `ℓ ± ξ`, invertible there:
the symbols of the factor are smooth off `2πℤ⁴` (`isContDiffOff_bareFeynmanGaugeFactorSymbols`),
and so is the trace formula at the pairs whose internal lines avoid `2πℤ⁴`
(`weaklyContDiffAt_uncurry_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`). -/
theorem contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol {ℓ ξ : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (ℓ + k • ξ)) :
    ContDiffAt ℝ ∞ (Function.uncurry (feynmanGaugeFactorIntegrandSymbol hG)) (ℓ, ξ) := by
  have hS (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)) :=
    momentumDist_pos_iff.1 (h k hk)
  have h₀ := hS 0 (by simp)
  have h₁ := hS 1 (by simp)
  have hm := hS (-1) (by simp)
  rw [zero_smul, add_zero] at h₀
  rw [one_smul] at h₁
  rw [neg_one_zsmul, ← sub_eq_add_neg] at hm
  have hw := weaklyContDiffAt_uncurry_oneLoopSymbol_bareFeynmanGaugeFactorSymbols (n := ∞) hG h₀
    h₁ hm
  have he : Function.uncurry (feynmanGaugeFactorIntegrandSymbol hG) = fun x ↦ (1 / 2 : ℝ) •
      Function.uncurry (oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
        (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂) x := by
    funext x
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      feynmanGaugeFactorIntegrandSymbol]
  rw [he]
  exact ContDiffAt.const_smul (1 / 2 : ℝ) (hw.contDiffAt (F := Matrix (Fin 4) (Fin 4) ℂ))

/-- **The integrand vanishes at `ξ = 0`** (Supplement `S-prop:bare-polarisation`, Step 2: "Since
`J₀ = 0`, `I` is the integrand of `½ Tr(S_D D₀ᵀ 𝒩₀(J₂))` plus `I_lin + I_quad` … the term of `J₂`
vanishes for every `ℓ`. Finally `J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`"): at each `ℓ ≢ 0`,
`½ 𝓜(ℓ, 0) = 0`.

The vertices at `ξ = 0` are the derivatives at the constant fields, along one direction of `𝔤`.
These fields are flat, so `J = 0` and `𝐇 D = 𝒩_U(J) = 0` there; hence the vertices of
`𝐇_S D`, and with them those of the factor family, vanish at `ξ = 0`
(`oneLoopSymbol_bareFeynmanGaugeFactorSymbols_zero_right`).  In the source's terms the three
pieces vanish: `Ĵ₁(0) = 0` kills `I_lin` and `I_quad`, and the term of `J₂` vanishes without the
use of `Tr ad = 0`, since `J₂` vanishes at these fields. -/
theorem feynmanGaugeFactorIntegrandSymbol_zero_right {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : 0 < momentumDist ℓ) : feynmanGaugeFactorIntegrandSymbol hG ℓ 0 = 0 := by
  rw [feynmanGaugeFactorIntegrandSymbol, oneLoopSymbol_bareFeynmanGaugeFactorSymbols_zero_right hG
    (Complex.ofReal_ne_zero.2 (Del0_ofLp_pos hℓ).ne'), smul_zero]

/-- **The derivative in `ξ` of the integrand vanishes at `ξ = 0`** (Supplement
`S-prop:bare-polarisation`, Step 2, as `feynmanGaugeFactorIntegrandSymbol_zero_right`): at each
`ℓ ≢ 0`, `D_ξ ½ 𝓜(ℓ, 0) = 0`.  The source: `I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁(ξ)]` with `θ₁` smooth near
`ξ = 0` and `Ĵ₁(ξ) = O(|ξ|²)`, so that `Ĵ₁(0) = 0` and `DĴ₁(0) = 0`; `I_quad = O(|ξ|⁴)`; and the
term of `J₂` vanishes for every `ξ`.

Here the integrand is the tadpole of the vertex of second order minus the bubble of the vertices
of first order (`oneLoopSymbol_one`).  The bubble is a product of two vertices of first order,
which vanish at `ξ = 0` and are smooth there
(`weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`); the tadpole has
the derivative `0` because the vertex of second order has, as the symbols of `𝐇 D` vanish to the
second order at zero external momentum
(`weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`, from
`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`: `Ĵ₁(ξ) = O(|ξ|²)` and the
vanishing of `J₂` on one direction of `𝔤`). -/
theorem hasFDerivAt_feynmanGaugeFactorIntegrandSymbol_zero {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : 0 < momentumDist ℓ) :
    HasFDerivAt (feynmanGaugeFactorIntegrandSymbol hG ℓ)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ) 0 := by
  have hp := momentumDist_pos_iff.1 hℓ
  have hT := (weaklyHasZeroFDerivAt_iff_hasFDerivAt (𝕜 := ℂ)).1
    (weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols hG hp)
  have hN := (weaklyHasZeroFDerivAt_iff_hasFDerivAt (𝕜 := ℂ)).1
    (weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols hG hp)
  have he : feynmanGaugeFactorIntegrandSymbol hG ℓ = fun ξ ↦ (1 / 2 : ℝ) •
      (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorSymbols hG).s₂ ℓ ξ -
        oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
          (bareFeynmanGaugeFactorSymbols hG).s₁' ℓ ξ) :=
    funext fun ξ ↦ by rw [feynmanGaugeFactorIntegrandSymbol, oneLoopSymbol_one]
  rw [he]
  simpa only [sub_zero, smul_zero] using
    HasFDerivAt.fun_const_smul (HasFDerivAt.fun_sub hT hN) (1 / 2 : ℝ)

/-- **The integrand vanishes to the second order at `ξ = 0`** (Supplement
`S-prop:bare-polarisation`, Step 2: "Since `J₀ = 0`, `I` is the integrand of
`½ Tr(S_D D₀ᵀ 𝒩₀(J₂))` plus `I_lin + I_quad` … the term of `J₂` vanishes for every `ℓ`. Finally
`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`"): at each `ℓ ≢ 0`, `½ 𝓜(ℓ, ξ) = O(|ξ|²)` as `ξ → 0`.
`I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁]` with `θ₁` bounded near `ξ = 0` and `|Ĵ₁| ≤ C|ξ|²`,
`I_quad = O(|ξ|⁴)`, and the term of `J₂` vanishes by `Tr ad = 0`.

The integrand is smooth near `(ℓ, 0)` (`contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol`), so
this is its vanishing and that of its derivative in `ξ` at `ξ = 0`
(`feynmanGaugeFactorIntegrandSymbol_zero_right`,
`hasFDerivAt_feynmanGaugeFactorIntegrandSymbol_zero`), by Taylor's formula
(`ContDiffAt.isBigO_norm_sub_sq`). -/
theorem isBigO_feynmanGaugeFactorIntegrandSymbol_sq {ℓ : EuclideanSpace ℝ (Fin 4)}
    (hℓ : 0 < momentumDist ℓ) :
    feynmanGaugeFactorIntegrandSymbol hG ℓ =O[𝓝 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  have hreg : ∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (ℓ + k • (0 : EuclideanSpace ℝ
      (Fin 4))) := fun _ _ ↦ by rwa [smul_zero, add_zero]
  have hf : ContDiffAt ℝ 2 (feynmanGaugeFactorIntegrandSymbol hG ℓ) 0 :=
    ((contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol hG hreg).comp (0 : EuclideanSpace ℝ
      (Fin 4)) (contDiffAt_const.prodMk contDiffAt_id)).of_le (by norm_cast)
  simpa only [sub_zero] using hf.isBigO_norm_sub_sq
    (feynmanGaugeFactorIntegrandSymbol_zero_right hG hℓ)
    (hasFDerivAt_feynmanGaugeFactorIntegrandSymbol_zero hG hℓ).fderiv

/-- **The jet bounds of the integrand on the outer region** (Supplement
`S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor `a⁻¹`"): on the
outer pairs, `c > 1`, the integrand `½ 𝓜(ℓ, ξ)`, as a function of `ξ`, has the jet bounds of every
order with the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹`
(`isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer`). -/
theorem isBigOJet_feynmanGaugeFactorIntegrandSymbol_outer {c : ℝ} (hc : 1 < c) (n : ℕ) :
    IsBigOJet ℝ n (𝓟 (outerPairs c)) (fun x ↦ feynmanGaugeFactorIntegrandSymbol hG x.1) Prod.snd
      (fun x ↦ ‖x.1‖⁻¹ ^ 2) fun x ↦ ‖x.1‖⁻¹ :=
  ((isBigOJet_oneLoopSymbol_bareFeynmanGaugeFactorSymbols_outer hG hc n).const_smul
    (1 / 2 : ℝ)).congr (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [feynmanGaugeFactorIntegrandSymbol])

/-- **The bound of the third derivative in `ξ`** (Supplement `S-prop:bare-polarisation`, Step 3:
"`|θ₁(ℓ, tξ)| ≤ C a⁻⁴`, `|∂_ξ θ₁(ℓ, tξ)| ≤ C a⁻⁵` for `t ∈ [0, 1]`, because the three pieces …
are bounded by `C a⁻⁴`, `C a⁻³`, and `C (a + a') a⁻⁶ a'` and a derivative in `ξ` costs at most
one factor `a⁻¹`", and "`a' ≥ a/2`, so `|I_quad| ≤ C |ξ|⁴ a⁻⁶`"): for small `η` with
`|η| < |ℓ|/2`, `‖D³_ξ ½ 𝓜(ℓ, η)‖ ≤ C |ℓ|⁻⁵` on the Brillouin zone.

On the outer region `2|η| < |ℓ|` (`outerPairs`) all the distances `d(ℓ + kη)` are comparable to
`|ℓ|`, and the integrand has the jet bounds with the weight `|ℓ|⁻²` and the cost `|ℓ|⁻¹` of a
derivative (`isBigOJet_feynmanGaugeFactorIntegrandSymbol_outer`): the third derivative
is `O(|ℓ|⁻² |ℓ|⁻³)`.  The source counts the degrees on the pieces `I_quad` and `I_lin` of the
integrand; here they are counted on the vertices of `S_D 𝒲`, through the tadpole and the bubble,
which holds for every small `η` and needs no restriction `|η| ≤ r`.  The jet bounds of the
vertices are `isBigO_iteratedFDeriv_bareFeynmanGaugeFactorSymbols_s₁_outer` and its twins. -/
theorem exists_norm_iteratedFDeriv_feynmanGaugeFactorIntegrandSymbol_le :
    ∃ r > 0, ∃ C, ∀ ℓ ∈ EuclideanSpace.cube (Fin 4) π, ∀ η : EuclideanSpace ℝ (Fin 4),
      2 * ‖η‖ < ‖ℓ‖ → ‖η‖ ≤ r →
        ‖iteratedFDeriv ℝ 3 (feynmanGaugeFactorIntegrandSymbol hG ℓ) η‖ ≤ C * ‖ℓ‖ ^ (-5 : ℝ) := by
  obtain ⟨C, hC⟩ := (isBigOJet_feynmanGaugeFactorIntegrandSymbol_outer hG one_lt_two
    3).exists_norm_iteratedFDeriv_le le_rfl
  refine ⟨1, one_pos, C, fun ℓ hℓ η hη _ ↦ (hC (ℓ, η) ⟨hℓ, hη⟩).trans_eq ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_add,
    show (-5 : ℝ) = -((2 + 3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, inv_pow]

/-- **The part of second order in `ξ` of the integrand of the factor family is the tadpole of the
vertices at the constant fields, with the current of symbol `k(ξ)`** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3: "the `|ξ|²`-coefficient … is `θ₁(ℓ, 0)[b̂, j]`, the
integrand for a constant background and a constant `j`"): at `ℓ ∉ 2πℤ⁴`,

`½ D²_ξ ½ 𝓜(ℓ, 0)(ξ, ξ) = ½ T(k(ξ))(ℓ)`,

`T` the tadpole `bareQuadraticTadpole` and `k(ξ) = ½ D² 𝐇₀(0)(ξ, ξ)`
(`hessianSymbolQuadraticPart`).

The integrand is half the tadpole of the vertex of second order minus half the bubble of the
vertices of first order of `1 + A 𝐇_S D`, `A = (Dᵀ D)⁻² Dᵀ` (`oneLoopSymbol_one`).  Off `2πℤ⁴`,
`𝐇_S D = 𝒩 - 𝐇 M 𝒩` with `𝒩 = 𝐇 D = ½⁅J, ·⁆ ∘ (D + 2ι)`
(`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`) and `M = Π s⁻¹ Π`.  The vertices
of `𝒩` are `O(|ξ|²)` (`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`), with
the parts of second order `½ ⁅k(ξ)·, ·⁆ ∘ (D + 2ι)` at the first order and
`½ ⁅k(ξ)·, ·⁆ ∘ (D + 2ι)₁(ℓ, 0)` at the second
(`hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp`), so that:

* the bubble, a product of two vertices of first order, is `O(|ξ|⁴)`
  (`weaklyHasSecondFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`);
* in the vertex of second order of `A 𝒩`, by the Leibniz rule of second order
  (`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left`), the part of second order in `ξ`
  is the vertex of `bareQuadraticTadpole`: one field in the current, the other in `A` or in
  `D + 2ι` at zero external momentum;
* the term `A 𝐇 M 𝒩` has no part of second order: the symbols of `A 𝐇` vanish at zero external
  momentum (`vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp`), as
  `D_Uᵀ 𝐇(U) = 0` at the constant fields `U` along one direction, which are flat
  (`adjoint_covariantDerivative_levelHessian_of_plaq_eq_one`).

The three steps are assembled in
`weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`. -/
theorem fderiv_fderiv_feynmanGaugeFactorIntegrandSymbol_zero
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∉ EuclideanSpace.cubicLattice (Fin 4) π)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (feynmanGaugeFactorIntegrandSymbol hG ℓ)) 0 ξ ξ =
      (1 / 2 : ℝ) • bareQuadraticTadpole hG (hessianSymbolQuadraticPart ξ) ℓ := by
  have hT := weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols hG hℓ
  have hB := weaklyHasSecondFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols hG hℓ
  have he : feynmanGaugeFactorIntegrandSymbol hG ℓ = fun ξ ↦ (2 : ℂ)⁻¹ •
      (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorSymbols hG).s₂ ℓ ξ -
        oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
          (bareFeynmanGaugeFactorSymbols hG).s₁' ℓ ξ) :=
    funext fun ξ ↦ by
      rw [feynmanGaugeFactorIntegrandSymbol, oneLoopSymbol_one, ← Complex.coe_smul]
      norm_num
  rw [he, ((hT.sub hB).const_smul _).fderiv_fderiv_apply_eq ξ ξ, sub_zero,
    hessianSymbolQuadraticPart_eq, ← Complex.coe_smul (2 : ℝ)⁻¹ (hessianSymbolSecondFDeriv ξ ξ),
    bareQuadraticTadpole_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  norm_num

/-- **The part of second order in `ξ` is a sum of total derivatives** (Supplement
`S-prop:bare-polarisation`, Step 3: "It remains to bound the contribution of `θ₁(ℓ, 0)[β, j]`,
the integrand for a constant background `β` and a constant `j` … `θ₁(ℓ, 0)[β, j] =
Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)`, with `C_{μν}` a fixed multiple of `Tr(ad β_μ A_ν(j))` and
`Φ_ν(ℓ) := tr_f[S_D(ℓ) D₀(ℓ)* n_ν(ℓ)]`. The function `Φ_ν` is smooth away from `0` with
`|Φ_ν| ≤ C a⁻³`"): `½ D²_ξ ½ 𝓜(ℓ, 0)(ξ, ξ) = Σ_μ ∂_μ Φ_μ(ξ, ℓ)` on the Brillouin zone off `0`
with periodic potentials, `‖Φ_μ(ξ, ℓ)‖ ≤ C |ξ|² |ℓ|⁻³` (`QuadraticInfraredDivergence`).

The part of second order is `θ₁(ℓ, 0)[b̂, j]` with the constant `j = ½ D² Ĵ₁(0)(ξ, ξ)`, of size
`C |ξ|²`: the tadpole of the vertices at the constant fields of the factor family with the
current of symbol `k(ξ)` (`fderiv_fderiv_feynmanGaugeFactorIntegrandSymbol_zero`).  To
first order in `β`, `U_β = (e^{iβ_μ})` is the gauge transform of `1` by `g(x) = e^{-iβ·x}`, and
the commutators with the coordinates `x_μ` have the symbols `i ∂_{ℓ_μ}`: here, by the Ward
identity of the vertex symbols at the plane waves (`VertexSymbols.HasWardIdentityAt`), the
vertices at the constant fields are the derivatives in `ℓ` of the symbols at `U = 1`, and the
tadpole is a sum of total derivatives of the potentials `s⁻² · ½ Σ_ρ conj(e^{iℓ_ρ} - 1)
(e^{iℓ_ρ} + 1) k_{ρμ}(ξ)` (`nonempty_quadraticInfraredDivergence_bareQuadraticTadpole`).  Each
vertex carries one direction `X` of `𝔤` for both fields, so the terms with `ad [β_μ, j]` of the
source do not occur. -/
theorem nonempty_quadraticInfraredDivergence_feynmanGaugeFactorIntegrandSymbol :
    Nonempty (QuadraticInfraredDivergence (n := 3) fun ℓ ξ ↦
      (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ (feynmanGaugeFactorIntegrandSymbol hG ℓ)) 0 ξ ξ) := by
  obtain ⟨c, hc⟩ := exists_norm_hessianSymbolQuadraticPart_apply_le
  obtain ⟨h⟩ := nonempty_quadraticInfraredDivergence_bareQuadraticTadpole (hG := hG) hc
  exact ⟨h.congr fun ξ ℓ hℓ h0 ↦ fderiv_fderiv_feynmanGaugeFactorIntegrandSymbol_zero hG
    (EuclideanSpace.notMem_cubicLattice_of_mem_cube hℓ h0) ξ⟩

end Properties

/-! ### The splitting -/

variable [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Step 3: the integrand has a splitting at small momenta** (Supplement
`S-prop:bare-polarisation`, Step 3): the integrand `½ 𝓜_{1 + S_D 𝒲}` of Step 2
(`feynmanGaugeFactorIntegrandSymbol`), the fibre trace at the line of `0`-forms with the loop
momentum `ℓ` of that line, splits at small `ξ` into an inner part, an outer remainder and total
derivatives with the bounds of Step 3 (`QuadraticInfraredSplitting`, with `d = 4`, `s = 3`,
`t = 5`), off its singular points `ℓ ≡ 0, ±ξ`:

* the inner bounds are those of the five terms of Step 2, of the form
  `C |ξ| (|ℓ - ξ|⁻³ + |ℓ|⁻³ + |ℓ + ξ|⁻³)` on the inner cube
  (`exists_norm_feynmanGaugeFactorIntegrandSymbol_le_inner`);
* in the outer region, `½ 𝓜 = ½ Tr(S_D D₀ᵀ 𝒩₀(J₂)) + I_lin + I_quad`, the first term vanishing
  by `Tr ad = 0`, `I_quad = O(|ξ|⁴ a⁻⁶)` and `I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁]` with `|Ĵ₁| ≤ C |ξ|²`;
  the remainder is `I_quad + (θ₁(ℓ, ξ) - θ₁(ℓ, 0))[b̂, Ĵ₁] = O(|ξ|³ a⁻⁵)`;
* `θ₁(ℓ, 0)[b̂, Ĵ₁] = Σ_{μν} C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` with `Φ_ν = tr_f[S_D D₀* n_ν]` periodic, smooth
  off `0`, `|Φ_ν| ≤ C a⁻³`, and `|C_{μν}| ≤ C |ξ|²`.

The proof expands the whole integrand to the second order in `ξ` at `0`
(`QuadraticInfraredSplitting.ofTaylor`) instead of `θ₁` to the first order at fixed `Ĵ₁`: the
remainder of Taylor's formula is `O(|ξ|³ a⁻⁵)` by the bound of the third derivative
(`exists_norm_iteratedFDeriv_feynmanGaugeFactorIntegrandSymbol_le`), the integrand vanishing to the
second order (`isBigO_feynmanGaugeFactorIntegrandSymbol_sq`), and the part of second order is
`θ₁(ℓ, 0)[b̂, ½ D² Ĵ₁(0)(ξ, ξ)]`, a sum of total derivatives
(`nonempty_quadraticInfraredDivergence_feynmanGaugeFactorIntegrandSymbol`).  The integrand is
integrable on the Brillouin zone (`isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol`)
and smooth off its singular points (`contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol`).

**Three singular points** (tentative deviation from the source).  The source says that its
integrand `I(ℓ, ξ)` is singular at `ℓ = 0` and `ℓ = -ξ` only, and splits it pointwise as above.
The natural routing, which shifts the second channel below, breaks the pointwise cancellation,
and no routing is known with the singular points `{0, -ξ}` and the pointwise cancellation.  The
vertex of second order has products with internal lines at `ℓ + ξ` (the channel
`bareFeynmanGaugeFactorVertexAdd`, which also holds the contact term `D₀ᵀ 𝐇₂ D₀`) and products
with internal lines at `ℓ - ξ` (`bareFeynmanGaugeFactorVertexSub`).  Shifting the second channel
by `ℓ ↦ ℓ + ξ` moves its singular point to `-ξ`, but it adds
`½ (T_-(ℓ + ξ, ξ) - T_-(ℓ, ξ)) = ½ ξ · ∇T_-(ℓ, 0) + O(|ξ|²)` to the integrand.  `T_-(·, 0)` is
not constant: at `p = 0`, the products of the channel at `p' - p` vanish except
`-tr_f[s⁻² D₁* 𝐇₀ D₁']`, of order `a⁻²` with angular dependence, while the contact term that would
cancel it sits in the unshifted channel.  So `∫ (shifted - 𝓜) φ` is of order `|ξ|` for test
functions `φ` supported away from `0`, against the `O(|ξ|²)` that the outer fields force.  The
pointwise cancellation of the outer region holds for the integrand at the line of `0`-forms, so
the splitting is stated for it, with the third singular point `ℓ = ξ` (`K = {-1, 0, 1}`). -/
theorem nonempty_quadraticInfraredSplitting_feynmanGaugeFactorIntegrandSymbol :
    Nonempty (QuadraticInfraredSplitting (n := 3) {-1, 0, 1}
      (feynmanGaugeFactorIntegrandSymbol G.lieInput_of_compactSpace)) := by
  set hG := G.lieInput_of_compactSpace
  obtain ⟨r₁, hr₁, C₁, h₁⟩ := exists_norm_feynmanGaugeFactorIntegrandSymbol_le_inner hG
  obtain ⟨r₂, hr₂, C₂, h₂⟩ := exists_norm_iteratedFDeriv_feynmanGaugeFactorIntegrandSymbol_le hG
  obtain ⟨hdiv⟩ := nonempty_quadraticInfraredDivergence_feynmanGaugeFactorIntegrandSymbol hG
  set r := min (min r₁ r₂) π
  set C := max C₁ C₂
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) Real.pi_pos
  have hr₁' : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂' : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hC₁ : C₁ ≤ C := le_max_left _ _
  have hC₂ : C₂ ≤ C := le_max_right _ _
  -- on the Brillouin zone, `d(ℓ) = |ℓ|`
  have hd : ∀ ℓ ∈ EuclideanSpace.cube (Fin 4) π, ℓ ≠ 0 → 0 < momentumDist ℓ := fun ℓ hℓ hℓ0 ↦ by
    rw [momentumDist_of_mem_cube hℓ]
    exact norm_pos_iff.2 hℓ0
  refine ⟨.ofTaylor (r := r) (C := C) (s := 3) hr (by norm_num) ?_ ?_ ?_ ?_ ?_ hdiv⟩
  · -- the integrand is integrable on the zone at `0 < |ξ| ≤ π`
    intro ξ hξ hξr
    have hξc := EuclideanSpace.mem_cube_of_norm_le (hξr.trans (min_le_right _ _))
    exact (isInfiniteVolumeIntegrand_feynmanGaugeFactorIntegrandSymbol hG).integrableOn_cube
      (by norm_num) (hd ξ hξc (norm_pos_iff.1 hξ))
  · intro ξ hξ hξr ℓ hℓ hℓK
    refine (h₁ ξ hξ (hξr.trans hr₁') ℓ hℓ hℓK).trans ?_
    norm_num only [Nat.cast_ofNat, Real.rpow_one]
    gcongr
  · -- the regular pairs `(ℓ, η)` with `|η| < |ℓ|/2`
    intro ℓ hℓ η hη _
    have hreg : ∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (ℓ + k • η) := by
      intro k hk
      have hk : ‖k • η‖ ≤ ‖η‖ := by
        rw [norm_zsmul ℝ]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> norm_num
      have := momentumDist_sub_norm_le ℓ (k • η)
      rw [momentumDist_of_mem_cube hℓ] at this
      linarith [norm_nonneg η]
    exact ((contDiffAt_uncurry_feynmanGaugeFactorIntegrandSymbol hG hreg).comp η
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.2 le_top)
  · exact fun ℓ hℓ hℓ0 ↦ isBigO_feynmanGaugeFactorIntegrandSymbol_sq hG (hd ℓ hℓ hℓ0)
  · intro ℓ hℓ η hη hηr
    refine (h₂ ℓ hℓ η hη (hηr.trans hr₂')).trans ?_
    norm_num only [Nat.cast_ofNat]
    gcongr

end CoreLean.WilsonLoop
