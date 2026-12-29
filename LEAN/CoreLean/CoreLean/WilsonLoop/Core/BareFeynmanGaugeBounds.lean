module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeContDiff
public import CoreLean.WilsonLoop.Core.MomentumMonomial
public import CoreLean.WilsonLoop.Core.OneLoopSymbolBounds
public import CoreLean.WilsonLoop.Core.VertexSymbolsContinuous

/-!
# The bounds of the bubbles of the Feynman gauge and ghost families

Supplement `S-prop:bare-polarisation`, Step 2: the integrand of `B_F` (`S-eq:feynman-functional`)
and that of the ghost determinant are bubbles with the propagators `s(p')⁻¹` and `s(p' + p)⁻¹`,
`s = Σ_μ |e^{ip_μ} - 1|²` (`Del0`), and with vertices which are trigonometric polynomials in the
momenta.  Their singularities, at `p' ≡ 0` and `p' ≡ -p`, have degree `2`, and so at most `3`.

## Main statements

* `isContinuous_bareCovariantDerivativeSymbols`,
  `isContinuous_bareAdjointCovariantDerivativeSymbols`, `isContinuous_bareLevelHessianSymbols`,
  `isContinuous_bareFeynmanGaugeSymbols`, `isContinuous_bareGhostSymbols`: the symbols of the
  families of `D`, `Dᵀ`, `𝐇`, `𝐇 + D Dᵀ` and `Dᵀ D` along `b ↦ e^{ib}` are continuous
  (`VertexSymbols.IsContinuous`).
* `norm_toContinuousLinearMap_inv_Del0_smul_one_le`: the propagator `s(p)⁻¹ · 1` has operator norm
  at most `(π² / 4) d(p)⁻²`, `d` the distance to `2πℤ⁴` (`momentumDist`).
* `isBigO_oneLoopSymbol_inv_Del0_smul_one`: **the bubble with the propagator `s⁻¹ · 1` and
  continuous vertices has singularities of degree at most `s ≥ 2`** at `p' ≡ 0` and `p' ≡ -p`, on
  the regular pairs with `p` in a compact set of momenta `p ≢ 0`.

## Implementation notes

The continuity of the symbols is that of the module topology of the operators on the cells
(`LinearMap.ModuleTopology`), the case `n = 0` of their smoothness (`isContDiff_bareGhostSymbols`
and its siblings, through `VertexSymbols.IsContDiff.isContinuous`): no norm on `𝔤^c` enters, so
the sums and composites of the symbols are those of their definitions.  The bounds of the bubbles
are stated for any normed fields `V'`; at the use site `𝔤^c` carries the `L²` operator norm of the
matrices (`Matrix.Norms.L2Operator`), and the integrands, matrices of size `4`, the `L²` operator
norm.
-/

@[expose] public section

open Asymptotics Filter Set CoreLean.MomentumSymbols
open scoped Real LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The symbols of the families are continuous -/

section Continuous

/-- The lattice Laplacian `s(p) · 1` is continuous in the momentum. -/
theorem continuous_Del0_smul_one {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {c : V →ₗ[ℂ] W} :
    Continuous fun p : EuclideanSpace ℝ (Fin 4) ↦ (Del0 p.ofLp : ℂ) • c :=
  (Complex.continuous_ofReal.comp (continuous_Del0.comp (PiLp.continuous_ofLp 2 _))).smul
    continuous_const

/-- **The symbols of the covariant derivative along `b ↦ e^{ib}` are continuous**: the forward
difference `f(p')` is a stencil symbol, and the vertices are `e^{ip'_ν}` times constant maps. -/
theorem isContinuous_bareCovariantDerivativeSymbols :
    (bareCovariantDerivativeSymbols hG).IsContinuous :=
  (isContDiff_bareCovariantDerivativeSymbols hG (n := 0)).isContinuous

/-- **The symbols of the adjoint of the covariant derivative along `b ↦ e^{ib}` are continuous**:
the backward difference `f(p')^*` is a stencil symbol, and the vertices are exponentials times
constant maps. -/
theorem isContinuous_bareAdjointCovariantDerivativeSymbols :
    (bareAdjointCovariantDerivativeSymbols hG).IsContinuous :=
  (isContDiff_bareAdjointCovariantDerivativeSymbols hG (n := 0)).isContinuous

/-- **The symbols of the Hessian along `b ↦ e^{ib}` are continuous**: they are stencil symbols
and the symbols of the vertices of a bond-local stencil, trigonometric polynomials in the momenta
(`isContDiff_bareLevelHessianSymbols`). -/
theorem isContinuous_bareLevelHessianSymbols :
    (bareLevelHessianSymbols hG).IsContinuous :=
  (isContDiff_bareLevelHessianSymbols hG (n := 0)).isContinuous

/-- **The symbols of the Feynman gauge family `𝐇 + D Dᵀ` are continuous**. -/
theorem isContinuous_bareFeynmanGaugeSymbols : (bareFeynmanGaugeSymbols hG).IsContinuous :=
  (isContDiff_bareFeynmanGaugeSymbols hG (n := 0)).isContinuous

/-- **The symbols of the ghost family `Dᵀ D` are continuous**. -/
theorem isContinuous_bareGhostSymbols : (bareGhostSymbols hG).IsContinuous :=
  (isContDiff_bareGhostSymbols hG (n := 0)).isContinuous

end Continuous

/-! ### The bubbles with the propagator `s⁻¹ · 1` -/

section Bubble

open scoped Matrix.Norms.L2Operator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

/-- **The propagator `s(p)⁻¹ · 1` has a singularity of degree `2`**: its operator norm is at most
`(π² / 4) d(p)⁻²`, `d` the distance to `2πℤ⁴` (`inv_Del0_ofLp_le`). -/
theorem norm_toContinuousLinearMap_inv_Del0_smul_one_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖LinearMap.toContinuousLinearMap ((Del0 p.ofLp : ℂ)⁻¹ • (1 : Module.End ℂ W))‖ ≤
      π ^ 2 / 4 * momentumDist p ^ (-2 : ℝ) := by
  refine (LinearMap.norm_toContinuousLinearMap_smul_one_le _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Del0_nonneg _),
    Real.rpow_neg (momentumDist_nonneg p), Real.rpow_two]
  exact inv_Del0_ofLp_le p

/-- The propagator `s⁻¹ · 1` at the momentum `f(y)` is `O(d(f(y))⁻²)`, along every filter. -/
theorem isBigO_toContinuousLinearMap_inv_Del0_smul_one {α : Type*} (l : Filter α)
    (f : α → EuclideanSpace ℝ (Fin 4)) :
    (fun y ↦ LinearMap.toContinuousLinearMap ((Del0 (f y).ofLp : ℂ)⁻¹ • (1 : Module.End ℂ W)))
      =O[l] fun y ↦ momentumDist (f y) ^ (-2 : ℝ) :=
  IsBigO.of_bound (π ^ 2 / 4) <| Eventually.of_forall fun y ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)]
    exact norm_toContinuousLinearMap_inv_Del0_smul_one_le _

variable {E D V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite D] [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']

/-- **A bubble with the propagator `s⁻¹ · 1` and continuous vertices has singularities of degree
`2`** (Supplement `S-prop:bare-polarisation`, Step 2, the integrands of `B_F` and of the ghost
determinant): for vertex symbols `σ` continuous in the momenta, the one-loop integrand
`oneLoopSymbol (s⁻¹ · 1) σ.s₁ σ.s₁' σ.s₂` is `O(Σ_{k ∈ K} d(p' + kp)^{-s})` for `s ≥ 2` on the
regular pairs of the Brillouin zone with `p` in a compact set `L` of momenta `p ≢ 0`, whenever the
singular points `p' ≡ 0` and `p' ≡ -p` of the propagators are among those of `K`. -/
theorem isBigO_oneLoopSymbol_inv_Del0_smul_one {σ : VertexSymbols E D V' D V'}
    (hσ : σ.IsContinuous) {K : Finset ℤ} (h0 : 0 ∈ K) (h1 : 1 ∈ K) {s : ℝ} (hs : 2 ≤ s)
    {L : Set (EuclideanSpace ℝ (Fin 4))} (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      oneLoopSymbol (fun p' ↦ (Del0 p'.ofLp : ℂ)⁻¹ • 1) σ.s₁ σ.s₁' σ.s₂ x.1 x.2)
      =O[𝓟 (regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π)]
        fun x ↦ ∑ k ∈ K, momentumDist (x.1 + k • x.2) ^ (-s) := by
  have := Fintype.ofFinite D
  set S := regularPairs K L ∩ Prod.fst ⁻¹' EuclideanSpace.cube (Fin 4) π
  have hx' := isBigO_fst_one (ι := Fin 4) (S := S) inter_subset_right
  have hx := isBigO_snd_one (S := S) hL fun x hx ↦ hx.1.1
  have h₀ := isBigO_toContinuousLinearMap_inv_Del0_smul_one (W := D → V') (𝓟 S) Prod.fst
  have h₀' := isBigO_toContinuousLinearMap_inv_Del0_smul_one (W := D → V') (𝓟 S)
    fun x ↦ x.1 + x.2
  have h₁ := fun ν X ↦ hσ.isBigO_s₁ ν X hx' hx
  have h₁' := fun μ X ↦ hσ.isBigO_s₁' μ X (hx'.add hx) hx
  have h₂ := fun μ ν X ↦ hσ.isBigO_s₂ μ ν X hx' hx
  have h := isBigO_oneLoopSymbol (s₀ := fun p' ↦ (Del0 p'.ofLp : ℂ)⁻¹ • 1) (s₁ := σ.s₁)
    (s₁' := σ.s₁') (s₂ := σ.s₂) (x' := Prod.fst) (x := Prod.snd)
    (w₀ := fun x ↦ momentumDist x.1 ^ (-2 : ℝ)) (w₀' := fun x ↦ momentumDist (x.1 + x.2) ^ (-2 : ℝ))
    (w₁ := fun _ ↦ 1) (w₁' := fun _ ↦ 1) (w₂ := fun _ ↦ 1) h₀ h₀' h₁ h₁' h₂
  refine h.trans (IsBigO.add ?_ ?_)
  · simpa [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)] using
      ((isBigO_rpow_neg_momentumDist_sum h0 hs L).mono (principal_mono.2 inter_subset_left))
  · have hjk : ∀ p ∈ L, 0 < momentumDist (((0 : ℤ) - 1) • p) := fun p hp ↦ by
      simpa [momentumDist_neg] using hL₀ p hp
    simpa [Real.norm_of_nonneg (Real.rpow_nonneg (momentumDist_nonneg _) _)] using
      ((isBigO_rpow_neg_mul_rpow_neg_sum h0 h1 hs hs hL hjk).mono
        (principal_mono.2 inter_subset_left))

end Bubble

end CoreLean.WilsonLoop
