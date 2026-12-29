module

public import CoreLean.WilsonLoop.Core.AliasGaugeParameter
public import CoreLean.WilsonLoop.Core.BondDivergence
public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.GaugeParameterSymbol

/-!
# The divergence and the gauge parameter of the torus in the covariant setting at `U = 1`

The divergence `bondDivergence` of the torus and the symbol `fibrePotential` of the gauge parameter
are the values at the trivial configuration of the covariant objects: upstream's `D^*_U`
(`Ds1`), its compression to the `𝔤`-valued forms (`covariantDivergence`), and the multiplier
`gaugeParameterSymbol` of the gauge parameter on the plane waves.

## Main statements

* `Ds1_one_eq_smul_bondDivergence`: `D^*_1 A = a⁻¹ ∂^*A` at the spacing `a`.
* `ofLp_covariantDivergence_one`: the same for the `𝔤`-valued forms.
* `fibrePotential_d1sym`: `fibrePotential` at the gradient symbol is `gaugeParameterSymbol`.

## References

* Core `def:differences`(i), `def:symbols`; Supplement `S-sec:symbols`, `S-lem:gauge-parameter`.
-/

@[expose] public section

open Finset CoreLean.MomentumMinimal CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ}

/-- **Upstream's divergence at `U = 1`** is the divergence of the torus at the spacing `a`: on the
matrix-valued forms `D^*_1 A = a⁻¹ ∂^*A` (Core `def:differences`(i)). -/
theorem Ds1_one_eq_smul_bondDivergence (a : ℂ) (A : Form1 N n) :
    Ds1 a 1 A = a⁻¹ • bondDivergence (Matrix (Fin N) (Fin N) ℂ) fun b ↦ A b.1 b.2 := by
  funext x
  simp only [Ds1, Dbw_one, Pi.smul_apply, bondDivergence_apply, smul_sum]
  rfl

/-- **The divergence of the `𝔤`-valued forms at `U = 1`** is the divergence of the torus at the
spacing `a` (Core `def:differences`(i)). -/
theorem ofLp_covariantDivergence_one [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    (a : ℝ) (A : GaugeGroup.LieSpace.L2 hG (Fin 4 × Site n)) :
    (covariantDivergence hG 1 (a : ℂ) A).ofLp =
      a⁻¹ • bondDivergence (GaugeGroup.LieSpace hG) A.ofLp := by
  have h1 : LatticeKappa.IsGField G (1 : Config N n) := fun _ _ ↦ G.carrier.one_mem
  funext x
  rw [ofLp_covariantDivergence_apply hG h1 a A x, Pi.smul_apply, bondDivergence_apply]
  refine congrArg _ (sum_congr rfl fun μ _ ↦ congrArg (· - A.ofLp (μ, x)) ?_)
  exact DFunLike.congr_fun
    (congrArg LinearIsometryEquiv.symm (GaugeGroup.LieSpace.adIsometry_one (hG := hG))) _

/-- **`fibrePotential` at the gradient symbol of a momentum** is the multiplier
`gaugeParameterSymbol` of the gauge parameter at the spacing `1` (Supplement `S-sec:symbols`,
`S-lem:gauge-parameter`), also at the periods, where both vanish. -/
theorem fibrePotential_d1sym (p : EuclideanSpace ℝ (Fin 4)) (Y : Fin 4 → ℂ) :
    fibrePotential (d1sym p.ofLp) Y = ∑ μ, gaugeParameterSymbol 1 p μ * Y μ := by
  simp only [fibrePotential, nsq_d1sym, ip, gaugeParameterSymbol, sum_div]
  exact sum_congr rfl fun μ _ ↦ by rw [Complex.star_def]; ring

end CoreLean.WilsonLoop
