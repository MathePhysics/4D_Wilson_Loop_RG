module

public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble

/-!
# The integrand of the Feynman gauge functional `B_F`

Supplement `S-eq:feynman-functional` and `S-prop:bare-polarisation`, Step 2: the Feynman gauge
functional `B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)` has the one-loop integrand with symbol
`-½ 𝓜_{𝐇 + D Dᵀ} + 𝓜_{Dᵀ D}`, the trace formulas `oneLoopSymbol` of the Feynman gauge and ghost
families with the propagator `s(p')⁻¹ · 1`.  Its vertices are continuous, so it is an integrand of
`S-lem:infinite-volume` with singularities of degree at most `3` (in fact `2`).

The integrand of `-F_0` through the Feynman gauge determinant is this integrand plus that of the
factor `½ log det(1 + S_D 𝒲)` (`bareFeynmanGaugeIntegrandSymbol_eq_add`,
`Core/FeynmanGaugeFactorSplitting.lean`), and its integral is the polarisation `Ψ_F`
(`feynmanGaugeSymbol`, `Core/FeynmanGaugePolarisation.lean`).

## Main definitions

* `feynmanGaugeIntegrandSymbol hG`: the symbol `-½ 𝓜_{𝐇 + D Dᵀ} + 𝓜_{Dᵀ D}` of the one-loop
  integrand of `B_F`.

## Main statements

* `isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol`: it is an integrand of
  `S-lem:infinite-volume` of degree `3`.

## References

* Supplement `S-eq:feynman-functional`, `S-prop:bare-polarisation` (Step 2),
  `S-lem:infinite-volume`.
-/

@[expose] public section

open CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbol of the one-loop integrand of the Feynman gauge functional** (Supplement
`S-eq:feynman-functional`, `B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)`, and
`S-prop:bare-polarisation`, Step 2): `-½ 𝓜_{𝐇 + D Dᵀ} + 𝓜_{Dᵀ D}`, the trace formulas
`oneLoopSymbol` of the Feynman gauge and ghost families with the propagator `s(p')⁻¹ · 1`. -/
def feynmanGaugeIntegrandSymbol (p' p : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1)
      (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁'
      (bareFeynmanGaugeSymbols hG).s₂ p' p +
    oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
      (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂ p' p

/-- The integrand of `B_F` as a combination of one-loop integrands, as functions. -/
theorem feynmanGaugeIntegrandSymbol_eq :
    feynmanGaugeIntegrandSymbol hG =
      (-1 / 2 : ℝ) • oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1)
          (bareFeynmanGaugeSymbols hG).s₁ (bareFeynmanGaugeSymbols hG).s₁'
          (bareFeynmanGaugeSymbols hG).s₂ +
        oneLoopSymbol (fun p' ↦ ((Del0 p'.ofLp : ℂ))⁻¹ • 1) (bareGhostSymbols hG).s₁
          (bareGhostSymbols hG).s₁' (bareGhostSymbols hG).s₂ :=
  rfl

/-- **The integrand of `B_F` has singularities of degree at most `3`** (in fact `2`): it is a
combination of one-loop integrands of continuous vertex symbols with the propagator `s⁻¹ · 1`
(`VertexSymbols.IsContinuous.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one`). -/
theorem isInfiniteVolumeIntegrand_feynmanGaugeIntegrandSymbol :
    IsInfiniteVolumeIntegrand {-1, 0, 1} 3 (feynmanGaugeIntegrandSymbol hG) := by
  have hF := (isContinuous_bareFeynmanGaugeSymbols hG)
    |>.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one
  have hΓ := (isContinuous_bareGhostSymbols hG)
    |>.isInfiniteVolumeIntegrand_oneLoopSymbol_inv_Del0_smul_one
  exact (((hF.const_smul (-1 / 2 : ℝ)).add hΓ).mono (by decide)).mono_degree (by norm_num)

end CoreLean.WilsonLoop
