module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeVertices
public import CoreLean.WilsonLoop.Core.HessianCovariantDerivativeConstantField
public import CoreLean.WilsonLoop.Core.LaplacianSymbolSecondDiff
public import CoreLean.WilsonLoop.Core.OneLoopSymbol

/-!
# The factor family at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2: "Since `J₀ = 0`, `I` is the integrand of
`½ Tr(S_D D₀ᵀ 𝒩₀(J₂))` plus `I_lin + I_quad` … the term of `J₂` vanishes for every `ℓ`."  At the
external momentum `ξ = 0` the vertices of the factor family `1 + S_D 𝒲`, `𝒲 = Dᵀ 𝐇_S D`, vanish,
so that the one-loop integrand of the factor family vanishes at `ξ = 0`.

The vertices of `𝐇_S D` at `p = 0` are the derivatives of `𝐇_S(U) D_U` at the constant fields
along one direction of `𝔤`, which are flat: there `𝐇(U) D_U = 0`
(`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`), and `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` vanishes
on the gradients with it.  The symbol of `𝐇_S` at `0` is `0`, which is
`𝐇₀ - 𝐇₀ Π s⁻¹ Π 𝐇₀ = 0` off the lattice `2π ℤ⁴`
(`hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`): `𝐇₀` is `s` times the projection `Π`
onto the coclosed `1`-forms.

## Main statements

* `hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`: `𝐇₀ Π s⁻¹ Π 𝐇₀ = 𝐇₀`.
* `vanishesAtZeroMomentum_bareSchurHessianSymbols_comp`: the symbols of `𝐇_S D` vanish at zero
  external momentum.
* `oneLoopSymbol_bareFeynmanGaugeFactorSymbols_zero_right`: the one-loop integrand of the factor
  family vanishes at zero external momentum.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`.
-/

@[expose] public section

open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CoreLean.MomentumSymbols

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The internal lines of the Schur Hessian act as `1` after `𝐇₀`** (Supplement
`S-prop:bare-polarisation`, Step 2, at `U = 1`: `𝐇_S(1) = 0`): off the lattice `2π ℤ⁴`,
`𝐇₀ Π s⁻¹ Π 𝐇₀ = 𝐇₀`, as `𝐇₀ Π = 𝐇₀`, `Π 𝐇₀ = 𝐇₀` and `s⁻¹ 𝐇₀ = Π`
(`hessianSymbol_comp_gradientProjSymbol`, `inv_smul_hessianSymbol`). -/
theorem hessianSymbol_comp_bareSchurInternalLineSymbols_f₀ {p' : EuclideanSpace ℝ (Fin 4)}
    (hp : (Del0 p'.ofLp : ℂ) ≠ 0) :
    hessianSymbol hG p' ∘ₗ (bareSchurInternalLineSymbols hG).f₀ p' = hessianSymbol hG p' := by
  have hl : hessianSymbol hG p' ∘ₗ (1 - gradientProjSymbol hG p') = hessianSymbol hG p' := by
    rw [LinearMap.comp_sub, hessianSymbol_comp_gradientProjSymbol, sub_zero,
      Module.End.one_eq_id, LinearMap.comp_id]
  have hr : (1 - gradientProjSymbol hG p') ∘ₗ hessianSymbol hG p' = hessianSymbol hG p' := by
    rw [LinearMap.sub_comp, gradientProjSymbol_comp_hessianSymbol, sub_zero,
      Module.End.one_eq_id, LinearMap.id_comp]
  rw [bareSchurInternalLineSymbols_f₀,
    bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol, ← LinearMap.comp_assoc, hl,
    hr, LinearMap.smul_comp, Module.End.one_eq_id, LinearMap.id_comp,
    inv_smul_hessianSymbol hG hp, hl]

/-- **The symbols of `𝐇_S D` vanish at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2): off the lattice `2π ℤ⁴`, `𝐇_S D = 𝐇 D - 𝐇 (Π h_⊥⁻¹ Π 𝐇 D)`
with both terms ending with `𝐇 D`, whose symbols vanish at zero external momentum
(`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`), and the symbol `0` of `𝐇_S` at `0` is
`𝐇₀ - 𝐇₀ Π s⁻¹ Π 𝐇₀` (`hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`). -/
theorem vanishesAtZeroMomentum_bareSchurHessianSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : (Del0 p'.ofLp : ℂ) ≠ 0) :
    ((bareSchurHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesAtZeroMomentum p' := by
  have hHD := vanishesAtZeroMomentum_bareLevelHessianSymbols_comp hG p'
  have hID : ((bareSchurInternalLineSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesAtZeroMomentum p' := by
    rw [bareSchurInternalLineSymbols, VertexSymbols.comp_assoc, VertexSymbols.comp_assoc,
      VertexSymbols.comp_assoc]
    exact ((hHD.comp_left _).comp_left _).comp_left _
  rw [bareSchurHessianSymbols]
  refine VertexSymbols.VanishesAtZeroMomentum.withSymbolZero_comp ?_ ?_
  · rw [VertexSymbols.sub_comp, VertexSymbols.comp_assoc]
    exact hHD.sub (hID.comp_left _)
  · rw [VertexSymbols.sub_f₀, Pi.sub_apply, VertexSymbols.comp_f₀, bareLevelHessianSymbols_f₀,
      hessianSymbol_comp_bareSchurInternalLineSymbols_f₀ hG hp, sub_self, Pi.zero_apply]

/-- **The vertices of the factor family vanish at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2): off the lattice `2π ℤ⁴`, the symbols of
`Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` vanish at zero external momentum, as they end with `𝐇_S D`
(`vanishesAtZeroMomentum_bareSchurHessianSymbols_comp`), and the vertices of the factor family are
theirs. -/
theorem vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : (Del0 p'.ofLp : ℂ) ≠ 0) :
    ((bareGhostInverseSymbols hG).comp ((bareGhostInverseSymbols hG).comp
      ((bareAdjointCovariantDerivativeSymbols hG).comp ((bareSchurHessianSymbols hG).comp
        (bareCovariantDerivativeSymbols hG))))).VanishesAtZeroMomentum p' :=
  (((vanishesAtZeroMomentum_bareSchurHessianSymbols_comp hG hp).comp_left _).comp_left
    _).comp_left _

/-- **The one-loop integrand of the factor family vanishes at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2): off the lattice `2π ℤ⁴`, the tadpole and the bubble of the
vertices of the factor family at `p = 0` vanish with them
(`vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`). -/
theorem oneLoopSymbol_bareFeynmanGaugeFactorSymbols_zero_right
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : (Del0 p'.ofLp : ℂ) ≠ 0) :
    oneLoopSymbol (fun _ ↦ 1) (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁' (bareFeynmanGaugeFactorSymbols hG).s₂ p' 0 = 0 := by
  have h := vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG hp
  have h₁ (ν X) : (bareFeynmanGaugeFactorSymbols hG).s₁ p' 0 ν X = 0 := by
    rw [bareFeynmanGaugeFactorSymbols_s₁]
    exact h.s₁ ν X
  have h₂ (μ ν X) : (bareFeynmanGaugeFactorSymbols hG).s₂ p' 0 μ ν X = 0 := by
    rw [bareFeynmanGaugeFactorSymbols_s₂]
    exact h.s₂ μ ν X
  ext μ ν
  simp only [oneLoopSymbol, Matrix.of_apply, h₁, h₂, mul_zero, map_zero, sub_self,
    Finset.sum_const_zero, Matrix.zero_apply]

end CoreLean.WilsonLoop
