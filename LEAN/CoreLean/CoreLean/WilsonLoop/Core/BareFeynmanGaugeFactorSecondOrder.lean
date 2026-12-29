module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorContDiff
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorZeroMomentum
public import CoreLean.WilsonLoop.Core.HessianDefectVertexFamily

/-!
# The factor family to the second order at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2: "`I_lin = θ₁(ℓ, ξ)[b̂, Ĵ₁(ξ)]` … `Ĵ₁(ξ) = O(|ξ|²)`
… `I_quad = O(|ξ|⁴)`": the derivative in `ξ` at `ξ = 0` of the one-loop integrand of the factor
family `1 + S_D 𝒲` vanishes at each `ℓ ≢ 0`.  With the propagator `1` the integrand is the tadpole
of the vertex of second order minus the bubble of the vertices of first order
(`oneLoopSymbol_one`):

* the vertices of first order vanish at `ξ = 0`
  (`vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`) and are smooth there, so the
  bubble, a product of two of them, has the derivative `0` in `ξ` at `ξ = 0`
  (`weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`);
* the vertex of second order has the derivative `0` in `ξ` at `ξ = 0`, since the symbols of
  `𝐇 D` vanish to the second order at zero external momentum
  (`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`), and the other factors of
  the factor family are smooth off `2πℤ⁴`; so has the tadpole
  (`weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`).

## Main statements

* `vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`: the symbols of `𝐇 D`
  vanish to the second order at zero external momentum, from the symbol form of
  `S-eq:hessian-defect` (`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`).
* `bareSchurHessianSymbols_f₀_eventuallyEq`: near a momentum off `2πℤ⁴` the symbol at the field
  `0` of `𝐇_S` is that of `𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`.
* `vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp`,
  `vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`: so do those of
  `𝐇_S D` and of the factor family, off `2πℤ⁴`.
* `weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`,
  `weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`: the tadpole and
  the bubble of the factor family have the derivative `0` in `ξ` at `ξ = 0`.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:hessian-defect`.
-/

@[expose] public section

open Filter
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CoreLean.MomentumSymbols EuclideanSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The symbols of `𝐇 D` vanish to the second order at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`"; `S-eq:hessian-defect`):
at every internal momentum `p'`, the symbols of the vertices of `𝐇 D` vanish at `p = 0`
(`vanishesAtZeroMomentum_bareLevelHessianSymbols_comp`) together with their derivative in `p`.

By `S-eq:hessian-defect`, `𝐇(U) D_U = 𝒩_U(J(U)) = ½ ⁅J(U), ·⁆ ∘ (D_U + 2ι)`
(`levelHessian_comp_covariantDerivative_eq_lieL2`), so the symbols of `𝐇 D` are those of the
bracket with the current after `D + 2ι`
(`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`).  The current vanishes at
`U = 1`, its part of first order `J₁ = 𝐇₀ b` has the symbol `𝐇₀(p) = O(|p|²)` at the plane waves
of momentum `p`, and its part of second order vanishes on two fields along the same direction
`X` (`bareCurrentBracketSymbols`); so the composite vanishes to the second order
(`vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols_comp`).  In the
source the term of `J₂` is removed by `Tr ad = 0` after the sum over the directions; here each
vertex carries a single direction `X`, on which `J₂` vanishes already. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareLevelHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
  rw [bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols]
  exact vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols_comp hG p'

/-- **Near a momentum off `2πℤ⁴` the symbol at the field `0` of `𝐇_S` is that of
`𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`**: both vanish there (`hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`),
`2πℤ⁴` being closed. -/
theorem bareSchurHessianSymbols_f₀_eventuallyEq {p' : EuclideanSpace ℝ (Fin 4)}
    (hp : p' ∉ cubicLattice (Fin 4) π) :
    (bareSchurHessianSymbols hG).f₀ =ᶠ[𝓝 p'] (bareLevelHessianSymbols hG -
      (bareLevelHessianSymbols hG).comp (bareSchurInternalLineSymbols hG)).f₀ := by
  filter_upwards [isClosed_cubicLattice.isOpen_compl.mem_nhds hp] with q hq
  rw [bareSchurHessianSymbols_f₀, VertexSymbols.sub_f₀, Pi.sub_apply, VertexSymbols.comp_f₀,
    bareLevelHessianSymbols_f₀,
    hessianSymbol_comp_bareSchurInternalLineSymbols_f₀ hG (ofReal_Del0_ofLp_ne_zero hq)]
  exact (sub_self (hessianSymbol hG q)).symm

/-- **The symbols of `𝐇_S D` vanish to the second order at zero external momentum** off
`2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2): `𝐇_S D = 𝐇 D - 𝐇 (Π h_⊥⁻¹ Π 𝐇 D)` near
`p'`, both terms ending with `𝐇 D`, whose symbols vanish to the second order
(`vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp`), with factors smooth off
`2πℤ⁴` on the left; the symbol `0` of `𝐇_S` at the field `0` is `𝐇₀ - 𝐇₀ Π s⁻¹ Π 𝐇₀` on the open
set off `2πℤ⁴` (`hessianSymbol_comp_bareSchurInternalLineSymbols_f₀`).

The same chain with the parts of second order is
`exists_hasSecondOrderPartAtZeroMomentum_bareSchurHessianSymbols_comp`, which gives this statement
again.  This one is kept, with its proof: it needs the symbols of the factors `C¹` only, and the
statements of first order of this file (the derivative `0` of the tadpole) come before the
calculus of the parts of second order in the import order. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ((bareSchurHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
  have hHD := vanishesToSecondOrderAtZeroMomentum_bareLevelHessianSymbols_comp hG p'
  have hH := (isContDiff_bareLevelHessianSymbols (n := 1) hG).isContDiffOff
    (cubicLattice (Fin 4) π)
  have hR := isContDiffOff_bareOneSubCosetRangeProjSymbols (n := 1) hG
  have hID : ((bareSchurInternalLineSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).VanishesToSecondOrderAtZeroMomentum p' := by
    rw [bareSchurInternalLineSymbols, VertexSymbols.comp_assoc, VertexSymbols.comp_assoc,
      VertexSymbols.comp_assoc]
    exact ((hHD.comp_left hR hp).comp_left (isContDiffOff_bareCosetFeynmanInverseSymbols hG)
      hp).comp_left hR hp
  rw [bareSchurHessianSymbols]
  refine VertexSymbols.VanishesToSecondOrderAtZeroMomentum.withSymbolZero_comp ?_
    (bareSchurHessianSymbols_f₀_eventuallyEq hG hp)
  rw [VertexSymbols.sub_comp, VertexSymbols.comp_assoc]
  exact hHD.sub (hID.comp_left hH hp)

/-- **The symbols of the factor family vanish to the second order at zero external momentum**
off `2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2): those of `Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`, which
end with `𝐇_S D` (`vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp`), with
factors smooth off `2πℤ⁴` on the left. -/
theorem vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ((bareGhostInverseSymbols hG).comp ((bareGhostInverseSymbols hG).comp
      ((bareAdjointCovariantDerivativeSymbols hG).comp ((bareSchurHessianSymbols hG).comp
        (bareCovariantDerivativeSymbols hG))))).VanishesToSecondOrderAtZeroMomentum p' :=
  (((vanishesToSecondOrderAtZeroMomentum_bareSchurHessianSymbols_comp hG hp).comp_left
    ((isContDiff_bareAdjointCovariantDerivativeSymbols hG).isContDiffOff _) hp).comp_left
    (isContDiffOff_bareGhostInverseSymbols hG) hp).comp_left
    (isContDiffOff_bareGhostInverseSymbols hG) hp

/-- **The tadpole of the factor family has the derivative `0` in `ξ` at `ξ = 0`** off `2πℤ⁴`
(Supplement `S-prop:bare-polarisation`, Step 2): its vertex of second order has
(`vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`). -/
theorem weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasZeroFDerivAt ℂ
      (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorSymbols hG).s₂ p') 0 := by
  rw [bareFeynmanGaugeFactorSymbols_s₂]
  exact weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator
    (vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG
      hp).weaklyHasZeroFDerivAt_s₂

/-- **The bubble of the factor family has the derivative `0` in `ξ` at `ξ = 0`** off `2πℤ⁴`
(Supplement `S-prop:bare-polarisation`, Step 2): its vertices of first order vanish at `ξ = 0`
(`vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`) and are smooth there
(`isContDiffOff_bareFeynmanGaugeFactorSymbols`). -/
theorem weaklyHasZeroFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasZeroFDerivAt ℂ (oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁' p') 0 := by
  have h := vanishesAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG
    (ofReal_Del0_ofLp_ne_zero hp)
  refine VertexSymbols.IsContDiffOff.weaklyHasZeroFDerivAt_oneLoopBubbleNumerator
      (isContDiffOff_bareFeynmanGaugeFactorSymbols hG) hp (fun ν X ↦ ?_) fun μ X ↦ ?_
  · rw [bareFeynmanGaugeFactorSymbols_s₁]
    exact h.s₁ ν X
  · rw [bareFeynmanGaugeFactorSymbols_s₁']
    exact h.s₁' μ X

end CoreLean.WilsonLoop
