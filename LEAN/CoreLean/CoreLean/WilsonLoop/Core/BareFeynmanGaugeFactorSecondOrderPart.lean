module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorQuadratic
public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorSecondOrder
public import CoreLean.WilsonLoop.Core.CovariantDivergenceHessianConstantField
public import CoreLean.WilsonLoop.Core.HessianSymbolQuadraticPart
public import CoreLean.WilsonLoop.Core.VertexSymbolsSecondOrderPart

/-!
# The part of second order of the factor family at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 3: the part of second order in the external momentum
`ξ` of the one-loop integrand of the factor `½ log det(1 + S_D 𝒲)`, at a fixed loop momentum
`ℓ ≢ 0`, is half the tadpole of the factor family with the current replaced by the constant
bracket of symbol `k(ξ) = ½ D² 𝐇₀(0)(ξ, ξ)` (`bareQuadraticTadpole`).

The factor family is `1 + A 𝐇_S D` with `A = (Dᵀ D)⁻² Dᵀ`, and near a fibre off `2πℤ⁴`
`𝐇_S D = 𝒩 - 𝐇 M 𝒩`, `𝒩 = 𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)`, `M = Π h_⊥⁻¹ Π`.  The symbols of the bracket
with the current vanish to the second order at zero external momentum, with the part of second
order the bracket with `D² 𝐇₀(0)` (`hasSecondOrderPartAtZeroMomentum_bareCurrentBracketSymbols`).
By the Leibniz rules of the parts of second order
(`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left`, `.comp_right`):

* the vertices of `A 𝒩` have the parts of second order in which one field is in the current and
  the other in `A` or in `D + 2ι` at zero external momentum, the vertices of
  `bareQuadraticVertexSymbols`;
* the term `A 𝐇 M 𝒩` has none: the symbols of `A 𝐇` vanish at zero external momentum
  (`vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp`, from
  `vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp`: `D_Uᵀ 𝐇(U) = 0` at the
  constant fields along one direction, which are flat);
* the bubble, a product of two vertices of first order, has none.

## Main statements

* `hasSecondOrderPartAtZeroMomentum_bareCurrentBracketSymbols`,
  `hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp`: the parts of second order of
  the bracket with the current and of `𝐇 D`.
* `vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp`: the symbols of
  `(Dᵀ D)⁻² Dᵀ 𝐇` vanish at zero external momentum.
* `exists_hasSecondOrderPartAtZeroMomentum_bareSchurHessianSymbols_comp`: the symbols of `𝐇_S D`
  have the parts of second order of those of `(𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇) D`.
* `hasSecondOrderPartAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`: those of the factor
  family, the vertices of the factor family at a constant bracket.
* `weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols`,
  `weaklyHasSecondFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols`: the second
  derivatives in `ξ` at `ξ = 0` of the tadpole and of the bubble of the factor family.

## References

* Supplement `S-prop:bare-polarisation`, Steps 2 and 3.
-/

@[expose] public section

open Filter
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CoreLean.MomentumSymbols EuclideanSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The bracket with the current -/

/-- **The bracket with a current whose coefficients have a second derivative**:
`bondBracketSymbol` is linear in the coefficients. -/
theorem weaklyHasSecondFDerivAt_bondBracketSymbol {c : EuclideanSpace ℝ (Fin 4) →
    Matrix (Fin 4) (Fin 4) ℂ} {T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →
    Matrix (Fin 4) (Fin 4) ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hc : WeaklyHasSecondFDerivAt ℂ c T x) (ν : Fin 4) (X : LieSpace hG) :
    WeaklyHasSecondFDerivAt ℂ (fun p ↦ bondBracketSymbol hG (c p) ν X)
      (fun u v ↦ bondBracketSymbol hG (T u v) ν X) x :=
  WeaklyHasSecondFDerivAt.sum fun μ _ ↦
    (hc.map (Matrix.entryLinearMap ℂ ℂ μ ν)).smul_const _

/-- **The parts of second order of the symbols of the bracket family `b ↦ ½ ⁅J(e^{ib}), ·⁆`**
(Supplement `S-prop:bare-polarisation`, Steps 2 and 3: "`Ĵ₁(ξ) = 𝐇₀(ξ) b̂ = O(|ξ|²)`"), at every
fibre: half the bracket with the second derivative at `0` of the scalar symbol `𝐇₀(±p)` of the
Hessian, at the plane waves and at their conjugates alike. -/
theorem hasSecondOrderPartAtZeroMomentum_bareCurrentBracketSymbols
    (p' : EuclideanSpace ℝ (Fin 4)) :
    (bareCurrentBracketSymbols hG).HasSecondOrderPartAtZeroMomentum p'
      (fun u v ν X ↦ (2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) ν X)
      (fun u v μ X ↦ (2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) μ X)
      0 where
  toVanishesToSecondOrderAtZeroMomentum :=
    vanishesToSecondOrderAtZeroMomentum_bareCurrentBracketSymbols hG p'
  weaklyHasSecondFDerivAt_s₁ ν X := (weaklyHasSecondFDerivAt_bondBracketSymbol hG
    weaklyHasSecondFDerivAt_scalarStencilSymbol_hessShift_hessCoeff ν X).const_smul _
  weaklyHasSecondFDerivAt_s₁' μ X := (weaklyHasSecondFDerivAt_bondBracketSymbol hG
    weaklyHasSecondFDerivAt_scalarStencilSymbol_hessShift_hessCoeff.comp_neg μ X).const_smul _
  weaklyHasSecondFDerivAt_s₂ _ _ _ := weaklyHasSecondFDerivAt_const 0

/-- **The parts of second order of the symbols of `𝐇 D`** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3; `S-eq:hessian-defect`), at every fibre `p'`: with
`𝐇 D = ½ ⁅J, ·⁆ ∘ (D + 2ι)` (`bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols`) and
`B_ν[X] = ½ ⁅D² 𝐇₀(0) e_ν X, ·⁆` the part of second order of the bracket with the current,

* `B_ν[X] (D + 2ι)₀(p')` at the first order;
* `B_μ[X] (D + 2ι)₁(p', 0)_ν[X] + B_ν[X] (D + 2ι)₁'(p', 0)_μ[X]` at the second:

one field in the current, the other in `D + 2ι` at zero external momentum
(`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_right`). -/
theorem hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareLevelHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).HasSecondOrderPartAtZeroMomentum p'
      (fun u v ν X ↦ ((2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) ν X) ∘ₗ
        (bareCovariantEndSumSymbols hG).f₀ p')
      (fun u v μ X ↦ ((2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) μ X) ∘ₗ
        (bareCovariantEndSumSymbols hG).f₀ p')
      (fun u v μ ν X ↦
        ((2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) μ X) ∘ₗ
          (bareCovariantEndSumSymbols hG).s₁ p' 0 ν X +
        ((2 : ℂ)⁻¹ • bondBracketSymbol hG (hessianSymbolSecondFDeriv u v) ν X) ∘ₗ
          (bareCovariantEndSumSymbols hG).s₁' p' 0 μ X) := by
  have hJ := hasSecondOrderPartAtZeroMomentum_bareCurrentBracketSymbols hG p'
  rw [bareLevelHessianSymbols_comp_bareCovariantDerivativeSymbols]
  refine (hJ.comp_right rfl (fun ν X ↦ hJ.weaklyHasZeroFDerivAt_s₁ ν X)
    (fun ν X ↦ hJ.weaklyHasSecondFDerivAt_s₁ ν X) (fun μ X ↦ hJ.weaklyHasZeroFDerivAt_s₁' μ X)
    (fun μ X ↦ hJ.weaklyHasSecondFDerivAt_s₁' μ X)
    ((isContDiff_bareCovariantEndSumSymbols hG).isContDiffOff ∅) (Set.notMem_empty p')).congr
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) fun u v μ ν X ↦ ?_
  simp only [Pi.zero_apply, LinearMap.zero_comp, zero_add]

/-! ### The factor family -/

/-- **The symbols of `(Dᵀ D)⁻² Dᵀ 𝐇` vanish at zero external momentum** (Supplement
`S-prop:bare-polarisation`, Step 3): those of `Dᵀ 𝐇` do
(`vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp`). -/
theorem vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp
    (p' : EuclideanSpace ℝ (Fin 4)) :
    ((bareGhostInverseSqAdjointSymbols hG).comp
      (bareLevelHessianSymbols hG)).VanishesAtZeroMomentum p' := by
  have h := ((vanishesAtZeroMomentum_bareAdjointCovariantDerivativeSymbols_comp hG p').comp_left
    (bareGhostInverseSymbols hG)).comp_left (bareGhostInverseSymbols hG)
  rw [← VertexSymbols.comp_assoc _ (bareAdjointCovariantDerivativeSymbols hG),
    ← VertexSymbols.comp_assoc] at h
  exact h

/-- **The symbols of `Π h_⊥⁻¹ Π 𝐇 D` have parts of second order at zero external momentum** off
`2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2): the internal line `M = Π h_⊥⁻¹ Π 𝐇` ends
with `𝐇 D` (`hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp`), with factors
smooth off `2πℤ⁴` on the left.  The parts are not made explicit: they do not enter the part of
second order of the factor family. -/
theorem exists_hasSecondOrderPartAtZeroMomentum_bareSchurInternalLineSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ∃ M₁ M₁' M₂, ((bareSchurInternalLineSymbols hG).comp
      (bareCovariantDerivativeSymbols hG)).HasSecondOrderPartAtZeroMomentum p' M₁ M₁' M₂ := by
  have hR := isContDiffOff_bareOneSubCosetRangeProjSymbols (n := 2) hG
  obtain ⟨_, _, _, h₁⟩ :=
    (hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp hG p').exists_comp_left hR hp
  obtain ⟨_, _, _, h₂⟩ :=
    h₁.exists_comp_left (isContDiffOff_bareCosetFeynmanInverseSymbols hG) hp
  rw [bareSchurInternalLineSymbols, VertexSymbols.comp_assoc, VertexSymbols.comp_assoc,
    VertexSymbols.comp_assoc]
  exact h₂.exists_comp_left hR hp

/-- **The parts of second order of the symbols of `𝐇_S D`** off `2πℤ⁴` (Supplement
`S-prop:bare-polarisation`, Step 2): they are those of `(𝐇 - 𝐇 M) D = 𝒩 - 𝐇 (M 𝒩)`, `𝒩 = 𝐇 D` and
`M = Π h_⊥⁻¹ Π 𝐇`, a difference of families which end with `𝒩`
(`exists_hasSecondOrderPartAtZeroMomentum_bareSchurInternalLineSymbols_comp`): the symbol at the
field `0` of `𝐇_S` is that of `𝐇 - 𝐇 M` near a momentum off `2πℤ⁴`
(`bareSchurHessianSymbols_f₀_eventuallyEq`,
`VertexSymbols.HasSecondOrderPartAtZeroMomentum.withSymbolZero_comp`). -/
theorem exists_hasSecondOrderPartAtZeroMomentum_bareSchurHessianSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ∃ t₁ t₁' t₂,
      ((bareLevelHessianSymbols hG -
        (bareLevelHessianSymbols hG).comp (bareSchurInternalLineSymbols hG)).comp
          (bareCovariantDerivativeSymbols hG)).HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂ ∧
      ((bareSchurHessianSymbols hG).comp
        (bareCovariantDerivativeSymbols hG)).HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂ := by
  obtain ⟨M₁, M₁', M₂, hID⟩ :=
    exists_hasSecondOrderPartAtZeroMomentum_bareSchurInternalLineSymbols_comp hG hp
  have hsub := (hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp hG p').sub
    (hID.comp_left ((isContDiff_bareLevelHessianSymbols (n := 2) hG).isContDiffOff
      (cubicLattice (Fin 4) π)) hp)
  rw [← VertexSymbols.comp_assoc, ← VertexSymbols.sub_comp] at hsub
  refine ⟨_, _, _, hsub, ?_⟩
  rw [bareSchurHessianSymbols]
  exact hsub.withSymbolZero_comp (bareSchurHessianSymbols_f₀_eventuallyEq hG hp)

/-- **The parts of second order of the symbols of the factor family are the vertices of the
factor family at the constant bracket `D² 𝐇₀(0)`** (Supplement `S-prop:bare-polarisation`,
Step 3: "the `|ξ|²`-coefficient … is `θ₁(ℓ, 0)[b̂, j]`, the integrand for a constant background
and a constant `j`"), off `2πℤ⁴`: the symbols of `A 𝐇_S D`, `A = (Dᵀ D)⁻² Dᵀ`, have at zero
external momentum the parts of second order

* `(A B_ν[X] (D + 2ι))₀(p')` at the first order;
* `(A B_ν[X] (D + 2ι))₁'(p', 0)_μ[X] + (A B_μ[X] (D + 2ι))₁(p', 0)_ν[X]` at the second,

`B_ν[X] = ½ ⁅D² 𝐇₀(0) e_ν X, ·⁆` the constant bracket, that is the symbols of
`bareQuadraticVertexSymbols`: one field in the current, the other in `A` or in `D + 2ι` at zero
external momentum.

The parts of `A 𝐇_S D` are those of `A (𝐇 - 𝐇 M) D`
(`exists_hasSecondOrderPartAtZeroMomentum_bareSchurHessianSymbols_comp`,
`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left_congr`), and
`A (𝐇 - 𝐇 M) D = A 𝒩 - (A 𝐇) (M 𝒩)` with `𝒩 = 𝐇 D` and `M = Π h_⊥⁻¹ Π 𝐇`.  The parts of `A 𝒩`
are those of the statement (`hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp`,
`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left`), and `(A 𝐇) (M 𝒩)` has none, the
symbols of `A 𝐇` vanishing at zero external momentum
(`vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp`,
`VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left_of_vanishesAtZeroMomentum`). -/
theorem hasSecondOrderPartAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    ((bareGhostInverseSqAdjointSymbols hG).comp ((bareSchurHessianSymbols hG).comp
      (bareCovariantDerivativeSymbols hG))).HasSecondOrderPartAtZeroMomentum p'
      (fun u v ν X ↦ (bareQuadraticVertexSymbols hG (hessianSymbolSecondFDeriv u v) ν X).f₀ p')
      (fun u v μ X ↦ (bareQuadraticVertexSymbols hG (hessianSymbolSecondFDeriv u v) μ X).f₀ p')
      (fun u v μ ν X ↦
        (bareQuadraticVertexSymbols hG (hessianSymbolSecondFDeriv u v) ν X).s₁' p' 0 μ X +
        (bareQuadraticVertexSymbols hG (hessianSymbolSecondFDeriv u v) μ X).s₁ p' 0 ν X) := by
  have hA := isContDiffOff_bareGhostInverseSqAdjointSymbols (n := 2) hG
  have hH := (isContDiff_bareLevelHessianSymbols (n := 2) hG).isContDiffOff
    (cubicLattice (Fin 4) π)
  obtain ⟨M₁, M₁', M₂, hID⟩ :=
    exists_hasSecondOrderPartAtZeroMomentum_bareSchurInternalLineSymbols_comp hG hp
  obtain ⟨t₁, t₁', t₂, hsub, hS⟩ :=
    exists_hasSecondOrderPartAtZeroMomentum_bareSchurHessianSymbols_comp hG hp
  -- `A (𝐇 - 𝐇 M) D = A 𝒩 - (A 𝐇) (M 𝒩)`, the second term without part of second order
  have hdiff := ((hasSecondOrderPartAtZeroMomentum_bareLevelHessianSymbols_comp hG p').comp_left
    hA hp).sub (hID.comp_left_of_vanishesAtZeroMomentum (hA.comp hH) hp
      (vanishesAtZeroMomentum_bareGhostInverseSqAdjointSymbols_comp hG p'))
  rw [VertexSymbols.comp_assoc, ← VertexSymbols.comp_sub,
    ← VertexSymbols.comp_assoc (bareLevelHessianSymbols hG) (bareSchurInternalLineSymbols hG),
    ← VertexSymbols.sub_comp] at hdiff
  refine (hsub.comp_left_congr hA hp hS hdiff).congr (fun u v ν X ↦ LinearMap.ext fun w ↦ ?_)
    (fun u v μ X ↦ LinearMap.ext fun w ↦ ?_) fun u v μ ν X ↦ LinearMap.ext fun w ↦ ?_
  · simp only [bareQuadraticVertexSymbols, VertexSymbols.comp_f₀, VertexSymbols.const_f₀,
      Pi.sub_apply, Pi.zero_apply, LinearMap.comp_apply, sub_zero]
  · simp only [bareQuadraticVertexSymbols, VertexSymbols.comp_f₀, VertexSymbols.const_f₀,
      Pi.sub_apply, Pi.zero_apply, LinearMap.comp_apply, sub_zero]
  · simp only [bareQuadraticVertexSymbols, VertexSymbols.comp_f₀, VertexSymbols.comp_s₁,
      VertexSymbols.comp_s₁', VertexSymbols.const_f₀, VertexSymbols.const_s₁,
      VertexSymbols.const_s₁', Pi.sub_apply, Pi.zero_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.zero_apply, map_add, add_zero, sub_zero, zero_add]
    abel

/-! ### The tadpole and the bubble -/

/-- **The second derivative in `ξ` at `ξ = 0` of the tadpole of the factor family is the tadpole
of the factor family at the constant bracket `D² 𝐇₀(0)`** (Supplement `S-prop:bare-polarisation`,
Step 3), off `2πℤ⁴`: the vertex of second order has the part of second order of
`hasSecondOrderPartAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`. -/
theorem weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasSecondFDerivAt ℂ (oneLoopTadpoleNumerator (bareFeynmanGaugeFactorSymbols hG).s₂ p')
      (fun u v ↦ bareQuadraticTadpole hG (hessianSymbolSecondFDeriv u v) p') 0 := by
  rw [bareFeynmanGaugeFactorSymbols_eq_comp, VertexSymbols.add_s₂, VertexSymbols.const_s₂,
    add_zero]
  have h := weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator
    (hasSecondOrderPartAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG
      hp).weaklyHasSecondFDerivAt_s₂
  exact h.congr_right fun u v ↦ by rw [bareQuadraticTadpole, oneLoopTadpoleNumerator]

/-- **The bubble of the factor family has the second derivative `0` in `ξ` at `ξ = 0`** off
`2πℤ⁴` (Supplement `S-prop:bare-polarisation`, Step 2: "`I_quad = O(|ξ|⁴)`"): its vertices of
first order vanish at `ξ = 0`, the one at the plane waves with its derivative
(`vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp`), and are smooth there
(`isContDiffOff_bareFeynmanGaugeFactorSymbols`). -/
theorem weaklyHasSecondFDerivAt_oneLoopBubbleNumerator_bareFeynmanGaugeFactorSymbols
    {p' : EuclideanSpace ℝ (Fin 4)} (hp : p' ∉ cubicLattice (Fin 4) π) :
    WeaklyHasSecondFDerivAt ℂ (oneLoopBubbleNumerator (bareFeynmanGaugeFactorSymbols hG).s₁
      (bareFeynmanGaugeFactorSymbols hG).s₁' p') (fun _ _ ↦ 0) 0 := by
  have h := vanishesToSecondOrderAtZeroMomentum_bareFeynmanGaugeFactorSymbols_comp hG hp
  refine VertexSymbols.IsContDiffOff.weaklyHasSecondFDerivAt_oneLoopBubbleNumerator
    (isContDiffOff_bareFeynmanGaugeFactorSymbols hG) hp (fun ν X ↦ ?_) (fun ν X ↦ ?_)
    fun μ X ↦ ?_
  · rw [bareFeynmanGaugeFactorSymbols_s₁]
    exact h.s₁ ν X
  · rw [bareFeynmanGaugeFactorSymbols_s₁]
    exact h.weaklyHasZeroFDerivAt_s₁ ν X
  · rw [bareFeynmanGaugeFactorSymbols_s₁']
    exact h.s₁' μ X

end CoreLean.WilsonLoop
