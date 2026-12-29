module

public import CoreLean.WilsonLoop.Core.OneLoopTadpoleBubble
public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiffOff
public import CoreLean.WilsonLoop.Core.VertexSymbolsZeroMomentum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakZero

/-!
# Symbols which vanish to the second order at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2: "`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`", so that the
vertices of `𝐇 D = 𝒩_U(J)` are `O(|ξ|²)` at small external momenta `ξ`, and the derivative in `ξ`
of the one-loop integrand of the factor family vanishes at `ξ = 0`.  This file gives the predicate
that the symbols of the vertices of a family vanish at `p = 0` together with their derivative in
`p` (`VertexSymbols.VanishesToSecondOrderAtZeroMomentum`), its closure under the composites with
families smooth at the internal momentum, and the consequences for the tadpole and the bubble of
the one-loop integrand.

## Main definitions

* `VertexSymbols.VanishesToSecondOrderAtZeroMomentum σ p'`: the symbols vanish at zero external
  momentum at the fibre `p'` (`VertexSymbols.VanishesAtZeroMomentum`), and the symbols
  `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the vertices have the derivative `0` in `p` at `p = 0`.

## Main statements

* `VertexSymbols.VanishesToSecondOrderAtZeroMomentum.comp_left`: the composite with a family on
  the left whose symbols are `C¹` off a singular set not containing `p'`.
* `VertexSymbols.VanishesToSecondOrderAtZeroMomentum.comp_right`: the composite of a family which
  vanishes at `b = 0`, on the left, with a family whose symbols are `C¹` at `p'`.
* `VertexSymbols.VanishesToSecondOrderAtZeroMomentum.withSymbolZero_comp`: the symbol at the field
  `0` of the left factor may be replaced by one equal to it near `p'`.
* `VertexSymbols.eventually_withSymbolZero_comp_s₁`, `eventually_withSymbolZero_comp_s₁'`,
  `withSymbolZero_comp_s₂`: near `p = 0` the symbols of `(σ.withSymbolZero g₀).comp ρ` are those
  of `σ.comp ρ`.
* `VertexSymbols.IsContDiffOff.weaklyContDiffAt_s₁_zero_right`,
  `weaklyContDiffAt_s₁'_add_zero_right`: the vertices of first order of the bubble are regular in
  `p` at `p = 0`.
* `weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator`: the tadpole of vertices of second order with
  the derivative `0` in `p` has the derivative `0` in `p`.
* `weaklyHasZeroFDerivAt_oneLoopBubbleNumerator`: the bubble of vertices of first order which
  vanish at a momentum `p` and are `C¹` there has the derivative `0` in `p` there.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`, `S-eq:hessian-defect`.
-/

@[expose] public section

open Filter Module
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-! ### The composite with the symbol at the field `0` replaced near the internal momentum -/

section WithSymbolZero

variable {σ : VertexSymbols E D' W' D'' U'} (ρ : VertexSymbols E D V' D' W')
  {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')} {p' : EuclideanSpace ℝ (Fin 4)}

/-- If `g₀` agrees with `σ.f₀` near `p'`, then near `p = 0` the symbols at the plane waves of the
composite of `σ`, with the symbol at the field `0` replaced by `g₀`, with `ρ` are those of
`σ ρ`: they read the symbol at the field `0` at `p' + p`. -/
theorem eventually_withSymbolZero_comp_s₁ (hg : g₀ =ᶠ[𝓝 p'] σ.f₀) (ν : Fin 4) (X : E) :
    (fun p ↦ ((σ.withSymbolZero g₀).comp ρ).s₁ p' p ν X) =ᶠ[𝓝 0]
      fun p ↦ (σ.comp ρ).s₁ p' p ν X := by
  have hgadd : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), g₀ (p' + p) = σ.f₀ (p' + p) :=
    ((continuous_const.add continuous_id).tendsto' 0 p' (add_zero p')).eventually hg
  filter_upwards [hgadd] with p hp
  simp only [comp_s₁, withSymbolZero_s₁, withSymbolZero_f₀, hp]

/-- If `g₀` agrees with `σ.f₀` near `p'`, then near `p = 0` the symbols at the conjugate plane
waves of the composite of `σ`, with the symbol at the field `0` replaced by `g₀`, with `ρ` are
those of `σ ρ`: they read the symbol at the field `0` at `p' - p`. -/
theorem eventually_withSymbolZero_comp_s₁' (hg : g₀ =ᶠ[𝓝 p'] σ.f₀) (μ : Fin 4) (X : E) :
    (fun p ↦ ((σ.withSymbolZero g₀).comp ρ).s₁' p' p μ X) =ᶠ[𝓝 0]
      fun p ↦ (σ.comp ρ).s₁' p' p μ X := by
  have hgsub : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), g₀ (p' - p) = σ.f₀ (p' - p) :=
    ((continuous_const.sub continuous_id).tendsto' 0 p' (sub_zero p')).eventually hg
  filter_upwards [hgsub] with p hp
  simp only [comp_s₁', withSymbolZero_s₁', withSymbolZero_f₀, hp]

/-- If `g₀ (p') = σ.f₀ (p')`, the symbols of second order of the composite of `σ`, with the
symbol at the field `0` replaced by `g₀`, with `ρ` are those of `σ ρ`: they read the symbol at
the field `0` at `p'` only. -/
theorem withSymbolZero_comp_s₂ (hg : g₀ p' = σ.f₀ p') (p : EuclideanSpace ℝ (Fin 4))
    (μ ν : Fin 4) (X : E) :
    ((σ.withSymbolZero g₀).comp ρ).s₂ p' p μ ν X = (σ.comp ρ).s₂ p' p μ ν X := by
  simp only [comp_s₂, withSymbolZero_s₂, withSymbolZero_s₁, withSymbolZero_s₁',
    withSymbolZero_f₀, hg]

end WithSymbolZero

/-- **The symbols vanish to the second order at zero external momentum** at the momentum `p'` of
the fibre: they vanish at zero external momentum (`VanishesAtZeroMomentum`), and the symbols
`s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the vertices have the derivative `0` in `p` at `p = 0`
(`WeaklyHasZeroFDerivAt`): they are `o(|p|)`, and `O(|p|²)` when they are `C²`.  This holds for the
symbols of `𝐇(U) D_U = 𝒩_U(J(U))`, whose current `J` vanishes at `U = 1` with the part
`J₁ = 𝐇₀ b` of first order of the symbol `O(|p|²)` at the plane waves `b` of momentum `p`
(Supplement `S-prop:bare-polarisation`, Step 2). -/
structure VanishesToSecondOrderAtZeroMomentum (σ : VertexSymbols E D V' D' W')
    (p' : EuclideanSpace ℝ (Fin 4)) : Prop extends σ.VanishesAtZeroMomentum p' where
  /-- The symbols of the vertices of first order at the plane waves have the derivative `0` in
  `p` at `p = 0`. -/
  weaklyHasZeroFDerivAt_s₁ : ∀ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ σ.s₁ p' p ν X) 0
  /-- The symbols of the vertices of first order at the conjugate plane waves have the
  derivative `0` in `p` at `p = 0`. -/
  weaklyHasZeroFDerivAt_s₁' : ∀ μ X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ σ.s₁' p' p μ X) 0
  /-- The symbols of the vertices of second order have the derivative `0` in `p` at `p = 0`. -/
  weaklyHasZeroFDerivAt_s₂ : ∀ μ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ σ.s₂ p' p μ ν X) 0

namespace VanishesToSecondOrderAtZeroMomentum

variable {p' : EuclideanSpace ℝ (Fin 4)} {σ σ' : VertexSymbols E D V' D' W'}

/-- The symbols `0` vanish to the second order at zero external momentum. -/
theorem zero : (0 : VertexSymbols E D V' D' W').VanishesToSecondOrderAtZeroMomentum p' where
  toVanishesAtZeroMomentum := .zero
  weaklyHasZeroFDerivAt_s₁ _ _ := weaklyHasZeroFDerivAt_const 0
  weaklyHasZeroFDerivAt_s₁' _ _ := weaklyHasZeroFDerivAt_const 0
  weaklyHasZeroFDerivAt_s₂ _ _ _ := weaklyHasZeroFDerivAt_const 0

/-- Sums of symbols which vanish to the second order at zero external momentum. -/
theorem add (h : σ.VanishesToSecondOrderAtZeroMomentum p')
    (h' : σ'.VanishesToSecondOrderAtZeroMomentum p') :
    (σ + σ').VanishesToSecondOrderAtZeroMomentum p' where
  toVanishesAtZeroMomentum := h.toVanishesAtZeroMomentum.add h'.toVanishesAtZeroMomentum
  weaklyHasZeroFDerivAt_s₁ ν X :=
    (h.weaklyHasZeroFDerivAt_s₁ ν X).add (h'.weaklyHasZeroFDerivAt_s₁ ν X)
  weaklyHasZeroFDerivAt_s₁' μ X :=
    (h.weaklyHasZeroFDerivAt_s₁' μ X).add (h'.weaklyHasZeroFDerivAt_s₁' μ X)
  weaklyHasZeroFDerivAt_s₂ μ ν X :=
    (h.weaklyHasZeroFDerivAt_s₂ μ ν X).add (h'.weaklyHasZeroFDerivAt_s₂ μ ν X)

/-- Differences of symbols which vanish to the second order at zero external momentum. -/
theorem sub (h : σ.VanishesToSecondOrderAtZeroMomentum p')
    (h' : σ'.VanishesToSecondOrderAtZeroMomentum p') :
    (σ - σ').VanishesToSecondOrderAtZeroMomentum p' where
  toVanishesAtZeroMomentum := h.toVanishesAtZeroMomentum.sub h'.toVanishesAtZeroMomentum
  weaklyHasZeroFDerivAt_s₁ ν X :=
    (h.weaklyHasZeroFDerivAt_s₁ ν X).sub (h'.weaklyHasZeroFDerivAt_s₁ ν X)
  weaklyHasZeroFDerivAt_s₁' μ X :=
    (h.weaklyHasZeroFDerivAt_s₁' μ X).sub (h'.weaklyHasZeroFDerivAt_s₁' μ X)
  weaklyHasZeroFDerivAt_s₂ μ ν X :=
    (h.weaklyHasZeroFDerivAt_s₂ μ ν X).sub (h'.weaklyHasZeroFDerivAt_s₂ μ ν X)

/-- Negatives of symbols which vanish to the second order at zero external momentum. -/
theorem neg (h : σ.VanishesToSecondOrderAtZeroMomentum p') :
    (-σ).VanishesToSecondOrderAtZeroMomentum p' :=
  zero_sub σ ▸ zero.sub h

section Comp

variable [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  {τ : VertexSymbols E D' W' D'' U'} {S : Set (EuclideanSpace ℝ (Fin 4))}

open WeaklyHasZeroFDerivAt in
/-- **The composite with a family smooth at the internal momenta on the left** (Supplement
`S-prop:bare-polarisation`, Step 2: the factors `Dᵀ`, `(Dᵀ D)⁻¹`, `Π h_⊥⁻¹ Π` of the factor
family are smooth off `2πℤ⁴`): if the symbols of `τ` are `C¹` off `S` and `p' ∉ S`, then by the
Leibniz rules (`VertexSymbols.comp`) each symbol of a vertex of `τ σ` is a sum of composites of a
symbol of `τ`, `C¹` in `p` at `p = 0`, with `σ.f₀(p') = 0` or with a symbol of a vertex of `σ`,
which vanishes at `p = 0` with its derivative. -/
theorem comp_left (hτ : τ.IsContDiffOff 1 S) (hp' : p' ∉ S)
    (h : σ.VanishesToSecondOrderAtZeroMomentum p') :
    (τ.comp σ).VanishesToSecondOrderAtZeroMomentum p' := by
  have hp'add : p' + 0 ∉ S := by rwa [add_zero]
  have hp'sub : p' - 0 ∉ S := by rwa [sub_zero]
  have hf₀ := weaklyHasZeroFDerivAt_const (𝕜 := ℂ) (x := (0 : EuclideanSpace ℝ (Fin 4))) (σ.f₀ p')
  -- the symbols of `τ` at `p' ± p` and at `(p', p)`, `(p' ± p, p)`, as functions of `p`
  have hτ₀ (q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (hq : ContDiffAt ℝ 1 q 0)
      (hq₀ : q 0 = p') : WeaklyContDiffAt ℂ 1 (fun p ↦ τ.f₀ (q p)) 0 :=
    (hτ.weaklyContDiffAt_f₀ p' hp').comp_contDiffAt_of_eq hq hq₀
  have hpair (q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (hq : ContDiffAt ℝ 1 q 0) :
      ContDiffAt ℝ 1 (fun p ↦ (q p, p)) 0 :=
    hq.prodMk contDiffAt_id
  have hadd := hpair (p' + ·) (contDiffAt_const.add contDiffAt_id)
  have hsub := hpair (p' - ·) (contDiffAt_const.sub contDiffAt_id)
  refine ⟨h.toVanishesAtZeroMomentum.comp_left τ, fun ν X ↦ ?_, fun μ X ↦ ?_,
    fun μ ν X ↦ ?_⟩
  · have h₁ := (hτ.weaklyContDiffAt_s₁ ν X p' 0 hp' hp'add).comp_contDiffAt_of_eq
      (hpair _ contDiffAt_const) rfl
    have h₀ := hτ₀ (p' + ·) (contDiffAt_const.add contDiffAt_id) (add_zero p')
    exact (linearMap_comp_of_right_eq_zero h₁ hf₀ h.f₀).add
      (linearMap_comp_of_right_eq_zero h₀ (h.weaklyHasZeroFDerivAt_s₁ ν X) (h.s₁ ν X))
  · have h₁ := (hτ.weaklyContDiffAt_s₁' μ X p' 0 hp' hp'sub).comp_contDiffAt_of_eq
      (hpair _ contDiffAt_const) rfl
    have h₀ := hτ₀ (p' - ·) (contDiffAt_const.sub contDiffAt_id) (sub_zero p')
    exact (linearMap_comp_of_right_eq_zero h₁ hf₀ h.f₀).add
      (linearMap_comp_of_right_eq_zero h₀ (h.weaklyHasZeroFDerivAt_s₁' μ X) (h.s₁' μ X))
  · have h₁ := (hτ.weaklyContDiffAt_s₁' μ X (p' + 0) 0 hp'add
      (by rwa [sub_zero])).comp_contDiffAt_of_eq hadd rfl
    have h₂ := (hτ.weaklyContDiffAt_s₁ ν X (p' - 0) 0 hp'sub
      (by rwa [add_zero])).comp_contDiffAt_of_eq hsub rfl
    have h₃ := (hτ.weaklyContDiffAt_s₂ μ ν X p' 0 hp' hp'add hp'sub).comp_contDiffAt_of_eq
      (hpair _ contDiffAt_const) rfl
    exact (((linearMap_comp_of_right_eq_zero h₃ hf₀ h.f₀).add
      (linearMap_comp_of_right_eq_zero h₁ (h.weaklyHasZeroFDerivAt_s₁ ν X) (h.s₁ ν X))).add
      (linearMap_comp_of_right_eq_zero h₂ (h.weaklyHasZeroFDerivAt_s₁' μ X) (h.s₁' μ X))).add
      (linearMap_comp_of_right_eq_zero (weaklyContDiffAt_const (τ.f₀ p'))
        (h.weaklyHasZeroFDerivAt_s₂ μ ν X) (h.s₂ μ ν X))

end Comp

section CompRight

variable [Finite D] [Finite D'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  {τ : VertexSymbols E D' W' D'' U'} {S : Set (EuclideanSpace ℝ (Fin 4))}

open WeaklyHasZeroFDerivAt in
/-- **The composite with a family which vanishes at `b = 0` on the left** (Supplement
`S-prop:bare-polarisation`, Step 2: `𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)`, the bracket with the current
`J(U)`, which vanishes at `U = 1`): if `τ.f₀ = 0`, the symbols of `τ` vanish to the second order
at zero external momentum at the fibre `p'`, and so do those of its vertices of first order read
at the shifted fibres `p' ∓ p` of the Leibniz rule of second order, then the composite `τ σ`
with a family `σ` whose symbols are `C¹` at `p' ∉ S` vanishes to the second order at zero
external momentum.  Each term of the Leibniz rules (`VertexSymbols.comp`) is a symbol of `τ`
vanishing at `p = 0` with its derivative, composed with a symbol of `σ` which is `C¹` there, or
contains `τ.f₀ = 0`. -/
theorem comp_right (hτ₀ : τ.f₀ = 0) (h : τ.VanishesToSecondOrderAtZeroMomentum p')
    (h₁ : ∀ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ τ.s₁ (p' - p) p ν X) 0)
    (h₁' : ∀ μ X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ τ.s₁' (p' + p) p μ X) 0)
    {σ : VertexSymbols E D V' D' W'} (hσ : σ.IsContDiffOff 1 S) (hp' : p' ∉ S) :
    (τ.comp σ).VanishesToSecondOrderAtZeroMomentum p' := by
  have hp'add : p' + 0 ∉ S := by rwa [add_zero]
  have hp'sub : p' - 0 ∉ S := by rwa [sub_zero]
  have hσ₀ := weaklyContDiffAt_const (𝕜 := ℂ) (n := 1) (x := (0 : EuclideanSpace ℝ (Fin 4)))
    (σ.f₀ p')
  have hpair : ContDiffAt ℝ 1 (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p', p)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h.toVanishesAtZeroMomentum.comp_right σ, fun ν X ↦ ?_, fun μ X ↦ ?_,
    fun μ ν X ↦ ?_⟩
  · simp only [comp_s₁, hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    exact linearMap_comp_of_left_eq_zero (h.weaklyHasZeroFDerivAt_s₁ ν X) (h.s₁ ν X) hσ₀
  · simp only [comp_s₁', hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    exact linearMap_comp_of_left_eq_zero (h.weaklyHasZeroFDerivAt_s₁' μ X) (h.s₁' μ X) hσ₀
  · simp only [comp_s₂, hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    have hs₁ := (hσ.weaklyContDiffAt_s₁ ν X p' 0 hp' hp'add).comp_contDiffAt_of_eq hpair rfl
    have hs₁' := (hσ.weaklyContDiffAt_s₁' μ X p' 0 hp' hp'sub).comp_contDiffAt_of_eq hpair rfl
    exact ((linearMap_comp_of_left_eq_zero (h.weaklyHasZeroFDerivAt_s₂ μ ν X) (h.s₂ μ ν X)
      hσ₀).add (linearMap_comp_of_left_eq_zero (h₁' μ X) (by rw [add_zero]; exact h.s₁' μ X)
        hs₁)).add
      (linearMap_comp_of_left_eq_zero (h₁ ν X) (by rw [sub_zero]; exact h.s₁ ν X) hs₁')

end CompRight

/-- **The symbol at the field `0` of the left factor may be changed away from the internal
momenta near `p'`**: if `σ ρ` vanishes to the second order at zero external momentum and `g₀`
agrees with `σ.f₀` near `p'`, so does the composite of `σ` with the symbol at the field `0`
replaced by `g₀` (`withSymbolZero`): near `p = 0` its symbols are those of `σ ρ`. -/
theorem withSymbolZero_comp {σ : VertexSymbols E D' W' D'' U'} {ρ : VertexSymbols E D V' D' W'}
    (h : (σ.comp ρ).VanishesToSecondOrderAtZeroMomentum p')
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')} (hg : g₀ =ᶠ[𝓝 p'] σ.f₀) :
    ((σ.withSymbolZero g₀).comp ρ).VanishesToSecondOrderAtZeroMomentum p' := by
  refine ⟨h.toVanishesAtZeroMomentum.withSymbolZero_comp hg.eq_of_nhds, fun ν X ↦ ?_,
    fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · exact (h.weaklyHasZeroFDerivAt_s₁ ν X).congr_of_eventuallyEq
      (eventually_withSymbolZero_comp_s₁ ρ hg ν X)
  · exact (h.weaklyHasZeroFDerivAt_s₁' μ X).congr_of_eventuallyEq
      (eventually_withSymbolZero_comp_s₁' ρ hg μ X)
  · exact (h.weaklyHasZeroFDerivAt_s₂ μ ν X).congr_of_eventuallyEq
      (.of_forall fun p ↦ withSymbolZero_comp_s₂ ρ hg.eq_of_nhds p μ ν X)

end VanishesToSecondOrderAtZeroMomentum

/-! ### The vertices of first order near zero external momentum -/

namespace IsContDiffOff

variable {σ : VertexSymbols E D V' D' W'} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {q : EuclideanSpace ℝ (Fin 4)} {n : WithTop ℕ∞}

/-- The symbols of the vertices of first order at the plane waves of symbols `C^n` off `S`, at a
fibre `q ∉ S`, are `C^n` in the external momentum `p` at `p = 0`. -/
theorem weaklyContDiffAt_s₁_zero_right (hσ : σ.IsContDiffOff n S) (hq : q ∉ S) (ν : Fin 4)
    (X : E) : WeaklyContDiffAt ℂ n (fun p ↦ σ.s₁ q p ν X) 0 :=
  (hσ.weaklyContDiffAt_s₁ ν X q 0 hq (by rwa [add_zero])).comp_contDiffAt_of_eq
    (contDiffAt_const.prodMk contDiffAt_id) rfl

/-- The symbols of the vertices of first order at the conjugate plane waves of symbols `C^n` off
`S`, read at the shifted fibre `q + p` of the bubble with `q ∉ S`, are `C^n` in the external
momentum `p` at `p = 0`. -/
theorem weaklyContDiffAt_s₁'_add_zero_right (hσ : σ.IsContDiffOff n S) (hq : q ∉ S) (μ : Fin 4)
    (X : E) : WeaklyContDiffAt ℂ n (fun p ↦ σ.s₁' (q + p) p μ X) 0 :=
  (hσ.weaklyContDiffAt_s₁' μ X (q + 0) 0 (by rwa [add_zero])
    (by rwa [sub_zero, add_zero])).comp_contDiffAt_of_eq
      ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_id) rfl

end IsContDiffOff

end VertexSymbols

/-! ### The tadpole and the bubble at zero external momentum -/

section OneLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup W] [Module ℂ W]
  {p' x : P}

/-- **The tadpole of vertices of second order with the derivative `0` in `p` has the derivative
`0` in `p`**: `T(p', p)_{μν} = (dim E)⁻¹ Σ_a tr s₂(p', p)_{μνa}` is linear in `s₂`. -/
theorem weaklyHasZeroFDerivAt_oneLoopTadpoleNumerator
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    (h : ∀ μ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ s₂ p' p μ ν X) x) :
    WeaklyHasZeroFDerivAt ℂ (oneLoopTadpoleNumerator s₂ p') x := by
  refine weaklyHasZeroFDerivAt_pi.2 fun μ ↦ weaklyHasZeroFDerivAt_pi.2 fun ν ↦ ?_
  exact ((WeaklyHasZeroFDerivAt.sum fun a _ ↦
    (h μ ν (stdOrthonormalBasis ℝ E a)).map (LinearMap.trace ℂ W)).const_smul _)

/-- **The bubble of vertices of first order vanishing at `p` and `C¹` there has the derivative
`0` in `p` there**: `N(p', p)_{μν} = (dim E)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` is a
sum of traces of products of two factors, each vanishing at `x` and `C¹` there. -/
theorem weaklyHasZeroFDerivAt_oneLoopBubbleNumerator [FiniteDimensional ℂ W]
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    (hs₁ : ∀ ν X, WeaklyContDiffAt ℂ 1 (fun p ↦ s₁ p' p ν X) x)
    (hs₁' : ∀ μ X, WeaklyContDiffAt ℂ 1 (fun p ↦ s₁' (p' + p) p μ X) x)
    (h₁ : ∀ ν X, s₁ p' x ν X = 0) (h₁' : ∀ μ X, s₁' (p' + x) x μ X = 0) :
    WeaklyHasZeroFDerivAt ℂ (oneLoopBubbleNumerator s₁ s₁' p') x := by
  refine weaklyHasZeroFDerivAt_pi.2 fun μ ↦ weaklyHasZeroFDerivAt_pi.2 fun ν ↦ ?_
  exact ((WeaklyHasZeroFDerivAt.sum fun a _ ↦
    (hs₁' μ (stdOrthonormalBasis ℝ E a)).weaklyHasZeroFDerivAt_bilin
      ((LinearMap.mul ℂ (Module.End ℂ W)).compr₂ (LinearMap.trace ℂ W))
      (hs₁ ν (stdOrthonormalBasis ℝ E a)) (h₁' μ _) (h₁ ν _)).const_smul _)

namespace VertexSymbols.IsContDiffOff

variable {D V' : Type*} [Finite D] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  {σ : VertexSymbols E D V' D V'} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {q : EuclideanSpace ℝ (Fin 4)}

/-- **The bubble of vertex symbols smooth off `S` and vanishing at zero external momentum has the
derivative `0` in `p` at `p = 0`** (`weaklyHasZeroFDerivAt_oneLoopBubbleNumerator`), at a fibre
`q ∉ S`; the vertices of first order are read at `(q, p)` and `(q + p, p)`, regular near
`p = 0`. -/
theorem weaklyHasZeroFDerivAt_oneLoopBubbleNumerator (hσ : σ.IsContDiffOff 1 S) (hq : q ∉ S)
    (h₁ : ∀ ν X, σ.s₁ q 0 ν X = 0) (h₁' : ∀ μ X, σ.s₁' q 0 μ X = 0) :
    WeaklyHasZeroFDerivAt ℂ (oneLoopBubbleNumerator σ.s₁ σ.s₁' q) 0 :=
  CoreLean.WilsonLoop.weaklyHasZeroFDerivAt_oneLoopBubbleNumerator
    (hσ.weaklyContDiffAt_s₁_zero_right hq) (hσ.weaklyContDiffAt_s₁'_add_zero_right hq) h₁
    fun μ X ↦ by rw [add_zero]; exact h₁' μ X

end VertexSymbols.IsContDiffOff

end OneLoop

end CoreLean.WilsonLoop
