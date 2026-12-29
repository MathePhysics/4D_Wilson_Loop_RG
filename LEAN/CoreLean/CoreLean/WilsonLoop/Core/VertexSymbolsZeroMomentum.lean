module

public import CoreLean.WilsonLoop.Core.VertexSymbols

/-!
# Symbols which vanish at zero external momentum

Supplement `S-prop:bare-polarisation`, Step 2, and `S-eq:vertex-symbols`.  At the plane waves of
momentum `p = 0` the fields are constant, so the symbols `f₀(p')`, `s₁(p', 0)`, `s₁'(p', 0)` and
`s₂(p', 0)` of a family `b ↦ A(b)` (`VertexSymbols`) are the Taylor coefficients to second order
of its symbol at the constant fields.  A family which vanishes at the constant fields (to second
order) has these four symbols `0` at `p'` (`VertexSymbols.VanishesAtZeroMomentum`); the composites
of such a family with any other, on either side, vanish too, by the Leibniz rules of `comp`
(`VertexSymbols.VanishesAtZeroMomentum.comp_left`,
`VertexSymbols.VanishesAtZeroMomentum.comp_right`).

This is the form in which the gauge covariance `𝐇(U) D_U = 0` at the flat constant
configurations enters the symbols of the factor `S_D 𝒲` of the Feynman gauge at `ξ = 0`.

## Main definitions

* `VertexSymbols.VanishesAtZeroMomentum σ p'`: the symbols `f₀(p')`, `s₁(p', 0)`, `s₁'(p', 0)`,
  `s₂(p', 0)` vanish.

## Main statements

* `VertexSymbols.comp_assoc`, `VertexSymbols.sub_comp`, `VertexSymbols.comp_sub`: the composite
  of symbols is associative and bilinear, as the composite of families.
* `VertexSymbols.VanishesAtZeroMomentum.comp_left`,
  `VertexSymbols.VanishesAtZeroMomentum.comp_right`: the vanishing passes to the composites.

## References

* Supplement `S-prop:bare-polarisation` (Step 2), `S-eq:vertex-symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.VertexSymbols

variable {E D V' D' W' D'' U' D''' X' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup X'] [Module ℂ X']

/-! ### The algebra of the composites -/

/-- **The composite of symbols is associative**, as the composite of families: the Leibniz rules
of `(τ ρ) σ` and `τ (ρ σ)` agree. -/
theorem comp_assoc (τ : VertexSymbols E D'' U' D''' X') (ρ : VertexSymbols E D' W' D'' U')
    (σ : VertexSymbols E D V' D' W') : (τ.comp ρ).comp σ = τ.comp (ρ.comp σ) := by
  ext <;> simp only [comp_f₀, comp_s₁, comp_s₁', comp_s₂, LinearMap.add_apply,
    LinearMap.comp_apply, Pi.add_apply, map_add, add_sub_cancel_right, sub_add_cancel] <;> abel

/-- The composite of symbols is additive in the left factor. -/
theorem sub_comp (τ τ' : VertexSymbols E D' W' D'' U') (σ : VertexSymbols E D V' D' W') :
    (τ - τ').comp σ = τ.comp σ - τ'.comp σ := by
  ext <;> simp only [comp_f₀, comp_s₁, comp_s₁', comp_s₂, sub_f₀, sub_s₁, sub_s₁', sub_s₂,
    Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    Pi.add_apply] <;> abel

/-- The composite of symbols is additive in the right factor. -/
theorem comp_sub (τ : VertexSymbols E D' W' D'' U') (σ σ' : VertexSymbols E D V' D' W') :
    τ.comp (σ - σ') = τ.comp σ - τ.comp σ' := by
  ext <;> simp only [comp_f₀, comp_s₁, comp_s₁', comp_s₂, sub_f₀, sub_s₁, sub_s₁', sub_s₂,
    Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    Pi.add_apply, map_sub] <;> abel

/-! ### Symbols which vanish at zero external momentum -/

/-- **The symbols vanish at zero external momentum** at the momentum `p'` of the fibre: the
symbol `f₀(p')` of the family at the field `0` and the symbols `s₁(p', 0)`, `s₁'(p', 0)`,
`s₂(p', 0)` of the vertices at the plane waves of momentum `0`, the constant fields, vanish.
These are the Taylor coefficients to second order of the symbol of the family at the constant
fields, so this holds for the symbols of a family which vanishes at the constant fields of the
directions of the vertices, such as `𝐇(U) D_U` (`hessianDefect_current` with `J(U) = 0`). -/
structure VanishesAtZeroMomentum (σ : VertexSymbols E D V' D' W')
    (p' : EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The symbol of the family at the field `0` vanishes at `p'`. -/
  f₀ : σ.f₀ p' = 0
  /-- The symbols of the vertices of first order at the plane waves of momentum `0` vanish. -/
  s₁ : ∀ ν X, σ.s₁ p' 0 ν X = 0
  /-- The symbols of the vertices of first order at the conjugate plane waves of momentum `0`
  vanish. -/
  s₁' : ∀ μ X, σ.s₁' p' 0 μ X = 0
  /-- The symbols of the vertices of second order at momentum `0` vanish. -/
  s₂ : ∀ μ ν X, σ.s₂ p' 0 μ ν X = 0

namespace VanishesAtZeroMomentum

variable {p' : EuclideanSpace ℝ (Fin 4)}

/-- The symbols `0` vanish at zero external momentum. -/
theorem zero : (0 : VertexSymbols E D V' D' W').VanishesAtZeroMomentum p' :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Sums of symbols which vanish at zero external momentum vanish there. -/
theorem add {σ σ' : VertexSymbols E D V' D' W'} (h : σ.VanishesAtZeroMomentum p')
    (h' : σ'.VanishesAtZeroMomentum p') : (σ + σ').VanishesAtZeroMomentum p' :=
  ⟨by simp [h.f₀, h'.f₀], fun ν X ↦ by simp [h.s₁, h'.s₁], fun μ X ↦ by simp [h.s₁', h'.s₁'],
    fun μ ν X ↦ by simp [h.s₂, h'.s₂]⟩

/-- Differences of symbols which vanish at zero external momentum vanish there. -/
theorem sub {σ σ' : VertexSymbols E D V' D' W'} (h : σ.VanishesAtZeroMomentum p')
    (h' : σ'.VanishesAtZeroMomentum p') : (σ - σ').VanishesAtZeroMomentum p' :=
  ⟨by simp [h.f₀, h'.f₀], fun ν X ↦ by simp [h.s₁, h'.s₁], fun μ X ↦ by simp [h.s₁', h'.s₁'],
    fun μ ν X ↦ by simp [h.s₂, h'.s₂]⟩

/-- **A composite with a factor which vanishes at zero external momentum on the right vanishes**:
the Leibniz rules of `τ σ` at `p = 0` read the symbols of `σ` at `p'` only. -/
theorem comp_left {σ : VertexSymbols E D V' D' W'} (h : σ.VanishesAtZeroMomentum p')
    (τ : VertexSymbols E D' W' D'' U') : (τ.comp σ).VanishesAtZeroMomentum p' :=
  ⟨by simp [h.f₀], fun ν X ↦ by simp [h.f₀, h.s₁], fun μ X ↦ by simp [h.f₀, h.s₁'],
    fun μ ν X ↦ by simp [h.f₀, h.s₁, h.s₁', h.s₂]⟩

/-- **A composite with a factor which vanishes at zero external momentum on the left vanishes**:
the Leibniz rules of `τ σ` at `p = 0` read the symbols of `τ` at `p'` only. -/
theorem comp_right {τ : VertexSymbols E D' W' D'' U'} (h : τ.VanishesAtZeroMomentum p')
    (σ : VertexSymbols E D V' D' W') : (τ.comp σ).VanishesAtZeroMomentum p' :=
  ⟨by simp [h.f₀], fun ν X ↦ by simp [h.f₀, h.s₁], fun μ X ↦ by simp [h.f₀, h.s₁'],
    fun μ ν X ↦ by simp [h.f₀, h.s₁, h.s₁', h.s₂]⟩

/-- **The symbol at the field `0` of the left factor enters the composite at `p = 0` only at
`p'`**: if `σ ρ` vanishes at zero external momentum and `g₀(p') = σ.f₀(p')`, so does the
composite of `σ` with the symbol at the field `0` replaced by `g₀` (`withSymbolZero`). -/
theorem withSymbolZero_comp {σ : VertexSymbols E D' W' D'' U'} {ρ : VertexSymbols E D V' D' W'}
    (h : (σ.comp ρ).VanishesAtZeroMomentum p')
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')} (hg : g₀ p' = σ.f₀ p') :
    ((σ.withSymbolZero g₀).comp ρ).VanishesAtZeroMomentum p' := by
  have h₁ := h.s₁
  have h₁' := h.s₁'
  have h₂ := h.s₂
  have h₀ := h.f₀
  simp only [comp_f₀, comp_s₁, comp_s₁', comp_s₂, add_zero, sub_zero] at h₀ h₁ h₁' h₂
  refine ⟨?_, fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩ <;>
    simp only [comp_f₀, comp_s₁, comp_s₁', comp_s₂, withSymbolZero_f₀, withSymbolZero_s₁,
      withSymbolZero_s₁', withSymbolZero_s₂, add_zero, sub_zero, hg]
  · exact h₀
  · exact h₁ ν X
  · exact h₁' μ X
  · exact h₂ μ ν X

end VanishesAtZeroMomentum

end CoreLean.WilsonLoop.VertexSymbols
