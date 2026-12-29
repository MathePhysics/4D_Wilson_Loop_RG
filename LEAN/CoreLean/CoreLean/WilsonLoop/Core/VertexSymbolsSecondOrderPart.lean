module

public import CoreLean.WilsonLoop.Core.VertexSymbolsSecondOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond

/-!
# The parts of second order of vertex symbols at zero external momentum

Supplement `S-prop:bare-polarisation`, Steps 2 and 3: "`J₁ = 𝐇₀ b` has the symbol `O(|ξ|²)`", and
the part of second order in `ξ` of the one-loop integrand of the factor family is read off the
term in which one field is in the current.  The vertices of `𝐇 D = 𝒩_U(J)` vanish to the second
order at small external momenta `ξ` (`VertexSymbols.VanishesToSecondOrderAtZeroMomentum`); this
file gives the calculus of their second derivatives in `ξ` at `ξ = 0`, the *parts of second
order*, under the composites with families smooth at the internal momentum: the Leibniz rules of
`VertexSymbols.comp` with every regular factor frozen at `ξ = 0`.

## Main definitions

* `VertexSymbols.HasSecondOrderPartAtZeroMomentum σ p' t₁ t₁' t₂`: the symbols vanish to the
  second order at zero external momentum at the fibre `p'`, and the symbols `s₁(p', p)`,
  `s₁'(p', p)`, `s₂(p', p)` of the vertices have the second derivatives `t₁`, `t₁'`, `t₂` in `p`
  at `p = 0` (`WeaklyHasSecondFDerivAt`).

## Main statements

* `VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left`: the composite with a family on the
  left whose symbols are `C²` off a singular set not containing `p'`
  (`exists_comp_left`: the same without naming the parts, for chains of such composites).
* `VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left_congr`: the parts of second order of
  such a composite depend only on those of the family on the right.
* `VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_left_of_vanishesAtZeroMomentum`: the parts
  of second order vanish if moreover the family on the left vanishes at zero external momentum.
* `VertexSymbols.HasSecondOrderPartAtZeroMomentum.comp_right`: the composite of a family which
  vanishes at `b = 0`, on the left, with a family whose symbols are `C²` at `p'`.
* `VertexSymbols.HasSecondOrderPartAtZeroMomentum.withSymbolZero_comp`: the symbol at the field
  `0` of the left factor may be replaced by one equal to it near `p'`.
* `weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator`: the second derivative of the tadpole is the
  tadpole of the part of second order.
* `weaklyHasSecondFDerivAt_oneLoopBubbleNumerator`,
  `VertexSymbols.IsContDiffOff.weaklyHasSecondFDerivAt_oneLoopBubbleNumerator`: the bubble of
  vertices of first order, one vanishing at `p` and the other to the second order, has the second
  derivative `0`.

## References

* Supplement `S-prop:bare-polarisation` (Steps 2 and 3), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Module
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The parts of second order of the symbols at zero external momentum**, at the momentum `p'`
of the fibre: the symbols vanish to the second order at zero external momentum
(`VanishesToSecondOrderAtZeroMomentum`), and the symbols `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)`
of the vertices have the second derivatives `t₁`, `t₁'`, `t₂` in `p` at `p = 0`
(`WeaklyHasSecondFDerivAt`): `s₁(p', p) = ½ t₁(p, p) + o(|p|²)`.  For the symbols of the bracket
with the current `J`, whose part of first order `J₁ = 𝐇₀ b` has the symbol `𝐇₀(p) = O(|p|²)`,
`t₁` is the bracket with the second derivative of `𝐇₀` at `0` (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3). -/
structure HasSecondOrderPartAtZeroMomentum (σ : VertexSymbols E D V' D' W')
    (p' : EuclideanSpace ℝ (Fin 4))
    (t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W'))
    (t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')) : Prop
    extends σ.VanishesToSecondOrderAtZeroMomentum p' where
  /-- The second derivative in `p` at `p = 0` of the symbols of the vertices of first order at
  the plane waves. -/
  weaklyHasSecondFDerivAt_s₁ : ∀ ν X,
    WeaklyHasSecondFDerivAt ℂ (fun p ↦ σ.s₁ p' p ν X) (fun u v ↦ t₁ u v ν X) 0
  /-- The second derivative in `p` at `p = 0` of the symbols of the vertices of first order at
  the conjugate plane waves. -/
  weaklyHasSecondFDerivAt_s₁' : ∀ μ X,
    WeaklyHasSecondFDerivAt ℂ (fun p ↦ σ.s₁' p' p μ X) (fun u v ↦ t₁' u v μ X) 0
  /-- The second derivative in `p` at `p = 0` of the symbols of the vertices of second order. -/
  weaklyHasSecondFDerivAt_s₂ : ∀ μ ν X,
    WeaklyHasSecondFDerivAt ℂ (fun p ↦ σ.s₂ p' p μ ν X) (fun u v ↦ t₂ u v μ ν X) 0

namespace HasSecondOrderPartAtZeroMomentum

variable {p' : EuclideanSpace ℝ (Fin 4)} {σ σ' : VertexSymbols E D V' D' W'}
  {t₁ t₁' r₁ r₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}
  {t₂ r₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D → V') →ₗ[ℂ] (D' → W')}

/-- The parts of second order may be replaced by equal ones. -/
theorem congr (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    (h₁ : ∀ u v ν X, t₁ u v ν X = r₁ u v ν X) (h₁' : ∀ u v μ X, t₁' u v μ X = r₁' u v μ X)
    (h₂ : ∀ u v μ ν X, t₂ u v μ ν X = r₂ u v μ ν X) :
    σ.HasSecondOrderPartAtZeroMomentum p' r₁ r₁' r₂ where
  toVanishesToSecondOrderAtZeroMomentum := h.toVanishesToSecondOrderAtZeroMomentum
  weaklyHasSecondFDerivAt_s₁ ν X :=
    (h.weaklyHasSecondFDerivAt_s₁ ν X).congr_right fun u v ↦ h₁ u v ν X
  weaklyHasSecondFDerivAt_s₁' μ X :=
    (h.weaklyHasSecondFDerivAt_s₁' μ X).congr_right fun u v ↦ h₁' u v μ X
  weaklyHasSecondFDerivAt_s₂ μ ν X :=
    (h.weaklyHasSecondFDerivAt_s₂ μ ν X).congr_right fun u v ↦ h₂ u v μ ν X

/-- The parts of second order of a difference of symbols. -/
theorem sub (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    (h' : σ'.HasSecondOrderPartAtZeroMomentum p' r₁ r₁' r₂) :
    (σ - σ').HasSecondOrderPartAtZeroMomentum p' (t₁ - r₁) (t₁' - r₁') (t₂ - r₂) where
  toVanishesToSecondOrderAtZeroMomentum :=
    h.toVanishesToSecondOrderAtZeroMomentum.sub h'.toVanishesToSecondOrderAtZeroMomentum
  weaklyHasSecondFDerivAt_s₁ ν X :=
    (h.weaklyHasSecondFDerivAt_s₁ ν X).sub (h'.weaklyHasSecondFDerivAt_s₁ ν X)
  weaklyHasSecondFDerivAt_s₁' μ X :=
    (h.weaklyHasSecondFDerivAt_s₁' μ X).sub (h'.weaklyHasSecondFDerivAt_s₁' μ X)
  weaklyHasSecondFDerivAt_s₂ μ ν X :=
    (h.weaklyHasSecondFDerivAt_s₂ μ ν X).sub (h'.weaklyHasSecondFDerivAt_s₂ μ ν X)

section Comp

variable [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
  {τ : VertexSymbols E D' W' D'' U'} {S : Set (EuclideanSpace ℝ (Fin 4))}

open WeaklyHasSecondFDerivAt in
/-- **The parts of second order of the composite with a family smooth at the internal momenta on
the left** (Supplement `S-prop:bare-polarisation`, Steps 2 and 3): if the symbols of `τ` are `C²`
off `S` and `p' ∉ S`, then in the Leibniz rules (`VertexSymbols.comp`) the symbols of `τ` are
frozen at `p = 0`: the parts of second order of `τ σ` are

* `τ.f₀(p') t₁` and `τ.f₀(p') t₁'` at the first order;
* `τ.s₁'(p', 0) t₁ + τ.s₁(p', 0) t₁' + τ.f₀(p') t₂` at the second.

Each term is a symbol of `τ`, `C²` in `p` at `p = 0`, composed with a symbol of a vertex of `σ`,
which vanishes at `p = 0` with its derivative
(`WeaklyHasSecondFDerivAt.linearMap_comp_of_right_eq_zero`), or contains `σ.f₀(p') = 0`. -/
theorem comp_left (hτ : τ.IsContDiffOff 2 S) (hp' : p' ∉ S)
    (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂) :
    (τ.comp σ).HasSecondOrderPartAtZeroMomentum p' (fun u v ν X ↦ τ.f₀ p' ∘ₗ t₁ u v ν X)
      (fun u v μ X ↦ τ.f₀ p' ∘ₗ t₁' u v μ X)
      (fun u v μ ν X ↦ τ.s₁' p' 0 μ X ∘ₗ t₁ u v ν X + τ.s₁ p' 0 ν X ∘ₗ t₁' u v μ X +
        τ.f₀ p' ∘ₗ t₂ u v μ ν X) := by
  have hp'add : p' + 0 ∉ S := by rwa [add_zero]
  have hp'sub : p' - 0 ∉ S := by rwa [sub_zero]
  have hτ₀ (q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (hq : ContDiffAt ℝ 2 q 0)
      (hq₀ : q 0 = p') : WeaklyContDiffAt ℂ 2 (fun p ↦ τ.f₀ (q p)) 0 :=
    (hτ.weaklyContDiffAt_f₀ p' hp').comp_contDiffAt_of_eq hq hq₀
  have hpair (q : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (hq : ContDiffAt ℝ 2 q 0) :
      ContDiffAt ℝ 2 (fun p ↦ (q p, p)) 0 :=
    hq.prodMk contDiffAt_id
  have hadd := hpair (p' + ·) (contDiffAt_const.add contDiffAt_id)
  have hsub := hpair (p' - ·) (contDiffAt_const.sub contDiffAt_id)
  refine ⟨h.toVanishesToSecondOrderAtZeroMomentum.comp_left (hτ.of_le one_le_two) hp',
    fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · simp only [comp_s₁, h.f₀, LinearMap.comp_zero, zero_add]
    have h₀ := hτ₀ (p' + ·) (contDiffAt_const.add contDiffAt_id) (add_zero p')
    exact (linearMap_comp_of_right_eq_zero h₀ (h.weaklyHasSecondFDerivAt_s₁ ν X) (h.s₁ ν X)
      (h.weaklyHasZeroFDerivAt_s₁ ν X)).congr_right fun u v ↦ by simp only [add_zero]
  · simp only [comp_s₁', h.f₀, LinearMap.comp_zero, zero_add]
    have h₀ := hτ₀ (p' - ·) (contDiffAt_const.sub contDiffAt_id) (sub_zero p')
    exact (linearMap_comp_of_right_eq_zero h₀ (h.weaklyHasSecondFDerivAt_s₁' μ X) (h.s₁' μ X)
      (h.weaklyHasZeroFDerivAt_s₁' μ X)).congr_right fun u v ↦ by simp only [sub_zero]
  · simp only [comp_s₂, h.f₀, LinearMap.comp_zero, zero_add]
    have h₁ := (hτ.weaklyContDiffAt_s₁' μ X (p' + 0) 0 hp'add
      (by rwa [sub_zero])).comp_contDiffAt_of_eq hadd rfl
    have h₂ := (hτ.weaklyContDiffAt_s₁ ν X (p' - 0) 0 hp'sub
      (by rwa [add_zero])).comp_contDiffAt_of_eq hsub rfl
    exact (((linearMap_comp_of_right_eq_zero h₁ (h.weaklyHasSecondFDerivAt_s₁ ν X) (h.s₁ ν X)
      (h.weaklyHasZeroFDerivAt_s₁ ν X)).add
      (linearMap_comp_of_right_eq_zero h₂ (h.weaklyHasSecondFDerivAt_s₁' μ X) (h.s₁' μ X)
        (h.weaklyHasZeroFDerivAt_s₁' μ X))).add
      (linearMap_comp_of_right_eq_zero (weaklyContDiffAt_const (τ.f₀ p'))
        (h.weaklyHasSecondFDerivAt_s₂ μ ν X) (h.s₂ μ ν X)
        (h.weaklyHasZeroFDerivAt_s₂ μ ν X))).congr_right fun u v ↦ by
      simp only [add_zero, sub_zero]

/-- The composite with a family smooth at the internal momenta on the left has parts of second
order (`comp_left`), not made explicit.  A chain of such composites whose parts are not needed is
built with this form: the parts of `comp_left` grow with each factor, and with them the terms the
kernel compares. -/
theorem exists_comp_left (hτ : τ.IsContDiffOff 2 S) (hp' : p' ∉ S)
    (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂) :
    ∃ r₁ r₁' r₂, (τ.comp σ).HasSecondOrderPartAtZeroMomentum p' r₁ r₁' r₂ :=
  ⟨_, _, _, h.comp_left hτ hp'⟩

/-- **The parts of second order of a composite with a family on the left depend only on those of
the family on the right**: if `σ` and `σ'` have the same parts of second order and `τ σ` has the
parts `r`, so has `τ σ'` (`comp_left`, the second derivatives being unique).  It carries a
splitting of `τ σ` over to a family `σ'` equal to `σ` only near zero external momentum
(`withSymbolZero_comp`). -/
theorem comp_left_congr (hτ : τ.IsContDiffOff 2 S) (hp' : p' ∉ S)
    (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    (h' : σ'.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    {r₁ r₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D'' → U')}
    {r₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D'' → U')}
    (hc : (τ.comp σ).HasSecondOrderPartAtZeroMomentum p' r₁ r₁' r₂) :
    (τ.comp σ').HasSecondOrderPartAtZeroMomentum p' r₁ r₁' r₂ :=
  have hσ := h.comp_left hτ hp'
  (h'.comp_left hτ hp').congr
    (fun u v ν X ↦
      (hσ.weaklyHasSecondFDerivAt_s₁ ν X).unique (hc.weaklyHasSecondFDerivAt_s₁ ν X) u v)
    (fun u v μ X ↦
      (hσ.weaklyHasSecondFDerivAt_s₁' μ X).unique (hc.weaklyHasSecondFDerivAt_s₁' μ X) u v)
    fun u v μ ν X ↦
      (hσ.weaklyHasSecondFDerivAt_s₂ μ ν X).unique (hc.weaklyHasSecondFDerivAt_s₂ μ ν X) u v

/-- **The composite with a family on the left which vanishes at zero external momentum has no
part of second order** (Supplement `S-prop:bare-polarisation`, Step 3: the term `A 𝐇 M 𝒩` of the
factor family, with `A₀ 𝐇₀ = 0` and the vertices of `Dᵀ 𝐇` vanishing at the constant fields):
in `comp_left` every part of second order of `σ` is composed with a symbol of `τ` at zero
external momentum. -/
theorem comp_left_of_vanishesAtZeroMomentum (hτ : τ.IsContDiffOff 2 S) (hp' : p' ∉ S)
    (hτ₀ : τ.VanishesAtZeroMomentum p') (h : σ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂) :
    (τ.comp σ).HasSecondOrderPartAtZeroMomentum p' 0 0 0 :=
  (h.comp_left hτ hp').congr (fun u v ν X ↦ by simp [hτ₀.f₀])
    (fun u v μ X ↦ by simp [hτ₀.f₀]) fun u v μ ν X ↦ by simp [hτ₀.f₀, hτ₀.s₁, hτ₀.s₁']

end Comp

section CompRight

variable [Finite D] [Finite D'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
  {τ : VertexSymbols E D' W' D'' U'} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {t₁ t₁' r₁ r₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
    (D' → W') →ₗ[ℂ] (D'' → U')}
  {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
    (D' → W') →ₗ[ℂ] (D'' → U')}

open WeaklyHasSecondFDerivAt in
/-- **The parts of second order of the composite with a family which vanishes at `b = 0` on the
left** (Supplement `S-prop:bare-polarisation`, Steps 2 and 3: `𝐇 D = ½ ⁅J, ·⁆ (D + 2ι)`, the
bracket with the current `J(U)`, which vanishes at `U = 1`): if `τ.f₀ = 0`, the symbols of `τ`
have the parts of second order `t₁`, `t₁'`, `t₂` at the fibre `p'`, and those of its vertices of
first order read at the shifted fibres `p' ∓ p` of the Leibniz rule of second order vanish to the
second order with the parts `r₁`, `r₁'`, then the parts of second order of the composite `τ σ`
with a family `σ` whose symbols are `C²` at `p' ∉ S` are

* `t₁ σ.f₀(p')` and `t₁' σ.f₀(p')` at the first order;
* `t₂ σ.f₀(p') + r₁' σ.s₁(p', 0) + r₁ σ.s₁'(p', 0)` at the second:

the symbols of `σ` are frozen at `p = 0`
(`WeaklyHasSecondFDerivAt.linearMap_comp_of_left_eq_zero`). -/
theorem comp_right (hτ₀ : τ.f₀ = 0) (h : τ.HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    (h₁ : ∀ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ τ.s₁ (p' - p) p ν X) 0)
    (h₁₂ : ∀ ν X, WeaklyHasSecondFDerivAt ℂ (fun p ↦ τ.s₁ (p' - p) p ν X)
      (fun u v ↦ r₁ u v ν X) 0)
    (h₁' : ∀ μ X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ τ.s₁' (p' + p) p μ X) 0)
    (h₁₂' : ∀ μ X, WeaklyHasSecondFDerivAt ℂ (fun p ↦ τ.s₁' (p' + p) p μ X)
      (fun u v ↦ r₁' u v μ X) 0)
    {σ : VertexSymbols E D V' D' W'} (hσ : σ.IsContDiffOff 2 S) (hp' : p' ∉ S) :
    (τ.comp σ).HasSecondOrderPartAtZeroMomentum p' (fun u v ν X ↦ t₁ u v ν X ∘ₗ σ.f₀ p')
      (fun u v μ X ↦ t₁' u v μ X ∘ₗ σ.f₀ p')
      (fun u v μ ν X ↦ t₂ u v μ ν X ∘ₗ σ.f₀ p' + r₁' u v μ X ∘ₗ σ.s₁ p' 0 ν X +
        r₁ u v ν X ∘ₗ σ.s₁' p' 0 μ X) := by
  have hp'add : p' + 0 ∉ S := by rwa [add_zero]
  have hp'sub : p' - 0 ∉ S := by rwa [sub_zero]
  have hσ₀ := weaklyContDiffAt_const (𝕜 := ℂ) (n := 2) (x := (0 : EuclideanSpace ℝ (Fin 4)))
    (σ.f₀ p')
  have hpair : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 4) ↦ (p', p)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  refine ⟨h.toVanishesToSecondOrderAtZeroMomentum.comp_right hτ₀ h₁ h₁' (hσ.of_le one_le_two)
    hp', fun ν X ↦ ?_, fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩
  · simp only [comp_s₁, hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    exact linearMap_comp_of_left_eq_zero (h.weaklyHasSecondFDerivAt_s₁ ν X) (h.s₁ ν X)
      (h.weaklyHasZeroFDerivAt_s₁ ν X) hσ₀
  · simp only [comp_s₁', hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    exact linearMap_comp_of_left_eq_zero (h.weaklyHasSecondFDerivAt_s₁' μ X) (h.s₁' μ X)
      (h.weaklyHasZeroFDerivAt_s₁' μ X) hσ₀
  · simp only [comp_s₂, hτ₀, Pi.zero_apply, LinearMap.zero_comp, add_zero]
    have hs₁ := (hσ.weaklyContDiffAt_s₁ ν X p' 0 hp' hp'add).comp_contDiffAt_of_eq hpair rfl
    have hs₁' := (hσ.weaklyContDiffAt_s₁' μ X p' 0 hp' hp'sub).comp_contDiffAt_of_eq hpair rfl
    exact ((linearMap_comp_of_left_eq_zero (h.weaklyHasSecondFDerivAt_s₂ μ ν X) (h.s₂ μ ν X)
      (h.weaklyHasZeroFDerivAt_s₂ μ ν X) hσ₀).add
      (linearMap_comp_of_left_eq_zero (h₁₂' μ X) (by rw [add_zero]; exact h.s₁' μ X) (h₁' μ X)
        hs₁)).add
      (linearMap_comp_of_left_eq_zero (h₁₂ ν X) (by rw [sub_zero]; exact h.s₁ ν X) (h₁ ν X) hs₁')

end CompRight

/-- **The symbol at the field `0` of the left factor may be changed away from the internal
momenta near `p'`**: if `g₀` agrees with `σ.f₀` near `p'`, the composite of `σ` with the symbol
at the field `0` replaced by `g₀` (`withSymbolZero`) has the parts of second order of `σ ρ`:
near `p = 0` its symbols are those of `σ ρ`. -/
theorem withSymbolZero_comp {σ : VertexSymbols E D' W' D'' U'} {ρ : VertexSymbols E D V' D' W'}
    {t₁ t₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D'' → U')}
    {t₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D'' → U')}
    (h : (σ.comp ρ).HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D'' → U')} (hg : g₀ =ᶠ[𝓝 p'] σ.f₀) :
    ((σ.withSymbolZero g₀).comp ρ).HasSecondOrderPartAtZeroMomentum p' t₁ t₁' t₂ where
  toVanishesToSecondOrderAtZeroMomentum :=
    h.toVanishesToSecondOrderAtZeroMomentum.withSymbolZero_comp hg
  weaklyHasSecondFDerivAt_s₁ ν X :=
    (h.weaklyHasSecondFDerivAt_s₁ ν X).congr_of_eventuallyEq
      (eventually_withSymbolZero_comp_s₁ ρ hg ν X)
  weaklyHasSecondFDerivAt_s₁' μ X :=
    (h.weaklyHasSecondFDerivAt_s₁' μ X).congr_of_eventuallyEq
      (eventually_withSymbolZero_comp_s₁' ρ hg μ X)
  weaklyHasSecondFDerivAt_s₂ μ ν X :=
    (h.weaklyHasSecondFDerivAt_s₂ μ ν X).congr_of_eventuallyEq
      (.of_forall fun p ↦ withSymbolZero_comp_s₂ ρ hg.eq_of_nhds p μ ν X)

end HasSecondOrderPartAtZeroMomentum

end VertexSymbols

/-! ### The tadpole and the bubble at zero external momentum -/

section OneLoop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [AddCommGroup W] [Module ℂ W]
  {p' x : P}

/-- **The second derivative of the tadpole is the tadpole of the second derivative of the vertex
of second order**: `T(p', p)_{μν} = (dim E)⁻¹ Σ_a tr s₂(p', p)_{μνa}` is linear in `s₂`. -/
theorem weaklyHasSecondFDerivAt_oneLoopTadpoleNumerator
    {s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    {t₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W}
    (h : ∀ μ ν X, WeaklyHasSecondFDerivAt ℂ (fun p ↦ s₂ p' p μ ν X) (fun u v ↦ t₂ u v μ ν X) x) :
    WeaklyHasSecondFDerivAt ℂ (oneLoopTadpoleNumerator s₂ p')
      (fun u v ↦ oneLoopTadpoleNumerator (fun _ _ ↦ t₂ u v) p' x) x := by
  refine weaklyHasSecondFDerivAt_pi fun μ ↦ weaklyHasSecondFDerivAt_pi fun ν ↦ ?_
  exact ((WeaklyHasSecondFDerivAt.sum fun a _ ↦
    (h μ ν (stdOrthonormalBasis ℝ E a)).map (LinearMap.trace ℂ W)).const_smul _)

/-- **The bubble of vertices of first order, the one vanishing at `p` and the other to the second
order, has the second derivative `0` in `p` there**:
`N(p', p)_{μν} = (dim E)⁻¹ Σ_a tr(s₁'(p' + p, p)_{μa} s₁(p', p)_{νa})` is a sum of traces of
products `O(|p - x|³)`. -/
theorem weaklyHasSecondFDerivAt_oneLoopBubbleNumerator [FiniteDimensional ℂ W]
    {s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W}
    (hs₁ : ∀ ν X, WeaklyContDiffAt ℂ 2 (fun p ↦ s₁ p' p ν X) x)
    (hs₁' : ∀ μ X, WeaklyContDiffAt ℂ 2 (fun p ↦ s₁' (p' + p) p μ X) x)
    (h₁ : ∀ ν X, s₁ p' x ν X = 0) (h₁d : ∀ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ s₁ p' p ν X) x)
    (h₁' : ∀ μ X, s₁' (p' + x) x μ X = 0) :
    WeaklyHasSecondFDerivAt ℂ (oneLoopBubbleNumerator s₁ s₁' p') (fun _ _ ↦ 0) x := by
  refine weaklyHasSecondFDerivAt_pi fun μ ↦ weaklyHasSecondFDerivAt_pi fun ν ↦ ?_
  refine ((WeaklyHasSecondFDerivAt.sum (s := Finset.univ) fun a _ ↦
    WeaklyHasSecondFDerivAt.bilin_of_eq_zero_of_right_eq_zero
      ((LinearMap.mul ℂ (Module.End ℂ W)).compr₂ (LinearMap.trace ℂ W))
      (hs₁' μ (stdOrthonormalBasis ℝ E a)) (h₁' μ _) (hs₁ ν (stdOrthonormalBasis ℝ E a))
      (h₁ ν _) (h₁d ν _)).const_smul ((finrank ℝ E : ℂ)⁻¹)).congr_right fun u v ↦ ?_
  simp

/-- **The bubble of vertex symbols smooth off `S`, vanishing at zero external momentum and at
the plane waves with the derivative, has the second derivative `0` in `p` at `p = 0`**
(`weaklyHasSecondFDerivAt_oneLoopBubbleNumerator`), at a fibre `q ∉ S`; the vertices of first
order are read at `(q, p)` and `(q + p, p)`, regular near `p = 0`. -/
theorem VertexSymbols.IsContDiffOff.weaklyHasSecondFDerivAt_oneLoopBubbleNumerator
    {D V' : Type*} [Finite D] [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    {σ : VertexSymbols E D V' D V'} {S : Set (EuclideanSpace ℝ (Fin 4))}
    {q : EuclideanSpace ℝ (Fin 4)} (hσ : σ.IsContDiffOff 2 S) (hq : q ∉ S)
    (h₁ : ∀ ν X, σ.s₁ q 0 ν X = 0)
    (h₁d : ∀ ν X, WeaklyHasZeroFDerivAt ℂ (fun p ↦ σ.s₁ q p ν X) 0)
    (h₁' : ∀ μ X, σ.s₁' q 0 μ X = 0) :
    WeaklyHasSecondFDerivAt ℂ (oneLoopBubbleNumerator σ.s₁ σ.s₁' q) (fun _ _ ↦ 0) 0 :=
  CoreLean.WilsonLoop.weaklyHasSecondFDerivAt_oneLoopBubbleNumerator
    (hσ.weaklyContDiffAt_s₁_zero_right hq) (hσ.weaklyContDiffAt_s₁'_add_zero_right hq) h₁ h₁d
    fun μ X ↦ by rw [add_zero]; exact h₁' μ X

end OneLoop

end CoreLean.WilsonLoop
