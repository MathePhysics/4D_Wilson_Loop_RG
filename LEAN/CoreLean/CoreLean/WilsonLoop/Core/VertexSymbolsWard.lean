module

public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiffOff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Ward identity of the vertex symbols

Supplement `S-prop:bare-polarisation`, Step 3: "To first order in `β`, `U_β = (e^{iβ_μ})` is the
gauge transform of `1` by `g(x) = e^{-iβ·x}`, so that `D_{U_β} = g D_0 g⁻¹` …; the conjugation by
`g` … enter[s] through commutators with the coordinates `x_μ`, and `[x_μ, P]` has the symbol
`i ∂_{ℓ_μ} P` for translation-invariant `P`".

The coordinates `x_μ` are not functions on a torus, and the source's argument is one of the
infinite lattice.  On the tori the same fact is read off the gauge transformations by the plane
waves, which are periodic.  A family `b ↦ A(b)` of maps of the fields, covariant under the gauge
transformations, `A(b^g) = R'(g) A(b) R(g)⁻¹`, satisfies to first order in `g = e^{iλ}` at
`b = 0`

`DA(0)[dλ] = A(0) ρ(λ) - ρ'(λ) A(0)`,

with `(dλ)_μ(x) = λ(x + e_μ) - λ(x)` the pure gauge field of `λ` and `ρ(λ)`, `ρ'(λ)` the actions
of `λ(x)` at the sites.  At the plane wave `λ = ψ_p ⊗ X` the pure gauge field is
`Σ_ν (e^{ip_ν} - 1) e_ν ψ_p ⊗ X`, and on the fibre of the momentum `p'` this is the **Ward
identity** of the symbols `f₀` of the family at `b = 0` and `s₁` of its vertices of first order
(`VertexSymbols.HasWardIdentityAt`):

`Σ_ν (e^{ip_ν} - 1) s₁(p', p)_{νX} = f₀(p' + p) ρ(X) - ρ'(X) f₀(p')`,

and the same at the conjugate plane waves, with `-p` for `p`.  At `p = 0` it says that `f₀(p')`
intertwines `ρ(X)` and `ρ'(X)` (the covariance under the constant gauge transformations), and its
derivative in `p` at `p = 0` is the source's statement: **the vertex at a constant field is the
derivative of the symbol in the momentum of the fibre**,

`∂_v (f₀ ρ(X))(p') = i Σ_ν v_ν s₁(p', 0)_{νX}`

(`VertexSymbols.HasWardIdentityAt.hasLineDerivAt_f₀_comp`), the symbol `i ∂_{ℓ_μ} P` of the
commutator `[x_μ, P]`.  No differentiability of `f₀` is assumed: the identity gives it, from the
continuity of the vertices in `p`.

The identity is stable under the operations of `VertexSymbols`: sums, composites
(`HasWardIdentityAt.comp`) and inverses (`HasWardIdentityAt.inverse`), so it passes from the
symbols of `D` and `Dᵀ` to those of `(Dᵀ D)⁻¹` and of the products of Step 3.

## Main definitions

* `VertexSymbols.HasWardIdentityAt X r r' σ p' p`: the Ward identity of the symbols `σ` at the fibre
  `p'` and the external momentum `p`, for the direction `X` of the gauge parameter, acting on the
  cells by `r` and `r'`.

## Main statements

* `HasWardIdentityAt.comp`, `HasWardIdentityAt.inverse`, `HasWardIdentityAt.add`, …: the calculus.
* `HasWardIdentityAt.f₀_comp_eq_comp_f₀`: at `p = 0` the symbol at `b = 0` intertwines the
  actions.
* `HasWardIdentityAt.hasLineDerivAt_f₀_comp`, `HasWardIdentityAt.hasLineDerivAt_f₀_comp'`: the
  vertices at the constant fields are the derivatives of the symbol at `b = 0` in the momentum of
  the fibre.
* `IsContDiffOff.continuousAt_s₁_comp`, `IsContDiffOff.continuousAt_s₁'_comp`: the vertices are
  weakly continuous along the curves whose internal lines avoid the singular set.
* `IsContDiffOff.hasLineDerivAt_f₀_comp_single`, `IsContDiffOff.hasLineDerivAt_f₀_comp_single'`:
  the same along the coordinate `μ`, for symbols continuous off a closed set `S`.

## References

* Supplement `S-prop:bare-polarisation` (Step 3), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

/-- **The Ward identity of the vertex symbols** (Supplement `S-prop:bare-polarisation`, Step 3)
at the fibre `p'` and the external momentum `p`, for the direction `X` of the gauge parameter,
which acts on the cells of the source by `r` and on those of the target by `r'`: the vertices of
first order contracted with the pure gauge field of the plane wave are the commutator of the
symbol at `b = 0` with the action,

* `Σ_ν (e^{ip_ν} - 1) s₁(p', p)_{νX} = f₀(p' + p) r - r' f₀(p')`;
* `Σ_μ (e^{-ip_μ} - 1) s₁'(p', p)_{μX} = f₀(p' - p) r - r' f₀(p')` at the conjugate plane waves.

It is the covariance of the family under the gauge transformations to first order, at the gauge
transformations `e^{iλ}`, `λ = ψ_p ⊗ X`, whose pure gauge field `(dλ)_ν = (e^{ip_ν} - 1) ψ_p ⊗ X`
carries the phases of the base points of the bonds (`HasVertexSymbolsAlong`).  For a family
covariant under the gauge group, `r = ρ(X)` and `r' = ρ'(X)` are the actions of `X` on the cells,
and the identity holds for every `X`; a family which depends on a direction `X₀` itself, as the
bracket with a current along `X₀`, satisfies it for the directions which commute with `X₀`. -/
structure HasWardIdentityAt (X : E) (r : Module.End ℂ (D → V')) (r' : Module.End ℂ (D' → W'))
    (σ : VertexSymbols E D V' D' W') (p' p : EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The Ward identity at the plane waves. -/
  s₁ : ∑ ν, (Complex.exp (Complex.I * (p ν : ℂ)) - 1) • σ.s₁ p' p ν X =
    σ.f₀ (p' + p) ∘ₗ r - r' ∘ₗ σ.f₀ p'
  /-- The Ward identity at the conjugate plane waves. -/
  s₁' : ∑ μ, (Complex.exp (-(Complex.I * (p μ : ℂ))) - 1) • σ.s₁' p' p μ X =
    σ.f₀ (p' - p) ∘ₗ r - r' ∘ₗ σ.f₀ p'

namespace HasWardIdentityAt

variable {X : E} {r : Module.End ℂ (D → V')} {r' : Module.End ℂ (D' → W')}
  {r'' : Module.End ℂ (D'' → U')} {σ σ' : VertexSymbols E D V' D' W'}
  {p' p : EuclideanSpace ℝ (Fin 4)}

/-! ### The calculus -/

/-- The symbols `0` satisfy the Ward identity. -/
theorem zero : (0 : VertexSymbols E D V' D' W').HasWardIdentityAt X r r' p' p :=
  ⟨by simp, by simp⟩

/-- Sums of symbols with the Ward identity satisfy it. -/
theorem add (h : σ.HasWardIdentityAt X r r' p' p) (h' : σ'.HasWardIdentityAt X r r' p' p) :
    (σ + σ').HasWardIdentityAt X r r' p' p where
  s₁ := by
    simp only [add_s₁, add_f₀, Pi.add_apply, smul_add, Finset.sum_add_distrib, h.s₁, h'.s₁,
      LinearMap.add_comp, LinearMap.comp_add]
    abel
  s₁' := by
    simp only [add_s₁', add_f₀, Pi.add_apply, smul_add, Finset.sum_add_distrib, h.s₁', h'.s₁',
      LinearMap.add_comp, LinearMap.comp_add]
    abel

/-- Negatives of symbols with the Ward identity satisfy it. -/
theorem neg (h : σ.HasWardIdentityAt X r r' p' p) : (-σ).HasWardIdentityAt X r r' p' p where
  s₁ := by
    simp only [neg_s₁, neg_f₀, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, h.s₁,
      LinearMap.neg_comp, LinearMap.comp_neg]
    abel
  s₁' := by
    simp only [neg_s₁', neg_f₀, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, h.s₁',
      LinearMap.neg_comp, LinearMap.comp_neg]
    abel

/-- Differences of symbols with the Ward identity satisfy it. -/
theorem sub (h : σ.HasWardIdentityAt X r r' p' p) (h' : σ'.HasWardIdentityAt X r r' p' p) :
    (σ - σ').HasWardIdentityAt X r r' p' p :=
  sub_eq_add_neg σ σ' ▸ h.add h'.neg

/-- **A constant family satisfies the Ward identity if its symbol intertwines the actions**
between the fibres `p'` and `p' ± p`: its vertices vanish. -/
theorem const {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (h : c₀ (p' + p) ∘ₗ r = r' ∘ₗ c₀ p') (h' : c₀ (p' - p) ∘ₗ r = r' ∘ₗ c₀ p') :
    (VertexSymbols.const c₀ : VertexSymbols E D V' D' W').HasWardIdentityAt X r r' p' p :=
  ⟨by simp [h], by simp [h']⟩

/-- **The Ward identity reads the symbol at `b = 0` at the fibres `p'` and `p' ± p` only**: it
holds for the symbols with the symbol at `b = 0` replaced by one which agrees with it there
(`withSymbolZero`). -/
theorem withSymbolZero (h : σ.HasWardIdentityAt X r r' p' p)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hg : g₀ p' = σ.f₀ p')
    (hg₁ : g₀ (p' + p) = σ.f₀ (p' + p)) (hg₁' : g₀ (p' - p) = σ.f₀ (p' - p)) :
    (σ.withSymbolZero g₀).HasWardIdentityAt X r r' p' p :=
  ⟨by simpa only [withSymbolZero_s₁, withSymbolZero_f₀, hg, hg₁] using h.s₁,
    by simpa only [withSymbolZero_s₁', withSymbolZero_f₀, hg, hg₁'] using h.s₁'⟩

/-- **The composite of families with the Ward identity satisfies it** (Supplement
`S-prop:bare-polarisation`, Step 3, "by Leibniz"): by the Leibniz rule of the vertices
(`VertexSymbols.comp`), the commutators of the two factors with the actions telescope,
`g₀(p' + p) (f₀(p' + p) r - r' f₀(p')) + (g₀(p' + p) r' - r'' g₀(p')) f₀(p')`. -/
theorem comp {τ : VertexSymbols E D' W' D'' U'} (hτ : τ.HasWardIdentityAt X r' r'' p' p)
    (hσ : σ.HasWardIdentityAt X r r' p' p) : (τ.comp σ).HasWardIdentityAt X r r'' p' p where
  s₁ := by
    ext u : 1
    have h₁ := LinearMap.congr_fun hτ.s₁ (σ.f₀ p' u)
    have h₂ := congrArg (τ.f₀ (p' + p)) (LinearMap.congr_fun hσ.s₁ u)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sum, map_smul, map_sub] at h₁ h₂
    simp only [comp_s₁, comp_f₀, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, smul_add, Finset.sum_add_distrib, h₁, h₂]
    abel
  s₁' := by
    ext u : 1
    have h₁ := LinearMap.congr_fun hτ.s₁' (σ.f₀ p' u)
    have h₂ := congrArg (τ.f₀ (p' - p)) (LinearMap.congr_fun hσ.s₁' u)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sum, map_smul, map_sub] at h₁ h₂
    simp only [comp_s₁', comp_f₀, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, smul_add, Finset.sum_add_distrib, h₁, h₂]
    abel

/-- **The inverses of a family with the Ward identity satisfy it** (Supplement
`S-prop:bare-polarisation`, Step 3: the factor `S_D = (Dᵀ D)⁻²`), with the actions exchanged:
for `g₀` inverse to the symbol at `b = 0` at the fibres `p'` and `p' ± p`, the expansion of the
inverse (`VertexSymbols.inverse`) gives `-g₀ (f₀ r - r' f₀) g₀ = g₀ r' - r g₀`. -/
theorem inverse (h : σ.HasWardIdentityAt X r r' p' p)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg : σ.f₀ p' ∘ₗ g₀ p' = LinearMap.id)
    (hg₁ : g₀ (p' + p) ∘ₗ σ.f₀ (p' + p) = LinearMap.id)
    (hg₁' : g₀ (p' - p) ∘ₗ σ.f₀ (p' - p) = LinearMap.id) :
    (σ.inverse g₀).HasWardIdentityAt X r' r p' p where
  s₁ := by
    ext w : 1
    have h₁ := congrArg (g₀ (p' + p)) (LinearMap.congr_fun h.s₁ (g₀ p' w))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sum, map_smul, map_sub] at h₁
    rw [show g₀ (p' + p) (σ.f₀ (p' + p) (r (g₀ p' w))) = r (g₀ p' w) from
      LinearMap.congr_fun hg₁ _, show σ.f₀ p' (g₀ p' w) = w from LinearMap.congr_fun hg w] at h₁
    simp only [inverse_s₁, inverse_f₀, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_neg,
      Finset.sum_neg_distrib, h₁, neg_sub]
  s₁' := by
    ext w : 1
    have h₁ := congrArg (g₀ (p' - p)) (LinearMap.congr_fun h.s₁' (g₀ p' w))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sum, map_smul, map_sub] at h₁
    rw [show g₀ (p' - p) (σ.f₀ (p' - p) (r (g₀ p' w))) = r (g₀ p' w) from
      LinearMap.congr_fun hg₁' _, show σ.f₀ p' (g₀ p' w) = w from LinearMap.congr_fun hg w] at h₁
    simp only [inverse_s₁', inverse_f₀, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.comp_apply, smul_neg,
      Finset.sum_neg_distrib, h₁, neg_sub]

/-! ### Zero external momentum -/

/-- **At zero external momentum the symbol at `b = 0` intertwines the actions**: the Ward
identity at `p = 0`, the covariance under the constant gauge transformations. -/
theorem f₀_comp_eq_comp_f₀ (h : σ.HasWardIdentityAt X r r' p' 0) :
    σ.f₀ p' ∘ₗ r = r' ∘ₗ σ.f₀ p' := by
  have := h.s₁
  simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self,
    zero_smul, Finset.sum_const_zero, add_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- The derivative of `t ↦ e^{itc} - 1` at `t = 0` is `ic`. -/
private theorem hasDerivAt_exp_mul_sub_one (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * c : ℝ) : ℂ)) - 1)
      (Complex.I * (c : ℂ)) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t * c : ℝ) : ℂ)) (Complex.I * (c : ℂ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).ofReal_comp).const_mul Complex.I
  simpa using h.cexp.sub_const 1

/-- **The vertices at the constant fields are the derivatives of the symbol in the momentum of
the fibre** (Supplement `S-prop:bare-polarisation`, Step 3: "`[x_μ, P]` has the symbol
`i ∂_{ℓ_μ} P` for translation-invariant `P`"): if the Ward identity holds at the external momenta
`tv` near `t = 0` and the vertices `s₁(p', tv)_{νX}` are weakly continuous in `t` at `0`, then
`f₀ r` has, weakly, the derivative `i Σ_ν v_ν s₁(p', 0)_{νX}` at `p'` along `v`.

The differentiability of `f₀` is a conclusion: by the identity,
`f₀(p' + tv) r = r' f₀(p') + Σ_ν (e^{itv_ν} - 1) s₁(p', tv)_{νX}`. -/
theorem hasLineDerivAt_f₀_comp {v : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ᶠ t : ℝ in 𝓝 0, σ.HasWardIdentityAt X r r' p' (t • v))
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ)
    (hc : ∀ ν, ContinuousAt (fun t : ℝ ↦ φ (σ.s₁ p' (t • v) ν X)) 0) :
    HasLineDerivAt ℝ (fun q ↦ φ (σ.f₀ q ∘ₗ r))
      (∑ ν, Complex.I * (v ν : ℂ) * φ (σ.s₁ p' 0 ν X)) p' v := by
  have key : (fun t : ℝ ↦ φ (σ.f₀ (p' + t • v) ∘ₗ r)) =ᶠ[𝓝 0] fun t ↦
      φ (r' ∘ₗ σ.f₀ p') + ∑ ν, φ (σ.s₁ p' (t • v) ν X) *
        (Complex.exp (Complex.I * ((t * v ν : ℝ) : ℂ)) - 1) := by
    filter_upwards [h] with t ht
    rw [eq_add_of_sub_eq' ht.s₁.symm]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, PiLp.smul_apply, mul_comm]
  have hd : HasDerivAt (fun t : ℝ ↦ φ (r' ∘ₗ σ.f₀ p') + ∑ ν, φ (σ.s₁ p' (t • v) ν X) *
      (Complex.exp (Complex.I * ((t * v ν : ℝ) : ℂ)) - 1))
      (∑ ν, φ (σ.s₁ p' ((0 : ℝ) • v) ν X) * (Complex.I * (v ν : ℂ))) 0 :=
    (HasDerivAt.fun_sum fun ν _ ↦ (hc ν).hasDerivAt_mul_of_eq_zero
      (hasDerivAt_exp_mul_sub_one (v ν)) (by simp)).const_add _
  refine (hd.congr_of_eventuallyEq key).congr_deriv ?_
  simp only [zero_smul, mul_comm]

/-- **The vertices at the constant fields are the derivatives of the symbol in the momentum of
the fibre**, at the conjugate plane waves: the twin of `hasLineDerivAt_f₀_comp`, with the
derivative `i Σ_μ v_μ s₁'(p', 0)_{μX}` along `v`.  By the identity,
`f₀(p' - tv) r = r' f₀(p') + Σ_μ (e^{-itv_μ} - 1) s₁'(p', tv)_{μX}`. -/
theorem hasLineDerivAt_f₀_comp' {v : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ᶠ t : ℝ in 𝓝 0, σ.HasWardIdentityAt X r r' p' (t • v))
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ)
    (hc : ∀ μ, ContinuousAt (fun t : ℝ ↦ φ (σ.s₁' p' (t • v) μ X)) 0) :
    HasLineDerivAt ℝ (fun q ↦ φ (σ.f₀ q ∘ₗ r))
      (∑ μ, Complex.I * (v μ : ℂ) * φ (σ.s₁' p' 0 μ X)) p' v := by
  have key : (fun t : ℝ ↦ φ (σ.f₀ (p' + t • -v) ∘ₗ r)) =ᶠ[𝓝 0] fun t ↦
      φ (r' ∘ₗ σ.f₀ p') + ∑ μ, φ (σ.s₁' p' (t • v) μ X) *
        (Complex.exp (Complex.I * ((t * -v μ : ℝ) : ℂ)) - 1) := by
    filter_upwards [h] with t ht
    rw [smul_neg, ← sub_eq_add_neg, eq_add_of_sub_eq' ht.s₁'.symm]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, PiLp.smul_apply, mul_comm,
      Complex.ofReal_mul, Complex.ofReal_neg, mul_neg]
  have hd : HasDerivAt (fun t : ℝ ↦ φ (r' ∘ₗ σ.f₀ p') + ∑ μ, φ (σ.s₁' p' (t • v) μ X) *
      (Complex.exp (Complex.I * ((t * -v μ : ℝ) : ℂ)) - 1))
      (∑ μ, φ (σ.s₁' p' ((0 : ℝ) • v) μ X) * (Complex.I * ((-v μ : ℝ) : ℂ))) 0 :=
    (HasDerivAt.fun_sum fun μ _ ↦ (hc μ).hasDerivAt_mul_of_eq_zero
      (hasDerivAt_exp_mul_sub_one (-v μ)) (by simp)).const_add _
  have hneg : HasLineDerivAt ℝ (fun q ↦ φ (σ.f₀ q ∘ₗ r))
      (∑ μ, φ (σ.s₁' p' ((0 : ℝ) • v) μ X) * (Complex.I * ((-v μ : ℝ) : ℂ))) p' (-v) :=
    hd.congr_of_eventuallyEq key
  convert hneg.smul (-1 : ℝ) using 1
  · simp only [zero_smul, Complex.ofReal_neg, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_smul,
      one_smul, neg_neg, mul_comm]
  · rw [neg_smul, one_smul, neg_neg]

end HasWardIdentityAt

/-! ### Symbols continuous off a set -/

namespace IsContDiffOff

variable {X : E} {r : Module.End ℂ (D → V')} {r' : Module.End ℂ (D' → W')}
  {σ : VertexSymbols E D V' D' W'} {S : Set (EuclideanSpace ℝ (Fin 4))}
  {p' : EuclideanSpace ℝ (Fin 4)}

/-- The external momenta `tv` tend to `0` with `t`. -/
private theorem eventually_smul {P : EuclideanSpace ℝ (Fin 4) → Prop}
    (h : ∀ᶠ p in 𝓝 0, P p) (v : EuclideanSpace ℝ (Fin 4)) : ∀ᶠ t : ℝ in 𝓝 0, P (t • v) :=
  ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 4))
    (zero_smul ℝ v)).eventually h

/-- **The vertices at the plane waves are weakly continuous along the curves whose internal lines
avoid `S`**: for `q`, `p` continuous at `t` with `q(t)`, `q(t) + p(t) ∉ S`, the vertex
`s₁(q(·), p(·))_{νX}` is weakly continuous at `t`.  The joint continuity of `s₁`
(`IsContDiffOff.weaklyContDiffAt_s₁`), in the form in which it is used: along a line of external
momenta at a fixed fibre, or along the fibres at a fixed external momentum. -/
theorem continuousAt_s₁_comp {T : Type*} [TopologicalSpace T] (hσ : σ.IsContDiffOff 0 S)
    {q p : T → EuclideanSpace ℝ (Fin 4)} {t : T} (hq : ContinuousAt q t) (hp : ContinuousAt p t)
    (hqt : q t ∉ S) (hqp : q t + p t ∉ S) (ν : Fin 4) (X : E)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    ContinuousAt (fun t ↦ φ (σ.s₁ (q t) (p t) ν X)) t :=
  ContinuousAt.comp_of_eq
    (g := fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ φ (σ.s₁ x.1 x.2 ν X))
    (hσ.weaklyContDiffAt_s₁ ν X _ _ hqt hqp φ).continuousAt (hq.prodMk hp) rfl

/-- **The vertices at the conjugate plane waves are weakly continuous along the curves whose
internal lines avoid `S`**: the twin of `continuousAt_s₁_comp`, with `q(t)`, `q(t) - p(t) ∉ S`. -/
theorem continuousAt_s₁'_comp {T : Type*} [TopologicalSpace T] (hσ : σ.IsContDiffOff 0 S)
    {q p : T → EuclideanSpace ℝ (Fin 4)} {t : T} (hq : ContinuousAt q t) (hp : ContinuousAt p t)
    (hqt : q t ∉ S) (hqp : q t - p t ∉ S) (μ : Fin 4) (X : E)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    ContinuousAt (fun t ↦ φ (σ.s₁' (q t) (p t) μ X)) t :=
  ContinuousAt.comp_of_eq
    (g := fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ φ (σ.s₁' x.1 x.2 μ X))
    (hσ.weaklyContDiffAt_s₁' μ X _ _ hqt hqp φ).continuousAt (hq.prodMk hp) rfl

/-- **The vertices at the constant fields are weakly continuous in the fibre** off `S`: the
restriction of the joint continuity of `s₁` to zero external momentum
(`continuousAt_s₁_comp`). -/
theorem continuousAt_s₁_zero_right (hσ : σ.IsContDiffOff 0 S) (hp' : p' ∉ S) (ν : Fin 4) (X : E)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    ContinuousAt (fun q ↦ φ (σ.s₁ q 0 ν X)) p' :=
  hσ.continuousAt_s₁_comp continuousAt_id continuousAt_const hp' (by rwa [add_zero]) ν X φ

/-- **The vertex at the constant field of the direction `μ` is the derivative of the symbol in
the coordinate `μ` of the momentum of the fibre** (Supplement `S-prop:bare-polarisation`, Step 3:
"`[x_μ, P]` has the symbol `i ∂_{ℓ_μ} P`"), for symbols weakly continuous off `S`, at a fibre
`p' ∉ S` at which the Ward identity holds at the small external momenta:
`∂_μ (f₀ r)(p') = i s₁(p', 0)_{μX}`, weakly (`HasWardIdentityAt.hasLineDerivAt_f₀_comp`). -/
theorem hasLineDerivAt_f₀_comp_single (hσ : σ.IsContDiffOff 0 S) (hp' : p' ∉ S)
    (h : ∀ᶠ p in 𝓝 0, σ.HasWardIdentityAt X r r' p' p) (μ : Fin 4)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    HasLineDerivAt ℝ (fun q ↦ φ (σ.f₀ q ∘ₗ r)) (Complex.I * φ (σ.s₁ p' 0 μ X)) p'
      (EuclideanSpace.single μ 1) := by
  convert HasWardIdentityAt.hasLineDerivAt_f₀_comp (eventually_smul h _) φ fun ν ↦
    hσ.continuousAt_s₁_comp (p := fun t : ℝ ↦ t • EuclideanSpace.single μ 1) continuousAt_const
      (by fun_prop) hp' (by rwa [zero_smul, add_zero]) ν X φ using 1
  simp [apply_ite, ite_mul]

/-- The twin of `hasLineDerivAt_f₀_comp_single` at the conjugate plane waves:
`∂_μ (f₀ r)(p') = i s₁'(p', 0)_{μX}`, weakly (`HasWardIdentityAt.hasLineDerivAt_f₀_comp'`). -/
theorem hasLineDerivAt_f₀_comp_single' (hσ : σ.IsContDiffOff 0 S) (hp' : p' ∉ S)
    (h : ∀ᶠ p in 𝓝 0, σ.HasWardIdentityAt X r r' p' p) (μ : Fin 4)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    HasLineDerivAt ℝ (fun q ↦ φ (σ.f₀ q ∘ₗ r)) (Complex.I * φ (σ.s₁' p' 0 μ X)) p'
      (EuclideanSpace.single μ 1) := by
  convert HasWardIdentityAt.hasLineDerivAt_f₀_comp' (eventually_smul h _) φ fun ν ↦
    hσ.continuousAt_s₁'_comp (p := fun t : ℝ ↦ t • EuclideanSpace.single μ 1) continuousAt_const
      (by fun_prop) hp' (by rwa [zero_smul, sub_zero]) ν X φ using 1
  simp [apply_ite, ite_mul]

/-- **The vertices at the constant fields at the plane waves and at their conjugates agree**, under
every linear form: at the momentum `0` the plane wave and its conjugate are the same constant
field, and both vertices are the derivative of the symbol at `b = 0`
(`hasLineDerivAt_f₀_comp_single`, `hasLineDerivAt_f₀_comp_single'`). -/
theorem apply_s₁_zero_right_eq_apply_s₁' (hσ : σ.IsContDiffOff 0 S) (hp' : p' ∉ S)
    (h : ∀ᶠ p in 𝓝 0, σ.HasWardIdentityAt X r r' p' p) (μ : Fin 4)
    (φ : ((D → V') →ₗ[ℂ] (D' → W')) →ₗ[ℂ] ℂ) :
    φ (σ.s₁ p' 0 μ X) = φ (σ.s₁' p' 0 μ X) :=
  mul_left_cancel₀ Complex.I_ne_zero ((hσ.hasLineDerivAt_f₀_comp_single hp' h μ φ).unique
    (hσ.hasLineDerivAt_f₀_comp_single' hp' h μ φ))

end IsContDiffOff

end CoreLean.WilsonLoop.VertexSymbols
