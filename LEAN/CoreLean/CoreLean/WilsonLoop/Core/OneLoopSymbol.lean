module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres
public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# The symbol of the one-loop integrand from the symbols of the propagator and the vertices

Supplement `S-sec:symbols`, "Symbols": "`𝓜` is the one-loop integrand of its Bloch form, with
internal lines at the quasi-momenta `p'` and `p' + p` … For `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses,
projections, and Schur complements are taken fibrewise".

For a family `A` of operators of the fields of the tori `(ℤ/K)^4`, covariant under all the
translations near `0`, with a block inverse `b` of `A(0)` which commutes with them, the one-loop
integrand at the fibre `χ = ψ_{q'}` and the plane wave of `q` (`blochFibreIntegrand`) is a trace
of products of Bloch fibres (`blochFibreIntegrand_apply_eq_trace_blochFibre`): the fibres at `χ`
and `ψ_q + χ` of the propagator `b̃`, of the vertices of first order `Ã₁[w ⊗ X]`
(`complexVertex`) at the plane waves `w` of `q` and their conjugates, and of the vertex of second
order `Ã₂[w̄ ⊗ X, w ⊗ X]` (`complexVertex₂`).  If each of these fibres is a function of the
momenta `(p_{q'}, p_q)` alone, periodic and continuous off its singular points, that is, a symbol
of the family on the labels of the tori (`IsTorusSymbolOf`), then so is the integrand: its symbol
is the trace formula `oneLoopSymbol` of the symbols
(`isTorusSymbolOf_blochFibreIntegrand`):

`𝓜(p', p)_{μν} = (dim E)⁻¹ Σ_a [tr(s₀(p') s₂(p', p)_{μνa})
  - tr(s₀(p') s₁'(p' + p, p)_{μa} s₀(p' + p) s₁(p', p)_{νa})]`,

`s₀` the symbol of the propagator, `s₁` and `s₁'` those of the vertices at the plane waves and at
their conjugates, `s₂` that of the vertex of second order.  The singular points are those of the
propagators: `p' ≡ 0` for `s₀(p')` and `p' ≡ -p` for `s₀(p' + p)`; the vertex of second order
may in addition be singular at `p' ≡ p` (an internal line at `p' - p`, `blochFibreIntegrand`).

## Main definitions

* `oneLoopSymbol s₀ s₁ s₁' s₂`: the trace formula of the one-loop integrand in the symbols.
* `HasVertexSymbolsAlong l c c' e e' A s₁ s₁' s₂`: the vertices of a family of maps of tori along
  a filter `l` have the symbols `s₁`, `s₁'`, `s₂`; `HasVertexSymbols` for all the tori.

## Main statements

* `isTorusSymbolAlong_blochFibreIntegrand`: **the integrand has the symbol `oneLoopSymbol`** when
  the propagator and the vertices have symbols, on a family of tori along a filter;
  `isTorusSymbolOf_blochFibreIntegrand` on all the tori.
* `isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj`: the propagator of an
  operator regularised on the coset `ℤψ_q` by the real Bloch projection has the inverse of the
  symbol of the operator as symbol.
* `blochFibre_extendHom_eq_zero_of_comp_realBlochProj`,
  `isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj`: a map which factors through the
  real Bloch projection onto the coset `ℤψ_q` vanishes on the fibres off the coset, so its symbol
  is `0`.

## Implementation notes

* The operators on the cells `D → V'` carry any topology of a finite module
  (`IsModuleTopology`): products and traces are then continuous, so that the continuity of the
  symbols gives that of the trace formula.  On a finite-dimensional space all these topologies
  agree.
* The vertex at the conjugate plane waves is given its own symbol `s₁'`, read at the fibre
  `ψ_q + χ` of its source: the family `A` may depend on the label `q` (the operators of the cosets
  of `ψ_q` do, through the projections onto the coset `ℤψ_q`).
* The plane waves of the vertices are those of `planeWaveField`, with the phase of the base point
  of a bond, where the source's vertex symbols (`S-eq:vertex-symbols`) use the phase of its
  midpoint: `s₁ = e^{-ip_ν/2} v¹`, `s₁' = e^{ip_μ/2} v̄¹`, and `oneLoopSymbol` is the source's
  integrand conjugated by `diag(e^{ip_μ/2})`, with the same traces.  The base-point phases are
  needed for the periodicity modulo `2π` in `p` (`IsTorusSymbolOf`); the midpoint phases are
  periodic modulo `4π` only.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`,
  `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open EuclideanSpace Filter Finset Function Module Representation
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

/-! ### The trace formula -/

section Formula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P W : Type*} [Add P] [AddCommGroup W] [Module ℂ W]

/-- **The one-loop integrand in the symbols of the propagator and the vertices** (Supplement
`S-sec:symbols`, "Symbols"; `S-eq:bubble`): the matrix with the entries
`(dim E)⁻¹ Σ_a [tr(s₀(p') s₂(p', p)_{μνa})
- tr(s₀(p') s₁'(p' + p, p)_{μa} s₀(p' + p) s₁(p', p)_{νa})]`, `a` running over the orthonormal
basis of `E`: a vertex and a bubble with the propagators `s₀(p')` and `s₀(p' + p)`.  For `s₀`
the symbol of the propagator, `s₁`, `s₁'` those of the vertices at the plane waves of `p` and at
their conjugates, and `s₂` that of the vertex of second order, it is the symbol of the one-loop
integrand (`isTorusSymbolOf_blochFibreIntegrand`). -/
def oneLoopSymbol (s₀ : P → Module.End ℂ W) (s₁ s₁' : P → P → Fin 4 → E → Module.End ℂ W)
    (s₂ : P → P → Fin 4 → Fin 4 → E → Module.End ℂ W) (p' p : P) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν ↦ (finrank ℝ E : ℂ)⁻¹ * ∑ a,
    (LinearMap.trace ℂ W (s₀ p' * s₂ p' p μ ν (stdOrthonormalBasis ℝ E a)) -
      LinearMap.trace ℂ W (s₀ p' * s₁' (p' + p) p μ (stdOrthonormalBasis ℝ E a) * s₀ (p' + p) *
        s₁ p' p ν (stdOrthonormalBasis ℝ E a)))

end Formula

/-! ### The symbols of the vertices -/

section Vertices

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' V W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)] [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]

variable (l : Filter α) in
/-- **The vertices of a family of maps of the tori have symbols** (Supplement `S-sec:symbols`,
"Symbols", and `S-eq:vertex-symbols`): on the labels of the tori `(ℤ/K_a)^4` of a family along a
filter `l`, the fibres of the vertices of the family `A_a(q)` at the plane waves of `q` are
functions of the momenta `p'` of the fibre and `p` of the label, periodic and continuous off their
singular points (`IsTorusSymbolAlong`):

* the fibre at `ψ_{q'}` of the vertex `Ã₁[e_ν ψ_q ⊗ X]` (`complexVertex`), from the fibre `p'` to
  the fibre `p' + p`, is `s₁(p', p)_{νX}`, regular off `p' ≡ 0, -p`;
* the fibre at `ψ_{q'}` of the vertex `Ã₁[e_μ ψ̄_q ⊗ X]` at the conjugate plane wave, from the
  fibre `p'` to the fibre `p' - p`, is `s₁'(p', p)_{μX}`, regular off `p' ≡ 0, p`;
* the fibre at `ψ_{q'}` of the vertex of second order `Ã₂[e_μ ψ̄_q ⊗ X, e_ν ψ_q ⊗ X]`
  (`complexVertex₂`) is `s₂(p', p)_{μνX}`, regular off `p' ≡ 0, ±p`.

The maps go from the real fields `V_a`, a real form of the complex fields `Y_a → V'` with the
fundamental charts `c a`, to the real fields `W_a`, a real form of `Y'_a → W'` with the charts
`c' a`: the families of operators of the one-loop integrands are those with `c' = c`, `e' = e`
(`isTorusSymbolOf_blochFibreIntegrand`), and their factors, such as the covariant derivative from
the `0`-forms to the `1`-forms, are families between different spaces
(`HasVertexSymbolsAlong.comp`).

The singular points allow internal lines at `p' + p` in `s₁`, at `p' - p` in `s₁'`, and at both
in `s₂`, as the vertices of the operators of the cosets have (Supplement
`S-prop:bare-polarisation`, Step 2).

The plane waves are those of `planeWaveField`, with the phase `e^{ip·x}` of the base point `x` of
the bond `(μ, x)`, where the source's vertex symbols `v¹`, `v²` (`S-eq:vertex-symbols`) carry the
phase `e^{ip·(x + e_μ/2)}` of its midpoint.  So `s₁(p', p)_ν = e^{-ip_ν/2} v¹`, `s₁'` carries
`e^{ip_μ/2}`, and the one-loop integrand is that of the source conjugated by the diagonal matrix
`diag(e^{ip_μ/2})`: its traces are unchanged.  The base-point phases make the symbols periodic
modulo `2π` in `p`, as `IsTorusSymbolOf` asks; the midpoint phases are only periodic modulo
`4π`. -/
structure HasVertexSymbolsAlong (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a))
    (e : ∀ a, RealForm (V a) (Y a → V')) (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a)
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W'))
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')) : Prop where
  /-- The vertices at the plane waves have the symbols `s₁`. -/
  vertex : ∀ ν X, IsTorusSymbolAlong l K {0, 1} (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexVertex (e a) (e' a) (A a q) X (planeWaveField q (Pi.single ν 1))))
      fun p' p ↦ s₁ p' p ν X
  /-- The vertices at the conjugate plane waves have the symbols `s₁'`. -/
  vertex' : ∀ μ X, IsTorusSymbolAlong l K {-1, 0} (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q')
      (complexVertex (e a) (e' a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))))
      fun p' p ↦ s₁' p' p μ X
  /-- The vertices of second order have the symbols `s₂`. -/
  vertex₂ : ∀ μ ν X, IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibre (c a) (c' a)
    (planeWave q') (complexVertex₂ (e a) (e' a) (A a q) X (star (planeWaveField q (Pi.single μ 1)))
      (planeWaveField q (Pi.single ν 1)))) fun p' p ↦ s₂ p' p μ ν X

/-- **The vertices of a family of maps of the tori `(ℤ/K)^4`, `K : ℕ+`, have symbols**
(`HasVertexSymbolsAlong` for the family of all the tori). -/
abbrev HasVertexSymbols {Y Y' V W : ℕ+ → Type*} [∀ K : ℕ+, AddAction (Site K) (Y K)]
    [∀ K : ℕ+, AddAction (Site K) (Y' K)] [∀ K, NormedAddCommGroup (V K)]
    [∀ K, NormedSpace ℝ (V K)] [∀ K, NormedAddCommGroup (W K)] [∀ K, NormedSpace ℝ (W K)]
    (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    (c' : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D' (Y' K))
    (e : ∀ K : ℕ+, RealForm (V K) (Y K → V')) (e' : ∀ K : ℕ+, RealForm (W K) (Y' K → W'))
    (A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] W K)
    (s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W'))
    (s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')) : Prop :=
  HasVertexSymbolsAlong atTop (K := fun K : ℕ+ ↦ (K : ℕ)) c c' e e' A s₁ s₁' s₂

end Vertices

/-! ### The symbol of the integrand -/

section Symbol

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, Finite (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, InnerProductSpace ℝ (V a)] [∀ a, FiniteDimensional ℝ (V a)]

variable [IsModuleTopology ℂ (Module.End ℂ (D → V'))]

/-- **The one-loop integrand has a symbol when the propagator and the vertices have symbols**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses, projections, and
Schur complements are taken fibrewise").  Let `A_a(q)` be families of operators of the real fields
`V_a` of the tori `(ℤ/K_a)^4` of a family along a filter `l`, real forms of the complex fields
`Y_a → V'` with a fundamental chart of cell `D`, covariant near `0` under all the translations,
and `b_a(q)` block inverses of `A_a(q)(0)` commuting with them.  If, on the labels of the tori, the
fibres of the propagator `b̃_a(q)` have the symbol `s₀(p')`, regular off `p' ≡ 0`, and the
vertices have the symbols `s₁`, `s₁'`, `s₂` (`HasVertexSymbolsAlong`), then the one-loop
integrand `blochFibreIntegrand` at the plane wave of `q` has the symbol
`oneLoopSymbol s₀ s₁ s₁' s₂`, regular off `p' ≡ 0, ±p`.

The integrand is a trace of products of the fibres
(`blochFibreIntegrand_apply_eq_trace_blochFibre`), with the internal line at the fibre
`ψ_q + ψ_{q'}`, of the label `q' + q`; so its symbol is built from those of the factors by the
operations on symbols, the composition along the shift `p' ↦ p' + p` among them
(`IsTorusSymbolAlong.map₂_shift`).  The operators on the cells carry their topology of a
finite-dimensional module, in which products and traces are continuous.

The covariance of the family and the commutation of the propagators with the translations need
only hold eventually along `l`. -/
theorem isTorusSymbolAlong_blochFibreIntegrand
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')}
    (hρσ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}
    (hA : ∀ᶠ a in l, ∀ q,
      (translation ℝ E (Site (K a)) (Fin 4 × Site (K a))).IsCovariantNear (ρ a) (ρ a) (A a q) 0)
    {b : ∀ a, Site (K a) → V a →L[ℝ] V a}
    (hb : ∀ᶠ a in l, ∀ q, (ρ a).IsIntertwiningMap (ρ a) (b a q : V a →ₗ[ℝ] V a))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      Module.End ℂ (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolAlong l K {0} (fun a q' q ↦
      blochFibre (c a) (c a) (planeWave q') ((e a).extend (b a q : V a →ₗ[ℝ] V a)))
        fun p' _ ↦ s₀ p')
    (hv : HasVertexSymbolsAlong l c c e e A s₁ s₁' s₂) :
    IsTorusSymbolAlong l K {-1, 0, 1} (fun a q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site (K a)) (Y a)) (e a) (b a q) (A a q) q (planeWave q'))
      (oneLoopSymbol s₀ s₁ s₁' s₂) := by
  obtain ⟨h₁, h₁', h₂⟩ := hv
  have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ (D → V'))
  have htr : Continuous (LinearMap.trace ℂ (D → V')) :=
    IsModuleTopology.continuous_of_linearMap _
  have h₀' := h₀.mono (S' := {-1, 0, 1}) (by decide)
  refine .pi fun μ ↦ .pi fun ν ↦ ?_
  -- the vertex, with the propagator at `p'`
  have hver (i : Fin (finrank ℝ E)) :=
    (h₀'.map₂ (h₂ μ ν (stdOrthonormalBasis ℝ E i)) continuous_mul).map htr
  -- the bubble, with the propagators at `p'` and at `p' + p`
  have hbub (i : Fin (finrank ℝ E)) :=
    (h₀'.map₂ ((((h₁ ν (stdOrthonormalBasis ℝ E i)).map₂_shift h₀ 1 continuous_mul).map₂_shift
      (h₁' μ (stdOrthonormalBasis ℝ E i)) 1 continuous_mul).mono (by decide))
      continuous_mul).map htr
  refine ((IsTorusSymbolAlong.sum univ fun i _ ↦ (hver i).sub (hbub i)).const_smul
    (finrank ℝ E : ℂ)⁻¹).congr' ((hA.and hb).mono fun a ha q' q ↦ ?_) fun p' p ↦ ?_
  · rw [blochFibreIntegrand_apply_eq_trace_blochFibre (c a) (hρσ a) (ha.1 q) (ha.2 q),
      one_zsmul, add_comm q', planeWave_add]
    simp only [smul_eq_mul, mul_assoc]
  · simp only [oneLoopSymbol, Matrix.of_apply, one_zsmul, smul_eq_mul, mul_assoc]

/-- **The one-loop integrand on the tori `(ℤ/K)^4`, `K : ℕ+`, has a symbol** when the propagator
and the vertices have symbols (`isTorusSymbolAlong_blochFibreIntegrand` for the family of all the
tori). -/
theorem isTorusSymbolOf_blochFibreIntegrand {Y V : ℕ+ → Type*}
    [∀ K : ℕ+, AddAction (Site K) (Y K)] [∀ K, Finite (Y K)] [∀ K, NormedAddCommGroup (V K)]
    [∀ K, InnerProductSpace ℝ (V K)] [∀ K, FiniteDimensional ℝ (V K)]
    (c : ∀ K : ℕ+, AddAction.FundamentalChart (Site K) D (Y K))
    {ρ : ∀ K : ℕ+, Representation ℝ (Multiplicative (Site K)) (V K)}
    {e : ∀ K : ℕ+, RealForm (V K) (Y K → V')}
    (hρσ : ∀ K, (e K).IsComplexification (ρ K) (translation ℂ V' (Site K) (Y K)))
    {A : ∀ K : ℕ+, Site K → (Fin 4 × Site K → E) → V K →L[ℝ] V K}
    (hA : ∀ᶠ K : ℕ+ in atTop, ∀ q,
      (translation ℝ E (Site K) (Fin 4 × Site K)).IsCovariantNear (ρ K) (ρ K) (A K q) 0)
    {b : ∀ K : ℕ+, Site K → V K →L[ℝ] V K}
    (hb : ∀ᶠ K : ℕ+ in atTop, ∀ q, (ρ K).IsIntertwiningMap (ρ K) (b K q : V K →ₗ[ℝ] V K))
    {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      Module.End ℂ (D → V')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      Module.End ℂ (D → V')}
    (h₀ : IsTorusSymbolOf {0} (fun K q' q ↦
      blochFibre (c K) (c K) (planeWave q') ((e K).extend (b K q : V K →ₗ[ℝ] V K)))
        fun p' _ ↦ s₀ p')
    (hv : HasVertexSymbols c c e e A s₁ s₁' s₂) :
    IsTorusSymbolOf {-1, 0, 1} (fun K q' q ↦ blochFibreIntegrand
      (translation ℂ V' (Site K) (Y K)) (e K) (b K q) (A K q) q (planeWave q'))
      (oneLoopSymbol s₀ s₁ s₁' s₂) :=
  isTorusSymbolAlong_blochFibreIntegrand c hρσ hA hb h₀ hv

end Symbol

/-! ### The symbol of a propagator -/

section CosetFibre

variable {K : ℕ} [NeZero K] {D D' Y Y' V W V' W' : Type*} [AddAction (Site K) Y]
  [AddAction (Site K) Y']
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W'] [Module ℂ W']
  (c : AddAction.FundamentalChart (Site K) D Y) (c' : AddAction.FundamentalChart (Site K) D' Y')
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {e : RealForm V (Y → V')}
  {e' : RealForm W (Y' → W')}

/-- **The real Bloch projection onto the coset `ℤψ_q` vanishes on the fibres off the coset**:
the fibre at `ψ_{q'}`, `q' ∉ ℤq`, of its complex extension is `0`, the complex extension being the
sum of the isotypic projections of the characters of the coset (`extend_realIsotypicProj`). -/
theorem blochFibre_extend_realBlochProj_blochPair_zero
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y)) {q q' : Site K}
    (hq' : q' ∉ AddSubgroup.zmultiples q) :
    blochFibre c c (planeWave q')
      (e.extend (ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0))) = 0 := by
  have : NeZero (Fintype.card (Site K) : ℂ) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  rw [show ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) =
      ρ.realIsotypicProj {ψ | (planeWave q).blochPair ψ = (planeWave q).blochPair 0} from rfl,
    extend_realIsotypicProj hρ fun ψ hψ ↦ by simpa [AddChar.blochPair_neg] using hψ]
  refine LinearMap.ext fun v ↦ ?_
  rw [blochFibre_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun ψ hψ ↦
    isotypicProj_apply_of_mem_of_ne ?_ (blochWave_mem_isotypic c (planeWave q') v), map_zero,
    LinearMap.zero_apply]
  rintro rfl
  refine hq' (planeWave_mem_zmultiples_iff.1 ?_)
  have := AddChar.blochPair_eq_blochPair_iff.1 (Finset.mem_filter.1 hψ).2
  simp only [neg_zero, or_self, QuotientAddGroup.mk_zero, QuotientAddGroup.eq_zero_iff] at this
  exact this

/-- **A map which factors through the real Bloch projection onto the coset `ℤψ_q` vanishes on the
fibres off the coset**: if `f = f P₀(q)`, the fibre at `ψ_{q'}`, `q' ∉ ℤq`, of its complex
extension is `0` (`blochFibre_extend_realBlochProj_blochPair_zero`). -/
theorem blochFibre_extendHom_eq_zero_of_comp_realBlochProj
    (hρ : e.IsComplexification ρ (translation ℂ V' (Site K) Y)) {f : V →ₗ[ℝ] W} {q q' : Site K}
    (hf : f ∘ₗ ρ.realBlochProj (planeWave q) ((planeWave q).blochPair 0) = f)
    (hq' : q' ∉ AddSubgroup.zmultiples q) :
    blochFibre c c' (planeWave q') (e.extendHom e' f) = 0 := by
  rw [← hf, RealForm.extendHom_comp (e' := e), RealForm.extendHom_self,
    (hρ.isIntertwiningMap_extend (isIntertwiningMap_realBlochProj ρ _ _)).blochFibre_comp,
    blochFibre_extend_realBlochProj_blochPair_zero c hρ hq', LinearMap.comp_zero]

end CosetFibre

section CosetSymbol

variable {D D' V' W' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddCommGroup (V a)] [∀ a, Module ℝ (V a)] [∀ a, AddCommGroup (W a)] [∀ a, Module ℝ (W a)]

/-- **The symbol of maps which factor through the real Bloch projections onto the cosets `ℤψ_q` is
`0`**: if `f_a(q) = f_a(q) P₀(q)`, the fibres at `ψ_{q'}`, `q' ∉ ℤq`, of the complex extensions
of `f_a(q)` vanish (`blochFibre_extendHom_eq_zero_of_comp_realBlochProj`).  This is the symbol of
the regularisations `Q₀`, `P₀` of the families of the cosets, and of the Schur Hessian at `U = 1`
(`cosetSchurHessian_one_comp_realBlochProj`). -/
theorem isTorusSymbolAlong_blochFibre_extendHom_of_comp_realBlochProj (S : Finset ℤ)
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    (c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')} (e' : ∀ a, RealForm (W a) (Y' a → W'))
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {f : ∀ a, Site (K a) → V a →ₗ[ℝ] W a}
    (hf : ∀ a q, f a q ∘ₗ (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0) = f a q) :
    IsTorusSymbolAlong l K S (fun a q' q ↦
      blochFibre (c a) (c' a) (planeWave q') ((e a).extendHom (e' a) (f a q))) fun _ _ ↦ 0 where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun a q _ hq ↦
    (blochFibre_extendHom_eq_zero_of_comp_realBlochProj (c a) (c' a) (hρ a) (hf a q) hq.2).symm

end CosetSymbol

section Propagator

variable {D V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Finite D]
  [TopologicalSpace (Module.End ℂ (D → V'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y V : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module ℝ (V a)]

/-- **The propagator of an operator regularised on the coset of `ℤψ_q`** (Supplement
`S-sec:symbols`, "Cosets" and "Symbols": "inverses, projections, and Schur complements are taken
fibrewise").  Let `T_a` be real operators of the fields of the tori whose complex extensions have
the fibre symbol `s` (`HasFibreSymbol`), and `P_a(q)` the real Bloch projection onto the coset
`ℤψ_q` of the momentum `0` (`Representation.realBlochProj`), with `T_a + P_a(q)` invertible and
commuting with the translations.  If `s₀(p) s(p) = 1` for `p ≢ 0` and `s₀` is periodic and
continuous off `p ≡ 0`, then `s₀(p')` is the symbol of the fibres of the complex extension of
`(T_a + P_a(q))⁻¹` at the plane waves `ψ_{q'}`, `q' ∉ ℤq`: the projection vanishes on these
fibres, and the fibre of an inverse is the inverse of the fibre. -/
theorem isTorusSymbolAlong_blochFibre_extend_ringInverse_add_realBlochProj
    (c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a))
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    {e : ∀ a, RealForm (V a) (Y a → V')}
    (hρσ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    {T : ∀ a, Module.End ℝ (V a)}
    (hT : ∀ (a : α) (q : Site (K a)), (ρ a).IsIntertwiningMap (ρ a)
      (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    (hU : ∀ (a : α) (q : Site (K a)),
      IsUnit (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))
    {s s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → V')}
    (hs : HasFibreSymbol l c c (fun a ↦ (e a).extend (T a)) s)
    (hs₀ : ∀ p, 0 < momentumDist p → s₀ p * s p = 1)
    (hper : ∀ ℓ ∈ cubicLattice (Fin 4) π, ∀ p, s₀ (p + ℓ) = s₀ p)
    (hcont : ContinuousOn s₀ {p | 0 < momentumDist p}) :
    IsTorusSymbolAlong l K {0} (fun a q' q ↦ blochFibre (c a) (c a) (planeWave q') ((e a).extend
      (Ring.inverse (T a + (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)))))
      fun p' _ ↦ s₀ p' := by
  refine ⟨fun ℓ hℓ p' _ ↦ hper ℓ hℓ p', fun _ _ _ _ ↦ rfl,
    hcont.comp continuous_fst.continuousOn fun x hx ↦ by simpa using hx.2 0 (by simp), ?_⟩
  filter_upwards [hs] with a hK q q' ⟨_, hq'⟩
  set P := (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0)
  set σ := translation ℂ V' (Site (K a)) (Y a)
  have hq'0 : 0 < momentumDist (torusMomentum q') :=
    momentumDist_torusMomentum_pos_iff.2 fun h ↦ hq' (h ▸ zero_mem _)
  -- the projection onto the coset `ℤψ_q` vanishes on the fibre of `ψ_{q'}`
  have hP : blochFibre (c a) (c a) (planeWave q') ((e a).extend P) = 0 :=
    blochFibre_extend_realBlochProj_blochPair_zero (c a) (hρσ a) hq'
  -- the fibre of the inverse is a left inverse of `s(p_{q'})`
  have hinv : blochFibre (c a) (c a) (planeWave q') ((e a).extend (Ring.inverse (T a + P))) *
      s (torusMomentum q') = 1 := by
    have hY : σ.IsIntertwiningMap σ ((e a).extend (T a + P)) :=
      (hρσ a).isIntertwiningMap_extend (hT a q)
    rw [← hK q', ← add_zero (blochFibre _ _ _ ((e a).extend (T a))), ← hP, ← blochFibre_add,
      ← RealForm.extend_add, Module.End.mul_eq_comp, ← hY.blochFibre_comp, ← RealForm.extend_comp,
      ← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _ (hU a q), Module.End.one_eq_id,
      RealForm.extend_id, blochFibre_id, Module.End.one_eq_id]
  have h₁ := mul_eq_one_comm.1 hinv
  calc s₀ (torusMomentum q') = s₀ (torusMomentum q') * (s (torusMomentum q') *
        blochFibre (c a) (c a) (planeWave q') ((e a).extend (Ring.inverse (T a + P)))) := by
          rw [h₁, mul_one]
    _ = _ := by rw [← mul_assoc, hs₀ _ hq'0, one_mul]

end Propagator

end CoreLean.WilsonLoop
