module

public import CoreLean.WilsonLoop.Core.VertexSymbolsContDiffOff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Weak

/-!
# Smooth symbols of families and of their vertices

Supplement `S-lem:naive-continuum` ("The symbols `v¹` and `v²` are trigonometric polynomials in
`(ℓ/2, ξ/2)`") and `S-lem:infrared`, last assertion: the symbols of the vertices of the local
operators are smooth in the momenta, so that the integrals with one propagator are smooth in the
external momentum.  This file gives the predicate that the four symbols of a family
(`VertexSymbols`) are `C^n` in the momenta, and its closure under the operations on the symbols,
as `Core/VertexSymbolsContinuous.lean` does for continuity.

## Main definitions

* `VertexSymbols.IsContDiff n σ`: the symbol at `0` and the symbols of the vertices are weakly
  `C^n` in the momenta (`WeaklyContDiff`): every `ℂ`-linear form of them is `C^n`.

## Main statements

* `VertexSymbols.isContDiff_iff_isContDiffOff_empty`: the symbols are `C^n` iff they are `C^n` off
  the empty set of momenta (`VertexSymbols.IsContDiffOff`);
  `VertexSymbols.IsContDiff.isContDiffOff`: then they are `C^n` off any set.
* `VertexSymbols.IsContDiff.add`, `.neg`, `.sub`, `.comp`, `isContDiff_const`, `.withSymbolZero`,
  `.of_le`: the `C^n` symbols are closed under the operations on the symbols, except the inverses,
  whose symbols at `0` are singular; these are the closure properties of
  `VertexSymbols.IsContDiffOff` for `S = ∅`.

## Implementation notes

The values of the symbols are linear maps between the cells, which carry no norm; at the use sites
the cells are `𝔤^c`-valued, with the `L²` operator norm of the matrices as a scoped instance only.
The smoothness is therefore that of every linear form (`WeaklyContDiff`), which on
finite-dimensional spaces is the smoothness for any norm (`weaklyContDiff_iff_contDiff`) and implies
the continuity for the module topology (`VertexSymbols.IsContDiff.isContinuous`), and the closure
under composites asks for finite-dimensional cells, as `VertexSymbols.IsContinuous.comp` does.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] {n m : WithTop ℕ∞}

/-- **The symbols are `C^n` in the momenta** (Supplement `S-lem:naive-continuum`, "trigonometric
polynomials"): the symbol `f₀(p')` at `b = 0` and the symbols `s₁(p', p)`, `s₁'(p', p)`,
`s₂(p', p)` of the vertices are weakly `C^n` functions of the momenta (`WeaklyContDiff`), jointly
in `(p', p)`.  The symbols of the local operators (`D`, `Dᵀ`, `𝐇` at `U = 1`) are trigonometric
polynomials and have this property for every `n`; their inverses do not. -/
structure IsContDiff (n : WithTop ℕ∞) (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The symbol `f₀(p')` at `b = 0` is weakly `C^n` in `p'`. -/
  weaklyContDiff_f₀ : WeaklyContDiff ℂ n σ.f₀
  /-- The symbols `s₁(p', p)` of the vertices of first order at the plane waves are jointly
  weakly `C^n` in `(p', p)`, for each direction `ν` and each `X : E`. -/
  weaklyContDiff_s₁ (ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁ x.1 x.2 ν X
  /-- The symbols `s₁'(p', p)` of the vertices of first order at the conjugate plane waves are
  jointly weakly `C^n` in `(p', p)`, for each direction `μ` and each `X : E`. -/
  weaklyContDiff_s₁' (μ : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁' x.1 x.2 μ X
  /-- The symbols `s₂(p', p)` of the vertices of second order are jointly weakly `C^n` in
  `(p', p)`, for each pair of directions `μ`, `ν` and each `X : E`. -/
  weaklyContDiff_s₂ (μ ν : Fin 4) (X : E) :
    WeaklyContDiff ℂ n fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₂ x.1 x.2 μ ν X

/-- **Symbols `C^n` everywhere are the symbols `C^n` off the empty set of momenta**: a map is
weakly `C^n` iff it is weakly `C^n` at every point
(`weaklyContDiff_iff_forall_weaklyContDiffAt`). -/
theorem isContDiff_iff_isContDiffOff_empty {σ : VertexSymbols E D V' D' W'} :
    σ.IsContDiff n ↔ σ.IsContDiffOff n ∅ := by
  refine ⟨fun h ↦ ⟨fun p' _ ↦ h.1.weaklyContDiffAt p',
    fun ν X p' p _ _ ↦ (h.2 ν X).weaklyContDiffAt (p', p),
    fun μ X p' p _ _ ↦ (h.3 μ X).weaklyContDiffAt (p', p),
    fun μ ν X p' p _ _ _ ↦ (h.4 μ ν X).weaklyContDiffAt (p', p)⟩, fun h ↦ ⟨?_, fun ν X ↦ ?_,
    fun μ X ↦ ?_, fun μ ν X ↦ ?_⟩⟩ <;> rw [weaklyContDiff_iff_forall_weaklyContDiffAt]
  · exact fun p' ↦ h.1 p' (Set.notMem_empty _)
  · exact fun x ↦ h.2 ν X x.1 x.2 (Set.notMem_empty _) (Set.notMem_empty _)
  · exact fun x ↦ h.3 μ X x.1 x.2 (Set.notMem_empty _) (Set.notMem_empty _)
  · exact fun x ↦ h.4 μ ν X x.1 x.2 (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _)

namespace IsContDiff

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

/-- **Smooth symbols are smooth off any set of momenta.** -/
theorem isContDiffOff (hσ : σ.IsContDiff n) (S : Set (EuclideanSpace ℝ (Fin 4))) :
    σ.IsContDiffOff n S :=
  (isContDiff_iff_isContDiffOff_empty.1 hσ).mono (Set.empty_subset S)

theorem of_le (hσ : σ.IsContDiff n) (h : m ≤ n) : σ.IsContDiff m :=
  isContDiff_iff_isContDiffOff_empty.2 ((hσ.isContDiffOff ∅).of_le h)

theorem zero : (0 : VertexSymbols E D V' D' W').IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 .zero

theorem add (hσ : σ.IsContDiff n) (hσ' : σ'.IsContDiff n) : (σ + σ').IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 ((hσ.isContDiffOff ∅).add (hσ'.isContDiffOff ∅))

theorem neg (hσ : σ.IsContDiff n) : (-σ).IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 (hσ.isContDiffOff ∅).neg

theorem sub (hσ : σ.IsContDiff n) (hσ' : σ'.IsContDiff n) : (σ - σ').IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 ((hσ.isContDiffOff ∅).sub (hσ'.isContDiffOff ∅))

/-- The symbols of a constant family are `C^n` if its symbol at `0` is. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.isContDiff_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hc : WeaklyContDiff ℂ n c₀) :
    (const c₀ : VertexSymbols E D V' D' W').IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 (isContDiffOff_const fun p' _ ↦ hc.weaklyContDiffAt p')

theorem withSymbolZero (hσ : σ.IsContDiff n)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')} (hg : WeaklyContDiff ℂ n g₀) :
    (σ.withSymbolZero g₀).IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2
    ((hσ.isContDiffOff ∅).withSymbolZero fun p' _ ↦ hg.weaklyContDiffAt p')

/-- **The symbols of a composite of families with `C^n` symbols are `C^n`**: the Leibniz rules of
`VertexSymbols.comp` are sums of composites of `C^n` symbols at the momenta `p'`, `p' + p` and
`p' - p` (`VertexSymbols.IsContDiffOff.comp` with `S = ∅`). -/
theorem comp [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
    (hτ : τ.IsContDiff n) (hσ : σ.IsContDiff n) : (τ.comp σ).IsContDiff n :=
  isContDiff_iff_isContDiffOff_empty.2 ((hτ.isContDiffOff ∅).comp (hσ.isContDiffOff ∅))

end IsContDiff

end VertexSymbols

end CoreLean.WilsonLoop
