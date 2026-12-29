module

public import CoreLean.WilsonLoop.Core.VertexSymbols
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.WeakAt

/-!
# Symbols of families smooth off a singular set of momenta

Supplement `S-prop:bare-polarisation`, Step 3 ("`θ₁(ℓ, ξ) - θ₁(ℓ, 0)` … a derivative in `ξ`"), and
`S-lem:naive-continuum`: the symbols of the vertices of the local operators are trigonometric
polynomials, smooth everywhere (`VertexSymbols.IsContDiff`, the case `S = ∅`), but those of the
inverses, the propagators `s(p')⁻¹`, are singular at the zeros of their denominators.  The symbols
of the families built from them by composites and inverses are smooth at the momenta where no
internal line is singular.  This file gives the predicate that the four symbols of a family
(`VertexSymbols`) are `C^n` off a singular set `S` of momenta, and its closure under all the
operations on the symbols, inverses included.

## Main definitions

* `VertexSymbols.IsContDiffOff n S σ`: the symbol `f₀(p')` is weakly `C^n` at each `p' ∉ S`, and
  the symbols `s₁(p', p)`, `s₁'(p', p)`, `s₂(p', p)` of the vertices are jointly weakly `C^n` at
  each `(p', p)` whose internal lines are off `S`: `p', p' + p ∉ S` for `s₁`, `p', p' - p ∉ S` for
  `s₁'`, and `p', p' ± p ∉ S` for `s₂`.

## Main statements

* `VertexSymbols.IsContDiffOff.zero`, `.add`, `.neg`, `.sub`, `.comp`, `.inverse`,
  `isContDiffOff_const`, `.withSymbolZero`, `.mono`, `.of_le`: the closure under the operations on
  the symbols; an inverse is smooth off `S` when its symbol at `0` is.  The closure of the symbols
  smooth everywhere (`VertexSymbols.IsContDiff`) is the case `S = ∅`
  (`VertexSymbols.isContDiff_iff_isContDiffOff_empty`).

## Implementation notes

The regular configurations of the vertices are those of the source's internal lines: the vertex of
first order at the plane waves goes from the fibre `p'` to the fibre `p' + p`, that at the conjugate
plane waves to `p' - p`, and the vertex of second order passes through `p' + p` or `p' - p`
(`VertexSymbols.comp`, `VertexSymbols.inverse`).  These sets are stable under the Leibniz rules:
in `τ.comp σ` the symbol `τ.s₁'` is read at `(p' + p, p)`, whose internal lines are `p' + p` and
`p'`.  The smoothness is that of every linear form at the point (`WeaklyContDiffAt`), which asks
for no norm on the cells.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CoreLean.WilsonLoop

namespace VertexSymbols

variable {E D V' D' W' D'' U' : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup U'] [Module ℂ U'] {n m : WithTop ℕ∞}
  {S T : Set (EuclideanSpace ℝ (Fin 4))}

/-- **The symbols are `C^n` off a singular set of momenta** (Supplement
`S-prop:bare-polarisation`, Steps 2 and 3): the symbol `f₀(p')` at `b = 0` is weakly `C^n` at each
`p' ∉ S`, and the symbols of the vertices are jointly weakly `C^n` in `(p', p)` at each pair whose
internal lines avoid `S`: `p', p' + p ∉ S` for `s₁`, `p', p' - p ∉ S` for `s₁'`, and
`p', p' + p, p' - p ∉ S` for `s₂`.  For `S` the zeros of the lattice Laplacian, these are the
symbols built from the local operators and the propagators `s(p')⁻¹`. -/
structure IsContDiffOff (n : WithTop ℕ∞) (S : Set (EuclideanSpace ℝ (Fin 4)))
    (σ : VertexSymbols E D V' D' W') : Prop where
  /-- The symbol `f₀(p')` at `b = 0` is weakly `C^n` at each `p' ∉ S`. -/
  weaklyContDiffAt_f₀ (p' : EuclideanSpace ℝ (Fin 4)) (hp' : p' ∉ S) :
    WeaklyContDiffAt ℂ n σ.f₀ p'
  /-- The symbols `s₁(p', p)` are jointly weakly `C^n` at `(p', p)` when `p', p' + p ∉ S`. -/
  weaklyContDiffAt_s₁ (ν : Fin 4) (X : E) (p' p : EuclideanSpace ℝ (Fin 4)) (hp' : p' ∉ S)
    (hp'p : p' + p ∉ S) :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁ x.1 x.2 ν X) (p', p)
  /-- The symbols `s₁'(p', p)` are jointly weakly `C^n` at `(p', p)` when `p', p' - p ∉ S`. -/
  weaklyContDiffAt_s₁' (μ : Fin 4) (X : E) (p' p : EuclideanSpace ℝ (Fin 4)) (hp' : p' ∉ S)
    (hp'p : p' - p ∉ S) :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₁' x.1 x.2 μ X) (p', p)
  /-- The symbols `s₂(p', p)` are jointly weakly `C^n` at `(p', p)` when `p', p' ± p ∉ S`. -/
  weaklyContDiffAt_s₂ (μ ν : Fin 4) (X : E) (p' p : EuclideanSpace ℝ (Fin 4)) (hp' : p' ∉ S)
    (hp'p : p' + p ∉ S) (hp'p' : p' - p ∉ S) :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      σ.s₂ x.1 x.2 μ ν X) (p', p)

namespace IsContDiffOff

variable {σ σ' : VertexSymbols E D V' D' W'} {τ : VertexSymbols E D' W' D'' U'}

theorem of_le (hσ : σ.IsContDiffOff n S) (h : m ≤ n) : σ.IsContDiffOff m S where
  weaklyContDiffAt_f₀ p' hp' := (hσ.weaklyContDiffAt_f₀ p' hp').of_le h
  weaklyContDiffAt_s₁ ν X p' p hp' hp'p := (hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).of_le h
  weaklyContDiffAt_s₁' μ X p' p hp' hp'p := (hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p).of_le h
  weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p' :=
    (hσ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p').of_le h

/-- Symbols smooth off `S` are smooth off any larger set. -/
theorem mono (hσ : σ.IsContDiffOff n S) (hST : S ⊆ T) : σ.IsContDiffOff n T where
  weaklyContDiffAt_f₀ p' hp' := hσ.weaklyContDiffAt_f₀ p' fun h ↦ hp' (hST h)
  weaklyContDiffAt_s₁ ν X p' p hp' hp'p :=
    hσ.weaklyContDiffAt_s₁ ν X p' p (fun h ↦ hp' (hST h)) fun h ↦ hp'p (hST h)
  weaklyContDiffAt_s₁' μ X p' p hp' hp'p :=
    hσ.weaklyContDiffAt_s₁' μ X p' p (fun h ↦ hp' (hST h)) fun h ↦ hp'p (hST h)
  weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p' :=
    hσ.weaklyContDiffAt_s₂ μ ν X p' p (fun h ↦ hp' (hST h)) (fun h ↦ hp'p (hST h))
      fun h ↦ hp'p' (hST h)

theorem zero : (0 : VertexSymbols E D V' D' W').IsContDiffOff n S where
  weaklyContDiffAt_f₀ _ _ := weaklyContDiffAt_const 0
  weaklyContDiffAt_s₁ _ _ _ _ _ _ := weaklyContDiffAt_const 0
  weaklyContDiffAt_s₁' _ _ _ _ _ _ := weaklyContDiffAt_const 0
  weaklyContDiffAt_s₂ _ _ _ _ _ _ _ _ := weaklyContDiffAt_const 0

theorem add (hσ : σ.IsContDiffOff n S) (hσ' : σ'.IsContDiffOff n S) :
    (σ + σ').IsContDiffOff n S where
  weaklyContDiffAt_f₀ p' hp' := (hσ.weaklyContDiffAt_f₀ p' hp').add (hσ'.weaklyContDiffAt_f₀ p' hp')
  weaklyContDiffAt_s₁ ν X p' p hp' hp'p :=
    (hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).add (hσ'.weaklyContDiffAt_s₁ ν X p' p hp' hp'p)
  weaklyContDiffAt_s₁' μ X p' p hp' hp'p :=
    (hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p).add (hσ'.weaklyContDiffAt_s₁' μ X p' p hp' hp'p)
  weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p' :=
    (hσ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p').add
      (hσ'.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p')

theorem neg (hσ : σ.IsContDiffOff n S) : (-σ).IsContDiffOff n S where
  weaklyContDiffAt_f₀ p' hp' := (hσ.weaklyContDiffAt_f₀ p' hp').neg
  weaklyContDiffAt_s₁ ν X p' p hp' hp'p := (hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).neg
  weaklyContDiffAt_s₁' μ X p' p hp' hp'p := (hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p).neg
  weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p' :=
    (hσ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p').neg

theorem sub (hσ : σ.IsContDiffOff n S) (hσ' : σ'.IsContDiffOff n S) :
    (σ - σ').IsContDiffOff n S := by
  simpa only [sub_eq_add_neg] using hσ.add hσ'.neg

/-- The symbols of a constant family are smooth off `S` if its symbol at `0` is. -/
theorem _root_.CoreLean.WilsonLoop.VertexSymbols.isContDiffOff_const
    {c₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hc : ∀ p' ∉ S, WeaklyContDiffAt ℂ n c₀ p') :
    (const c₀ : VertexSymbols E D V' D' W').IsContDiffOff n S where
  weaklyContDiffAt_f₀ := hc
  weaklyContDiffAt_s₁ _ _ _ _ _ _ := weaklyContDiffAt_const 0
  weaklyContDiffAt_s₁' _ _ _ _ _ _ := weaklyContDiffAt_const 0
  weaklyContDiffAt_s₂ _ _ _ _ _ _ _ _ := weaklyContDiffAt_const 0

theorem withSymbolZero (hσ : σ.IsContDiffOff n S)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D → V') →ₗ[ℂ] (D' → W')}
    (hg : ∀ p' ∉ S, WeaklyContDiffAt ℂ n g₀ p') : (σ.withSymbolZero g₀).IsContDiffOff n S where
  weaklyContDiffAt_f₀ := hg
  weaklyContDiffAt_s₁ := hσ.weaklyContDiffAt_s₁
  weaklyContDiffAt_s₁' := hσ.weaklyContDiffAt_s₁'
  weaklyContDiffAt_s₂ := hσ.weaklyContDiffAt_s₂

/-! ### Composites and inverses -/

section Shifts

variable {F : Type*} [AddCommGroup F] [Module ℂ F] {f : EuclideanSpace ℝ (Fin 4) → F}
  {p' p : EuclideanSpace ℝ (Fin 4)}

/-- A symbol at the momentum `p'` of the fibre, weakly `C^n` there, as a function of `(p', p)`. -/
private theorem fst (hf : WeaklyContDiffAt ℂ n f p') :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ f x.1)
      (p', p) :=
  hf.comp_contDiffAt_of_eq (g := Prod.fst) (y := (p', p)) contDiffAt_fst rfl

/-- A symbol at the internal momentum `p' + p`, weakly `C^n` there, as a function of `(p', p)`. -/
private theorem fst_add_snd (hf : WeaklyContDiffAt ℂ n f (p' + p)) :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      f (x.1 + x.2)) (p', p) :=
  hf.comp_contDiffAt_of_eq (g := fun x ↦ x.1 + x.2) (y := (p', p))
    (contDiffAt_fst.add contDiffAt_snd) rfl

/-- A symbol at the internal momentum `p' - p`, weakly `C^n` there, as a function of `(p', p)`. -/
private theorem fst_sub_snd (hf : WeaklyContDiffAt ℂ n f (p' - p)) :
    WeaklyContDiffAt ℂ n (fun x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
      f (x.1 - x.2)) (p', p) :=
  hf.comp_contDiffAt_of_eq (g := fun x ↦ x.1 - x.2) (y := (p', p))
    (contDiffAt_fst.sub contDiffAt_snd) rfl

end Shifts

/-- **The symbols of a composite of families with symbols smooth off `S` are smooth off `S`**:
the Leibniz rules of `VertexSymbols.comp` read the factors at the momenta `p'`, `p' + p`, `p' - p`
and at the pairs `(p' ± p, p)`, whose internal lines avoid `S` when those of `(p', p)` do. -/
theorem comp [Finite D'] [Finite D''] [FiniteDimensional ℂ W'] [FiniteDimensional ℂ U']
    (hτ : τ.IsContDiffOff n S) (hσ : σ.IsContDiffOff n S) : (τ.comp σ).IsContDiffOff n S := by
  refine ⟨fun p' hp' ↦ (hτ.weaklyContDiffAt_f₀ p' hp').linearMap_comp
    (hσ.weaklyContDiffAt_f₀ p' hp'), fun ν X p' p hp' hp'p ↦ ?_, fun μ X p' p hp' hp'p ↦ ?_,
    fun μ ν X p' p hp' hp'p hp'p' ↦ ?_⟩
  · exact ((hτ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).linearMap_comp
      (fst (hσ.weaklyContDiffAt_f₀ p' hp'))).add
      ((fst_add_snd (hτ.weaklyContDiffAt_f₀ _ hp'p)).linearMap_comp
        (hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p))
  · exact ((hτ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p).linearMap_comp
      (fst (hσ.weaklyContDiffAt_f₀ p' hp'))).add
      ((fst_sub_snd (hτ.weaklyContDiffAt_f₀ _ hp'p)).linearMap_comp
        (hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p))
  · have h₁ := (hτ.weaklyContDiffAt_s₁' μ X (p' + p) p hp'p
      (by rwa [add_sub_cancel_right])).comp_contDiffAt_of_eq (g := fun x ↦ (x.1 + x.2, x.2))
        (y := (p', p)) ((contDiffAt_fst.add contDiffAt_snd).prodMk contDiffAt_snd) rfl
    have h₂ := (hτ.weaklyContDiffAt_s₁ ν X (p' - p) p hp'p'
      (by rwa [sub_add_cancel])).comp_contDiffAt_of_eq (g := fun x ↦ (x.1 - x.2, x.2))
        (y := (p', p)) ((contDiffAt_fst.sub contDiffAt_snd).prodMk contDiffAt_snd) rfl
    exact ((((hτ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p').linearMap_comp
      (fst (hσ.weaklyContDiffAt_f₀ p' hp'))).add
      (h₁.linearMap_comp (hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p))).add
      (h₂.linearMap_comp (hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p'))).add
      ((fst (hτ.weaklyContDiffAt_f₀ p' hp')).linearMap_comp
        (hσ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p'))

/-- **The symbols of an inverse are smooth off `S`** when those of the family are and its symbol
`g₀` at `0` is smooth off `S`: the expansion of the inverse (`VertexSymbols.inverse`) puts `g₀`
on the internal lines `p'`, `p' ± p` only. -/
theorem inverse [Finite D] [Finite D'] [FiniteDimensional ℂ V'] [FiniteDimensional ℂ W']
    (hσ : σ.IsContDiffOff n S)
    {g₀ : EuclideanSpace ℝ (Fin 4) → (D' → W') →ₗ[ℂ] (D → V')}
    (hg : ∀ p' ∉ S, WeaklyContDiffAt ℂ n g₀ p') : (σ.inverse g₀).IsContDiffOff n S := by
  refine ⟨hg, fun ν X p' p hp' hp'p ↦ ?_, fun μ X p' p hp' hp'p ↦ ?_,
    fun μ ν X p' p hp' hp'p hp'p' ↦ ?_⟩
  · exact ((fst_add_snd (hg _ hp'p)).linearMap_comp
      ((hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).linearMap_comp (fst (hg p' hp')))).neg
  · exact ((fst_sub_snd (hg _ hp'p)).linearMap_comp
      ((hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p).linearMap_comp (fst (hg p' hp')))).neg
  · have h₁ := (hσ.weaklyContDiffAt_s₁' μ X (p' + p) p hp'p
      (by rwa [add_sub_cancel_right])).comp_contDiffAt_of_eq (g := fun x ↦ (x.1 + x.2, x.2))
        (y := (p', p)) ((contDiffAt_fst.add contDiffAt_snd).prodMk contDiffAt_snd) rfl
    have h₂ := (hσ.weaklyContDiffAt_s₁ ν X (p' - p) p hp'p'
      (by rwa [sub_add_cancel])).comp_contDiffAt_of_eq (g := fun x ↦ (x.1 - x.2, x.2))
        (y := (p', p)) ((contDiffAt_fst.sub contDiffAt_snd).prodMk contDiffAt_snd) rfl
    have g0 := fst (p := p) (hg p' hp')
    exact (((g0.linearMap_comp (h₁.linearMap_comp ((fst_add_snd (hg _ hp'p)).linearMap_comp
      ((hσ.weaklyContDiffAt_s₁ ν X p' p hp' hp'p).linearMap_comp g0)))).add
      (g0.linearMap_comp (h₂.linearMap_comp ((fst_sub_snd (hg _ hp'p')).linearMap_comp
      ((hσ.weaklyContDiffAt_s₁' μ X p' p hp' hp'p').linearMap_comp g0))))).sub
      (g0.linearMap_comp ((hσ.weaklyContDiffAt_s₂ μ ν X p' p hp' hp'p hp'p').linearMap_comp g0)))

end IsContDiffOff

end VertexSymbols

end CoreLean.WilsonLoop
