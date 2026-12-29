module

public import CoreLean.WilsonLoop.Core.VertexCalculusAdd

/-!
# The vertices of scalar multiples of families of maps

Supplement `S-eq:vertex-symbols` and `S-sec:symbols`, "Symbols": the operators of the levels carry
constant factors, such as the factor `a_j⁻¹ = L^{-j}` of the covariant derivative at the spacing
of the level `j` (`covariantDerivative_ofReal_eq_inv_smul`).  The vertices of `b ↦ c F(b)` for a
real constant `c` are `c` times those of `F` (`complexVertex_const_smul`,
`complexVertex₂_const_smul`), so the symbols of the vertices are multiplied by `c`
(`HasVertexSymbolsAlong.const_smul`).  With `HasVertexSymbolsAlong.add` (`Core.VertexCalculusAdd`)
this makes the symbols of the vertices linear in the family.

## Main statements

* `complexVertex_const_smul`, `complexVertex₂_const_smul`: the vertices of a scalar multiple.
* `HasVertexSymbolsAlong.const_smul`: the symbols of the vertices of a scalar multiple.

## References

* Supplement `S-eq:vertex-symbols`, `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Finset Representation

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The vertices of a scalar multiple -/

section Vertex

variable {β E V W V₁ W₁ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  (e : RealForm V V₁) (e' : RealForm W W₁) {F : (β → E) → V →L[ℝ] W}

/-- **The vertex of first order of a scalar multiple** is the multiple of the vertex:
`(c F)~₁[w ⊗ X] = c F̃₁[w ⊗ X]` for a real constant `c`. -/
@[simp]
theorem complexVertex_const_smul (c : ℝ) (X : E) (w : β → ℂ) :
    complexVertex e e' (fun b ↦ c • F b) X w = (c : ℂ) • complexVertex e e' F X w := by
  have h : fderiv ℝ (fun b ↦ c • F b) 0 = c • fderiv ℝ F 0 := by
    rw [show (fun b ↦ c • F b) = c • F from rfl, fderiv_const_smul_field (𝕜 := ℝ) (f := F) c]
    rfl
  simp only [complexVertex_apply, h, smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul,
    Finset.smul_sum, ← Complex.coe_smul, smul_comm _ (c : ℂ)]

/-- **The vertex of second order of a scalar multiple** is the multiple of the vertex:
`(c F)~₂[w ⊗ X, w' ⊗ X] = c F̃₂[w ⊗ X, w' ⊗ X]` for a real constant `c`. -/
@[simp]
theorem complexVertex₂_const_smul (c : ℝ) (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (fun b ↦ c • F b) X w w' = (c : ℂ) • complexVertex₂ e e' F X w w' := by
  have h : fderiv ℝ (fderiv ℝ fun b ↦ c • F b) 0 = c • fderiv ℝ (fderiv ℝ F) 0 := by
    rw [show (fun b ↦ c • F b) = c • F from rfl, fderiv_const_smul_field (𝕜 := ℝ) (f := F) c,
      fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c]
    rfl
  simp only [complexVertex₂_apply, h, smul_apply, ContinuousLinearMap.toLinearMap_smul, map_smul,
    Finset.smul_sum, ← Complex.coe_smul, smul_comm _ (c : ℂ)]

end Vertex

/-! ### The symbols of the vertices of a scalar multiple -/

section HasVertexSymbols

variable {D D' E V' W' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  [TopologicalSpace ((D → V') →ₗ[ℂ] (D' → W'))] [ContinuousConstSMul ℂ ((D → V') →ₗ[ℂ] (D' → W'))]
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' V W : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)]
  [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, NormedAddCommGroup (V a)] [∀ a, NormedSpace ℝ (V a)]
  [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)]
  {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, AddAction.FundamentalChart (Site (K a)) D' (Y' a)}
  {e : ∀ a, RealForm (V a) (Y a → V')} {e' : ∀ a, RealForm (W a) (Y' a → W')}

/-- **The symbols of the vertices of a scalar multiple** (Supplement `S-eq:vertex-symbols`,
`S-sec:symbols`): if the vertices of the families `F_a(q)` have the symbols `s`, those of
`b ↦ r F(b)`, for a real constant `r`, have the symbols `r s` (`complexVertex_const_smul`,
`complexVertex₂_const_smul`). -/
theorem HasVertexSymbolsAlong.const_smul
    {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] W a}
    {s₁ s₁' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    {s₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E →
      (D → V') →ₗ[ℂ] (D' → W')}
    (hvF : HasVertexSymbolsAlong l c c' e e' F s₁ s₁' s₂) (r : ℝ) :
    HasVertexSymbolsAlong l c c' e e' (fun a q b ↦ r • F a q b)
      (fun p' p ν X ↦ (r : ℂ) • s₁ p' p ν X) (fun p' p μ X ↦ (r : ℂ) • s₁' p' p μ X)
      (fun p' p μ ν X ↦ (r : ℂ) • s₂ p' p μ ν X) where
  vertex ν X := ((hvF.vertex ν X).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexVertex_const_smul, blochFibre_smul]) fun _ _ ↦ rfl
  vertex' μ X := ((hvF.vertex' μ X).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexVertex_const_smul, blochFibre_smul]) fun _ _ ↦ rfl
  vertex₂ μ ν X := ((hvF.vertex₂ μ ν X).const_smul (r : ℂ)).congr (fun a q' q ↦ by
    rw [complexVertex₂_const_smul, blochFibre_smul]) fun _ _ ↦ rfl

end HasVertexSymbols

end CoreLean.WilsonLoop
