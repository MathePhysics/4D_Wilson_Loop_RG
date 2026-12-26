module

public import CoreLean.WilsonLoop.Core.TopVertexSymbols
public import CoreLean.WilsonLoop.Core.VertexCalculusAdd
public import CoreLean.WilsonLoop.Core.VertexCalculusSmul

/-!
# Sums of families with the vertex bounds of the top level

The vertices of the transverse form of the top level are bounded in Supplement `S-prop:top-level`
(b) term by term.  This file proves that the bounds `S-eq:top-vertices` for the vertices alone
(`HasTopFibreVertexBoundsAlong`) add up over the terms and scale with a real factor.

## Main statements

* `HasTopFibreVertexBoundsAlong.add`, `HasTopFibreVertexBoundsAlong.const_smul`: the bounds of a
  sum and of a multiple.
* `HasTopFibreVertexBoundsAlong.congr_fderiv`: the bounds depend only on the first and second
  derivatives at `0`.
* `HasTopFibreVertexBoundsAlong.hasTopFibreProductBoundAlong`: with the bound of the propagator
  they are the bounds of the top level.

## References

* Supplement `S-prop:top-level` (b), `S-eq:top-vertices`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)]

namespace HasTopFibreVertexBoundsAlong

variable {l : Filter α} {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {A A' : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a} {B C C' : ℝ}

/-- The constant of the vertex bounds may be increased. -/
theorem mono (h : HasTopFibreVertexBoundsAlong l c e A C) (hC : C ≤ C') :
    HasTopFibreVertexBoundsAlong l c e A C' where
  vertex ν X := (h.vertex ν X).mono fun _ ha q hq q' hq' ↦
    (ha q hq q' hq').trans (by gcongr)
  vertex' μ X := (h.vertex' μ X).mono fun _ ha q hq q' hq' ↦
    (ha q hq q' hq').trans (by gcongr)
  vertex₂ μ ν X := (h.vertex₂ μ ν X).mono fun _ ha q hq q' hq' ↦
    (ha q hq q' hq').trans (by
      have := zero_le_one.trans (one_le_topVertexWeight (torusMomentum q') (torusMomentum q))
      gcongr)

/-- **The vertex bounds depend only on the first and second derivatives at `0`** (Supplement
`S-eq:vertex-symbols`): the vertices are values of these derivatives. -/
theorem congr_fderiv (h : HasTopFibreVertexBoundsAlong l c e A C)
    (h₁ : ∀ a q, fderiv ℝ (A' a q) 0 = fderiv ℝ (A a q) 0)
    (h₂ : ∀ a q, fderiv ℝ (fderiv ℝ (A' a q)) 0 = fderiv ℝ (fderiv ℝ (A a q)) 0) :
    HasTopFibreVertexBoundsAlong l c e A' C := by
  have e₁ (a q X w) : complexVertex (e a) (e a) (A' a q) X w =
      complexVertex (e a) (e a) (A a q) X w := by simp only [complexVertex_apply, h₁]
  have e₂ (a q X w w') : complexVertex₂ (e a) (e a) (A' a q) X w w' =
      complexVertex₂ (e a) (e a) (A a q) X w w' := by simp only [complexVertex₂_apply, h₂]
  constructor
  · simpa only [e₁] using h.vertex
  · simpa only [e₁] using h.vertex'
  · simpa only [e₂] using h.vertex₂

/-- **The vertex bounds of a sum of families**, `C²` at `0`: the constants add up. -/
theorem add (h : HasTopFibreVertexBoundsAlong l c e A C)
    (h' : HasTopFibreVertexBoundsAlong l c e A' C') (hA : ∀ a q, ContDiffAt ℝ 2 (A a q) 0)
    (hA' : ∀ a q, ContDiffAt ℝ 2 (A' a q) 0) :
    HasTopFibreVertexBoundsAlong l c e (fun a q b ↦ A a q b + A' a q b) (C + C') where
  vertex ν X := by
    filter_upwards [h.vertex ν X, h'.vertex ν X] with a ha ha' q hq q' hq'
    rw [complexVertex_add _ _ ((hA a q).differentiableAt two_ne_zero)
      ((hA' a q).differentiableAt two_ne_zero), blochFibre_add, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha q hq q' hq') (ha' q hq q' hq'))
  vertex' μ X := by
    filter_upwards [h.vertex' μ X, h'.vertex' μ X] with a ha ha' q hq q' hq'
    rw [complexVertex_add _ _ ((hA a q).differentiableAt two_ne_zero)
      ((hA' a q).differentiableAt two_ne_zero), blochFibre_add, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha q hq q' hq') (ha' q hq q' hq'))
  vertex₂ μ ν X := by
    filter_upwards [h.vertex₂ μ ν X, h'.vertex₂ μ ν X] with a ha ha' q hq q' hq'
    rw [complexVertex₂_add _ _ (hA a q) (hA' a q), blochFibre_add, map_add, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha q hq q' hq') (ha' q hq q' hq'))

/-- **The vertex bounds of a real multiple of a family.** -/
theorem const_smul (h : HasTopFibreVertexBoundsAlong l c e A C) (r : ℝ) :
    HasTopFibreVertexBoundsAlong l c e (fun a q b ↦ r • A a q b) (|r| * C) where
  vertex ν X := by
    filter_upwards [h.vertex ν X] with a ha q hq q' hq'
    rw [complexVertex_const_smul, blochFibre_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha q hq q' hq') (abs_nonneg r)
  vertex' μ X := by
    filter_upwards [h.vertex' μ X] with a ha q hq q' hq'
    rw [complexVertex_const_smul, blochFibre_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha q hq q' hq') (abs_nonneg r)
  vertex₂ μ ν X := by
    filter_upwards [h.vertex₂ μ ν X] with a ha q hq q' hq'
    rw [complexVertex₂_const_smul, blochFibre_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_assoc |r| C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha q hq q' hq') (abs_nonneg r)

/-- **The bounds of the top level from the bounds of the propagator and of the vertices**
(Supplement `S-prop:top-level` (b), (c)): if the inverse on an internal line is at most
`B d(q')⁻²`, the product of the constants is `B C`. -/
theorem hasTopFibreProductBoundAlong (h : HasTopFibreVertexBoundsAlong l c e A C) (hB : 0 ≤ B)
    (hC : 0 ≤ C)
    (hp : HasTopFibrePropagatorBoundAlong l c e A B) :
    HasTopFibreProductBoundAlong l c e A (B * C) :=
  ⟨B, C, hB, hC, le_rfl,
    { h with propagator := hp }⟩

end HasTopFibreVertexBoundsAlong

end CoreLean.WilsonLoop
