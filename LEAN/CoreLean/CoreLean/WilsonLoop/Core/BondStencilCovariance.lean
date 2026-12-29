module

public import CoreLean.WilsonLoop.Core.BondStencilVertices
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Translation covariance of a decimated bond-local stencil

The input and the configuration translate through the two homomorphisms of
the stencil (Supplement `S-sec:symbols`, "Cosets", `S-eq:vertex-symbols`).
-/

@[expose] public section

open Representation

namespace CoreLean.WilsonLoop

/-- A common shift of the output cell shifts each input reading and each field slot
through its respective homomorphism (Supplement `S-sec:symbols`). -/
theorem IsDecimatedBondLocalStencil.isCovariantNear
    {D D' J P E V W Y Y' : Type*} [Fintype D] [Fintype P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ n k : ℕ} [NeZero n] [Fintype Y] [Fintype Y']
    [AddAction (Site n₀) Y] [AddAction (Site k) Y']
    {c : AddAction.FundamentalChart (Site n₀) D Y}
    {c' : AddAction.FundamentalChart (Site k) D' Y'}
    (ι₀ : Site k →+ Site n₀) (ι : Site k →+ Site n)
    {v : P → Fin 4 → ℤ} {κ : J → Fin 4} {w : J → Fin 4 → ℤ}
    {C : P → D' → D → (J → E) → V →L[ℝ] W}
    {A : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Y ↦ V) →L[ℝ] PiLp 2 (fun _ : Y' ↦ W)}
    (h : IsDecimatedBondLocalStencil c c' ι₀ ι v κ w C A) (b₀ : Fin 4 × Site n → E) :
    letI := bondAddAction ι
    (translation ℝ E (Site k) (Fin 4 × Site n)).IsCovariantNear
      ((translationL2 ℝ V (Site n₀) Y).comp ι₀.toMultiplicative)
      (translationL2 ℝ W (Site k) Y') A b₀ := by
  intro g
  refine .of_forall fun b ↦ eq_linHom_apply_iff.2 ?_
  refine LinearMap.ext fun f ↦ PiLp.ext fun y ↦ ?_
  obtain ⟨⟨x, d⟩, rfl⟩ := c'.equiv.surjective y
  change (A (fun a ↦ b (a.1, ι g.toAdd + a.2))
    (translationL2 ℝ V (Site n₀) Y (Multiplicative.ofAdd (ι₀ g.toAdd)) f)).ofLp
      (c'.equiv (x, d)) = (A b f).ofLp (g.toAdd +ᵥ c'.equiv (x, d))
  unfold IsDecimatedBondLocalStencil at h
  simp only [c'.vadd_equiv, h, map_add, translationL2_apply, c.vadd_equiv, add_assoc]
  rfl

end CoreLean.WilsonLoop
