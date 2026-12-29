module

public import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
public import CoreLean.WilsonLoop.Core.TopCoarseBounds
public import CoreLean.WilsonLoop.Core.TopFormInverse
public import CoreLean.WilsonLoop.Core.TopTermBounds
public import CoreLean.WilsonLoop.Core.TowerChart

/-!
# Bounds for the three determinants of the top level

## Main definitions

* `ZeroCouplingSetting.HasTopLevelBounds` asks for the finite-volume vertex and propagator
  estimates of Supplement `S-prop:top-level` (b)–(d) in the units of `LevelOperators`.

## Main statements

* `eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily` bounds the vertices of the form,
  from the open statements of `Core/TopTermBounds.lean`, and
  `eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily` bounds the form.
* `eventually_hasTopLevelBounds` combines the bounds for the form, projection and ghost.

## Implementation notes

The top-level cell has one site. The two bond operators act on four copies of the
complexified Lie algebra and the ghost acts on one. We use the full bond space since the
splitting completes the transverse form by the identity.

## References

Supplement `S-prop:top-level` (a)–(e), `S-eq:top-split`, `S-eq:top-vertices`,
`S-eq:top-integral`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- Finite-volume estimates of `S-prop:top-level` (b)–(d) at step `n + 1`. The bound `R`
on the product of the two constants is invariant under scalar rescaling of a determinant.
The estimates only concern the cosets off `ℤq` and labels with `2q ≠ 0`. -/
structure HasTopLevelBounds (P : ZeroCouplingSetting G L) (n : ℕ) (R : ℝ) : Prop where
  /-- The transverse form, completed on the longitudinal space. -/
  form : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) R
  /-- The compressed transverse projection. -/
  proj : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelSplitProjFamily n m q (n + 1)) R
  /-- The coarse ghost. -/
  laplacian : HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerChart n m (n + 1) le_rfl)
    (fun m ↦ cellForm (Site (P.levelSize n m (n + 1))))
    (fun m q ↦ P.levelLaplacianFamily n m q (n + 1)) R

/-- A common bound on the products of nonnegative constants is nonnegative. -/
theorem HasTopLevelBounds.nonneg {P : ZeroCouplingSetting G L} {n : ℕ} {R : ℝ}
    (h : P.HasTopLevelBounds n R) : 0 ≤ R := by
  obtain ⟨_, _, hB, hC, hBC, -⟩ := h.form
  exact (mul_nonneg hB hC).trans hBC

/-- **The vertices of the transverse form** (`S-prop:top-level` (b)–(c), `S-eq:top-vertices`): the
bounds hold in the units of the top lattice with a constant chosen before the level and the torus;
in the units of the chain the form carries the factor `L^(-2(n+1))`. It follows from
`S-eq:top-expansion` and the bounds of its four terms (`Core/TopTermBounds.lean`). -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) ((((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ * C) :=
  eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_of_terms
    eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms
    eventually_hasTopFibreVertexBoundsAlong_levelAnalyticTerm
    eventually_hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm
    eventually_hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm
    eventually_hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm

/-- **The bound for the transverse form** (`S-prop:top-level` (b)–(c)): the inverse at the trivial
configuration is at most `B L^(2(n+1)) d(q')⁻²`
(`exists_eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le`), and the vertices
carry the factor `L^(-2(n+1))`, so the product of the constants does not depend on the level. -/
theorem eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, ∀ n : ℕ,
      HasTopFibreProductBoundAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelSplitFormFamily n m q (n + 1)) R := by
  obtain ⟨B, hB, hinv⟩ :=
    exists_eventually_norm_blochFibre_ringInverse_levelSplitFormFamily_zero_le (G := G) (L := L)
  filter_upwards [hinv, eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily]
    with P hinv ⟨C, hv⟩
  refine ⟨B * |C|, fun n ↦ ?_⟩
  have ha : 0 < ((L : ℝ) ^ (n + 1)) ^ 2 := pow_pos (P.L_pow_pos _) 2
  have h := ((hv n).mono (mul_le_mul_of_nonneg_left (le_abs_self C) (inv_pos.2 ha).le)
    ).hasTopFibreProductBoundAlong (mul_nonneg hB ha.le) (by positivity)
      ((hinv n).mono fun m hm q _ q' hq' ↦ hm q q' fun h0 ↦ hq' (h0 ▸ zero_mem _))
  rwa [mul_assoc, mul_inv_cancel_left₀ ha.ne'] at h

/-- **The finite-volume bounds for the three determinants** (`S-prop:top-level` (b)–(d)).
Only the products of the vertex and propagator constants are made uniform in the level.
The two coarse determinants use the coarse-field estimate `S-lem:top-taylor` (i). -/
theorem eventually_hasTopLevelBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ R : ℝ, ∀ n, P.HasTopLevelBounds n R := by
  filter_upwards [eventually_hasTopFibreProductBoundAlong_levelSplitFormFamily,
    eventually_hasTopFibreProductBoundAlong_levelSplitProjFamily,
    eventually_hasTopFibreProductBoundAlong_levelLaplacianFamily] with P hf hp hg
  obtain ⟨F, hf⟩ := hf
  obtain ⟨A, hp⟩ := hp
  obtain ⟨B, hg⟩ := hg
  exact ⟨max F (max A B), fun n ↦
    { form := (hf n).mono (le_max_left _ _)
      proj := (hp n).mono ((le_max_left _ _).trans (le_max_right _ _))
      laplacian := (hg n).mono ((le_max_right _ _).trans (le_max_right _ _)) }⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
