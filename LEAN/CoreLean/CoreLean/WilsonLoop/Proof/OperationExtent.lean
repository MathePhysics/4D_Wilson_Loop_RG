module

public import CoreLean.WilsonLoop.Proof.GroupExtent

/-!
# Extent of a regular group made by the operation

## Main statements

* `InsertionGroup.extent_le_of_diameter` bounds the extent by twice the fine-site diameter
  in cube sides plus the allowance for comparison regions and a change of traversal.
* `InsertionGroup.extent_le_of_operation_diameter` gives the coefficient `512 Λ` in the
  extent bound of Supplement `prop:operation-groups`(iv) from the assumed diameter bound.
* `TermGroup.extent_le_of_made_diameter` supplies the extent estimate at the step of production
  with the chord–arc constant of that step.

## Implementation notes

The count in Supplement `eq:operation-group-size` can give many cubes per unit of size. The
exponent of `eq:operation-production` needs the diameter estimate for the filled domain, measured
between arbitrary fine sites: the hypotheses bound `dinfDiam` of its sites, and
`Blocks.cast_dinfDiam_le_iff` gives them from a bound for each pair of sites. We retain the real
quotient by the cube side when passing from the fine radius to the extent.

## References

Supplement `prop:operation-groups`(iv), `eq:operation-group-size`, `eq:operation-production`.
[WL] `def:dressed-loop`(ii), `lem:group-covering`(iv), `lem:cross-wrapping`(i), `app:constants`.
-/

public section

open CoreLean.Blocks

namespace CoreLean.WilsonLoop

variable {κ : Type*} [Finite κ] [DecidableEq κ] {m : ℕ} [NeZero m]
  {ℓ : κ → Loop m} {Λ : ℝ} {q : ℕ}

namespace InsertionGroup

variable {n M s : ℕ} [NeZero n] {γ : κ → List (Bond n)} {h : s * m = n}
  {g : CubeGrid n} (W : InsertionGroup g γ)

/-- The extent estimate of [WL] `lem:group-covering`(iv) for a domain of fine-site diameter
at most `D`. The bound applies even to a disconnected domain. -/
theorem extent_le_of_diameter (D : ℕ) (hg : g.side = M * s)
    (hγ : IsStepLoops γ s m h ℓ Λ q)
    (hD : dinfDiam (g.unionSites W.domain) ≤ D) :
    W.extent M (boxConstant * M) ≤ 2 * ((D : ℝ) / g.side) + 3 * boxConstant + 1 := by
  have hside : M * (g.side / M) = g.side := Nat.mul_div_cancel' ⟨s, hg⟩
  have hb : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  rw [extent, hside, div_le_iff₀ hb, add_assoc, add_mul, mul_assoc 2, div_mul_cancel₀ _ hb.ne']
  exact_mod_cast extentRadius_le_of_diameter hg hγ hD

/-- **Extent from the diameter in Supplement `prop:operation-groups`(iv)**. The diameter bound of
`256 Λ σ` cube sides for the whole domain after filling arcs is assumed here
(expected from the domain argument in the proof of `prop:operation-groups`(iv)). -/
theorem extent_le_of_operation_diameter (σ : ℝ) (hg : g.side = M * s)
    (hγ : IsStepLoops γ s m h ℓ Λ q)
    (hD : (dinfDiam (g.unionSites W.domain) : ℝ) ≤ 256 * Λ * σ * g.side) :
    W.extent M (boxConstant * M) ≤ 512 * Λ * σ + 3 * boxConstant + 1 := by
  refine (W.extent_le_of_diameter _ hg hγ le_rfl).trans ?_
  have hb : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have hdiv := (div_le_iff₀ hb).2 hD
  linarith only [hdiv]

end InsertionGroup

/-- The extent premise of Supplement `eq:operation-production` for a group made at step `k`.
The diameter estimate is assumed here (expected from Supplement `prop:operation-groups`(iv))
and may use a smaller constant than the step bound `Λstar` of [WL] `app:constants`. -/
theorem TermGroup.extent_le_of_made_diameter {C : CubeSystem} {γ : κ → List (Bond C.size)}
    {k : ℕ} {hk : k ≤ C.k} {h : C.L ^ k * m = C.size} {Λstar : ℝ}
    (W : TermGroup C γ hk) (hW : (W.1 : ℕ) + 1 = k)
    (hγ : IsStepLoops γ (C.L ^ k) m h ℓ Λstar q) (hΛ : Λ ≤ Λstar)
    (hD : (dinfDiam ((C.groupGrid hk W.1).unionSites W.2.domain) : ℝ) ≤
      256 * Λ * W.2.size * (C.groupGrid hk W.1).side) :
    W.extent ≤ 512 * Λstar * W.2.size + 3 * boxConstant + 1 := by
  have hg : (C.groupGrid hk W.1).side = C.M * C.L ^ k := by
    rw [CubeSystem.pi_side, hW]
  refine W.2.toInsertionGroup.extent_le_of_operation_diameter W.2.size hg hγ (hD.trans ?_)
  have hs := W.2.size_nonneg
  gcongr

end CoreLean.WilsonLoop
