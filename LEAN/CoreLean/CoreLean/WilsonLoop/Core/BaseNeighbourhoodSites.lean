module

public import CoreLean.RetainedBasePairSetting
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The neighbourhoods of `lem:base-setting` from the fine sites

`lem:base-setting` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks of the set `𝒩` on
which the base field is bounded that it contain, for every point `y` of the layer `j` of the
sequence within `4a₀` of the Dirichlet domain, the points within `(20 + 5R₁)M₁a_j` of `y`.
Upstream states it on the continuum torus, for upstream's sequences
(`WalkLocal.RetainedBaseNeighbourhood`).  For a sequence of domains of fine sites (`DomainSeq`)
and sets of fine sites, the condition follows from its form on the fine sites, with the
`ℓ^∞`-distance `|x - y|_∞` in units of `a₀`: a point of the torus lies in the cell `Δ₀` of a fine
site, of the radius `a₀ / 2`, so `4a₀` becomes `5` and `(20 + 5R₁)M₁a_j` becomes
`(20 + 5R₁)M₁L^j`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.retainedBaseNeighbourhood_of_dinf`: upstream's condition for
  `D.toSeqDom`, the Dirichlet domain `ΩD` and the neighbourhood `Z`, from its form on the fine
  sites.

## References

* Core, `lem:base-setting`, `def:lattices`(iii).
-/

@[expose] public section

open Set

namespace CoreLean

namespace WilsonLoop

open Lattices

/-- A point of the cell `Δ₀(x)` of a fine site lies within `a₀ / 2` of the point `x a₀`. -/
theorem Scales.dist_emb_le_of_mem_Δ_zero {S : Scales} {x : Site S.size}
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ Δ S.L S.k S.mT 0 (S.emb x)) :
    dist (S.emb x) z ≤ eta S.L S.k / 2 := by
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hz
  rwa [dist_comm, dist_eq_norm]

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The neighbourhood condition of `lem:base-setting` from the fine sites**: if, for every site
`y` of the layer `j` of `D` (`y ∈ Ω_j \ Ω_{j+1}`) within the `ℓ^∞`-distance `5` of the Dirichlet
domain `ΩD`, every site within the distance `(20 + 5R₁) L^m L^j` of `y` lies in `Z`, then `Z` is
a neighbourhood of `ΩD` as in `lem:base-setting` for `D.toSeqDom`, with `M₁ = L^m`
(`WalkLocal.RetainedBaseNeighbourhood`).  A point `y` of the torus lies in a cell `Δ₀(y')` of a
site `y'` of the layer, of the radius `a₀ / 2`; a point within `4a₀` of `ΩD` puts `y'` within
`5` of a site of `ΩD`, and a site within `(20 + 5R₁)M₁a_j` of `y` lies within
`(20 + 5R₁)M₁L^j` of `y'` (`Scales.dinf_le_of_dist_le`). -/
theorem retainedBaseNeighbourhood_of_dinf {m R₁ : ℕ} {ΩD Z : Finset (Site S.size)}
    (h : ∀ j ≤ S.k, ∀ y ∈ D.Ω j, y ∉ D.Ω (j + 1) → (∃ v ∈ ΩD, Blocks.dinf v y ≤ 5) →
      ∀ x, Blocks.dinf x y ≤ (20 + 5 * R₁) * S.L ^ m * S.L ^ j → x ∈ Z) :
    WalkLocal.RetainedBaseNeighbourhood D.toSeqDom m R₁ (S.toTorus ΩD)
      (Site.cast D.size_eq_N0 '' (Z : Set (Site S.size))) := by
  intro j hj y hy hy' ⟨v, hv, hvy⟩ x hx
  simp only [toSeqDom_k] at hj
  obtain ⟨y', hy'Ω, hyy'⟩ := Scales.mem_toTorus.1 (D.mem_toSeqDom_Ω.1 hy)
  obtain ⟨v', hv'Ω, hvv'⟩ := Scales.mem_toTorus.1 hv
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  have hv' := Scales.dist_emb_le_of_mem_Δ_zero hvv'
  refine ⟨x.cast D.size_eq_N0.symm, h j hj y' hy'Ω (fun h' ↦ hy' ?_) ⟨v', hv'Ω, ?_⟩ _ ?_, ?_⟩
  · exact D.mem_toSeqDom_Ω.2 (Scales.mem_toTorus.2 ⟨y', h', hyy'⟩)
  · refine Scales.dinf_le_of_dist_le hyy' ((dist_triangle _ v _).trans ?_)
    have : dist v y ≤ 4 * eta S.L S.k := by
      rw [dist_comm]
      simpa [toSeqDom_L, toSeqDom_k, sp_eq_natCast_mul_eta] using hvy
    refine (add_le_add hv' this).trans ?_
    push_cast
    linarith
  · refine Scales.dinf_le_of_dist_le hyy' ?_
    rw [← ef_eq_emb]
    refine hx.trans (le_of_eq ?_)
    simp only [toSeqDom_L, toSeqDom_k, sp_eq_natCast_mul_eta]
    push_cast
    ring
  · exact Site.cast_cast_symm _ x

end DomainSeq

end WilsonLoop

end CoreLean
