module

public import CoreLean.SFGeometry
public import CoreLean.SFShellDecay
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The weighted distance of a sequence of domains between fine sites — `def:distance`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:distance`) measures the decay of the
propagators of a sequence of domains in the *weighted distance* `d(z, z')` of two points of the
torus, the infimum of the weighted lengths `∫ |γ̇|₁ / a_{j(γ)}` of the paths between them, where
`j(z)` is the largest `j` with `z ∈ Ω_j`.  Upstream defines it for its sequences
(`CoreLean.Lattices.wdist`) and reads it at the fine sites (`CoreLean.Lattices.SeqDom.dF`).  This
file reads it at the fine sites of our sequences of domains.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.siteDist`: the weighted distance `d(x, x')` of two fine sites,
  upstream's `SeqDom.dF` of the sequence `DomainSeq.toSeqDom`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.ef_cast_eq_emb`: upstream's point of the torus of a cast fine site.
* `CoreLean.WilsonLoop.DomainSeq.siteDist_nonneg`, `siteDist_self`, `siteDist_comm`,
  `siteDist_triangle`: it is a pseudo-distance.
* `CoreLean.WilsonLoop.DomainSeq.dinf_div_pow_le_siteDist`: for a sequence whose domains above
  `m` are empty the weights are at least `a_m⁻¹`, so that `|x - x'|_∞ / L^m ≤ d(x, x')`
  (upstream's `SeqDom.dF_ge_dinf`).
* `CoreLean.WilsonLoop.DomainSeq.siteDist_le_of_sc_eq_zero`: near a site of the scale `0`,
  `d(x, x') ≤ 4 |x - x'|_∞`.

## References

* Core, `def:distance`, `lem:distance`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

open Lattices

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- The point of the torus of a fine site read in upstream's fine lattice is the point of the site
(`DomainSeq.ef_eq_emb` at a cast site). -/
@[simp]
theorem ef_cast_eq_emb (x : Site S.size) :
    D.toSeqDom.ef (x.cast D.size_eq_N0) = S.emb x := by
  rw [ef_eq_emb, Site.cast_cast, Site.cast_rfl]

/-- **The weighted distance `d(x, x')` of a sequence of domains between two fine sites** (Core,
`def:distance`): the infimum of the weighted lengths of the paths of the torus from `x` to `x'`,
the length in a layer being measured in the spacing of the layer.  It is upstream's
`CoreLean.Lattices.SeqDom.dF` of the sequence `DomainSeq.toSeqDom`, in the units in which
`a_k = 1` (`Scales.spacing`). -/
def siteDist (x x' : Site S.size) : ℝ :=
  D.toSeqDom.dF (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0)

theorem siteDist_nonneg (x x' : Site S.size) : 0 ≤ D.siteDist x x' :=
  D.toSeqDom.dF_nonneg _ _

@[simp]
theorem siteDist_self (x : Site S.size) : D.siteDist x x = 0 :=
  D.toSeqDom.dF_self _

theorem siteDist_comm (x x' : Site S.size) : D.siteDist x x' = D.siteDist x' x :=
  D.toSeqDom.dF_comm _ _

theorem siteDist_triangle (x y z : Site S.size) :
    D.siteDist x z ≤ D.siteDist x y + D.siteDist y z :=
  D.toSeqDom.dF_triangle _ _ _

/-- **The weighted distance of a sequence whose domains above `m` are empty** is at least the
`ℓ^∞`-distance in the unit `a_m` (Core, `def:distance`: the weights are at least `a_m⁻¹`), in the
units of the fine lattice: `|x - x'|_∞ / L^m ≤ d(x, x')`. -/
theorem dinf_div_pow_le_siteDist {m : ℕ} (hm : D.Ω (m + 1) = ∅) (x x' : Site S.size) :
    (Blocks.dinf x x' : ℝ) / (S.L : ℝ) ^ m ≤ D.siteDist x x' := by
  have h := D.toSeqDom.dF_ge_dinf (m := m) (by rw [toSeqDom_Ω, hm]; exact Scales.toTorus_empty)
    (x.cast D.size_eq_N0) (x'.cast D.size_eq_N0)
  rwa [Blocks.dinf_cast] at h

/-- **The weighted distance near a site of the scale `0`** (Core, `def:distance`) is at most the
`ℓ¹`-distance of the fine lattice: if `|x - y|_∞ ≤ c` and `(c + 1) L ≤ RM`, then `d(x, y) ≤ 4c`.
From upstream's `SeqDom.dF_le_near`. -/
theorem siteDist_le_of_sc_eq_zero {c : ℕ} (hRM : (c + 1) * S.L ≤ R * S.L ^ e) {x y : Site S.size}
    (hx : D.toDomSeq.sc x = 0) (hxy : Blocks.dinf x y ≤ c) : D.siteDist x y ≤ 4 * c := by
  have h := D.toSeqDom.dF_le_near (c := c + 1) (by exact_mod_cast hRM) (x.cast D.size_eq_N0)
    (y.cast D.size_eq_N0) (by
      rw [D.sc_toSeqDom_cast, hx, Blocks.dinf_cast]
      have : (Blocks.dinf x y : ℝ) ≤ c := by exact_mod_cast hxy
      simp; linarith)
  rw [D.sc_toSeqDom_cast, hx] at h
  refine h.trans ?_
  simp only [zero_tsub, pow_zero, div_one]
  have h1 := D.toSeqDom.d1_le_four_dinf (x.cast D.size_eq_N0) (y.cast D.size_eq_N0)
  rw [Blocks.dinf_cast] at h1
  exact_mod_cast h1.trans (by omega)

end DomainSeq

end WilsonLoop

end CoreLean

end
