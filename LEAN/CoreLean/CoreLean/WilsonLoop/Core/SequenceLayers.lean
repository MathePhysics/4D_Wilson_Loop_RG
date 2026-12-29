module

public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.Sequence

/-!
# The layers of a set for a sequence of domains, and the scales of the sites

For a sequence of domains `D` the layer of `X` which contains a site `x` (`layerOf D.Ω n X`, Core
`def:pair-space-layers`) is that of the index `min(j(x), n)`, with `j(x)` the scale of the site.

For a domain sequence, `DomainSeq.mem_layerOf_min_sc` identifies the witness whose existence
`exists_mem_layerOf` gives for an arbitrary family of sets starting at a layer containing `x`.

## Main statements

* `DomainSeq.mem_layerOf_min_sc`: a site of `X` lies in the layer `X_m`, `m = min(j(x), n)`.
* `DomainSeq.mem_layerOf_sc`: it lies in the layer of its own scale, if it is not in `Ω_{n+1}`.
* `DomainSeq.le_sc_of_mem_layerOf`: a site of the layer `X_m` has at least the scale `m`.

## References

* Core `def:sequence`, `def:pair-space-layers`, `eq:layer-factor`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.DomainSeq

open Blocks

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R) {n i : ℕ}
  {X : Finset (Site S.size)} {x : Site S.size}

/-- **A site of `X` lies in the layer `X_m` of the index `m = min(j(x), n)`**, `j(x)` its scale
(Core, `eq:layer-factor`, the remark after `def:sequence`). -/
theorem mem_layerOf_min_sc (n : ℕ) (hx : x ∈ X) :
    x ∈ layerOf D.Ω n X (min (D.toDomSeq.sc x) n) := by
  rcases lt_or_ge (D.toDomSeq.sc x) n with h | h
  · rw [min_eq_left h.le, layerOf_of_lt _ _ h]
    exact mem_inter.2 ⟨hx, D.mem_sdiff_sc x⟩
  · rw [min_eq_right h, layerOf_self]
    exact mem_inter.2 ⟨hx, D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x n).2 h)⟩

/-- A site lies in the layer `X_m` of the whole torus of the index `m = min(j(x), j)`, `j(x)` its
scale (Core, `eq:layer-factor`, the remark after `def:sequence`). -/
theorem mem_layerOf_univ_min_sc (j : ℕ) (x : Site S.size) :
    x ∈ layerOf D.Ω j univ (min (D.toDomSeq.sc x) j) :=
  D.mem_layerOf_min_sc j (mem_univ x)

/-- For a sequence of domains with `Ω_{j+1} = ∅`, the domains `Ω_i` which contain a site have
`i ≤ j`. -/
theorem le_of_mem_of_eq_empty {j : ℕ} (hx : x ∈ D.Ω i) (hj : D.Ω (j + 1) = ∅) : i ≤ j := by
  by_contra hij
  have := D.Ω_anti (show j + 1 ≤ i by omega) hx
  rw [hj] at this
  exact Finset.notMem_empty x this

/-- A site of the layer `X_m`, `m ≤ n`, has at least the scale `m`. -/
theorem le_sc_of_mem_layerOf (hi : i ≤ n) (hx : x ∈ layerOf D.Ω n X i) :
    i ≤ D.toDomSeq.sc x :=
  (D.toDomSeq.mem_iff x i).1 (D.mem_toDomSeq_Ω.2
    (mem_inter.1 (layerOf_subset_inter D.Ω X hi hx)).2)

/-- **A site of `X` which is not in `Ω_{n+1}` lies in the layer of its scale**, which is at most
`n`: the spacing of the layer is the unit `a(x)` of the site. -/
theorem mem_layerOf_sc (hx : x ∈ X) (hn : x ∉ D.Ω (n + 1)) :
    D.toDomSeq.sc x ≤ n ∧ x ∈ layerOf D.Ω n X (D.toDomSeq.sc x) := by
  have h : D.toDomSeq.sc x ≤ n := not_lt.1 fun h ↦
    hn (D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x (n + 1)).2 h))
  exact ⟨h, by simpa only [min_eq_left h] using D.mem_layerOf_min_sc n hx⟩

end CoreLean.WilsonLoop.DomainSeq
