module

public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The outer bonds of a smaller sequence of domains

The Core compares the layers of a sequence of domains with those of a smaller one, whose domains
lie in the given ones and are cut down near the complement of a set `Y`: the localised sequences
(the paragraph before `prop:chain-domains`) and the sequence of `lem:join-plaquettes`.  A bond of a
layer `j` of the smaller sequence which is not a bond of the layer `j` of the given one (an *outer*
bond) has an end in `Ω_{j+1}` which is not in the smaller `Ω_{j+1}`; when that domain is cut down
by a minimal domain `Ω_m(Y)`, the end lies within the depth `t_m` of `Yᶜ`, and the bond within
`t_m + a_m` for `j ≤ m`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_end_mem_sdiff_of_notMem_layerBonds`: an outer bond has an
  end in `Ω_{j+1}` outside the smaller `Ω_{j+1}`.
* `CoreLean.WilsonLoop.exists_dinf_le_of_notMem_minimalDomain`,
  `CoreLean.WilsonLoop.mem_siteNbhd_of_notMem_minimalDomain`: a point outside `Ω_m(Y)` lies within
  the depth `t_m` of `Yᶜ`.
* `CoreLean.WilsonLoop.Scales.mem_bondsWithin_siteNbhd_of_end`: a bond of `T^{(j)}` with an end
  within `d` of a set lies within `d + a_m` of it, `j ≤ m`.

## References

* Core, the paragraph before `prop:chain-domains`; the proof of `lem:join-plaquettes`, "The data";
  the remark after `def:minimal-sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {S : Scales}

/-- **A point outside `Ω_m(X)` lies within the depth `t_m` of `Xᶜ`** (the contrapositive of
`mem_minimalDomain_of_distGE`). -/
theorem exists_dinf_le_of_notMem_minimalDomain {eMc M₁ m : ℕ} {X : Finset (Site S.size)}
    (hm : eMc + m ≤ S.mT + S.k) {x : Site S.size} (hx : x ∉ minimalDomain S eMc M₁ X m) :
    ∃ z ∈ Xᶜ, dinf z x ≤ minimalDepth S eMc M₁ m :=
  exists_dinf_le_of_not_distGE fun h ↦ hx (mem_minimalDomain_of_distGE hm h)

/-- A point outside `Ω_m(X)` lies in the neighbourhood of the width `t_m` of `Xᶜ`. -/
theorem mem_siteNbhd_of_notMem_minimalDomain {eMc M₁ m : ℕ} {X : Finset (Site S.size)}
    (hm : eMc + m ≤ S.mT + S.k) {x : Site S.size} (hx : x ∉ minimalDomain S eMc M₁ X m) :
    x ∈ siteNbhd Xᶜ (minimalDepth S eMc M₁ m) := by
  obtain ⟨z, hz, hzx⟩ := exists_dinf_le_of_notMem_minimalDomain hm hx
  exact mem_siteNbhd.2 ⟨z, hz, by rwa [dinf_comm]⟩

/-- **A bond with an end near a set lies near it**: a bond of `T^{(j)}` with an end within `d` of
`Z` has both ends within `d + a_m` of `Z`, for `j ≤ m`, the side of the blocks of `T^{(j)}` being
`a_j ≤ a_m`. -/
theorem Scales.mem_bondsWithin_siteNbhd_of_end {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} {y : Site (S.cellNum j)} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
    {Z : Finset (Site S.size)} {d m : ℕ} (hyZ : (S.cells j hj).centre y ∈ siteNbhd Z d)
    (hjm : j ≤ m) : b ∈ S.bondsWithin j hj (siteNbhd Z (d + S.L ^ m)) := by
  have hd := (S.cells j hj).dinf_centre_add_unit_le b.2 b.1
  have hside : (S.cells j hj).side ≤ S.L ^ m := Nat.pow_le_pow_right S.L_pos hjm
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hyZ
  have key : ∀ x, dinf x ((S.cells j hj).centre y) ≤ S.L ^ m → x ∈ siteNbhd Z (d + S.L ^ m) :=
    fun x hx ↦ mem_siteNbhd.2 ⟨z, hz,
      (dinf_triangle x ((S.cells j hj).centre y) z).trans (by omega)⟩
  refine Scales.mem_bondsWithin.2 ⟨key _ ?_, key _ ?_⟩ <;> rcases hy with rfl | rfl
  · exact (dinf_self _).trans_le (Nat.zero_le _)
  · exact hd.trans hside
  · rw [dinf_comm]
    exact hd.trans hside
  · exact (dinf_self _).trans_le (Nat.zero_le _)

namespace DomainSeq

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'}

/-- **An outer bond has an end in `Ω_{j+1}` outside the smaller `Ω'_{j+1}`** (Core, the paragraph
before `prop:chain-domains`, and the proof of `lem:join-plaquettes`, "The data"): if `Ω'_j ⊆ Ω_j`,
a bond of the layer `j` of `D'` which is not a bond of the layer `j` of `D` has an end in `Ω_{j+1}`,
which is not in `Ω'_{j+1}`. -/
theorem exists_end_mem_sdiff_of_notMem_layerBonds {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} (h : D'.Ω j ⊆ D.Ω j) (hb : b ∈ D'.layerBonds j hj)
    (hbD : b ∉ D.layerBonds j hj) :
    ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧ (S.cells j hj).centre y ∈ D.Ω (j + 1) ∧
      (S.cells j hj).centre y ∉ D'.Ω (j + 1) := by
  rw [mem_layerBonds] at hb hbD
  obtain ⟨y, hy, hyΩ⟩ : ∃ y, (y = b.2 ∨ y = b.2 + unit _ b.1) ∧
      (S.cells j hj).centre y ∈ D.Ω (j + 1) := by
    by_contra! h'
    exact hbD ⟨hb.1.imp (h ·) (h ·), h' _ (Or.inl rfl), h' _ (Or.inr rfl)⟩
  refine ⟨y, hy, hyΩ, ?_⟩
  rcases hy with rfl | rfl
  exacts [hb.2.1, hb.2.2]

end DomainSeq

end WilsonLoop

end CoreLean
