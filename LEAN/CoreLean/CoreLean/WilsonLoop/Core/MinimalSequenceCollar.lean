module

public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar

/-!
# The collar of a minimal sequence

The minimal sequence of a set `X` of the order `n` (Core, `def:minimal-sequence`,
`Continuum Limit Drafts/BALABAN_CORE.tex`) has the domains `Ω_m(X)`, which contain the points at
the depth `t_m ≤ 20 M_c a_m` in `X` (the remark after the definition).  So the bonds of the layers
below `n` lie within `20 M_c a_n` of the complement of `X`: in the collar of `X` of
`lem:localised-background` (`DomainSeq.collarBonds`).  With `DomainSeq.IsDeep.of_distGE`, a point
deep in `X` has a large weighted distance to these bonds, as the proof of `lem:old-tests`(i) uses.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.le_of_mem_layerBonds`: a sequence with `Ω_{j+1} = ∅` has its
  layers among `Γ_0, …, Γ_j`.
* `CoreLean.WilsonLoop.layerBonds_minimalSeq_subset_collarBonds`: the layers `j ≠ n` of the
  minimal sequence of `X` of the order `n` lie in the collar of the width `20 M_c a_n` about `Xᶜ`.

## References

* Core, `def:minimal-sequence` and the remark after it, `def:distance`, `lem:localised-background`,
  the proof of `lem:old-tests`(i), "The comparison".
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **The layers of a sequence of order at most `j`**: if `Ω_{j+1} = ∅`, a bond of a layer `Γ_i`
has `i ≤ j` (`notMem_layerBonds_of_lt`). -/
theorem le_of_mem_layerBonds {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ D.layerBonds i hi) : i ≤ j :=
  not_lt.1 fun hji ↦ notMem_layerBonds_of_lt hΩ hi hji b hb

end DomainSeq

variable {S : Scales} {eMc M₁ : ℕ} {X : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {n : ℕ}
  {hn : n ≤ S.k}

/-- The minimal sequence of the order `n` has `Ω_{n+1} = ∅`. -/
@[simp]
theorem minimalSeq_Ω_succ : (minimalSeq S eMc M₁ X heMc n hn).Ω (n + 1) = ∅ :=
  minimalΩ_of_lt n.lt_succ_self

/-- **The layers below the order of a minimal sequence lie in the collar of `X`** (Core, the remark
after `def:minimal-sequence`; the proof of `lem:old-tests`(i), "The comparison"): in the minimal
sequence of `X` of the order `n`, `M₁ ≤ M_c`, a bond of a layer `j ≠ n` has its first end within
`20 M_c a_n` of the complement of `X`.  The layer is below `n`, and the end is not in `Ω_n(X)`,
which contains the points at the depth `t_n ≤ 20 M_c a_n` in `X`. -/
theorem layerBonds_minimalSeq_subset_collarBonds (hM₁ : M₁ ≤ S.L ^ eMc) {j : ℕ} (hjn : j ≠ n)
    (hj : j ≤ S.k) :
    (minimalSeq S eMc M₁ X heMc n hn).layerBonds j hj ⊆
      (minimalSeq S eMc M₁ X heMc n hn).collarBonds X (20 * S.L ^ eMc * S.L ^ n) j hj := by
  intro b hb
  set D := minimalSeq S eMc M₁ X heMc n hn
  have hlt : j < n := lt_of_le_of_ne (DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hb) hjn
  have hw : (S.cells j hj).centre b.2 ∉ minimalDomain S eMc M₁ X n := by
    rw [← minimalSeq_Ω_of_le (heMc := heMc) (hn := hn) le_rfl]
    exact fun h ↦ (D.mem_layerBonds.1 hb).2.1 (D.Ω_anti hlt h)
  exact DomainSeq.mem_collarBonds.2 ⟨hb, Scales.mem_bondsMeeting.2 (.inl (siteNbhd_mono Subset.rfl
    (minimalDepth_le_twenty_mul hM₁ n) (mem_siteNbhd_of_notMem_minimalDomain (by omega) hw)))⟩

end WilsonLoop

end CoreLean
