module

public import CoreLean.TermGeometry3
public import CoreLean.GridCellBase
public import CoreLean.LACubeSplit

@[expose] public section

/-! # The terms of a cube constituent: their scales and the near terms

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "Let `τ` be a term of the sum
`eq:cube-constituent`, at scale `j` and the level `λ`. By Lemma `lem:term-geometry`(iv), `λ ∈ {l − 1, l}`, so that
`j ≤ λ − 1 − N_t ≤ l − 1 − N_t`, the box `Z_τ` is a union of cubes of `π_{λ−1}` in `□^{∼4}` […]. A term of
`eq:cube-constituent` with `X_τ ⊂ □^{∼2}` belongs to `𝒩(□, j)`, and `Z_τ ⊂ □^{∼3}`."

For the cube `k` of `𝒢_{m+1}` (`l = m + 1`):
* `hBase_mem_set`: the support of `h^{(j)}_z` lies in the set `X_τ` of the action term `(j, z)`;
* `cubeTerm_scale`: a term of `eq:cube-constituent` has `j + N_t ≤ m` (from `λ ∈ {m, m + 1}` and the condition
  `j + 1 + N_t ≤ λ` of a term treated by its box);
* `cubeTerm_near`: if moreover `X_τ ⊂ □^{∼2}`, then `τ ∈ 𝒩(□, j)` and `Z_τ ⊂ □^{∼3}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {S : SeqDom} {n : ℕ}

/-- **The support of `h^{(j)}_z` lies in the cube of the side `2a_j` about `z`**, the set of the action term. -/
theorem hBase_mem_set {j : ℕ} {z x : Site (SequenceAverages.N0 S)} (hx : hBase S.L j z x ≠ 0) :
    S.ef x ∈ (OldTerm.pair (S := S) j z).set := by
  show S.ef x ∈ cell (2 * sp S.L S.k j) (S.ef z)
  rw [mem_cell, GridMaps.norm_ef_sub]
  have hd : Blocks.dinf x z < S.L ^ j := (Blocks.dinf_lt_iff (by have := S.Lpos; positivity)).2
    fun ν => hBase_ne_zero S.Lpos hx ν
  have hd' : (Blocks.dinf x z : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd.le
  rw [WalkFamilies.sp_eq_a0 j]
  have ha := a0_pos S
  nlinarith

/-- **The scale of a term of `eq:cube-constituent`**: `j + N_t ≤ m` for the cube `k` of `𝒢_{m+1}`. -/
theorem cubeTerm_scale (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
    (D : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem D) (hbox : TreatedByBox S D τ) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (hz : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0) :
    τ.scale + D.Nt ≤ m := by
  obtain ⟨x, hx, hzx⟩ := hz
  obtain ⟨-, hiv⟩ := term_geometry_iv hn hR hΩ hL D hτ hbox
  obtain ⟨hlev, -⟩ := hiv m k ⟨S.ef x, hx, hzx⟩
  have h1 := hbox.1
  rcases hlev with h | h <;> omega

/-- **A term of `eq:cube-constituent` with `X_τ ⊂ □^{∼2}` is a term of the near function** of the cube for its scale,
and its box lies in `□^{∼3}`. -/
theorem cubeTerm_near (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
    (D : OldTermData S n) {τ : OldTerm S} (hτ : τ.Mem D) (hbox : TreatedByBox S D τ) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (hz : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0)
    (hX2 : τ.set ⊆ cube2 S m k.1) (hjk : τ.scale ≤ S.k) :
    τ ∈ nearTerms hjk m k.1 ∧ box S n τ ⊆ cube3 S m k.1 := by
  classical
  obtain ⟨x, hx, hzx⟩ := hz
  obtain ⟨-, hiv⟩ := term_geometry_iv hn hR hΩ hL D hτ hbox
  obtain ⟨-, -, h3, -⟩ := hiv m k ⟨S.ef x, hx, hzx⟩
  refine ⟨?_, h3 hX2⟩
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · obtain ⟨-, -, hzZ, hXl, hzX, -⟩ := hτ
    have hp : (X, z) ∈ nfPairs S hjk m k.1 :=
      (mem_nfPairs S hjk m k.1 (X, z)).2 ⟨⟨hXl, hX2⟩, (D.Zs_sub j hzZ).1, hzX⟩
    exact Finset.mem_image.2 ⟨Sum.inl ⟨(X, z), hp⟩, Finset.mem_univ _, rfl⟩
  · obtain ⟨-, -, hlat, -⟩ := hτ
    have hzb : z ∈ zBox S m k.1 j := by
      unfold zBox
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlat, fun y hy => hX2 (hBase_mem_set hy)⟩
    exact Finset.mem_image.2 ⟨Sum.inr ⟨z, hzb⟩, Finset.mem_univ _, rfl⟩

end RetainedSmallField
end CoreLean
