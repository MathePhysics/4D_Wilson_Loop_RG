module

public import CoreLean.US8e
public import CoreLean.RemIndex

@[expose] public section

/-! # The boxes of the bonds of `𝖼(𝒪)` in the enlargements of a cube of the index `n`

`lem:remainder-local`(ii), with `lem:unit-objects` (BALABAN_CORE.tex): the maps of the unit lattice at a bond `c` of
`𝖼(𝒪)` need the smallness on a set containing the box `Δ'_c`. For a cube `□` of the index `n` whose `□̃^r` contains a
site `x` of a block of the box, the box lies in `□̃^{r+1}`: its points are within `a_n/2 + (6h + 2)a_n + a_n/2 = 3La_n`
of `x` (`L = 2h + 1`), and `3La_n ≤ L^{M_w}a_n = M_wa_n`, the step of the enlargements (`box_sub_enl_succ`). For the
first end of `b₀(c)` in `□̃^r` with `r + 3 ≤ R` the cube has the index `n` (`index_eq_of_enl`), so that the box of `c`
lies in `□̃^{r+1}` (`box_of_lbc_enl`).
* `box_sub_enl_succ`, `block_step_sub_enl`, `box_of_lbc_enl`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **A box with a site of one of its blocks in `□̃^r` lies in `□̃^{r+1}`**, for a cube `□` of the index `n` and
`3L ≤ L^{M}`. -/
lemma box_sub_enl_succ (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {q : Cube S hM hR} (hqn : (q.1 : ℕ) = n) (h3L : 3 * S.L ≤ S.L ^ S.mM)
    (y : Site (nn (hS S) S.mT S.k n)) {x : Site (SequenceAverages.N0 S)} {z₁ : Site (nn (hS S) S.mT S.k n)}
    (hz₁ : z₁ ∈ DeltaP y (hS S)) (hx1 : x ∈ blockN S n z₁) {r : ℕ} (hx0 : x ∈ enl q r) :
    (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl q (r + 1) := by
  intro w hw
  simp only [Set.mem_iUnion] at hw
  obtain ⟨z₂, hz₂, hw2⟩ := hw
  have hd : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx0
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hz12 : Blocks.dinf z₂ z₁ ≤ 6 * hS S + 2 := by
    have h1 : Blocks.dinf z₂ y ≤ 3 * hS S + 1 := hz₂
    have h2 : Blocks.dinf z₁ y ≤ 3 * hS S + 1 := hz₁
    have := Blocks.dinf_triangle z₂ y z₁
    rw [Blocks.dinf_comm y z₁] at this
    omega
  have hlp : dist (levelPoint S n z₂) (levelPoint S n z₁) ≤ ((6 * hS S + 2 : ℕ) : ℝ) * sp S.L S.k n := by
    rw [dist_levelPoint S hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz12) hspn.le
  push_cast at hlp
  have hw' : dist (S.ef w) (levelPoint S n z₂) ≤ sp S.L S.k n / 2 := hw2
  have hx' : dist (S.ef x) (levelPoint S n z₁) ≤ sp S.L S.k n / 2 := hx1
  have hLh : (S.L : ℝ) = 2 * hS S + 1 := by exact_mod_cast L_eq S
  have h3L' : 3 * (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast h3L
  -- the box has the diameter `3La_n ≤ M a_n`
  have hbox : (6 * (hS S : ℝ) + 3) * sp S.L S.k n ≤ ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    have e : (6 * (hS S : ℝ) + 3) = 3 * (S.L : ℝ) := by rw [hLh]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h3L' hspn.le
  show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  unfold sM at hd ⊢
  rw [hqn] at hd ⊢
  have a1 := dist_triangle (S.ef w) (levelPoint S n z₂) (cubeC hM hR (q := q))
  have a2 := dist_triangle (levelPoint S n z₂) (levelPoint S n z₁) (cubeC hM hR (q := q))
  have a3 := dist_triangle (levelPoint S n z₁) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm (levelPoint S n z₁) (S.ef x)] at a3
  have e : (((r + 1 : ℕ) : ℝ) + 1) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) =
      ((r : ℝ) + 1) * (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) + ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    push_cast; ring
  rw [e]
  have e2 : (6 * (hS S : ℝ) + 3) * sp S.L S.k n =
      sp S.L S.k n / 2 + (6 * (hS S : ℝ) + 2) * sp S.L S.k n + sp S.L S.k n / 2 := by ring
  linarith only [a1, a2, a3, hd, hlp, hw', hx', hbox, e2]

/-- **The block of a neighbour**: if a site of the block of `z` lies in `□̃^r`, the block of `z + e_ν` lies in
`□̃^{r+1}`. -/
lemma block_step_sub_enl (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {q : Cube S hM hR} (hqn : (q.1 : ℕ) = n) (h3L : 3 * S.L ≤ S.L ^ S.mM)
    (z : Site (nn (hS S) S.mT S.k n)) (ν : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ blockN S n z) {r : ℕ}
    (hx0 : x ∈ enl q r) : blockN S n (z + unit _ ν) ⊆ enl q (r + 1) := fun w hw => by
  have h0 : z ∈ DeltaP z (hS S) := by
    show Blocks.dinf z z ≤ 3 * hS S + 1
    rw [RetainedUnit.dinf_self_zero]
    omega
  have h1 : z + unit _ ν ∈ DeltaP z (hS S) := by
    show Blocks.dinf (z + unit _ ν) z ≤ 3 * hS S + 1
    exact (CoreLean.dinf_add_unit z ν).trans (by omega)
  exact box_sub_enl_succ S hn hqn h3L z h0 hx hx0 (Set.mem_biUnion h1 hw)

variable {N : ℕ} {S : SeqDom} {n : ℕ}
variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **The box of a bond of `𝖼(𝒪)` whose first end lies in `□̃^r` lies in `□̃^{r+1}`**, for `r + 3 ≤ R` and
`3L ≤ L^{M_w}`. -/
lemma box_of_lbc_enl (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) (h3L : 3 * S.L ≤ S.L ^ mw)
    {r : ℕ} (hRr : r + 3 ≤ S.R) {q : Cube T hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (c : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n})
    (hx0 : LayerBump.initialFine (oldSeq S n) (lbc hn c) ∈ enl (S := T) q r) :
    boxR S n c.1 ⊆ enl (S := T) q (r + 1) := by
  have hqn := index_eq_of_enl S hn mw hmw hC hD r hRr q hq (lbc hn c) (fromBO_lbOf hn _) hx0
  have hz : (cb (hS S) S.mT S.k n c.1).2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) :=
    inBc_deltaP (bondBc_bZero (by have := hlev n; omega) (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1).1
  exact box_sub_enl_succ T hn.le hqn h3L _ hz (cm_lbOf_mem hn (central_mem_bO S hn c.1 c.2)) hx0

end WalkFamilies
end CoreLean
