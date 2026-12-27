module

public import CoreLean.WilsonLoop.Core.LayerLift

/-!
# The fine bonds which join the two blocks of a bond of the layers

A fine bond which goes from the block of `c_-` to the block of `c_+`, for a bond `c` of a layer `j`,
lies in or between the blocks of `c` and of no other bond of the layers up to `j`.  A bond of a
finer layer `i < j` has both its blocks outside `Ω_{i+1} ⊃ Ω_j`, while one end of `c` lies in `Ω_j`;
and a bond of the layer `j` with a crossing bond in common has the same two blocks.  So a `1`-form
on the crossing bonds of `c` is read by the average at `c` only, except for the coarser bonds with
`c` in or between their blocks.

This is the reason why the linearised averages at single bonds can be corrected one by one (Core
`def:chain-fields`, "the inverse acts separately on each face", for the lift `I_c`; and the
correction fields of `Core/FaceCorrection.lean`).

## Main statements

* `SequenceOperators.eq_of_mem_Bc_of_crosses`: the crossing bond determines the bond of the layers.
* `SequenceOperators.Qseq_eq_zero_of_crosses`: the averages of a form on the crossing bonds.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

namespace SequenceOperators

variable {S : SeqDom}

/-! ### The bonds which cross a face -/

/-- A step `a_j e_μ` of the lattice `T^{(j)}`, and the sum of two steps, are not zero on the torus,
which has at least three points of `T^{(j)}` in each direction. -/
theorem smul_unit_ne_zero {j : ℕ} (hj : j ≤ S.k) (μ ν : Fin 4) :
    ((S.L ^ j : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) μ ≠ 0 ∧
    ((S.L ^ j : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) μ +
      ((S.L ^ j : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) ν ≠ 0 := by
  have h3 : 3 * S.L ^ j ≤ SequenceAverages.N0 S := S.toDomSeq.three_mul_le_N hj
  have hp : 0 < S.L ^ j := pow_pos S.Lpos _
  have key : ∀ m, 0 < m → m < SequenceAverages.N0 S → (m : ZMod (SequenceAverages.N0 S)) ≠ 0 :=
    fun m h0 h1 h ↦ by
      have := natCast_inj_lt S h1 (by omega) (h.trans Nat.cast_zero.symm)
      omega
  have h1 := key (S.L ^ j) hp (by omega)
  have h2 := key (S.L ^ j + S.L ^ j) (by omega) (by omega)
  rw [Nat.cast_add] at h2
  refine ⟨fun h ↦ h1 ?_, fun h ↦ ?_⟩
  · simpa [unit] using congrFun h μ
  · have h := congrFun h μ
    by_cases hμ : ν = μ
    · subst hμ
      exact h2 (by simpa [unit] using h)
    · exact h1 (by simpa [unit, Pi.single_eq_of_ne (Ne.symm hμ)] using h)

/-- **A fine bond which crosses from one block of a bond `c` of the layers to the other lies in or
between the blocks of no other bond of the layers up to that of `c`.** -/
theorem eq_of_mem_Bc_of_crosses {c c' : LBond S} (hc : c'.1.1 ≤ c.1.1)
    {b : Tor (ellT S.L S.mT) × Fin 4} (h1 : b.1 ∈ S.Δy (c.1.1, c.1.2.1))
    (h2 : S.bend 0 b.1 b.2 ∈ S.Δy (c.1.1, S.bend c.1.1 c.1.2.1 c.1.2.2))
    (hb : b ∈ S.Bc c'.1.1 c'.1.2.1 c'.1.2.2) : c' = c := by
  have hT := S.bend_mem c.2.2.1 c.1.2.2
  have hT' := S.bend_mem c'.2.2.1 c'.1.2.2
  have hL := c.2.2.2.1
  have hL' := c'.2.2.2.2
  rw [← bend_eq_step] at hL hL'
  have h1 := S.mem_Δy.1 h1
  have h2 := S.mem_Δy.1 h2
  rcases hc.lt_or_eq with hlt | heq
  · -- a finer bond: its blocks do not meet `Ω_j`, and one of the ends lies there
    exfalso
    have key : ∀ {x y y' : Tor (ellT S.L S.mT)}, y ∈ S.TL c.1.1 → y ∈ S.Ω c.1.1 →
        x ∈ Δ S.L S.k S.mT c.1.1 y → x ∈ S.TL 0 → y' ∈ S.TL c'.1.1 → y' ∉ S.Ω (c'.1.1 + 1) →
        x ∉ Δ S.L S.k S.mT c'.1.1 y' := fun hy hyΩ hxy hx hy' hy'Ω hxy' ↦
      hy'Ω (S.Ω_anti hlt (S.Δ_subset_Ω c.2.1 hy hyΩ
        (S.mem_Δ_of_mem_Δ hc c.2.1 hx hy' hy hxy' hxy)))
    rcases hL with hΩ | hΩ
    · rcases hb.1 with h | h
      · exact key c.2.2.1 hΩ h1.1 h1.2 c'.2.2.1 hL'.1 (S.mem_Δy.1 h).1
      · exact key c.2.2.1 hΩ h1.1 h1.2 hT' hL'.2 (S.mem_Δy.1 h).1
    · rcases hb.2 with h | h
      · exact key hT hΩ h2.1 h2.2 c'.2.2.1 hL'.1 (S.mem_Δy.1 h).1
      · exact key hT hΩ h2.1 h2.2 hT' hL'.2 (S.mem_Δy.1 h).1
  · -- a bond of the same layer: the ends agree
    have hu : ∀ {x y y' : Tor (ellT S.L S.mT)}, y ∈ S.TL c.1.1 → x ∈ Δ S.L S.k S.mT c.1.1 y →
        x ∈ S.TL 0 → y' ∈ S.TL c'.1.1 → x ∈ S.Δy (c'.1.1, y') → y' = y :=
      fun hy hxy hx hy' hxy' ↦ by
        rw [heq] at hy' hxy'
        obtain ⟨_, _, hu⟩ := S.unique_cell c.2.1 hx
        exact (hu _ ⟨hy', (S.mem_Δy.1 hxy').1⟩).trans (hu _ ⟨hy, hxy⟩).symm
    have hinj := emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT)
      S.Lpos (N0_eq S)
    have he (d : LBond S) : S.bend d.1.1 d.1.2.1 d.1.2.2 = S.ef (ynext S d.1.1
        (initialFine S d) d.1.2.2) := by
      rw [ef_ynext, ef_initialFine]; rfl
    have hsm := fun μ ν ↦ smul_unit_ne_zero (S := S) c.2.1 μ ν
    rw [he] at h2 hT
    rw [← ef_initialFine S c] at h1
    have hTc : S.ef (initialFine S c) ∈ S.TL c.1.1 := by rw [ef_initialFine]; exact c.2.2.1
    have hTc' : S.ef (initialFine S c') ∈ S.TL c'.1.1 := by rw [ef_initialFine]; exact c'.2.2.1
    rw [SeqDom.Bc, SeqDom.blocks, Set.mem_ofPred_eq, he, ← ef_initialFine S c'] at hb
    rw [he] at hT'
    rcases hb with ⟨h | h, h' | h'⟩
    · have e1 := hinj (hu hTc h1.1 h1.2 hTc' h)
      have e2 := hinj (hu hT h2.1 h2.2 hTc' h')
      rw [e1, ynext, left_eq_add] at e2
      exact absurd e2 (hsm _ 0).1
    · have e1 := hinj (hu hTc h1.1 h1.2 hTc' h)
      have e2 := hinj (hu hT h2.1 h2.2 hT' h')
      rw [e1, ynext, ynext, heq, add_right_inj] at e2
      have e3 : c'.1.2.2 = c.1.2.2 := by
        by_contra hne
        have h := congrFun e2 c.1.2.2
        refine (hsm c.1.2.2 0).1 ?_
        funext ν
        by_cases hν : ν = c.1.2.2
        · subst hν
          rw [← h]
          simp [unit, Pi.single_eq_of_ne (Ne.symm hne)]
        · simp [unit, Pi.single_eq_of_ne hν]
      have e4 := congrArg S.ef e1
      rw [ef_initialFine, ef_initialFine] at e4
      exact Subtype.ext (Prod.ext heq (Prod.ext e4 e3))
    · have e1 := hinj (hu hTc h1.1 h1.2 hT' h)
      have e2 := hinj (hu hT h2.1 h2.2 hTc' h')
      rw [e2, ynext, ynext, heq, add_assoc, add_eq_left] at e1
      exact absurd e1 (hsm _ _).2
    · have e1 := hinj (hu hTc h1.1 h1.2 hT' h)
      have e2 := hinj (hu hT h2.1 h2.2 hT' h')
      rw [e1, ynext, left_eq_add] at e2
      exact absurd e2 (hsm _ 0).1

variable {N : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **A form on the fine bonds which join the two blocks of a bond `c` of the layers is read by the
average at `c` only**, except for the coarser bonds with `c` in or between their blocks. -/
theorem Qseq_eq_zero_of_crosses [NeZero N] {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {c c' : LBond S}
    (hA : ∀ i x, A i x ≠ 0 → S.ef x ∈ S.Δy (c.1.1, c.1.2.1) ∧
      S.bend 0 (S.ef x) i ∈ S.Δy (c.1.1, S.bend c.1.1 c.1.2.1 c.1.2.2))
    (hne : c' ≠ c) (h : c.1.1 < c'.1.1 → ¬InBlocks S c c') :
    Qseq S (fun _ ↦ True) logM U A c' = 0 := by
  rcases le_or_gt c'.1.1 c.1.1 with hle | hlt
  · rw [Qseq_congr_Bc (B := 0) c' fun i x hx ↦ ?_, map_zero, Pi.zero_apply]
    by_contra h0
    obtain ⟨h1, h2⟩ := hA i x h0
    exact hne (eq_of_mem_Bc_of_crosses (b := (S.ef x, i)) hle h1 h2 hx)
  · exact Qseq_eq_zero_of_not_inBlocks hA hlt.le (h hlt)

end SequenceOperators

end CoreLean
