module

public import CoreLean.WalkConn

@[expose] public section

/-!
# `lem:determinant-polymers`: the cubes of the grid and of the bonds

The grid of the parameters is that of the side `a = M'a_n`, `M' = L^m` (in the core `π_{n+1}`, `M' = LM`); `a` is an
odd multiple of `a_0` (`L` is odd), so that no site lies on the boundary of a cell (`not_mem_boundary`), and every
site lies in exactly one cell (`cell_unique`). For a bond `b`, `k_b` is the cell which contains its first end
(`kb`, `kb_spec`); the cells of `σ₀(b)` are the other cells (`paramCubes_eq`), since a cell is contained in the cell
of another lattice point only if the two points agree (`cell_sub_iff`).
-/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

lemma piSide_pos (m n : ℕ) : 0 < piSide (S := S) m n := by
  have := S.Lpos
  exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)

lemma piSide_eq (m n : ℕ) : piSide (S := S) m n = ((S.L ^ (m + n) : ℕ) : ℝ) * eta S.L S.k := by
  show ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k n = _
  unfold sp
  push_cast
  ring

lemma ef_mem_lat0 (x : Fine) : S.ef x ∈ Lat (ellT S.L S.mT) (eta S.L S.k) := by
  have h := S.ef_mem_TL0 x
  simp only [SeqDom.TL, T, sp, pow_zero, one_mul] at h
  exact h

lemma ellT_eq_eta : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k) : ℕ) : ℝ) * eta S.L S.k := by
  unfold ellT eta
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  push_cast
  rw [pow_add]
  field_simp

/-- **Every site lies in exactly one cell.** -/
lemma cell_unique {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {x : Fine} {c c' : Torus}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hc' : c' ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hx : S.ef x ∈ cell (piSide (S := S) m n) c) (hx' : S.ef x ∈ cell (piSide (S := S) m n) c') : c = c' := by
  by_contra hne
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (m + n)) := by have := S.Lpos; positivity
  have h := (cells_inter (piSide_pos m n) hK (RetainedSmallField.ellT_eq_gridSide S hmn) hc hc' hne hx hx').1
  have heta : 0 < eta S.L S.k := by
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    simpa [sp] using this
  have hodd : Odd (S.L ^ (m + n)) := (S.L_odd).pow
  exact not_mem_boundary heta (by have := S.Lpos; positivity) ellT_eq_eta hodd (piSide_eq m n)
    (ef_mem_lat0 x) hc h

/-- A cell is contained in the cell of a lattice point only if the two points agree. -/
lemma cell_sub_iff {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {c c' : Torus}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hc' : c' ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    cell (piSide (S := S) m n) c ⊆ cell (piSide (S := S) m n) c' ↔ c = c' := by
  refine ⟨fun h => ?_, fun h => h ▸ subset_rfl⟩
  by_contra hne
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (m + n)) := by have := S.Lpos; positivity
  have hcc : c ∈ cell (piSide (S := S) m n) c := Metric.mem_closedBall_self (by linarith [piSide_pos (S := S) m n])
  have h1 := (cells_inter (piSide_pos m n) hK (RetainedSmallField.ellT_eq_gridSide S hmn) hc hc' hne hcc (h hcc)).1
  rw [sub_self, norm_zero] at h1
  linarith [piSide_pos (S := S) m n]

/-- **`k_b`**: the cell of the grid which contains the first end of the bond `b`. -/
def kb (m n : ℕ) (b : SequenceIndex.LBond S) : Torus :=
  Classical.choose (cells_cover (piSide_pos (S := S) m n) (S.ef (cm b)))

lemma kb_spec (m n : ℕ) (b : SequenceIndex.LBond S) :
    kb m n b ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) ∧ S.ef (cm b) ∈ cell (piSide (S := S) m n) (kb m n b) :=
  Classical.choose_spec (cells_cover (piSide_pos (S := S) m n) (S.ef (cm b)))

/-- **`σ₀(b)`**: the cells other than `k_b`. -/
lemma paramCubes_eq {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (b : SequenceIndex.LBond S) :
    paramCubes (S := S) m n (cell (piSide (S := S) m n) (kb m n b)) =
      {c | c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) ∧ c ≠ kb m n b} := by
  ext c
  simp only [paramCubes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hs⟩
    exact ⟨hc, fun h => hs (h ▸ subset_rfl)⟩
  · rintro ⟨hc, hne⟩
    exact ⟨hc, fun h => hne ((cell_sub_iff hmn hc (kb_spec m n b).1).1 h)⟩

end WalkFamilies

end CoreLean
