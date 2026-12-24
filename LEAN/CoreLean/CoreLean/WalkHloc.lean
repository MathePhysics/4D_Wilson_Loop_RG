/-
The identity `h_□Δ'_𝖺G'_□h_□ = h_□²` of the proof of `thm:walks` (BALABAN_CORE.tex, step "the identity"), on the
fine model: `Δ'_𝖺` of the given sequence and of the local sequence of the cube agree at the sites where the scales
agree (`WalkAgree`), and on the Dirichlet domain of `G'_□` the local `Δ'_𝖺` inverts `G'_□` (`P_T_cinv`).

* `hDG_eq`: the identity at a site, under the support condition on `h`.
-/
module

public import CoreLean.WalkAgree

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds

/-! ### The identity `h_□Δ'_𝖺G'_□h_□ = h_□²` -/

/-- **The identity `h Δ'_𝖺(S₁) G'(S₂) h = h²`** on the fine model: if at every site where `h` does not vanish the
site lies in the Dirichlet domain of `G'(S₂)` and the two operators `Δ'_𝖺` have the same value for every argument,
and the compressed kernel of `S₂` is invertible. -/
theorem hDG_eq {N n : ℕ} [NeZero n] (S1 S2 : Blocks.DomSeq n) (U : Config N n)
    (W1 W2 : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ΩD : Set (Site n))
    (hK : IsUnit (CompressedInverse.ckern (piD ΩD) (DeltaS S2 U W2))) (hW : Site n → ℝ)
    (hsupp : ∀ x, hW x ≠ 0 → x ∈ ΩD ∧ ∀ v, DeltaS S1 U W1 v x = DeltaS S2 U W2 v x)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n) :
    ((hW x : ℝ) : ℂ) • DeltaS S1 U W1 (Gp' S2 U W2 ΩD (fun y => ((hW y : ℝ) : ℂ) • f y)) x =
      ((hW x : ℝ) : ℂ) • (((hW x : ℝ) : ℂ) • f x) := by
  by_cases h0 : hW x = 0
  · simp [h0]
  obtain ⟨hx, hD⟩ := hsupp x h0
  have hP := piD_idem (N := N) ΩD
  have h1 := congrFun (CompressedInverse.P_T_cinv hP hK (fun y => ((hW y : ℝ) : ℂ) • f y)) x
  rw [piD_apply, piD_apply, if_pos hx, if_pos hx] at h1
  rw [hD, Gp', h1]

/-! ### The cubes of the partition of unity are cubes of the walks -/

section Cubes

open WalkBridge PartitionUnity

lemma qT_surj (ℓ : ℝ) (z : Tor ℓ) : ∃ y : Fin 4 → ℝ, qT ℓ y = z :=
  ⟨fun ν => Classical.choose (QuotientAddGroup.mk_surjective (z ν)),
    funext fun ν => Classical.choose_spec (QuotientAddGroup.mk_surjective (z ν))⟩

/-- The chosen grid cell of a walk cube descends to a torus cell with the
same points. -/
lemma walk_gridCell {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    (q : (WalkBridge.toScales S hM hR).Idx) (ε : Fin 4 → Bool) :
    let T := WalkBridge.toScales S hM hR
    let g := gc T q.1 q.2 ε
    let G := qT (ellT S.L S.mT) g
    G ∈ Lat (ellT S.L S.mT) (sM S q.1) ∧
      cell (sM S q.1) G ⊆ Metric.closedBall (qT (ellT S.L S.mT) (cen (T.s q.1) q.2)) (sM S q.1) ∧
      (∀ y, qT (ellT S.L S.mT) y ∈ cell (sM S q.1) G ↔ y ∈ gcube T q.1 g) := by
  dsimp only
  have hs : (WalkBridge.toScales S hM hR).s q.1 = sM S q.1 := rfl
  have hdT : ∀ y g : Fin 4 → ℝ, ‖qT (ellT S.L S.mT) y - qT (ellT S.L S.mT) g‖ =
      dT (WalkBridge.toScales S hM hR).hℓ y g := fun y g => (dT_eq _ y g).symm
  have hmem : ∀ y, qT (ellT S.L S.mT) y ∈ cell (sM S q.1) (qT (ellT S.L S.mT) (gc (WalkBridge.toScales S hM hR) q.1 q.2 ε)) ↔
      y ∈ gcube (WalkBridge.toScales S hM hR) q.1 (gc (WalkBridge.toScales S hM hR) q.1 q.2 ε) := by
    intro y
    rw [mem_cell, hdT, ← hs]
    rfl
  refine ⟨?_, ?_, hmem⟩
  · intro ν
    by_cases he : ε ν = true
    · refine ⟨((q.2 ν).val : ℤ) + 1, ?_⟩
      show ((gc (WalkBridge.toScales S hM hR) q.1 q.2 ε ν : ℝ) : AddCircle (ellT S.L S.mT)) = _
      congr 1
      simp only [gc, cen, corner, he, if_true, hs]
      push_cast; ring
    · refine ⟨((q.2 ν).val : ℤ), ?_⟩
      show ((gc (WalkBridge.toScales S hM hR) q.1 q.2 ε ν : ℝ) : AddCircle (ellT S.L S.mT)) = _
      congr 1
      simp only [gc, cen, corner, he, if_false, hs]
      push_cast; ring
  · intro z hz
    obtain ⟨y, rfl⟩ := qT_surj _ z
    have hy := (hmem y).1 hz
    rw [Metric.mem_closedBall, dist_eq_norm, hdT, ← hs]
    exact dT_cen_of_mem _ hy

/-- **A cube `□ ∈ 𝒟` of the partition of unity is a cube of the walks** (`def:walk-cubes`(i)), with the centre the
image of its corner in the torus. -/
lemma isWalkCube_of_InD {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q) :
    IsWalkCube S q.1 (qT (ellT S.L S.mT) (cen ((WalkBridge.toScales S hM hR).s q.1) q.2)) := by
  obtain ⟨ε, h1, h2, -⟩ := hq
  obtain ⟨hG, hGc, hmem⟩ := walk_gridCell hM hR q ε
  refine ⟨Nat.lt_succ_iff.1 q.1.2, _, hG, hGc, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, rfl⟩ := qT_surj _ z
    exact h1 ((hmem y).1 hz)
  · intro hsub
    apply h2
    intro y hy
    exact hsub ((hmem y).2 hy)

end Cubes

/-! ### The identity for the cubes of the partition of unity -/

section Identity

open WalkBridge PartitionUnity

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' r : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)

/-- The centre of the cube `□` of the index `q` in the torus. -/
def cubeC : Tor (ellT S.L S.mT) := qT (ellT S.L S.mT) (cen ((WalkBridge.toScales S hM hR).s q.1) q.2)

/-- **The local sequence of `□̃ʳ`** for a cube `□ ∈ 𝒟` of the partition of unity. -/
def cubeLoc : LocalSpec S := cubeSpec S e m' r hme heM q.1 (isWalkCube_of_InD hM hR hq).hj (cubeC hM hR (q := q))

/-- The fine model of the local sequence. -/
abbrev cubeDS : Blocks.DomSeq (SequenceAverages.N0 S) := (cubeLoc hM hR hme heM (r := r) hq).toSeqDom.toDomSeq

/-- The transports of the averages of the local sequence. -/
abbrev cubeW {N : ℕ} (U : Config N (SequenceAverages.N0 S)) :
    Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  Wf (cubeLoc hM hR hme heM (r := r) hq).toSeqDom U

/-- **The Dirichlet domain of `G'_□`**: the sites within the distance `ρ₀` of the centre of `□`. -/
def cubeDir : Set (Site (SequenceAverages.N0 S)) :=
  {x | dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0}

/-- A site where `h_□` does not vanish lies within the distance `(2/3)Ma_j` of the centre of `□`. -/
lemma dist_lt_of_hW_ne {x : Site (SequenceAverages.N0 S)} (h0 : hW S hM hR q x ≠ 0) :
    dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 := by
  by_contra hcon
  push_neg at hcon
  apply h0
  apply hW_support
  have e : dT (WalkBridge.toScales S hM hR).hℓ (lift S x) (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) =
      dist (S.ef x) (cubeC hM hR (q := q)) := by
    rw [dT_eq, dist_eq_norm]; rfl
  rw [e]
  exact hcon

/-- **The identity `h_□Δ'_𝖺G'_□h_□ = h_□²`** at every site, for every form, for a cube `□ ∈ 𝒟` of the partition of
unity, with `G'_□` the operator `G'` of the local sequence of `□̃ʳ` (`r ≤ 4`) with the Dirichlet domain `cubeDir`, at
a configuration where the compressed kernel of the local sequence is invertible. -/
theorem hloc_cube (hr : r ≤ 4) {N : ℕ} (U : Config N (SequenceAverages.N0 S))
    (hK : IsUnit (CompressedInverse.ckern (piD (cubeDir hM hR hme heM (r := r) hq))
      (DeltaS (cubeDS hM hR hme heM (r := r) hq) U (cubeW hM hR hme heM (r := r) hq U))))
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)) :
    ((hW S hM hR q x : ℝ) : ℂ) • DeltaS S.toDomSeq U (Wf S U)
        (Gp' (cubeDS hM hR hme heM (r := r) hq) U (cubeW hM hR hme heM (r := r) hq U)
          (cubeDir hM hR hme heM (r := r) hq) (fun y => ((hW S hM hR q y : ℝ) : ℂ) • f y)) x =
      ((hW S hM hR q x : ℝ) : ℂ) • (((hW S hM hR q x : ℝ) : ℂ) • f x) := by
  refine hDG_eq S.toDomSeq _ U (Wf S U) _ _ hK (hW S hM hR q) (fun x h0 => ?_) f x
  have hx := dist_lt_of_hW_ne hM hR h0
  have hpos := sM_pos (S := S) q.1
  have hrr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨?_, fun v => ?_⟩
  · change dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := r) hq).ρ 0
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤
      (5 + r : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i
    have hsum : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    nlinarith
  · have hsc : (cubeDS hM hR hme heM (r := r) hq).sc x = S.toDomSeq.sc x :=
      sc_local_eq (cubeLoc hM hR hme heM (r := r) hq) fun n =>
        agree hR hme heM hr (isWalkCube_of_InD hM hR hq) x (hx.le.trans (by nlinarith)) n
    exact (DeltaS_local_eq (cubeLoc hM hR hme heM (r := r) hq) U v hsc).symm

end Identity

end WalkLocal
end CoreLean

end
