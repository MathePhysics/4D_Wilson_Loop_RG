module

public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts

/-!
# The numbers which a component of the second class leaves behind

Core (`BALABAN_CORE.tex`), `def:left-behind`(K0): for a component `X` which the operation treats the number `𝖪_X` is the sum of the differences `e(i, □; 𝔥) - e(i, □; 𝔥_t)` over the pairs `(i, □)` attached to `X`, where the index `𝔥` is trivial at the cubes of `X`.
A number `e(i, □; 𝔥_t)` is that of small fields unless `□^{∼1}` meets `Z_i`, so that `|𝖪_X|` is at most the number `𝖪_n(X)` of `def:relative-factor` for the term before the operation.

* `CoreTerm.attachedNumbers`: the number `𝖪_X`.
* `CoreTerm.constantAt_eq_of_disjoint_Z`: the number of a cube away from `Z_i`.
* `CoreTerm.abs_attachedNumbers_le`: `|𝖪_X| ≤ 𝖪_n(X)`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

namespace CoreTerm

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G) (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ)

open Classical in
/-- **The number `𝖪_X`** (Core, `def:left-behind`(K0)) for a component whose set of sites is `X`: the differences of the numbers of small fields and of the numbers of the term, over the pairs `(i, □)` for which `□^{∼1}` meets `X`. -/
def attachedNumbers (X : Finset (Site C.size)) : ℝ :=
  ∑ j : Fin n, ∑ q : (C.s (j + 1) (t.label.succ_le_k j)).Idx with ¬ Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q})) X,
    (stepNumber c g γr (t.label.succ_le_k j) q univ univ - t.constantAt c g op γr j q)

/-- **The number of a cube away from `Z_i`** is that of small fields (Core, `lem:step-constant-locality`, `eq:numbers-form`). -/
theorem constantAt_eq_of_disjoint_Z (j : Fin n) (q : (C.s (j + 1) (t.label.succ_le_k j)).Idx) (hq : Disjoint ((C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q})) (t.label.Z (j + 1))) :
    t.constantAt c g op γr j q = stepNumber c g γr (t.label.succ_le_k j) q univ univ := by
  classical
  have hΛ : ∀ x ∈ (C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q}), x ∈ t.label.Λ (j + 1) := fun x hx ↦ by
    by_contra h
    exact disjoint_left.1 hq hx (mem_compl.2 h)
  have hΩ : ∀ x ∈ (C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q}), x ∈ t.label.Ω (j + 1) := fun x hx ↦ t.label.Λ_subset_Ω _ (hΛ x hx)
  have hnb : ∀ x ∈ (CubeSystem.HistorySlot.last (t.label.succ_le_k j) q).nbhd 1, x ∈ (C.s (j + 1) (t.label.succ_le_k j)).unionSites (enlarge {q}) := fun x hx ↦ by
    obtain ⟨(m : (C.m (j + 1) (t.label.succ_le_k j)).Idx), hm, hmx⟩ := mem_enlargeIter.1 (mem_unionSites.1 hx)
    have hd := C.m_side_dvd_s (t.label.succ_le_k j)
    have h1 : Near 1 (parent (C.m (j + 1) (t.label.succ_le_k j)) (C.s (j + 1) (t.label.succ_le_k j)) m) (parent (C.m (j + 1) (t.label.succ_le_k j)) (C.s (j + 1) (t.label.succ_le_k j)) ((C.m (j + 1) (t.label.succ_le_k j)).cubeOf x)) := Near.parent hd hmx
    rw [parent_cubeOf hd, show parent (C.m (j + 1) (t.label.succ_le_k j)) (C.s (j + 1) (t.label.succ_le_k j)) m = q from mem_singleton.1 (mem_refine.1 hm)] at h1
    exact mem_unionSites.2 (mem_enlarge.2 ⟨q, mem_singleton_self q, h1⟩)
  have hempty : (t.label.relicsAt (j + 1)).filter (fun r ↦ (C.s (j + 1) (t.label.succ_le_k j)).unionSites {q} ⊆ r.2) = ∅ := filter_eq_empty_iff.2 fun p hp hqp ↦ by
    obtain ⟨hp1, hp2⟩ := Label.mem_relicsAt.1 hp
    have hz : (C.s (j + 1) (t.label.succ_le_k j)).centre q ∈ (C.s (j + 1) (t.label.succ_le_k j)).unionSites {q} := mem_unionSites.2 (by rw [cubeOf_centre]; exact mem_singleton_self q)
    have h1 := disjoint_left.1 (t.label.relic_disjoint_Λ p hp1) (hqp hz)
    rw [hp2] at h1
    exact h1 (hΛ _ (unionSites_mono (subset_enlarge _) hz))
  unfold constantAt
  dsimp only
  rw [hempty, sum_empty, sub_zero]
  change stepNumber c g γr _ q _ (t.label.filledΛ (j + 1)) = _
  unfold stepNumber
  refine congrArg₂ (· - ·) (stepConstantAt_congr c.hG (t.label.succ_le_k j) _ _ _ _ ((t.label.isUnion_Ω _ j.2).of_dvd (C.cells_side_dvd_pi _)) isUnion_univ
    ((t.label.isUnion_filledΛ j.2).of_dvd (C.cells_side_dvd_pi _)) isUnion_univ (fun x hx ↦ iff_of_true (hΩ x (hnb x hx)) (mem_univ x)) fun x hx ↦ iff_of_true (t.label.Λ_subset_filledΛ _ (hΛ x (hnb x hx))) (mem_univ x)) ?_
  refine congrArg (fun m : ℕ ↦ _ * (m : ℝ)) (congrArg card (Finset.ext fun e ↦ ?_))
  rw [mem_filter, mem_filter]
  refine and_congr_left fun he ↦ iff_of_true (Scales.mem_bondsMeeting.2 (.inl (hΩ _ ?_))) (Scales.mem_bondsMeeting.2 (.inl (mem_univ _)))
  exact mem_unionSites.2 (subset_enlarge _ (mem_singleton.2 he))

/-- **`|𝖪_X| ≤ 𝖪_n(X)`** for a small and old component `X` (Core, `def:left-behind`(K0), `def:relative-factor`). A pair attached to `X` whose cube does not meet `Z_i ∩ X` with its neighbours is away from `Z_i`, because `X` is far from the other components. -/
theorem abs_attachedNumbers_le {P : OperationParams} {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X) :
    |t.attachedNumbers c g op γr ((C.pi n t.label.ord_le).unionSites X)| ≤ t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites X) := by
  classical
  unfold attachedNumbers numbersCost
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ (abs_sum_le_sum_abs _ _).trans ?_)
  have hside : (C.s (j + 1) (t.label.succ_le_k j)).side ≤ (C.r n t.label.ord_le).side :=
    Nat.le_of_dvd (C.r n t.label.ord_le).side_pos ((C.s_side_dvd_r _).trans (C.r_side_dvd_r_of_le j.2 t.label.ord_le))
  refine ((sum_filter_ne_zero _).symm.trans_le (sum_le_sum_of_subset_of_nonneg (fun q hq' ↦ ?_) fun _ _ _ ↦ abs_nonneg _)).trans (le_of_eq (sum_congr rfl fun q _ ↦ abs_sub_comm _ _))
  obtain ⟨hq, h0⟩ := mem_filter.1 hq'
  refine mem_filter.2 ⟨mem_univ q, fun hdis ↦ h0 ?_⟩
  obtain ⟨x, hxq, hxX⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
  rw [t.constantAt_eq_of_disjoint_Z c g op γr j q (disjoint_left.2 fun y hyq hyZ ↦ disjoint_left.1 hdis hyq (mem_inter.2 ⟨hyZ, ?_⟩)), sub_self, abs_zero]
  obtain ⟨q₁, h1, h2⟩ := mem_enlarge.1 (mem_unionSites.1 hxq)
  obtain ⟨q₂, h3, h4⟩ := mem_enlarge.1 (mem_unionSites.1 hyq)
  rw [mem_singleton.1 h1] at h2
  rw [mem_singleton.1 h3] at h4
  have h5 := dinf_le_of_near (g := C.s (j + 1) (t.label.succ_le_k j)) (r := 1) (x := (C.s (j + 1) (t.label.succ_le_k j)).centre q) (y := x) (by rw [cubeOf_centre]; exact h2)
  have h6 := dinf_le_of_near (g := C.s (j + 1) (t.label.succ_le_k j)) (r := 1) (x := (C.s (j + 1) (t.label.succ_le_k j)).centre q) (y := y) (by rw [cubeOf_centre]; exact h4)
  have h7 := dinf_triangle x ((C.s (j + 1) (t.label.succ_le_k j)).centre q) y
  rw [dinf_comm x ((C.s (j + 1) (t.label.succ_le_k j)).centre q)] at h7
  have h8 : (2 * 3 + 2) * (C.r n t.label.ord_le).side ≤ (2 * P.width + 2) * (C.r n t.label.ord_le).side := Nat.mul_le_mul_right _ (by have := P.three_le_width; omega)
  exact hX.mem_of_dinf_le hxX (t.label.Z_mono j.2 hyZ) (by omega)

end CoreTerm

end CoreLean.WilsonLoop

end
