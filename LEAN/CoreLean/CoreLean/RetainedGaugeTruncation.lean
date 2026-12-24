module

public import CoreLean.SequenceAverages

@[expose] public section

/-! Truncated sequences for the induction in `thm:landau-gauge`. -/

namespace CoreLean.Lattices.SeqDom

/-- Keep the lattices and spacings of the given sequence and delete the
domains above level `m`. The last active layer is then the whole of
`Ω m` on its lattice. -/
def truncate (S : SeqDom) (m : ℕ) : SeqDom := { S with
  Ω j := if j ≤ m then S.Ω j else ∅
  Ω_zero := by simpa using S.Ω_zero
  Ω_succ j := by
    by_cases h : j + 1 ≤ m
    · simpa only [ite_eq_left h, ite_eq_left (show j ≤ m by omega)] using S.Ω_succ j
    · simp [h]
  Ω_top j hj := by simp [S.Ω_top j hj]
  cubes j hj hjk := by
    by_cases hm : j ≤ m
    · simpa only [ite_eq_left hm] using S.cubes j hj hjk
    · exact ⟨∅, Set.empty_subset _, by simp [hm]⟩
  sep j hj hjk hOut hIn := by
    have hm : j + 1 ≤ m := by
      by_contra! hn
      exact Set.not_nonempty_empty (by simpa only [ite_eq_right hn.not_ge] using hIn)
    have hm' : j ≤ m := by omega
    simp only [ite_eq_left hm, ite_eq_left hm'] at hOut hIn ⊢
    exact S.sep j hj hjk hOut hIn
}

@[simp] theorem truncate_Ω_of_le (S : SeqDom) {m j : ℕ} (hj : j ≤ m) :
    (S.truncate m).Ω j = S.Ω j := by
  simp [truncate, hj]

@[simp] theorem truncate_Ω_of_lt (S : SeqDom) {m j : ℕ} (hj : m < j) :
    (S.truncate m).Ω j = ∅ := by
  exact ite_eq_right hj.not_ge

theorem truncate_layer_of_lt (S : SeqDom) {m j : ℕ} (hj : j < m) :
    (S.truncate m).Γ j = S.Γ j := by
  simp only [Γ, truncate_Ω_of_le S hj.le, truncate_Ω_of_le S (show j + 1 ≤ m from hj)]
  rfl

theorem truncate_layer_last (S : SeqDom) (m : ℕ) :
    (S.truncate m).Γ m = S.Ω m ∩ S.TL m := by
  simp only [Γ, truncate_Ω_of_le S le_rfl, truncate_Ω_of_lt S (Nat.lt_succ_self m),
    Set.sdiff_empty]
  rfl

theorem truncate_layer_of_gt (S : SeqDom) {m j : ℕ} (hj : m < j) :
    (S.truncate m).Γ j = ∅ := by
  simp [Γ, hj]

@[simp] theorem truncate_full (S : SeqDom) : S.truncate S.k = S := by
  have hΩ : (fun j => if j ≤ S.k then S.Ω j else ∅) = S.Ω := by
    funext j
    split_ifs with h
    · rfl
    · exact (S.Ω_top j (Nat.lt_of_not_ge h)).symm
  cases S
  unfold truncate
  congr 1

end CoreLean.Lattices.SeqDom
