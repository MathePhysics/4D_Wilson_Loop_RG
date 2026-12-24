module

public import CoreLean.RetainedAdmissibleIdentity

@[expose] public section

/-! The regularity and axial equations are inherited by each truncated sequence. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorAveragesTruncation

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  LatticePaths SFBounds

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

theorem trunc_subset (S : SeqDom) (m j : ℕ) :
    (S.truncate m).Ω j ⊆ S.Ω j := by
  by_cases h : j ≤ m
  · rw [truncate_Ω_of_le S h]
    exact Set.Subset.rfl
  · rw [truncate_Ω_of_lt S (Nat.lt_of_not_ge h)]
    exact Set.empty_subset _

/-- Truncation keeps the fine field's regularity and current bounds. -/
theorem regularField_truncate {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U : Cfg[S]) {α : ℝ} (hU : RegularField S hG U α) (m : ℕ) :
    RegularField (S.truncate m) hG U α := by
  refine ⟨hU.1, fun j hj => ⟨?_, ?_⟩⟩
  · intro μ ν x hμν hx
    have hs := trunc_subset S m j
    exact (hU.2 j hj).1 μ ν x hμν ⟨hs hx.1, hs hx.2.1, hs hx.2.2.1, hs hx.2.2.2⟩
  · intro μ x hx hx'
    exact (hU.2 j hj).2 μ x (trunc_subset S m j hx) (trunc_subset S m j hx')

private theorem finer_cell_subset (S : SeqDom) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k)
    {x y : Tor (ellT S.L S.mT)} (hx : x ∈ S.TL i) (hy : y ∈ S.TL j)
    (hxy : x ∈ Δ S.L S.k S.mT j y) :
    Δ S.L S.k S.mT i x ⊆ Δ S.L S.k S.mT j y := by
  induction j using Nat.strong_induction_on generalizing y with
  | _ j ih =>
    by_cases h : i = j
    · subst i
      have hFine := T_zero_of_mem S hx
      obtain ⟨_, _, hUniq⟩ := S.unique_cell hj hFine
      have hSelf : x ∈ Δ S.L S.k S.mT j x := by
        rw [Δ, mem_cell, sub_self, norm_zero]
        exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)
      have he := (hUniq x ⟨hx, hSelf⟩).trans (hUniq y ⟨hy, hxy⟩).symm
      rw [he]
    · have hj₀ : 1 ≤ j := by omega
      have e := Δ_eq_iUnion S.L_odd hj₀ hj hy
      have hxy' := hxy
      rw [e] at hxy'
      obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 hxy'
      have hZt : z ∈ S.TL (j - 1) := hz.2
      refine (ih (j - 1) (by omega) (by omega) (by omega) hZt hxz).trans ?_
      rw [e]
      intro w hw
      exact Set.mem_iUnion₂.2 ⟨z, hz, hw⟩

/-- The axial gauge equations persist under truncation at every scale,
including the enlarged terminal determining layer. -/
theorem axialGauge_truncate (S : SeqDom) (t : TransportRule) (U₀ U : Cfg[S])
    (hAx : InAxialGauge S t U₀ U) (m : ℕ) :
    InAxialGauge (S.truncate m) t U₀ U := by
  intro y j hj z hCell p
  let i := y.val.1
  let w := y.val.2
  have hi : i ≤ S.k := y.property.1
  have hΩ : w ∈ (S.truncate m).Ω i := y.property.2.1.1
  have hiₘ : i ≤ m := by
    by_contra! h
    rw [truncate_Ω_of_lt S h] at hΩ
    exact hΩ
  have hj' : j < i := hj
  have hFine : levelPoint S (j + 1) z ∈ S.TL 0 :=
    T_zero_of_mem S (levelPoint_mem_lattice S (by omega) z)
  change levelPoint S (j + 1) z ∈ S.Δy (i, w) at hCell
  by_cases him : i < m
  · have hLayer : w ∈ S.Γ i := by
      rw [← truncate_layer_of_lt S him]
      exact y.property.2
    exact hAx ⟨(i, w), ⟨hi, hLayer⟩⟩ j hj' z hCell p
  · have heq : i = m := by omega
    have hWt : w ∈ S.TL i := y.property.2.1.2
    have hWfine := T_zero_of_mem S hWt
    obtain ⟨⟨l, v⟩, ⟨hv, hWcell⟩, _⟩ := S.blocks_partition_fine hWfine
    have hWΩ : w ∈ S.Ω i := trunc_subset S m i hΩ
    have hw' : w ∈ (S.Ω l \ S.Ω (l + 1)) ∩ S.TL 0 := by
      rw [S.layer_fine hv.1]
      exact Set.mem_iUnion₂.2 ⟨v, hv.2, hWcell⟩
    have hiₗ : i ≤ l := by
      by_contra! h
      exact hw'.1.2 (S.Ω_anti (Nat.succ_le_of_lt h) hWΩ)
    have hSub := finer_cell_subset S hiₗ hv.1 hWt hv.2.1.2 (S.mem_Δy.1 hWcell).1
    have hZ : levelPoint S (j + 1) z ∈ S.Δy (l, v) :=
      S.mem_Δy.2 ⟨hSub (S.mem_Δy.1 hCell).1, hFine⟩
    exact hAx ⟨(l, v), hv⟩ j (hj'.trans_le hiₗ) z hZ p

end CoreLean.RetainedInteriorAveragesTruncation
