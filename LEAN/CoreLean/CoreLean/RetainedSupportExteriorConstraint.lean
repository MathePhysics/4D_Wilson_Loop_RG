import CoreLean.RetainedSupportExteriorMove
import CoreLean.RetainedBackgroundConstraint

/-! The principal constraint of the two parts of a supported move. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "TorS" => Tor (ellT S.L S.mT)
local notation "Rows" => LBond S → Mat

/-- A constraint row of a wide domain reads only layer data retained in that domain. -/
theorem retained_support_constraint_reads_inside (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (c b : LBond S) (hc : c ∈ retainedLayerBonds S Ω)
    (hRead : criticalRegularConstraintUses S c b) : b ∈ retainedLayerBonds S Ω := by
  rcases hRead with rfl | ⟨n, hcs, hbs, hBoxes⟩
  · exact hc
  by_cases hn : 0 < n
  · exact retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) b (hbs.symm ▸ hn)
  have hz : n = 0 := Nat.eq_zero_of_not_pos hn
  have hOne : c.scale = 1 := hcs.trans (by rw [hz])
  have hEnds : c.val.2.1 ∈ S.Ω c.scale ∨ S.bend c.scale c.val.2.1 c.val.2.2 ∈ S.Ω c.scale := by
    rw [bend_eq_step]
    exact c.property.2.2.1
  have ⟨hReadStart, hReadEnd⟩ := critical_regular_constraint_use_distance S c b (Or.inr ⟨n, hcs, hbs, hBoxes⟩)
  have hStep := S.dist_bend c.scale c.val.2.1 c.val.2.2
  rw [hOne] at hReadStart hReadEnd hStep hEnds
  rcases hΩ with rfl | hWide
  · exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  have ha : 0 < sp S.L S.k 1 := Lattices.sp_pos S.Lpos _
  have hNear (x : TorS) (hx : dist x c.val.2.1 ≤ 2 * sp S.L S.k 1) : x ∈ Ω := by
    apply hWide
    rcases hEnds with h | h
    · exact ⟨_, h, hx.trans (by linarith)⟩
    · refine ⟨_, h, (dist_triangle _ c.val.2.1 _).trans ?_⟩
      linarith only [hx, hStep, ha]
  exact ⟨hNear _ hReadStart, hNear _ hReadEnd⟩

/-- The constraint for the full data relative to the exterior-moved data
is the constraint for the inner move relative to the original data. -/
theorem retained_support_exterior_constraint_inner (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V₀ : LBond S → Matˣ) (B : Rows)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S Ω) :
    let BExt := retainedSupportExteriorData W Ω B
    principalConstraintField S (retainedBackgroundMovedData V₀ B) (retainedBackgroundMovedData V₀ BExt) c =
      retainedBackgroundConstraint V₀ (B - BExt) c := by
  classical
  intro BExt
  apply retained_principal_constraint_local _ _ _ _ c
  · intro b hb
    have he : b ∉ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω :=
      fun h => h.2 (retained_support_constraint_reads_inside Ω hΩ hRM c b hc hb)
    simp [retainedBackgroundMovedData, BExt, retainedSupportExteriorData, he]
  · intro b hb
    have he : b ∉ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω :=
      fun h => h.2 (retained_support_constraint_reads_inside Ω hΩ hRM c b hc hb)
    simp [retainedBackgroundMovedData, BExt, retainedSupportExteriorData, he]

/-- At exterior rows, the prescribed move is already part of the base
data, so its principal constraint relative to that base vanishes. -/
theorem retained_support_exterior_constraint_zero [NeZero N] (W : Set Fine) (Ω : Set TorS) (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (V₀ : LBond S → Matˣ) (B : Rows)
    (c : LBond S) (hc : c ∈ retainedLayerBonds S (S.ef '' W) \ retainedLayerBonds S Ω) :
    let BExt := retainedSupportExteriorData W Ω B
    principalConstraintField S (retainedBackgroundMovedData V₀ B) (retainedBackgroundMovedData V₀ BExt) c = 0 := by
  classical
  intro BExt
  have hScale : c.scale = 0 := by
    by_contra! h
    exact hc.2 (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero h))
  have hData : retainedBackgroundMovedData V₀ BExt c = retainedBackgroundMovedData V₀ B c := by
    simp only [BExt, retainedSupportExteriorData, ite_eq_left hc, retainedBackgroundMovedData]
  have hLog : Logarithm.principalLog (1 : Mat) = 0 := by
    rw [Logarithm.principalLog_eq_LogM (by simp : ‖(1 : Mat) - 1‖ < 1), LogM_one]
  unfold principalConstraintField constraintQuotientWithFactor
  simp [hScale, principalConstraintFactor, hData, hLog]

end

end CoreLean.RetainedVariational
