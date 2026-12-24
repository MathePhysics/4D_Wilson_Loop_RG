module

public import CoreLean.AxialReference
public import CoreLean.RelativeAverageHolo

@[expose] public section

/-! Extending a block along one axis preserves the plaquette bound. -/

namespace CoreLean.RelativeAverage

open AxialReference LatticePaths RegularAverages AverageHolo
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "cube[" H "]" => LatticePaths.InBox (fun _ : Fin 4 => -(H : ℤ)) (fun _ => (H : ℤ))
local notation "step[" i "]" => (Pi.single i (1 : ℤ) : Fin 4 → ℤ)

/-- Clamp just the coordinate in the direction of the extra block. -/
private def clip (axis : Fin 4) (H : ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => if i = axis then min (z i) H else z i

private theorem clip_mem_cube {axis : Fin 4} {H : ℕ} {z : Fin 4 → ℤ}
    (hz : ∀ i, -(H : ℤ) ≤ z i) (hSide : ∀ i, i ≠ axis → z i ≤ H) :
    cube[H] (clip axis H z) := by
  intro i
  by_cases hi : i = axis
  · subst i
    simp only [clip, ite_true]
    exact ⟨le_min (hz axis) (by omega), min_le_right _ _⟩
  · simpa only [clip, hi, if_false] using And.intro (hz i) (hSide i hi)

private theorem clip_of_mem_cube {axis : Fin 4} {H : ℕ} {z : Fin 4 → ℤ}
    (hz : cube[H] z) : clip axis H z = z := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [clip, min_eq_left (hz axis).2]
  · simp [clip, hi]

private theorem clip_step (axis : Fin 4) (H : ℕ) (z : Fin 4 → ℤ) (i : Fin 4) :
    clip axis H (z + step[i]) =
      if i = axis ∧ (H : ℤ) ≤ z axis then clip axis H z else clip axis H z + step[i] := by
  by_cases hi : i = axis
  · subst i
    by_cases hH : (H : ℤ) ≤ z axis
    · funext j
      by_cases hj : j = axis
      · subst j
        simp [clip, hH, min_eq_right hH, min_eq_right (by omega : (H : ℤ) ≤ z axis + 1)]
      · simp [clip, hH, hj, Pi.single_apply]
    · funext j
      by_cases hj : j = axis
      · subst j
        simp [clip, hH, min_eq_left (by omega : z axis ≤ H),
          min_eq_left (by omega : z axis + 1 ≤ H)]
      · simp [clip, hH, hj, Pi.single_apply]
  · simp only [if_neg (show ¬(i = axis ∧ (H : ℤ) ≤ z axis) from fun h => hi h.1)]
    funext j
    by_cases hj : j = axis
    · subst j
      simp [clip, Pi.single_apply, Ne.symm hi]
    · simp [clip, hj]

/-- Copy a bond from the original cube if the clipped bond is still
an edge in that cube. The other bonds receive the chosen default. -/
private def upperBlockExtension {A : Type*} (default : A) (F : Fin 4 → Site n → A)
    (y : Site n) (axis : Fin 4) (H : ℕ) (i : Fin 4) (x : Site n) : A := by
  classical
  let z := clip axis H (rep y H x)
  exact if cube[H] z ∧ cube[H] (z + step[i]) then F i (ofs y z) else default

private theorem upperBlockExtension_at {A : Type*} (default : A) (F : Fin 4 → Site n → A)
    (y : Site n) (axis : Fin 4) (H : ℕ) (z : Fin 4 → ℤ) (i : Fin 4)
    (hRep : ∀ j, -(H : ℤ) ≤ z j ∧ z j ≤ n - 1 - H)
    (hz : cube[H] (clip axis H z)) (hz' : cube[H] (clip axis H (z + step[i]))) :
    upperBlockExtension default F y axis H i (ofs y z) =
      if i = axis ∧ (H : ℤ) ≤ z axis then default else F i (ofs y (clip axis H z)) := by
  classical
  have he := clip_step axis H z i
  unfold upperBlockExtension
  rw [rep_ofs y H hRep]
  by_cases hc : i = axis ∧ (H : ℤ) ≤ z axis
  · rw [if_pos hc]
    have hFail : ¬ cube[H] (clip axis H z + step[i]) := by
      intro hh
      have hUpper := (hh axis).2
      obtain ⟨rfl, hH⟩ := hc
      simpa [clip, min_eq_right hH] using hUpper
    exact if_neg (fun h => hFail h.2)
  · rw [if_neg hc] at he ⊢
    exact if_pos ⟨hz, he ▸ hz'⟩
-- The two degenerate-square cases cancel the copied transverse links.
/-- Copy the links on a larger block by clamping the extra coordinate.
The copied background remains in the gauge group, and the copied relative
field obeys the original Lie-algebra constraint and uniform bound. -/
theorem exists_upperBlockExtension (G : GaugeGroup N) (y : Site n) (axis : Fin 4)
    (H : ℕ) (width : ℤ) (hWidth : 0 ≤ width) (hSize : 2 * (H : ℤ) + width < n)
    (U : Config N n) (A : Form1 N n) (hU : LatticeKappa.IsGField G U)
    {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hP : ∀ i j x, PlaqIn (boxR y (fun _ => -(H : ℤ)) (fun _ => H)) i j x →
      hs (((plaq U i j x : GLN) : Mat) - 1) ≤ β)
    (hA : ∀ i z, cube[H] z → cube[H] (z + step[i]) →
      A i (ofs y z) ∈ G.lieC ∧ ‖A i (ofs y z)‖ ≤ η) :
    ∃ U' : Config N n, ∃ A' : Form1 N n,
      LatticeKappa.IsGField G U' ∧
      (∀ i x, A' i x ∈ G.lieC ∧ ‖A' i x‖ ≤ η) ∧
      (∀ i z, cube[H] z → cube[H] (z + step[i]) →
        U' i (ofs y z) = U i (ofs y z) ∧ A' i (ofs y z) = A i (ofs y z)) ∧
      let region := LatticePaths.InBox (fun _ : Fin 4 => -(H : ℤ))
        (fun k => (H : ℤ) + if k = axis then width else 0)
      ∀ i j z, region z → region (z + step[i]) → region (z + step[j]) →
        region (z + step[i] + step[j]) →
        hs (((plaq U' i j (ofs y z) : GLN) : Mat) - 1) ≤ β := by
  classical
  let U' := upperBlockExtension 1 U y axis H
  let A' := upperBlockExtension 0 A y axis H
  refine ⟨U', A', ?_, ?_, ?_, ?_⟩
  · intro i x
    dsimp only [U', upperBlockExtension]
    split_ifs
    · exact hU _ _
    · exact G.carrier.one_mem
  · intro i x
    dsimp only [A', upperBlockExtension]
    split_ifs with h
    · exact hA _ _ h.1 h.2
    · exact ⟨CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie, by simpa only [norm_zero]⟩
  · intro i z hz hz'
    have hRep (j) : -(H : ℤ) ≤ z j ∧ z j ≤ n - 1 - H := by
      have hUpper : z j ≤ (H : ℤ) := (hz j).2
      exact ⟨(hz j).1, by omega⟩
    simp only [U', A', upperBlockExtension, rep_ofs _ _ hRep, clip_of_mem_cube hz, hz, hz', and_self, if_true]
  · intro region i j z hz hi hj hij
    have hClip (v : Fin 4 → ℤ) (hv : region v) : cube[H] (clip axis H v) := by
      apply clip_mem_cube (fun k => (hv k).1)
      intro k hk
      simpa only [region, hk, if_false, add_zero] using (hv k).2
    have hRep (v : Fin 4 → ℤ) (hv : region v) :
        ∀ k, -(H : ℤ) ≤ v k ∧ v k ≤ n - 1 - H := by
      intro k
      refine ⟨(hv k).1, ?_⟩
      have h := (hv k).2
      by_cases hk : k = axis
      · subst k
        change v axis ≤ (H : ℤ) + (if axis = axis then width else 0) at h
        simp only [ite_true] at h
        omega
      · change v k ≤ (H : ℤ) + (if k = axis then width else 0) at h
        simp only [hk, ite_false, add_zero] at h
        omega
    by_cases he : i = j
    · subst j
      simpa only [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hβ
    have hAt (v : Fin 4 → ℤ) (k : Fin 4) (hv : region v) (hvk : region (v + step[k])) :
        U' k (ofs y v) =
          if k = axis ∧ (H : ℤ) ≤ v axis then 1 else U k (ofs y (clip axis H v)) :=
      upperBlockExtension_at 1 U y axis H v k (hRep v hv) (hClip v hv) (hClip _ hvk)
    have hji : region (z + step[j] + step[i]) := by
      rwa [add_right_comm]
    have hup (k l : Fin 4) (hkl : k ≠ l) :
        (k = axis ∧ (H : ℤ) ≤ (z + step[l]) axis) ↔ (k = axis ∧ (H : ℤ) ≤ z axis) := by
      by_cases hk : k = axis
      · subst k
        simp [Pi.single_apply, Ne.symm hkl]
      · simp [hk]
    rw [plaq_eq, ← CoreLean.RegularAverages.ofs1, ← CoreLean.RegularAverages.ofs1, hAt _ _ hz hi, hAt _ _ hi hij,
      hAt _ _ hj hji, hAt _ _ hz hj]
    simp only [hup j i (Ne.symm he), hup i j he]
    by_cases hci : i = axis ∧ (H : ℤ) ≤ z axis
    · have hcj : ¬(j = axis ∧ (H : ℤ) ≤ z axis) := fun hh => he (hci.1.trans hh.1.symm)
      have hStep := clip_step axis H z i
      rw [if_pos hci] at hStep
      simpa only [if_pos hci, if_neg hcj, hStep, one_mul, inv_one, mul_one,
        mul_inv_cancel, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hβ
    by_cases hcj : j = axis ∧ (H : ℤ) ≤ z axis
    · have hStep := clip_step axis H z j
      rw [if_pos hcj] at hStep
      simpa only [if_pos hcj, if_neg hci, hStep, mul_one, inv_one,
        mul_inv_cancel, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hβ
    have eI : clip axis H (z + step[i]) = clip axis H z + step[i] := by
      simpa only [if_neg hci] using clip_step axis H z i
    have eJ : clip axis H (z + step[j]) = clip axis H z + step[j] := by
      simpa only [if_neg hcj] using clip_step axis H z j
    have eIJ : clip axis H (z + step[i] + step[j]) = clip axis H z + step[i] + step[j] := by
      simpa only [if_neg (fun q => hcj ((hup j i (Ne.symm he)).1 q)), eI] using
        clip_step axis H (z + step[i]) j
    simp only [if_neg hci, if_neg hcj, eI, eJ, CoreLean.RegularAverages.ofs1]
    rw [← plaq_eq]
    apply hP
    refine ⟨⟨_, hClip z hz, rfl⟩, ⟨_, hClip _ hi, ?_⟩, ⟨_, hClip _ hj, ?_⟩, ⟨_, hClip _ hij, ?_⟩⟩
    · rw [eI, CoreLean.RegularAverages.ofs1]
    · rw [eJ, CoreLean.RegularAverages.ofs1]
    · rw [eIJ, CoreLean.RegularAverages.ofs1, CoreLean.RegularAverages.ofs1]

end

end CoreLean.RelativeAverage
