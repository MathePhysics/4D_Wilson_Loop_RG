module

public import CoreLean.WalkClippedScalarMixed

@[expose] public section

/-! Signed covariant stencils across a retained boundary. -/

namespace CoreLean.WalkLocal

open Lattices SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {T : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A scalar covariant difference at the physical lattice spacing, with the
same sign convention as the unit-spacing stencil. -/
noncomputable def signedDiff (b : Bool) (a : ℂ) (U : Config N (SequenceAverages.N0 T))
    (ν : Fin 4) (w : Fine → Mat) : Fine → Mat :=
  if b then Dfw a U ν w else Dbw a U ν w

private lemma signed_step_near (b : Bool) (ν : Fin 4) (x : Fine) :
    Blocks.dinf (x + sh b ν) x ≤ 1 := by
  cases b
  · have h := SFBounds.dinf_add_unit' T (x - unit (SequenceAverages.N0 T) ν) ν
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    simpa only [sh, Bool.false_eq_true, ite_false, sub_eq_add_neg] using h
  · simpa only [sh, ite_true] using SFBounds.dinf_add_unit' T x ν

omit [NeZero N] in
private lemma signedDiff_vanish_off_near {D : Set Fine} (b : Bool) (a : ℂ)
    (U : Config N (SequenceAverages.N0 T)) (ν : Fin 4) (w : Fine → Mat)
    (hw : ∀ x, x ∉ D → w x = 0) (x : Fine) (hx : x ∉ nearD T D) :
    signedDiff b a U ν w x = 0 := by
  have h₀ : x ∉ D := fun h => hx (mem_nearD_of_mem h)
  have h₁ : x + sh b ν ∉ D := fun h => hx ⟨_, h, by
    rw [Blocks.dinf_comm]; exact signed_step_near b ν x⟩
  cases b
  · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at h₁
    simp [signedDiff, Dbw, hw x h₀, hw _ h₁, Ad]
  · simp only [sh, ite_true] at h₁
    simp [signedDiff, Dfw, hw x h₀, hw _ h₁, Ad]

omit [NeZero N] in
/-- Signed first differences agree on fields supported in the retained domain. -/
theorem signedDiff_frame_eq {D : Set Fine}
    {U V : Config N (SequenceAverages.N0 T)} (b : Bool) (a : ℂ) (ν : Fin 4)
    (hUU : ∀ i x, x ∈ nearD T D → U i x = V i x)
    (w : Fine → Mat) (hw : ∀ x, x ∉ D → w x = 0) :
    signedDiff b a U ν w = signedDiff b a V ν w := by
  funext x
  cases b
  · let z := x - unit (SequenceAverages.N0 T) ν
    by_cases hz : z ∈ nearD T D
    · change a⁻¹ • (Ad (U ν z)⁻¹ (w z) - w x) = a⁻¹ • (Ad (V ν z)⁻¹ (w z) - w x)
      rw [hUU ν z hz]
    · have h₀ : z ∉ D := fun h => hz (mem_nearD_of_mem h)
      have hv : w (x - unit _ ν) = 0 := hw z h₀
      simp [signedDiff, Dbw, hv, Ad]
  · by_cases hx : x ∈ nearD T D
    · change Dfw a U ν w x = Dfw a V ν w x
      rw [Dfw, Dfw, hUU ν x hx]
    · rw [signedDiff_vanish_off_near true a U ν w hw x hx,
        signedDiff_vanish_off_near true a V ν w hw x hx]

omit [NeZero N] in
/-- Agreement on the one-bond neighbourhood suffices for a two-difference
comparison. The transport bounds are needed only at the evaluation site. -/
theorem signedDiff_signedDiff_frame_hs_le_at {D : Set Fine}
    {U V : Config N (SequenceAverages.N0 T)} (b c : Bool) (a : ℂ) (κ ν : Fin 4)
    (hUU : ∀ i x, x ∈ nearD T D → U i x = V i x)
    (w : Fine → Mat) (hw : ∀ x, x ∉ D → w x = 0) (x : Fine)
    (hU : ∀ Z, hs (Ad (U κ x) Z) ≤ 2 * hs Z)
    (hV : x ∉ nearD T D → (V κ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    hs (signedDiff b a U κ (signedDiff c a U ν w) x) ≤
      2 * hs (signedDiff b a V κ (signedDiff c a V ν w) x) := by
  rw [signedDiff_frame_eq c a ν hUU w hw]
  let v := signedDiff c a V ν w
  have hv (z : Fine) (hz : z ∉ nearD T D) : v z = 0 :=
    signedDiff_vanish_off_near c a V ν w hw z hz
  change hs (signedDiff b a U κ v x) ≤ 2 * hs (signedDiff b a V κ v x)
  cases b
  · let z := x - unit (SequenceAverages.N0 T) κ
    change hs (a⁻¹ • (Ad (U κ z)⁻¹ (v z) - v x)) ≤
      2 * hs (a⁻¹ • (Ad (V κ z)⁻¹ (v z) - v x))
    have he : Ad (U κ z)⁻¹ (v z) = Ad (V κ z)⁻¹ (v z) := by
      by_cases hz : z ∈ nearD T D
      · rw [hUU κ z hz]
      · simp [hv z hz, Ad]
    rw [he]
    exact le_mul_of_one_le_left (hs_nonneg _) (by norm_num)
  · change hs (Dfw a U κ v x) ≤ 2 * hs (Dfw a V κ v x)
    by_cases hx : x ∈ nearD T D
    · simp only [Dfw, hUU κ x hx]
      exact le_mul_of_one_le_left (hs_nonneg _) (by norm_num)
    · let z := v (x + unit (SequenceAverages.N0 T) κ)
      change hs (a⁻¹ • (Ad (U κ x) z - v x)) ≤ 2 * hs (a⁻¹ • (Ad (V κ x) z - v x))
      rw [hv x hx, sub_zero, sub_zero, RegularAverages.hs_smul, RegularAverages.hs_smul,
        hs_Ad_unitary (hV hx)]
      exact (mul_le_mul_of_nonneg_left (hU z) (norm_nonneg _)).trans_eq (by ring)

omit [NeZero N] in
/-- Agreement on the one-bond neighbourhood suffices for a two-difference
comparison under uniform transport bounds. -/
theorem signedDiff_signedDiff_frame_hs_le {D : Set Fine}
    {U V : Config N (SequenceAverages.N0 T)} (b c : Bool) (a : ℂ) (κ ν : Fin 4)
    (hUU : ∀ i x, x ∈ nearD T D → U i x = V i x)
    (hU : ∀ i x Z, hs (Ad (U i x) Z) ≤ 2 * hs Z)
    (hV : ∀ i x, x ∉ nearD T D → (V i x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (w : Fine → Mat) (hw : ∀ x, x ∉ D → w x = 0) (x : Fine) :
    hs (signedDiff b a U κ (signedDiff c a U ν w) x) ≤
      2 * hs (signedDiff b a V κ (signedDiff c a V ν w) x) :=
  signedDiff_signedDiff_frame_hs_le_at b c a κ ν hUU w hw x (hU κ x) (hV κ x)

/-- Compare two unit-spacing stencils in a local gauge on a form supported
in the retained domain. -/
theorem signed_second_gauge_hs_le (D : Set Fine) (U V : Config N (SequenceAverages.N0 T))
    (u : Fine → Matˣ) (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V.gauge u μ x)
    (hU : ∀ i x Z, hs (Ad (U i x) Z) ≤ 2 * hs Z)
    (hV : ∀ i x, x ∉ nearD T D → (V.gauge u i x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (b c : Bool) (κ ν : Fin 4) (w : Fine → Mat) (hw : ∀ x ∉ D, w x = 0) (x : Fine) :
    hs (Dd b U κ (Dd c U ν (fun z => Ad (u z) (w z))) x) ≤
      2 * hs (Dd b V κ (Dd c V ν w) x) := by
  let U' := V.gauge u
  let v (z : Fine) := Ad (u z) (w z)
  have hv (z : Fine) (hz : z ∉ D) : v z = 0 := by simp [v, hw z hz, Ad]
  have h := signedDiff_signedDiff_frame_hs_le (T := T) (D := D) (U := U) (V := U')
    b c 1 κ ν hUV hU hV v hv x
  have hb : hs (Dd b U κ (Dd c U ν v) x) ≤ 2 * hs (Dd b U' κ (Dd c U' ν v) x) := by
    cases b <;> cases c <;> exact h
  have hg (s : Bool) (i : Fin 4) (g : Fine → Mat) :
      Dd s U' i (fun z => Ad (u z) (g z)) = fun z => Ad (u z) (Dd s V i g z) := by
    funext z
    exact Dd_gauge_at s U' V u i z rfl rfl g
  change _ ≤ 2 * hs (Dd b U' κ (Dd c U' ν (fun z => Ad (u z) (w z))) x) at hb
  rw [hg c ν w, hg b κ (Dd c V ν w), hs_Ad_unitary (hu x)] at hb
  exact hb

end CoreLean.WalkLocal
