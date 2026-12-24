module

public import CoreLean.RetainedMinimiserRegularStatement
public import CoreLean.RetainedLandauBoxGeometry
public import CoreLean.RetainedMinimalOrbitCover

@[expose] public section

/-! Covering-box geometry in the proof of minimiser regularity. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge Set
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "RealCover" => Fin 4 → ℝ

def coverLower (B : CoverGridBox) (w : ℕ) (i : Fin 4) : ℝ :=
  (w : ℝ) * (B.firstCell i : ℝ) - (w : ℝ) / 2

theorem minimiser_cover_mem_iff (a : ℝ) (ha : 0 < a) (B : CoverGridBox) (w m : ℕ) (x : RealCover) :
    x ∈ minimalOrbitCoverBox a B w m ↔ ∀ i,
      coverLower B w i - m ≤ x i / a ∧
        x i / a ≤ coverLower B w i + (w : ℝ) * B.cells i + m := by
  have he (i : Fin 4) : (w : ℝ) * ((B.firstCell i : ℝ) + B.cells i - 1) + (w : ℝ) / 2 + m =
      coverLower B w i + (w : ℝ) * B.cells i + m := by unfold coverLower; ring
  constructor
  · intro hx i
    have h := hx i
    rw [he] at h
    exact ⟨(le_div_iff₀ ha).2 (by simpa only [mul_comm,coverLower] using h.1),
      (div_le_iff₀ ha).2 (by simpa only [mul_comm] using h.2)⟩
  · intro hx i
    change a * (coverLower B w i - m) ≤ x i ∧
      x i ≤ a * ((w : ℝ) * ((B.firstCell i : ℝ) + B.cells i - 1) + (w : ℝ) / 2 + m)
    rw [he]
    exact ⟨by simpa only [mul_comm] using (le_div_iff₀ ha).1 (hx i).1,
      by simpa only [mul_comm] using (div_le_iff₀ ha).1 (hx i).2⟩

theorem odd_half_cast {w : ℕ} (hw : Odd w) :
    (w : ℝ) / 2 = ((w / 2 : ℕ) : ℝ) + 1 / 2 := by
  obtain ⟨n, hn⟩ := hw
  have h : 2 * (w / 2) + 1 = w := by omega
  exact (show (w : ℝ) / 2 = ((w / 2 : ℕ) : ℝ) + 1 / 2 by
    have he : 2 * ((w / 2 : ℕ) : ℝ) + 1 = (w : ℝ) := by exact_mod_cast h
    linarith only [he])

private def coverIntLower (B : CoverGridBox) (w m : ℕ) (i : Fin 4) : ℤ :=
  (w : ℤ) * B.firstCell i - (w/2 : ℕ) - m

private def coverIntUpper (B : CoverGridBox) (w m : ℕ) (i : Fin 4) : ℤ :=
  (w : ℤ) * (B.firstCell i + B.cells i - 1) + (w/2 : ℕ) + m

private theorem coverIntLower_cast (B : CoverGridBox) {w : ℕ} (hw : Odd w) (m : ℕ) (i : Fin 4) :
    (coverIntLower B w m i : ℝ) = coverLower B w i - m + 1/2 := by
  unfold coverIntLower coverLower
  push_cast only [Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  linarith only [odd_half_cast hw]

private theorem coverIntUpper_cast (B : CoverGridBox) {w : ℕ} (hw : Odd w) (m : ℕ) (i : Fin 4) :
    (coverIntUpper B w m i : ℝ) = coverLower B w i + (w : ℝ) * B.cells i + m - 1/2 := by
  unfold coverIntUpper coverLower
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  nlinarith only [odd_half_cast hw]

/-- For the odd physical grid, the integral points of the physical
box are exactly the covering fine sites. -/
theorem minimiser_coverBox_iff_fineSites (S : SeqDom) (B : CoverGridBox) (w m : ℕ)
    (hw : Odd w) (x : CoverSite) :
    (fun μ => a0 S * (x μ : ℝ)) ∈ minimalOrbitCoverBox (a0 S) B w m ↔ x ∈ B.fineSites w m := by
  rw [minimiser_cover_mem_iff _ (a0_pos S)]
  have he (i : Fin 4) : a0 S * (x i : ℝ) / a0 S = x i :=
    mul_div_cancel_left₀ _ (a0_pos S).ne'
  simp only [he]
  constructor
  · intro hx i
    have h := hx i
    have hLo := coverIntLower_cast B hw m i
    have hHi := coverIntUpper_cast B hw m i
    change coverIntLower B w m i ≤ x i ∧ x i ≤ coverIntUpper B w m i
    constructor
    · by_contra hn
      have hbad : x i + 1 ≤ coverIntLower B w m i := by omega
      have hbad' : (x i : ℝ) + 1 ≤ (coverIntLower B w m i : ℝ) := by exact_mod_cast hbad
      linarith only [hLo,hbad',h.1]
    · by_contra hn
      have hbad : coverIntUpper B w m i + 1 ≤ x i := by omega
      have hbad' : (coverIntUpper B w m i : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast hbad
      linarith only [hHi,hbad',h.2]
  · intro hx i
    have h : coverIntLower B w m i ≤ x i ∧ x i ≤ coverIntUpper B w m i := hx i
    have hLo : (coverIntLower B w m i : ℝ) ≤ x i := by exact_mod_cast h.1
    have hHi : (x i : ℝ) ≤ coverIntUpper B w m i := by exact_mod_cast h.2
    rw [coverIntLower_cast B hw m i] at hLo
    rw [coverIntUpper_cast B hw m i] at hHi
    exact ⟨by linarith only [hLo],by linarith only [hHi]⟩

/-- A real point of the enlarged cube is within its margin plus one
fine spacing of an integral point of the cube. -/
theorem minimiser_coverBox_near_site (S : SeqDom) (B : CoverGridBox) (w m : ℕ)
    (hw : Odd w) (x : RealCover) (hx : x ∈ minimalOrbitCoverBox (a0 S) B w m) :
    ∃ y ∈ B.fineSites w 0, ∀ i, |x i - a0 S * (y i : ℝ)| ≤ a0 S * ((m : ℝ) + 1) := by
  let lo (i : Fin 4) : ℤ := coverIntLower B w 0 i
  let hi (i : Fin 4) : ℤ := coverIntUpper B w 0 i
  let z (i : Fin 4) := x i / a0 S
  let y (i : Fin 4) : ℤ := max (lo i) (min (hi i) ⌊z i⌋)
  have hw₀ : 0 < w := by obtain ⟨r,hr⟩ := hw; omega
  have hLo (i : Fin 4) : (lo i : ℝ) = coverLower B w i + 1/2 := by
    simpa only [lo,Nat.cast_zero,sub_zero] using coverIntLower_cast B hw 0 i
  have hHi (i : Fin 4) : (hi i : ℝ) = coverLower B w i + (w : ℝ) * B.cells i - 1/2 := by
    simpa only [hi,Nat.cast_zero,add_zero] using coverIntUpper_cast B hw 0 i
  have hLoHi (i : Fin 4) : lo i ≤ hi i := by
    have h : (1 : ℝ) ≤ (w : ℝ) * B.cells i := by
      exact_mod_cast Nat.mul_pos hw₀ (B.cells_pos i)
    have h' : (lo i : ℝ) ≤ (hi i : ℝ) := by linarith only [hLo i,hHi i,h]
    exact_mod_cast h'
  have hy : y ∈ B.fineSites w 0 := by
    intro i
    change lo i ≤ y i ∧ y i ≤ hi i
    exact ⟨le_max_left _ _,max_le (hLoHi i) (min_le_left _ _)⟩
  refine ⟨y,hy,fun i => ?_⟩
  have h := (minimiser_cover_mem_iff (a0 S) (a0_pos S) B w m x).1 hx i
  have hLo' := hLo i
  have hHi' := hHi i

  have hFloorLo := Int.floor_le (z i)
  have hFloorHi := Int.lt_floor_add_one (z i)
  have hDiff : |z i - (y i : ℝ)| ≤ (m : ℝ) + 1 := by
    rw [abs_le]
    simp only [y,Int.cast_max,Int.cast_min]
    constructor
    · have hMax : max (lo i : ℝ) (min (hi i : ℝ) (⌊z i⌋ : ℝ)) ≤ z i + m + 1 :=
        max_le (by dsimp only [z]; linarith only [h.1,hLo']) ((min_le_right _ _).trans (by linarith))
      linarith only [hMax]
    · have hMin : z i - m - 1 ≤ min (hi i : ℝ) (⌊z i⌋ : ℝ) :=
        le_min (by dsimp only [z]; linarith only [h.2,hHi']) (by linarith)
      have hh := hMin.trans (le_max_right (lo i : ℝ) (min (hi i : ℝ) (⌊z i⌋ : ℝ)))
      linarith only [hh]
  have hXi : a0 S * z i = x i := by
    dsimp only [z]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (a0_pos S).ne']
  rw [← hXi,← mul_sub,abs_mul,abs_of_nonneg (a0_pos S).le]
  exact mul_le_mul_of_nonneg_left hDiff (a0_pos S).le

/-- Diameter of a cube when its two points have different margins. -/
theorem minimiser_coverBox_diameter (S : SeqDom) (B : CoverGridBox) (w m n : ℕ)
    (hCube : ∀ i, B.cells i = B.cells 0) (x y : RealCover)
    (hx : x ∈ minimalOrbitCoverBox (a0 S) B w m)
    (hy : y ∈ minimalOrbitCoverBox (a0 S) B w n) :
    ∀ i, |x i - y i| ≤ a0 S * ((w : ℝ) * B.cells 0 + m + n) := by
  intro i
  have hX := (minimiser_cover_mem_iff _ (a0_pos S) B w m x).1 hx i
  have hY := (minimiser_cover_mem_iff _ (a0_pos S) B w n y).1 hy i
  rw [hCube i] at hX hY
  have hD : |x i / a0 S - y i / a0 S| ≤ (w : ℝ) * B.cells 0 + m + n := by
    rw [abs_le]
    exact ⟨by linarith only [hX.1,hY.2],by linarith only [hX.2,hY.1]⟩
  have ha := a0_pos S
  have hx₀ : a0 S * (x i / a0 S) = x i := by field_simp
  have hy₀ : a0 S * (y i / a0 S) = y i := by field_simp
  calc
    |x i - y i| = |a0 S * (x i / a0 S - y i / a0 S)| := by rw [mul_sub,hx₀,hy₀]
    _ = a0 S * |x i / a0 S - y i / a0 S| := by rw [abs_mul,abs_of_nonneg ha.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD ha.le

/-- The covering projection does not increase the coordinate bound on
the sup metric. -/
theorem minimiser_coverProjection_dist_le (S : SeqDom) (x y : RealCover) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, |x i - y i| ≤ r) :
    dist (minimalOrbitCoverProjection S x) (minimalOrbitCoverProjection S y) ≤ r := by
  refine (dist_pi_le_iff hr).2 fun i => ?_
  change dist (x i : AddCircle (ellT S.L S.mT)) (y i : AddCircle (ellT S.L S.mT)) ≤ r
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans ((Real.norm_eq_abs _).trans_le (h i))

/-- Enclose the original cube and one point of its enlarged box in a
cube on the requested grid. The new side is at most two grid cells
larger than the original side plus its margin. -/
theorem minimiser_coverBox_enlarge (S : SeqDom) (B : CoverGridBox) (w m w' : ℕ)
    (hw' : 0 < w') (hCube : ∀ i, B.cells i = B.cells 0)
    (z : RealCover) (hz : z ∈ minimalOrbitCoverBox (a0 S) B w m) :
    ∃ B' : CoverGridBox, (∀ i, B'.cells i = B'.cells 0) ∧
      minimalOrbitCoverBox (a0 S) B w 0 ⊆ minimalOrbitCoverBox (a0 S) B' w' 0 ∧
      z ∈ minimalOrbitCoverBox (a0 S) B' w' 0 ∧
      w * B.cells 0 ≤ w' * B'.cells 0 ∧
      w' * B'.cells 0 ≤ w * B.cells 0 + m + 2 * w' := by
  let s := w * B.cells 0
  let d := (s + m) / w'
  let z' (i : Fin 4) := z i / a0 S
  let l (i : Fin 4) := min (coverLower B w i) (z' i)
  let r (i : Fin 4) := max (coverLower B w i + s) (z' i)
  let q (i : Fin 4) : ℤ := ⌊(l i + (w' : ℝ) / 2) / w'⌋
  let B' : CoverGridBox := ⟨q,fun _ => d + 2,fun _ => Nat.succ_pos (d+1)⟩
  have hwR : (0 : ℝ) < w' := by exact_mod_cast hw'
  have hd₀ : (s + m) < w' * (d + 1) := by
    have hAdd := Nat.mod_add_div (s+m) w'
    have hMod := Nat.mod_lt (s+m) hw'
    change s + m < w' * ((s+m)/w'+1)
    rw [Nat.mul_add,mul_one]
    omega
  have hd₁ : w' * d ≤ s + m := by
    simpa only [d,Nat.mul_comm] using Nat.div_mul_le_self (s+m) w'
  have hd : s + m + w' ≤ w' * (d + 2) := by
    rw [show w' * (d + 2) = w' * (d + 1) + w' by ring]
    exact Nat.add_le_add_right hd₀.le _
  have hq (i : Fin 4) :
      coverLower B' w' i ≤ l i ∧ l i ≤ coverLower B' w' i + w' := by
    have hL := (le_div_iff₀ hwR).1 (Int.floor_le ((l i + (w' : ℝ) / 2) / w'))
    have hU := (div_lt_iff₀ hwR).1 (Int.lt_floor_add_one ((l i + (w' : ℝ) / 2) / w'))
    dsimp only [coverLower,B']
    change (w' : ℝ) * (q i : ℝ) - (w' : ℝ) / 2 ≤ l i ∧ _
    constructor <;> dsimp only [q] <;> nlinarith only [hL,hU]
  have hSpan (i : Fin 4) : r i ≤ l i + (s : ℝ) + m := by
    have h := (minimiser_cover_mem_iff _ (a0_pos S) B w m z).1 hz i
    rw [hCube i] at h
    have hs : (s : ℝ) = (w : ℝ) * B.cells 0 := by norm_num [s]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hs₀ : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have h₀ : coverLower B w i - m ≤ z' i := h.1
    have h₁ : z' i ≤ coverLower B w i + (s : ℝ) + m := by rw [hs]; exact h.2
    have hA : r i - (s : ℝ) - m ≤ coverLower B w i := by
      dsimp only [r]
      have h : max (coverLower B w i + s) (z' i) ≤ coverLower B w i + (s : ℝ) + m :=
        max_le (le_add_of_nonneg_right hm) h₁
      linarith only [h]
    have hB : r i - (s : ℝ) - m ≤ z' i := by
      have h : r i ≤ z' i + (s : ℝ) + m :=
        max_le (by linarith only [h₀]) (by linarith only [hs₀,hm])
      linarith only [h]
    have h := le_min hA hB
    change r i - (s : ℝ) - m ≤ l i at h
    linarith only [h]
  have hUpper (i : Fin 4) : r i ≤ coverLower B' w' i + (w' : ℝ) * B'.cells i := by
    have hdCast : (s : ℝ) + m + w' ≤ (w' : ℝ) * B'.cells i := by
      change (s : ℝ) + m + w' ≤ (w' : ℝ) * (↑(d+2 : ℕ) : ℝ)
      exact_mod_cast hd
    linarith only [hSpan i,(hq i).2,hdCast]
  have hLower (i : Fin 4) : coverLower B' w' i ≤ l i := (hq i).1
  refine ⟨B',fun i => rfl,?_,?_,?_,?_⟩
  · intro x hx
    have hX := (minimiser_cover_mem_iff _ (a0_pos S) B w 0 x).1 hx
    apply (minimiser_cover_mem_iff _ (a0_pos S) B' w' 0 x).2
    intro i
    have h := hX i
    rw [hCube i] at h
    have hLo : l i ≤ x i / a0 S := (min_le_left _ _).trans (by simpa only [Nat.cast_zero,sub_zero] using h.1)
    have hHi : x i / a0 S ≤ r i := by
      apply le_max_of_le_left
      simpa only [s,Nat.cast_mul,Nat.cast_zero,add_zero] using h.2
    simpa only [Nat.cast_zero,sub_zero,add_zero] using
      And.intro ((hLower i).trans hLo) (hHi.trans (hUpper i))
  · apply (minimiser_cover_mem_iff _ (a0_pos S) B' w' 0 z).2
    intro i
    have hLo := (hLower i).trans (min_le_right (coverLower B w i) (z' i))
    have hHi := (le_max_right (coverLower B w i + (s : ℝ)) (z' i)).trans (hUpper i)
    simpa only [Nat.cast_zero,sub_zero,add_zero,z'] using And.intro hLo hHi
  · change s ≤ w' * (d+2)
    omega
  · change w' * (d+2) ≤ s+m+2*w'
    rw [Nat.mul_add,mul_comm w' 2]
    omega

end

end CoreLean.RetainedVariational
