module

public import CoreLean.RetainedMinimiserRegularGeometry

@[expose] public section

/-! Passing from an aligned class cube to the smaller minimiser grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge Set
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Nested odd grids have the same boundary alignment when expressed
on the smaller grid. -/
theorem minimiser_grid_alignment {w d : ℕ} (hw : Odd w) (hd : Odd d) (c : ℤ)
    (h : ((w*d : ℕ) : ℤ) ∣ c + (((w*d)/2 : ℕ) : ℤ)) :
    (w : ℤ) ∣ c + ((w/2 : ℕ) : ℤ) := by
  have hW : 2 * (w/2) + 1 = w := by obtain ⟨r,hr⟩ := hw; omega
  have hD : 2 * (d/2) + 1 = d := by obtain ⟨r,hr⟩ := hd; omega
  have hWD : 2 * ((w*d)/2) + 1 = w*d := by obtain ⟨r,hr⟩ := hw.mul hd; omega
  have he : (w*d)/2 = w/2 + w*(d/2) := by
    have hMul := congrArg (w * ·) hD
    nlinarith only [hMul,hW,hWD]
  rw [he] at h
  push_cast at h
  have h' : (w : ℤ) ∣ c + (↑(w / 2) + ↑w * ↑(d / 2)) :=
    (dvd_mul_right (w : ℤ) (d : ℤ)).trans h
  have hz := dvd_sub h' (dvd_mul_right (w : ℤ) ((d/2 : ℕ) : ℤ))
  convert hz using 1
  ring

/-- An aligned integer cube of width a multiple of (w) is precisely
the fine sites of an actual cube of consecutive (w)-grid cells. -/
theorem minimiser_grid_box_of_alignment (w s : ℕ) (c : CoverSite) (hw : Odd w) (hs : 0 < s)
    (hd : w ∣ s) (hc : ∀ i, (w : ℤ) ∣ c i + ((w/2 : ℕ) : ℤ)) :
    ∃ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) ∧
      w * B.cells 0 = s ∧ B.fineSites w 0 = Blocks.Box c s := by
  obtain ⟨d,hd⟩ := hd
  have hd₀ : 0 < d := by
    by_contra! h
    have h' : d = 0 := by omega
    rw [h',mul_zero] at hd
    exact (Nat.ne_of_gt hs) hd
  choose q hq using hc
  let B : CoverGridBox := ⟨q,fun _ => d,fun _ => hd₀⟩
  have hHalf : (2 : ℤ) * (w/2 : ℕ) + 1 = w := by
    obtain ⟨n,hn⟩ := hw
    omega
  have hLo (i : Fin 4) : (w : ℤ) * B.firstCell i - (w/2 : ℕ) = c i := by
    change (w : ℤ) * q i - (w/2 : ℕ) = c i
    linarith only [hq i]
  have hHi (i : Fin 4) :
      (w : ℤ) * (B.firstCell i + B.cells i - 1) + (w/2 : ℕ) = c i + s - 1 := by
    have hs' : (s : ℤ) = w * d := by exact_mod_cast hd
    dsimp only [B] at hLo ⊢
    nlinarith only [hLo i,hHalf,hs']
  refine ⟨B,fun i => rfl,hd.symm,?_⟩
  ext x
  constructor
  · intro hx i
    have h := hx i
    change _ - 0 ≤ x i ∧ x i ≤ _ + 0 at h
    rw [sub_zero,add_zero,hLo,hHi] at h
    omega
  · intro hx i
    change _ - 0 ≤ x i ∧ x i ≤ _ + 0
    rw [sub_zero,add_zero,hLo,hHi]
    have h := hx i
    change c i ≤ x i ∧ x i < c i + s at h
    omega

/-- The same class cube is a cube on the smaller minimiser grid,
since both block sizes are powers of the same odd (L). -/
theorem minimiser_class_grid_box (S : SeqDom) (m₁ j : ℕ) (hm : m₁ ≤ S.mM)
    (c : CoverSite) (s : ℕ)
    (hC : S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s) :
    ∃ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) ∧
      (S.L^m₁ * S.L^j) * B.cells 0 = s ∧
      B.fineSites (S.L^m₁ * S.L^j) 0 = Blocks.Box c s := by
  let w := S.L^m₁ * S.L^j
  let d := S.L^(S.mM-m₁)
  have hw : Odd w := (S.L_odd.pow).mul (S.L_odd.pow)
  have hd : Odd d := S.L_odd.pow
  have hW : S.L^(j+S.mM) = w*d := by
    rw [show j+S.mM = m₁ + j + (S.mM-m₁) by omega,pow_add,pow_add]
  have hs : 0 < s :=
    (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos S.Lpos _)) (pow_pos S.Lpos _)).trans_le hC.2.2.1
  have hsD : w ∣ s := by
    have hh : w ∣ S.L^(j+S.mM) := ⟨d,hW⟩
    exact hh.trans hC.2.1
  refine minimiser_grid_box_of_alignment w s c hw hs hsD fun i => ?_
  have hBig := Int.dvd_of_emod_eq_zero (hC.1 i)
  change ((S.L^(j+S.mM) : ℕ) : ℤ) ∣ c i + (Blocks.half S.L (j+S.mM) : ℕ) at hBig
  have he : Blocks.half S.L (j+S.mM) = S.L^(j+S.mM)/2 := by
    have h := Blocks.two_half_add_one S.L_odd (j+S.mM)
    omega
  rw [he,hW] at hBig
  exact minimiser_grid_alignment hw hd (c i) hBig

end

end CoreLean.RetainedVariational
