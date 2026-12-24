module

public import CoreLean.RetainedLandauBoxStatement
public import CoreLean.CubeGauge

@[expose] public section

/-! Fine rectangular boxes and their embedding into the auxiliary torus. -/

namespace CoreLean.RetainedGauge

open Lattices

/-- Reduction preserves addition of covering coordinates. -/
theorem reduceCover_add (n : ℕ) (x y : CoverSite) :
    reduceCover n (x + y) = reduceCover n x + reduceCover n y := by
  funext μ
  exact Int.cast_add (x μ) (y μ)

/-- Reduction preserves an oriented positive fine step. -/
theorem reduceCover_unit (n : ℕ) (μ : Fin 4) : reduceCover n (coverUnit μ) = unit n μ := by
  funext ν
  by_cases h : ν = μ
  · subst ν
    simp [reduceCover, coverUnit, unit]
  · simp [reduceCover, coverUnit, unit, h]

/-- Reduction intertwines positive bonds of the cover and of the torus. -/
theorem reduceCover_step (n : ℕ) (x : CoverSite) (μ : Fin 4) :
    reduceCover n (x + coverUnit μ) = reduceCover n x + unit n μ := by
  rw [reduceCover_add, reduceCover_unit]

/-- A box whose sides fit strictly inside the period embeds into the fine lattice. -/
theorem CoverGridBox.reduceCover_injOn (B : CoverGridBox) (width margin n : ℕ)
    (hWidth : ∀ μ, width * B.cells μ + 2 * margin < n) :
    Set.InjOn (reduceCover n) (B.fineSites width margin) := by
  intro x hx y hy hxy
  funext μ
  have he := congrFun hxy μ
  change ((x μ : ℤ) : ZMod n) = (y μ : ZMod n) at he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 he
  have hl := (hx μ).1
  have hu := (hx μ).2
  have hl' := (hy μ).1
  have hu' := (hy μ).2
  have hb : (width : ℤ) * (B.firstCell μ + B.cells μ - 1) + (width / 2 : ℕ) + margin -
      ((width : ℤ) * B.firstCell μ - (width / 2 : ℕ) - margin) ≤ (width * B.cells μ + 2 * margin : ℕ) := by
    have hHalf : 2 * ((width / 2 : ℕ) : ℤ) ≤ width := by omega
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hHalf]
  have hw : ((width * B.cells μ + 2 * margin : ℕ) : ℤ) < n := by exact_mod_cast hWidth μ
  have hAbs : (y μ - x μ).natAbs < (n : ℤ).natAbs := by omega
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hAbs)).symm

/-- First fine site of the enlarged rectangle. -/
def CoverGridBox.firstFine (B : CoverGridBox) (width margin : ℕ) : CoverSite :=
  fun μ => (width : ℤ) * B.firstCell μ - (width / 2 : ℕ) - margin

/-- The number of fine sites on a side of the enlarged rectangle. -/
def CoverGridBox.fineLengths (B : CoverGridBox) (width margin : ℕ) : Fin 4 → ℕ :=
  fun μ => width * B.cells μ + 2 * margin

/-- The rectangle is the non-wrapping product of consecutive sites used by `cube_gauge`. -/
theorem CoverGridBox.fineSites_iff (B : CoverGridBox) {width : ℕ} (hOdd : Odd width)
    (margin : ℕ) (x : CoverSite) :
    x ∈ B.fineSites width margin ↔
      ∃ d : Fin 4 → ℕ, InBox (B.fineLengths width margin) d ∧
        x = B.firstFine width margin + fun μ => (d μ : ℤ) := by
  have hHalf : 2 * ((width / 2 : ℕ) : ℤ) + 1 = width := by
    obtain ⟨r, hr⟩ := hOdd
    omega
  have hTop (μ : Fin 4) :
      (width : ℤ) * (B.firstCell μ + B.cells μ - 1) + (width / 2 : ℕ) + margin =
        B.firstFine width margin μ + B.fineLengths width margin μ - 1 := by
    unfold firstFine fineLengths
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hHalf]
  constructor
  · intro hx
    let d : Fin 4 → ℕ := fun μ => (x μ - B.firstFine width margin μ).toNat
    have hNonneg (μ : Fin 4) : 0 ≤ x μ - B.firstFine width margin μ := sub_nonneg.2 (hx μ).1
    have hd (μ : Fin 4) : (d μ : ℤ) = x μ - B.firstFine width margin μ := Int.toNat_of_nonneg (hNonneg μ)
    refine ⟨d, ?_, funext fun μ => ?_⟩
    · intro μ
      have h := (hx μ).2
      rw [hTop] at h
      have h' : (d μ : ℤ) < B.fineLengths width margin μ := by rw [hd]; omega
      exact_mod_cast h'
    · change x μ = B.firstFine width margin μ + d μ
      rw [hd]
      abel
  · rintro ⟨d, hd, rfl⟩ μ
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    rw [hTop]
    have h : (d μ : ℤ) < B.fineLengths width margin μ := by exact_mod_cast hd μ
    change B.firstFine width margin μ + (d μ : ℤ) ≤ _
    omega

/-- A torus fine site close to a box point has a lift in the enlarged cover box. -/
theorem CoverGridBox.exists_lift_of_near (B : CoverGridBox) (width margin n : ℕ) [NeZero n]
    {x : CoverSite} (hx : x ∈ B.fineSites width 0) (y : Site n)
    (hy : Blocks.dinf y (reduceCover n x) ≤ margin) :
    ∃ z ∈ B.fineSites width margin, reduceCover n z = y := by
  let d : CoverSite := fun μ => (y μ - reduceCover n x μ).valMinAbs
  refine ⟨x + d, ?_, ?_⟩
  · intro μ
    have hd : (d μ).natAbs ≤ margin := (Finset.le_sup (f := fun i : Fin 4 =>
      Blocks.cd (y i - reduceCover n x i)) (Finset.mem_univ μ)).trans hy
    have hx₀ := (hx μ).1
    have hx₁ := (hx μ).2
    change _ ≤ x μ + d μ ∧ x μ + d μ ≤ _
    omega
  · rw [reduceCover_add]
    funext μ
    change reduceCover n x μ + (d μ : ZMod n) = y μ
    rw [show (d μ : ZMod n) = y μ - reduceCover n x μ from ZMod.coe_valMinAbs _]
    abel

/-- A containing auxiliary torus can be chosen large enough for the enlarged box and
for the large-torus hypothesis of the retained Landau theorem. -/
theorem exists_box_auxiliary_period_above (L m₁ k mMin : ℕ) (hL : 3 ≤ L) (B : CoverGridBox)
    (width margin : ℕ) :
    ∃ mT : ℕ, mMin ≤ mT ∧ 1 ≤ mT ∧ m₁ ≤ mT ∧ 10 * L ^ m₁ < L ^ mT ∧
      ∀ μ, B.fineLengths width margin μ < 2 * L ^ (mT + k) := by
  let Q : ℕ := 10 * L ^ m₁ + ∑ μ : Fin 4, B.fineLengths width margin μ
  let mT := max m₁ mMin + 1 + Q
  have hLarge : mT < L ^ mT := Nat.lt_pow_self (by omega : 1 < L)
  refine ⟨mT, by dsimp [mT]; omega, by dsimp [mT]; omega, by dsimp [mT]; omega, ?_, ?_⟩
  · exact lt_of_le_of_lt (by dsimp [mT, Q]; omega) hLarge
  · intro μ
    have hSum : B.fineLengths width margin μ ≤ ∑ ν : Fin 4, B.fineLengths width margin ν :=
      Finset.single_le_sum (f := B.fineLengths width margin) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ μ)
    have hPow : L ^ mT ≤ L ^ (mT + k) := Nat.pow_le_pow_right (by omega : 0 < L) (by omega)
    exact (lt_of_le_of_lt (by dsimp [mT, Q]; omega) (hLarge.trans_le hPow)).trans_le (by omega)

theorem exists_box_auxiliary_period (L m₁ k : ℕ) (hL : 3 ≤ L) (B : CoverGridBox)
    (width margin : ℕ) :
    ∃ mT : ℕ, 1 ≤ mT ∧ m₁ ≤ mT ∧ 10 * L ^ m₁ < L ^ mT ∧
      ∀ μ, B.fineLengths width margin μ < 2 * L ^ (mT + k) := by
  obtain ⟨mT, _, h⟩ := exists_box_auxiliary_period_above L m₁ k 0 hL B width margin
  exact ⟨mT, h⟩

end CoreLean.RetainedGauge
