/-
The locality of the operator `A_s = Δ(𝐔) + DD^* + Q^*𝖺Q` in the form (BALABAN_CORE.tex, the proof of `thm:walks` for
`G`: "the value `(K(h_□)v)(x)` vanishes unless `x` lies within the distance `2La_j` of the support of `h_□`"), on the fine
model: `(A_sw)_κ(x) = 0` if `w` vanishes at the sites within the `ℓ^∞`-distance `2` of `x` and on the boxes of the bonds
of the layers through `(x, κ)`: the differences `D_1`, `D^*_2`, `D`, `D^*` read the neighbours, `Δ'(𝐔)` the plaquettes of
the bond (`hessOp'_local`), and `Q^*𝖺Q` the boxes (`constraintOp_zero_of_boxes`).

* `dinf_add_unit_le`, `dinf_sub_unit_le`; `Asop_zero_near`.
-/
module

public import CoreLean.WalkVecFirstRem
public import CoreLean.HessianBound
public import CoreLean.WalkVecCurv

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma dinf_add_unit_le (T : SeqDom) (z x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    Blocks.dinf (z + unit _ μ) x ≤ Blocks.dinf z x + 1 :=
  (Blocks.dinf_triangle _ z x).trans (by have := SFBounds.dinf_add_unit' T z μ; omega)

lemma dinf_sub_unit_le (T : SeqDom) (z x : Site (SequenceAverages.N0 T)) (μ : Fin 4) :
    Blocks.dinf (z - unit _ μ) x ≤ Blocks.dinf z x + 1 := by
  refine (Blocks.dinf_triangle _ z x).trans ?_
  have := SFBounds.dinf_add_unit' T (z - unit _ μ) μ
  rw [sub_add_cancel, Blocks.dinf_comm] at this
  omega

/-- **`A_sw` vanishes at a bond near which `w` vanishes, and on whose boxes `w` vanishes.** -/
theorem Asop_zero_near (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hn : ∀ l, 4 * SequenceAverages.hS T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS T) T.mT T.k l)
    (U : Config N (SequenceAverages.N0 T)) (w : Fin 4 → Site (SequenceAverages.N0 T) → Mat)
    (x : Site (SequenceAverages.N0 T)) (κ : Fin 4)
    (hw2 : ∀ ν z, Blocks.dinf z x ≤ 2 → w ν z = 0)
    (hwB : ∀ q' ∈ QB T, (x, κ) ∈ Bq T q'.1 q'.2.1 q'.2.2 → ∀ b ∈ Bq T q'.1 q'.2.1 q'.2.2, w b.2 b.1 = 0) :
    Asop T hG U w κ x = 0 := by
  set a : ℂ := ((SequenceAverages.a0 T : ℝ) : ℂ) with ha
  have hx0 : Blocks.dinf x x = 0 := SFBounds.dinf_self'' T x
  -- the first differences near `x`
  have hD1 : ∀ μ ν z, Blocks.dinf z x ≤ 1 → D1 a U w μ ν z = 0 := fun μ ν z hz => by
    have h1 := hw2 ν z (by omega)
    have h2 := hw2 ν (z + unit _ μ) (by have := dinf_add_unit_le T z x μ; omega)
    have h3 := hw2 μ z (by omega)
    have h4 := hw2 μ (z + unit _ ν) (by have := dinf_add_unit_le T z x ν; omega)
    simp only [D1, Dfw, h1, h2, h3, h4]
    simp [Ad]
  have hDs1 : ∀ z, Blocks.dinf z x ≤ 1 → Ds1 a U w z = 0 := fun z hz => by
    show ∑ μ, Dbw a U μ (w μ) z = 0
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h1 := hw2 μ z (by omega)
    have h2 := hw2 μ (z - unit _ μ) (by have := dinf_sub_unit_le T z x μ; omega)
    simp only [Dbw, h1, h2]
    simp [Ad]
  -- the three parts
  have e1 : Ds2 a U (D1 a U w) κ x = 0 := by
    show ∑ ν, (if ν ≠ κ then Dbw a U ν (D1 a U w ν κ) x else 0) = 0
    refine Finset.sum_eq_zero fun ν _ => ?_
    split_ifs
    · have h1 := hD1 ν κ x (by omega)
      have h2 := hD1 ν κ (x - unit _ ν) (by have := dinf_sub_unit_le T x x ν; omega)
      simp only [Dbw, h1, h2]
      simp [Ad]
    · rfl
  have e2 : hessOp' a hG U w κ x = 0 := by
    have hl := hessOp'_local a hG (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') U U w 0 κ x
      (fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun μ' ν' y _ hc => by
        have hy : Blocks.dinf y x ≤ 1 := by
          rcases hc with ⟨-, h | h⟩ | ⟨-, h | h⟩
          · rw [h, hx0]; omega
          · have := SFBounds.dinf_add_unit' T y ν'; rw [h] at this; rw [Blocks.dinf_comm]
            have := dinf_sub_unit_le T x x ν'
            rw [show y = x - unit _ ν' by rw [← h]; abel] at *; omega
          · have := dinf_sub_unit_le T x x μ'
            rw [show y = x - unit _ μ' by rw [← h]; abel]; omega
          · rw [h, hx0]; omega
        refine ⟨hw2 μ' y (by omega), hw2 ν' _ (by have := dinf_add_unit_le T y x μ'; omega),
          hw2 μ' _ (by have := dinf_add_unit_le T y x ν'; omega), hw2 ν' y (by omega)⟩)
    rw [hl]
    exact congrFun (congrFun (hessOp'_zero a hG (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') U) κ) x
  have e3 : D0 a U (Ds1 a U w) κ x = 0 := by
    have h1 := hDs1 x (by omega)
    have h2 := hDs1 (x + unit _ κ) (by have := dinf_add_unit_le T x x κ; omega)
    show Dfw a U κ (Ds1 a U w) x = 0
    simp only [Dfw, h1, h2]
    simp [Ad]
  have e4 := constraintOp_zero_of_boxes T hn U ((1 : ℝ) : ℂ) w x κ hwB
  show (hessOp a hG U w + D0 a U (Ds1 a U w) +
    SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) w) κ x = 0
  simp only [Pi.add_apply]
  rw [show hessOp a hG U w κ x = Ds2 a U (D1 a U w) κ x + hessOp' a hG U w κ x from rfl, e1, e2, e3, e4]
  simp

end WalkLocal
end CoreLean

end
