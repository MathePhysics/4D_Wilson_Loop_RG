module

public import CoreLean.RegMem3
public import CoreLean.LR4
public import CoreLean.AA2f
public import CoreLean.RetainedMinimalOrbitCover

@[expose] public section

/-! # `lem:regular-membership`(i): the geometry of the boxes

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`: "A point of `X^e` is within the distance
`R₁M₁a_j = LR₁M₁a_{j−1} ⩽ Ma_{j−1}` of a point of `Ω_j` …; for `j ⩾ 2` it lies in `Ω_{j−1}` by the separation of the
sequence, and for `j = 1` in `Ω₀ = 𝕋`." and, for the condition (i): "The numbers `M₁` and `M` are powers of `L` with
`M₁ ⩽ M`, so that `□` is a union of cubes of `π^{M₁}_j` … The set `□^e` of the points within the `ℓ^∞`-distance
`R₁M₁a_j` of `□` has its image in `X^e`."

* `subBox K B`: the box `B` of cells of width `wK` regarded as a box of cells of width `w` (`K`, `w` odd), with the same
  fine sites at every margin (`subBox_fineSites`).
* `extSet S X d`: the points within the distance `d` of `X`; `extSet_subset_Omega`: for `X ⊂ Ω_j` and
  `L·d ⩽ M a_j`·(…), `X^e ⊂ Ω_{j−1}`.
* `subBox_ext_mem`: the fine sites of the enlarged sub-box of a box of `def:pair-space`(i) for `X` lie in `X^e`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal WalkFamilies

/-- **The box `B` of cells of width `wK` as a box of cells of width `w`.** -/
def subBox (K : ℕ) (hK : 0 < K) (B : CoverGridBox) : CoverGridBox where
  firstCell := fun μ => (K : ℤ) * B.firstCell μ - ((K / 2 : ℕ) : ℤ)
  cells := fun μ => K * B.cells μ
  cells_pos := fun μ => Nat.mul_pos hK (B.cells_pos μ)

/-- **The sub-box has the same fine sites**, for odd `w` and `K`. -/
theorem subBox_fineSites {w K : ℕ} (hw : Odd w) (hK : Odd K) (B : CoverGridBox) (margin : ℕ) :
    (subBox K hK.pos B).fineSites w margin = B.fineSites (w * K) margin := by
  obtain ⟨a, rfl⟩ := hw
  obtain ⟨b, rfl⟩ := hK
  have h1 : (2 * a + 1) / 2 = a := by omega
  have h2 : (2 * b + 1) / 2 = b := by omega
  have h3 : (2 * a + 1) * (2 * b + 1) / 2 = 2 * a * b + a + b := by
    have e : (2 * a + 1) * (2 * b + 1) = 2 * (2 * a * b + a + b) + 1 := by ring
    rw [e]; omega
  ext x
  simp only [CoverGridBox.fineSites, mem_ofPred_eq, subBox, h1, h2, h3]
  refine forall_congr' fun μ => ?_
  push_cast
  have e1 : (2 * (a : ℤ) + 1) * ((2 * b + 1) * B.firstCell μ - b) - a =
      (2 * a + 1) * (2 * b + 1) * B.firstCell μ - (2 * a * b + a + b) := by ring
  have e2 : (2 * (a : ℤ) + 1) * ((2 * b + 1) * B.firstCell μ - b + (2 * b + 1) * (B.cells μ : ℤ) - 1) + a =
      (2 * a + 1) * (2 * b + 1) * (B.firstCell μ + B.cells μ - 1) + (2 * a * b + a + b) := by ring
  rw [e1, e2]

/-- **The points within the distance `d` of `X`.** -/
def extSet (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (d : ℝ) : Set (Tor (ellT S.L S.mT)) :=
  {p | ∃ x ∈ X, dist p x ≤ d}

theorem subset_extSet (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) {d : ℝ} (hd : 0 ≤ d) : X ⊆ extSet S X d :=
  fun x hx => ⟨x, hx, by rw [dist_self]; exact hd⟩

/-- **`X^e ⊂ Ω_{j−1}`** for `X ⊂ Ω_j` and `d ⩽ M a_{j−1}`, by the separation of the sequence. -/
theorem extSet_subset_Omega (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ S.Ω j)
    {d : ℝ} (hd : d ≤ (S.L ^ S.mM : ℕ) * sp S.L S.k (j - 1)) : extSet S X d ⊆ S.Ω (j - 1) := by
  intro p ⟨x, hx, hpx⟩
  by_cases hj2 : j ≤ 1
  · rw [show j - 1 = 0 by omega, S.Ω_zero]; exact mem_univ _
  by_contra hp
  have hj' : j - 1 + 1 = j := by omega
  have hxj : x ∈ S.Ω (j - 1 + 1) := by rw [hj']; exact hX hx
  have hsep := S.sep (j - 1) (by omega) (by omega) ⟨p, hp⟩ ⟨x, hxj⟩
  have hle : setDist (S.Ω (j - 1))ᶜ (S.Ω (j - 1 + 1)) ≤ dist p x := setDist_le hp hxj
  have hR : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (j - 1)
  have hM : (0 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM hR) hsp.le
  linarith only [hsep, hle, hpx, hd, h1]

/-- **The fine sites of the enlarged sub-box lie in `X^e`**: a site of `(subBox K B).fineSites w (R·w)`, with
`wK = boxWidth S j`, is within `R·w·a₀` of its clamp to the box, a fine site of `B`, which lies in `X`. -/
theorem subBox_ext_mem (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {B : CoverGridBox} (hB : PairBox S X j B)
    {w K R : ℕ} (hw : Odd w) (hK : Odd K) (hwK : w * K = boxWidth S j) {x : CoverSite}
    (hx : x ∈ (subBox K hK.pos B).fineSites w (R * w)) :
    S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ extSet S X ((R * w : ℕ) * eta S.L S.k) := by
  rw [subBox_fineSites hw hK, hwK] at hx
  set W := boxWidth S j
  let lo : Fin 4 → ℤ := fun μ => (W : ℤ) * B.firstCell μ - ((W / 2 : ℕ) : ℤ)
  let hi : Fin 4 → ℤ := fun μ => (W : ℤ) * (B.firstCell μ + B.cells μ - 1) + ((W / 2 : ℕ) : ℤ)
  have hlohi : ∀ μ, lo μ ≤ hi μ := fun μ => by
    have := B.cells_pos μ
    have hW : (0 : ℤ) ≤ W := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (W : ℤ) * ((B.cells μ : ℤ) - 1) := mul_nonneg hW (by omega)
    simp only [lo, hi]
    nlinarith only [this, Nat.cast_nonneg (α := ℤ) (W / 2)]
  let Y : CoverSite := fun μ => max (lo μ) (min (hi μ) (x μ))
  have hY : Y ∈ B.fineSites W 0 := fun μ => by
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, sub_zero]; exact le_max_left _ _
    · simp only [Nat.cast_zero, add_zero]; exact max_le (hlohi μ) (min_le_left _ _)
  have hYX := box_site_mem S hB hY
  refine ⟨_, hYX, ?_⟩
  have hd : ∀ ν, |x ν - Y ν| ≤ ((R * w : ℕ) : ℤ) := fun ν => by
    obtain ⟨h1, h2⟩ := hx ν
    simp only [Y]
    rw [abs_le]
    constructor
    · rcases le_total (lo ν) (min (hi ν) (x ν)) with h | h
      · rw [max_eq_right h]; have := min_le_right (hi ν) (x ν); omega
      · rw [max_eq_left h]; simp only [lo] at h ⊢; omega
    · rcases le_total (lo ν) (min (hi ν) (x ν)) with h | h
      · rw [max_eq_right h]
        rcases le_total (hi ν) (x ν) with h' | h'
        · rw [min_eq_left h']; simp only [hi]; omega
        · rw [min_eq_right h']; omega
      · rw [max_eq_left h]; simp only [lo, hi] at h ⊢; omega
  have := dist_projZ_le S x Y hd
  exact_mod_cast this

end RetainedSmallField
end CoreLean

end
