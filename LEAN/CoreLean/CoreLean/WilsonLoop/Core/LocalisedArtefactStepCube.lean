module

public import CoreLean.TermGeometry2
public import CoreLean.WilsonLoop.Core.LocalisedArtefact

/-!
# The function of a cube of a step is a localised weight

The function `ζ_□` of a cube of a step (Core, `eq:cube-partition`; upstream's
`StepCubes.stepZeta S n k`), on the sites of the finest lattice of a sequence `S`, satisfies the
hypotheses `IsLocalisedWeight` of the summation of the localised blocking artefact (Supplement,
`lem:localised-artefact`) at the scale `M aₙ`, `M = L ^ m_M`.

In the artefact the weight lives on the fine lattice `T^{(-1)}`, which is the finest lattice of the
run B.  So `S` is the sequence of the run B: its spacing `a0 S` is the spacing `a = a₋₁` of
`Core/LocalisedArtefact.lean`, not the coarse spacing `a₀`, and the step `n` of the run A is the
step `n + 1` of `S`.  At the centres of the blocks, the sites of `T^{(0)}`, the function is that
of the same cube for the sequence of the run A (`stepZeta_centre`).

## Main statements

* `CoreLean.WilsonLoop.exists_abs_stepZeta_sub_le`: `ζ_□` has the Lipschitz constant `c / (M aₙ)`.
* `CoreLean.WilsonLoop.exists_isLocalisedWeight_stepZeta`: `ζ_□` is a localised weight, with its
  support in a cube of side `2 M aₙ`.
* `CoreLean.WilsonLoop.cubeZeta_centre`, `CoreLean.WilsonLoop.stepZeta_centre`: `ζ_□` at the centres
  of the blocks is the function of the cube on the coarse lattice.

## Implementation notes

The source has the Lipschitz constant `20 / (M aₙ)`, from the bound `5` of the derivative of its
function `ζ₀`.  Upstream's `StepCubes.zeta0` does not have the bounds `5` and `40` of the
derivatives of `def:step-cubes`, which the construction of the source gives: its slope at `-½` is
`6`.  Its derivative is bounded, so the constant `c` here is a number, the same for all sequences,
steps and cubes; it enters only the constant of the artefact.

## References

* Core (`BALABAN_CORE.tex`), `def:step-cubes`, `eq:cube-partition`.
* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:localised-artefact`, `lem:localised-artefact`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages StepCubes RetainedSmallField

/-! ### The support and the values at the centres of the blocks -/

section CubeZeta

variable {n : ℕ} [NeZero n]

/-- **The support of the function `ζ_□` of a cube**, `eq:cube-partition`, on the sites of a lattice
of spacing `a` on the torus of side `p = n a`: every site where `ζ_□` does not vanish has a
representative within `⅔ s` of the centre `s (k + ½)` in each coordinate.  This is the support
condition of `IsLocalisedWeight` with `r = ⅔ s`. -/
theorem exists_int_abs_sub_le_of_cubeZeta_ne_zero {p a s : ℝ} [Fact (0 < p)] (hp : p = n * a)
    (hs : 0 < s) {q : ℕ} (k : Fin 4 → Fin q) (x : Site n)
    (h : cubeZeta p s k (fun μ ↦ (((x μ).val * a : ℝ) : AddCircle p)) ≠ 0) (μ : Fin 4) :
    ∃ j : ℤ, (j : ZMod n) = x μ ∧ |a * j - s * ((k μ : ℕ) + 1 / 2)| ≤ 2 / 3 * s := by
  have hlt := cubeZeta_support _ s hs k _ h μ
  rw [← AddCircle.coe_sub] at hlt
  obtain ⟨m, hm⟩ := rep_coe p ((x μ).val * a - s * ((k μ : ℕ) + 1 / 2))
  refine ⟨(x μ).val - m * n, by simp, ?_⟩
  rw [hm] at hlt
  refine le_of_eq_of_le (congrArg _ ?_) hlt.le
  rw [hp]
  push_cast
  ring

/-- The standard representative of a coordinate of the centre of a block is `side` times that of the
index of the block. -/
theorem CubeGrid.val_centre (g : CubeGrid n) (y : Site g.num) (μ : Fin 4) :
    (g.centre y μ).val = g.side * (y μ).val := by
  rw [centre, blockCtr]
  refine ZMod.val_natCast_of_lt ?_
  calc g.side * (y μ).val < g.side * g.num := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) g.side_pos
    _ = n := g.side_mul_num

/-- **The function `ζ_□` at the centres of the blocks is the function of the cube on the coarse
lattice** (Supplement, `eq:localised-artefact`: the weights of the two sums are the values of one
function `ζ_□`): at the centre of the block `y` of the lattice of spacing `a` it is its value at the
site `y` of the lattice of spacing `side * a`. -/
theorem cubeZeta_centre (g : CubeGrid n) {p s : ℝ} [Fact (0 < p)] (a : ℝ) {q : ℕ}
    (k : Fin 4 → Fin q) (y : Site g.num) :
    cubeZeta p s k (fun μ ↦ (((g.centre y μ).val * a : ℝ) : AddCircle p)) =
      cubeZeta p s k (fun μ ↦ (((y μ).val * (g.side * a) : ℝ) : AddCircle p)) := by
  congr 1
  funext μ
  rw [g.val_centre y μ]
  push_cast
  ring_nf

/-- The function `ζ_□` for equal sides of the torus and of the cubes and equal indices. -/
private theorem cubeZeta_congr {p p' s s' : ℝ} [Fact (0 < p)] [Fact (0 < p')] (hp : p = p')
    (hs : s = s') {q q' : ℕ} {k : Fin 4 → Fin q} {k' : Fin 4 → Fin q'}
    (hk : ∀ μ, (k μ : ℕ) = k' μ) {t t' : Fin 4 → ℝ} (ht : ∀ μ, t μ = t' μ) :
    cubeZeta p s k (fun μ ↦ (t μ : AddCircle p)) =
      cubeZeta p' s' k' (fun μ ↦ (t' μ : AddCircle p')) := by
  subst hp hs
  simp only [cubeZeta, hk, ht]

end CubeZeta

/-- **The functions of a cube for the sequences of the two runs** (Supplement,
`eq:localised-artefact`): let `S'` have one scale more than `S` and the same `L`, `m_𝕋`, `m_M`.  The
function of a cube of the step `n + 1` of `S'`, at the centre of the block `y` of side `L`, is the
function of the cube of the step `n` of `S` with the same corner index, at the site `y` of the
finest lattice of `S`. -/
theorem stepZeta_centre {S S' : SeqDom} (hL : S'.L = S.L) (hmT : S'.mT = S.mT)
    (hmM : S'.mM = S.mM) (hk : S'.k = S.k + 1) (g : CubeGrid (SequenceAverages.N0 S'))
    (hg : g.side = S'.L) {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {k' : Fin 4 → Fin (stepQ S' (n + 1))} (hkk' : ∀ μ, (k' μ : ℕ) = k μ) {y : Site g.num}
    {x : Site (SequenceAverages.N0 S)} (hxy : ∀ μ, (y μ).val = (x μ).val) :
    stepZeta S' (n + 1) k' (g.centre y) = stepZeta S n k x := by
  have hL0 : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  refine (cubeZeta_centre g (eta S'.L S'.k) k' y).trans (cubeZeta_congr ?_ ?_ hkk' fun μ ↦ ?_)
  · rw [hL, hmT]
  · simp only [stepSide, sp, eta, hL, hmM, hk, pow_succ]
    field_simp
  · simp only [hxy, hg, eta, hL, hk, pow_succ]
    field_simp

/-! ### The Lipschitz bound and the localised weight -/

/-- **The Lipschitz bound of the function `ζ_□` of a cube of a step** (Core, `def:step-cubes`):
there is a number `c` such that, for every sequence, every step `n` and every cube of the step,
`ζ_□` on the finest lattice of the sequence, of spacing `a0 S`, has the Lipschitz constant
`c / (M aₙ)` for the `ℓ^∞`-distance, `M = L ^ m_M`. -/
theorem exists_abs_stepZeta_sub_le : ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (x x' : Site (SequenceAverages.N0 S)),
      |stepZeta S n k x - stepZeta S n k x'| ≤
        c / ((S.L : ℝ) ^ S.mM * sp S.L S.k n) * (a0 S * Blocks.dinf x x') := by
  obtain ⟨K₁, K₂, hK₁0, hK₂0, hK₁, hK₂⟩ := zeta0_diff_bounds
  refine ⟨4 * (2 * K₁ + 6), by positivity, fun S n hn k x x' ↦ ?_⟩
  change _ ≤ 4 * (2 * K₁ + 6) / stepSide S n * _
  have hs := stepSide_pos S n
  have hstep := (FwP_bounds (two_le_stepQ S n) hs (ellT_eq_stepQ S hn) hK₁0 hK₂0 hK₁ hK₂
    (fun k' ↦ if k' = k then 1 else 0) (fun _ ↦ by split_ifs <;> norm_num)
    fun _ ↦ by split_ifs <;> norm_num).1
  simp only [← scaleZeta_eq] at hstep
  have hd : (Blocks.d1 x x' : ℝ) ≤ 4 * Blocks.dinf x x' := by
    exact_mod_cast WalkFamilies.d1_le_four_dinf' x x'
  have ha0 := a0_pos S
  calc |stepZeta S n k x - stepZeta S n k x'|
      ≤ (2 * K₁ + 6) / stepSide S n * l1T (S.ef x - S.ef x') :=
        path_step (scaleZeta S n k) hstep _ _
    _ = (2 * K₁ + 6) / stepSide S n * (Blocks.d1 x x' * a0 S) := by rw [l1T_ef]
    _ ≤ (2 * K₁ + 6) / stepSide S n * (4 * Blocks.dinf x x' * a0 S) := by gcongr
    _ = _ := by ring

/-- **The function `ζ_□` of a cube of a step is a localised weight** (Core, `def:step-cubes`,
`eq:cube-partition`): there is a number `c` such that, for every sequence, every step `n` and every
cube of the step, `ζ_□` on the finest lattice of the sequence, of spacing `a0 S`, has values in
`[0, 1]`, the Lipschitz constant `c / (M aₙ)` and its support in a cube of side `2 M aₙ`,
`M = L ^ m_M`.  For the localised artefact `S` is the sequence of the run B: `a0 S = a₋₁`, and the
step is `n + 1` in place of the step `n` of the run A. -/
theorem exists_isLocalisedWeight_stepZeta : ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) {n : ℕ}, n ≤ S.k →
    ∀ k : Fin 4 → Fin (stepQ S n),
      IsLocalisedWeight (a0 S) ((S.L : ℝ) ^ S.mM * sp S.L S.k n)
        (c / ((S.L : ℝ) ^ S.mM * sp S.L S.k n)) (stepZeta S n k) := by
  obtain ⟨c, hc, hlip⟩ := exists_abs_stepZeta_sub_le
  refine ⟨c, hc, fun S n hn k ↦ ⟨fun x ↦ ?_, hlip S hn k,
    fun μ ↦ stepSide S n * ((k μ : ℕ) + 1 / 2), fun x hx μ ↦ ?_⟩⟩
  · rw [abs_of_nonneg (stepZeta_nonneg S n k x)]
    exact stepZeta_le_one S n k x
  · have hs := stepSide_pos S n
    obtain ⟨j, hj, hle⟩ := exists_int_abs_sub_le_of_cubeZeta_ne_zero
      (ellT_eq_N (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)) hs k x hx μ
    refine ⟨j, hj, hle.trans ?_⟩
    change _ ≤ stepSide S n
    linarith

end CoreLean.WilsonLoop

end
