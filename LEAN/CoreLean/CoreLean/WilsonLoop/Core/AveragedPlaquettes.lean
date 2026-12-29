module

public import CoreLean.ActionTorus
public import CoreLean.WilsonLoop.Core.BlockLineAverage
public import CoreLean.WilsonLoop.Core.BondCurvatureStokes
public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.Circulation
public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.SumTranslate

/-!
# The plaquettes of an averaged field

Core `lem:averaged-plaquettes` for a single straight average of any odd side `k = 2r + 1`.
The bond field is measured in units of the lattice spacing, so the coarse field is
`k • blockLineAverage E r ι A`. The estimates work in any real normed space.
For the Lie algebra we recover the inequality of the Core at the physical spacings
`a₀` and `aᵢ`, with the pairing of the covariant differences at the trivial configuration.

## Main statements

* `bondCurvature_smul_blockLineAverage` expresses a coarse plaquette as a block mean of
  sums of fine plaquettes over squares of side `k`.
* `IsScaling.bijective_ofs_offP_iff` characterizes the block partition by `k * m = n`.
* `sum_norm_bondCurvature_smul_blockLineAverage_sq_le` gives the contraction in each plane.
* `curvatureEnergy_smul_blockLineAverage_le` gives it for the sum over the planes `μ < ν`.
* `Scales.curvatureEnergy_smul_levelAverage_le` applies this to `L^i Q_i(id) A`.
* `Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2` bounds the sum of the squared
  plaquettes of `aᵢ Q_i(id) A` by `⟨D_id A, D_id A⟩`.
* `RetainedUnit.antitoneOn_sum_hs2_circ_Wq` recovers the matrix bound on the sequence tower.

## Implementation notes

For matrix forms on the `Lattices.SeqDom` tower, `CoreLean.RetainedUnitForm` proves the same
chain in the namespace `RetainedUnit`. The identity `circ_tstep` gives `hs2_circ_tstep_le`
by Cauchy–Schwarz. Summation gives `energy_tstep`, iteration gives `energy_Wq`, and
`pair2_D1_oneC` identifies the fine energy with the pairing for Hermitian forms.

Here the values may belong to any real normed space, and `IsScaling` allows translated
blocks and arbitrary compatible torus sizes. In particular `Scales.levelAverage` acts on
the Lie algebra itself and is defined through order `mT + k`, beyond the `k` steps of a
sequence. On that tower, `RetainedUnit.antitoneOn_sum_hs2_circ_Wq` iterates
`energy_tstep` between arbitrary levels.

We apply `sum_bondCurvature_rectangle` to the square based at each point of the block.
The straight average requires a real module. Cauchy–Schwarz on the block times the
square gives the factor `k⁻²`. Once the blocks partition the fine lattice, each translation
in the square permutes the fine sites. `Finset.sum_sum_add_eq_card_nsmul` counts these
translations with multiplicity, even if a square wraps around the torus.

The layer of index `i` is a single straight average by `Scales.levelAverage` and
`prop:momentum-space`(i). The identification with `pair2` uses the pairing with `D*D`
at the trivial configuration and the adjoint identity `pair2_D1`.

## References

* Core `eq:straight-average`, `prop:momentum-space`(i), `lem:averaged-plaquettes`, `eq:pairing`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open BlockPaths LatticePaths RetainedUnit

/-! ### The square estimate -/

variable {m n r : ℕ} [NeZero m] [NeZero n] {ι : Site m → Site n}

omit [NeZero m] [NeZero n] in
/-- **Stokes for the straight average** (Core `lem:averaged-plaquettes`,
`prop:momentum-space`(i)). Only translation of the corners is needed here. -/
theorem bondCurvature_smul_blockLineAverage {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hι : IsScaling (2 * r + 1 : ℕ) ι)
    (A : Fin 4 × Site n → E) (μ ν : Fin 4) (y : Site m) :
    bondCurvature (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) μ ν y =
      (((2 * r + 1 : ℕ) : ℝ) ^ 4)⁻¹ • ∑ x : Pts r,
        ∑ a ∈ range (2 * r + 1), ∑ b ∈ range (2 * r + 1),
          bondCurvature A μ ν (ofs (ι y) (offP r x) + a • unit n μ + b • unit n ν) := by
  let k := 2 * r + 1
  have hk : (k : ℝ) ≠ 0 := by unfold k; positivity
  have hcoef : (k : ℝ) * ((k : ℝ) ^ 5)⁻¹ = ((k : ℝ) ^ 4)⁻¹ := by field_simp
  have shift (σ : Fin 4) (w : Fin 4 → ℤ) :
      ofs (ι (y + Pi.single σ 1)) w = ofs (ι y) w + k • unit n σ := by
    rw [show y + Pi.single σ 1 = y + unit m σ from rfl, hι.apply_add_unit,
      natCast_zsmul, ofs, ofs, add_right_comm]
  rw [bondCurvature_apply]
  simp only [Pi.smul_apply, blockLineAverage_apply, shift, smul_smul, ← smul_sub,
    ← sum_sub_distrib]
  rw [hcoef]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  simpa only [sum_sub_distrib, unit, k] using
    (sum_bondCurvature_rectangle A μ ν (ofs (ι y) (offP r x)) k k).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NeZero m] [NeZero n] in
/-- **Cauchy–Schwarz on the block and the square** (Core `lem:averaged-plaquettes`).
There are `k⁴ k²` terms in the sum with coefficient `k⁻⁴`. -/
theorem norm_bondCurvature_smul_blockLineAverage_sq_le (hι : IsScaling (2 * r + 1 : ℕ) ι)
    (A : Fin 4 × Site n → E) (μ ν : Fin 4) (y : Site m) :
    ‖bondCurvature (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) μ ν y‖ ^ 2 ≤
      (((2 * r + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ x : Pts r,
        ∑ a ∈ range (2 * r + 1), ∑ b ∈ range (2 * r + 1),
          ‖bondCurvature A μ ν (ofs (ι y) (offP r x) + a • unit n μ + b • unit n ν)‖ ^ 2 := by
  rw [bondCurvature_smul_blockLineAverage hι, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  let k := 2 * r + 1
  let F (p : Pts r × ℕ × ℕ) :=
    bondCurvature A μ ν (ofs (ι y) (offP r p.1) + p.2.1 • unit n μ + p.2.2 • unit n ν)
  have h := Cochain.norm_sum_sq_le_card (univ ×ˢ range k ×ˢ range k) F
  simp only [sum_product, card_product, card_univ, BlockPaths.card_pts, card_range,
    Nat.cast_mul, Nat.cast_pow, F, k] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc]
  congr 1
  have hk : (0 : ℝ) < (↑(2 * r + 1 : ℕ) : ℝ) := by positivity
  field_simp

/-! ### Partition and multiplicities -/

omit [NeZero m] in
/-- **The blocks cover the fine lattice** (Core `lem:averaged-plaquettes`). In each coordinate
divide the displacement from `ι 0`, shifted by the radius, by the side `k`. The quotient
gives the coarse offset, and the remainder gives the position inside the block. -/
theorem IsScaling.surjective_ofs_offP (hι : IsScaling (2 * r + 1 : ℕ) ι) :
    Function.Surjective fun p : Site m × Pts r ↦ ofs (ι p.1) (offP r p.2) := by
  intro z
  let k := 2 * r + 1
  let t (μ : Fin 4) := (z μ - ι 0 μ).val + r
  let w (μ : Fin 4) : ℤ := (t μ / k : ℕ)
  let x : Pts r := fun μ ↦ ⟨t μ % k, Nat.mod_lt _ (by unfold k; omega)⟩
  refine ⟨(ofs 0 w, x), ?_⟩
  change ofs (ι (ofs 0 w)) (offP r x) = z
  rw [hι 0 w]
  funext μ
  have hd : (k : ZMod n) * (↑(t μ / k) : ZMod n) + ↑(t μ % k) = z μ - ι 0 μ + r := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    simp only [t, Nat.cast_add, ZMod.natCast_zmod_val]
  simp only [ofs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, offP, w, x,
    Int.cast_mul, Int.cast_natCast, Int.cast_sub]
  rw [add_assoc, ← add_sub_assoc, hd]
  abel

/-- For a scaling the blocks partition the fine lattice exactly when the side lengths
satisfy `k m = n` (Core `lem:averaged-plaquettes`). Surjectivity holds for every scaling,
so it suffices to compare the two cardinalities `(k m)⁴` and `n⁴`. -/
theorem IsScaling.bijective_ofs_offP_iff (hι : IsScaling (2 * r + 1 : ℕ) ι) :
    (Function.Bijective fun p : Site m × Pts r ↦ ofs (ι p.1) (offP r p.2)) ↔
      (2 * r + 1) * m = n := by
  rw [Fintype.bijective_iff_surjective_and_card, and_iff_right hι.surjective_ofs_offP,
    Fintype.card_prod, BlockPaths.card_pts, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    ZMod.card, Fintype.card_fin, mul_comm, ← mul_pow, Nat.pow_left_inj (by decide : 4 ≠ 0)]

/-- **The blocks partition the fine lattice** (Core `lem:averaged-plaquettes`). The only
size condition is `k m = n`, including a coarse lattice of one site. This applies to
`scaleSite` by `isScaling_scaleSite`, and allows an arbitrary translation of the origin. -/
theorem IsScaling.bijective_ofs_offP (hι : IsScaling (2 * r + 1 : ℕ) ι)
    (hsize : (2 * r + 1) * m = n) :
    Function.Bijective fun p : Site m × Pts r ↦ ofs (ι p.1) (offP r p.2) :=
  hι.bijective_ofs_offP_iff.mpr hsize

/-- **Contraction in one plane** (Core `lem:averaged-plaquettes`). The size identity
`k m = n` ensures that the blocks partition the fine lattice. The square count cancels
the Cauchy–Schwarz factor. -/
theorem sum_norm_bondCurvature_smul_blockLineAverage_sq_le
    (hι : IsScaling (2 * r + 1 : ℕ) ι)
    (hsize : (2 * r + 1) * m = n)
    (A : Fin 4 × Site n → E) (μ ν : Fin 4) :
    ∑ y, ‖bondCurvature (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) μ ν y‖ ^ 2 ≤
      ∑ x, ‖bondCurvature A μ ν x‖ ^ 2 := by
  refine (sum_le_sum fun y _ ↦
    norm_bondCurvature_smul_blockLineAverage_sq_le hι A μ ν y).trans_eq ?_
  rw [← mul_sum, ← Fintype.sum_prod_type']
  set k := 2 * r + 1
  let f (z : Site n) := ‖bondCurvature A μ ν z‖ ^ 2
  have count := sum_sum_add_eq_card_nsmul (range k ×ˢ range k)
    (fun p ↦ p.1 • unit n μ + p.2 • unit n ν) f
  simp only [sum_product, card_product, card_range, ← add_assoc, ← sq] at count
  have hblocks := hι.bijective_ofs_offP hsize
  rw [hblocks.sum_comp (fun z ↦
      ∑ a ∈ range k, ∑ b ∈ range k, f (z + a • unit n μ + b • unit n ν)),
    count, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀]
  positivity

/-- **The plaquettes of the straight average** (Core `lem:averaged-plaquettes`) with the
factor `k` converting the fine spacing to the coarse one. The sums are over `μ < ν`
(`curvatureEnergy_eq_sum_lt`). -/
theorem curvatureEnergy_smul_blockLineAverage_le (hι : IsScaling (2 * r + 1 : ℕ) ι)
    (hsize : (2 * r + 1) * m = n)
    (A : Fin 4 × Site n → E) :
    curvatureEnergy (((2 * r + 1 : ℕ) : ℝ) • blockLineAverage E r ι A) ≤ curvatureEnergy A := by
  rw [curvatureEnergy_eq_sum_lt, curvatureEnergy_eq_sum_lt]
  refine sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ ?_
  split
  · exact sum_norm_bondCurvature_smul_blockLineAverage_sq_le hι hsize A μ ν
  · exact le_rfl

/-! ### The averages of all orders -/

namespace Scales

variable (S : Scales) {i : ℕ}

/-- **Contraction at every order** (Core `lem:averaged-plaquettes`, `prop:momentum-space`(i)).
The ratio of the spacings is `aᵢ/a₀ = L^i`. The bound includes the identity at order zero and
every order for which the cells are defined. -/
theorem curvatureEnergy_smul_levelAverage_le (hi : i ≤ S.mT + S.k)
    (A : Fin 4 × Site S.size → E) :
    curvatureEnergy ((S.L : ℝ) ^ i • S.levelAverage E i hi A) ≤ curvatureEnergy A := by
  have h := curvatureEnergy_smul_blockLineAverage_le
    (S.isScaling_levelEmbedding hi) (S.nn_half_cellNum hi) A
  rw [Blocks.two_half_add_one S.odd_L, Nat.cast_pow] at h
  exact h

/-- **The plaquettes in physical units** (Core `lem:averaged-plaquettes`, `eq:spacings`).
Multiplication by the spacing converts a form to a function on the bonds. -/
theorem curvatureEnergy_spacing_smul_levelAverage_le (hi : i ≤ S.mT + S.k)
    (A : Fin 4 × Site S.size → E) :
    curvatureEnergy (S.spacing i • S.levelAverage E i hi A) ≤
      curvatureEnergy (S.spacing 0 • A) := by
  simpa only [map_smul, smul_smul, ← S.spacing_eq_pow_mul] using
    S.curvatureEnergy_smul_levelAverage_le hi (S.spacing 0 • A)

end Scales

/-! ### The pairing of the covariant differences -/

open GaugeGroup RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The energy in the pairing of the Core** (`eq:pairing`, `lem:averaged-plaquettes`).
For Lie algebra values the pairing is real. The two factors of `a⁻¹` in the differences
leave `a²` from the volume weight `a⁴`, giving the energy of `a A`. -/
theorem pair2_D1_oneC_valForm_self (a : ℝ) (A : Fin 4 × Site n → LieSpace hG) :
    pair2 a (D1 a oneC (valForm hG A)) (D1 a oneC (valForm hG A)) =
      (curvatureEnergy (a • A) : ℂ) := by
  by_cases ha : a = 0
  · simp [ha, pair2, pair0, curvatureEnergy]
  have h := pairForm1_valForm_dStarD_oneC (a : ℂ) hG (by exact_mod_cast ha) A A
  rw [ConcretePairing.pairForm1_apply, dStarD_apply, curvaturePairing_self] at h
  rw [pair2_D1 _ _ _ _ (fun μ ν _ ↦ D1_antisymm _ _ _ μ ν), h, curvatureEnergy_smul,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- **The plaquettes of an averaged field** (Core `lem:averaged-plaquettes`).
For `B = aᵢ Q_i(id) A` the sum of `‖dB‖²` over the positively oriented plaquettes is at
most `⟨D_id A, D_id A⟩`. We take the real part of the complex bilinear pairing, which is
real on these forms by `pair2_D1_oneC_valForm_self`. -/
theorem Scales.sum_norm_bondCurvature_levelAverage_sq_le_pair2 (S : Scales) {i : ℕ}
    (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → LieSpace hG) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
      ∑ y, ‖bondCurvature (S.spacing i • S.levelAverage (LieSpace hG) i hi A) μ ν y‖ ^ 2
      else 0) ≤
      (pair2 (S.spacing 0) (D1 (S.spacing 0) oneC (valForm hG A))
        (D1 (S.spacing 0) oneC (valForm hG A))).re := by
  rw [pair2_D1_oneC_valForm_self, Complex.ofReal_re, ← curvatureEnergy_eq_sum_lt]
  exact S.curvatureEnergy_spacing_smul_levelAverage_le hi A

/-! ### Matrix forms on the sequence tower -/

open Lattices

/-- **The plaquette energy decreases between any two levels** of a sequence
(Core `lem:averaged-plaquettes`, `lem:unit-form-trivial`(ii)). Taking the lower level
to be zero gives `RetainedUnit.energy_Wq`. -/
theorem _root_.CoreLean.RetainedUnit.antitoneOn_sum_hs2_circ_Wq
    (S : SeqDom) (A : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) :
    AntitoneOn (fun j ↦ ∑ y, hs2 (circ (Wq S A j) μ ν y)) (Set.Iic S.k) := by
  refine antitoneOn_of_succ_le Set.ordConnected_Iic fun j _ _ hj ↦ ?_
  change j < S.k at hj
  rw [Order.succ_eq_add_one, Wq_succ]
  exact energy_tstep _ _ _ j hj _ μ ν

end CoreLean.WilsonLoop
