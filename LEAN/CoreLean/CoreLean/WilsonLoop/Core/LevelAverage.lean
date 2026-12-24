module

public import CoreLean.MomentumTorus
public import CoreLean.WilsonLoop.Core.BlockLineAverage
public import CoreLean.WilsonLoop.Core.MinimalSequence
public import CoreLean.WilsonLoop.Core.PolarisationFourier

@[expose] public section

/-!
# The average `Q_i = Q_i(id)` of the `1`-forms at the trivial background

Supplement `S-lem:level-lift`(iii) reads the derivative of the lift `B_i` of a field of `T^{(k)}` to
the level `i` as `a_i Q_i H_k` up to a gradient, with the linear average `Q_i = Q_i(id)` of the
`1`-forms of the fine lattice `T^{(0)}` at the trivial background (Core `def:operators`(i),
`prop:momentum-space`(i)): the mean over the block `B^i(y)` of the means along the straight paths
of `L^i` bonds.  Upstream defines it on the tori `(ℤ/nK)^4 → (ℤ/K)^4`, `n = 2r + 1`, for one
complex component (`MomentumTorus.Qop`), with its symbols (`MomentumTorus.average_symbols`,
Core `eq:average-symbols`).  This file puts it on the lattices `T^{(i)}` of the scales of a torus,
with values in any real vector space, as the straight average `blockLineAverage` around the images
`L^i y` of the sites, and connects it to upstream's.

## Main definitions

* `CoreLean.WilsonLoop.Scales.levelEmbedding S i`, `Scales.stepEmbedding S i`: the images
  `L^i y` of the sites of `T^{(i)}` in the fine lattice, the centres of the cells of the grid
  `S.grid i`, and `L y` of those of `T^{(i+1)}` in `T^{(i)}`.
* `CoreLean.WilsonLoop.Scales.levelAverage E S i`: `Q_i` from the `1`-forms of `T^{(0)}` with
  values in `E` to those of `T^{(i)}`, a real linear map.
* `CoreLean.WilsonLoop.Scales.levelBlockMean E S i`: the block mean `Q'_i` of the `0`-forms.

## Main statements

* `Scales.levelAverage_zero_apply`, `Scales.levelAverage_succ`: `Q_0 = id` and
  `Q_{i+1} = Q(id) Q_i` (Core `eq:composite-linear-part` at `id`, `prop:momentum-space`(i)).
* `Scales.levelAverage_bondGradient`: `Q_i d = L^{-i} d Q'_i` (Core
  `prop:relative-average-order`(v) at `id`).
* `BlockPaths.sum_offP_eq_sum_box`: the offsets of upstream's `BlockPaths` are the box
  `[-r, r]^4` of `MomentumSymbols`.
* `Scales.levelAverage_complex_apply`: for `E = ℂ` it is upstream's `MomentumTorus.Qop` with
  `2r + 1 = L^i` and `K = |T^{(i)}|^{1/4}`, read through the identification of `(ℤ/(2r + 1)K)^4`
  with the fine lattice.
* `Scales.comp_levelAverage`: `Q_i` acts on each component alike, `φ ∘ Q_i A = Q_i (φ ∘ A)` for a
  real linear `φ`.
* `Scales.bondTransform_levelAverage`: **`eq:average-symbols`** for `Q_i`, read on the transforms
  `bondTransform`: `(Q_i A)ˇ_μ(q) = Σ_m u_i v_{i,μ} n⁻⁴ Â_μ(q̃ + Km)` over the aliases.

## Implementation notes

* **The block.**  The block of `y ∈ T^{(i)}` is the cube of side `L^i` centred at `L^i y` in the
  fine lattice, as upstream's `MomentumTorus.emb` and `MomentumTorus.castw` describe it; its size
  `2r + 1` with `r = Blocks.half L i` is `L^i` (`Blocks.two_half_add_one`).
* **The units.**  The definition is upstream's, which takes the averages of the forms with the
  spacing of the fine lattice; the factor `a_i` of `S-lem:level-lift`(iii) is applied by its
  users.
* **The closed form.**  In the source, `Q_i(U)` is the linear part of the average `M^i` at the
  background `U` (Core `def:relative-average-order`, `eq:composite-linear-part`), and the block
  and path mean above is a result about it at `U = 1` (Core `prop:momentum-space`(i)).  Here
  `Q_i = Q_i(id)` is defined by that closed form, upstream's `MomentumTorus.Qop`.  Its
  identification with the linear part of `M^i` (`fieldAverage`) at the trivial field, up to a
  gradient, is `Scales.exists_hasFDerivAt_logField_fieldAverage_expField`
  (`Core/FieldAverageLinear.lean`).

## References

* Supplement `S-lem:level-lift`(iii).
* Core `def:operators`(i), `prop:momentum-space`(i), `eq:average-symbols`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- The points of the block `B^r(0)` as the offsets `offP r x` of upstream's `BlockPaths` and as
the box `[-r, r]^4` of `MomentumSymbols`. -/
theorem _root_.CoreLean.BlockPaths.sum_offP_eq_sum_box {M : Type*} [AddCommMonoid M] (r : ℕ)
    (g : (Fin 4 → ℤ) → M) :
    ∑ x : BlockPaths.Pts r, g (BlockPaths.offP r x) = ∑ w ∈ MomentumSymbols.box r, g w := by
  refine sum_nbij' (BlockPaths.offP r)
    (fun w σ ↦ ⟨(w σ + r).toNat % (2 * r + 1), Nat.mod_lt _ (by omega)⟩) (fun x _ ↦ ?_)
    (fun w _ ↦ mem_univ _) (fun x _ ↦ ?_) (fun w hw ↦ ?_) fun _ _ ↦ rfl
  · simp only [MomentumSymbols.box, Fintype.mem_piFinset, mem_Icc, BlockPaths.offP]
    intro σ
    have := (x σ).isLt
    omega
  · funext σ
    ext
    have := (x σ).isLt
    simp only [BlockPaths.offP, sub_add_cancel, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt this
  · simp only [MomentumSymbols.box, Fintype.mem_piFinset, mem_Icc] at hw
    funext σ
    have := hw σ
    simp only [BlockPaths.offP]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

namespace Scales

variable (S : Scales) {i : ℕ}

/-- The fine lattice is upstream's `(ℤ/(2r + 1)K)^4` for `2r + 1 = L^i`, `K = |T^{(i)}|^{1/4}`. -/
theorem nn_half_cellNum (hi : i ≤ S.mT + S.k) :
    MomentumTorus.NN (Blocks.half S.L i) (S.cellNum i) = S.size := by
  rw [MomentumTorus.NN, Blocks.two_half_add_one S.odd_L, S.L_pow_mul_cellNum hi]

/-- **The image `L^i y` of a site of `T^{(i)}` in the fine lattice**, the centre of the block
`B^i(y)`: the centre `CubeGrid.centre` of the cell `y` of the grid of side `L^i`. -/
def levelEmbedding (i : ℕ) (hi : i ≤ S.mT + S.k) : Site (S.cellNum i) → Site S.size :=
  (S.grid i hi).centre

/-- The image `L^i y` is `scaleSite (2r + 1) y`, `2r + 1 = L^i`, read on the fine lattice. -/
theorem levelEmbedding_eq_cast_scaleSite (hi : i ≤ S.mT + S.k) (y : Site (S.cellNum i)) :
    S.levelEmbedding i hi y =
      (scaleSite (2 * Blocks.half S.L i + 1) y).cast (S.nn_half_cellNum hi) := by
  funext σ
  apply ZMod.val_injective
  rw [Site.val_cast_apply]
  simp only [levelEmbedding, CubeGrid.centre, blockCtr, scaleSite, ZMod.val_natCast,
    Blocks.two_half_add_one S.odd_L, Scales.grid]
  congr 1
  exact (S.nn_half_cellNum hi).symm

/-- The image `L y` of a site of `T^{(i+1)}` in `T^{(i)}`. -/
def stepEmbedding (i : ℕ) (hi : i < S.mT + S.k) (y : Site (S.cellNum (i + 1))) :
    Site (S.cellNum i) :=
  (scaleSite S.L y).cast (S.L_mul_cellNum_succ hi)

/-- The image `L^i y` scales the integer offsets by `L^i`. -/
theorem isScaling_levelEmbedding (hi : i ≤ S.mT + S.k) :
    IsScaling (2 * Blocks.half S.L i + 1 : ℕ) (S.levelEmbedding i hi) := by
  rw [show S.levelEmbedding i hi = _ from funext (S.levelEmbedding_eq_cast_scaleSite hi)]
  have h := (isScaling_cast (S.nn_half_cellNum hi)).comp
    (isScaling_scaleSite (m := S.cellNum i) (2 * Blocks.half S.L i + 1))
  rw [one_mul] at h
  exact h

/-- The image `L y` scales the integer offsets by `L`. -/
theorem isScaling_stepEmbedding (hi : i < S.mT + S.k) :
    IsScaling S.L (S.stepEmbedding i hi) := by
  have h := (isScaling_cast (S.L_mul_cellNum_succ hi)).comp
    (isScaling_scaleSite (m := S.cellNum (i + 1)) S.L)
  rw [one_mul] at h
  exact h

/-- **`L^{i+1} y = L^i (L y)`**: the image of a site of `T^{(i+1)}` in the fine lattice is the image
of its image in `T^{(i)}` (as `centre_scaleSite` for the cells). -/
theorem levelEmbedding_succ (hi : i + 1 ≤ S.mT + S.k) :
    S.levelEmbedding (i + 1) hi = S.levelEmbedding i (by omega) ∘ S.stepEmbedding i hi := by
  funext y σ
  have hv : ∀ {p : ℕ} (h : p = S.size) (x : Site p), (x.cast h σ).val = (x σ).val :=
    fun h x ↦ Site.val_cast_apply h x σ
  apply ZMod.val_injective
  simp only [Function.comp_apply, levelEmbedding_eq_cast_scaleSite, stepEmbedding, hv, scaleSite,
    Blocks.two_half_add_one S.odd_L, ZMod.val_natCast, Site.val_cast_apply]
  have hy := (y σ).val_lt
  have hp : MomentumTorus.NN (Blocks.half S.L i) (S.cellNum i) =
      S.L ^ (i + 1) * S.cellNum (i + 1) := by
    rw [S.nn_half_cellNum (by omega), S.L_pow_mul_cellNum hi]
  have hp' : MomentumTorus.NN (Blocks.half S.L (i + 1)) (S.cellNum (i + 1)) =
      S.L ^ (i + 1) * S.cellNum (i + 1) := by
    rw [S.nn_half_cellNum hi, S.L_pow_mul_cellNum hi]
  have hlt : S.L ^ (i + 1) * (y σ).val < S.L ^ (i + 1) * S.cellNum (i + 1) :=
    Nat.mul_lt_mul_of_pos_left hy (pow_pos S.L_pos _)
  rw [Nat.mod_eq_of_lt (a := S.L * _) (Nat.mul_lt_mul_of_pos_left hy S.L_pos), ← mul_assoc,
    ← pow_succ, hp, hp', Nat.mod_eq_of_lt hlt]

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- **The average `Q_i = Q_i(id)` of the `1`-forms** (Core `def:operators`(i),
`prop:momentum-space`(i); Supplement `S-lem:level-lift`(iii)): the straight average
(`blockLineAverage`) over the blocks `B^i(y)` of side `n = 2r + 1 = L^i`, the mean over the block of
the means `n⁻¹ Σ_{t < n} A(μ, x + t e_μ)` along the straight paths of `n` bonds in the direction
`μ`.  It is the composite `Q(id)^i` of the straight averages of the steps (`levelAverage_succ`), and
for one complex component upstream's `MomentumTorus.Qop` (`levelAverage_complex_apply`). -/
def levelAverage (i : ℕ) (hi : i ≤ S.mT + S.k) :
    (Fin 4 × Site S.size → E) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → E) :=
  blockLineAverage E (Blocks.half S.L i) (S.levelEmbedding i hi)

variable {S E}

/-- `Q_i` at a bond `(μ, y)` of `T^{(i)}`. -/
theorem levelAverage_apply (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E)
    (b : Fin 4 × Site (S.cellNum i)) :
    S.levelAverage E i hi A b =
      blockLineAverage E (Blocks.half S.L i) (S.levelEmbedding i hi) A b :=
  rfl

/-- **`Q_i` acts on each component alike**: `φ ∘ Q_i A = Q_i (φ ∘ A)` for a real linear map `φ`
(Supplement, before `S-lem:alias-summability`: "they act on each component of a form in a basis
of `𝔤` alike"). -/
theorem comp_levelAverage {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E) :
    φ ∘ S.levelAverage E i hi A = S.levelAverage F i hi (φ ∘ A) :=
  comp_blockLineAverage φ _ _ A

/-- **`Q_0 = id`**: the average of order `0` is the transport of the forms from the fine lattice to
`T^{(0)}`, the same lattice. -/
theorem levelAverage_zero_apply (hi : 0 ≤ S.mT + S.k) (h : S.cellNum 0 = S.size)
    (A : Fin 4 × Site S.size → E) (b : Fin 4 × Site (S.cellNum 0)) :
    S.levelAverage E 0 hi A b = A (b.1, b.2.cast h) := by
  have h0 : Blocks.half S.L 0 = 0 := by simp [Blocks.half]
  rw [levelAverage_apply, h0, blockLineAverage_zero_apply]
  congr 2
  funext σ
  apply ZMod.val_injective
  have hb := (b.2 σ).val_lt
  simp only [levelEmbedding_eq_cast_scaleSite, Site.val_cast_apply, scaleSite, h0, mul_zero,
    zero_add, one_mul,
    ZMod.val_natCast, MomentumTorus.NN]
  exact Nat.mod_eq_of_lt (by omega)

/-- **`Q_{i+1}(id) = Q(id) Q_i(id)`** (Core `eq:composite-linear-part` at `𝐔 = id`,
`prop:momentum-space`(i)): the average of order `i + 1` is the straight average of one step,
over the blocks of side `L` of `T^{(i)}`, of the average of order `i`. -/
theorem levelAverage_succ (hi : i + 1 ≤ S.mT + S.k) (A : Fin 4 × Site S.size → E) :
    S.levelAverage E (i + 1) hi A =
      blockLineAverage E (S.L / 2) (S.stepEmbedding i hi) (S.levelAverage E i (by omega) A) := by
  rw [levelAverage, levelAverage, blockLineAverage_blockLineAverage
    (S.isScaling_levelEmbedding (by omega)), ← levelEmbedding_succ]
  congr 2
  have h₁ := Blocks.two_half_add_one S.odd_L i
  have h₂ := Blocks.two_half_add_one S.odd_L (i + 1)
  have h₃ : 2 * (S.L / 2) + 1 = S.L := Nat.two_mul_div_two_add_one_of_odd S.odd_L
  have : 2 * Blocks.half S.L (i + 1) = 2 * ((2 * Blocks.half S.L i + 1) * (S.L / 2) +
      Blocks.half S.L i) := by
    have e : S.L ^ (i + 1) = (2 * Blocks.half S.L i + 1) * (2 * (S.L / 2) + 1) := by
      rw [h₁, h₃, pow_succ]
    rw [← h₂] at e
    nlinarith [e]
  omega

variable (S E) in
/-- **The block mean `Q'_i = Q'_i(id)` of the `0`-forms** (Core `def:relative-average-order`,
`eq:block-average` at `𝐔 = id`): the mean of a `0`-form of the fine lattice over the block
`B^i(y)`. -/
def levelBlockMean (i : ℕ) (hi : i ≤ S.mT + S.k) :
    (Site S.size → E) →ₗ[ℝ] (Site (S.cellNum i) → E) :=
  blockMean E (Blocks.half S.L i) (S.levelEmbedding i hi)

/-- **`Q_i d = L^{-i} d Q'_i`** (Core `prop:relative-average-order`(v), `Q_n D = D Q'_n`, at
`𝐔 = id`, with the gradients of the unit lattices: the difference of `T^{(i)}` carries the spacing
`L^i` of its bonds in the fine lattice). -/
theorem levelAverage_bondGradient (hi : i ≤ S.mT + S.k) (l : Site S.size → E) :
    S.levelAverage E i hi (bondGradient E l) =
      (((S.L ^ i : ℕ) : ℝ)⁻¹ : ℝ) • bondGradient E (S.levelBlockMean E i hi l) := by
  rw [levelAverage, blockLineAverage_bondGradient (S.isScaling_levelEmbedding hi),
    Blocks.two_half_add_one S.odd_L]
  rfl

/-- **For one complex component `Q_i` is upstream's `MomentumTorus.Qop`**, with `2r + 1 = L^i`
and `K = |T^{(i)}|^{1/4}`, on the `1`-form `A` read on `(ℤ/(2r + 1)K)^4`. -/
theorem levelAverage_complex_apply (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (b : Fin 4 × Site (S.cellNum i)) :
    S.levelAverage ℂ i hi A b = MomentumTorus.Qop (Blocks.half S.L i) (S.cellNum i)
      (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hi) z)) b.1 b.2 := by
  have hcast : ∀ {p p' : ℕ} (h : p = p') (z : Site p) (w : Fin 4 → ℤ) (t : ℕ),
      LatticePaths.ofs (z.cast h) w + t • unit p' b.1 =
        (LatticePaths.ofs z w + t • unit p b.1).cast h := fun h _ _ _ ↦ by subst h; rfl
  have hpos : ∀ (w : Fin 4 → ℤ) (t : ℕ),
      LatticePaths.ofs (S.levelEmbedding i hi b.2) w + t • unit S.size b.1 =
        Site.cast (S.nn_half_cellNum hi)
          (MomentumTorus.emb (Blocks.half S.L i) (S.cellNum i) b.2 +
            MomentumTorus.castw (Blocks.half S.L i) (S.cellNum i) w +
              Pi.single b.1 (t : ZMod _)) := fun w t ↦ by
    rw [levelEmbedding_eq_cast_scaleSite, hcast]
    congr 1
    funext σ
    by_cases hσ : σ = b.1
    · subst hσ
      simp [LatticePaths.ofs, MomentumTorus.emb, MomentumTorus.castw, scaleSite, unit]
    · simp [LatticePaths.ofs, MomentumTorus.emb, MomentumTorus.castw, scaleSite, unit,
        Pi.single_eq_of_ne hσ]
  rw [levelAverage_apply, blockLineAverage_apply, MomentumTorus.Qop,
    ← BlockPaths.sum_offP_eq_sum_box]
  simp only [hpos, Complex.real_smul, mul_sum, smul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  push_cast
  rw [pow_succ, mul_inv]
  ring

/-- **`eq:average-symbols` for `Q_i`** (Core `prop:momentum-space`(i), upstream's
`MomentumTorus.average_symbols`), read on the transforms of the fields of `T^{(i)}`
(`bondTransform`): with `n = 2r + 1 = L^i` and `K = |T^{(i)}|^{1/4}`,
`(Q_i A)ˇ_μ(q) = Σ_{m ∈ box r} u_i(p + 2πm) v_{i,μ}(p + 2πm) n⁻⁴ Â_μ(q̃ + Km)`, `p = 2πq̃/K`, with
the transform `Â_μ` of `A_μ` on `(ℤ/nK)^4`. -/
theorem bondTransform_levelAverage (hi : i ≤ S.mT + S.k) (A : Fin 4 × Site S.size → ℂ)
    (q : Site (S.cellNum i)) (μ : Fin 4) :
    bondTransform (S.levelAverage ℂ i hi A) q μ =
      ∑ m : MomentumSymbols.box (Blocks.half S.L i),
        (MomentumSymbols.uk (2 * Blocks.half S.L i + 1)
            (MomentumSymbols.shift (MomentumTorus.pk (S.cellNum i) q) m) : ℂ) *
          MomentumSymbols.vs (2 * Blocks.half S.L i + 1)
            (MomentumSymbols.shift (MomentumTorus.pk (S.cellNum i) q) m μ) *
          ((((2 * Blocks.half S.L i + 1 : ℕ) : ℂ) ^ 4)⁻¹ *
            TorusFourier.hat (fun z ↦ A (μ, Site.cast (S.nn_half_cellNum hi) z))
              (MomentumTorus.Phi (Blocks.half S.L i) (S.cellNum i) q m)) := by
  rw [← (MomentumTorus.average_symbols _ _ 0 (fun ν z ↦ A (ν, Site.cast (S.nn_half_cellNum hi) z))
    q μ).2, bondTransform]
  congr 1
  funext y
  exact S.levelAverage_complex_apply hi A (μ, y)

end Scales

end CoreLean.WilsonLoop
