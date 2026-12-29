module

public import CoreLean.BlockPaths
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.RangeMul
public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.Core.ScaleSite

/-!
# The straight average of the `1`-forms over the blocks, and the block mean of the `0`-forms

At the trivial configuration the linear part `Q(id)` of the average (Core
`prop:relative-average`(v), `eq:straight-average`) is the *straight average*: on a bond `c` of the
coarse lattice, the mean over the points `x` of the block `B^1(c_-)` of the means of the form along
the straight paths `[x, x + L e_μ]`; and `Q'(id)` (`eq:block-average`) is the mean of a `0`-form
over the block.  This file defines both on any pair of lattices whose blocks are cubes of side
`2r + 1` around the images `ι(y)` of the coarse sites, for forms with values in any real vector
space, and proves the two identities on which the averages of higher order rest:

* `Q(id) d = (2r + 1)⁻¹ d Q'(id)` (Core `prop:relative-average`(iv) at `𝐔 = id`, read with the
  spacing of the fine lattice), and
* the straight averages compose: `Q_{2r₁+1}(id) Q_{2r₂+1}(id) = Q_{(2r₁+1)(2r₂+1)}(id)`, so that
  `Q_n(id)` is the straight average over the blocks of order `n` (Core `prop:momentum-space`(i)).

## Main definitions

* `CoreLean.WilsonLoop.IsScaling k ι`: `ι` maps integer offsets to `k` times themselves,
  `ι(y + w) = ι(y) + k w`; such are `scaleSite L` (`isScaling_scaleSite`) and the casts.
* `CoreLean.WilsonLoop.blockLineAverage E r ι`: the straight average `Q(id)` from the `1`-forms of
  the fine lattice with values in `E` to those of the coarse lattice, a real linear map.
* `CoreLean.WilsonLoop.blockMean E r ι`: the block mean `Q'(id)` of the `0`-forms.
* `CoreLean.WilsonLoop.formCast E h`: the transport of the `1`-forms along an equality of sizes.

## Main statements

* `blockLineAverage_bondGradient`: `Q(id) dλ = (2r + 1)⁻¹ d Q'(id) λ`.
* `blockLineAverage_blockLineAverage`: the composition of two straight averages is the straight
  average over the product blocks.
* `blockLineAverage_formCast`, `bondGradient_comp_cast`, `norm_formCast`: the straight average, the
  gradient and the supremum norm under a transport.

## Implementation notes

The points of the block of `y` are `ι(y) + offP r x` for `x : Pts r`, the offsets `x - r` of
upstream's `BlockPaths`, and the straight path from such a point is
`ι(y) + offP r x + t e_μ`, `t < 2r + 1`, as in upstream's line sums `RelativeAverage.TsumL`.  The
normalisation is that of the Core's `Q`: the mean, `(2r + 1)⁻⁵` times the sum over the block and
the line.

## References

* Core `prop:relative-average`(iv), (v), `eq:straight-average`, `eq:block-average`,
  `def:relative-average-order`, `prop:momentum-space`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths BlockPaths

variable {m n : ℕ}

/-! ### Maps which scale the offsets -/

/-- **`ι` scales the integer offsets by `k`**: `ι(y + Σ_σ w_σ e_σ) = ι(y) + Σ_σ k w_σ e_σ`.  The
inclusion `y ↦ L y` of a lattice in its refinement scales them by `L` (`isScaling_scaleSite`). -/
def IsScaling (k : ℤ) (ι : Site m → Site n) : Prop :=
  ∀ z (w : Fin 4 → ℤ), ι (ofs z w) = ofs (ι z) (k • w)

theorem IsScaling.comp {k₁ k₂ : ℤ} {n₁ : ℕ} {ι₁ : Site m → Site n₁} {ι₂ : Site n₁ → Site n}
    (h₂ : IsScaling k₂ ι₂) (h₁ : IsScaling k₁ ι₁) : IsScaling (k₂ * k₁) (ι₂ ∘ ι₁) := fun z w ↦ by
  simp only [Function.comp_apply, h₁ z w, h₂ _ (k₁ • w), smul_smul]

theorem isScaling_cast {n' : ℕ} (h : n = n') : IsScaling 1 (Site.cast h) := by
  subst h
  exact fun z w ↦ by simp

/-- The inclusion `y ↦ L y` of the lattice with `m` sites per side in the lattice with `L m`
sites per side scales the offsets by `L`. -/
theorem isScaling_scaleSite [NeZero m] (L : ℕ) : IsScaling L (scaleSite (n := m) L) :=
  scaleSite_ofs L

/-- The site `ι(y) + e_μ` of a coarse neighbour: `ι(y + e_μ) = ι(y) + k e_μ`. -/
theorem IsScaling.apply_add_unit {k : ℤ} {ι : Site m → Site n} (h : IsScaling k ι) (y : Site m)
    (μ : Fin 4) : ι (y + unit m μ) = ι y + k • unit n μ := by
  have e : y + unit m μ = ofs y (Pi.single μ 1) := by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; simp [ofs, unit]
    · simp [ofs, unit, Pi.single_eq_of_ne hσ]
  rw [e, h]
  funext σ
  by_cases hσ : σ = μ
  · subst hσ; simp [ofs, unit]
  · simp [ofs, unit, Pi.single_eq_of_ne hσ]

/-! ### The straight average and the block mean -/

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- **The straight average `Q(id)`** (Core `eq:straight-average` at `𝐔 = id`,
`prop:relative-average`(v)): for a `1`-form `A` of the fine lattice with values in `E`,
`(Q A)(μ, y)` is the mean over the points `x` of the cube of side `n = 2r + 1` around `ι(y)` of the
means of `A` along the straight paths of `n` bonds from `x` in the direction `μ`,
`n⁻⁵ Σ_x Σ_{t < n} A(μ, x + t e_μ)`. -/
def blockLineAverage (r : ℕ) (ι : Site m → Site n) :
    (Fin 4 × Site n → E) →ₗ[ℝ] (Fin 4 × Site m → E) where
  toFun A b := ((((2 * r + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) •
    ∑ x : Pts r, ∑ t ∈ range (2 * r + 1), A (b.1, ofs (ι b.2) (offP r x) + t • unit n b.1)
  map_add' A A' := by
    funext b
    simp only [Pi.add_apply, sum_add_distrib, smul_add]
  map_smul' c A := by
    funext b
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sum, smul_comm c]

/-- **The block mean `Q'(id)`** (Core `eq:block-average` at `𝐔 = id`): for a `0`-form `λ` of the
fine lattice, `(Q' λ)(y)` is the mean of `λ` over the cube of side `2r + 1` around `ι(y)`. -/
def blockMean (r : ℕ) (ι : Site m → Site n) : (Site n → E) →ₗ[ℝ] (Site m → E) where
  toFun l y := ((((2 * r + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • ∑ x : Pts r, l (ofs (ι y) (offP r x))
  map_add' l l' := by
    funext y
    simp only [Pi.add_apply, sum_add_distrib, smul_add]
  map_smul' c l := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, ← smul_sum, smul_comm c]

variable {E}

theorem blockLineAverage_apply (r : ℕ) (ι : Site m → Site n) (A : Fin 4 × Site n → E)
    (b : Fin 4 × Site m) :
    blockLineAverage E r ι A b = ((((2 * r + 1 : ℕ) : ℝ) ^ 5)⁻¹ : ℝ) •
      ∑ x : Pts r, ∑ t ∈ range (2 * r + 1), A (b.1, ofs (ι b.2) (offP r x) + t • unit n b.1) :=
  rfl

theorem blockMean_apply (r : ℕ) (ι : Site m → Site n) (l : Site n → E) (y : Site m) :
    blockMean E r ι l y =
      ((((2 * r + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • ∑ x : Pts r, l (ofs (ι y) (offP r x)) :=
  rfl

/-- **The straight average acts on each component alike**: `φ ∘ Q A = Q (φ ∘ A)` for a real
linear `φ`. -/
theorem comp_blockLineAverage {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F) (r : ℕ)
    (ι : Site m → Site n) (A : Fin 4 × Site n → E) :
    φ ∘ blockLineAverage E r ι A = blockLineAverage F r ι (φ ∘ A) := by
  funext b
  simp [blockLineAverage_apply, map_sum]

/-- **`Q(id) d = n⁻¹ d Q'(id)`** (Core `prop:relative-average`(iv) at `𝐔 = id`, with the spacing of
the fine lattice): along each straight path of `n = 2r + 1` bonds the gradient telescopes to the
difference of `λ` at the ends, which are the points of the blocks of `c_+` and `c_-`. -/
theorem blockLineAverage_bondGradient {r : ℕ} {ι : Site m → Site n}
    (hι : IsScaling (2 * r + 1 : ℕ) ι) (l : Site n → E) :
    blockLineAverage E r ι (bondGradient E l) =
      ((((2 * r + 1 : ℕ) : ℝ))⁻¹ : ℝ) • bondGradient E (blockMean E r ι l) := by
  funext b
  simp only [blockLineAverage_apply, bondGradient_apply, Pi.smul_apply, blockMean_apply,
    ← smul_sub, smul_smul, ← sum_sub_distrib, ← mul_inv, ← pow_succ']
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  have e : ∀ t : ℕ, ofs (ι b.2) (offP r x) + t • unit n b.1 + Pi.single b.1 1 =
      ofs (ι b.2) (offP r x) + (t + 1) • unit n b.1 := fun t ↦ by
    rw [succ_nsmul, add_assoc]; rfl
  simp only [e]
  rw [sum_range_sub (fun t ↦ l (ofs (ι b.2) (offP r x) + t • unit n b.1)), zero_smul, add_zero,
    show b.2 + Pi.single b.1 1 = b.2 + unit m b.1 from rfl, hι.apply_add_unit, ofs, ofs,
    natCast_zsmul, add_right_comm]

/-! ### The blocks of side `1` and the transport along an equality of sizes -/

/-- Upstream's `LatticePaths.ofs_zero` without its needless `[NeZero n]`. -/
private theorem ofs_zero_eq {p : ℕ} (z : Site p) : ofs z 0 = z :=
  funext fun σ ↦ by simp [ofs]

/-- **The blocks of side `1`**: the straight average over the cubes of side `1` is the pull-back
along `ι`, `(Q A)(μ, y) = A(μ, ι(y))`. -/
theorem blockLineAverage_zero_apply (ι : Site m → Site n) (A : Fin 4 × Site n → E)
    (b : Fin 4 × Site m) : blockLineAverage E 0 ι A b = A (b.1, ι b.2) := by
  have h0 : ∀ x : Pts 0, offP 0 x = 0 := fun x ↦ funext fun σ ↦ by
    simp [offP]
  simp [blockLineAverage_apply, h0, ofs_zero_eq]

variable (E) in
/-- **The transport of the `1`-forms along an equality `n = n'` of sizes**, the pull-back along the
transport of the sites back to the lattice with `n` sites per side. -/
def formCast {n' : ℕ} (h : n = n') : (Fin 4 × Site n → E) ≃ₗ[ℝ] (Fin 4 × Site n' → E) :=
  LinearEquiv.funCongrLeft ℝ E ((Equiv.refl _).prodCongr (Site.castEquiv h.symm))

@[simp]
theorem formCast_apply {n' : ℕ} (h : n = n') (A : Fin 4 × Site n → E) (b : Fin 4 × Site n') :
    formCast E h A b = A (b.1, b.2.cast h.symm) :=
  rfl

/-- The transport back is the inverse of the transport, so that `LinearEquiv.apply_symm_apply` and
`LinearEquiv.symm_apply_apply` cancel the two. -/
theorem formCast_symm {n' : ℕ} (h : n = n') : (formCast E h).symm = formCast E h.symm :=
  rfl

/-- The gradient of a transported function is the transported gradient. -/
theorem bondGradient_comp_cast {n' : ℕ} (h : n = n') (l : Site n → E) :
    bondGradient E (fun x : Site n' ↦ l (x.cast h.symm)) = formCast E h (bondGradient E l) := by
  subst h
  rfl

/-- The supremum norm of the `1`-forms does not see a transport. -/
@[simp]
theorem norm_formCast {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {n' : ℕ} [NeZero n]
    [NeZero n'] (h : n = n') (A : Fin 4 × Site n → F) : ‖formCast F h A‖ = ‖A‖ := by
  subst h
  rfl

/-- The straight average of a transported form is the straight average around the sites transported
back. -/
theorem blockLineAverage_formCast {n' r : ℕ} (h : n = n') (ι : Site m → Site n')
    (A : Fin 4 × Site n → E) :
    blockLineAverage E r ι (formCast E h A) = blockLineAverage E r (Site.cast h.symm ∘ ι) A := by
  subst h
  rfl

/-! ### The composition of straight averages -/

/-- **The cube of side `L₂(2r₁ + 1)` splits into `(2r₁ + 1)⁴` cubes of side `L₂ = 2r₂ + 1`**: the
offsets `x - r₃`, `r₃ = L₂ r₁ + r₂`, are the sums `L₂(x₁ - r₁) + (x₂ - r₂)` (balanced digits). -/
private theorem sum_pts_offP {M : Type*} [AddCommMonoid M] (r₁ r₂ : ℕ) (g : (Fin 4 → ℤ) → M) :
    ∑ x : Pts ((2 * r₂ + 1) * r₁ + r₂), g (offP _ x) =
      ∑ x₁ : Pts r₁, ∑ x₂ : Pts r₂, g ((2 * r₂ + 1 : ℤ) • offP r₁ x₁ + offP r₂ x₂) := by
  have h : (2 * r₁ + 1) * (2 * r₂ + 1) = 2 * ((2 * r₂ + 1) * r₁ + r₂) + 1 := by ring
  let e : Fin (2 * r₁ + 1) × Fin (2 * r₂ + 1) ≃ Fin (2 * ((2 * r₂ + 1) * r₁ + r₂) + 1) :=
    finProdFinEquiv.trans (finCongr h)
  let E : Pts r₁ × Pts r₂ ≃ Pts ((2 * r₂ + 1) * r₁ + r₂) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl _) e)
  rw [← Fintype.sum_prod_type', ← E.sum_comp]
  refine Fintype.sum_congr _ _ fun p ↦ congrArg g (funext fun σ ↦ ?_)
  simp only [E, e, offP, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, Equiv.arrowProdEquivProdArrow_symm_apply, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]
  push_cast
  ring

/-- A point moved by `t` steps in the direction `μ` is an offset point.  This and
`ofs_ofs_eq` are upstream's `LatticePaths.ofs_add_single` and `LatticePaths.ofs_ofs` without
their needless `[NeZero n]`. -/
private theorem ofs_add_nsmul_unit {p : ℕ} (z : Site p) (w : Fin 4 → ℤ) (μ : Fin 4) (t : ℕ) :
    ofs z w + t • unit p μ = ofs z (w + Pi.single μ (t : ℤ)) := by
  funext σ
  by_cases hσ : σ = μ
  · subst hσ; simp [ofs, unit, add_assoc]
  · simp [ofs, unit, Pi.single_eq_of_ne hσ]

private theorem ofs_ofs_eq {p : ℕ} (z : Site p) (v w : Fin 4 → ℤ) :
    ofs (ofs z v) w = ofs z (v + w) := by
  funext σ
  simp [ofs, add_assoc]

/-- The sums over the cube of side `(2r₁ + 1)(2r₂ + 1)` and its straight paths split into the sums
over the cubes and the paths of the two sides. -/
private theorem sum_pts_range_offP {M : Type*} [AddCommMonoid M] (r₁ r₂ : ℕ) (μ : Fin 4)
    (f : (Fin 4 → ℤ) → M) :
    ∑ x : Pts ((2 * r₂ + 1) * r₁ + r₂), ∑ t ∈ range (2 * ((2 * r₂ + 1) * r₁ + r₂) + 1),
        f (offP _ x + Pi.single μ (t : ℤ)) =
      ∑ x₁ : Pts r₁, ∑ t₁ ∈ range (2 * r₁ + 1), ∑ x₂ : Pts r₂, ∑ t₂ ∈ range (2 * r₂ + 1),
        f (((2 * r₂ + 1 : ℕ) : ℤ) • (offP r₁ x₁ + Pi.single μ (t₁ : ℤ)) + offP r₂ x₂ +
          Pi.single μ (t₂ : ℤ)) := by
  have hL : 2 * ((2 * r₂ + 1) * r₁ + r₂) + 1 = (2 * r₁ + 1) * (2 * r₂ + 1) := by ring
  have e : ∀ x : Pts ((2 * r₂ + 1) * r₁ + r₂),
      ∑ t ∈ range (2 * ((2 * r₂ + 1) * r₁ + r₂) + 1), f (offP _ x + Pi.single μ (t : ℤ)) =
        ∑ t ∈ range ((2 * r₁ + 1) * (2 * r₂ + 1)), f (offP _ x + Pi.single μ (t : ℤ)) :=
    fun x ↦ by rw [hL]
  rw [sum_congr rfl fun x _ ↦ e x]
  refine (sum_pts_offP r₁ r₂ fun w ↦
    ∑ t ∈ range ((2 * r₁ + 1) * (2 * r₂ + 1)), f (w + Pi.single μ (t : ℤ))).trans ?_
  refine sum_congr rfl fun x₁ _ ↦ ?_
  simp_rw [sum_range_mul_eq_sum_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t₁ _ ↦ sum_congr rfl fun x₂ _ ↦ sum_congr rfl fun t₂ _ ↦ congrArg f ?_
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    push_cast
    ring
  · simp [Pi.single_eq_of_ne hσ]

variable {n₁ : ℕ}

/-- **The straight averages compose** (Core `prop:momentum-space`(i), `def:relative-average-order`
at `𝐔 = id`): if the fine map `ι₂` scales the offsets by `L₂ = 2r₂ + 1`, the straight average over
the blocks of side `2r₁ + 1` of the straight average over those of side `L₂` is the straight
average over the blocks of side `(2r₁ + 1) L₂` around the images `ι₂(ι₁(y))`. -/
theorem blockLineAverage_blockLineAverage {r₁ r₂ : ℕ} {ι₁ : Site m → Site n₁}
    {ι₂ : Site n₁ → Site n} (h₂ : IsScaling (2 * r₂ + 1 : ℕ) ι₂) (A : Fin 4 × Site n → E) :
    blockLineAverage E r₁ ι₁ (blockLineAverage E r₂ ι₂ A) =
      blockLineAverage E ((2 * r₂ + 1) * r₁ + r₂) (ι₂ ∘ ι₁) A := by
  funext b
  simp only [blockLineAverage_apply, ofs_add_nsmul_unit, h₂ _, ofs_ofs_eq, Function.comp_apply]
  rw [sum_pts_range_offP r₁ r₂ b.1 fun w ↦ A (b.1, ofs (ι₂ (ι₁ b.2)) w)]
  have hL : ((2 * ((2 * r₂ + 1) * r₁ + r₂) + 1 : ℕ) : ℝ) =
      ((2 * r₁ + 1 : ℕ) : ℝ) * ((2 * r₂ + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [hL, mul_pow, mul_inv, smul_sum, smul_smul, add_assoc]

end CoreLean.WilsonLoop
