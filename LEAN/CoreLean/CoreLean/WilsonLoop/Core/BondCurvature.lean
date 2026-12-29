module

public import CoreLean.WilsonLoop.Core.MomentumSymbolsAPI
public import CoreLean.WilsonLoop.Core.PolarisationFourier
public import CoreLean.WilsonLoop.Lattice.SitePeriodic
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# The curvature of the fields on the bonds of the torus, and the closed fields

For a field `A` on the positive bonds of the torus `(ℤ/n)^d`, with values in an additive group,
the curvature `(∂A)_{μν}(x) = (A_ν(x + e_μ) - A_ν(x)) - (A_μ(x + e_ν) - A_μ(x))` is the sum of `A`
around the plaquette at `x` in the plane `(μ, ν)` (Core `prop:momentum-space`; the circulations
of Supplement `S-eq:plaquette-average`).  The gradients `dλ` (`bondGradient`) have the curvature
zero.  This file proves the converse on the torus `(ℤ/K)^4` for the fields without zero mode with
values in a finite-dimensional real vector space, a discrete Poincaré lemma: **a field with the
curvature zero and the mean zero in every direction is a gradient**; so two fields with the same
curvature and the same means differ by a gradient (the step "The gauge parameter" of the proof of
Supplement `S-lem:top-taylor`, where the modes of the difference lie at the aliases `p + l ≠ 0` of
a momentum `p ≠ 0`).  It also defines the energy `⟨∂A, ∂A⟩ = Σ_x ½ Σ_{μν} ‖(∂A)_{μν}(x)‖²` and
proves that its minimisers on a convex set have the same curvature (the parallelogram argument of
Supplement `S-lem:alias-summability`(i)).

## Main definitions

* `CoreLean.WilsonLoop.bondCurvature A μ ν x`: the curvature `(∂A)_{μν}(x)`.
* `CoreLean.WilsonLoop.curvatureEnergy A`: `⟨∂A, ∂A⟩ = Σ_x ½ Σ_{μν} ‖(∂A)_{μν}(x)‖²`, in the units
  of the lattice, for a field with values in a real inner product space.

## Main statements

* `bondCurvature_fwdDiff`, `bondCurvature_bondGradient`: the gradients have the curvature zero,
  in the first form for any additive commutative group; `bondGradient_smul`: the
  gradient commutes with the scalars of every action, for instance the complex ones.
* `curvatureEnergy_add_add_sub`: the parallelogram identity of the energy;
  `bondCurvature_eq_of_isMinOn`: **two minimisers of the energy on a convex set have the same
  curvature** (Supplement `S-lem:alias-summability`(i), its last assertion).
* `MomentumMinimal.eq_smul_of_forall_mul_eq`: a vector `W` with `v ∧ W = 0`, `v ≠ 0`, is a
  multiple of `v`.
* `hat_bondCurvature`: the transform of the curvature is `v_μ(θ) Ǎ_ν(θ) - v_ν(θ) Ǎ_μ(θ)`, with the
  symbol `v(θ) = (e^{iθ_μ} - 1)_μ` of the gradient.
* `bondCurvature_comp`, `bondGradient_comp`: the curvature and the gradient commute with the
  additive maps of the values.
* `bondGradient_eq_zero_iff`: the kernel of the gradient is the constants.
* `exists_eq_bondGradient_iff`: **the discrete Poincaré lemma**: a field on `(ℤ/K)^4` with values
  in a finite-dimensional real vector space is a gradient iff its curvature vanishes and its sum
  over the bonds of each direction vanishes;
  `exists_eq_add_bondGradient_of_bondCurvature_eq`: two fields with the same curvature and the same
  sums differ by a gradient.

## Implementation notes

The Poincaré lemma is proved on the transforms: for `θ ≠ 0` the symbol `v(θ)` does not vanish
(`MomentumSymbols.Del0_pos`), and a vector `W` with `v_μ W_ν = v_ν W_μ` is `⟨v, W⟩/|v|² · v`; at
`θ = 0` the transform of the field is its sum, which vanishes by hypothesis.  This gives the
complex fields (`exists_eq_bondGradient_of_bondCurvature_eq_zero_complex`); the real fields are the
real parts, and the fields with values in a finite-dimensional real space are read in the
coordinates of a basis.  The statement is on `(ℤ/K)^4`, the torus of `bondTransform`; the
curvature and the energy are defined on every torus `(ℤ/n)^d`, and the Poincaré lemma holds there
too, by the same proof, once the transform is set up on `(ℤ/n)^d`.

## References

* Supplement `S-lem:alias-summability`(i), the proof of `S-lem:top-taylor` ("The gauge
  parameter"), `S-lem:level-sums` ("Gradients and transversality").
* Core `prop:momentum-space`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.MomentumMinimal

/-- **A vector in the kernel of the wedge with `v ≠ 0` is a multiple of `v`**:
if `v_μ W_ν = v_ν W_μ` for all `μ, ν`, then `W = (⟨v, W⟩/|v|²) v`. -/
theorem eq_smul_of_forall_mul_eq {v W : Fin 4 → ℂ} (hv : 0 < nsq v)
    (h : ∀ μ ν, v μ * W ν = v ν * W μ) :
    W = (ip v W / (nsq v : ℂ)) • v := by
  have hv' : (nsq v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  funext ν
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hv', ip,
    nsq, sum_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  linear_combination (starRingEnd ℂ (v μ)) * h μ ν

end CoreLean.MomentumMinimal

namespace CoreLean.WilsonLoop

/-! ### The curvature -/

section Curvature

variable {d n : ℕ} {M : Type*} [AddCommGroup M]

/-- **The curvature of a field on the bonds** of the torus `(ℤ/n)^d`:
`(∂A)_{μν}(x) = (A_ν(x + e_μ) - A_ν(x)) - (A_μ(x + e_ν) - A_μ(x))`, the sum of `A` around the
plaquette at `x` in the plane `(μ, ν)` (Core `prop:momentum-space`, Supplement
`S-eq:plaquette-average`). -/
def bondCurvature (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d) (x : Fin d → ZMod n) : M :=
  (A (ν, x + Pi.single μ 1) - A (ν, x)) - (A (μ, x + Pi.single ν 1) - A (μ, x))

theorem bondCurvature_apply (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d)
    (x : Fin d → ZMod n) :
    bondCurvature A μ ν x =
      (A (ν, x + Pi.single μ 1) - A (ν, x)) - (A (μ, x + Pi.single ν 1) - A (μ, x)) :=
  rfl

@[simp]
theorem bondCurvature_zero : bondCurvature (0 : Fin d × (Fin d → ZMod n) → M) = 0 := by
  ext μ ν x
  simp [bondCurvature]

theorem bondCurvature_add (A B : Fin d × (Fin d → ZMod n) → M) :
    bondCurvature (A + B) = bondCurvature A + bondCurvature B := by
  ext μ ν x
  simp only [bondCurvature, Pi.add_apply]
  abel

theorem bondCurvature_sub (A B : Fin d × (Fin d → ZMod n) → M) :
    bondCurvature (A - B) = bondCurvature A - bondCurvature B := by
  ext μ ν x
  simp only [bondCurvature, Pi.sub_apply]
  abel

theorem bondCurvature_smul {R : Type*} [Monoid R] [DistribMulAction R M] (a : R)
    (A : Fin d × (Fin d → ZMod n) → M) : bondCurvature (a • A) = a • bondCurvature A := by
  ext μ ν x
  simp only [bondCurvature, Pi.smul_apply, smul_sub]

/-- The curvature is antisymmetric in the plane: `(∂A)_{νμ} = -(∂A)_{μν}`. -/
theorem bondCurvature_swap (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d)
    (x : Fin d → ZMod n) : bondCurvature A ν μ x = -bondCurvature A μ ν x := by
  simp only [bondCurvature_apply]
  abel

/-- The curvature vanishes on the degenerate planes: `(∂A)_{μμ} = 0`. -/
@[simp]
theorem bondCurvature_self (A : Fin d × (Fin d → ZMod n) → M) (μ : Fin d)
    (x : Fin d → ZMod n) : bondCurvature A μ μ x = 0 := by
  simp only [bondCurvature_apply, sub_self]

/-- The gradient is Mathlib's forward difference along the bond. The forward difference needs no
scalars, so the additive statements are made for it. -/
theorem bondGradient_eq_fwdDiff [Module ℝ M] (l : (Fin d → ZMod n) → M) :
    bondGradient M l = fun b ↦ fwdDiff (Pi.single b.1 1) l b.2 :=
  rfl

/-- Forward differences have zero curvature in any additive commutative group
(Core `lem:unit-form-trivial`). Both orders of the two steps have the same endpoint. -/
theorem bondCurvature_fwdDiff (φ : (Fin d → ZMod n) → M) :
    bondCurvature (fun b : Fin d × (Fin d → ZMod n) ↦ fwdDiff (Pi.single b.1 1) φ b.2) = 0 := by
  funext μ ν x
  simp only [bondCurvature, fwdDiff, Pi.zero_apply, add_right_comm x]
  abel

/-- **The gradients have the curvature zero**: `∂(dλ) = 0`, the two paths from `x` to
`x + e_μ + e_ν` having the same ends. -/
@[simp]
theorem bondCurvature_bondGradient [Module ℝ M] (l : (Fin d → ZMod n) → M) :
    bondCurvature (bondGradient M l) = 0 := by
  rw [bondGradient_eq_fwdDiff, bondCurvature_fwdDiff]

/-- The gradient commutes with the scalars of every action on the values, not only the real ones
(`bondGradient` is `ℝ`-linear by definition): `d(aλ) = a dλ`, for instance for `a ∈ ℂ`. -/
theorem bondGradient_smul [Module ℝ M] {R : Type*} [Monoid R] [DistribMulAction R M] (a : R)
    (l : (Fin d → ZMod n) → M) : bondGradient M (a • l) = a • bondGradient M l := by
  ext b
  simp only [bondGradient_apply, Pi.smul_apply, smul_sub]

/-- **The curvature commutes with the additive maps of the values**: `∂(f ∘ A) = f ∘ ∂A`. -/
theorem bondCurvature_comp {N F : Type*} [AddCommGroup N] [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (A : Fin d × (Fin d → ZMod n) → M) (μ ν : Fin d) (x : Fin d → ZMod n) :
    bondCurvature (fun b ↦ f (A b)) μ ν x = f (bondCurvature A μ ν x) := by
  simp only [bondCurvature, map_sub]

/-- **The gradient commutes with the additive maps of the values**: `d(f ∘ λ) = f ∘ dλ`. -/
theorem bondGradient_comp [Module ℝ M] {N F : Type*} [AddCommGroup N] [Module ℝ N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (l : (Fin d → ZMod n) → M) (b : Fin d × (Fin d → ZMod n)) :
    bondGradient N (fun x ↦ f (l x)) b = f (bondGradient M l b) := by
  simp only [bondGradient_apply, map_sub]

/-- **The gradient of a function on a torus vanishes exactly at the constants**
(`eq_of_periodic_single`). -/
theorem bondGradient_eq_zero_iff [Module ℝ M] {l : (Fin d → ZMod n) → M} :
    bondGradient M l = 0 ↔ ∀ x y, l x = l y := by
  refine ⟨fun h ↦ eq_of_periodic_single fun μ x ↦ ?_, fun h ↦ ?_⟩
  · have e := congrFun h (μ, x)
    rwa [bondGradient_apply, Pi.zero_apply, sub_eq_zero] at e
  · funext b
    rw [bondGradient_apply, h (b.2 + _) b.2, sub_self, Pi.zero_apply]

end Curvature

/-! ### The energy and its minimisers -/

section Energy

variable {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The energy `⟨∂A, ∂A⟩`** of a field on the bonds of the torus `(ℤ/n)^d`:
`Σ_x ½ Σ_{μν} ‖(∂A)_{μν}(x)‖² = Σ_x Σ_{μ<ν} ‖(∂A)_{μν}(x)‖²`, in the units of the lattice (Core
`prop:momentum-space`(iv), Supplement `S-lem:alias-summability`; upstream's
`MomentumTorus.energy0` is `L^{-2k}` times it, `MomentumTorus.energy0_cast` in
`Core/FineMinimiser.lean`). -/
def curvatureEnergy (A : Fin d × (Fin d → ZMod n) → E) : ℝ :=
  ∑ x, 1 / 2 * ∑ μ, ∑ ν, ‖bondCurvature A μ ν x‖ ^ 2

omit [InnerProductSpace ℝ E] in
theorem curvatureEnergy_nonneg (A : Fin d × (Fin d → ZMod n) → E) : 0 ≤ curvatureEnergy A :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) <|
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

omit [InnerProductSpace ℝ E] in
/-- The energy vanishes exactly at the fields with the curvature zero. -/
theorem curvatureEnergy_eq_zero_iff {A : Fin d × (Fin d → ZMod n) → E} :
    curvatureEnergy A = 0 ↔ bondCurvature A = 0 := by
  have h2 (x : Fin d → ZMod n) (μ : Fin d) : 0 ≤ ∑ ν, ‖bondCurvature A μ ν x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 (x : Fin d → ZMod n) : 0 ≤ 1 / 2 * ∑ μ, ∑ ν, ‖bondCurvature A μ ν x‖ ^ 2 :=
    mul_nonneg (by norm_num) (sum_nonneg fun μ _ ↦ h2 x μ)
  rw [curvatureEnergy, sum_eq_zero_iff_of_nonneg fun x _ ↦ h1 x]
  constructor
  · intro h
    ext μ ν x
    have hx := h x (mem_univ _)
    rw [mul_eq_zero, sum_eq_zero_iff_of_nonneg fun μ _ ↦ h2 x μ] at hx
    have hx := (hx.resolve_left (by norm_num)) μ (mem_univ _)
    rw [sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hx
    simpa using hx ν (mem_univ _)
  · intro h x _
    simp [h]

/-- The energy is quadratic: `⟨∂(aA), ∂(aA)⟩ = a² ⟨∂A, ∂A⟩`. -/
theorem curvatureEnergy_smul (a : ℝ) (A : Fin d × (Fin d → ZMod n) → E) :
    curvatureEnergy (a • A) = a ^ 2 * curvatureEnergy A := by
  simp only [curvatureEnergy, bondCurvature_smul, Pi.smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- **The parallelogram identity** of the energy:
`⟨∂(A + B), ∂(A + B)⟩ + ⟨∂(A - B), ∂(A - B)⟩ = 2 (⟨∂A, ∂A⟩ + ⟨∂B, ∂B⟩)`. -/
theorem curvatureEnergy_add_add_sub (A B : Fin d × (Fin d → ZMod n) → E) :
    curvatureEnergy (A + B) + curvatureEnergy (A - B) =
      2 * (curvatureEnergy A + curvatureEnergy B) := by
  simp only [curvatureEnergy, bondCurvature_add, bondCurvature_sub, Pi.add_apply, Pi.sub_apply,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  have := parallelogram_law_with_norm ℝ (bondCurvature A μ ν x) (bondCurvature B μ ν x)
  nlinarith [this]

/-- **Two minimisers of the energy on a convex set have the same curvature** (Supplement
`S-lem:alias-summability`(i), its last assertion, for the constraint `Q_k A = B`): the midpoint
`½(A₁ + A₂)` is admissible, and the parallelogram identity gives
`¼ ⟨∂(A₁ - A₂), ∂(A₁ - A₂)⟩ ≤ m - m = 0`. -/
theorem bondCurvature_eq_of_isMinOn {s : Set (Fin d × (Fin d → ZMod n) → E)} (hs : Convex ℝ s)
    {A₁ A₂ : Fin d × (Fin d → ZMod n) → E} (h₁ : A₁ ∈ s) (h₂ : A₂ ∈ s)
    (hA₁ : IsMinOn curvatureEnergy s A₁) (hA₂ : IsMinOn curvatureEnergy s A₂) :
    bondCurvature A₁ = bondCurvature A₂ := by
  have hm : (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂ ∈ s :=
    hs h₁ h₂ (by norm_num) (by norm_num) (by norm_num)
  have e1 := hA₁ hm
  have e2 := hA₁ h₂
  have e3 := hA₂ h₁
  simp only [Set.mem_ofPred_eq] at e1 e2 e3
  have hp := curvatureEnergy_add_add_sub ((1 / 2 : ℝ) • A₁) ((1 / 2 : ℝ) • A₂)
  rw [curvatureEnergy_smul, curvatureEnergy_smul, ← smul_sub, curvatureEnergy_smul] at hp
  have h0 : curvatureEnergy (A₁ - A₂) = 0 :=
    le_antisymm (by nlinarith [curvatureEnergy_nonneg (A₁ - A₂)]) (curvatureEnergy_nonneg _)
  rw [curvatureEnergy_eq_zero_iff, bondCurvature_sub, sub_eq_zero] at h0
  exact h0

end Energy

/-! ### The discrete Poincaré lemma on `(ℤ/K)^4` -/

section Poincare

variable {K : ℕ} [NeZero K]

/-- **The transform of the curvature** (Supplement `S-lem:level-sums`, "Gradients and
transversality"): `(∂A)ˇ_{μν}(θ) = v_μ(θ) Ǎ_ν(θ) - v_ν(θ) Ǎ_μ(θ)`, with the symbol
`v_μ(θ) = e^{iθ_μ} - 1` of the gradient (`gradientSymbol`). -/
theorem hat_bondCurvature (A : Fin 4 × Site K → ℂ) (μ ν : Fin 4) (θ : Site K) :
    TorusFourier.hat (bondCurvature A μ ν) θ =
      gradientSymbol (planeWave θ) μ * bondTransform A θ ν -
        gradientSymbol (planeWave θ) ν * bondTransform A θ μ := by
  have h : bondCurvature A μ ν = fun x ↦
      ((fun y ↦ (fun y ↦ A (ν, y)) (y + Pi.single μ 1)) x - A (ν, x)) -
        ((fun y ↦ (fun y ↦ A (μ, y)) (y + Pi.single ν 1)) x - A (μ, x)) :=
    rfl
  simp only [h, TorusFourier.hat_sub]
  rw [TorusFourier.hat_shift (fun y ↦ A (ν, y)), TorusFourier.hat_shift (fun y ↦ A (μ, y))]
  simp only [gradientSymbol, planeWave_apply_eq_ch, bondTransform]
  ring

/-- The transform of a field at `θ = 0` is its sum over the bonds of each direction. -/
theorem bondTransform_zero (A : Fin 4 × Site K → ℂ) (μ : Fin 4) :
    bondTransform A 0 μ = ∑ x, A (μ, x) := by
  simp [bondTransform, TorusFourier.hat, TorusFourier.ch_zero_left]

/-- The symbol of the gradient vanishes only at `θ = 0`: `|v(θ)|² = Δ₀(θ) > 0` for `θ ≠ 0`. -/
theorem nsq_gradientSymbol_pos {θ : Site K} (hθ : θ ≠ 0) :
    0 < MomentumMinimal.nsq (gradientSymbol (planeWave θ)) := by
  rw [gradientSymbol_planeWave_eq_d1sym, MomentumSymbols.nsq_d1sym]
  exact MomentumSymbols.Del0_pos (abs_momentum_le θ) fun h ↦ hθ (momentum_eq_zero_iff.1 h)

/-- **The discrete Poincaré lemma on the torus, for the complex fields**: a complex field on the
bonds of `(ℤ/K)^4` whose curvature vanishes and whose sum over the bonds of each direction vanishes
is a gradient.  On the transforms, `v_μ(θ) Ǎ_ν(θ) = v_ν(θ) Ǎ_μ(θ)` makes `Ǎ(θ)` a multiple
`λ̌(θ) v(θ)` of the symbol of the gradient for `θ ≠ 0` (`MomentumMinimal.eq_smul_of_forall_mul_eq`),
and `Ǎ(0) = 0`; `λ` is the field of the transform `λ̌`. -/
theorem exists_eq_bondGradient_of_bondCurvature_eq_zero_complex {A : Fin 4 × Site K → ℂ}
    (hA : bondCurvature A = 0) (h0 : ∀ μ, ∑ x, A (μ, x) = 0) :
    ∃ l : Site K → ℂ, A = bondGradient ℂ l := by
  classical
  let ľ : Site K → ℂ := fun θ ↦
    if θ = 0 then 0 else MomentumMinimal.ip (gradientSymbol (planeWave θ)) (bondTransform A θ) /
      (MomentumMinimal.nsq (gradientSymbol (planeWave θ)) : ℂ)
  refine ⟨TorusFourier.inv ľ, bondTransformEquiv.injective (funext fun θ ↦ ?_)⟩
  rw [coe_bondTransformEquiv, bondTransform_bondGradient, TorusFourier.hat_inv]
  by_cases hθ : θ = 0
  · subst hθ
    funext μ
    simp [ľ, bondTransform_zero, h0]
  · have hc (μ ν : Fin 4) : gradientSymbol (planeWave θ) μ * bondTransform A θ ν =
        gradientSymbol (planeWave θ) ν * bondTransform A θ μ := by
      have := hat_bondCurvature A μ ν θ
      rw [hA] at this
      have h0' : TorusFourier.hat (0 : Site K → ℂ) θ = 0 := by simp [TorusFourier.hat]
      rw [Pi.zero_apply, Pi.zero_apply, h0', eq_comm, sub_eq_zero] at this
      exact this
    simp only [ľ, hθ, ite_false]
    exact MomentumMinimal.eq_smul_of_forall_mul_eq (nsq_gradientSymbol_pos hθ) hc

/-- **The discrete Poincaré lemma on the torus, for the real fields**: a real field on the bonds of
`(ℤ/K)^4` whose curvature and sums vanish is a gradient, the real part of the gradient of the
complex function of `exists_eq_bondGradient_of_bondCurvature_eq_zero_complex` for the field read
as a complex one. -/
theorem exists_eq_bondGradient_of_bondCurvature_eq_zero_real {A : Fin 4 × Site K → ℝ}
    (hA : bondCurvature A = 0) (h0 : ∀ μ, ∑ x, A (μ, x) = 0) :
    ∃ l : Site K → ℝ, A = bondGradient ℝ l := by
  obtain ⟨l, hl⟩ := exists_eq_bondGradient_of_bondCurvature_eq_zero_complex
    (A := fun b ↦ Complex.ofRealHom.toAddMonoidHom (A b))
    (funext fun μ ↦ funext fun ν ↦ funext fun x ↦
      (bondCurvature_comp _ A μ ν x).trans (by rw [hA]; simp))
    fun μ ↦ by simp [← Complex.ofReal_sum, h0]
  refine ⟨fun x ↦ Complex.reAddGroupHom (l x), funext fun b ↦ ?_⟩
  rw [bondGradient_comp, ← hl]
  simp

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **The discrete Poincaré lemma on the torus**: a field on the bonds of `(ℤ/K)^4` with values in
a finite-dimensional real vector space, whose curvature vanishes and whose sum over the bonds of
each direction vanishes, is a gradient; in the coordinates of a basis this is
`exists_eq_bondGradient_of_bondCurvature_eq_zero_real`.  (The statement holds on every torus
`(ℤ/n)^d`, by the same proof; the transforms of `bondTransform` are on `(ℤ/K)^4`.) -/
theorem exists_eq_bondGradient_of_bondCurvature_eq_zero [FiniteDimensional ℝ M]
    {A : Fin 4 × Site K → M} (hA : bondCurvature A = 0) (h0 : ∀ μ, ∑ x, A (μ, x) = 0) :
    ∃ l : Site K → M, A = bondGradient M l := by
  let b := Module.finBasis ℝ M
  have h (i : Fin (Module.finrank ℝ M)) :
      ∃ l : Site K → ℝ, (fun e ↦ b.coord i (A e)) = bondGradient ℝ l :=
    exists_eq_bondGradient_of_bondCurvature_eq_zero_real
      (funext fun μ ↦ funext fun ν ↦ funext fun x ↦
        (bondCurvature_comp (b.coord i) A μ ν x).trans (by rw [hA]; simp))
      fun μ ↦ by rw [← map_sum, h0, map_zero]
  choose l hl using h
  refine ⟨fun x ↦ ∑ i, l i x • b i, funext fun e ↦ ?_⟩
  have he (i : Fin (Module.finrank ℝ M)) : b.coord i (A e) = bondGradient ℝ (l i) e :=
    congrFun (hl i) e
  simp only [bondGradient_apply, ← sum_sub_distrib, ← sub_smul] at he ⊢
  conv_lhs => rw [← b.sum_repr (A e)]
  exact sum_congr rfl fun i _ ↦ by rw [← he i, Module.Basis.coord_apply]

/-- The sum of a gradient over the bonds of a direction vanishes, the translations of the torus
permuting its sites. -/
theorem sum_bondGradient (l : Site K → M) (μ : Fin 4) : ∑ x, bondGradient M l (μ, x) = 0 := by
  simp only [bondGradient_apply, sum_sub_distrib,
    Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) (fun x ↦ l (x + Pi.single μ 1)) l
      fun _ ↦ rfl, sub_self]

/-- **The discrete Poincaré lemma on the torus**, as an equivalence: a field on the bonds of
`(ℤ/K)^4` with values in a finite-dimensional real vector space is a gradient iff its curvature
vanishes and its sum over the bonds of each direction vanishes. -/
theorem exists_eq_bondGradient_iff [FiniteDimensional ℝ M] {A : Fin 4 × Site K → M} :
    (∃ l : Site K → M, A = bondGradient M l) ↔
      bondCurvature A = 0 ∧ ∀ μ, ∑ x, A (μ, x) = 0 := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨bondCurvature_bondGradient l, sum_bondGradient l⟩
  · exact fun h ↦ exists_eq_bondGradient_of_bondCurvature_eq_zero h.1 h.2

/-- **Two fields with the same curvature and the same sums differ by a gradient** (the proof of
Supplement `S-lem:top-taylor`, "The gauge parameter": there the modes of the difference lie at the
aliases `p + l ≠ 0`, so that its sums, its transform at `0`, vanish). -/
theorem exists_eq_add_bondGradient_of_bondCurvature_eq [FiniteDimensional ℝ M]
    {A A' : Fin 4 × Site K → M} (h : bondCurvature A' = bondCurvature A)
    (h0 : ∀ μ, ∑ x, A' (μ, x) = ∑ x, A (μ, x)) :
    ∃ l : Site K → M, A' = A + bondGradient M l := by
  obtain ⟨l, hl⟩ := exists_eq_bondGradient_of_bondCurvature_eq_zero
    (A := A' - A) (by rw [bondCurvature_sub, h, sub_self])
    fun μ ↦ by simp only [Pi.sub_apply, sum_sub_distrib, h0, sub_self]
  exact ⟨l, by rw [← hl, add_sub_cancel]⟩

end Poincare

end CoreLean.WilsonLoop
