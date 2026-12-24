/-
`lem:block-interpolation` of BALABAN_CORE.tex: bounds in `L²` from the bounds in the supremum norm of an operator and
of its transpose (the test of Schur). The forms are families, indexed by `ι`, of matrix-valued functions on a finite set
of sites; the supremum norm is the largest operator norm of the values, the `L²` norm is formed with the normalised
Hilbert–Schmidt norm `hs` and the weight `a₀⁴`, and the transpose is taken with respect to the pairing
`Σ_x Σ_ι ntr(λ_ι(x)λ'_ι(x))` (`eq:pairing`, the weight `a₀⁴` being common to the two sides).

The proof is the core's, in the coordinates of the matrix entries: the kernel of `T` in these coordinates
(`LinearMap.toMatrix'`) has row sums at most `N√N b` on `Y` (the argument with the phases of the kernel, whose values
have entries of modulus at most `1` and so operator norms at most `N`; an entry is at most `√N` times the operator norm),
the transposition of the matrix entries relates it to the kernel of `T^T` (`kernel_transpose`), whose row sums give the
column sums `N√N b'`, and the inequality of Cauchy–Schwarz gives `‖1_YTf‖₂² ≤ N³bb'‖f‖₂²`. (The core's constant is
`c_I² = 2²⁴N¹²`; the constant here, `N³`, is smaller.)

* `vec`, `unvec`, `Tc`: the coordinates; `opNorm_unvec_le`, `entry_le`;
* `ntr_mul_unit`, `ntr_unit_mul`, `kernel_transpose`, `row_bound`;
* `block_interpolation`; `ntr_conj_mul_self`, `transpose_norm_le`.
-/
module

public import CoreLean.OpNorm

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace BlockInterp

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- **The coordinates** of a form: its matrix entries. -/
def vec (f : ι → X → Mat) : X × ι × Fin N × Fin N → ℂ := fun j => f j.2.1 j.1 j.2.2.1 j.2.2.2

/-- The form with given coordinates. -/
def unvec (v : X × ι × Fin N × Fin N → ℂ) : ι → X → Mat := fun i y => Matrix.of fun r s => v (y, i, r, s)

lemma unvec_vec (f : ι → X → Mat) : unvec (vec f) = f := by
  funext i y; ext r s; rfl

/-- `unvec` as a linear map. -/
def unvecL : (X × ι × Fin N × Fin N → ℂ) →ₗ[ℂ] (ι → X → Mat) where
  toFun := unvec
  map_add' v w := by funext i y; ext r s; rfl
  map_smul' c v := by funext i y; ext r s; rfl

/-- `vec` as a linear map. -/
def vecL : (ι → X → Mat) →ₗ[ℂ] (X × ι × Fin N × Fin N → ℂ) where
  toFun := vec
  map_add' f g := by funext j; rfl
  map_smul' c f := by funext j; rfl

variable {X' ι' : Type*} [Fintype X'] [DecidableEq X'] [Fintype ι'] [DecidableEq ι']

/-- **An operator in the coordinates.** -/
def Tc (T : (ι' → X' → Mat) →ₗ[ℂ] (ι → X → Mat)) :
    (X' × ι' × Fin N × Fin N → ℂ) →ₗ[ℂ] (X × ι × Fin N × Fin N → ℂ) :=
  vecL ∘ₗ T ∘ₗ unvecL

/-- A matrix whose entries have modulus at most `1` has the operator norm at most `N`. -/
lemma opNorm_le_of_entries [NeZero N] (Z : Mat) (hZ : ∀ r s, ‖Z r s‖ ≤ 1) : ‖Z‖ ≤ N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := opNorm_le_sqrt_mul_hs Z
  have h2 : hs2 Z ≤ N := by
    rw [hs2_eq_sum]
    have : ∑ i, ∑ j, Complex.normSq (Z j i) ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [Complex.normSq_eq_norm_sq]
        have := hZ j i
        nlinarith [norm_nonneg (Z j i)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    calc (N : ℝ)⁻¹ * ∑ i, ∑ j, Complex.normSq (Z j i) ≤ (N : ℝ)⁻¹ * ((N : ℝ) * N) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = N := by field_simp
  have h3 : hs Z ≤ Real.sqrt N := Real.sqrt_le_sqrt h2
  calc ‖Z‖ ≤ Real.sqrt N * hs Z := h1
    _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = N := Real.mul_self_sqrt hN.le

/-- An entry is at most `√N` times the operator norm. -/
lemma entry_le [NeZero N] (Z : Mat) (p q : Fin N) : ‖Z p q‖ ≤ Real.sqrt N * ‖Z‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : Complex.normSq (Z p q) ≤ ∑ i, ∑ j, Complex.normSq (Z j i) := by
    have hq : Complex.normSq (Z p q) ≤ ∑ j, Complex.normSq (Z j q) :=
      Finset.single_le_sum (f := fun j => Complex.normSq (Z j q)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ p)
    exact hq.trans (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (Z j i))
      (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ q))
  have h2 : ∑ i, ∑ j, Complex.normSq (Z j i) = N * hs2 Z := by
    rw [hs2_eq_sum]; field_simp
  have h3 : hs2 Z ≤ ‖Z‖ ^ 2 := by
    rw [← hs_sq]
    exact pow_le_pow_left₀ (hs_nonneg Z) (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) Z) 2
  have h4 : ‖Z p q‖ ^ 2 ≤ (Real.sqrt N * ‖Z‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN.le, ← Complex.normSq_eq_norm_sq]
    calc Complex.normSq (Z p q) ≤ N * hs2 Z := h1.trans (le_of_eq h2)
      _ ≤ N * ‖Z‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hN.le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h4

/-- `ntr(A E_{qp}) = N⁻¹A_{pq}` for the matrix unit `E_{qp}`. -/
lemma ntr_mul_unit (A : Mat) (p q : Fin N) :
    ntr (A * Matrix.of fun r s => if r = q ∧ s = p then (1 : ℂ) else 0) = (N : ℂ)⁻¹ * A p q := by
  unfold ntr
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `ntr(E_{rs}B) = N⁻¹B_{sr}` for the matrix unit `E_{rs}`. -/
lemma ntr_unit_mul (B : Mat) (r s : Fin N) :
    ntr ((Matrix.of fun r' s' => if r' = r ∧ s' = s then (1 : ℂ) else 0) * B) = (N : ℂ)⁻¹ * B s r := by
  unfold ntr
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The transposition of the matrix indices of a coordinate. -/
def σ (j : X × ι × Fin N × Fin N) : X × ι × Fin N × Fin N := (j.1, j.2.1, j.2.2.2, j.2.2.1)

lemma σ_σ (j : X × ι × Fin N × Fin N) : σ (σ j) = j := rfl

lemma unvec_single (j₀ : X × ι × Fin N × Fin N) (i : ι) (y : X) :
    unvec (Pi.single j₀ (1 : ℂ)) i y =
      if y = j₀.1 ∧ i = j₀.2.1 then Matrix.of fun r s => if r = j₀.2.2.1 ∧ s = j₀.2.2.2 then (1 : ℂ) else 0
      else 0 := by
  ext r s
  simp only [unvec, Matrix.of_apply, Pi.single_apply]
  split_ifs with h1 h2 h3 h3 <;> simp_all [Prod.ext_iff]

/-- **The kernels of `T` and of its transpose**: `k_T(j, j') = k_{T^T}(σj', σj)`. -/
lemma kernel_transpose [NeZero N] (T : (ι' → X' → Mat) →ₗ[ℂ] (ι → X → Mat))
    (Tt : (ι → X → Mat) →ₗ[ℂ] (ι' → X' → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr (T f i x * φ i x) = ∑ x', ∑ i', ntr (f i' x' * Tt φ i' x'))
    (j : X × ι × Fin N × Fin N) (j' : X' × ι' × Fin N × Fin N) :
    LinearMap.toMatrix' (Tc T) j j' = LinearMap.toMatrix' (Tc Tt) (σ j') (σ j) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := hpair (unvec (Pi.single j' 1)) (unvec (Pi.single (σ j) 1))
  -- the left side
  have hL : ∑ x, ∑ i, ntr (T (unvec (Pi.single j' 1)) i x * unvec (Pi.single (σ j) 1) i x) =
      (N : ℂ)⁻¹ * LinearMap.toMatrix' (Tc T) j j' := by
    rw [Finset.sum_eq_single j.1, Finset.sum_eq_single j.2.1]
    · rw [unvec_single, if_pos ⟨rfl, rfl⟩]
      exact ntr_mul_unit _ _ _
    · intro i _ hi
      rw [unvec_single, if_neg (fun h' => hi h'.2), Matrix.mul_zero]
      simp [ntr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro x _ hx
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [unvec_single, if_neg (fun h' => hx h'.1), Matrix.mul_zero]
      simp [ntr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- the right side
  have hR : ∑ x', ∑ i', ntr (unvec (Pi.single j' 1) i' x' * Tt (unvec (Pi.single (σ j) 1)) i' x') =
      (N : ℂ)⁻¹ * LinearMap.toMatrix' (Tc Tt) (σ j') (σ j) := by
    rw [Finset.sum_eq_single j'.1, Finset.sum_eq_single j'.2.1]
    · rw [unvec_single, if_pos ⟨rfl, rfl⟩]
      exact ntr_unit_mul _ _ _
    · intro i _ hi
      rw [unvec_single, if_neg (fun h' => hi h'.2), Matrix.zero_mul]
      simp [ntr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro x _ hx
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [unvec_single, if_neg (fun h' => hx h'.1), Matrix.zero_mul]
      simp [ntr]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hL, hR] at h
  exact mul_left_cancel₀ (inv_ne_zero hN) h

open scoped Classical in
/-- **The row sums of the kernel** on `Y` are at most `√N(bN)`, by the bound of `T` in the supremum norm. -/
lemma row_bound [NeZero N] (T : (ι' → X' → Mat) →ₗ[ℂ] (ι → X → Mat)) (Y : Finset X) (Y' : Finset X') {b : ℝ}
    (hT : ∀ f M, (∀ i' x', ‖f i' x'‖ ≤ M) → (∀ i' x', x' ∉ Y' → f i' x' = 0) → ∀ x ∈ Y, ∀ i, ‖T f i x‖ ≤ b * M)
    (j : X × ι × Fin N × Fin N) (hj : j.1 ∈ Y) :
    ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖LinearMap.toMatrix' (Tc T) j j'‖ ≤
      Real.sqrt N * (b * N) := by
  set k := LinearMap.toMatrix' (Tc T) with hk
  -- the phases
  set v : X' × ι' × Fin N × Fin N → ℂ := fun j' =>
    if j'.1 ∈ Y' then (if k j j' = 0 then 0 else star (k j j') / (‖k j j'‖ : ℂ)) else 0 with hvd
  have hv1 : ∀ j', ‖v j'‖ ≤ 1 := fun j' => by
    simp only [hvd]
    split_ifs with h1 h2
    · rw [norm_zero]; norm_num
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.2 h2)]
    · rw [norm_zero]; norm_num
  have hkv : ∀ j', k j j' * v j' = if j'.1 ∈ Y' then ((‖k j j'‖ : ℝ) : ℂ) else 0 := fun j' => by
    simp only [hvd]
    split_ifs with h1 h2
    · rw [h2, mul_zero, norm_zero]; simp
    · have hn : (‖k j j'‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h2
      rw [mul_div_assoc', show k j j' * star (k j j') = ((Complex.normSq (k j j') : ℝ) : ℂ) from Complex.mul_conj _,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
    · rw [mul_zero]
  have hset : (Finset.univ.filter fun j' : X' × ι' × Fin N × Fin N => j'.1 ∈ Y') =
      Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)) := by
    ext j'; simp
  have hmv : (k *ᵥ v) j = ((∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, hkv]
    rw [← Finset.sum_filter, hset]
    push_cast
    rfl
  have hTc : (k *ᵥ v) j = T (unvec v) j.2.1 j.1 j.2.2.1 j.2.2.2 := by
    rw [hk, LinearMap.toMatrix'_mulVec]; rfl
  -- the bound of `T` applied to the form of the phases
  have hu1 : ∀ i' x', ‖unvec v i' x'‖ ≤ N := fun i' x' =>
    opNorm_le_of_entries _ fun r s => hv1 (x', i', r, s)
  have hu0 : ∀ i' x', x' ∉ Y' → unvec v i' x' = 0 := fun i' x' hx' => by
    ext r s
    show v (x', i', r, s) = 0
    simp only [hvd]
    rw [if_neg hx']
  have hTb := hT (unvec v) N hu1 hu0 j.1 hj j.2.1
  have hS0 : 0 ≤ ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖
      = ‖(k *ᵥ v) j‖ := by rw [hmv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0]
    _ = ‖T (unvec v) j.2.1 j.1 j.2.2.1 j.2.2.2‖ := by rw [hTc]
    _ ≤ Real.sqrt N * ‖T (unvec v) j.2.1 j.1‖ := entry_le _ _ _
    _ ≤ Real.sqrt N * (b * N) := mul_le_mul_of_nonneg_left hTb (Real.sqrt_nonneg _)

/-- `Σ_ι hs2(F_ι(x)) = N⁻¹Σ_a|F(x, a)|²` in the coordinates. -/
lemma hs2_sum_vec [NeZero N] (F : ι → X → Mat) (x : X) :
    ∑ i, hs2 (F i x) = (N : ℝ)⁻¹ * ∑ a : ι × Fin N × Fin N, ‖vec F (x, a)‖ ^ 2 := by
  simp only [hs2_eq_sum, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.normSq_eq_norm_sq]
  rfl

open scoped Classical in
/-- **`lem:block-interpolation`**: if `‖Tf‖_{∞,Y} ≤ b‖f‖_∞` for the forms `f` supported in `Y'` and
`‖T^Tφ‖_{∞,Y'} ≤ b'‖φ‖_∞` for the forms `φ` supported in `Y`, then `‖1_YTf‖₂² ≤ N³bb'‖f‖₂²` for the forms `f`
supported in `Y'`. -/
theorem block_interpolation [NeZero N] (a4 : ℝ) (ha : 0 ≤ a4) (T : (ι' → X' → Mat) →ₗ[ℂ] (ι → X → Mat))
    (Tt : (ι → X → Mat) →ₗ[ℂ] (ι' → X' → Mat))
    (hpair : ∀ f φ, ∑ x, ∑ i, ntr (T f i x * φ i x) = ∑ x', ∑ i', ntr (f i' x' * Tt φ i' x'))
    (Y : Finset X) (Y' : Finset X') {b b' : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hT : ∀ f M, (∀ i' x', ‖f i' x'‖ ≤ M) → (∀ i' x', x' ∉ Y' → f i' x' = 0) → ∀ x ∈ Y, ∀ i, ‖T f i x‖ ≤ b * M)
    (hTt : ∀ φ M, (∀ i x, ‖φ i x‖ ≤ M) → (∀ i x, x ∉ Y → φ i x = 0) → ∀ x' ∈ Y', ∀ i', ‖Tt φ i' x'‖ ≤ b' * M)
    (f : ι' → X' → Mat) (hf : ∀ i' x', x' ∉ Y' → f i' x' = 0) :
    ∑ x ∈ Y, a4 * ∑ i, hs2 (T f i x) ≤ (N : ℝ) ^ 3 * b * b' * ∑ x', a4 * ∑ i', hs2 (f i' x') := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set v := vec f with hvd
  set k := LinearMap.toMatrix' (Tc T) with hk
  set R := Real.sqrt N * (b * N) with hR
  set C := Real.sqrt N * (b' * N) with hC
  have hR0 : 0 ≤ R := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hRC : R * C = (N : ℝ) ^ 3 * b * b' := by
    rw [hR, hC]
    have : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    calc Real.sqrt N * (b * N) * (Real.sqrt N * (b' * N)) = (Real.sqrt N * Real.sqrt N) * b * b' * N * N := by ring
      _ = _ := by rw [this]; ring
  -- the rows and the columns
  have hrow : ∀ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)),
      ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ ≤ R := fun j hj =>
    row_bound T Y Y' hT j (Finset.mem_product.1 hj).1
  have hcol : ∀ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)),
      ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖k j j'‖ ≤ C := fun j' hj' => by
    have h1 : ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖k j j'‖ =
        ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖LinearMap.toMatrix' (Tc Tt) (σ j') j‖ := by
      refine Finset.sum_nbij' σ σ (fun a ha => ?_) (fun a ha => ?_) (fun a _ => σ_σ a) (fun a _ => σ_σ a)
        (fun a _ => ?_)
      · simpa [σ, Finset.mem_product] using ha
      · simpa [σ, Finset.mem_product] using ha
      · rw [hk, kernel_transpose T Tt hpair]
    rw [h1]
    exact row_bound Tt Y' Y hTt (σ j') (by simpa [σ] using (Finset.mem_product.1 hj').1)
  -- the values of `Tf` in the coordinates
  have hval : ∀ j, T f j.2.1 j.1 j.2.2.1 j.2.2.2 =
      ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), k j j' * v j' := fun j => by
    have h1 : (k *ᵥ v) j = T f j.2.1 j.1 j.2.2.1 j.2.2.2 := by
      rw [hk, LinearMap.toMatrix'_mulVec]
      show T (unvec (vec f)) j.2.1 j.1 j.2.2.1 j.2.2.2 = _
      rw [unvec_vec]
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)))) (fun j' _ hj' => by
      have hx : j'.1 ∉ Y' := fun h => hj' (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
      show k j j' * f j'.2.1 j'.1 j'.2.2.1 j'.2.2.2 = 0
      rw [hf _ _ hx]; simp)]
  -- the test of Schur
  have hschur : ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖T f j.2.1 j.1 j.2.2.1 j.2.2.2‖ ^ 2 ≤
      R * C * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖v j'‖ ^ 2 := by
    have hcs : ∀ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖T f j.2.1 j.1 j.2.2.1 j.2.2.2‖ ^ 2 ≤
        R * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ * ‖v j'‖ ^ 2 := fun j hj => by
      rw [hval]
      have h1 : ‖∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), k j j' * v j'‖ ≤
          ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)),
            Real.sqrt ‖k j j'‖ * (Real.sqrt ‖k j j'‖ * ‖v j'‖) :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j' _ => by
          rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]))
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)))
        (fun j' => Real.sqrt ‖k j j'‖) (fun j' => Real.sqrt ‖k j j'‖ * ‖v j'‖)
      have h3 : ∀ j', Real.sqrt ‖k j j'‖ ^ 2 = ‖k j j'‖ := fun j' => Real.sq_sqrt (norm_nonneg _)
      have h4 : ∀ j', (Real.sqrt ‖k j j'‖ * ‖v j'‖) ^ 2 = ‖k j j'‖ * ‖v j'‖ ^ 2 := fun j' => by
        rw [mul_pow, h3]
      simp only [h3, h4] at h2
      calc ‖∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), k j j' * v j'‖ ^ 2
          ≤ (∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)),
              Real.sqrt ‖k j j'‖ * (Real.sqrt ‖k j j'‖ * ‖v j'‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := h2
        _ ≤ R * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ * ‖v j'‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hrow j hj)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
    calc ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖T f j.2.1 j.1 j.2.2.1 j.2.2.2‖ ^ 2
        ≤ ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)),
            R * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖k j j'‖ * ‖v j'‖ ^ 2 :=
          Finset.sum_le_sum hcs
      _ = R * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)),
            (∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖k j j'‖) * ‖v j'‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ R * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), C * ‖v j'‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j' hj' =>
            mul_le_mul_of_nonneg_right (hcol j' hj') (by positivity)) hR0
      _ = R * C * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖v j'‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
  -- the norms in the coordinates
  have hL : ∑ x ∈ Y, a4 * ∑ i, hs2 (T f i x) =
      a4 * (N : ℝ)⁻¹ * ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖T f j.2.1 j.1 j.2.2.1 j.2.2.2‖ ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hs2_sum_vec]
    simp only [vec]
    ring
  have hR' : a4 * (N : ℝ)⁻¹ * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖v j'‖ ^ 2 ≤
      ∑ x', a4 * ∑ i', hs2 (f i' x') := by
    have h1 : ∑ x', a4 * ∑ i', hs2 (f i' x') =
        a4 * (N : ℝ)⁻¹ * ∑ j' : X' × ι' × Fin N × Fin N, ‖v j'‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [hs2_sum_vec]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by positivity) (by positivity)
  rw [hL]
  calc a4 * (N : ℝ)⁻¹ * ∑ j ∈ Y ×ˢ (Finset.univ : Finset (ι × Fin N × Fin N)), ‖T f j.2.1 j.1 j.2.2.1 j.2.2.2‖ ^ 2
      ≤ a4 * (N : ℝ)⁻¹ * (R * C * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖v j'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hschur (by positivity)
    _ = R * C * (a4 * (N : ℝ)⁻¹ * ∑ j' ∈ Y' ×ˢ (Finset.univ : Finset (ι' × Fin N × Fin N)), ‖v j'‖ ^ 2) := by ring
    _ ≤ R * C * ∑ x', a4 * ∑ i', hs2 (f i' x') := mul_le_mul_of_nonneg_left hR' (by positivity)
    _ = _ := by rw [hRC]

/-- `ntr(W^*W) = hs2 W`. -/
lemma ntr_conj_mul_self (W : Mat) : ntr (Wᴴ * W) = ((hs2 W : ℝ) : ℂ) := by
  rw [hs2_eq_sum]
  unfold ntr
  rw [trace_conjTranspose_mul_self]
  push_cast
  ring

open scoped Classical in
/-- **The transpose of a linear map of families** (`lem:block-interpolation`, the second statement): if `‖KZ‖ ≤ k‖Z‖` in
the largest operator norm of the components, the transpose with respect to `Σ_ι ntr(Z_ιZ'_ι)` has
`‖K^TX‖ ≤ mNk‖X‖`, `m` the number of the components. -/
theorem transpose_norm_le [NeZero N] (K Kt : (ι → Mat) →ₗ[ℂ] (ι → Mat))
    (hKt : ∀ Z X, ∑ i, ntr (K Z i * X i) = ∑ i, ntr (Z i * Kt X i)) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ Z M, (∀ i, ‖Z i‖ ≤ M) → ∀ i, ‖K Z i‖ ≤ k * M) (X : ι → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ i, ‖X i‖ ≤ M) (i₀ : ι) :
    ‖Kt X i₀‖ ≤ (Fintype.card ι : ℝ) * N * k * M := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set W := Kt X i₀ with hW
  set Z : ι → Mat := Pi.single i₀ Wᴴ with hZ
  have hZn : ∀ i, ‖Z i‖ ≤ ‖W‖ := fun i => by
    by_cases h : i = i₀
    · subst h; simp [hZ, Matrix.l2_opNorm_conjTranspose]
    · simp [hZ, Pi.single_apply, h]
  -- `hs2 W = Σ_i ntr(Z_i (K^TX)_i)`
  have h1 : ((hs2 W : ℝ) : ℂ) = ∑ i, ntr (Z i * Kt X i) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hZ, Pi.single_apply, hi, ntr])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [hZ, Pi.single_eq_same]
    exact (ntr_conj_mul_self W).symm
  -- `hs2 W ≤ mk‖W‖M`
  have h2 : hs2 W ≤ (Fintype.card ι : ℝ) * (k * ‖W‖ * M) := by
    have e : hs2 W = ‖((hs2 W : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs2_nonneg W)]
    rw [e, h1, ← hKt]
    calc ‖∑ i, ntr (K Z i * X i)‖ ≤ ∑ i, ‖ntr (K Z i * X i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, hs (K Z i) * hs (X i) := Finset.sum_le_sum fun i _ => norm_ntr_mul_le _ _
      _ ≤ ∑ _i : ι, k * ‖W‖ * M := Finset.sum_le_sum fun i _ => by
          have hz := hK Z ‖W‖ hZn i
          exact mul_le_mul ((hs_le_opNorm hN0 _).trans hz) ((hs_le_opNorm hN0 _).trans (hX i))
            (hs_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `hs W ≤ mk√NM`, `‖W‖ ≤ √N hs W`
  have h3 : ‖W‖ ≤ Real.sqrt N * hs W := opNorm_le_sqrt_mul_hs W
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have h4 : hs W ≤ (Fintype.card ι : ℝ) * k * Real.sqrt N * M := by
    by_cases h0 : hs W = 0
    · rw [h0]; positivity
    · have hpos : 0 < hs W := lt_of_le_of_ne (hs_nonneg W) (Ne.symm h0)
      have h5 : hs W ^ 2 ≤ (Fintype.card ι : ℝ) * k * Real.sqrt N * M * hs W := by
        rw [hs_sq]
        calc hs2 W ≤ (Fintype.card ι : ℝ) * (k * ‖W‖ * M) := h2
          _ ≤ (Fintype.card ι : ℝ) * (k * (Real.sqrt N * hs W) * M) := by gcongr
          _ = _ := by ring
      nlinarith
  calc ‖W‖ ≤ Real.sqrt N * hs W := h3
    _ ≤ Real.sqrt N * ((Fintype.card ι : ℝ) * k * Real.sqrt N * M) := mul_le_mul_of_nonneg_left h4 hsN
    _ = (Fintype.card ι : ℝ) * (Real.sqrt N * Real.sqrt N) * k * M := by ring
    _ = _ := by rw [Real.mul_self_sqrt hN.le]

end BlockInterp
end CoreLean

end
