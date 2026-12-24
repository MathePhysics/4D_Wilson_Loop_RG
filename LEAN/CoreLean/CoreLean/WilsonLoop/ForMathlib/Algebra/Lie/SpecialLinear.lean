module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs

@[expose] public section

/-!
# The Lie ideals of `𝔤𝔩(n)`, and the simplicity of `𝔰𝔩(n)`

Over a field `K`, a Lie ideal of `𝔤𝔩(n, K)` either consists of scalar matrices or contains
`𝔰𝔩(n, K)`, if `2 ≠ 0` in `K` or `n ≥ 3`.  When `n ≥ 2` and `n ≠ 0` in `K` (for instance in
characteristic zero), the Lie algebra `𝔰𝔩(n, K)` is therefore simple.

## Main statements

* `Matrix.single_mem_lieIdeal_of_mem`, `Matrix.single_mem_lieIdeal_of_mem_of_ne`: a Lie ideal of
  `𝔤𝔩(n)` contains `X_ij E_ij` (if `2 ≠ 0`) and `X_ij E_ik` (for a third index `k`) with each of
  its elements `X`, `i ≠ j`.
* `Matrix.sl_le_of_single_mem`: a Lie ideal of `𝔤𝔩(n)` containing one `E_ij`, `i ≠ j`, contains
  `𝔰𝔩(n)`.
* `Matrix.sl_le_or_subset_range_scalar`: **a Lie ideal of `𝔤𝔩(n)` contains `𝔰𝔩(n)` or consists of
  scalar matrices**, if `2 ≠ 0` or `n ≥ 3`.
* `LieAlgebra.SpecialLinear.toLieIdealGl`: a Lie ideal of `𝔰𝔩(n)` is a Lie ideal of `𝔤𝔩(n)`, if
  `n ≠ 0` in `K`.
* `LieAlgebra.SpecialLinear.isSimple_of_card_ne_zero`: **`𝔰𝔩(n, K)` is simple** for `n ≥ 2` with
  `n ≠ 0` in `K`; `LieAlgebra.SpecialLinear.isSimple`: the instance in characteristic zero.

## Implementation notes

The argument is the elementary one with the matrix units `E_ij = Matrix.single i j 1`.  For `X` in
the ideal and `i ≠ j`, `Y = [E_ii, [X, E_jj]] = X_ij E_ij + X_ji E_ji`.  One more bracket with
`E_ii` changes the sign of the second term, so that the ideal contains `2 X_ij E_ij`; for a third
index `k`, `[Y, E_jk] = X_ij E_ik`.  From one `E_ij` the brackets `[E_ki, [E_ij, E_jl]] = c E_kl`,
with `c = 2` for `(k, l) = (j, i)` and `c = 1` otherwise, give every `E_kl`, `k ≠ l` (for
`(k, l) = (j, i)` and `2 = 0`, `E_ji = [E_jm, E_mi]` for a third index `m`), and the brackets
`[E_ki, E_ik] = E_kk - E_ii` the traceless diagonal matrices.  A matrix which is not scalar has
an entry `X_ij ≠ 0` or `X_ii ≠ X_jj` with `i ≠ j` (compare
`Matrix.mem_range_scalar_iff_commute_single`), and in the second case `[X, E_ij]` has the entry
`X_ii - X_jj` at `(i, j)`.

The hypothesis `2 ≠ 0 ∨ n ≥ 3` cannot be dropped: for `n = 2` and `2 = 0` the span of
`E_12 + E_21` and `1` is an ideal of `𝔤𝔩(2)` which is neither.  The simplicity of `𝔰𝔩(n)` needs
`n ≠ 0` in `K`, since otherwise the scalars form a non-trivial ideal; for `n = 2` this gives
`2 ≠ 0`.

The Lie algebra structure of `Matrix n n K` is the commutator one, `LieRing.ofAssociativeRing`,
a local instance here as in `Mathlib.Algebra.Lie.Classical`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.SpecialLinear

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {I : LieIdeal K (Matrix n n K)}

/-- `[E_ii, [X, E_jj]] = X_ij E_ij + X_ji E_ji` for `i ≠ j`. -/
private theorem lie_single_lie_lie_single (X : Matrix n n K) {i j : n} (hij : i ≠ j) :
    ⁅single i i (1 : K), ⁅X, single j j 1⁆⁆ = single i j (X i j) + single j i (X j i) := by
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, single_mul_mul_single]
  simp [mul_assoc, hij, hij.symm]

/-- **Entries of the elements of a Lie ideal of `𝔤𝔩(n)`**: with `X`, the ideal contains `X_ij E_ij`
for `i ≠ j`, if `2 ≠ 0`.  The sum of `[E_ii, [X, E_jj]] = X_ij E_ij + X_ji E_ji` and of its bracket
with `E_ii` is `2 X_ij E_ij`. -/
theorem single_mem_lieIdeal_of_mem (h2 : (2 : K) ≠ 0) {X : Matrix n n K} (hX : X ∈ I)
    {i j : n} (hij : i ≠ j) : single i j (X i j) ∈ I := by
  have hZ : ⁅single i i (1 : K), single i j (X i j) + single j i (X j i)⁆ =
      single i j (X i j) - single j i (X j i) := by
    simp [Ring.lie_def, mul_add, add_mul, hij, hij.symm]
  have hY : single i j (X i j) + single j i (X j i) ∈ I :=
    lie_single_lie_lie_single X hij ▸ I.lie_mem (lie_mem_left K _ I _ _ hX)
  have h2X : (2 : K) • single i j (X i j) ∈ I := by
    convert add_mem hY (hZ ▸ I.lie_mem hY) using 1
    rw [two_smul]
    abel
  have h := I.smul_mem (2 : K)⁻¹ h2X
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at h

/-- **Entries of the elements of a Lie ideal of `𝔤𝔩(n)`, with a third index**: with `X`, the
ideal contains `X_ij E_ik` for distinct `i`, `j`, `k`, in every characteristic:
`[[E_ii, [X, E_jj]], E_jk] = X_ij E_ik`. -/
theorem single_mem_lieIdeal_of_mem_of_ne {X : Matrix n n K} (hX : X ∈ I) {i j k : n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : single i k (X i j) ∈ I := by
  have h := lie_mem_left K _ I _ (single j k (1 : K))
    (I.lie_mem (x := single i i (1 : K)) (lie_mem_left K _ I _ (single j j (1 : K)) hX))
  rw [lie_single_lie_lie_single X hij] at h
  simpa [Ring.lie_def, add_mul, mul_add, hij, hij.symm, hjk, hjk.symm, hik, hik.symm] using h

omit [DecidableEq n] in
/-- Among `3` or more elements there is one different from two given ones. -/
private theorem exists_ne_ne_of_three_le_card (h : 3 ≤ Fintype.card n) (i j : n) :
    ∃ m, m ≠ i ∧ m ≠ j := by
  classical
  have : 0 < ((Finset.univ.erase i).erase j).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase i) (a := j)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset n)) (a := i)
    rw [Finset.card_univ] at h2
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.1 this
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
  exact ⟨m, hm.2, hm.1⟩

/-- `[E_ki, [E_ij, E_jl]] = c E_kl` for `i ≠ j`, `k ≠ l`, with `c = 2` if `(k, l) = (j, i)` and
`c = 1` otherwise. -/
private theorem lie_single_lie_single (i j k l : n) (hij : i ≠ j) (hkl : k ≠ l) :
    ⁅single k i (1 : K), ⁅single i j (1 : K), single j l 1⁆⁆ =
      single k l (if k = j ∧ l = i then (2 : K) else 1) := by
  have hji := hij.symm
  have hlk := hkl.symm
  by_cases hk : k = j <;> by_cases hl : l = i
  · subst hk hl
    simp [Ring.lie_def, mul_sub, sub_mul, hij, ← single_add, one_add_one_eq_two]
  · subst hk
    have := Ne.symm hl
    simp [Ring.lie_def, *]
  · subst hl
    have := Ne.symm hk
    simp [Ring.lie_def, mul_sub, sub_mul, *]
  · have := Ne.symm hk
    have := Ne.symm hl
    simp [Ring.lie_def, *]

/-- A Lie ideal of `𝔤𝔩(n)` which contains one `E_ij`, `i ≠ j`, contains every `c E_kl`, `k ≠ l`,
if `2 ≠ 0` or `n ≥ 3`. -/
theorem single_mem_lieIdeal_of_single_mem (h : (2 : K) ≠ 0 ∨ 3 ≤ Fintype.card n) {i j : n}
    (hij : i ≠ j) (hI : single i j (1 : K) ∈ I) {k l : n} (hkl : k ≠ l) (c : K) :
    single k l c ∈ I := by
  -- the brackets `[E_ki, [E_ij, E_jl]]`, when their coefficient does not vanish
  have hite {k l : n} (hkl : k ≠ l) (hc : (if k = j ∧ l = i then (2 : K) else 1) ≠ 0) (c : K) :
      single k l c ∈ I := by
    have hY := I.lie_mem (x := single k i (1 : K)) (lie_mem_left K _ I _ (single j l 1) hI)
    rw [lie_single_lie_single i j k l hij hkl] at hY
    have hmem := I.smul_mem (c * (if k = j ∧ l = i then (2 : K) else 1)⁻¹) hY
    rwa [smul_single, smul_eq_mul, inv_mul_cancel_right₀ hc] at hmem
  by_cases hc : (if k = j ∧ l = i then (2 : K) else 1) ≠ 0
  · exact hite hkl hc c
  -- `(k, l) = (j, i)` and `2 = 0`: `E_ji = [E_jm, E_mi]` for a third index `m`
  obtain ⟨⟨rfl, rfl⟩, h2⟩ : (k = j ∧ l = i) ∧ (2 : K) = 0 := by
    by_contra h'
    split_ifs at hc with hkl'
    exacts [hc fun h2 ↦ h' ⟨hkl', h2⟩, hc one_ne_zero]
  obtain ⟨m, hmi, hmj⟩ := exists_ne_ne_of_three_le_card (h.resolve_left (not_not.2 h2)) l k
  have h₁ := hite hmj.symm (by simp [hmi]) c
  have h₂ := hite hmi (by simp [hmj]) 1
  simpa [Ring.lie_def, hkl, hkl.symm, hmi, hmj.symm] using lie_mem_left K _ I _ (single m l 1) h₁

/-- **A Lie ideal of `𝔤𝔩(n)` which contains one `E_ij`, `i ≠ j`, contains `𝔰𝔩(n)`**, if `2 ≠ 0` or
`n ≥ 3`: a traceless `X` is the sum of the `X_kl E_kl`, `k ≠ l`, and of the `X_kk (E_kk - E_ii)`,
and `E_kk - E_ii = [E_ki, E_ik]`. -/
theorem sl_le_of_single_mem (h : (2 : K) ≠ 0 ∨ 3 ≤ Fintype.card n) {i j : n} (hij : i ≠ j)
    (hI : single i j (1 : K) ∈ I) : (sl n K).toSubmodule ≤ I := by
  intro X hX
  have hX : X.trace = 0 := hX
  have hdiag (k : n) (c : K) : single k k c - single i i c ∈ I := by
    rcases eq_or_ne k i with rfl | hk
    · simp
    · have :=
        I.lie_mem (x := single k i (1 : K)) (single_mem_lieIdeal_of_single_mem h hij hI hk.symm c)
      simpa [Ring.lie_def, hk, hk.symm] using this
  have hsum : X = ∑ k, ∑ l, (single k l (X k l) - if k = l then single i i (X k l) else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← matrix_eq_sum_single]
    have htr : ∑ k, single i i (X k k) = single i i X.trace :=
      (map_sum (singleAddMonoidHom (α := K) i i) _ _).symm
    rw [htr, hX, single_zero, sub_zero]
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ ?_
  rcases eq_or_ne k l with rfl | hkl
  · simpa using hdiag k (X k k)
  · simpa [hkl] using single_mem_lieIdeal_of_single_mem h hij hI hkl (X k l)

/-- A matrix which is not scalar has an entry `X_ij ≠ 0` or `X_ii ≠ X_jj` for some `i ≠ j`.
(Compare `Matrix.mem_range_scalar_iff_commute_single`.) -/
theorem exists_ne_of_notMem_range_scalar {R : Type*} [CommRing R] {X : Matrix n n R}
    (h : X ∉ Set.range (scalar n)) : ∃ i j, i ≠ j ∧ (X i j ≠ 0 ∨ X i i ≠ X j j) := by
  contrapose! h
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨X i₀ i₀, ext fun a b ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a i₀ with rfl | ha
    · simp
    · simp [(h a i₀ ha).2]
  · simp [hab, (h a b hab).1]

/-- **The Lie ideals of `𝔤𝔩(n, K)`**: a Lie ideal of `𝔤𝔩(n, K)` either contains `𝔰𝔩(n, K)` or
consists of scalar matrices, if `2 ≠ 0` in `K` or `n ≥ 3`.  (For `n = 2` and `2 = 0` the ideal
spanned by `E_12 + E_21` and `1` is neither.) -/
theorem sl_le_or_subset_range_scalar (h : (2 : K) ≠ 0 ∨ 3 ≤ Fintype.card n)
    (I : LieIdeal K (Matrix n n K)) :
    (sl n K).toSubmodule ≤ I ∨ (I : Set (Matrix n n K)) ⊆ Set.range (scalar n) := by
  refine or_iff_not_imp_right.2 fun hI ↦ ?_
  obtain ⟨X, hXI, hX⟩ := Set.not_subset.1 hI
  obtain ⟨i, j, hij, hX'⟩ := exists_ne_of_notMem_range_scalar hX
  -- an element `Y` of the ideal with `Y_ij ≠ 0`
  obtain ⟨Y, hYI, hY⟩ : ∃ Y ∈ I, Y i j ≠ 0 := by
    rcases hX' with h | h
    · exact ⟨X, hXI, h⟩
    · refine ⟨⁅X, single i j 1⁆, lie_mem_left K _ I _ _ hXI, ?_⟩
      simpa [Ring.lie_def, sub_eq_zero, hij] using h
  rcases h with h2 | h3
  · have h1 := I.smul_mem (Y i j)⁻¹ (single_mem_lieIdeal_of_mem h2 hYI hij)
    rw [smul_single, smul_eq_mul, inv_mul_cancel₀ hY] at h1
    exact sl_le_of_single_mem (.inl h2) hij h1
  · obtain ⟨m, hmi, hmj⟩ := exists_ne_ne_of_three_le_card h3 i j
    have h1 := I.smul_mem (Y i j)⁻¹ (single_mem_lieIdeal_of_mem_of_ne hYI hij hmi.symm hmj.symm)
    rw [smul_single, smul_eq_mul, inv_mul_cancel₀ hY] at h1
    exact sl_le_of_single_mem (.inr h3) hmi.symm h1

end Matrix

namespace LieAlgebra.SpecialLinear

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- A Lie ideal `J` of `𝔰𝔩(n)` is a Lie ideal of `𝔤𝔩(n)`, if `n ≠ 0` in `K`: a bracket with
`X ∈ 𝔤𝔩(n)` is a bracket with its traceless part `X - (Tr X / n) 1`. -/
def toLieIdealGl (hn : (Fintype.card n : K) ≠ 0) (J : LieIdeal K (sl n K)) :
    LieIdeal K (Matrix n n K) where
  toSubmodule := J.toSubmodule.map (sl n K).toSubmodule.subtype
  lie_mem {X Y} hY := by
    obtain ⟨y, hy, rfl⟩ := hY
    let X₀ : sl n K := ⟨X - (X.trace / Fintype.card n) • 1, by
      simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hn]⟩
    refine ⟨⁅X₀, y⁆, J.lie_mem hy, ?_⟩
    change X₀.val * y.val - y.val * X₀.val = ⁅X, y.val⁆
    simp [X₀, Ring.lie_def, sub_mul, mul_sub]

/-- The elements of `toLieIdealGl hn J` are the matrices of the elements of `J`. -/
@[simp]
theorem mem_toLieIdealGl {hn : (Fintype.card n : K) ≠ 0} {J : LieIdeal K (sl n K)}
    {X : Matrix n n K} : X ∈ toLieIdealGl hn J ↔ ∃ y ∈ J, (y : Matrix n n K) = X :=
  Iff.rfl

/-- **`𝔰𝔩(n, K)` is simple** for `n ≥ 2` with `n ≠ 0` in `K`: a Lie ideal of `𝔰𝔩(n)` is a Lie
ideal of `𝔤𝔩(n)` (`toLieIdealGl`), so it is `𝔰𝔩(n)` or consists of traceless scalar matrices,
which are `0` (`Matrix.sl_le_or_subset_range_scalar`; for `n = 2` the hypothesis `n ≠ 0` is
`2 ≠ 0`). -/
theorem isSimple_of_card_ne_zero (hn : (Fintype.card n : K) ≠ 0) (h : 1 < Fintype.card n) :
    IsSimple K (sl n K) where
  non_abelian := sl_non_abelian n K h
  eq_bot_or_eq_top J := by
    have h23 : (2 : K) ≠ 0 ∨ 3 ≤ Fintype.card n := by
      rcases (show Fintype.card n = 2 ∨ 3 ≤ Fintype.card n by omega) with h2 | h3
      · exact .inl (by rwa [h2, Nat.cast_ofNat] at hn)
      · exact .inr h3
    rcases Matrix.sl_le_or_subset_range_scalar h23 (toLieIdealGl hn J) with hJ | hJ
    · refine Or.inr (eq_top_iff.2 fun z _ ↦ ?_)
      obtain ⟨y, hy, hyz⟩ := hJ z.2
      rwa [← Subtype.ext hyz]
    · refine Or.inl ((LieSubmodule.eq_bot_iff J).2 fun y hy ↦ ?_)
      obtain ⟨c, hc⟩ := hJ ⟨y, hy, rfl⟩
      replace hc : Matrix.scalar n c = y := hc
      have htr : c = 0 := by simpa [← hc, hn] using y.2
      exact Subtype.ext (by simp [← hc, htr])

/-- **`𝔰𝔩(n, K)` is simple** for `n ≥ 2` in characteristic zero. -/
instance isSimple [CharZero K] [Nontrivial n] : IsSimple K (sl n K) :=
  isSimple_of_card_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) Fintype.one_lt_card

end LieAlgebra.SpecialLinear
