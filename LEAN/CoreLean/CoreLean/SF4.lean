module

public import CoreLean.DT2
public import CoreLean.BGA2
public import CoreLean.SF3

@[expose] public section

/-! # `lem:step-field`(ii)

BALABAN_CORE.tex, `lem:step-field`(ii): let `a = a_i`, let `X` be a set of sites each in the block `Δ(y)` of a point of `𝐁`
at a scale `j ≥ max{i, 1}`, and let `η` dominate `(a/a_j)` times the bound of `‖A‖_y + a_j²[∇_𝐔A]_{β;y}` at these points
(the hypothesis `(a/a(x))‖A‖_{bc(x),β} ≤ η/5`, which (i) gives as `(a/a_{j(y)})(1/5)η₀ω_M^{max{0,n−j−1}} ≤ η/5`); suppose
that the transports along the paths in `X` of at most `a/a₀` bonds change the norm by a factor of at most `2`. Then
`a‖A‖_{∞,X}, a²‖∇_𝐔A‖_{∞,X} ≤ η/5` and `a²‖Ad_{𝐔(γ)}(∇_𝐔A)(x') − (∇_𝐔A)(x)‖ ≤ η(|x − x'|₁/a)^β` for the sites
`x ≠ x'` of `X` with `|x − x'|₁ ≤ a` and the shortest paths `γ` in `X` from `x` to `x'`.

The proof is the core's: the values through the point of the block (`site_le_yNorm`), and the modulus along the three
consecutive shortest paths of lengths `⌊d/3⌋`, `⌊2d/3⌋ − ⌊d/3⌋`, `d − ⌊2d/3⌋`, each from a site `q` of `X` to a site of
`Δ̃` of the block of `q` (`piece_le`), the transports along the first and the first two changing the norm by at most `2`:
`(1 + 2 + 2)η/5`. For `L ≥ 9`.
* `piece_bound`, `step_field_ii`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The block of `x` at the scale of `x`, through its point. -/
abbrev blkPt (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩

lemma sc_bcB (x : Fine) : S.toDomSeq.sc (blkPt x).1 = S.toDomSeq.sc x := sc_bc S.toDomSeq x

/-- **One piece** (see the module documentation). -/
lemma piece_bound (hL9 : 9 ≤ S.L) (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ : 0 ≤ β) (A : Forms)
    (ι : Fin 4 × Fin 4) (i : ℕ) {η : ℝ} (hη : 0 ≤ η) {q p : Fine} {π : List (Bond (SequenceAverages.N0 S))}
    (hπ : IsShortest q p π) (hj : i ≤ S.toDomSeq.sc q ∧ 1 ≤ S.toDomSeq.sc q)
    (hK : sp S.L S.k i / vectorBlockSpacing S q * yNorm U β A (blkPt q) ≤ η / 5) {d : ℕ} (hdL : d ≤ S.L ^ i)
    (hℓd : π.length ≤ d) (hℓ : π.length ≤ d / 3 + 1) :
    sp S.L S.k i ^ 2 * ‖Ad (U.hol π) (Dfw (PairConcrete.aC S) U ι.1 (A ι.2) p) - Dfw (PairConcrete.aC S) U ι.1 (A ι.2) q‖ ≤
      η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β := by
  have hLpos := S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast hLpos
  have hRHS : 0 ≤ η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β := by positivity
  by_cases hqp : q = p
  · subst hqp
    have h0 : π.length = 0 := by rw [hπ.2.2, d1_self]
    rw [List.length_eq_zero_iff] at h0
    subst h0
    simp [Config.hol, Ad, hRHS]
  set j := S.toDomSeq.sc q with hjdef
  have hsc : S.toDomSeq.sc (bc S.toDomSeq q) = j := sc_bc S.toDomSeq q
  -- the length condition of `piece_le`
  have hhalf : 2 * Blocks.half S.L j + 1 = S.L ^ j := Blocks.two_half_add_one S.L_odd j
  have hLij : S.L ^ i ≤ S.L ^ j := Nat.pow_le_pow_right hLpos hj.1
  have h3 : 9 ≤ S.L ^ j := le_trans hL9 (by simpa using Nat.pow_le_pow_right hLpos hj.2)
  have hlen : Blocks.half S.L j + Blocks.d1 q p < S.L ^ j := by
    rw [← hπ.2.2]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp at hdL
      have : d / 3 = 0 := by omega
      omega
    · have h9 : 9 ≤ S.L ^ i := le_trans hL9 (by simpa using Nat.pow_le_pow_right hLpos hi)
      omega
  have hd1 : Blocks.d1 q p ≤ S.L ^ j := by rw [← hπ.2.2]; omega
  have hp := piece_le U (β := β) A ι hπ hqp (by rw [hsc]; exact hlen) (by rw [hsc]; exact hd1)
  rw [hsc] at hp
  -- the scales
  have hspi := Lattices.sp_pos (k := S.k) hLpos i
  have hspj := Lattices.sp_pos (k := S.k) hLpos j
  have hv : vectorBlockSpacing S q = sp S.L S.k j := vectorBlockSpacing_eq_sp S q
  have hvb : vectorBlockSpacing S (blkPt q).1 = sp S.L S.k j := by
    rw [vectorBlockSpacing_eq_sp, sc_bcB]
  set r : ℝ := sp S.L S.k i / sp S.L S.k j with hr
  have hr0 : 0 < r := div_pos hspi hspj
  have hrat : r = (S.L : ℝ) ^ i / (S.L : ℝ) ^ j := RetainedSmallField.sp_ratio S.L S.k i j hLpos
  have hr1 : r ≤ 1 := by
    rw [hrat, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hL1 hj.1
  -- `(ℓ/L^j)^β ≤ (d/L^i)^β r^β`
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  have hLi : (0 : ℝ) < (S.L : ℝ) ^ i := by positivity
  have hpow : ((Blocks.d1 q p : ℝ) / (S.L : ℝ) ^ j) ^ β ≤ ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * r ^ β := by
    rw [← Real.mul_rpow (by positivity) hr0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hβ
    rw [hrat, div_mul_div_comm, mul_comm (d : ℝ), ← div_mul_div_comm, div_self hLi.ne', one_mul]
    have : (Blocks.d1 q p : ℝ) ≤ d := by rw [← hπ.2.2]; exact_mod_cast hℓd
    exact div_le_div_of_nonneg_right this hLj.le
  -- `a_j²[∇A]_{β;y} ≤ ‖A‖_{y,β}`
  have hmod : sp S.L S.k j ^ 2 * yMod U β A (blkPt q) ≤ yNorm U β A (blkPt q) := by
    have h1 := blk_val_nonneg A (blkPt q)
    have h2 := blk_grad_nonneg U A (blkPt q)
    unfold yNorm
    rw [hvb]
    have := mul_nonneg hspj.le h1
    have := mul_nonneg (sq_nonneg (sp S.L S.k j)) h2
    linarith
  have hYm := yMod_nonneg U β A (blkPt q)
  have hY := yNorm_nonneg U β A (blkPt q)
  have hrβ : r ^ β ≤ 1 := Real.rpow_le_one hr0.le hr1 hβ
  have hK' : r * yNorm U β A (blkPt q) ≤ η / 5 := by rw [hr, ← hv]; exact hK
  have hsq : sp S.L S.k i ^ 2 = r ^ 2 * sp S.L S.k j ^ 2 := by rw [hr, div_pow, div_mul_cancel₀ _ (by positivity)]
  have hdβ : 0 ≤ ((d : ℝ) / (S.L : ℝ) ^ i) ^ β := by positivity
  calc sp S.L S.k i ^ 2 * ‖_‖
      ≤ sp S.L S.k i ^ 2 * (((Blocks.d1 q p : ℝ) / (S.L : ℝ) ^ j) ^ β * yMod U β A (blkPt q)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ sp S.L S.k i ^ 2 * ((((d : ℝ) / (S.L : ℝ) ^ i) ^ β * r ^ β) * yMod U β A (blkPt q)) := by
        gcongr
    _ = ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * (r ^ β * r ^ 2) * (sp S.L S.k j ^ 2 * yMod U β A (blkPt q)) := by
        rw [hsq]; ring
    _ ≤ ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * r * yNorm U β A (blkPt q) := by
        have hr2 : r ^ β * r ^ 2 ≤ r := by
          have : r ^ 2 ≤ r := by nlinarith only [hr0, hr1]
          calc r ^ β * r ^ 2 ≤ 1 * r := mul_le_mul hrβ this (by positivity) zero_le_one
            _ = r := one_mul r
        have := mul_le_mul hr2 hmod (by positivity) hr0.le
        calc _ = ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * ((r ^ β * r ^ 2) * (sp S.L S.k j ^ 2 * yMod U β A (blkPt q))) := by ring
          _ ≤ ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * (r * yNorm U β A (blkPt q)) := mul_le_mul_of_nonneg_left this hdβ
          _ = _ := by ring
    _ ≤ ((d : ℝ) / (S.L : ℝ) ^ i) ^ β * (η / 5) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hK' hdβ
    _ = η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β := by ring

/-- **`lem:step-field`(ii)** (see the module documentation). -/
theorem step_field_ii (hL9 : 9 ≤ S.L) (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ : 0 ≤ β) (A : Forms) (i : ℕ)
    (X : Set Fine) {η : ℝ} (hj : ∀ x ∈ X, i ≤ S.toDomSeq.sc x ∧ 1 ≤ S.toDomSeq.sc x)
    (hK : ∀ x ∈ X, sp S.L S.k i / vectorBlockSpacing S x * yNorm U β A (blkPt x) ≤ η / 5)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 S)), (∀ b ∈ γ', b.site ∈ X ∧ b.plus ∈ X) →
      γ'.length ≤ S.L ^ i → ∀ Z : Mat, ‖Ad (U.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    (∀ x ∈ X, sp S.L S.k i * ‖fun μ => A μ x‖ ≤ η / 5 ∧
      sp S.L S.k i ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x‖ ≤ η / 5) ∧
    (∀ (ι : Fin 4 × Fin 4) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))), x ∈ X → x' ∈ X → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ i → IsShortest x x' γ → (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) →
      sp S.L S.k i ^ 2 * ‖Ad (U.hol γ) (Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x') -
        Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x‖ ≤ η * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ β) := by
  have hLpos := S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast hLpos
  have hspi := Lattices.sp_pos (k := S.k) hLpos i
  -- the ratio `a/a(x) ≤ 1`
  have hratio : ∀ x ∈ X, 0 < sp S.L S.k i / vectorBlockSpacing S x ∧ sp S.L S.k i / vectorBlockSpacing S x ≤ 1 := by
    intro x hx
    rw [vectorBlockSpacing_eq_sp, RetainedSmallField.sp_ratio S.L S.k _ _ hLpos]
    exact ⟨by positivity, (div_le_one (by positivity)).2 (pow_le_pow_right₀ hL1 (hj x hx).1)⟩
  have hη : ∀ x ∈ X, 0 ≤ η := fun x hx => by
    have h1 := hK x hx
    have h2 := mul_nonneg (hratio x hx).1.le (yNorm_nonneg U β A (blkPt x))
    linarith
  refine ⟨fun x hx => ?_, fun ι x x' γ hx hx' hne hd hγ hγX => ?_⟩
  · obtain ⟨h1, h2⟩ := site_le_yNorm U β A x
    obtain ⟨hr0, hr1⟩ := hratio x hx
    have hv := vectorBlockSpacing_pos S x
    have hY := yNorm_nonneg U β A (blkPt x)
    have hK' := hK x hx
    have e : sp S.L S.k i = sp S.L S.k i / vectorBlockSpacing S x * vectorBlockSpacing S x := by
      rw [div_mul_cancel₀ _ hv.ne']
    constructor
    · calc sp S.L S.k i * ‖fun μ => A μ x‖ = sp S.L S.k i / vectorBlockSpacing S x *
            (vectorBlockSpacing S x * ‖fun μ => A μ x‖) := by rw [← mul_assoc, ← e]
        _ ≤ sp S.L S.k i / vectorBlockSpacing S x * yNorm U β A (blkPt x) :=
            mul_le_mul_of_nonneg_left h1 hr0.le
        _ ≤ η / 5 := hK'
    · have hn := norm_nonneg (fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x)
      calc sp S.L S.k i ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x‖
          = (sp S.L S.k i / vectorBlockSpacing S x) ^ 2 *
            (vectorBlockSpacing S x ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U ι.1 (A ι.2) x‖) := by
            rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
        _ ≤ (sp S.L S.k i / vectorBlockSpacing S x) * yNorm U β A (blkPt x) := by
            have hsq : (sp S.L S.k i / vectorBlockSpacing S x) ^ 2 ≤ sp S.L S.k i / vectorBlockSpacing S x := by
              nlinarith only [hr0, hr1]
            exact mul_le_mul hsq h2 (by positivity) hr0.le
        _ ≤ η / 5 := hK'
  -- the modulus along three pieces
  set d := Blocks.d1 x x' with hddef
  have hγlen : γ.length = d := hγ.2.2
  have hη0 := hη x hx
  set k1 := d / 3
  set k2 := 2 * d / 3
  obtain ⟨hs1, hrest⟩ := shortest_split hγ k1
  set p1 := pend x (γ.take k1)
  obtain ⟨hs2, hs3⟩ := shortest_split hrest (k2 - k1)
  set p2 := pend p1 ((γ.drop k1).take (k2 - k1))
  set γ1 := γ.take k1
  set γ2 := (γ.drop k1).take (k2 - k1)
  set γ3 := (γ.drop k1).drop (k2 - k1)
  have hγeq : γ = γ1 ++ (γ2 ++ γ3) := by simp only [γ1, γ2, γ3, List.take_append_drop]
  have hmem : ∀ b, b ∈ γ1 ∨ b ∈ γ2 ∨ b ∈ γ3 → b ∈ γ := fun b hb => by
    rw [hγeq]; simp only [List.mem_append]; exact hb
  have hX1 : ∀ b ∈ γ1, b.site ∈ X ∧ b.plus ∈ X := fun b hb => hγX b (hmem b (Or.inl hb))
  have hX2 : ∀ b ∈ γ2, b.site ∈ X ∧ b.plus ∈ X := fun b hb => hγX b (hmem b (Or.inr (Or.inl hb)))
  have hX12 : ∀ b ∈ γ1 ++ γ2, b.site ∈ X ∧ b.plus ∈ X := fun b hb => by
    rcases List.mem_append.mp hb with h | h
    exacts [hX1 b h, hX2 b h]
  have hp1 : p1 ∈ X := pend_mem hx hX1
  have hp2 : p2 ∈ X := pend_mem hp1 hX2
  have hl1 : γ1.length = k1 := by simp only [γ1, List.length_take]; omega
  have hl2 : γ2.length = k2 - k1 := by simp only [γ2, List.length_take, List.length_drop]; omega
  have hl3 : γ3.length = d - k2 := by simp only [γ3, List.length_drop]; omega
  set f := Dfw (PairConcrete.aC S) U ι.1 (A ι.2) with hf
  have P1 := piece_bound hL9 U hβ A ι i hη0 hs1 (hj x hx) (hK x hx) hd (by omega) (by omega)
  have P2 := piece_bound hL9 U hβ A ι i hη0 hs2 (hj p1 hp1) (hK p1 hp1) hd (by omega) (by omega)
  have P3 := piece_bound hL9 U hβ A ι i hη0 hs3 (hj p2 hp2) (hK p2 hp2) hd (by omega) (by omega)
  -- the telescoping identity
  have htel : Ad (U.hol γ) (f x') - f x = (Ad (U.hol γ1) (f p1) - f x) +
      Ad (U.hol γ1) (Ad (U.hol γ2) (f p2) - f p1) + Ad (U.hol γ1 * U.hol γ2) (Ad (U.hol γ3) (f x') - f p2) := by
    rw [hγeq, LatticePaths.hol_append, LatticePaths.hol_append, Ad_sub, Ad_sub, Ad_mul, Ad_mul, Ad_mul, Ad_mul]
    abel
  have hT1 : ∀ Z : Mat, ‖Ad (U.hol γ1) Z‖ ≤ 2 * ‖Z‖ := hAd γ1 hX1 (by omega)
  have hT12 : ∀ Z : Mat, ‖Ad (U.hol γ1 * U.hol γ2) Z‖ ≤ 2 * ‖Z‖ := by
    rw [← LatticePaths.hol_append]
    exact hAd (γ1 ++ γ2) hX12 (by rw [List.length_append]; omega)
  have hspi2 : 0 ≤ sp S.L S.k i ^ 2 := sq_nonneg _
  rw [htel]
  have hn1 : ‖(Ad (U.hol γ1) (f p1) - f x) + Ad (U.hol γ1) (Ad (U.hol γ2) (f p2) - f p1) +
      Ad (U.hol γ1 * U.hol γ2) (Ad (U.hol γ3) (f x') - f p2)‖ ≤ ‖Ad (U.hol γ1) (f p1) - f x‖ +
      ‖Ad (U.hol γ1) (Ad (U.hol γ2) (f p2) - f p1)‖ + ‖Ad (U.hol γ1 * U.hol γ2) (Ad (U.hol γ3) (f x') - f p2)‖ :=
    norm_add₃_le
  have t2 := hT1 (Ad (U.hol γ2) (f p2) - f p1)
  have t3 := hT12 (Ad (U.hol γ3) (f x') - f p2)
  calc sp S.L S.k i ^ 2 * ‖_‖ ≤ sp S.L S.k i ^ 2 * (‖Ad (U.hol γ1) (f p1) - f x‖ +
        2 * ‖Ad (U.hol γ2) (f p2) - f p1‖ + 2 * ‖Ad (U.hol γ3) (f x') - f p2‖) := by
        refine mul_le_mul_of_nonneg_left (hn1.trans ?_) hspi2
        linarith only [t2, t3]
    _ = sp S.L S.k i ^ 2 * ‖Ad (U.hol γ1) (f p1) - f x‖ + 2 * (sp S.L S.k i ^ 2 * ‖Ad (U.hol γ2) (f p2) - f p1‖) +
        2 * (sp S.L S.k i ^ 2 * ‖Ad (U.hol γ3) (f x') - f p2‖) := by ring
    _ ≤ η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β + 2 * (η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β) +
        2 * (η / 5 * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β) := by
        gcongr
    _ = η * ((d : ℝ) / (S.L : ℝ) ^ i) ^ β := by ring

end WalkFamilies
end CoreLean
