module

public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Lattice.DifferenceBound

/-!
# The norm of the background field at two continuations of a configuration

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
form `𝒜_B` of a support `W` in the norm of `eq:background-bounds`, whose covariant differences are
formed at a configuration `U₀` which is given on the bonds of `W` only.  Next to the boundary of
`W` the differences read `U₀` off `W`, and the value depends on the continuation.  The bound does
not, up to a constant.

* At a site of `Ω₁` the differences of the first and the second order read the configuration on
  bonds at the distance at most `2` from the site.  A wide domain contains them, so two
  configurations which are equal on the bonds of the domain give the same differences there.
* Any other site has the spacing `a₀` of the lattice.  A transport of `G` preserves the norm, so
  `a₀²|D^*D A|`, `a₀²|ΔA|` and `a₀|∇A|` are at most sums of values of the form near the site
  (`CoreLean.LatticeKappa.IsGField.norm_mul_norm_D1_le` and the lemmas next to it), whatever the
  configuration.

## Main statements

* `CoreLean.RetainedVariational.backgroundFieldNorm_le_of_eqOn_bondsOf`: for `U`, `U'` equal on the
  bonds of a wide domain, `U` with values in `G`, the norm at `U` is at most `50` times the norm at
  `U'`, for every form.

## Implementation notes

The form need not be supported on the domain.  The factor `50 = 2 + 32 + 16` is that of upstream's
`retained_support_exterior_first_bounds` and `retained_support_exterior_second_bounds`, which bound
the norm of one form supported off `Ω₁` in the same way.

## References

* Core, `eq:background-bounds`, `eq:support-moved-bounds`, `def:differences`,
  `lem:continuation-independence`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceOperators PairConcrete WalkLocal LatticeKappa SFBounds

variable {N : ℕ}

/-! ### The crude bounds at one site -/

namespace LatticeKappa.IsGField

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {U : Config N n} {a : ℂ} {A : Form1 N n} {M : ℝ}

/-- `|a|³|D^*_U D_U A|` is at most `32` times a bound of `|a||A|`. -/
theorem norm_pow_three_mul_norm_Ds2_D1_le (hU : IsGField G U) (ha : a ≠ 0) (hM : 0 ≤ M)
    (hA : ∀ μ x, ‖a‖ * ‖A μ x‖ ≤ M) (μ : Fin 4) (x : Site n) :
    ‖a‖ ^ 3 * ‖Ds2 a U (D1 a U A) μ x‖ ≤ 32 * M := by
  have h1 (i j : Fin 4) (y : Site n) : ‖a‖ ^ 2 * ‖D1 a U A i j y‖ ≤ 4 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_D1_le ha A i j y) (norm_nonneg a)
    linarith [hA j (y + unit n i), hA j y, hA i (y + unit n j), hA i y]
  have h2 := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Ds2_le ha (D1 a U A) μ x)
    (sq_nonneg ‖a‖)
  calc ‖a‖ ^ 3 * ‖Ds2 a U (D1 a U A) μ x‖
      = ‖a‖ ^ 2 * (‖a‖ * ‖Ds2 a U (D1 a U A) μ x‖) := by ring
    _ ≤ _ := h2
    _ ≤ ∑ _ν : Fin 4, 8 * M := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        split_ifs
        · linarith [h1 ν μ (x - unit n ν), h1 ν μ x]
        · linarith
    _ = 32 * M := by simp; ring

/-- `|a|³|Δ_U A_μ|` is at most `16` times a bound of `|a||A|`. -/
theorem norm_pow_three_mul_norm_Lap_le (hU : IsGField G U) (ha : a ≠ 0)
    (hA : ∀ μ x, ‖a‖ * ‖A μ x‖ ≤ M) (μ : Fin 4) (x : Site n) :
    ‖a‖ ^ 3 * ‖Lap a U (A μ) x‖ ≤ 16 * M := by
  have h1 (i : Fin 4) (y : Site n) : ‖a‖ ^ 2 * ‖Dfw a U i (A μ) y‖ ≤ 2 * M := by
    have h := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Dfw_le ha i (A μ) y) (norm_nonneg a)
    linarith [hA μ (y + unit n i), hA μ y]
  have h2 := mul_le_mul_of_nonneg_left (hU.norm_mul_norm_Lap_le ha (A μ) x) (sq_nonneg ‖a‖)
  calc ‖a‖ ^ 3 * ‖Lap a U (A μ) x‖ = ‖a‖ ^ 2 * (‖a‖ * ‖Lap a U (A μ) x‖) := by ring
    _ ≤ _ := h2
    _ ≤ ∑ _ν : Fin 4, 4 * M := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ν _ ↦ by linarith [h1 ν (x - unit n ν), h1 ν x]
    _ = 16 * M := by simp; ring

end LatticeKappa.IsGField

/-! ### The norm at two configurations which are equal on a wide domain -/

namespace RetainedVariational

variable [NeZero N] {G : GaugeGroup N} {S : SeqDom} {D : Set (Site (SequenceAverages.N0 S))}
  {U U' : Config N (SequenceAverages.N0 S)}

/-- **The norm of the background field does not depend on the continuation, up to a constant**
(Core, `lem:support-moved-minimiser`, `eq:support-moved-bounds`): if `U` and `U'` are equal on the
bonds of a wide domain and `U` takes its values in `G`, the norm of `eq:background-bounds` at `U` is
at most `50` times the norm at `U'`.  Off `Ω₁`, where the differences read the configurations beyond
the domain, the spacing is `a₀` and the transports of `U` preserve the norm. -/
theorem backgroundFieldNorm_le_of_eqOn_bondsOf (hD : WideDom S D) (hU : IsGField G U)
    (h : ∀ i, ∀ x ∈ bondsOf D i, U i x = U' i x) (A : Form1 N (SequenceAverages.N0 S)) :
    backgroundFieldNorm U A ≤ 50 * backgroundFieldNorm U' A := by
  set M := landauFieldNorm U' (fun _ ↦ 1) A
  have hM : 0 ≤ M := landauFieldNorm_nonneg U' _ (fun _ ↦ zero_le_one) A
  have ha : aC S ≠ 0 := aC_ne S
  have ha₀ : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  have hA (μ : Fin 4) (x) : ‖aC S‖ * ‖A μ x‖ ≤ M :=
    ha₀ ▸ (mul_le_mul_of_nonneg_right (a0_le_vectorBlockSpacing S x) (norm_nonneg _)).trans
      (vectorBlockSpacing_mul_norm_le_landauFieldNorm U' A μ x)
  let X : Finset (Site (SequenceAverages.N0 S)) := D.toFinite.toFinset
  have hX (x) : x ∈ X ↔ x ∈ D := D.toFinite.mem_toFinset
  have hUX : WilsonLoop.EqOnBondsIn X U U' := fun b hb ↦
    have hb := WilsonLoop.mem_bondsIn.1 hb
    h b.1 b.2 ⟨(hX _).1 hb.1, (hX _).1 hb.2⟩
  -- a site of `Ω₁`, or a site of the spacing `a₀`
  have hcase (x : Site (SequenceAverages.N0 S)) :
      (∀ y, Blocks.dinf x y ≤ 2 → y ∈ X) ∨ vectorBlockSpacing S x = ‖aC S‖ := by
    by_cases hx : x ∈ S.toDomSeq.Ω 1
    · refine .inl fun y hy ↦ (hX y).2 (hD y x (S.mem_toDomSeq_Ω.mp hx) ?_)
      have hL := S.Lpos
      rw [Blocks.dinf_comm]
      omega
    · refine .inr ?_
      have hs : S.toDomSeq.sc x = 0 := by
        by_contra hs
        exact hx ((S.toDomSeq.mem_iff x 1).2 (Nat.pos_of_ne_zero hs))
      rw [vectorBlockSpacing, hs, pow_zero, mul_one, ha₀]
  have h₁ : landauFieldNorm U (fun _ ↦ 1) A ≤ 2 * M := by
    have hv := landauValueNorm_le_of_pow_mul_le (S := S) 1 A (M := 2 * M) fun μ x ↦ by
      rw [pow_one]
      linarith [vectorBlockSpacing_mul_norm_le_landauFieldNorm U' A μ x]
    have hg := landauValueNorm_le_of_pow_mul_le (S := S) 2
      (fun p : Fin 4 × Fin 4 ↦ Dfw (aC S) U p.1 (A p.2)) (M := 2 * M) fun p x ↦ by
        rcases hcase x with hx | hx
        · rw [WilsonLoop.Dfw_congr _ hUX _ _ (hx x (by simp))
            (hx _ ((WilsonLoop.dinf_self_add_unit x _).trans one_le_two))]
          linarith [vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm U' A p.1 p.2 x]
        · rw [hx]
          have h := mul_le_mul_of_nonneg_left
            (hU.norm_mul_norm_Dfw_le ha p.1 (A p.2) x) (norm_nonneg (aC S))
          linarith [hA p.2 (x + unit _ p.1), hA p.2 x]
    exact max_le (by simpa using hv) (by simpa using hg)
  have h₂ : landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) ≤
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (Ds2 (aC S) U' (D1 (aC S) U' A)) + 32 * M := by
    refine mod_cast landauValueNorm_le_of_pow_mul_le (S := S) 3 _ fun μ x ↦ ?_
    rcases hcase x with hx | hx
    · rw [WilsonLoop.Ds2_D1_congr _ hUX A μ hx]
      have := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := S) 3
        (Ds2 (aC S) U' (D1 (aC S) U' A)) μ x
      push_cast at this ⊢
      linarith
    · rw [hx]
      have := landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
        (Ds2 (aC S) U' (D1 (aC S) U' A))
      push_cast
      linarith [hU.norm_pow_three_mul_norm_Ds2_D1_le ha hM hA μ x]
  have h₃ : landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) U (A i)) ≤
      landauValueNorm (S := S) (fun _ ↦ 1) (-3) (fun i ↦ Lap (aC S) U' (A i)) + 16 * M := by
    refine mod_cast landauValueNorm_le_of_pow_mul_le (S := S) 3 _ fun μ x ↦ ?_
    rcases hcase x with hx | hx
    · rw [WilsonLoop.Lap_congr _ hUX _ (hx x (by simp))
        (fun ν ↦ hx _ ((WilsonLoop.dinf_self_add_unit x ν).trans one_le_two))
        fun ν ↦ hx _ ((WilsonLoop.dinf_self_sub_unit x ν).trans one_le_two)]
      have := vectorBlockSpacing_pow_mul_norm_le_landauValueNorm (S := S) 3
        (fun i ↦ Lap (aC S) U' (A i)) μ x
      push_cast at this ⊢
      linarith
    · rw [hx]
      have := landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
        (fun i ↦ Lap (aC S) U' (A i))
      push_cast
      linarith [hU.norm_pow_three_mul_norm_Lap_le ha hA μ x]
  have h₄ := landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
    (Ds2 (aC S) U' (D1 (aC S) U' A))
  have h₅ := landauValueNorm_nonneg (S := S) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3)
    (fun i ↦ Lap (aC S) U' (A i))
  unfold backgroundFieldNorm
  linarith

end RetainedVariational

end CoreLean
