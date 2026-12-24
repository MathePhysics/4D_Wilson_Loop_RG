module

public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import BakerCampbellHausdorff.ExpBounds

@[expose] public section

/-!
# The average of a field near the trivial field

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:unit-average-bond`, "A
bounded holomorphic function") bounds the average `M(U)(c) = e^{iβ_c(U)} U([c])` of a field `U`
whose loops of `c` and straight transport `U([c])` are near `1`: the logarithms of the loops are
small, hence so is their weighted mean `β_c(U)`, the weights summing to at most `1`, and
`‖M(U)(c) - 1‖ ≤ (e^{‖β_c‖} - 1) + e^{‖β_c‖} ‖U([c]) - 1‖`.  This file proves these bounds for
the abstract average of upstream's `CoreLean.Average`, and for the block average of a field whose
values on the bonds of the two blocks `B^1(c)` of `c` are near `1`.

## Main statements

* `CoreLean.Average.sum_norm_wt_le_one`: the weights `w_x` of the average sum to at most `1` over
  the triples `(x, Γ, Γ')`; `CoreLean.Average.norm_wsum_le`: a weighted sum of matrices of norms
  at most `e` has a norm at most `e`.
* `CoreLean.Average.norm_beta_le`: `‖β_c‖ ≤ λ` if the logarithms of the loops have norms at most
  `λ`.
* `CoreLean.Average.norm_avg_sub_one_le`: `‖M(U)(c) - 1‖ ≤ e^λ (1 + κ) - 1` if, moreover,
  `‖U([c]) - 1‖ ≤ κ`; it holds in both branches of the average.
* `CoreLean.Config.norm_blockAverage_sub_one_le`: for a field whose values on the bonds of
  `B^1(c)`, and their inverses, lie within `e^s - 1` of `1`, with `e^{6Ls} - 1 ≤ 1/2`,
  `‖M(U)(c) - 1‖ ≤ e^{2(e^{6Ls} - 1)} e^{Ls} - 1`.

## Implementation notes

The statements on the abstract average ask nothing of the domain `inN` of the logarithm: the
bound on the logarithms is asked only of the loops in `inN`, and the second branch of the average
(`U([c])`) satisfies the bound as well.  The loops of `c` have at most `6L` bonds
(`WilsonLoop.length_lpathZ_le`) and `[c]` has `L`; both run in `B^1(c)`
(`WilsonLoop.blockPair_of_mem_blockPaths`), where the transports are bounded by
`Config.norm_hol_sub_one_le_exp` (`Lattice/ConfigHol.lean`); the logarithms are bounded by
upstream's `RegularAverages.norm_LogM_le`.

Upstream's `RegularAverages.wt_sum_norm` and `RegularAverages.norm_wsum_le` are the case
`P = P'` with nonempty index sets, where the weights sum to exactly `1`; the statements here ask
neither.  Upstream's `RetainedDataExtension.dataExtension_avgM_reference_stability` is a relative
bound, `‖M(U)(c) Z⁻¹ - 1‖ ≤ 25 L d`, for gauge fields `U` with values in `G` within `d` of a
straight reference field with the average `Z`; `Config.norm_blockAverage_sub_one_le` is an absolute
bound, against the trivial field, for complex fields whose values need not be unitary.

## References

* Core, `def:average`, `eq:average-exponent`, `lem:unit-average-bond` (proof).
-/

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- **The weights of the average sum to at most `1`**: `Σ_{x, Γ, Γ'} |w_x| ≤ 1`.  For `P = P'`
with `ι` and all the sets of paths nonempty, the sum is `1` (upstream's
`RegularAverages.wt_sum_norm`). -/
theorem sum_norm_wt_le_one : ∑ x, ∑ _Γ : P x, ∑ _Γ' : P' x, ‖wt P P' x‖ ≤ 1 := by
  have hx : ∀ x, ∑ _Γ : P x, ∑ _Γ' : P' x, ‖wt P P' x‖ ≤ (Fintype.card ι : ℝ)⁻¹ := fun x ↦ by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wt, norm_inv, norm_mul,
      Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (Fintype.card (P x)) with hb | hb
    · simp [hb]
    rcases Nat.eq_zero_or_pos (Fintype.card (P' x)) with hc | hc
    · simp [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with ha | ha
    · simp [ha]
    exact le_of_eq (by field_simp)
  calc ∑ x, ∑ _Γ : P x, ∑ _Γ' : P' x, ‖wt P P' x‖ ≤ ∑ _x : ι, (Fintype.card ι : ℝ)⁻¹ :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 1 := mul_inv_le_one

/-- **A weighted sum of matrices bounded by `e` is bounded by `e`**:
`‖Σ_{x, Γ, Γ'} w_x E_{xΓΓ'}‖ ≤ e` if `‖E_{xΓΓ'}‖ ≤ e` and `0 ≤ e`, for any families of paths
(`sum_norm_wt_le_one`).  Upstream's `RegularAverages.norm_wsum_le` is the case `P = P'` with
nonempty index sets. -/
theorem norm_wsum_le (E : ∀ x, P x → P' x → Matrix (Fin N) (Fin N) ℂ) {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ x Γ Γ', ‖E x Γ Γ'‖ ≤ e) :
    ‖∑ x, ∑ Γ, ∑ Γ', wt P P' x • E x Γ Γ'‖ ≤ e :=
  calc ‖∑ x, ∑ Γ, ∑ Γ', wt P P' x • E x Γ Γ'‖
      ≤ ∑ x, ∑ _Γ : P x, ∑ _Γ' : P' x, ‖wt P P' x‖ * e := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ' _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hE x Γ Γ') (norm_nonneg _)
    _ = (∑ x, ∑ _Γ : P x, ∑ _Γ' : P' x, ‖wt P P' x‖) * e := by simp only [Finset.sum_mul]
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right sum_norm_wt_le_one he
    _ = e := one_mul e

variable {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  {g : ∀ x, P x → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g' : ∀ x, P' x → (Matrix (Fin N) (Fin N) ℂ)ˣ} {k : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`‖β_c‖ ≤ λ`** (`eq:average-exponent`) if the logarithms of all the loops `ℓ_c(x, Γ, Γ')`
have norms at most `λ`. -/
theorem norm_beta_le {lam : ℝ} (hlam : 0 ≤ lam)
    (hlog : ∀ x Γ Γ', ‖log (loop g h g' k x Γ Γ')‖ ≤ lam) : ‖beta log g h g' k‖ ≤ lam :=
  norm_wsum_le _ hlam fun x Γ Γ' ↦ by simpa [norm_smul] using hlog x Γ Γ'

/-- **The average of a field near the trivial field** (Core, the proof of
`lem:unit-average-bond`): if the logarithms of the loops of `c` which lie in the domain `inN` have
norms at most `λ ≥ 0` and the straight transport `k = U([c])` lies within `κ` of `1`, then
`‖M(U)(c) - 1‖ ≤ e^λ (1 + κ) - 1`, that is `(e^λ - 1) + e^λ κ`.  In the first branch of the
average, `M(U)(c) = e^{iβ_c} k` with `‖β_c‖ ≤ λ` (`norm_beta_le`); in the second, `M(U)(c) = k`. -/
theorem norm_avg_sub_one_le {inN : GLN → Prop} {lam κ : ℝ} (hlam : 0 ≤ lam)
    (hlog : ∀ x Γ Γ', inN (loop g h g' k x Γ Γ') → ‖log (loop g h g' k x Γ Γ')‖ ≤ lam)
    (hk : ‖(k : Mat) - 1‖ ≤ κ) :
    ‖((avg inN log g h g' k : GLN) : Mat) - 1‖ ≤ Real.exp lam * (1 + κ) - 1 := by
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hk
  have he := Real.add_one_le_exp lam
  unfold avg
  split_ifs with hin
  · have hβ := norm_beta_le hlam fun x Γ Γ' ↦ hlog x Γ Γ' (hin x Γ Γ')
    have hE : ‖exp (Complex.I • beta log g h g' k) - 1‖ ≤ Real.exp lam - 1 := by
      refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans (sub_le_sub_right ?_ 1)
      rw [norm_smul, Complex.norm_I, one_mul]
      exact Real.exp_le_exp.2 hβ
    have hprod := List.norm_prod_sub_one_le [exp (Complex.I • beta log g h g' k), (k : Mat)]
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hprod
    rw [Units.val_mul, expU_val]
    refine hprod.trans (sub_le_sub_right ?_ 1)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (Real.exp_pos lam).le
  · nlinarith

end Average

open LatticePaths BlockPaths AverageHolo WilsonLoop

/-- **The block average of a field near the trivial field on the two blocks of a bond** (Core,
the proof of `lem:unit-average-bond`, "A bounded holomorphic function"): if the values of `U` on
the bonds of the two blocks `B^1(c)` of the bond `c` from `y` in the direction `μ`, and their
inverses, lie within `e^s - 1` of `1`, and `η = e^{6Ls} - 1 ≤ 1/2`, then
`‖M(U)(c) - 1‖ ≤ e^{2η} e^{Ls} - 1`; for odd `L`, a block lattice with at least two points per
side, and every radius `r` of the domain of the logarithm.  In the proof, the loops of `c`, of at
most `6L` bonds in `B^1(c)`, lie within `η` of `1`, so that their logarithms have norms at most
`2η`, and `[c]`, of `L` bonds, lies within `e^{Ls} - 1` of `1` (`Average.norm_avg_sub_one_le`). -/
theorem Config.norm_blockAverage_sub_one_le {r : ℝ} {L m : ℕ} [NeZero (L * m)] (hL : Odd L)
    (hm : 2 ≤ m) {μ : Fin 4} {y : Site m} {U : Config N (L * m)} {s : ℝ} (hs : 0 ≤ s)
    (hU : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ‖((U σ w : GLN) : Mat) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(((U σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp s - 1)
    (h6 : Real.exp (6 * L * s) - 1 ≤ 1 / 2) :
    ‖((U.blockAverage r L μ y : GLN) : Mat) - 1‖ ≤
      Real.exp (2 * (Real.exp (6 * L * s) - 1)) * Real.exp (L * s) - 1 := by
  have hη : 0 ≤ Real.exp (6 * L * s) - 1 := by
    have := Real.add_one_le_exp (6 * L * s)
    have : 0 ≤ 6 * (L : ℝ) * s := by positivity
    linarith
  have hk : ‖((U.hol (segZ μ (scaleSite L y) (L : ℤ)) : GLN) : Mat) - 1‖ ≤
      Real.exp (L * s) - 1 := by
    have h := Config.norm_hol_sub_one_le_exp hU
      (γ := segZ μ (scaleSite L y) (L : ℤ)) (blockPair_of_mem_blockPaths hL hm μ y 0).2.2.2
    rwa [length_segZ, Int.natAbs_natCast] at h
  unfold Config.blockAverage avgG avgZ
  refine (Average.norm_avg_sub_one_le (lam := 2 * (Real.exp (6 * L * s) - 1)) (by positivity)
    (fun x Γ Γ' _ ↦ ?_) hk).trans_eq (by ring)
  rw [loop_eq_holZ, Average.logU]
  have hlen : ((lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ').length : ℝ) *
      s ≤ 6 * L * s := by
    refine mul_le_mul_of_nonneg_right ?_ hs
    exact_mod_cast length_lpathZ_le hL (scaleSite L y) μ x Γ Γ'
  have hl := (Config.norm_hol_sub_one_le_exp hU fun t ht ↦ blockPair_of_mem_lpathZ hL hm ht).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hlen) 1)
  exact (RegularAverages.norm_LogM_le (hl.trans h6)).trans (by linarith)

end CoreLean
