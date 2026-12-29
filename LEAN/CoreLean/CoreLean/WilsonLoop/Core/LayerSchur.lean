module

public import CoreLean.ULPG
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The test of Schur for bonds of the layers

The exponential kernel in the distance `d` of `def:distance` has the same row and column
bounds. The cost of passing from points to bonds is the maximum number of bonds starting
at a point, at most eight over the layers and four on any one layer.

## Main statements in `CoreLean.WilsonLoop.LayerSchur`

* `sum_exp_neg_dF_le_of_card_le` bounds the sum over a finite set with at most `nb` bonds
  at each first end, even for a row outside the set. `sum_exp_neg_dF_le` is the one-layer case.
* `sum_hs2_apply_le_of_card_le` gives the squared Hilbert–Schmidt norm bound for an operator
  between two such sets. `sum_hs2_apply_le` specialises to one layer with the constant of
  the proof of `lem:unit-second-entry`(ii).
* `kernel_pair_le_of_row_sum_le` and `kernel_pair_le_of_card_le` give the pairing bound
  from a row estimate or from the multiplicity of the first ends.

## References

* Core, `lem:summation`, `lem:local-inverse`(i), `lem:unit-localised-positivity`,
  `lem:unit-second-entry`(ii).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.LayerSchur

open Lattices SeqDom SequenceIndex WalkLocal WalkFamilies

variable {T : SeqDom} {R : Finset (LBond T)} {nb n : ℕ} {δ ρ : ℝ}

open Classical in
/-- The multiplicity of a first end in `lem:local-inverse`(i), counted on the subtype of bonds. -/
private theorem card_filter_layerInitialCenter (R : Finset (LBond T)) (y : Bp T) :
    (Finset.univ.filter fun c : R ↦ layerInitialCenter c.1 = y).card =
      (R.filter fun c ↦ layerInitialCenter c = y).card := by
  have h := congrArg Finset.card (Finset.filter_attach (fun c ↦ layerInitialCenter c = y) R)
  rw [Finset.card_map, Finset.card_attach] at h
  exact h

open Classical in
/-- **At most four bonds of one layer at a first end** (Core, `lem:unit-second-entry`(ii)).
This is `WalkFamilies.fiber_card_le_four` for a finite set of bonds, in the form of the
multiplicity hypothesis of `lem:local-inverse`(i). -/
theorem card_filter_layerInitialCenter_le_four (hRM : T.L ≤ T.R * T.L ^ T.mM)
    (hR : ∀ c ∈ R, c.1.1 = n) (y : Bp T) :
    (R.filter fun c ↦ layerInitialCenter c = y).card ≤ 4 := by
  rw [← card_filter_layerInitialCenter]
  exact fiber_card_le_four T hRM R n hR y

open Classical in
/-- **The exponential row sum at a bond of the set** (Core, `lem:local-inverse`(i)).
Pass from the block points of `WalkFamilies.row_sum_le` to the fine first ends. -/
private theorem sum_exp_neg_dF_le_of_mem
    (hnb : ∀ y : Bp T, (R.filter fun c ↦ layerInitialCenter c = y).card ≤ nb)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hρ : 0 < ρ) (hδ : ρ / 2 ≤ δ)
    (hr : summationR1 T.L (1 / 2) ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {c : LBond T} (hc : c ∈ R) :
    ∑ c' ∈ R, Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤
      nb * summationC1 T.L (1 / 2) ρ := by
  have h := row_sum_le T R nb (fun y ↦ (card_filter_layerInitialCenter R y).trans_le (hnb y))
    (by norm_num : (0 : ℝ) < 1 / 2) hρ hr ⟨c, hc⟩
  rw [← Finset.sum_coe_sort R]
  refine (Finset.sum_le_sum fun c' _ ↦ ?_).trans h
  refine Real.exp_le_exp.mpr ?_
  unfold dB
  rw [layerInitialCenter_val T hRM, layerInitialCenter_val T hRM, neg_mul,
    one_div, inv_mul_eq_div]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hδ (T.dF_nonneg _ _))

open Classical in
/-- **The exponential row sum over the layers** (Core, `lem:local-inverse`(i), `eq:summation`).
At most `nb` bonds of `R` start at each point. The row bond need not belong to `R`.
Use `ρ = 2δ` for the full rate of `lem:unit-second-entry`(ii), or `ρ = δ` for the bound
of `lem:unit-localised-positivity`. For all layers take `R = univ`, `nb = 8` and
`WalkFamilies.fiber_card_le`. -/
theorem sum_exp_neg_dF_le_of_card_le
    (hnb : ∀ y : Bp T, (R.filter fun c ↦ layerInitialCenter c = y).card ≤ nb)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hρ : 0 < ρ) (hδ : ρ / 2 ≤ δ)
    (hr : summationR1 T.L (1 / 2) ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (c : LBond T) :
    ∑ c' ∈ R, Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤
      nb * summationC1 T.L (1 / 2) ρ := by
  -- Use a representative of the first end if possible. Otherwise adding c fills an empty fibre.
  by_cases h : ∃ d ∈ R, layerInitialCenter d = layerInitialCenter c
  · obtain ⟨d, hd, he⟩ := h
    have e : cm d = cm c := by
      unfold cm
      rw [← layerInitialCenter_val T hRM, ← layerInitialCenter_val T hRM, he]
    rw [← e]
    exact sum_exp_neg_dF_le_of_mem hnb hRM hρ hδ hr hd
  obtain rfl | ⟨d, hd⟩ := R.eq_empty_or_nonempty
  · rw [Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (summationC1_nonneg ..)
  have hpos : 1 ≤ nb := by
    apply le_trans _ (hnb (layerInitialCenter d))
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert c R)
    fun _ _ _ ↦ (Real.exp_pos _).le).trans
      (sum_exp_neg_dF_le_of_mem ?_ hRM hρ hδ hr (Finset.mem_insert_self c R))
  intro y
  rw [Finset.filter_insert]
  split_ifs with hy
  · subst y
    rw [Finset.filter_eq_empty_iff.mpr (fun d hd he ↦ h ⟨d, hd, he⟩)]
    simpa using hpos
  · exact hnb y

variable {A A' : Set (LBond T)}

open Classical in
/-- **The sum of `e^{-δd}` over the bonds of one layer** (`lem:summation`): for a set `A` of bonds
of the layer `n` and any bond `c`, `Σ_{c' ∈ A} e^{-δd(c₋, c'₋)} ≤ 4c₁(½, 2δ)`, if
`RM ≥ r₁(½, 2δ)`. -/
theorem sum_exp_neg_dF_le (hA : ∀ c ∈ A, c.1.1 = n) (hRM : T.L ≤ T.R * T.L ^ T.mM) (hδ : 0 < δ)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (c : LBond T) :
    ∑ c' ∈ Finset.univ.filter (· ∈ A), Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤
      4 * summationC1 T.L (1 / 2) (2 * δ) := by
  have h := card_filter_layerInitialCenter_le_four (R := Finset.univ.filter (· ∈ A))
    hRM (fun d hd ↦ hA d (Finset.mem_filter.mp hd).2)
  simpa only [Nat.cast_ofNat] using
    sum_exp_neg_dF_le_of_card_le h hRM (by positivity) (mul_div_cancel_left₀ δ two_ne_zero).le hr c

/-- The row and column bounds for the majorant of `lem:unit-localised-positivity` follow
from the same exponential sum, by symmetry of the distance. -/
private theorem sum_mul_exp_neg_dF_le {c : LBond T} {C K : ℝ} (hC : 0 ≤ C)
    (h : ∑ d ∈ R, Real.exp (-(δ * T.dF (cm c) (cm d))) ≤ K) :
    (∑ d ∈ R, C * Real.exp (-(δ * T.dF (cm c) (cm d))) ≤ C * K) ∧
    (∑ d ∈ R, C * Real.exp (-(δ * T.dF (cm d) (cm c))) ≤ C * K) := by
  simp only [T.dF_comm _ (cm c), ← Finset.mul_sum, and_self]
  exact mul_le_mul_of_nonneg_left h hC

variable {N : ℕ} [NeZero N]
  {X : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}

open Classical in
/-- **The test of Schur for the layers** (Core, the proofs of `lem:local-inverse`(i) and
`lem:unit-second-entry`(ii)). Each of the two sets has at most `nb` bonds per first end.
A bound of `C e^{-δd}` on the entries in operator norm gives a bound of `√N C nb c₁(½, ρ)`
in Hilbert–Schmidt norm for `δ ≥ ρ/2`. The input is supported on `R`. -/
theorem sum_hs2_apply_le_of_card_le {R' : Finset (LBond T)}
    (hR : ∀ y : Bp T, (R.filter fun c ↦ layerInitialCenter c = y).card ≤ nb)
    (hR' : ∀ y : Bp T, (R'.filter fun c ↦ layerInitialCenter c = y).card ≤ nb)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hρ : 0 < ρ) (hδ : ρ / 2 ≤ δ)
    (hr : summationR1 T.L (1 / 2) ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ c ∈ R', ∀ c' ∈ R, ∀ Z,
      ‖entry X c c' Z‖ ≤ C * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖)
    {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c ∉ R, μ c = 0) :
    ∑ c ∈ R', hs2 (X μ c) ≤
      N * (C * (nb * summationC1 T.L (1 / 2) ρ)) ^ 2 * ∑ c ∈ R, hs2 (μ c) := by
  have key := kernel_image_le R' R (entry X)
    (fun c c' ↦ C * Real.exp (-(δ * T.dF (cm c) (cm c')))) (fun _ _ ↦ by positivity) hX
    (fun c _ ↦ (sum_mul_exp_neg_dF_le hC (sum_exp_neg_dF_le_of_card_le hR hRM hρ hδ hr c)).1)
    (fun c _ ↦ (sum_mul_exp_neg_dF_le hC (sum_exp_neg_dF_le_of_card_le hR' hRM hρ hδ hr c)).2) μ
  simpa only [apply_eq_sum_entry_supp X R μ hμ] using key

open Classical in
/-- **The test of Schur for one layer** (Core, the proof of `lem:unit-second-entry`(ii)): if `A` and
`A'` are sets of bonds of one layer, the entries of the operator `X` from `A` to `A'` satisfy
`‖X[c, c'] Z‖ ≤ C e^{-δd(c₋, c'₋)} ‖Z‖`, and `RM ≥ r₁(½, 2δ)`, then
`Σ_{c ∈ A'} |(Xμ)(c)|² ≤ N (4C c₁(½, 2δ))² Σ_c |μ(c)|²` for every `μ` supported on `A`. -/
theorem sum_hs2_apply_le (hA : ∀ c ∈ A, c.1.1 = n) (hA' : ∀ c ∈ A', c.1.1 = n)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hδ : 0 < δ)
    (hr : summationR1 T.L (1 / 2) (2 * δ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ c ∈ A', ∀ c' ∈ A, ∀ Z,
      ‖entry X c c' Z‖ ≤ C * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖)
    {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c ∉ A, μ c = 0) :
    ∑ c ∈ Finset.univ.filter (· ∈ A'), hs2 (X μ c) ≤
      N * (4 * C * summationC1 T.L (1 / 2) (2 * δ)) ^ 2 * ∑ c, hs2 (μ c) := by
  rw [sum_hs2_filter A μ hμ]
  have key := sum_hs2_apply_le_of_card_le (X := X) (μ := μ)
    (card_filter_layerInitialCenter_le_four (R := Finset.univ.filter (· ∈ A)) hRM
      fun d hd ↦ hA d (Finset.mem_filter.mp hd).2)
    (card_filter_layerInitialCenter_le_four (R := Finset.univ.filter (· ∈ A')) hRM
      fun d hd ↦ hA' d (Finset.mem_filter.mp hd).2)
    hRM (by positivity) (mul_div_cancel_left₀ δ two_ne_zero).le hr hC
    (fun c hc c' hc' ↦ hX c (Finset.mem_filter.mp hc).2 c' (Finset.mem_filter.mp hc').2)
    fun c hc ↦ hμ c fun h ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
  simpa only [Nat.cast_ofNat, ← mul_assoc, mul_comm C (4 : ℝ)] using key

/-! ### The Hilbert–Schmidt pairing -/

variable {e : LBond T → LBond T → Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- **Schur's test for the pairing with an exponentially bounded kernel** (Core,
`lem:unit-localised-positivity`). A row bound `K` for `e^{-δd}` suffices, including when
the kernel is weighted by the double commutator in `eq:ims-localisation`. -/
theorem kernel_pair_le_of_row_sum_le {C K : ℝ} (hC : 0 ≤ C)
    (he : ∀ c ∈ R, ∀ c' ∈ R, ∀ Z,
      ‖e c c' Z‖ ≤ C * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖)
    (hrow : ∀ c ∈ R, ∑ c' ∈ R, Real.exp (-(δ * T.dF (cm c) (cm c'))) ≤ K)
    (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤
      √N * (C * K) * ∑ c ∈ R, hs2 (μ c) :=
  kernel_pair_le R e (fun c c' ↦ C * Real.exp (-(δ * T.dF (cm c) (cm c'))))
    (fun _ _ ↦ by positivity) he (fun c hc ↦ (sum_mul_exp_neg_dF_le hC (hrow c hc)).1)
    (fun c hc ↦ (sum_mul_exp_neg_dF_le hC (hrow c hc)).2) μ

open Classical in
/-- **Schur's test for the pairing on bonds of the layers** (Core, `lem:local-inverse`(i),
`lem:unit-localised-positivity`). At most `nb` bonds per first end give the coefficient
`√N C nb c₁(½, ρ)` for entries bounded by `C e^{-δd}` with `δ ≥ ρ/2`. -/
theorem kernel_pair_le_of_card_le
    (hnb : ∀ y : Bp T, (R.filter fun c ↦ layerInitialCenter c = y).card ≤ nb)
    (hRM : T.L ≤ T.R * T.L ^ T.mM) (hρ : 0 < ρ) (hδ : ρ / 2 ≤ δ)
    (hr : summationR1 T.L (1 / 2) ρ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ c ∈ R, ∀ c' ∈ R, ∀ Z,
      ‖e c c' Z‖ ≤ C * Real.exp (-(δ * T.dF (cm c) (cm c'))) * ‖Z‖)
    (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    ‖∑ c ∈ R, ∑ c' ∈ R, ntr ((μ c)ᴴ * e c c' (μ c'))‖ ≤
      √N * (C * (nb * summationC1 T.L (1 / 2) ρ)) * ∑ c ∈ R, hs2 (μ c) :=
  kernel_pair_le_of_row_sum_le hC he (fun c _ ↦ sum_exp_neg_dF_le_of_card_le hnb hRM hρ hδ hr c) μ

end CoreLean.WilsonLoop.LayerSchur
