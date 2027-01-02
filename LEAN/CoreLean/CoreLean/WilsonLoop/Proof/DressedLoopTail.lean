module

public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# The deviation species of a dressed loop — [WL] `lem:tail-to-sum`

The groups of the deviation species of a dressed loop satisfy the bound of each insertion by the
deviation of the background in its comparison region (`eq:per-insertion`) and the tail clause
(`eq:tail-clause`), which are clauses of `DressedLoopForm.IsDressedCore`.  [WL] `lem:tail-to-sum`
recovers from them the weighted bound of their sum at a traversal by the deviation `δ*_𝔫(U)`
(`eq:weighted-deviation-sum`):

`Σ_{W ∋ 𝔫} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖ ≤ C_χ ρ̃_k δ*_𝔫(U)`.

## Main statements

* `DressedLoopForm.weight_mul_le_tailCoeff_mul_deviationLevel`: the bound of one group,
  `e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖ ≤ e^{ν σ(W) + ν_e ext(W)} β_W m_{t^{(k)}_𝔫(W)}`.
* `DressedLoopForm.tsum_deviationGroups_le_of_perInsertion`: **[WL] `lem:tail-to-sum`**, at a
  configuration `U` at which the groups satisfy `eq:per-insertion` and `eq:tail-clause`, with
  the summability of the sum (`summable_deviationGroups_of_perInsertion`).
* `DressedLoopForm.IsDressedCore.tsum_deviationGroups_le`: the same at the background of the term,
  from the clauses of `IsDressedCore`.

## Implementation notes

* Each group `W` of the deviation species with `𝔫` in an interval has a traversal `𝔪 ⊂ 𝔫` of its
  step in its interval (`InsertionGroup.exists_mem_traversalsAt_liesIn`); its comparison region at
  `𝔪` lies in `Ω_k` (a clause) and within `R_t` of `𝔫` for `t = t^{(k)}_𝔫(W)`
  (`InsertionGroup.stepReachIndex_spec`), so that its plaquettes belong to `𝒫_t(𝔫)` and
  `e^{θ(W)} ‖Y_W‖ ≤ β_W m_t`.  The sum over the groups is then the summation by parts
  `tsum_mul_deviationLevel_le`.

## References

* [WL] `lem:tail-to-sum`, `eq:per-insertion`, `eq:tail-clause`, `eq:weighted-deviation-sum`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace DressedLoopForm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k} {κ : Type*}
  [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
  {γ : κ → List (Bond C.size)} {F : DressedLoopForm t γ (d := d)} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- The weighted coefficients of the tail clause are nonnegative where the coefficients `b_W` of
`eq:per-insertion` are. -/
theorem tailCoeff_nonneg {W : TermGroup C γ t.label.ord_le} (hW : 0 ≤ F.perInsertionCoeff W) :
    0 ≤ F.tailCoeff c W := by
  unfold tailCoeff
  positivity

/-- **The bound of one group of the deviation species** ([WL], the proof of `lem:tail-to-sum`):
if `𝔫` is in an interval of the group `W`, whose comparison regions lie in `Ω_k` and which
satisfies `eq:per-insertion` at `U` with a number `y_W` in the place of `‖Y_W‖`, then
`e^{θ(W) + ν σ(W) + ν_e ext(W)} y_W ≤ e^{ν σ(W) + ν_e ext(W)} β_W m_t` for
`t = t^{(k)}_𝔫(W)`: the comparison region at a traversal `𝔪 ⊂ 𝔫` of the step of `W` lies within
`R_t` of `𝔫`, so that its plaquettes belong to `𝒫_t(𝔫)`. -/
theorem weight_mul_le_tailCoeff_mul_deviationLevel {𝔫 : κ × ℕ} {U : GField G C.size}
    {y : TermGroup C γ t.label.ord_le → ℝ} {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.deviationGroups 𝔫) (hcoeff : 0 ≤ F.perInsertionCoeff W)
    (hΩ : ∀ 𝔪 ∈ W.2.traversals C.M, W.comparisonRegion 𝔪 ⊆ t.label.Ω k)
    (hY : ∀ 𝔪 ∈ W.2.traversals C.M,
      Real.exp (F.θ W) * y W ≤ F.perInsertionCoeff W * W.insertionDeviation 𝔪 U) :
    Real.exp (F.θ W + W.sizeWeight c.ν Λ) * y W ≤ F.tailCoeff c W *
      deviationLevel (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k) (boxConstant * C.M) U
        (W.stepReachIndex (C.L ^ k) 𝔫) := by
  set τ := W.stepReachIndex (C.L ^ k) 𝔫
  have hsc := W.termGroupScale_eq_side_div
  obtain ⟨𝔪, h𝔪, h⟩ := W.2.exists_mem_traversalsAt_liesIn (pow_pos C.L_pos _)
    (pow_dvd_pow _ W.1.isLt) hW.2
  rw [← W.traversals_eq_traversalsAt] at h𝔪
  change TraversalLiesIn (termGroupScale W) _ _ _ at h
  rw [hsc] at h
  have hR : 0 < boxConstant * C.M * C.L ^ k := by
    have := C.L_pos
    unfold boxConstant CubeSystem.M
    positivity
  obtain ⟨hτ1, hτ⟩ := W.2.stepReachIndex_spec (M := C.M) (R₀ := boxConstant * C.M)
    (InsertionGroup.traversalSites_nonempty_of_mem_traversalsAt hW.2) hR
  change 1 ≤ τ at hτ1
  have hsub : plaquettesMeeting (W.comparisonRegion 𝔪) ⊆ nearPlaquettes (t.label.Ω k)
      (traversalSites γ (C.L ^ k) 𝔫) (boxConstant * C.M * (τ + 1) * C.L ^ k) :=
    subset_inter (plaquettesMeeting_mono (hΩ 𝔪 h𝔪)) (plaquettesMeeting_mono (hτ 𝔪 h𝔪 h))
  have hdev : W.insertionDeviation 𝔪 U ≤ W.2.domain.card * (termGroupScale W : ℝ) ^ 2 *
      deviationLevel (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k)
        (boxConstant * C.M) U τ := by
    rw [deviationLevel_of_ne_zero _ _ _ _ _ (Nat.one_le_iff_ne_zero.1 hτ1),
      TermGroup.insertionDeviation, InsertionGroup.insertionDeviation, ← hsc]
    exact mul_le_mul_of_nonneg_left (maxPlaqDev_mono U hsub) (by positivity)
  calc Real.exp (F.θ W + W.sizeWeight c.ν Λ) * y W
      = Real.exp (W.sizeWeight c.ν Λ) * (Real.exp (F.θ W) * y W) := by
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp (W.sizeWeight c.ν Λ) * (F.perInsertionCoeff W *
          (W.2.domain.card * (termGroupScale W : ℝ) ^ 2 * deviationLevel (t.label.Ω k)
            (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k) (boxConstant * C.M) U τ)) :=
        mul_le_mul_of_nonneg_left ((hY 𝔪 h𝔪).trans (mul_le_mul_of_nonneg_left hdev hcoeff))
          (Real.exp_pos _).le
    _ = _ := by
        unfold tailCoeff
        ring

variable {𝔫 : κ × ℕ} {U : GField G C.size} {y : TermGroup C γ t.label.ord_le → ℝ}

/-- **The weighted sum of the deviation species converges** under the hypotheses of
`lem:tail-to-sum` (`tsum_deviationGroups_le_of_perInsertion`): its terms are at most
`e^{ν σ(W) + ν_e ext(W)} β_W max_p |U(∂p) - 1|`. -/
theorem summable_deviationGroups_of_perInsertion (hy : 0 ≤ y)
    (hcoeff : ∀ W ∈ F.deviationGroups 𝔫, 0 ≤ F.perInsertionCoeff W)
    (hΩ : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversals C.M,
      W.comparisonRegion 𝔪 ⊆ t.label.Ω k)
    (hY : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversals C.M,
      Real.exp (F.θ W) * y W ≤ F.perInsertionCoeff W * W.insertionDeviation 𝔪 U)
    (hs : Summable ((F.deviationGroups 𝔫).indicator (F.tailCoeff c))) :
    Summable ((F.deviationGroups 𝔫).indicator
      fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * y W) := by
  refine Summable.of_nonneg_of_le (fun W ↦ Set.indicator_nonneg
    (fun W _ ↦ mul_nonneg (Real.exp_pos _).le (hy W)) W) (fun W ↦ ?_)
    (hs.mul_right (maxPlaqDev U (plaquettesIn univ)))
  by_cases hW : W ∈ F.deviationGroups 𝔫
  · simp only [Set.indicator_of_mem hW]
    exact (weight_mul_le_tailCoeff_mul_deviationLevel hW (hcoeff W hW) (hΩ W hW) (hY W hW)).trans
      (mul_le_mul_of_nonneg_left (deviationLevel_le _ _ _ _ _ _)
        (tailCoeff_nonneg (hcoeff W hW)))
  · simp [Set.indicator_of_notMem hW]

/-- **[WL] `lem:tail-to-sum`** (`eq:weighted-deviation-sum`), for a configuration `U`: let `𝔫` be a
traversal of the step `k`, and let the groups `W` of the deviation species with `𝔫` in an interval
satisfy `eq:per-insertion` at `U`, with numbers `y_W ≥ 0` in the place of `‖Y_W‖`, have their
comparison regions in `Ω_k`, and satisfy the tail clause `eq:tail-clause` with the constant
`b.devCoeff = C_χ ρ̃_k`.  Then `Σ_W e^{θ(W) + ν σ(W) + ν_e ext(W)} y_W ≤ C_χ ρ̃_k δ*_𝔫(U)`.

The proof is [WL]'s: each term is at most `β_W m_{t^{(k)}_𝔫(W)}`
(`weight_mul_le_tailCoeff_mul_deviationLevel`), and the sum of these is the summation by parts
`tsum_mul_deviationLevel_le`.  The tail clause at `t = 1` gives `C_χ ρ̃_k ≥ 0`. -/
theorem tsum_deviationGroups_le_of_perInsertion (hΛ : 0 < Λ) (hy : 0 ≤ y)
    (hcoeff : ∀ W ∈ F.deviationGroups 𝔫, 0 ≤ F.perInsertionCoeff W)
    (hΩ : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversals C.M,
      W.comparisonRegion 𝔪 ⊆ t.label.Ω k)
    (hY : ∀ W ∈ F.deviationGroups 𝔫, ∀ 𝔪 ∈ W.2.traversals C.M,
      Real.exp (F.θ W) * y W ≤ F.perInsertionCoeff W * W.insertionDeviation 𝔪 U)
    (hs : Summable ((F.deviationGroups 𝔫).indicator (F.tailCoeff c)))
    (htail : ∀ r : ℕ, 1 ≤ r →
      ∑' W, {W | W ∈ F.deviationGroups 𝔫 ∧ r ≤ W.stepReachIndex (C.L ^ k) 𝔫}.indicator
        (F.tailCoeff c) W ≤ b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r) :
    ∑' W, (F.deviationGroups 𝔫).indicator
        (fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * y W) W ≤
      b.devCoeff * deviationQuantity c.tailRate (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫)
        (C.L ^ k) (boxConstant * C.M) U := by
  set m := deviationLevel (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫) (C.L ^ k)
    (boxConstant * C.M) U
  set τ := fun W : TermGroup C γ t.label.ord_le ↦ W.stepReachIndex (C.L ^ k) 𝔫
  set β := (F.deviationGroups 𝔫).indicator (F.tailCoeff c)
  have hβ : 0 ≤ β := fun W ↦ Set.indicator_nonneg (fun W hW ↦ tailCoeff_nonneg (hcoeff W hW)) W
  have hb : 0 ≤ b.devCoeff := by
    have h0 : 0 ≤ b.devCoeff * (((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate 1) := by
      rw [← mul_assoc]
      refine le_trans (tsum_nonneg fun W ↦ ?_) (htail 1 le_rfl)
      refine Set.indicator_nonneg (fun W hW ↦ ?_) W
      exact tailCoeff_nonneg (hcoeff W hW.1)
    exact (mul_nonneg_iff_of_pos_right (mul_pos (by have := C.L_pos; positivity)
      (tailSum_pos (c.tailRate_pos hΛ) 1))).1 h0
  have hterm (W : TermGroup C γ t.label.ord_le) : (F.deviationGroups 𝔫).indicator
      (fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * y W) W ≤ β W * m (τ W) := by
    by_cases hW : W ∈ F.deviationGroups 𝔫
    · rw [Set.indicator_of_mem hW, show β W = F.tailCoeff c W from Set.indicator_of_mem hW _]
      exact weight_mul_le_tailCoeff_mul_deviationLevel hW (hcoeff W hW) (hΩ W hW) (hY W hW)
    · simp [β, Set.indicator_of_notMem hW]
  have hsR : Summable fun W ↦ β W * m (τ W) :=
    Summable.of_nonneg_of_le (fun W ↦ mul_nonneg (hβ W) (deviationLevel_nonneg _ _ _ _ _ _))
      (fun W ↦ mul_le_mul_of_nonneg_left (deviationLevel_le _ _ _ _ _ _) (hβ W))
      (hs.mul_right _)
  refine (Summable.tsum_le_tsum hterm
    (summable_deviationGroups_of_perInsertion hy hcoeff hΩ hY hs) hsR).trans ?_
  refine tsum_mul_deviationLevel_le (c.tailRate_pos hΛ) hβ hs hb _ _ _ _ _ fun r hr ↦ ?_
  refine le_of_eq_of_le (tsum_congr fun W ↦ ?_) (htail r hr)
  simp only [β, Set.indicator_indicator]
  congr 1
  ext W
  simp [τ, and_comm]

variable [Fintype κ]

/-- **[WL] `lem:tail-to-sum`** at the background of the term: at every field `x` of the support of
the term and every traversal `𝔫` of the step `k`, the groups `W` of the deviation species of a
dressed loop with `𝔫` in an interval satisfy
`Σ_W e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W(x)‖ ≤ C_χ ρ̃_k δ*_𝔫(U_k)`, with `b.devCoeff = C_χ ρ̃_k`
and the background `U_k` of the term at `x`, the sum converging.  This is the first term of
`eq:insertion-bound` with its weights. -/
theorem IsDressedCore.tsum_deviationGroups_le (h : F.IsDressedCore π c b a hG) (hΛ : 0 < Λ)
    {x : t.Field} (hx : t.integrand x ≠ 0) (𝔫 : κ × ℕ) :
    Summable ((F.deviationGroups 𝔫).indicator
      fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖) ∧
    ∑' W, (F.deviationGroups 𝔫).indicator
        (fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖) W ≤
      b.devCoeff * deviationQuantity c.tailRate (t.label.Ω k) (traversalSites γ (C.L ^ k) 𝔫)
        (C.L ^ k) (boxConstant * C.M) (t.backgroundField x) :=
  ⟨summable_deviationGroups_of_perInsertion (fun _ ↦ norm_nonneg _)
      (fun W hW ↦ h.perInsertionCoeff_nonneg W hW.1) (fun W hW ↦ h.comparisonRegion_subset W hW.1)
      (fun W hW ↦ h.perInsertion_le x hx W hW.1) (h.summable_tailCoeff 𝔫),
    tsum_deviationGroups_le_of_perInsertion hΛ (fun _ ↦ norm_nonneg _)
      (fun W hW ↦ h.perInsertionCoeff_nonneg W hW.1) (fun W hW ↦ h.comparisonRegion_subset W hW.1)
      (fun W hW ↦ h.perInsertion_le x hx W hW.1) (h.summable_tailCoeff 𝔫)
      (h.tsum_tailCoeff_le 𝔫)⟩

/-- [WL] `lem:tail-to-sum` at the background for the full class. -/
theorem IsDressed.tsum_deviationGroups_le (h : F.IsDressed π c b a hG) :
    type_of% (@h.toIsDressedCore.tsum_deviationGroups_le) :=
  h.toIsDressedCore.tsum_deviationGroups_le

end DressedLoopForm

end CoreLean.WilsonLoop
