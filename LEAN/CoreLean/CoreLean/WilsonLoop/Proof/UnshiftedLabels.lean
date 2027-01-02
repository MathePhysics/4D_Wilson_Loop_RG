module

public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.TwinHistoryLabels

/-!
# The labels of run B which are shifts of labels of run A — [WL] `lem:matched-decomposition`

By [WL] `lem:matched-decomposition`, every unmatched term of run B has a component descended
from the extra step. Its birth is the shared scale `0` even if the history passes through a
relic of the second class (Supplement `S-def:matched-terms`(iii)).

For labels the claim that `Z^B_1 = ∅` suffices for a shift is false. A treatment of the second
class by run B's operation of old order `1` (`TubeSetting.IsShift.oldOrder_succ_eq_one`) can
leave `Z^B_1 = ∅` and a relic which no label of run A has (`StoppingTerms.Matching.Covers`).
This file derives the scale for unmatched labels used in the proof of `thm:cauchy`.

* **The twin labels** (`TubeSetting.IsShift.exists_agreeShifted_of_mem_labels_succ`): a label of
  run B without large fields at the extra step and with no relic of a scale at which run B's
  operation is of an old order `≤ 1` is the shift of a label of run A.  It is the label of a term
  of run B whose extra step is trivial (`TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`,
  `sorry`), which is matched with a term of run A (`TubeSetting.IsShift.exists_areMatched_of_succ`,
  `Proof/TwinHistoryLabels.lean`).
* **The scale of the unmatched terms** (`TubeSetting.IsShift.exists_agreeShifted_of_Z_eq_empty`):
  hence a label of run B without large fields at the scale `e = N + 1`, `N` the largest depth of
  run B's operations (`RunData.maxDepth`), is the shift of a label of run A: the order of a relic
  of run B's operation of an old order `≤ 1` is at most `N + 1` (`RunData.le_maxDepth_add_one`),
  and a relic lies in the regions of large fields of its scale (`Label.relic_subset_Z`).
* **The depth is small** (`TubeSetting.pow_maxDepth_le`, `eventually_mul_log_rpow_le_pow`): by
  [WL] `lem:depth`(ii), `L^N ≤ 4 L⁴ (L + 1)² (log ĝ⁻²)^ν`, so `2 e ≤ K' + 2` for `K` large, and the
  unmatched terms of run B have a component of history volume `K' + 2 - e ≥ m + 1`, which closes the
  proof of `thm:cauchy` (`TwoRunTermBounds.toTwoRunBounds`).

## Main definitions

* `RunData.maxDepth 𝔇 n`: the largest depth of the operations of the orders `≤ n`.

## Main statements

* `ParameterConstants.TubeSetting.IsShift.exists_agreeShifted_of_mem_labels_succ`: the twin
  labels.
* `ParameterConstants.TubeSetting.IsShift.exists_agreeShifted_of_Z_eq_empty`: the labels of run B
  without large fields at the scale `N + 1` are shifts.
* `ZeroCouplingSetting.WLConstruction.hasUnshiftedLabels`: the second half of the matching for
  every construction, at the scale `e = N + 1` with `2 e ≤ K' + 2`.

## Implementation notes

* **The first indexing.**  The Lean run is in the first indexing of the Core
  (`lem:operation-gluing`, `RunData.next`): a term keeps its choices after a treatment of the first
  class.  [WL] matches the choices in the exponentiated indexing (Core `thm:r-operation`(iii),
  (iv), `lem:operation-seeds`), where the histories of the first class are summed into the exponent
  of the base term. In Lean, `StoppingTerms` groups terms with the same label. The scale
  `N + 1` detects the relevant relics in these labels, while [WL] `eq:history-quantities`
  counts their predecessors by descent.

## References

* [WL] `lem:matched-decomposition`, `cor:unmatched-old`, `lem:depth`, `lem:shared-parameters`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* Core `def:treated-components`, the new label after `lem:r-integrals`, `lem:operation-gluing`,
  `thm:r-operation`.
-/

@[expose] public section

open Filter

namespace CoreLean

namespace WilsonLoop

/-! ### Exponentials beat powers of logarithms -/

/-- **A linear function is eventually below the powers of a number `L > 1`**: `A + B n ≤ L^n` for
`n` large (`tendsto_pow_const_div_const_pow_of_one_lt`). -/
theorem eventually_add_mul_le_pow {L : ℝ} (hL : 1 < L) (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop, A + B * n ≤ L ^ n := by
  have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 0 hL).const_mul A
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 hL).const_mul B
  filter_upwards [(h0.add h1).eventually (gt_mem_nhds (show A * 0 + B * 0 < 1 by simp))] with n hn
  simp only [pow_zero, pow_one] at hn
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_lt_one (pow_pos (by linarith) n)] at hn
  linarith [mul_one A]

/-- **A power of the logarithm of a linear function is eventually below `L^{⌊(K - j)/2⌋}`**, for
`L > 1`, `ν ≥ 0` and a positive slope `b`: `c (log (a + b (K + 1)))^ν ≤ L^{⌊(K - j)/2⌋}` for `K`
large.  The logarithm is below `y^ε / ε` with `ε = 1/(ν + 1)` (`Real.log_le_rpow_div`), so that
`(log y)^ν ≤ (ν + 1)^ν y` for `y ≥ 1`, and a linear function is eventually below the powers of `L`
(`eventually_add_mul_le_pow`).  With [WL] `lem:depth`(ii) it bounds the depth of the operations of
a run at the cutoff `K + 1` by `(K - j)/2` (`TubeSetting.eventually_two_mul_maxDepth_le`). -/
theorem eventually_mul_log_rpow_le_pow {L : ℝ} (hL : 1 < L) (c : ℝ) {ν : ℝ} (hν : 0 ≤ ν)
    {a b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∀ᶠ K : ℕ in atTop, c * Real.log (a + b * (K + 1)) ^ ν ≤ L ^ ((K - j) / 2) := by
  set ε := (ν + 1)⁻¹
  have hε : 0 < ε := inv_pos.2 (by linarith)
  have hεν : ε * ν ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  have hy : ∀ᶠ K : ℕ in atTop, 1 ≤ a + b * (K + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ((1 - a) / b)
    filter_upwards [eventually_ge_atTop m] with K hK
    have : (1 - a) / b ≤ K + 1 := by
      have : (m : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [div_le_iff₀ hb] at this
    linarith
  have hn : Tendsto (fun K : ℕ ↦ (K - j) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun m ↦ ⟨2 * m + j, fun K hK ↦ by omega⟩
  filter_upwards [hy, hn.eventually (eventually_add_mul_le_pow hL
    (|c| * ε⁻¹ ^ ν * (a + b * (j + 2))) (|c| * ε⁻¹ ^ ν * (2 * b)))] with K hy hK
  set y := a + b * (K + 1)
  have h1 : Real.log y ^ ν ≤ ε⁻¹ ^ ν * y := by
    calc Real.log y ^ ν ≤ (y ^ ε / ε) ^ ν :=
          Real.rpow_le_rpow (Real.log_nonneg hy) (Real.log_le_rpow_div (by linarith) hε) hν
      _ = ε⁻¹ ^ ν * y ^ (ε * ν) := by
          rw [Real.div_rpow (by positivity) hε.le, ← Real.rpow_mul (by linarith), div_eq_mul_inv,
            Real.inv_rpow hε.le, mul_comm]
      _ ≤ ε⁻¹ ^ ν * y := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le hy hεν).trans_eq (Real.rpow_one y)
  have hK2 : (K : ℝ) + 1 ≤ 2 * ((K - j) / 2 : ℕ) + j + 2 := by
    have : K + 1 ≤ 2 * ((K - j) / 2) + j + 2 := by omega
    exact_mod_cast this
  refine le_trans ?_ hK
  calc c * Real.log y ^ ν ≤ |c| * Real.log y ^ ν :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (Real.log_nonneg hy) _)
    _ ≤ |c| * (ε⁻¹ ^ ν * y) := by gcongr
    _ ≤ |c| * (ε⁻¹ ^ ν * (a + b * (2 * ((K - j) / 2 : ℕ) + j + 2))) := by
        gcongr
        linarith [mul_le_mul_of_nonneg_left hK2 hb.le]
    _ = _ := by ring

/-! ### The largest depth of the operations of a run -/

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable {C : CubeSystem} (𝔇 : RunData C G)

/-- **The largest depth of the operations of the orders `m ≤ n`** of run data ([WL] `def:depth`;
Core `def:treated-components`).  An operation of an order `m ≤ n` has the old order
`m - N_m ≥ m - maxDepth n`. -/
def maxDepth (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m ↦ (𝔇.op m).depth

variable {𝔇}

theorem depth_le_maxDepth {m n : ℕ} (h : m ≤ n) : (𝔇.op m).depth ≤ 𝔇.maxDepth n :=
  Finset.le_sup (f := fun m ↦ (𝔇.op m).depth) (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem maxDepth_le_iff {n d : ℕ} : 𝔇.maxDepth n ≤ d ↔ ∀ m ≤ n, (𝔇.op m).depth ≤ d := by
  simp only [maxDepth, Finset.sup_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- **An operation of an old order `≤ 1` is of an order at most one more than the largest
depth**: `m - N_m ≤ 1` gives `m ≤ N_m + 1`.  For run B the order `j* + 1` of [WL]
`lem:matched-decomposition` at which its operation reads the extra step
(`TubeSetting.IsShift.oldOrder_succ_eq_one`) is one of them, so `j* ≤ maxDepth`. -/
theorem le_maxDepth_add_one {m n : ℕ} (h : m ≤ n) (h1 : (𝔇.op m).oldOrder m ≤ 1) :
    m ≤ 𝔇.maxDepth n + 1 := by
  have := 𝔇.depth_le_maxDepth h
  unfold OperationParams.oldOrder at h1
  omega

end RunData

/-! ### The labels of run B which are shifts -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **Without large fields at the scale `e`, every relic region is of a later scale**: a relic
region is nonempty (`CubeSystem.IsRelicBox.nonempty`) and lies in the region of large fields of
its scale (`Label.relic_subset_Z`), which grows with the scale (`Label.Z_mono`). -/
theorem lt_of_mem_relics_of_Z_eq_empty {e : ℕ} (h : ℓ.Z e = ∅) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.relics) : e < r.1 := by
  by_contra hle
  obtain ⟨x, hx⟩ := (ℓ.relic_box r hr).nonempty
  have := ℓ.Z_mono (not_lt.1 hle) (ℓ.relic_subset_Z hr hx)
  rw [h] at this
  exact Finset.notMem_empty x this

end Label

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L}

namespace TubeSetting

variable {S S' : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝔇' : RunData S'.cubeSystem G}

/-- **Twin labels for [WL] `lem:matched-decomposition`.** Let `S` and `S'` be the tube settings
of runs A and B, with equal widths at shared scales where run A's operation is active.
Suppose both runs have the step data of the construction at every step and drop no term
in the operations. Every label of `ϱ^B_{n+1}` without large fields at the extra step
(`Z^B_1 = ∅`) and with no relic region of a scale at which run B's operation is of an old order
`≤ 1` agrees at the shared scales with a label of the density `ϱ^A_n` of run A.

The exclusion of relics addresses the obstruction in `StoppingTerms.Matching.Covers`.
When run B's operation has old order `1`, every small and old component meets `Z^B_1`
(`Label.IsSmallOld.inter_Z_nonempty`), so descends from the extra step, and its relic has no twin
in run A.  Otherwise such a label is the label without large fields
or that of a term of run B whose extra step is trivial
(`TubeSetting.exists_isTrivialAtFirstStep_of_mem_labels`, the step from the labels to the terms),
and such a term is matched with a term of run A (`TubeSetting.IsShift.exists_areMatched_of_succ`,
Supplement `S-lem:matched-terms` read from run B). -/
theorem IsShift.exists_agreeShifted_of_mem_labels_succ [ConnectedSpace G.carrier]
    (h : S.IsShift S') (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇')
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇) (hreg : S.HasRegularHistories 𝔇)
    (hop' : S'.IsOperationNumbers 𝔇') (hroom' : S'.IsStageRoomNumbers 𝔇')
    (hreg' : S'.HasRegularHistories 𝔇')
    (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ) {x x' : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) (hx' : S'.tube.IsHistory S'.K S'.k x') {n : ℕ}
    (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hnum' : ∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    {ℓ' : Label S'.cubeSystem (n + 1)}
    (hℓ' : ℓ' ∈ (S'.historyDensity 𝔇' β' x' (n + 1)
      ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).labels)
    (hZ : ℓ'.Z 1 = ∅) (hrel : ∀ r ∈ ℓ'.relics, 2 ≤ (𝔇'.op r.1).oldOrder r.1) :
    ∃ ℓ ∈ (S.historyDensity 𝔇 β x n hn).labels, ℓ.AgreeShifted ℓ' := by
  rcases S'.exists_isTrivialAtFirstStep_of_mem_labels hR' hop' hroom' hreg' β' hx' _ hnum' hℓ' hZ
    hrel
    with hℓ' | ⟨t', rfl, ht'⟩
  · refine ⟨Label.top _ n hn, Or.inl (Label.noLargeFields_iff_eq_top.2 rfl), ?_⟩
    rw [Label.noLargeFields_iff_eq_top.1 hℓ']
    exact Label.agreeShifted_top
  · obtain ⟨t, ht⟩ := h.exists_areMatched_of_succ hR hR' hop hroom hreg hw β β' hx hn hnum t' ht'
    exact ⟨_, Or.inr ⟨t, rfl⟩, ht.agreeShifted⟩

/-- **The labels of run B without large fields at the scale `N + 1` are shifts of labels of run A**
(the label version of [WL] `lem:matched-decomposition`). Let `N` be the largest depth of
run B's operations of orders `≤ n + 1` (`RunData.maxDepth`). Such a label has no large fields
at the extra step (`Label.Z_mono`), and its relic regions are of the scales `> N + 1`
(`Label.lt_of_mem_relics_of_Z_eq_empty`), at which run B's operation is of the old order `≥ 2`
(`RunData.le_maxDepth_add_one`), so that the twin labels apply
(`TubeSetting.IsShift.exists_agreeShifted_of_mem_labels_succ`). -/
theorem IsShift.exists_agreeShifted_of_Z_eq_empty [ConnectedSpace G.carrier] (h : S.IsShift S')
    (hR : S.IsRunData 𝔇) (hR' : S'.IsRunData 𝔇') (hop : S.IsOperationNumbers 𝔇)
    (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hop' : S'.IsOperationNumbers 𝔇')
    (hroom' : S'.IsStageRoomNumbers 𝔇')
    (hreg' : S'.HasRegularHistories 𝔇') (hw : 𝔇.IsShiftWidths 𝔇') (β β' : ℕ → (ℕ → ℝ) → ℝ)
    {x x' : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) (hx' : S'.tube.IsHistory S'.K S'.k x')
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hnum' : ∀ j < n + 1, 𝔇'.IsStepNumbers (S'.parameterSystem x').coupling j)
    {ℓ' : Label S'.cubeSystem (n + 1)}
    (hℓ' : ℓ' ∈ (S'.historyDensity 𝔇' β' x' (n + 1)
      ((Nat.succ_le_succ hn).trans_eq h.k_eq.symm)).labels)
    (hZ : ℓ'.Z (𝔇'.maxDepth (n + 1) + 1) = ∅) :
    ∃ ℓ ∈ (S.historyDensity 𝔇 β x n hn).labels, ℓ.AgreeShifted ℓ' := by
  refine h.exists_agreeShifted_of_mem_labels_succ hR hR' hop hroom hreg hop' hroom' hreg' hw β β' hx
    hx' hn hnum
    hnum' hℓ'
    (Finset.subset_empty.1 ((ℓ'.Z_mono (Nat.le_add_left 1 _)).trans hZ.subset)) fun r hr ↦ ?_
  have hlt := ℓ'.lt_of_mem_relics_of_Z_eq_empty hZ hr
  by_contra h2
  have := RunData.le_maxDepth_add_one (𝔇 := 𝔇') (ℓ'.relic_scale r hr).2 (by omega)
  omega

/-! ### The depth of the operations of a run -/

/-- **[WL] `lem:depth`(ii) for the operations of run data of a tube setting, at the cutoff**:
`L^{N_m} ≤ 4 L⁴ (L + 1)² (log u_K)^ν` for the depth of the operation of every order `m ≤ k`, with
`u_K = ḡ⁻² + b' K + C_W` the upper end of the window of the tube at the cutoff `K`
(`TubeSetting.pow_depth_cubeSystem_le`, and `ĝ_m⁻² = u_{K-m} ≤ u_K`). -/
theorem pow_depth_le_upper (hR : S.IsRunData 𝔇) {m : ℕ} (hm : m ≤ S.k) :
    (L : ℝ) ^ (𝔇.op m).depth ≤
      4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * Real.log (S.tube.upper S.K) ^ PC.ν := by
  rw [hR.depth_eq m]
  refine (S.pow_depth_cubeSystem_le hm).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h2 := S.two_le_log_ref m
  rw [S.ref_zpow] at h2 ⊢
  exact Real.rpow_le_rpow (by linarith) (Real.log_le_log (S.tube.upper_pos _)
    (S.tube.upper_mono (Nat.sub_le _ _))) PC.ν_nonneg

/-- **The largest depth of the operations of a run at the cutoff `K + 1` is at most `(K - j)/2`**
for `K` large, uniformly in the tube settings of a tube `T` at that cutoff and their run data: by
[WL] `lem:depth`(ii) (`TubeSetting.pow_depth_le_upper`), `L^{N_m} ≤ 4 L⁴ (L + 1)² (log u_{K+1})^ν`
with `u_{K+1} = t + b' (K + 1) + C_W`, which is eventually below `L^{⌊(K - j)/2⌋}`
(`eventually_mul_log_rpow_le_pow`). -/
theorem eventually_two_mul_maxDepth_le (T : Tube PC.toTubeClass) (j : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ S : PC.TubeSetting, S.tube = T → S.K = K + 1 →
      ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 → ∀ n ≤ S.k, 2 * 𝔇.maxDepth n ≤ K - j := by
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by linarith [PC.three_le_L])
  filter_upwards [eventually_mul_log_rpow_le_pow hL (4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2)
    PC.ν_nonneg (a := T.t + T.CW) T.b'_pos j] with K hK S hS hSK 𝔇 hR n hn
  suffices 𝔇.maxDepth n ≤ (K - j) / 2 by omega
  refine RunData.maxDepth_le_iff.2 fun m hm ↦ (pow_le_pow_iff_right₀ hL).1 <|
    (pow_depth_le_upper hR (hm.trans hn)).trans (le_of_eq_of_le ?_ hK)
  subst hS
  rw [hSK, Tube.upper]
  push_cast
  ring_nf

end TubeSetting

end ParameterConstants

/-! ### The second half of the matched decomposition for a construction -/

namespace StoppingTerms

variable {W W' : ℂ} {L K' K₁ : ℕ} (A : StoppingTerms W L K') (T : StoppingTerms W' L K₁)

/-- **The unshifted labels of labelled terms recast to the step `K' + 1`** (`HasUnshiftedLabels`):
the cast of every label of `T` with no large field at the scale `e` agrees at the shared scales
with a label of `A`. -/
theorem hasUnshiftedLabels_castStep_iff (e : K₁ = K' + 1) {s : ℕ} :
    A.HasUnshiftedLabels (T.castStep e) s ↔
      ∀ ℓ', (e ▸ T.label ℓ' : Label T.cubeSystem (K' + 1)).Z s = ∅ →
        ∃ ℓ, (A.label ℓ).AgreeShifted (e ▸ T.label ℓ' : Label T.cubeSystem (K' + 1)) := by
  subst e
  rfl

end StoppingTerms

/-- The cast of a label of the density of a history at an order is a label of the density at an
equal order. -/
theorem ParameterConstants.TubeSetting.cast_mem_labels {L : ℕ} {PC : ParameterConstants L}
    (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    {m m' : ℕ} (e : m = m') (hm : m ≤ S.k) (hm' : m' ≤ S.k) {ℓ : Label S.cubeSystem m}
    (hℓ : ℓ ∈ (S.historyDensity 𝔇 β x m hm).labels) :
    e ▸ ℓ ∈ (S.historyDensity 𝔇 β x m' hm').labels := by
  subst e
  exact hℓ

namespace ZeroCouplingSetting.WLConstruction

variable {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

open ConstructionConstants in
/-- **The second half of [WL] `lem:matched-decomposition` for labels at the scale `N + 1`.**
For `K` large, every label of run B at the step
`K' + 1` with no large field at the scale `e = N + 1`, `N` the largest depth of run B's operations
(`RunData.maxDepth`), agrees at the shared scales with a label of run A at its stopping step `K'`,
and `2 e ≤ K' + 2`.  The tube settings of the two stopping steps are shifts
(`stoppingTubeSetting_isShift`); for `K` large the first two steps of run A are not both rare, so
that the operations of the two runs have the same widths where that of run A is active
(`RunFamily.IsSettingRun.isShiftWidths`), and the depth of run B's operations is at most
`(K' - 0)/2` (`TubeSetting.eventually_two_mul_maxDepth_le`); then
`TubeSetting.IsShift.exists_agreeShifted_of_Z_eq_empty` applies with the hypotheses of the runs of
the construction. -/
theorem hasUnshiftedLabels [ConnectedSpace G.carrier] (w : P.WLConstruction T) (Λstar : ℝ) :
    w.HasUnshiftedLabels Λstar := by
  intro mT q hmq g hg hle E _ _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((w.PC.stoppingDataOf (tube hg (w.le_γ₀ hle))).eventually_cubeExp_add_two_le
      (tube hg (w.le_γ₀ hle)).gbar)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (ParameterConstants.TubeSetting.eventually_two_mul_maxDepth_le (G := G)
      (tube hg (w.le_γ₀ hle)) (w.rg.stoppingIndex g q))
  refine ⟨N₁ + N₂ + 2, fun K hK hNK DA DB ↦ ?_⟩
  have hS := stoppingTubeSetting_isShift (w := w) (hg := hg) (hle := hle) (mT := mT) hK.le
  set SA := w.stoppingTubeSetting hg hle mT q K hK.le
  set SB := w.stoppingTubeSetting hg hle mT q (K + 1) (hK.le.trans K.le_succ)
  have hrare : SA.cubeSystem.NoConsecutiveRareFrom 0 2 := by
    refine CubeSystem.noConsecutiveRareFrom_zero_two _ ?_
    have := hN₁ (K - 2) (by omega)
    rw [show K - 2 + 2 = K by omega] at this
    exact this
  have hk : K - w.rg.stoppingIndex g q + 1 ≤ SB.k := hS.k_eq.ge
  refine ⟨(w.runFamily.runData SB).maxDepth (K - w.rg.stoppingIndex g q + 1) + 1, ?_, ?_⟩
  · have := hN₂ K (by omega) SB rfl rfl _ (w.runFamily.isRunData SB) _ hk
    omega
  rw [stoppingTermsSucc, StoppingTerms.hasUnshiftedLabels_castStep_iff]
  intro ℓ' hZ
  obtain ⟨ℓ, hℓ, hagree⟩ := hS.exists_agreeShifted_of_Z_eq_empty (w.runFamily.isRunData SA)
    (w.runFamily.isRunData SB) (isOperationNumbers_levelTubeSetting _ hmq)
    (w.isWLConstruction.isWLRun.isStageRoomNumbers _)
    (w.isWLConstruction.isWLRun.hasRegularHistories SA)
    (isOperationNumbers_levelTubeSetting _ hmq) (w.isWLConstruction.isWLRun.isStageRoomNumbers _)
    (w.isWLConstruction.isWLRun.hasRegularHistories SB)
    (w.isWLConstruction.isWLRun.isShiftWidths hS hrare) (w.flowCoeff hg hle K)
    (w.flowCoeff hg hle (K + 1)) (isHistory_levelTubeSetting _) (isHistory_levelTubeSetting _)
    le_rfl (isStepNumbers_levelTubeSetting _) (fun j hj ↦ isStepNumbers_levelTubeSetting _ j
      (hj.trans_le hk))
    (SB.cast_mem_labels _ _ _ (Nat.sub_add_comm (m := 1) hK.le) _ hk ℓ'.2) hZ
  exact ⟨⟨ℓ, hℓ⟩, hagree⟩

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
