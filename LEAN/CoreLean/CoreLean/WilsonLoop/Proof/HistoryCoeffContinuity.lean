module

public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.UniformConvergence
public import CoreLean.WilsonLoop.Proof.ChainCoefficients
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# Continuity on the histories of a tube from the sums on finite tori — [WL] `prop:coefficients`(ii)

The proof of [WL] `prop:coefficients`(ii) obtains the continuity of the coefficient
`β_{k+1} + β^c_{k+1}` on the set `H_k` of the histories `(x₀, …, x_k)` from sums of moments on the
tori of the chain, which are continuous on the set `H_{k+1}` of the longer histories (Core
`prop:coupling-continuity`, with the order `k < k + 1`).  There are two steps:

* the sums converge to the coefficient uniformly on `H_{k+1}` ([WL] `lem:infinite-volume`(iii)), so
  the coefficient is continuous on `H_{k+1}`;
* the map `E(x₀, …, x_k) = (x₀, …, x_k, max(x_k - b', ℓ_{k+1}))` is continuous and maps `H_k` into
  `H_{k+1}`, and the coefficient does not read the last entry, so it is continuous on `H_k`.

This file proves the two steps, for any causal coefficient, and specialises them to the covers of
the torus of a tube setting and to the coefficient of the second family.

## Main definitions

* `Tube.extendHistory`: the map `E`.

## Main statements

* `Tube.IsHistory.extendHistory`: `E` maps `H_k` into `H_{k+1}` for `k < K`.
* `IsCausalCoeff.continuousOn_histories_of_succ`: a causal coefficient which is continuous on
  `H_{k+1}` is continuous on `H_k`.
* `IsCausalCoeff.continuousOn_histories_of_tendstoUniformlyOn`,
  `IsCausalCoeff.continuousOn_histories_of_abs_sub_le`: the same for a uniform limit on `H_{k+1}` of
  continuous functions.
* `ParameterConstants.TubeSetting.continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt`,
  `ParameterConstants.TubeSetting.continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt`
  give continuity from the errors of the two families on covers of a torus.
* `ParameterConstants.continuousOn_secondCoeff_of_flowCoeff`,
  `ParameterConstants.TubeSetting.continuousOn_secondCoeff_of_cover_of_lt` give continuity of
  the second coefficient by subtracting the continuous first coefficient
  (`ZeroCouplingSetting.eventually_continuousOn_historyStepBeta`) from the sum.

The main statements for covers have suffix `_of_lt` and allow any order `S.k > k`.
The one-step forms with `S.k = k + 1` are deprecated corollaries.

## Implementation notes

* A history is here a sequence `ℕ → ℝ` whose entries beyond `k` are not constrained, with the
  product topology.  `E` replaces all the entries beyond `k` by the new one.  The set `H_k` of these
  sequences is closed but not compact, so the convergence on `H_{k+1}` is assumed uniform.
* The continuity of the sums on the finite tori and the uniform bounds are hypotheses.  The first is
  Core `prop:coupling-continuity`, the second [WL] `lem:infinite-volume`(iii).  They are asked of
  all large covers only, since a small torus need not admit the step.
* [WL] proves (ii) by induction on `k`.  The induction belongs to the proof of the first hypothesis:
  Core `prop:coupling-continuity` at the step `k + 1` asks that the coefficients of the earlier
  steps are continuous in the history (Core `def:system-family`), which is (ii) at these steps.
  This file proves what follows it in the inductive step.

## References

* [WL] `def:tube`, `eq:tube-couplings`, `eq:tube-window`, `eq:beta-definition`,
  `lem:infinite-volume`(iii), `prop:coefficients`(ii).
* Core `prop:coupling-continuity`, `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-! ### The extension of a history by one entry -/

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠) {K k : ℕ} {x : ℕ → ℝ}

/-- **The extension `E(x₀, …, x_k) = (x₀, …, x_k, max(x_k - b', ℓ_{k+1}))` of a history** (the proof
of [WL] `prop:coefficients`(ii)), at the cutoff `K`.  Every entry beyond `k` is the new one. -/
noncomputable def extendHistory (K k : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ k then x i else max (x k - T.b') (T.lower (K - (k + 1)))

theorem extendHistory_of_le {i : ℕ} (hi : i ≤ k) : T.extendHistory K k x i = x i :=
  ite_eq_left hi

theorem extendHistory_of_lt {i : ℕ} (hi : k < i) :
    T.extendHistory K k x i = max (x k - T.b') (T.lower (K - (k + 1))) :=
  ite_eq_right hi.not_ge

/-- The extension of a history is continuous in the history. -/
@[fun_prop]
theorem continuous_extendHistory (K k : ℕ) : Continuous (T.extendHistory K k) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ≤ k
  · simpa only [T.extendHistory_of_le hi] using continuous_apply i
  · simp only [T.extendHistory_of_lt (not_le.1 hi)]
    fun_prop

/-- `ℓ_k = ℓ_{k+1} + b` for `k < K` ([WL] `eq:tube-couplings`). -/
theorem lower_sub_eq_add (hk : k < K) : T.lower (K - k) = T.lower (K - (k + 1)) + T.b := by
  rw [show K - k = K - (k + 1) + 1 by omega]
  unfold lower
  push_cast
  ring

/-- `u_k = u_{k+1} + b'` for `k < K` ([WL] `eq:tube-couplings`). -/
theorem upper_sub_eq_add (hk : k < K) : T.upper (K - k) = T.upper (K - (k + 1)) + T.b' := by
  rw [show K - k = K - (k + 1) + 1 by omega, T.upper_add, Nat.cast_one, mul_one]

/-- The extension of the history of the upper ends `u_j` is, up to `k + 1`, the history of the upper
ends. -/
theorem extendHistory_upper (hk : k < K) {j : ℕ} (hj : j ≤ k + 1) :
    T.extendHistory K k (fun i ↦ T.upper (K - i)) j = T.upper (K - j) := by
  obtain hj | rfl := Nat.le_succ_iff.1 hj
  · exact T.extendHistory_of_le hj
  · rw [T.extendHistory_of_lt k.lt_succ_self, T.upper_sub_eq_add hk, add_sub_cancel_right]
    exact max_eq_left (T.lower_le_upper _)

/-- The last decrement of the extension of a history is at most `b'`. -/
theorem sub_extendHistory_le_b' (K k : ℕ) (x : ℕ → ℝ) :
    x k - T.extendHistory K k x (k + 1) ≤ T.b' := by
  rw [T.extendHistory_of_lt k.lt_succ_self, sub_le_comm]
  exact le_max_left _ _

namespace IsHistory

variable {T}

/-- The last decrement `x_k - max(x_k - b', ℓ_{k+1})` of the extension of a history is at least `b`,
since `x_k - ℓ_{k+1} ≥ ℓ_k - ℓ_{k+1} = b`. -/
theorem b_le_sub_extendHistory (h : T.IsHistory K k x) (hk : k < K) :
    T.b ≤ x k - T.extendHistory K k x (k + 1) := by
  have h₁ := h.lower_le k le_rfl
  rw [T.lower_sub_eq_add hk] at h₁
  rw [T.extendHistory_of_lt k.lt_succ_self, le_sub_comm]
  exact max_le (sub_le_sub_left T.b_le _) (by linarith)

/-- **The extension of a history by `max(x_k - b', ℓ_{k+1})` is a history**: `E` maps `H_k` into
`H_{k+1}` for `k < K` (the proof of [WL] `prop:coefficients`(ii)). -/
theorem extendHistory (h : T.IsHistory K k x) (hk : k < K) :
    T.IsHistory K (k + 1) (T.extendHistory K k x) := by
  have hx : T.IsHistory K k (T.extendHistory K k x) :=
    h.congr fun j hj ↦ (T.extendHistory_of_le hj).symm
  have hb := h.b_le_sub_extendHistory hk
  have hb' := T.sub_extendHistory_le_b' K k x
  -- The decrement from `m` to `k + 1` is that from `m` to `k` plus the last one.
  have hle (m : ℕ) (hm : m ≤ k) : T.b * ((k : ℝ) - m) - T.CW ≤ x m - x k ∧
      x m - x k ≤ T.b' * ((k : ℝ) - m) + T.CW := by
    obtain rfl | hm := hm.eq_or_lt
    · simpa using T.CW_nonneg
    · exact ⟨h.le_sub m k hm le_rfl, h.sub_le m k hm le_rfl⟩
  refine ⟨hk, fun j hj ↦ ?_, fun j hj ↦ ?_, fun m n hmn hn ↦ ?_, fun m n hmn hn ↦ ?_⟩
  · obtain hj | rfl := Nat.le_succ_iff.1 hj
    · exact hx.lower_le j hj
    · exact (le_max_right _ _).trans_eq (T.extendHistory_of_lt k.lt_succ_self).symm
  · obtain hj | rfl := Nat.le_succ_iff.1 hj
    · exact hx.le_upper j hj
    · have hu := h.le_upper k le_rfl
      rw [T.upper_sub_eq_add hk] at hu
      rw [T.extendHistory_of_lt k.lt_succ_self]
      exact max_le (by linarith) (T.lower_le_upper _)
  · obtain hn | rfl := Nat.le_succ_iff.1 hn
    · exact hx.le_sub m n hmn hn
    · rw [T.extendHistory_of_le (Nat.lt_succ_iff.1 hmn)]
      push_cast
      linarith [(hle m (Nat.lt_succ_iff.1 hmn)).1]
  · obtain hn | rfl := Nat.le_succ_iff.1 hn
    · exact hx.sub_le m n hmn hn
    · rw [T.extendHistory_of_le (Nat.lt_succ_iff.1 hmn)]
      push_cast
      linarith [(hle m (Nat.lt_succ_iff.1 hmn)).2]

end IsHistory

/-- `E` maps `H_k` into `H_{k+1}` for `k < K` (`Tube.IsHistory.extendHistory`). -/
theorem mapsTo_extendHistory (hk : k < K) :
    Set.MapsTo (T.extendHistory K k) (T.histories K k) (T.histories K (k + 1)) :=
  fun _ hx ↦ IsHistory.extendHistory hx hk

end Tube

/-! ### Continuity of a causal coefficient on the shorter histories -/

namespace IsCausalCoeff

variable {𝔠 : TubeClass} {T : Tube 𝔠} {K k : ℕ} {B : ℕ → (ℕ → ℝ) → ℝ}

/-- A causal coefficient of the step `k + 1` does not see the extension of a history. -/
theorem apply_extendHistory (hB : IsCausalCoeff B) (T : Tube 𝔠) (K k : ℕ) (x : ℕ → ℝ) :
    B k (T.extendHistory K k x) = B k x :=
  hB k _ _ fun _ hj ↦ T.extendHistory_of_le hj

/-- **Continuity passes to the shorter histories** (the proof of [WL] `prop:coefficients`(ii)): a
causal coefficient of the step `k + 1` which is continuous on `H_{k+1}` is continuous on `H_k`,
since it is its composition with the extension `E : H_k → H_{k+1}`. -/
theorem continuousOn_histories_of_succ (hB : IsCausalCoeff B) (hk : k < K)
    (h : ContinuousOn (B k) (T.histories K (k + 1))) : ContinuousOn (B k) (T.histories K k) :=
  (h.comp (T.continuous_extendHistory K k).continuousOn (T.mapsTo_extendHistory hk)).congr
    fun x _ ↦ (hB.apply_extendHistory T K k x).symm

/-- **A uniform limit on the longer histories is continuous on the shorter ones** (the proof of [WL]
`prop:coefficients`(ii)). -/
theorem continuousOn_histories_of_tendstoUniformlyOn (hB : IsCausalCoeff B) (hk : k < K)
    {ι : Type*} {l : Filter ι} {F : ι → (ℕ → ℝ) → ℝ}
    (hF : ∃ᶠ c in l, ContinuousOn (F c) (T.histories K (k + 1)))
    (h : TendstoUniformlyOn F (B k) l (T.histories K (k + 1))) :
    ContinuousOn (B k) (T.histories K k) :=
  hB.continuousOn_histories_of_succ hk (h.continuousOn hF)

/-- **A limit with an error which does not depend on the history is continuous on the shorter
histories** (the proof of [WL] `prop:coefficients`(ii)). -/
theorem continuousOn_histories_of_abs_sub_le (hB : IsCausalCoeff B) (hk : k < K)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → (ℕ → ℝ) → ℝ} {err : ι → ℝ}
    (hF : ∀ᶠ c in l, ContinuousOn (F c) (T.histories K (k + 1)))
    (h : ∀ᶠ c in l, ∀ y ∈ T.histories K (k + 1), |F c y - B k y| ≤ err c)
    (herr : Tendsto err l (𝓝 0)) : ContinuousOn (B k) (T.histories K k) :=
  hB.continuousOn_histories_of_tendstoUniformlyOn hk hF.frequently
    (tendstoUniformlyOn_of_dist_le h herr)

end IsCausalCoeff

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L}

/-! ### The covers of the torus of a tube setting -/

namespace TubeSetting

variable (S : PC.TubeSetting) {k : ℕ}

/-- **Continuity on `H_k` from the sums on the covers** ([WL] `prop:coefficients`(ii)): let `B` be
causal, and let `F_c` be functions on the histories, one for each cover `L^c 𝕋` of the torus of a
tube setting of any order `S.k > k`.  If for all large `c` they are continuous on `H_{k+1}`,
and within the sum of the errors of two families of the scale `k + 1` with the reference length of
half the side (Core `eq:infinite-volume-coefficient`) of the coefficient `B_{k+1}`, then `B_{k+1}`
is continuous on `H_k`.  The numbers `K₉`, `K₉'` and the bounds `E`, `E'` of the two families do not
depend on the cover or the history. -/
theorem continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt (hk : k < S.k)
    {B : ℕ → (ℕ → ℝ) → ℝ} (hB : IsCausalCoeff B) {F : ℕ → (ℕ → ℝ) → ℝ} {K₉ E K₉' E' : ℝ}
    (hF : ∀ᶠ c in atTop, ContinuousOn (F c) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), |F c y - B k y| ≤
      (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k +
        (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (B k) (S.tube.histories S.K k) :=
  hB.continuousOn_histories_of_abs_sub_le (hk.trans_le S.le_cutoff) hF h <| by
    simpa only [add_zero] using
      (S.tendsto_refBound_cover K₉ E k).add (S.tendsto_refBound_cover K₉' E' k)

/-- The case of a tube setting of order `k + 1` of
`continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt`. -/
@[deprecated continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt +typeChanged
  (since := "2027-01-02")]
theorem continuousOn_histories_of_abs_sub_le_refBound_cover (hk : S.k = k + 1)
    {B : ℕ → (ℕ → ℝ) → ℝ} (hB : IsCausalCoeff B) {F : ℕ → (ℕ → ℝ) → ℝ} {K₉ E K₉' E' : ℝ}
    (hF : ∀ᶠ c in atTop, ContinuousOn (F c) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), |F c y - B k y| ≤
      (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k +
        (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (B k) (S.tube.histories S.K k) :=
  S.continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt (Nat.lt_of_succ_le hk.ge) hB hF h

/-- **Continuity on `H_k` from the moments of two families on the covers** ([WL]
`prop:coefficients`(ii)): the form of
`continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt` for a sum `β + β'` of two coefficients,
each within its own error of complex moments `a_c`, `a'_c` on the covers of a torus of any order
`S.k > k`, as in `DensityConstants.IsRefCoeff`.  Only the sums `a_c + a'_c` are asked to be
continuous (expected from Core `prop:coupling-continuity`). -/
theorem continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt (hk : k < S.k)
    {β β' : ℕ → (ℕ → ℝ) → ℝ} (hβ : IsCausalCoeff fun j x ↦ β j x + β' j x)
    {a a' : ℕ → (ℕ → ℝ) → ℂ} {K₉ E K₉' E' : ℝ}
    (ha : ∀ᶠ c in atTop, ContinuousOn (fun y ↦ a c y + a' c y) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), ‖(β k y : ℂ) - a c y‖ ≤
      (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k)
    (h' : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), ‖(β' k y : ℂ) - a' c y‖ ≤
      (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (fun x ↦ β k x + β' k x) (S.tube.histories S.K k) := by
  refine S.continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt hk hβ
    (F := fun c y ↦ (a c y + a' c y).re)
    (ha.mono fun c hc ↦ Complex.continuous_re.comp_continuousOn hc)
    (K₉ := K₉) (E := E) (K₉' := K₉') (E' := E') ?_
  filter_upwards [h, h'] with c hc hc' y hy
  calc |(a c y + a' c y).re - (β k y + β' k y)|
      = |(((β k y : ℂ) - a c y) + ((β' k y : ℂ) - a' c y)).re| := by
        rw [abs_sub_comm]
        congr 1
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
        ring
    _ ≤ ‖((β k y : ℂ) - a c y) + ((β' k y : ℂ) - a' c y)‖ := Complex.abs_re_le_norm _
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hc y hy) (hc' y hy))

/-- The case of a tube setting of order `k + 1` of
`continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt`. -/
@[deprecated continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt +typeChanged
  (since := "2027-01-02")]
theorem continuousOn_histories_of_norm_sub_le_refBound_cover (hk : S.k = k + 1)
    {β β' : ℕ → (ℕ → ℝ) → ℝ} (hβ : IsCausalCoeff fun j x ↦ β j x + β' j x)
    {a a' : ℕ → (ℕ → ℝ) → ℂ} {K₉ E K₉' E' : ℝ}
    (ha : ∀ᶠ c in atTop, ContinuousOn (fun y ↦ a c y + a' c y) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), ‖(β k y : ℂ) - a c y‖ ≤
      (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k)
    (h' : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1), ‖(β' k y : ℂ) - a' c y‖ ≤
      (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (fun x ↦ β k x + β' k x) (S.tube.histories S.K k) :=
  S.continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt (Nat.lt_of_succ_le hk.ge) hβ ha h h'

end TubeSetting

/-! ### The coefficient of the second family -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ}

/-- **The coefficient of the second family is continuous where that of the flow and that of the
first family are**: `β^c_{k+1} = (β_{k+1} + β^c_{k+1}) - β_{k+1}` ([WL] `eq:beta-definition`). -/
theorem continuousOn_secondCoeff_of_flowCoeff {T : Tube PC.toTubeClass} {K k : ℕ}
    {s : Set (ℕ → ℝ)} (h : ContinuousOn (PC.flowCoeff P βc T K k) s)
    (h₁ : ContinuousOn (P.historyStepBeta (PC.tubeThreshold T K) k) s) :
    ContinuousOn (βc K T.gbar k) s :=
  (h.sub h₁).congr fun _ _ ↦ (add_sub_cancel_left _ _).symm

/-- **The coefficient `β^c_{k+1}` of the second family is continuous on the histories `H_k`** ([WL]
`prop:coefficients`(ii)), if it is causal, that of the first family is continuous on `H_k`
(`ZeroCouplingSetting.eventually_continuousOn_historyStepBeta`), and there are, for all large covers
of the torus of a tube setting of any order `S.k > k`, sums which are continuous on `H_{k+1}` and
within the errors of the two families of `β_{k+1} + β^c_{k+1}`, uniformly on `H_{k+1}`.  At the tube
of a target this is the field `ConstructionConstants.IsCollectedCoeff.continuousOn`. -/
theorem TubeSetting.continuousOn_secondCoeff_of_cover_of_lt (S : PC.TubeSetting) {k : ℕ}
    (hk : k < S.k) (hβc : ∀ K gbar, IsCausalCoeff (βc K gbar))
    (h₁ : ContinuousOn (P.historyStepBeta (PC.tubeThreshold S.tube S.K) k)
      (S.tube.histories S.K k))
    {F : ℕ → (ℕ → ℝ) → ℝ} {K₉ E K₉' E' : ℝ}
    (hF : ∀ᶠ c in atTop, ContinuousOn (F c) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1),
      |F c y - PC.flowCoeff P βc S.tube S.K k y| ≤
        (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k +
          (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (βc S.K S.tube.gbar k) (S.tube.histories S.K k) :=
  continuousOn_secondCoeff_of_flowCoeff
    (S.continuousOn_histories_of_abs_sub_le_refBound_cover_of_lt hk
      (isCausalCoeff_flowCoeff hβc S.tube S.K) hF h) h₁

/-- The case of a tube setting of order `k + 1` of
`TubeSetting.continuousOn_secondCoeff_of_cover_of_lt`. -/
@[deprecated TubeSetting.continuousOn_secondCoeff_of_cover_of_lt +typeChanged
  (since := "2027-01-02")]
theorem TubeSetting.continuousOn_secondCoeff_of_cover (S : PC.TubeSetting) {k : ℕ}
    (hk : S.k = k + 1) (hβc : ∀ K gbar, IsCausalCoeff (βc K gbar))
    (h₁ : ContinuousOn (P.historyStepBeta (PC.tubeThreshold S.tube S.K) k)
      (S.tube.histories S.K k))
    {F : ℕ → (ℕ → ℝ) → ℝ} {K₉ E K₉' E' : ℝ}
    (hF : ∀ᶠ c in atTop, ContinuousOn (F c) (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ c in atTop, ∀ y ∈ S.tube.histories S.K (k + 1),
      |F c y - PC.flowCoeff P βc S.tube S.K k y| ≤
        (S.cover c).cubeSystem.refBound K₉ E ((S.cover c).cubeSystem.size / 2) k +
          (S.cover c).cubeSystem.refBound K₉' E' ((S.cover c).cubeSystem.size / 2) k) :
    ContinuousOn (βc S.K S.tube.gbar k) (S.tube.histories S.K k) :=
  S.continuousOn_secondCoeff_of_cover_of_lt (Nat.lt_of_succ_le hk.ge) hβc h₁ hF h

end ParameterConstants

end CoreLean.WilsonLoop
