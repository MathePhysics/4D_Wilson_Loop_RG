module

public import CoreLean.WilsonLoop.Proof.HistoryCoeffContinuity

/-!
# The collected coefficient from moments on covers

## Main statements

* `ParameterConstants.TubeSetting.exists_secondCoeff_of_cover` constructs a causal coefficient
  of the second family at one step `k + 1`, on the covers of a torus of any order `> k`. It
  retains the limit of the given moments and their error on every cover, and proves continuity
  and the polarisation bound on the shorter histories.
* `ParameterConstants.exists_isCollectedCoeff_of_steps_recursive` chooses the coefficients of all
  targets by recursion on the steps, retaining a prescribed relation of each coefficient to the
  coefficients of the earlier steps. `ParameterConstants.exists_isCollectedCoeff_of_steps` is the
  case of a relation which does not read them.
* `IsCausalCoeff.exists_of_steps` is the recursion for one target.

## Implementation notes

The extension `E` of [WL] `prop:coefficients`(ii) gives a total function of the prefix.
On longer histories we identify its value with the real limit using the assumed vanishing
difference of the moments. On finite tori only the sums need to be continuous.

For [WL] `def:construction`, the moment data of a step must come from runs formed with the
coefficients of the earlier steps. The recursive choice hands these coefficients to each step;
the runs are still to be supplied. Comparing different base tori also requires identifying the
limits on common covers. Neither follows from `ConstructionConstants.IsCollectedCoeff` alone.

## References

[WL] `eq:beta-definition`, `lem:infinite-volume`(i), (iii), (iv), `prop:coefficients`,
`def:construction`. Core `prop:coupling-continuity`, `prop:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open ConstructionConstants

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The extension in [WL] `prop:coefficients`(ii) depends only on the entries through `k`,
even on sequences outside the set of histories. -/
theorem Tube.extendHistory_congr {𝔠 : TubeClass} (T : Tube 𝔠) {K k : ℕ} {x x' : ℕ → ℝ}
    (hx : ∀ j ≤ k, x j = x' j) : T.extendHistory K k x = T.extendHistory K k x' := by
  funext i
  rcases le_or_gt i k with hi | hi
  · rw [T.extendHistory_of_le hi, T.extendHistory_of_le hi, hx i hi]
  · rw [T.extendHistory_of_lt hi, T.extendHistory_of_lt hi, hx k le_rfl]

/-- **The collected coefficient of a step on the covers of one torus** ([WL]
`eq:beta-definition`, `prop:coefficients`). The torus is that of a tube setting of any order
`S.k > k`, so that its system of cubes has the scale `k + 1`. On `H_{k+1}` the coefficient is
the limit of the moments `a' n` with the reference error at half the side of *each* cover. On
`H_k` it is continuous and satisfies the bound of the proof of `prop:coefficients`(i).

For the first family, `hc` asks for continuity on `H_k` and `h` for the reference estimate
uniformly on `H_{k+1}` for all sufficiently large covers. These are proved for the first
coefficient and its step moments in the respective regimes of
`ZeroCouplingSetting.eventually_continuousOn_historyStepBeta` and
`ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta`.

The remaining inputs are assumed here.

* Eventual continuity of the sums on `H_{k+1}` (expected from Core
  `prop:coupling-continuity` in the induction of [WL] `prop:coefficients`(ii)).
* A uniform reference error about a real number for each history in `H_{k+1}` for the
  second family (expected from [WL] `lem:infinite-volume`(i), (iii)). Since `h'` includes
  cover zero, the application takes a setting `S` whose torus admits step `k + 1`.
* An eventual bound for each history on the moments of the second family (expected from Core
  `prop:polarisation`(i) and `thm:collected-step`(i), as in [WL] `prop:coefficients`(i)).
* Replacing the tail by the extension changes `a' n` by a sequence tending
  to zero (expected from the prefix dependence in [WL] `prop:coefficients`(ii)).
-/
theorem ParameterConstants.TubeSetting.exists_secondCoeff_of_cover
    {PC : ParameterConstants L} (S : PC.TubeSetting) (P : ZeroCouplingSetting G L)
    {k : ℕ} (hk : k < S.k) (T : TermConstants)
    (a a' : ℕ → (ℕ → ℝ) → ℂ) {K₉ E K₉' : ℝ}
    (hc : ContinuousOn (P.historyStepBeta (PC.tubeThreshold S.tube S.K) k)
      (S.tube.histories S.K k))
    (hs : ∀ᶠ n in atTop, ContinuousOn (fun y ↦ a n y + a' n y)
      (S.tube.histories S.K (k + 1)))
    (h : ∀ᶠ n in atTop, ∀ y ∈ S.tube.histories S.K (k + 1),
      ‖(P.historyStepBeta (PC.tubeThreshold S.tube S.K) k y : ℂ) - a n y‖ ≤
        (S.cover n).cubeSystem.refBound K₉ E ((S.cover n).cubeSystem.size / 2) k)
    (h' : ∀ y ∈ S.tube.histories S.K (k + 1), ∃ z : ℝ, ∀ n : ℕ,
      ‖(z : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
        (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k)
    (hp : ∀ y ∈ S.tube.histories S.K (k + 1),
      ∀ᶠ n in atTop, ‖a' n y‖ ≤ T.C₉ * T.Cδ * T.Ec (S.tube.ref (S.K - (k + 1))))
    (ha : ∀ y ∈ S.tube.histories S.K (k + 1),
      Tendsto (fun n ↦ a' n (S.tube.extendHistory S.K k y) - a' n y) atTop (𝓝 0)) :
    ∃ b : (ℕ → ℝ) → ℝ,
      (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧
      ContinuousOn b (S.tube.histories S.K k) ∧
      (∀ x ∈ S.tube.histories S.K k, |b x| ≤ T.C₉ * T.Cδ * T.Ec (S.tube.ref (S.K - (k + 1)))) ∧
      ∀ y ∈ S.tube.histories S.K (k + 1),
        Tendsto (fun n ↦ a' n y) atTop (𝓝 (b y : ℂ)) ∧ ∀ n : ℕ,
          ‖(b y : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
            (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k := by
  let b (x : ℕ → ℝ) := (limUnder atTop fun n ↦ a' n (S.tube.extendHistory S.K k x)).re
  have hprefix (x x' : ℕ → ℝ) (hx : ∀ j ≤ k, x j = x' j) : b x = b x' := by
    unfold b
    rw [S.tube.extendHistory_congr hx]
  -- Identify the limit on the extension with the real witness on the original history.
  have hm (y : ℕ → ℝ) (hy : y ∈ S.tube.histories S.K (k + 1)) :
      Tendsto (fun n ↦ a' n y) atTop (𝓝 (b y : ℂ)) ∧ ∀ n : ℕ,
        ‖(b y : ℂ) - a' n y‖ ≤ (S.cover n).cubeSystem.refBound K₉'
          (T.Ec (S.tube.ref (S.K - (k + 1)))) ((S.cover n).cubeSystem.size / 2) k := by
    obtain ⟨z, hz⟩ := h' y hy
    have hlim : Tendsto (fun n ↦ a' n y) atTop (𝓝 (z : ℂ)) :=
      S.tendsto_of_norm_sub_le_refBound_cover hz
    have he : Tendsto (fun n ↦ a' n (S.tube.extendHistory S.K k y)) atTop (𝓝 (z : ℂ)) := by
      simpa only [sub_add_cancel, zero_add] using (ha y hy).add hlim
    have hby : b y = z := congrArg Complex.re he.limUnder_eq
    rw [hby]
    exact ⟨hlim, hz⟩
  refine ⟨b, hprefix, ?_, ?_, hm⟩
  · -- Apply continuity of the sum with the collected coefficient supported at this step.
    let β' : ℕ → (ℕ → ℝ) → ℝ := fun j ↦ if j = k then b else 0
    have hβ' : IsCausalCoeff β' := by
      intro j x x' hx
      dsimp only [β']
      split
      · subst j
        exact hprefix x x' hx
      · rfl
    have hβ'k : β' k = b := ite_eq_left rfl
    have hsum := S.continuousOn_histories_of_norm_sub_le_refBound_cover_of_lt hk
      ((P.isCausalCoeff_historyStepBeta (PC.tubeThreshold S.tube S.K)).add hβ') hs h
      (K₉' := K₉') (E' := T.Ec (S.tube.ref (S.K - (k + 1))))
      (Eventually.of_forall fun n y hy ↦ by
        rw [hβ'k]
        exact (hm y hy).2 n)
    rw [hβ'k] at hsum
    exact (hsum.sub hc).congr fun _ _ ↦ (add_sub_cancel_left _ _).symm
  · intro x hx
    have hy := S.tube.mapsTo_extendHistory (hk.trans_le S.le_cutoff) hx
    have hb := le_of_tendsto (hm _ hy).1.norm (hp _ hy)
    rw [Complex.norm_real, Real.norm_eq_abs,
      hprefix _ x (fun _ hj ↦ S.tube.extendHistory_of_le hj)] at hb
    exact hb

/-- **Recursive choice of a causal sequence of coefficients** ([WL] `def:construction`: the
coefficients are defined step by step). If, for each `k < K` and each causal sequence `c` with
the property `P j c (c j)` at the steps `j < k`, some function `b` of `(x₀, …, x_k)` has
`P k c b`, then one causal sequence has the property at every step `k < K`. The property of step
`k` reads only the terms `c j`, `j < k`, of the sequence (`hP`). -/
theorem IsCausalCoeff.exists_of_steps {K : ℕ}
    {P : ℕ → (ℕ → (ℕ → ℝ) → ℝ) → ((ℕ → ℝ) → ℝ) → Prop}
    (hP : ∀ k c c' b, (∀ j < k, c j = c' j) → P k c b → P k c' b)
    (h : ∀ k < K, ∀ c, IsCausalCoeff c → (∀ j < k, P j c (c j)) →
      ∃ b : (ℕ → ℝ) → ℝ, (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧ P k c b) :
    ∃ c, IsCausalCoeff c ∧ ∀ k < K, P k c (c k) := by
  -- Extend a sequence which is good below `n` by one term at a time.
  suffices H : ∀ n ≤ K, ∃ c, IsCausalCoeff c ∧ ∀ k < n, P k c (c k) from H K le_rfl
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨0, fun _ _ _ _ ↦ rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨c, hc, hcP⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨b, hb, hbP⟩ := h n hn c hc hcP
    have hagree (k : ℕ) (hk : k ≤ n) : ∀ j < k, c j = Function.update c n b j :=
      fun j hj ↦ (Function.update_of_ne (hj.trans_le hk).ne b c).symm
    refine ⟨Function.update c n b, fun k x x' hx ↦ ?_, fun k hk ↦ ?_⟩
    · obtain rfl | hkn := eq_or_ne k n
      · simpa only [Function.update_self] using hb x x' hx
      · simpa only [Function.update_of_ne hkn] using hc k x x' hx
    · obtain hk | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
      · rw [Function.update_of_ne hk.ne]
        exact hP k _ _ _ (hagree k hk.le) (hcP k hk)
      · rw [Function.update_self]
        exact hP k _ _ _ (hagree k le_rfl) hbP

/-- **Choose the collected coefficients by recursion on the steps** ([WL] `def:construction`,
`eq:beta-definition`, `lem:infinite-volume`(iv)). In `R K g k c b`, the sequence `c` holds the
coefficients of the target `(K, g)` and `b` is the candidate for the coefficient of step `k + 1`.
So `R` can state the convergence and the estimates on every cover for moments which are formed
with the coefficients already chosen.

What a step reads: by `hR`, `R K g k` reads of `c` only the earlier coefficients `c j`, `j < k`;
and `c j` and `b` read only the entries of the history up to `j` and up to `k`.

Assumed here at each step, given earlier coefficients which are causal and have all the stated
properties: a function `b` which is continuous on `H_k`, obeys the bound of
`prop:coefficients`(i), and satisfies `R` (expected from [WL] `lem:infinite-volume` and
`prop:coefficients`, whose proofs are inductions on the steps). The coefficients obtained are
causal even outside the admissible range. -/
theorem ParameterConstants.exists_isCollectedCoeff_of_steps_recursive {PC : ParameterConstants L}
    (T : TermConstants)
    (R : ℕ → ℝ → ℕ → (ℕ → (ℕ → ℝ) → ℝ) → ((ℕ → ℝ) → ℝ) → Prop)
    (hR : ∀ K g k c c' b, (∀ j < k, c j = c' j) → R K g k c b → R K g k c' b)
    (h : ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
      ∀ c : ℕ → (ℕ → ℝ) → ℝ, IsCausalCoeff c →
        (∀ j < k, ContinuousOn (c j) ((tube hg hle).histories K j) ∧
          (∀ x ∈ (tube hg hle).histories K j,
            |c j x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hg hle).ref (K - (j + 1)))) ∧
          R K g j c (c j)) →
      ∃ b : (ℕ → ℝ) → ℝ, (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧
        ContinuousOn b ((tube hg hle).histories K k) ∧
        (∀ x ∈ (tube hg hle).histories K k,
          |b x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hg hle).ref (K - (k + 1)))) ∧ R K g k c b) :
    ∃ βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ, PC.IsCollectedCoeff T βc ∧
      ∀ K g, 0 < g → g ≤ PC.γ₀ → ∀ k < K, R K g k (βc K g) (βc K g k) := by
  have key (K : ℕ) (g : ℝ) : ∃ c : ℕ → (ℕ → ℝ) → ℝ, IsCausalCoeff c ∧
      ∀ (hg : 0 < g) (hle : g ≤ PC.γ₀), ∀ k < K,
        ContinuousOn (c k) ((tube hg hle).histories K k) ∧
          (∀ x ∈ (tube hg hle).histories K k,
            |c k x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hg hle).ref (K - (k + 1)))) ∧
          R K g k c (c k) := by
    by_cases hv : 0 < g ∧ g ≤ PC.γ₀
    · obtain ⟨c, hc, hcR⟩ := IsCausalCoeff.exists_of_steps
        (P := fun k c b ↦ ContinuousOn b ((tube hv.1 hv.2).histories K k) ∧
          (∀ x ∈ (tube hv.1 hv.2).histories K k,
            |b x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hv.1 hv.2).ref (K - (k + 1)))) ∧ R K g k c b)
        (fun k c c' b hcc' hb ↦ ⟨hb.1, hb.2.1, hR K g k c c' b hcc' hb.2.2⟩) (h K g hv.1 hv.2)
      exact ⟨c, hc, fun _ _ ↦ hcR⟩
    · exact ⟨0, fun _ _ _ _ ↦ rfl, fun hg hle ↦ (hv ⟨hg, hle⟩).elim⟩
  choose βc hcausal hβc using key
  exact ⟨βc, ⟨hcausal, fun K g hg hle k hk ↦ (hβc K g hg hle k hk).1,
    fun K g hg hle k hk ↦ (hβc K g hg hle k hk).2.1⟩,
    fun K g hg hle k hk ↦ (hβc K g hg hle k hk).2.2⟩

/-- **Choose the collected coefficients for data fixed in advance** ([WL] `def:construction`,
`eq:beta-definition`): the case of `exists_isCollectedCoeff_of_steps_recursive` in which the
relation `R` of a step does not read the coefficients of the earlier steps. Existence at each
admissible triple with the stated properties and `R` is assumed here (expected from [WL]
`lem:infinite-volume` and `prop:coefficients`). For moments formed with the earlier
coefficients, as in [WL], use the recursive form. -/
theorem ParameterConstants.exists_isCollectedCoeff_of_steps {PC : ParameterConstants L}
    (T : TermConstants) (R : ℕ → ℝ → ℕ → ((ℕ → ℝ) → ℝ) → Prop)
    (h : ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
      ∃ b : (ℕ → ℝ) → ℝ, (∀ x x', (∀ j ≤ k, x j = x' j) → b x = b x') ∧
        ContinuousOn b ((tube hg hle).histories K k) ∧
        (∀ x ∈ (tube hg hle).histories K k,
          |b x| ≤ T.C₉ * T.Cδ * T.Ec ((tube hg hle).ref (K - (k + 1)))) ∧ R K g k b) :
    ∃ βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ, PC.IsCollectedCoeff T βc ∧
      ∀ K g, 0 < g → g ≤ PC.γ₀ → ∀ k < K, R K g k (βc K g k) :=
  exists_isCollectedCoeff_of_steps_recursive T (fun K g k _ b ↦ R K g k b)
    (fun _ _ _ _ _ _ _ hb ↦ hb) fun K g hg hle k hk _ _ _ ↦ h K g hg hle k hk

end CoreLean.WilsonLoop
