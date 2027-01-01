module

public import CoreLean.WilsonLoop.Proof.StoppingTerms
public import CoreLean.WilsonLoop.Proof.SharedScales
public import CoreLean.WilsonLoop.Proof.PhysicalQuotient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The labelled terms of two runs: the matched decomposition and the physical quotient

[WL] §9–§11 compare the renormalised expectations `W_K(𝒞)` and `W_{K+1}(𝒞)` of two runs, run A
at the cutoff `K` and run B at `K + 1`, on common lattices (`sec:two-runs`).  By
`thm:stopping-identity` each is the quotient `N / Z` of the numerator and the mass of its labelled
terms at the stopping step, the constant of run B being replaced by that of run A
(`eq:constant-swap`).  The terms of the two runs are matched by their choices at the shared scales
(`lem:matched-decomposition`), and the proof of `thm:cauchy` (`sec:cauchy-proof`) bounds the
difference of the two runs class by class:

* the unmatched terms of run B and the old pairs, by `lem:old-component` and `cor:unmatched-old`,
  from `lem:term-bound` and `prop:large-field-weight`;
* the young pairs by `thm:lf-comparison` and the common-support argument in `sec:cauchy-proof`,
  including the all-small-field pair with its shells from `prop:stopping-shells`.

This file states the two runs with their matching (`TwoRunTerms`) and the bounds of the young and
the all-small-field pairs as predicates, and proves the rest: from `lem:old-component` in each run
(`StoppingTerms.summable_and_tsum_indicator_norm_le`, `Proof/OldComponentSums.lean`) and the
decomposition of the difference of the two runs along the matching
(`norm_tsum_sub_tsum_le_of_injective`, split by the classes of the pairs in
`norm_tsum_sub_tsum_le_of_injective_split`), the two-run bound
(`TwoRunTerms.abs_sub_add_norm_sub_le`) and the presentation of `W_K`, `W_{K+1}` as a physical
quotient (`TwoRunTerms.toPhysicalQuotient`), from which `thm:cauchy` is proved
(`Proof/PhysicalQuotient.lean`).

## Main definitions

* `StoppingTerms.Matching A B`: the matching of the labelled terms `A` of run A at the step `K'`
  and `B` of run B at `K' + 1` ([WL] `lem:matched-decomposition`), with the same labels at the
  shared scales.
* `StoppingTerms.TrivialPairBound`, `StoppingTerms.Matching.YoungPairBound` split the comparison in
  [WL] `sec:cauchy-proof` into the all-small-field pair and the other young pairs, those of
  `StoppingTerms.youngSet` ([WL] `eq:young-old`).
* `CoreLean.WilsonLoop.TwoRunTerms W W' L K'`: the labelled terms of the two runs, at the stopping
  steps `K'` and `K' + 1`, on shifted cube systems, matched.
* `ComparisonScales.youngDepth K` is the depth `⌊H/2⌋` of [WL] `eq:young-old`.
* `StoppingTerms.Matching.Covers e` asks that every term of run B with `Z^B_e = ∅` be matched.
  This is the label version of the last assertion of [WL] `lem:matched-decomposition`.
* `TwoRunTerms.IsYoung`: the young pairs of [WL] `eq:young-old`; `TwoRunTerms.oldVolume m` and
  `TwoRunTerms.unmatchedVolume K' e`, the numbers `m + 1` and `K' + 2 - e` of `cor:unmatched-old`
  (`K' + 1` in [WL]).
* `CoreLean.WilsonLoop.TwoRunTermBounds W L K'`: matched two runs for the consecutive terms of a
  sequence, from some index on, at the stopping steps `K'(K)`, with the rates of
  `eq:cauchy-sequence`.
* `CoreLean.WilsonLoop.RGConstruction.HasTwoRunTermBounds`: these for the renormalised
  expectations of an RG construction.

## Main statements

* `norm_tsum_sub_tsum_le_of_injective_split`: the difference of the sums of two families matched
  by an injection, by the classes of the pairs (from `norm_tsum_sub_tsum_le_of_injective`,
  `ForMathlib/Analysis/Normed/Group/InfiniteSum.lean`).
* `TwoRunTerms.exists_le_historyVolume_of_notMem_range`,
  `TwoRunTerms.exists_le_historyVolume_of_not_isYoung`: the counts of [WL] `cor:unmatched-old`,
  from the labels (`Proof/SharedScales.lean`).
* `TwoRunTerms.abs_sub_add_norm_sub_le`: the two-run bound of the proof of `thm:cauchy`
  (`cor:unmatched-old` with the matched pairs of `sec:cauchy-proof`).
* `TwoRunTerms.toPhysicalQuotient`: the matched two runs give a `PhysicalQuotient`.
* `ComparisonScales.youngDepth_le_sub`, `ComparisonScales.two_mul_youngDepth_le_sub` and
  `ComparisonScales.oldComponentFactor_le_mul_cauchyRate` give the depth and the cost of the
  discarded terms in [WL] `sec:cauchy-proof`.
* `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`: the bounds on two runs with the labelled
  terms give `RGConstruction.HasTwoRunBounds`, hence `thm:cauchy`.

## Implementation notes

* The type `TwoRunTerms` does not pin its terms down: the matching is tied to the labels
  (`StoppingTerms.Matching.label_agree`, `StoppingTerms.Matching.Z_one_eq_empty`,
  `TwoRunTerms.covers`), and for an odd `L ≥ 3` a presentation by
  one term in each run exists for every pair of numbers (see `TwoRunTerms`), so that for the
  stopping steps `K - j_q`, `TwoRunTermBounds` is equivalent to `TwoRunBounds` in Lean.  The
  presentation of a construction of [WL] by the terms of its runs is proved from the estimates of
  its runs (`ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds`,
  `Proof/TwoRunTermEstimates.lean`).
* [WL] `eq:young-old` uses `m = ⌊H/2⌋` with `H` evaluated at the cutoff `K`.
  The earlier depth `⌊K'/2⌋` left more pairs to compare than `thm:lf-comparison` covers.
  Its larger history volume made the contribution from `lem:old-component` smaller.
  The earlier pair bounds relative to the trivial masses were stronger than the bounds
  relative to `Z_A + Z_B` in the proof of `thm:cauchy`. Each one-run estimate still uses
  the trivial mass of that run.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean

namespace WilsonLoop

open StoppingTerms

/-! ### Two families matched by an injection, split by the classes of the pairs -/

/-- **The difference of two families matched by an injection, by classes of pairs** (the
decomposition of the proof of [WL] `thm:cauchy`, `sec:cauchy-proof`): for an injection
`m : α → β`, absolutely summable families `f` on `β` and `g` on `α`, an index `a₀` and a set `Y`
of indices, `‖∑ f - ∑ g‖` is at most the difference at `a₀`, the differences on `Y \ {a₀}`, the
norms of `g` and of `f ∘ m` on the other indices `O = {a₀}ᶜ \ Y`, and the norms of `f` off the
range of `m`.  This is `norm_tsum_sub_tsum_le_of_injective` with the sum over the matched pairs
split into these classes. -/
theorem norm_tsum_sub_tsum_le_of_injective_split {α β E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {m : α → β} (hm : Function.Injective m) {f : β → E} {g : α → E}
    (hf : Summable fun b ↦ ‖f b‖) (hg : Summable fun a ↦ ‖g a‖) (a₀ : α) (Y : Set α) :
    ‖∑' b, f b - ∑' a, g a‖ ≤ ‖f (m a₀) - g a₀‖ +
      ∑' a, (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      ∑' a, ({a₀}ᶜ \ Y).indicator (fun a ↦ ‖g a‖) a +
      ∑' b, (m '' ({a₀}ᶜ \ Y)).indicator (fun b ↦ ‖f b‖) b +
      ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
  classical
  set O : Set α := {a₀}ᶜ \ Y
  have hfm : Summable fun a ↦ ‖f (m a)‖ := hf.comp_injective hm
  have hd : Summable fun a ↦ ‖f (m a) - g a‖ :=
    (hfm.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ norm_sub_le _ _
  -- each matched pair falls in one of the classes `{a₀}`, `Y \ {a₀}` and `O`
  have hparts : ∀ a, ‖f (m a) - g a‖ ≤ ({a₀} : Set α).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
      (O.indicator (fun a ↦ ‖g a‖) a + O.indicator (fun a ↦ ‖f (m a)‖) a) := fun a ↦ by
    by_cases h0 : a = a₀
    · subst h0
      simp [O]
    by_cases hY : a ∈ Y
    · simp [h0, hY, O]
    · have hO : a ∈ O := ⟨h0, hY⟩
      rw [indicator_of_mem hO, indicator_of_mem hO,
        indicator_of_notMem (show a ∉ ({a₀} : Set α) from h0),
        indicator_of_notMem (show a ∉ Y \ {a₀} from fun h ↦ hY h.1), zero_add, zero_add,
        add_comm ‖g a‖]
      exact norm_sub_le _ _
  have hs₀ : Summable (({a₀} : Set α).indicator fun a ↦ ‖f (m a) - g a‖) := hd.indicator _
  have hsY : Summable ((Y \ {a₀}).indicator fun a ↦ ‖f (m a) - g a‖) := hd.indicator _
  have hsg : Summable (O.indicator fun a ↦ ‖g a‖) := hg.indicator _
  have hsf : Summable (O.indicator fun a ↦ ‖f (m a)‖) := hfm.indicator _
  have himage : ∑' a, O.indicator (fun a ↦ ‖f (m a)‖) a =
      ∑' b, (m '' O).indicator (fun b ↦ ‖f b‖) b := by
    rw [← hm.tsum_eq (f := (m '' O).indicator fun b ↦ ‖f b‖)
      (support_indicator_subset.trans (image_subset_range _ _))]
    refine tsum_congr fun a ↦ ?_
    rw [indicator_image hm]
    rfl
  calc ‖∑' b, f b - ∑' a, g a‖
      ≤ ∑' a, ‖f (m a) - g a‖ + ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
        rw [← tsum_subtype]
        exact norm_tsum_sub_tsum_le_of_injective hm hf hg
    _ ≤ (‖f (m a₀) - g a₀‖ + ∑' a, (Y \ {a₀}).indicator (fun a ↦ ‖f (m a) - g a‖) a +
          (∑' a, O.indicator (fun a ↦ ‖g a‖) a + ∑' a, O.indicator (fun a ↦ ‖f (m a)‖) a)) +
          ∑' b, (range m)ᶜ.indicator (fun b ↦ ‖f b‖) b := by
        gcongr
        refine (hd.tsum_le_tsum hparts ((hs₀.add hsY).add (hsg.add hsf))).trans (le_of_eq ?_)
        rw [(hs₀.add hsY).tsum_add (hsg.add hsf), hs₀.tsum_add hsY, hsg.tsum_add hsf,
          tsum_eq_single a₀ fun a ha ↦ indicator_of_notMem ha _, indicator_of_mem rfl]
    _ = _ := by
        rw [himage]
        ring

/-! ### The matching of the terms of two runs -/

namespace StoppingTerms

variable {W W' : ℂ} {L K' K'' : ℕ}

/-- **The bound of the all-small-field pair** of two runs `A` and `B` ([WL] `sec:cauchy-proof`, with
`prop:stopping-shells` for the stopping tests): the masses and the numerators of their terms `ℓ₀`
differ by at most `r (Z_A + Z_B)`.  It reads only the two terms `ℓ₀`, which every matching pairs
(`Matching.map_trivialTerm`). -/
def TrivialPairBound (A : StoppingTerms W L K') (B : StoppingTerms W' L K'') (r : ℝ) : Prop :=
  |B.mass B.trivialTerm - A.mass A.trivialTerm| +
      ‖B.termNumerator B.trivialTerm - A.termNumerator A.trivialTerm‖ ≤
    r * (A.totalMass + B.totalMass)

variable {A : StoppingTerms W L K'} {B : StoppingTerms W' L K''}

/-- The bound of the all-small-field pair implies `0 ≤ r` when `0 < Z_A + Z_B`
([WL] `sec:cauchy-proof`). -/
theorem TrivialPairBound.nonneg {r : ℝ} (h : A.TrivialPairBound B r)
    (hpos : 0 < A.totalMass + B.totalMass) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans h) hpos

@[simp]
theorem trivialPairBound_castNumber_iff {W₁ W₂ : ℂ} (hA : W = W₁) (hB : W' = W₂) {r : ℝ} :
    (A.castNumber hA).TrivialPairBound (B.castNumber hB) r ↔ A.TrivialPairBound B r :=
  Iff.rfl

/-- The bound of the all-small-field pair holds for every larger `r`. -/
theorem TrivialPairBound.mono {r r' : ℝ} (h : A.TrivialPairBound B r) (hr : r ≤ r') :
    A.TrivialPairBound B r' :=
  h.trans (mul_le_mul_of_nonneg_right hr (add_nonneg totalMass_nonneg totalMass_nonneg))

variable (A) in
/-- **The terms of the nontrivial young pairs at the depth `m`** ([WL] `eq:young-old`): the terms of
run A other than `ℓ₀` whose components are born at the scales `≥ K' - m`. -/
def youngSet (m : ℕ) : Set A.expansion.Index :=
  {ℓ | (A.label ℓ).IsYoung (K' - m)} \ {A.trivialTerm}

variable (A) in
/-- **The matching of the terms of two runs** ([WL] `lem:matched-decomposition`, Supplement
`S-lem:matched-terms`), for the labelled terms `A` of run A at its stopping step `K'` and `B` of run
B at its stopping step `K' + 1`: matching the choices at the shared scales is an injection of the
terms of run A into those of run B under which matched terms have the same labels at the shared
scales `j ≥ 1` and the same relic regions (`Label.AgreeShifted`), which sends `ℓ₀` to `ℓ₀`, and
whose range has `Z^B_1 = ∅`, as follows from trivial choices at the extra step.

In [WL] `lem:matched-decomposition` the range consists of terms with trivial choices at the
extra step. Every other term has a component descended from the extra step. The coverage
condition for labels is a separate statement (`Matching.Covers`).

The labels at the shared scales, the trivial choices at the extra step and the relic regions fix
the label of the matched term of run B; so where the labels determine the terms of run B, as for
the labelled terms of a density, which are indexed by their labels (`Density.labelledTerms`), a
matching, if there is one, is the matching of the choices. -/
structure Matching (B : StoppingTerms W' L (K' + 1)) where
  /-- The matching of the choices at the shared scales. -/
  toFun : A.expansion.Index → B.expansion.Index
  injective' : Function.Injective toFun
  label_agree' : ∀ ℓ, (A.label ℓ).AgreeShifted (B.label (toFun ℓ))
  map_trivialTerm' : toFun A.trivialTerm = B.trivialTerm
  Z_one_eq_empty' : ∀ ℓ, (B.label (toFun ℓ)).Z 1 = ∅

namespace Matching

variable {B : StoppingTerms W' L (K' + 1)}

instance : FunLike (A.Matching B) A.expansion.Index B.expansion.Index where
  coe := toFun
  coe_injective M M' h := by
    cases M
    cases M'
    congr

variable (M : A.Matching B)

@[simp]
theorem toFun_eq_coe : M.toFun = ⇑M :=
  rfl

/-- The matching is injective ([WL] `lem:matched-decomposition`). -/
theorem injective : Function.Injective M :=
  M.injective'

/-- Matched terms have the same labels at the shared scales `j ≥ 1` and the same relic regions
([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`). -/
theorem label_agree (ℓ : A.expansion.Index) : (A.label ℓ).AgreeShifted (B.label (M ℓ)) :=
  M.label_agree' ℓ

/-- The all-small-field terms are matched: all the choices of `ℓ₀` are trivial ([WL]
`lem:matched-decomposition`). -/
theorem map_trivialTerm : M A.trivialTerm = B.trivialTerm :=
  M.map_trivialTerm'

/-- A matched label of run B has `Z^B_1 = ∅`, as required by trivial choices at the extra
step ([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`). -/
theorem Z_one_eq_empty (ℓ : A.expansion.Index) : (B.label (M ℓ)).Z 1 = ∅ :=
  M.Z_one_eq_empty' ℓ

/-- **The matching covers the terms of run B without large fields at the scale `e`.**
Every term with `Z^B_e = ∅` is matched. Hence an unmatched term has a component of history
volume at least `K' + 2 - e` (`TwoRunTerms.exists_le_historyVolume_of_notMem_range`).

In [WL] `lem:matched-decomposition` an unmatched term has a component at the stopping step
which "descends from a region born at the shared scale `0`". Supplement `S-def:matched-terms`(iii)
takes the least shared scale in its history. A merger takes the minimum of predecessor births.
A first-class treatment ends a history, and a second-class treatment continues it through a
relic ([WL] `eq:history-quantities`). This gives the count `K' + 1` in `cor:unmatched-old`.

Lean uses the first indexing of the Core (`lem:operation-gluing`, `RunData.next`) and groups
terms by label. For these labels `e = 1` is false. For infinitely many cutoffs run B has an
operation of old order `1` at an order `j* + 1` where run A's operation is inactive. A treatment
of the second class there erases `Z^B_j ∩ X` for `j ≤ j*` and leaves a relic `(j* + 1, X)` which
no label of run A has. Thus even `Z^B_1 = ∅` can leave an unmatched label.

For a construction we take `e` one more than the largest depth of run B's operations,
of order `O(log log K)`. The resulting count `K' + 2 - e` suffices for `thm:cauchy`
(`TwoRunTermBounds.toTwoRunBounds`). -/
def Covers (e : ℕ) : Prop :=
  ∀ ℓ, (B.label ℓ).Z e = ∅ → ℓ ∈ Set.range M

variable {M} in
/-- A matching which covers the terms without large fields at the scale `e` covers those without
large fields at a larger scale (`Label.Z_mono`). -/
theorem Covers.mono {e e' : ℕ} (h : M.Covers e) (he : e ≤ e') : M.Covers e' :=
  fun ℓ hℓ ↦ h ℓ (Finset.subset_empty.1 (((B.label ℓ).Z_mono he).trans hℓ.subset))

/-- **The bound of the nontrivial young pairs** ([WL] `sec:cauchy-proof`, from
`thm:lf-comparison`, `lem:soft-shells` and Supplement `S-prop:dressed-loops-two-runs`): over the
pairs other than `ℓ₀` whose term of run A has its components born at the scales `≥ K' - m`
([WL] `eq:young-old`, `youngSet`), the sum of the differences of masses and numerators is at most
`r (Z_A + Z_B)`.  When `K' ≤ m` the sum includes every nontrivial matched pair.  The earlier depth
`⌊K'/2⌋` included more pairs than `thm:lf-comparison` covers, and the trivial masses gave a
stronger requirement than the total masses in the proof of `thm:cauchy`. -/
def YoungPairBound (m : ℕ) (r : ℝ) : Prop :=
  ∑' ℓ, (A.youngSet m).indicator (fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ℓ ≤
    r * (A.totalMass + B.totalMass)

variable {M}

/-- The young-pair bound at depth `m` implies `0 ≤ r` when `0 < Z_A + Z_B`
([WL] `sec:cauchy-proof`). -/
theorem YoungPairBound.nonneg {m : ℕ} {r : ℝ} (h : M.YoungPairBound m r)
    (hpos : 0 < A.totalMass + B.totalMass) : 0 ≤ r :=
  nonneg_of_mul_nonneg_left ((tsum_nonneg fun ℓ ↦ indicator_nonneg
    (fun ℓ _ ↦ by positivity) ℓ).trans h) hpos

/-- The young-pair bound holds for every larger `r`. -/
theorem YoungPairBound.mono {m : ℕ} {r r' : ℝ} (h : M.YoungPairBound m r) (hr : r ≤ r') :
    M.YoungPairBound m r' :=
  h.trans (mul_le_mul_of_nonneg_right hr (add_nonneg totalMass_nonneg totalMass_nonneg))

variable (M) in
/-- The matching of the casts of the two runs for equal numbers (`StoppingTerms.castNumber`). -/
def castNumber {W₁ W₂ : ℂ} (hA : W = W₁) (hB : W' = W₂) :
    (A.castNumber hA).Matching (B.castNumber hB) where
  toFun := M
  injective' := M.injective
  label_agree' := M.label_agree
  map_trivialTerm' := M.map_trivialTerm
  Z_one_eq_empty' := M.Z_one_eq_empty

@[simp]
theorem coe_castNumber {W₁ W₂ : ℂ} (hA : W = W₁) (hB : W' = W₂) : ⇑(M.castNumber hA hB) = ⇑M :=
  rfl

@[simp]
theorem covers_castNumber_iff {W₁ W₂ : ℂ} (hA : W = W₁) (hB : W' = W₂) {e : ℕ} :
    (M.castNumber hA hB).Covers e ↔ M.Covers e :=
  Iff.rfl

@[simp]
theorem youngPairBound_castNumber_iff {W₁ W₂ : ℂ} (hA : W = W₁) (hB : W' = W₂) {m : ℕ}
    {r : ℝ} : (M.castNumber hA hB).YoungPairBound m r ↔ M.YoungPairBound m r :=
  Iff.rfl

/-- **The label of a matched term of run B is fixed by the label of its term of run A** ([WL]
`lem:matched-decomposition`, Supplement `S-lem:matched-terms`): it has no large field at the
extra step and agrees with the label of run A at the shared scales
(`Label.AgreeShifted.right_unique`). -/
theorem label_eq (M M' : A.Matching B) (ℓ : A.expansion.Index) :
    B.label (M ℓ) = B.label (M' ℓ) :=
  (M.label_agree ℓ).right_unique (M'.label_agree ℓ) (M.Z_one_eq_empty ℓ) (M'.Z_one_eq_empty ℓ)

/-- **There is at most one matching** when the labels of run B determine its terms, as for the
labelled terms of a density, which are indexed by their labels (`Density.labelledTerms`): the
matched term of run B is then the term with the label fixed by `label_eq`. -/
theorem subsingleton_of_injective_label (hB : Function.Injective B.label) :
    Subsingleton (A.Matching B) :=
  ⟨fun M M' ↦ DFunLike.coe_injective (funext fun ℓ ↦ hB (label_eq M M' ℓ))⟩

end Matching

end StoppingTerms

/-- **Two runs at their common stopping step, matched** ([WL] `sec:two-runs`,
`lem:matched-decomposition`, the proof of `thm:cauchy` in `sec:cauchy-proof`), for two numbers `W`
(run A, the renormalised expectation `W_K(𝒞)`) and `W'` (run B, `W_{K+1}(𝒞)`): the difference
`E^B_const - E^A_const` of the constants of the dressed loops of the two runs; the labelled terms
of run A at its stopping step `K'` (`StoppingTerms W L K'`) and those of run B with the constant of
run A at its stopping step `K' + 1` (`StoppingTerms W^{B,A} L (K' + 1)`,
`W' = e^{E^B - E^A} W^{B,A}`, `eq:constant-swap`), on cube systems of which that of run B is the
shift of that of run A (`lem:shared-parameters`, `CubeSystem.IsShift`); and the matching of the
choices at the shared scales (`StoppingTerms.Matching`, `lem:matched-decomposition`), with the scale
`e` of run B at which the label of an unmatched term shows a large field
(`StoppingTerms.Matching.Covers`).

From these, the young pairs (`TwoRunTerms.IsYoung`, `eq:young-old`) are defined, and the lower
bounds `m + 1` and `K' + 2 - e` of the history volumes of a component of the terms of an old pair
and of an unmatched term of run B are proved (`cor:unmatched-old`:
`TwoRunTerms.exists_le_historyVolume_of_not_isYoung`,
`TwoRunTerms.exists_le_historyVolume_of_notMem_range`), as is the agreement of the young pairs of
the two runs (`TwoRunTerms.isYoung_iff`).

The data are not pinned down by the type: for an odd `L ≥ 3` (the blocking factors of the cube
systems, `Scales.odd_L`, `Scales.three_le_L`; for other `L` there are no `StoppingTerms`), every
pair of numbers has a presentation by one term in each run (with `constSwap = 0`, the cube systems
`C` and `CubeSystem.succ C`, the labels `Label.top` and the identity matching); with it the bound
of the all-small-field pair with `r` says `|W' - W| ≤ 2 r`, the young-pair bound holds for
`r ≥ 0`, and there are no old pairs or unmatched terms.  The runs of a construction of [WL] are
`ZeroCouplingSetting.WLConstruction.stoppingTerms` and `stoppingTermsSucc`
(`Proof/TwoRunTermEstimates.lean`), with the constant of run B kept (`constSwap = 0`). -/
structure TwoRunTerms (W W' : ℂ) (L K' : ℕ) where
  /-- The difference `E^B_const - E^A_const` of the constants of the two runs. -/
  constSwap : ℂ
  /-- The number `W^{B,A}`: run B with the constant of run A ([WL] `eq:constant-swap`).  It is
  determined by the other data, as `e^{-constSwap} W'` (`eq_exp_constSwap_mul`); it is a field
  only so that the type of `runB` does not involve `Complex.exp`. -/
  swappedValue : ℂ
  /-- `W' = e^{E^B - E^A} W^{B,A}` ([WL] `eq:constant-swap`). -/
  eq_exp_constSwap_mul : W' = Complex.exp constSwap * swappedValue
  /-- The labelled terms of run A at its stopping step `K'`. -/
  runA : StoppingTerms W L K'
  /-- The labelled terms of run B at its stopping step `K' + 1` ([WL] `lem:shared-parameters`(ii)),
  with the constant of run A. -/
  runB : StoppingTerms swappedValue L (K' + 1)
  /-- The cube system of run B is the shift of that of run A: the same grids at the shared scales
  ([WL] `lem:shared-parameters`(i)). -/
  cubeSystem_isShift : runA.cubeSystem.IsShift runB.cubeSystem
  /-- The matching of the choices at the shared scales ([WL] `lem:matched-decomposition`). -/
  toMatching : runA.Matching runB
  /-- The scale `e` at which an unmatched label of run B shows a large field. For a construction
  one can take one more than the largest depth of run B's operations
  (`StoppingTerms.Matching.Covers`). -/
  unmatchedScale : ℕ
  /-- Every term with `Z^B_e = ∅` is matched, the label version of the last assertion of
  [WL] `lem:matched-decomposition`. -/
  covers : toMatching.Covers unmatchedScale

/-- The lower bound `m + 1` on the history volume of a component of each term of an old
pair at depth `m` ([WL] `cor:unmatched-old`). -/
def TwoRunTerms.oldVolume (m : ℕ) : ℝ :=
  (m : ℝ) + 1

/-- The lower bound `K' + 2 - e` of a history volume of an unmatched term of run B, at the
stopping step `K'` of run A, for a matching which covers the terms of run B without large fields at
the scale `e` of run B (`StoppingTerms.Matching.Covers`). [WL] `cor:unmatched-old` counts
`K' + 1` scales by descent from the extra step. -/
def TwoRunTerms.unmatchedVolume (K' e : ℕ) : ℝ :=
  ((K' + 2 - e : ℕ) : ℝ)

namespace TwoRunTerms

variable {W W' : ℂ} {L K' : ℕ} (R : TwoRunTerms W W' L K')

/-- A matched pair is young at depth `m` when every component of run A is born at
a scale `≥ K' - m` ([WL] `eq:young-old`). Natural subtraction makes this threshold zero
for `K' ≤ m`. The earlier `⌊K'/2⌋` included more pairs than `thm:lf-comparison` covers
at `⌊H/2⌋`. -/
def IsYoung (m : ℕ) (ℓ : R.runA.expansion.Index) : Prop :=
  (R.runA.label ℓ).IsYoung (K' - m)

/-- Every matched pair is young when the depth reaches the stopping step, in particular
at `K' = 0` ([WL] `eq:young-old`). -/
theorem isYoung_of_le {m : ℕ} (hm : K' ≤ m) (ℓ : R.runA.expansion.Index) : R.IsYoung m ℓ :=
  fun _ _ ↦ (Nat.sub_eq_zero_of_le hm).le.trans (Nat.zero_le _)

/-- The term of run A is young at `K' - m` iff its matched term of run B is young at
`K' - m + 1`, the same shared scale ([WL] `eq:young-old`). This is
`Label.AgreeShifted.isYoung_succ_iff` with `Z^B_1 = ∅` on matched terms. For `K' ≤ m`
the shared scale zero is scale one of run B. -/
theorem isYoung_iff (m : ℕ) (ℓ : R.runA.expansion.Index) :
    R.IsYoung m ℓ ↔ (R.runB.label (R.toMatching ℓ)).IsYoung (K' - m + 1) :=
  ((R.toMatching.label_agree ℓ).isYoung_succ_iff R.cubeSystem_isShift
    (R.toMatching.Z_one_eq_empty ℓ)).symm

/-- The all-small-field pair is young at every depth `m` ([WL] `eq:young-old`),
since the label of `ℓ₀` has no large-field components. -/
theorem isYoung_trivialTerm (m : ℕ) : R.IsYoung m R.runA.trivialTerm := fun _ hX ↦
  absurd ((Label.largeComponents_eq_empty_of_Z_eq_empty
    ((R.runA.Z_eq_empty_iff _).2 rfl)) ▸ hX) (Finset.notMem_empty _)

/-- **An unmatched term of run B has a component of history volume at least `K' + 2 - e`** ([WL]
`cor:unmatched-old`, from `lem:matched-decomposition`), for the scale `e = unmatchedScale` of the
matching: it has a large field at the scale `e` of run B (`TwoRunTerms.covers`), or, if
`e > K' + 1`, at the stopping step, and that lies in a component born at the latest at this scale.
[WL] `cor:unmatched-old` counts `K' + 1` scales by descent through relics. -/
theorem exists_le_historyVolume_of_notMem_range {ℓ : R.runB.expansion.Index}
    (hℓ : ℓ ∉ range R.toMatching) :
    ∃ X, unmatchedVolume K' R.unmatchedScale ≤ R.runB.historyVolume ℓ X := by
  have hb : min R.unmatchedScale (K' + 1) ≤ K' + 1 := min_le_right _ _
  have hZ : (R.runB.label ℓ).Z (min R.unmatchedScale (K' + 1)) ≠ ∅ := by
    rcases le_total R.unmatchedScale (K' + 1) with h | h
    · rw [min_eq_left h]
      exact mt (R.covers ℓ) hℓ
    · rw [min_eq_right h, Ne, R.runB.Z_eq_empty_iff]
      rintro rfl
      exact hℓ ⟨_, R.toMatching.map_trivialTerm⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hZ
  obtain ⟨Y, hY, hbY⟩ := (R.runB.label ℓ).exists_mem_largeComponents_birthScale_le hb hx
  refine ⟨⟨Y, hY⟩, le_trans ?_ (R.runB.sub_le_historyVolume_of_birthScale_le ⟨Y, hY⟩ hbY)⟩
  exact Nat.cast_le.2 (by omega)

/-- **Both terms of an old pair have a component of history volume at least `m + 1`** ([WL]
`cor:unmatched-old`): the term of run A is not young at the scale `K' - m`, and that of run B, which
has the same labels at the shared scales, is not young at the scale `K' - m + 1`; each has a
component born before these scales, of history volume at least `m + 2`. -/
theorem exists_le_historyVolume_of_not_isYoung {m : ℕ}
    {ℓ : R.runA.expansion.Index} (hℓ : ¬ R.IsYoung m ℓ) :
    (∃ X, oldVolume m ≤ R.runA.historyVolume ℓ X) ∧
      ∃ X, oldVolume m ≤ R.runB.historyVolume (R.toMatching ℓ) X := by
  have hm : m < K' := lt_of_not_ge fun h ↦ hℓ (R.isYoung_of_le h ℓ)
  obtain ⟨XA, hXA⟩ := R.runA.exists_le_historyVolume_of_not_isYoung hℓ
  obtain ⟨XB, hXB⟩ := R.runB.exists_le_historyVolume_of_not_isYoung
    ((R.toMatching.label_agree ℓ).not_isYoung_succ R.cubeSystem_isShift hℓ)
  refine ⟨⟨XA, le_trans ?_ hXA⟩, ⟨XB, le_trans ?_ hXB⟩⟩ <;>
  · rw [oldVolume]
    exact_mod_cast (by omega)

variable {R}

/-- **The two-run bound** ([WL] `sec:cauchy-proof`): along the matching, the difference of the
masses and of the numerators of the two runs is at most the bound of the all-small-field pair
and that of the other young pairs (`sec:cauchy-proof`), plus the sums over the old pairs
and the unmatched terms of run B (`cor:unmatched-old`, by `lem:old-component` in each run).
Only the one-run estimates use the trivial masses. The resulting bound is relative to
the sum `Z_A + Z_B` of the total masses.  The constants are those of `lem:old-component`
(`StoppingTerms.summable_and_tsum_indicator_norm_le`). -/
theorem abs_sub_add_norm_sub_le {m : ℕ} {B I Cw Bh CP δ r₀ r : ℝ}
    (hTA : R.runA.TermBound B I Cw) (hTB : R.runB.TermBound B I Cw)
    (hLA : R.runA.LargeFieldWeight Bh δ) (hLB : R.runB.LargeFieldWeight Bh δ) (hCP : 1 ≤ CP)
    (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) (h₀ : R.runA.TrivialPairBound R.runB r₀)
    (hy : R.toMatching.YoungPairBound m r) :
    |R.runB.totalMass - R.runA.totalMass| + ‖R.runB.numerator - R.runA.numerator‖ ≤
      (r₀ + r + δ * (2 * oldComponentFactor B I CP (oldVolume m) +
        oldComponentFactor B I CP (unmatchedVolume K' R.unmatchedScale))) *
        (R.runA.totalMass + R.runB.totalMass) := by
  classical
  -- the young pairs `Y` and the old pairs `O` of run A
  have hm := R.toMatching.injective
  have hm₀ := R.toMatching.map_trivialTerm
  -- the old pairs and the unmatched terms, by `lem:old-component`
  have hOA := R.runA.summable_and_tsum_indicator_norm_le hTA hLA hCP hBh hCw
    (S := {R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ}) (p := oldVolume m) (fun h ↦ h.1 rfl)
    fun _ hℓ ↦ (R.exists_le_historyVolume_of_not_isYoung hℓ.2).1
  have hOB := R.runB.summable_and_tsum_indicator_norm_le hTB hLB hCP hBh hCw
    (S := R.toMatching '' ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ})) (p := oldVolume m)
    (fun ⟨ℓ, hℓ, he⟩ ↦ hℓ.1 (hm (he.trans hm₀.symm)))
    (by
      rintro _ ⟨ℓ, hℓ, rfl⟩
      exact (R.exists_le_historyVolume_of_not_isYoung hℓ.2).2)
  have hU := R.runB.summable_and_tsum_indicator_norm_le hTB hLB hCP hBh hCw
    (S := (range R.toMatching)ᶜ) (p := unmatchedVolume K' R.unmatchedScale) (fun h ↦ h ⟨_, hm₀⟩)
    fun _ hℓ ↦ R.exists_le_historyVolume_of_notMem_range hℓ
  -- the masses and the numerators are absolutely summable
  have hCwBh : Cw ≤ Bh := by linarith
  have hsNA := R.runA.summable_norm_termNumerator hTA hLA hCwBh
  have hsNB := R.runB.summable_norm_termNumerator hTB hLB hCwBh
  have hdZ : Summable fun ℓ ↦ ‖R.runB.mass (R.toMatching ℓ) - R.runA.mass ℓ‖ :=
    ((summable_norm_mass.comp_injective hm).add summable_norm_mass).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
  have hdN : Summable fun ℓ ↦ ‖R.runB.termNumerator (R.toMatching ℓ) - R.runA.termNumerator ℓ‖ :=
    ((hsNB.comp_injective hm).add hsNA).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_sub_le _ _
  -- the difference along the matching, for the masses and for the numerators
  have hZ := norm_tsum_sub_tsum_le_of_injective_split hm summable_norm_mass summable_norm_mass
    R.runA.trivialTerm {ℓ | R.IsYoung m ℓ}
  have hN := norm_tsum_sub_tsum_le_of_injective_split hm hsNB hsNA
    R.runA.trivialTerm {ℓ | R.IsYoung m ℓ}
  -- the sums over a set of a sum of two summable families
  have hadd : ∀ {ι : Type} (S : Set ι) {u v : ι → ℝ}, Summable u → Summable v →
      ∑' i, S.indicator u i + ∑' i, S.indicator v i =
        ∑' i, S.indicator (fun i ↦ u i + v i) i := fun S u v hu hv ↦ by
    rw [← (hu.indicator S).tsum_add (hv.indicator S)]
    exact tsum_congr fun i ↦ (congrFun (indicator_add' S u v) i).symm
  have eY := hadd ({ℓ | R.IsYoung m ℓ} \ {R.runA.trivialTerm}) hdZ hdN
  have eOA := hadd ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ}) summable_norm_mass hsNA
  have eOB := hadd (R.toMatching '' ({R.runA.trivialTerm}ᶜ \ {ℓ | R.IsYoung m ℓ}))
    summable_norm_mass hsNB
  have eU := hadd (range R.toMatching)ᶜ summable_norm_mass hsNB
  -- the bounds of the all-small-field pair and of the young pairs
  have h₀' : ‖R.runB.mass (R.toMatching R.runA.trivialTerm) - R.runA.mass R.runA.trivialTerm‖ +
      ‖R.runB.termNumerator (R.toMatching R.runA.trivialTerm) -
        R.runA.termNumerator R.runA.trivialTerm‖ ≤
      r₀ * (R.runA.totalMass + R.runB.totalMass) := by
    rw [hm₀, Real.norm_eq_abs]
    exact h₀
  have hy' : ∑' ℓ, ({ℓ | R.IsYoung m ℓ} \ {R.runA.trivialTerm}).indicator (fun ℓ ↦
      ‖R.runB.mass (R.toMatching ℓ) - R.runA.mass ℓ‖ +
        ‖R.runB.termNumerator (R.toMatching ℓ) - R.runA.termNumerator ℓ‖) ℓ ≤
      r * (R.runA.totalMass + R.runB.totalMass) := by
    simpa only [StoppingTerms.Matching.YoungPairBound, StoppingTerms.youngSet, Real.norm_eq_abs,
      TwoRunTerms.IsYoung]
      using hy
  -- Only the discarded terms still carry a factor of the trivial mass.
  have hA₀ := mass_le_totalMass (T := R.runA) R.runA.trivialTerm
  have hB₀ := mass_le_totalMass (T := R.runB) R.runB.trivialTerm
  have hδ := hLA.nonneg (zero_le_one.trans (hCP.trans hBh))
  have hδo := mul_nonneg hδ (oldComponentFactor_nonneg B I CP (oldVolume m))
  have hδu := mul_nonneg hδ
    (oldComponentFactor_nonneg B I CP (unmatchedVolume K' R.unmatchedScale))
  have hZA := totalMass_nonneg (T := R.runA)
  have hZB := totalMass_nonneg (T := R.runB)
  rw [← Real.norm_eq_abs]
  unfold totalMass numerator at *
  linarith [mul_le_mul_of_nonneg_left hA₀ hδo,
    mul_le_mul_of_nonneg_left hB₀ hδo, mul_le_mul_of_nonneg_left hB₀ hδu, mul_nonneg hδo hZA,
    mul_nonneg hδo hZB, mul_nonneg hδu hZA]

/-- **The physical quotient of the two runs** ([WL] `sec:cauchy-proof`): `W = N^A / Z^A` and
`W' = e^{E^B - E^A} N^B / Z^B` (`thm:stopping-identity`, `eq:constant-swap`), with the numerator
bounds `|N| ≤ e^{B + I} (1 + δ_LF) Z` (`lem:term-bound`, `prop:large-field-weight`) and the
two-run bound `abs_sub_add_norm_sub_le` relative to `Z_A + Z_B`. -/
def toPhysicalQuotient {m : ℕ} {B I Cw Bh CP δ r₀ r η : ℝ}
    (hTA : R.runA.TermBound B I Cw) (hTB : R.runB.TermBound B I Cw)
    (hLA : R.runA.LargeFieldWeight Bh δ) (hLB : R.runB.LargeFieldWeight Bh δ) (hCP : 1 ≤ CP)
    (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) (h₀ : R.runA.TrivialPairBound R.runB r₀)
    (hy : R.toMatching.YoungPairBound m r) (hη : ‖R.constSwap‖ ≤ η) :
    PhysicalQuotient W W' (Real.exp (B + I) * (1 + δ))
      (r₀ + r + δ * (2 * oldComponentFactor B I CP (oldVolume m) +
        oldComponentFactor B I CP (unmatchedVolume K' R.unmatchedScale))) η where
  massA := R.runA.totalMass
  massB := R.runB.totalMass
  numA := R.runA.numerator
  numB := R.runB.numerator
  constSwap := R.constSwap
  massA_pos := hLA.totalMass_pos
  massB_pos := hLB.totalMass_pos
  left_eq := by
    refine R.runA.eq_numerator_div.trans ?_
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  right_eq := by
    refine R.eq_exp_constSwap_mul.trans
      ((congrArg (Complex.exp R.constSwap * ·) R.runB.eq_numerator_div).trans ?_)
    rw [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, div_eq_inv_mul]
  norm_numA_le := R.runA.norm_numerator_le hTA hLA (by linarith)
  norm_numB_le := R.runB.norm_numerator_le hTB hLB (by linarith)
  abs_sub_add_norm_sub_le := R.abs_sub_add_norm_sub_le hTA hTB hLA hLB hCP hBh hCw h₀ hy
  norm_constSwap_le := hη

end TwoRunTerms

/-! ### The depth of the comparison and the cost of discarded terms -/

namespace ComparisonScales

variable (S : ComparisonScales)

/-- `8 H ≤ K` for the length `H = ⌊K^α/8⌋` of Supplement `S-def:close-densities`, since
`α < 1`. -/
theorem eight_mul_intervalLength_le (K : ℕ) : 8 * S.intervalLength K ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · simp [intervalLength, Real.zero_rpow S.α_pos.ne']
  have h₁ : (1 : ℝ) ≤ K := by exact_mod_cast h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith [S.intervalLength_le K, Real.rpow_le_self_of_one_le h₁ S.α_lt_one.le]

/-- **Twice the depth of [WL] `eq:young-old` fits before the stopping step `K - j`** for
`K ≥ 2j`: `2 m ≤ H ≤ K/8`.  With a scale `e` of the unmatched terms of run B with
`2 e ≤ K' + 2`, it gives `m + 1 ≤ K' + 2 - e`, so that the count of the unmatched terms covers
that of the old pairs (`TwoRunTermBounds.toTwoRunBounds`). -/
theorem two_mul_youngDepth_le_sub {j K : ℕ} (hK : 2 * j ≤ K) : 2 * S.youngDepth K ≤ K - j := by
  have := S.eight_mul_intervalLength_le K
  unfold youngDepth
  omega

/-- The depth of [WL] `eq:young-old` fits before the stopping step `K - j` for
`K ≥ 2j` (`two_mul_youngDepth_le_sub`). -/
theorem youngDepth_le_sub {j K : ℕ} (hK : 2 * j ≤ K) : S.youngDepth K ≤ K - j := by
  have := S.two_mul_youngDepth_le_sub hK
  omega

/-- The two exponentials in [WL] `lem:old-component` fit the exponential term of
`eq:cauchy-sequence` for both history cutoffs of `cor:unmatched-old`. Indeed
`p ≥ m + 1 ≥ H/2` allows any decay constant up to `(C_P - 1)/2`. -/
theorem oldComponentFactor_le_mul_cauchyRate {B I CP c ρ p : ℝ} {K : ℕ}
    (hCP : 1 ≤ CP) (hc : c ≤ (CP - 1) / 2) (hρ : 0 ≤ ρ)
    (hp : (S.youngDepth K : ℝ) + 1 ≤ p) :
    oldComponentFactor B I CP p ≤ (1 + Real.exp (B + I)) * S.cauchyRate c ρ K := by
  have hH : S.intervalLength K ≤ 2 * (S.youngDepth K + 1) := by
    unfold youngDepth
    omega
  have hH' : (S.intervalLength K : ℝ) ≤ 2 * p := by
    have : (S.intervalLength K : ℝ) ≤ 2 * ((S.youngDepth K : ℝ) + 1) := by exact_mod_cast hH
    linarith
  have h : c * S.intervalLength K ≤ (CP - 1) * p := by
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (S.intervalLength K)),
      mul_le_mul_of_nonneg_left hH' (sub_nonneg.mpr hCP)]
  have he : Real.exp (-(c * S.intervalLength K)) ≤ S.cauchyRate c ρ K := by
    unfold cauchyRate
    linarith [pow_nonneg hρ K, S.loopNumber_nonneg K,
      Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (S.intervalLength K)) (2 - S.aStar)]
  have hp₀ : 0 ≤ p := (by positivity : (0 : ℝ) ≤ _).trans hp
  rw [oldComponentFactor, add_mul, one_mul]
  exact add_le_add ((Real.exp_le_exp.mpr (by linarith)).trans he)
    (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg h)).trans he)
      (Real.exp_pos _).le)

end ComparisonScales

/-! ### The two-run bounds with the labelled terms -/

/-- **The bounds on two runs with the labelled terms** ([WL] §9–§11, the proof of `thm:cauchy` in
`sec:cauchy-proof`) for a sequence `W` (the renormalised expectations `W_K(𝒞)`), the blocking
factor `L` and the stopping steps `stopStep K` of run A (`K' = K - j_q`): the exponents of
the comparison and the constants `C`, `c`, `ρ` of `eq:cauchy-sequence`; the constants of the
ensemble, `B = B_E(𝒞)` and `I = I_*(𝒞)` of `lem:term-bound`, `C_P ≥ 2` and `δ = δ̄_LF` of
`prop:large-field-weight`, with `e^{B + I} (1 + δ) ≤ C` (`thm:uniform-bound`); and an index from
which the runs at `stopStep K` and `stopStep K + 1` are matched (`TwoRunTerms`) with

* the bounds of `lem:term-bound` and `prop:large-field-weight` in both runs, with these constants
  (the number `δ_LF ≤ δ̄_LF` of a run, which moves with `K`, is replaced by `δ̄_LF`, as the source
  does at the end of the proof of `lem:old-component`);
* the bounds of the all-small-field pair and the other young pairs (`sec:cauchy-proof`)
  by `C a_K (Z_A + Z_B)`, with `a_K` given by `eq:cauchy-sequence` (`ComparisonScales.cauchyRate`)
  and depth `m = scales.youngDepth K = ⌊H/2⌋` of `eq:young-old`;
* the bound `|E^B_const - E^A_const| ≤ C x^W_K` of the constants (Supplement `S-eq:loop-numbers`,
  `S-prop:dressed-loops-two-runs`; `ComparisonScales.loopNumber`);
* the bound `2 e ≤ K' + 2` of the scale `e` of run B at which an unmatched term has a large field
  in its label (`TwoRunTerms.unmatchedScale`, `StoppingTerms.Matching.Covers`).

The former depth `⌊K'/2⌋` made the old terms cheaper by increasing the history volume in
`lem:old-component`, but left more young pairs than `thm:lf-comparison` covers. The former
normalisation by the trivial masses required a stronger estimate than the proof of
`thm:cauchy` gives relative to `Z_A + Z_B`. For `stopStep K = K - j_q`,
`ComparisonScales.two_mul_youngDepth_le_sub` gives `2 scales.youngDepth K ≤ stopStep K` for
`K ≥ 2 j_q`.  Only `toTwoRunBounds` needs this inequality, with the bound `2 e ≤ K' + 2` of the
scale `e` of the unmatched terms of run B (`TwoRunTerms.unmatchedScale`), to cover the unmatched
volume `K' + 2 - e` by the estimate for the old volume `m + 1`
(`ComparisonScales.oldComponentFactor_le_mul_cauchyRate`). [WL] `cor:unmatched-old` uses
the volume `K' + 1` from birth by descent. For labelled terms we can take `e` one more than
the largest depth of run B's operations. The rate `e^{-(C_P - 1)(K' + 1 - e)}` is still
within `e^{-c H}` of `eq:cauchy-sequence`.

The constants are fields, fixed for the sequence as in the source.  They are not yet tied to the
quantities `StoppingQuantities.remainderSum`, `StoppingQuantities.insertionTotal`,
`StoppingQuantities.largeFieldWeight` and the constants `LargeFieldConstants` of the stopping
step: in `ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates` these are existential for
each torus size and
level, and tying them is the next step of the statement (for the constants `C_P`, `C_w`, `B_h`,
the one equation `B.toLargeFieldConstants = S.toLargeFieldConstants`).

For general stopping steps the pair estimates include every matched pair when `K' ≤ m`.
As for `StoppingTerms`, the terms are existential.
With one term per run and odd `L ≥ 3`, the bounds then say only that `|W_K| ≤ C` and
`|W_{K+1} - W_K| ≤ 2 C a_K` for `K` large (see `TwoRunTerms`), as in `TwoRunBounds`. -/
structure TwoRunTermBounds (W : ℕ → ℂ) (L : ℕ) (stopStep : ℕ → ℕ)
    extends LargeFieldConstants where
  /-- The exponents of the comparison. -/
  scales : ComparisonScales
  /-- The constant `C` of `eq:cauchy-sequence`. -/
  const : ℝ
  /-- The constant `c` of the term `e^{-cH}` of `eq:cauchy-sequence`. -/
  decay : ℝ
  /-- The ratio `ρ` of the geometric terms of `eq:cauchy-sequence`. -/
  ratio : ℝ
  /-- The index from which the bounds hold. -/
  start : ℕ
  decay_pos : 0 < decay
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  /-- `B_E(𝒞)` ([WL] `cor:remainder-sum`, `lem:term-bound`). -/
  remainderSum : ℝ
  /-- `I_*(𝒞)` ([WL] `eq:insertion-total`, `lem:term-bound`). -/
  insertionTotal : ℝ
  /-- `δ̄_LF` ([WL] `prop:large-field-weight`). -/
  largeFieldWeight : ℝ
  /-- `e^{B_E + I_*} (1 + δ̄_LF) ≤ C`: the bound of `thm:uniform-bound` is at most `C`. -/
  exp_mul_le_const : Real.exp (remainderSum + insertionTotal) * (1 + largeFieldWeight) ≤ const
  /-- Matched terms with the pair bounds of [WL] `sec:cauchy-proof` at `⌊H/2⌋`,
  relative to the total masses, from the index `start` on. -/
  exists_twoRunTerms : ∀ K, start ≤ K →
    ∃ R : TwoRunTerms (W K) (W (K + 1)) L (stopStep K),
      R.runA.TermBound remainderSum insertionTotal weightConstant ∧
      R.runB.TermBound remainderSum insertionTotal weightConstant ∧
      R.runA.LargeFieldWeight historyCoefficient largeFieldWeight ∧
      R.runB.LargeFieldWeight historyCoefficient largeFieldWeight ∧
      R.runA.TrivialPairBound R.runB (const * scales.cauchyRate decay ratio K) ∧
      R.toMatching.YoungPairBound (scales.youngDepth K) (const * scales.cauchyRate decay ratio K) ∧
      ‖R.constSwap‖ ≤ const * scales.loopNumber K ∧ 2 * R.unmatchedScale ≤ stopStep K + 2

namespace TwoRunTermBounds

variable {W : ℕ → ℂ} {L : ℕ} {stopStep : ℕ → ℕ} (B : TwoRunTermBounds W L stopStep)

/-- The constant `C` is nonnegative, if `δ̄_LF ≥ 0`. -/
theorem const_nonneg (hδ : 0 ≤ B.largeFieldWeight) : 0 ≤ B.const :=
  (by positivity : (0 : ℝ) ≤ _).trans B.exp_mul_le_const

/-- The physical quotients of [WL] `sec:cauchy-proof` from the index where the depth fits.
The constants are `const = 2C + 3δ̄(1 + e^{B+I})` and `decay = min c ((C_P - 1)/2)`.
At this decay rate each of the two old-term sums and the unmatched sum costs at most
`δ̄ (1 + e^{B+I}) a_K` by `lem:old-component`, with `δ̄ = δ̄_LF`.
For the RG stopping steps the caller proves `hk` with `k = 2 j_q` by
`two_mul_youngDepth_le_sub`. -/
def toTwoRunBounds (k : ℕ) (hk : ∀ K, k ≤ K → 2 * B.scales.youngDepth K ≤ stopStep K) :
    TwoRunBounds W where
  scales := B.scales
  const := 2 * B.const + 3 * B.largeFieldWeight * (1 + Real.exp (B.remainderSum + B.insertionTotal))
  decay := min B.decay ((B.historyConstant - 1) / 2)
  ratio := B.ratio
  start := max B.start k
  decay_pos := lt_min B.decay_pos (by linarith [B.two_le_historyConstant])
  ratio_nonneg := B.ratio_nonneg
  ratio_lt_one := B.ratio_lt_one
  physicalQuotient K hK := by
    obtain ⟨R, hTA, hTB, hLA, hLB, h₀, hy, hη, he⟩ :=
      B.exists_twoRunTerms K (le_trans (le_max_left _ _) hK)
    have hδ := hLA.nonneg B.historyCoefficient_nonneg
    have hC := B.const_nonneg hδ
    let c := min B.decay ((B.historyConstant - 1) / 2)
    have hconst : B.const ≤ 2 * B.const +
        3 * B.largeFieldWeight * (1 + Real.exp (B.remainderSum + B.insertionTotal)) :=
      le_add_of_le_of_nonneg (by linarith) (by positivity)
    refine ⟨(R.toPhysicalQuotient hTA hTB hLA hLB B.one_le_historyConstant
      B.historyConstant_le_historyCoefficient B.historyConstant_add_weightConstant_le h₀ hy hη).mono
      (B.exp_mul_le_const.trans hconst) ?_
      (mul_le_mul_of_nonneg_right hconst (B.scales.loopNumber_nonneg K))⟩
    have hrate : B.const * B.scales.cauchyRate B.decay B.ratio K ≤
        B.const * B.scales.cauchyRate c B.ratio K :=
      mul_le_mul_of_nonneg_left (B.scales.cauchyRate_antitone B.ratio K (min_le_left _ _)) hC
    have hcost := fun {p : ℝ} (hp : (B.scales.youngDepth K : ℝ) + 1 ≤ p) ↦
      mul_le_mul_of_nonneg_left
        (B.scales.oldComponentFactor_le_mul_cauchyRate (B := B.remainderSum)
          (I := B.insertionTotal) B.one_le_historyConstant (min_le_right B.decay _)
          B.ratio_nonneg hp) hδ
    have hm := hk K (le_trans (le_max_right _ _) hK)
    have hu := hcost (p := TwoRunTerms.unmatchedVolume (stopStep K) R.unmatchedScale) (by
      rw [TwoRunTerms.unmatchedVolume]
      exact_mod_cast (by omega : B.scales.youngDepth K + 1 ≤ stopStep K + 2 - R.unmatchedScale))
    have ho := hcost le_rfl
    unfold TwoRunTerms.oldVolume
    dsimp only [c] at hrate
    linarith only [hrate, ho, hu]

end TwoRunTermBounds

namespace RGConstruction

variable {N : ℕ} {G : GaugeGroup N} {L : ℕ} (rg : RGConstruction G L) [NeZero L]
  [CompactSpace G.carrier]

/-- **The bounds on two runs with the labelled terms for an RG construction** ([WL] §9–§11): for
an ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops, the renormalised expectations
`W_K(𝒞)` have bounds on two runs with the labelled terms (`TwoRunTermBounds`), at the blocking
factor `L` of the construction and the stopping steps `K' = K - j_q` ([WL] `sec:two-runs`). -/
def HasTwoRunTermBounds (Λstar : ℝ) : Prop :=
  ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
    ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
      rg.constants.qsharp E.repConst gbar ≤ q →
      Nonempty (TwoRunTermBounds (rg.renormExpect mT q gbar E) L
        (fun K ↦ K - rg.stoppingIndex gbar q))

variable {rg} {Λstar : ℝ}

/-- The bounds on two runs with the labelled terms give `HasTwoRunBounds`, hence [WL]
`thm:cauchy` (`HasTwoRunBounds.cutoffComparison`). -/
theorem HasTwoRunTermBounds.hasTwoRunBounds (h : rg.HasTwoRunTermBounds Λstar) :
    rg.HasTwoRunBounds Λstar :=
  fun mT gbar hg hg' q hq E hE hlevel ↦
    (h mT gbar hg hg' q hq E hE hlevel).map fun B ↦
      B.toTwoRunBounds (2 * rg.stoppingIndex gbar q) fun _ hK ↦
        B.scales.two_mul_youngDepth_le_sub hK

end RGConstruction

end WilsonLoop

end CoreLean
