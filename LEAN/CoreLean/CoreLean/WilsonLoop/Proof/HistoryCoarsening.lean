module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.FiberwiseSum
public import CoreLean.WilsonLoop.Proof.PairPresentation

/-!
# Coarsenings of the terms and the bound of the young pairs of the labels

[WL] decides whether a matched pair is young by the histories of its components
(`eq:young-old`, with the births of `eq:history-quantities`), and the labelled terms of a run
sum terms with different histories: a term of the second class keeps the history of its relic,
which the new label erases.  So the terms of a run are grouped finer, by label and history (the
*keys*), and the labelled terms are sums of keyed terms over the fibres of the map from keys to
labels (a `StoppingTerms.Coarsening`).

This file proves the bound of the young pairs of the labels from that of the young pairs of the
keys ([WL] `sec:cauchy-proof`, with the histories read by descent): inside a label-young pair,
the young keys are compared pair by pair (`thm:lf-comparison`), and the old keys of the two runs
are removed by `lem:old-component`, since they have a component of history volume at least `m + 2`
(`cor:unmatched-old`).

## Main definitions

* `StoppingTerms.Coarsening T' T`: the terms of `T` are the sums of the terms of `T'` over the
  fibres of a map of the indices, which sends `ℓ₀` to `ℓ₀`.
* `StoppingTerms.Coarsening.castStep`, `StoppingTerms.Coarsening.smulMeasure`: the same coarsening
  at an equal step, and for the runs divided by a constant.

## Main statements

* `StoppingTerms.Coarsening.hasSum_mass`, `StoppingTerms.Coarsening.totalMass_eq`: the masses of a
  coarsening are the sums of the masses over the fibres, and the total masses are equal.
* `StoppingTerms.Matching.summable_and_tsum_indicator_le_of_coarsening`: the differences of matched
  coarse terms are at most the differences of the matched fine terms over them and the fine terms
  of run B over them which are not matched.
* `StoppingTerms.Coarsening.tsum_indicator_preimage_le`,
  `StoppingTerms.Matching.tsum_indicator_image_add_tsum_indicator_le`,
  `StoppingTerms.Matching.tsum_indicator_preimage_add_tsum_indicator_le`: the fine terms over young
  coarse terms are young pairs or old terms, in both runs.
* `StoppingTerms.ComponentHistory.summable_and_tsum_indicator_old_le_of_numeratorBoundWith`
  applies `lem:old-component` to the old terms of a history using integrated numerator bounds.
* `StoppingTerms.Matching.youngPairBound_of_coarsening_of_numeratorBoundWith` combines this
  estimate with the comparison of the young fine pairs to bound the young coarse pairs.
* `StoppingTerms.Matching.youngPairBound_of_coarsening` recovers the same conclusion from
  the pointwise bound `eq:term-bound`.

## References

* [WL] `eq:history-quantities`, `eq:young-old`, `lem:old-component`, `cor:unmatched-old`,
  `thm:lf-comparison`, `sec:cauchy-proof`; Supplement `S-def:matched-terms`(iii).
-/

@[expose] public section

noncomputable section

open Set

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W₁ W₂ W W' : ℂ} {L₁ L K₁ K' : ℕ}

/-- **A coarsening of terms** ([WL] `sec:identity`: a labelled term is the sum of the terms with
the same label): a map `π` of the indices of `T'` to those of `T` such that the mass and the
numerator of every term `ℓ` of `T` are the sums of those of the terms of `T'` over the fibre of
`ℓ`, and which sends `ℓ₀` to `ℓ₀`.  The regrouping of the terms of a run by a map of the indices
(`TermExpansion.regroup`) is one; the masses are summed in `ℝ≥0∞`, as there. -/
structure Coarsening (T' : StoppingTerms W₁ L₁ K₁) (T : StoppingTerms W L K') where
  /-- The map of the indices. -/
  toFun : T'.expansion.Index → T.expansion.Index
  /-- `ℓ₀` is sent to `ℓ₀`. -/
  map_trivialTerm : toFun T'.trivialTerm = T.trivialTerm
  /-- The mass `Z_ℓ` is the sum of the masses over the fibre of `ℓ`. -/
  mass_eq : ∀ ℓ, T.expansion.mass ℓ = ∑' κ : toFun ⁻¹' {ℓ}, T'.expansion.mass κ
  /-- The numerator `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` is the sum of the numerators over the fibre of `ℓ`. -/
  hasSum_termNumerator :
    ∀ ℓ, HasSum (fun κ : toFun ⁻¹' {ℓ} ↦ T'.termNumerator κ) (T.termNumerator ℓ)

namespace Coarsening

variable {T' : StoppingTerms W₁ L₁ K₁} {T : StoppingTerms W L K'} (π : T'.Coarsening T)

/-- The mass of a term is the sum of the masses over its fibre. -/
theorem hasSum_mass (ℓ : T.expansion.Index) :
    HasSum (fun κ : π.toFun ⁻¹' {ℓ} ↦ T'.mass κ) (T.mass ℓ) := by
  have h := π.mass_eq ℓ ▸ T.expansion.mass_ne_top T.totalMass_ne_top ℓ
  rw [mass, π.mass_eq ℓ, ENNReal.tsum_toReal_eq fun κ : π.toFun ⁻¹' {ℓ} ↦
    T'.expansion.mass_ne_top T'.totalMass_ne_top κ]
  exact ENNReal.hasSum_toReal h

theorem tsum_mass (ℓ : T.expansion.Index) : ∑' κ : π.toFun ⁻¹' {ℓ}, T'.mass κ = T.mass ℓ :=
  (π.hasSum_mass ℓ).tsum_eq

theorem tsum_termNumerator (ℓ : T.expansion.Index) :
    ∑' κ : π.toFun ⁻¹' {ℓ}, T'.termNumerator κ = T.termNumerator ℓ :=
  (π.hasSum_termNumerator ℓ).tsum_eq

/-- The same coarsening at an equal step (`StoppingTerms.castStep`). -/
def castStep {W₁ W : ℂ} {L₁ L K' K'' : ℕ} {T' : StoppingTerms W₁ L₁ K'} {T : StoppingTerms W L K'}
    (π : T'.Coarsening T) (h : K' = K'') : (T'.castStep h).Coarsening (T.castStep h) := by
  subst h
  exact π

@[simp]
theorem castStep_rfl {T' : StoppingTerms W₁ L₁ K'} {T : StoppingTerms W L K'}
    (π : T'.Coarsening T) : π.castStep rfl = π :=
  rfl

/-- Reindexing the stopping step of [WL] `thm:stopping-identity` preserves the
singleton fibre over the all-small-field term. -/
theorem castStep_preimage_trivialTerm {W : ℂ} {L k : ℕ} {A : StoppingTerms W L k}
    {V : ℂ} {L' n : ℕ} {U : StoppingTerms V L' k} (π : U.Coarsening A) (h : k = n)
    (hπ : π.toFun ⁻¹' {A.trivialTerm} = {U.trivialTerm}) :
    (π.castStep h).toFun ⁻¹' {(A.castStep h).trivialTerm} = {(U.castStep h).trivialTerm} := by
  subst n
  exact hπ

/-- **The coarsening of the runs divided by one constant `c`**: the masses and the numerators of
the fine and the coarse terms are multiplied by `c`. -/
def smulMeasure (c : ℝ≥0) (hc : c ≠ 0) : (T'.smulMeasure c hc).Coarsening (T.smulMeasure c hc) where
  toFun := π.toFun
  map_trivialTerm := π.map_trivialTerm
  mass_eq ℓ := by
    simp only [TermExpansion.mass_smulMeasure, π.mass_eq ℓ, ENNReal.tsum_mul_left]
  hasSum_termNumerator ℓ := by
    simpa only [termNumerator_smulMeasure] using (π.hasSum_termNumerator ℓ).mul_left ((c : ℝ) : ℂ)

@[simp]
theorem smulMeasure_toFun (c : ℝ≥0) (hc : c ≠ 0) : (π.smulMeasure c hc).toFun = π.toFun :=
  rfl

include π in
/-- **The total masses of a coarsening are equal**: `Z = ∑_ℓ ∑_{π κ = ℓ} Z_κ`. -/
theorem totalMass_eq : T.totalMass = T'.totalMass :=
  T.hasSum_mass.unique (by simpa only [π.tsum_mass] using T'.hasSum_mass.tsum_fiberwise π.toFun)

/-- A term over a term other than `ℓ₀` is not `ℓ₀`. -/
theorem ne_trivialTerm {κ : T'.expansion.Index} (h : π.toFun κ ≠ T.trivialTerm) :
    κ ≠ T'.trivialTerm :=
  fun hκ ↦ h (hκ ▸ π.map_trivialTerm)

/-- **The fine terms over coarse terms other than `ℓ₀` are young or old**: for `0 ≤ f ≤ g` with
`g` summable, the sum of `f` over the fibres of `S ∌ ℓ₀` is at most its sum over the young fine
terms of a history and the sum of `g` over the old ones (`κ ≠ ℓ₀` not young). -/
theorem tsum_indicator_preimage_le (H : T'.ComponentHistory) (m : ℕ)
    {S : Set T.expansion.Index} (hS : T.trivialTerm ∉ S) {f g : T'.expansion.Index → ℝ}
    (hf₀ : 0 ≤ f) (hfg : f ≤ g) (hg : Summable g) :
    ∑' κ, (π.toFun ⁻¹' S).indicator f κ ≤ ∑' κ, (H.youngSet m).indicator f κ +
      ∑' κ, ({T'.trivialTerm}ᶜ \ H.youngSet m).indicator g κ := by
  have hf : Summable f := hg.of_nonneg_of_le hf₀ hfg
  rw [← (hf.indicator _).tsum_add (hg.indicator _)]
  refine (hf.indicator _).tsum_le_tsum (fun κ ↦ ?_) ((hf.indicator _).add (hg.indicator _))
  by_cases hκ : κ ∈ π.toFun ⁻¹' S
  · have h₀ : κ ≠ T'.trivialTerm :=
      π.ne_trivialTerm fun h ↦ hS (h ▸ mem_preimage.1 hκ)
    rw [indicator_of_mem hκ]
    by_cases hy : κ ∈ H.youngSet m
    · have hO : κ ∉ ({T'.trivialTerm}ᶜ \ H.youngSet m : Set _) := fun h ↦ h.2 hy
      rw [indicator_of_mem hy, indicator_of_notMem hO, add_zero]
    · have hO : κ ∈ ({T'.trivialTerm}ᶜ \ H.youngSet m : Set _) := ⟨h₀, hy⟩
      rw [indicator_of_notMem hy, indicator_of_mem hO, zero_add]
      exact hfg κ
  · rw [indicator_of_notMem hκ]
    exact add_nonneg (indicator_nonneg (fun κ _ ↦ hf₀ κ) _)
      (indicator_nonneg (fun κ _ ↦ (hf₀ κ).trans (hfg κ)) _)

end Coarsening

namespace ComponentHistory

variable {T : StoppingTerms W L K'} (H : T.ComponentHistory)

/-- **The old terms of a history have a component of volume at least `m + 1`** ([WL]
`cor:unmatched-old`), the volume `oldVolume m` of `lem:old-component` in `sec:cauchy-proof`. -/
theorem exists_oldVolume_le_volume {m : ℕ} {κ : T.expansion.Index}
    (hκ : κ ∈ ({T.trivialTerm}ᶜ \ H.youngSet m : Set T.expansion.Index)) :
    ∃ X, TwoRunTerms.oldVolume m ≤ (H.volume κ X : ℝ) :=
  (H.exists_add_two_le_volume_of_notMem_youngSet hκ.2 hκ.1).imp fun X hX ↦ by
    rw [TwoRunTerms.oldVolume]
    exact_mod_cast (by omega : m + 1 ≤ H.volume κ X)

/-- **Old terms with integrated numerator bounds** ([WL] `lem:old-component`, `eq:young-old`).
The masses plus absolute numerators are summable over old keys, with sum at most
`(e^{-C_P(m+1)} + e^{Bₑ} e^{-(C_P-1)(m+1)}) δ Z_{ℓ₀}` for `1 ≤ C_P ≤ B_h` and
`C_P + C_w ≤ B_h + 1`. The integrated form of `eq:term-bound` and the history weight
bound of `prop:large-field-weight` are assumed here. -/
theorem summable_and_tsum_indicator_old_le_of_numeratorBoundWith {Bₑ Cw Bh CP δ : ℝ}
    (hT : T.NumeratorBoundWith H.volume Bₑ Cw) (hL : T.LargeFieldWeightWith H.volume Bh δ)
    (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) (m : ℕ) :
    Summable (({T.trivialTerm}ᶜ \ H.youngSet m).indicator fun κ ↦
      ‖T.mass κ‖ + ‖T.termNumerator κ‖) ∧
    ∑' κ, ({T.trivialTerm}ᶜ \ H.youngSet m).indicator (fun κ ↦
      ‖T.mass κ‖ + ‖T.termNumerator κ‖) κ ≤
      oldComponentFactor Bₑ 0 CP (TwoRunTerms.oldVolume m) * δ * T.mass T.trivialTerm :=
  hT.summable_and_tsum_indicator_norm_le hL hCP hBh hCw (fun h ↦ h.1 (mem_singleton _))
    fun _ ↦ H.exists_oldVolume_le_volume

/-- **Old terms with pointwise loop bounds** ([WL] `lem:old-component`). The masses plus
absolute numerators are summable over old keys, with sum at most
`(e^{-C_P(m+1)} + e^{Bₑ+I} e^{-(C_P-1)(m+1)}) δ Z_{ℓ₀}` for `1 ≤ C_P ≤ B_h` and
`C_P + C_w ≤ B_h + 1`. We assume `eq:term-bound` and `prop:large-field-weight` with
the history volumes. -/
theorem summable_and_tsum_indicator_old_le {Bₑ I Cw Bh CP δ : ℝ}
    (hT : T.DressedLoopBoundWith H.volume (Bₑ + I) Cw) (hL : T.LargeFieldWeightWith H.volume Bh δ)
    (hCP : 1 ≤ CP) (hBh : CP ≤ Bh) (hCw : CP + Cw ≤ Bh + 1) (m : ℕ) :
    Summable (({T.trivialTerm}ᶜ \ H.youngSet m).indicator fun κ ↦
      ‖T.mass κ‖ + ‖T.termNumerator κ‖) ∧
    ∑' κ, ({T.trivialTerm}ᶜ \ H.youngSet m).indicator (fun κ ↦
      ‖T.mass κ‖ + ‖T.termNumerator κ‖) κ ≤
      oldComponentFactor Bₑ I CP (TwoRunTerms.oldVolume m) * δ * T.mass T.trivialTerm := by
  simpa only [oldComponentFactor_add_zero] using
    H.summable_and_tsum_indicator_old_le_of_numeratorBoundWith hT.numeratorBoundWith hL
      hCP hBh hCw m

@[deprecated (since := "2027-01-01")]
alias summable_and_tsum_indicator_old_le_of_numerators :=
  summable_and_tsum_indicator_old_le_of_numeratorBoundWith

end ComponentHistory

namespace Matching

variable {A' : StoppingTerms W₁ L₁ K₁} {B' : StoppingTerms W₂ L₁ (K₁ + 1)}
  {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)}

/-- **The differences of matched coarse terms by those of the fine terms** (the decomposition of
[WL] `sec:cauchy-proof` inside a pair of labels): for coarsenings `π_A`, `π_B` and matchings `M`,
`M'` with `π_B ∘ M' = M ∘ π_A`, and absolutely summable numerators of the fine terms, the
differences of the masses and the numerators of the coarse pairs `(ℓ, M ℓ)`, `ℓ ∈ S`, summed, are at
most those of the fine pairs `(κ, M' κ)` over `S` and the norms of the fine terms of run B over
`M S` which are not matched. -/
theorem summable_and_tsum_indicator_le_of_coarsening (πA : A'.Coarsening A)
    (πB : B'.Coarsening B) (M : A.Matching B) (M' : A'.Matching B')
    (hcomm : ∀ κ, πB.toFun (M' κ) = M (πA.toFun κ))
    (hA : Summable fun κ ↦ ‖A'.termNumerator κ‖) (hB : Summable fun κ ↦ ‖B'.termNumerator κ‖)
    (S : Set A.expansion.Index) :
    Summable (S.indicator fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ∧
    ∑' ℓ, S.indicator (fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ℓ ≤
      ∑' κ, (πA.toFun ⁻¹' S).indicator (fun κ ↦
        |B'.mass (M' κ) - A'.mass κ| + ‖B'.termNumerator (M' κ) - A'.termNumerator κ‖) κ +
      ∑' κ', (πB.toFun ⁻¹' (M '' S) \ range M').indicator (fun κ' ↦
        ‖B'.mass κ'‖ + ‖B'.termNumerator κ'‖) κ' := by
  -- the two bounds of `summable_and_tsum_indicator_norm_tsum_fiber_sub_le`
  obtain ⟨hsZ, hZ⟩ := summable_and_tsum_indicator_norm_tsum_fiber_sub_le hcomm M'.injective
    M.injective summable_norm_mass summable_norm_mass S
  obtain ⟨hsN, hN⟩ := summable_and_tsum_indicator_norm_tsum_fiber_sub_le hcomm M'.injective
    M.injective hB hA S
  simp only [πA.tsum_mass, πB.tsum_mass] at hsZ hZ
  simp only [πA.tsum_termNumerator, πB.tsum_termNumerator] at hsN hN
  -- the sums over a set of a sum of two families
  have hadd : ∀ {ι : Type} (s : Set ι) {u v : ι → ℝ}, Summable (s.indicator u) →
      Summable (s.indicator v) → Summable (s.indicator fun i ↦ u i + v i) ∧
        ∑' i, s.indicator (fun i ↦ u i + v i) i = ∑' i, s.indicator u i + ∑' i, s.indicator v i :=
    fun s u v hu hv ↦ by
      rw [indicator_add s u v]
      exact ⟨hu.add hv, hu.tsum_add hv⟩
  have hdZ : Summable fun κ ↦ ‖B'.mass (M' κ) - A'.mass κ‖ :=
    ((summable_norm_mass.comp_injective M'.injective).add summable_norm_mass).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
  have hdN : Summable fun κ ↦ ‖B'.termNumerator (M' κ) - A'.termNumerator κ‖ :=
    ((hB.comp_injective M'.injective).add hA).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ norm_sub_le _ _
  simp only [← Real.norm_eq_abs]
  obtain ⟨hs, he⟩ := hadd S hsZ hsN
  obtain ⟨-, eu⟩ := hadd (πA.toFun ⁻¹' S) (hdZ.indicator _) (hdN.indicator _)
  obtain ⟨-, ev⟩ := hadd (πB.toFun ⁻¹' (M '' S) \ range M') (summable_norm_mass.indicator _)
    (hB.indicator _)
  refine ⟨hs, ?_⟩
  rw [he, eu, ev]
  linarith

/-- **The old fine terms of run B over young coarse terms** (`cor:unmatched-old`): the images of
the old fine terms of run A and the fine terms of run B over `M (youngSet m)` which are not matched
are disjoint sets of old fine terms of run B, if every young fine term of run B over the range of
`M` is matched; so the sums of a nonnegative summable `f` over them are at most its sum over the
old fine terms of run B. -/
theorem tsum_indicator_image_add_tsum_indicator_le (πB : B'.Coarsening B) (M : A.Matching B)
    {M' : A'.Matching B'} {HA : A'.ComponentHistory} {HB : B'.ComponentHistory}
    (hM' : M'.PreservesHistory HA HB) (hC : A'.cubeSystem.IsShift B'.cubeSystem) {m : ℕ}
    (honto : ∀ κ' ∈ HB.youngSet m, πB.toFun κ' ∈ range M → κ' ∈ range M')
    {f : B'.expansion.Index → ℝ} (hf₀ : 0 ≤ f) (hf : Summable f) :
    ∑' κ', (M' '' ({A'.trivialTerm}ᶜ \ HA.youngSet m)).indicator f κ' +
        ∑' κ', (πB.toFun ⁻¹' (M '' A.youngSet m) \ range M').indicator f κ' ≤
      ∑' κ', ({B'.trivialTerm}ᶜ \ HB.youngSet m).indicator f κ' := by
  rw [← (hf.indicator _).tsum_add (hf.indicator _)]
  refine ((hf.indicator _).add (hf.indicator _)).tsum_le_tsum (fun κ' ↦ ?_) (hf.indicator _)
  by_cases hR : κ' ∈ πB.toFun ⁻¹' (M '' A.youngSet m) \ range M'
  · have hOB : κ' ∈ ({B'.trivialTerm}ᶜ \ HB.youngSet m : Set _) := by
      obtain ⟨⟨ℓ, hℓ, hℓκ⟩, hκ'⟩ := hR
      refine ⟨fun h₀ ↦ hℓ.2 (M.injective ?_), fun hy ↦ hκ' (honto κ' hy ⟨ℓ, hℓκ⟩)⟩
      rw [hℓκ, mem_singleton_iff.1 h₀, πB.map_trivialTerm, M.map_trivialTerm]
    have hO : κ' ∉ M' '' ({A'.trivialTerm}ᶜ \ HA.youngSet m) :=
      fun ⟨κ, _, hκ⟩ ↦ hR.2 ⟨κ, hκ⟩
    rw [indicator_of_notMem hO, indicator_of_mem hR, indicator_of_mem hOB, zero_add]
  · rw [indicator_of_notMem hR, add_zero]
    by_cases hO : κ' ∈ M' '' ({A'.trivialTerm}ᶜ \ HA.youngSet m)
    · obtain ⟨κ, ⟨h₀, hy⟩, rfl⟩ := id hO
      have hOB : M' κ ∈ ({B'.trivialTerm}ᶜ \ HB.youngSet m : Set _) :=
        ⟨fun h ↦ h₀ (M'.injective ((mem_singleton_iff.1 h).trans M'.map_trivialTerm.symm)),
          fun h ↦ hy ((hM'.apply_mem_youngSet_iff hC).1 h)⟩
      rw [indicator_of_mem hO, indicator_of_mem hOB]
    · rw [indicator_of_notMem hO]
      exact indicator_nonneg (fun κ' _ ↦ hf₀ κ') _

/-- **The fine terms over young coarse pairs** (the decomposition of [WL] `sec:cauchy-proof`
inside the young pairs): for `0 ≤ d ≤ f + g ∘ M'` with `f`, `g` summable and `g ≥ 0`, the sum of
`d` over the fine terms of run A over young coarse terms and the sum of `g` over the fine terms of
run B over their matches which are not matched are at most the sum of `d` over the young fine
terms, of `f` over the old fine terms of run A and of `g` over the old fine terms of run B. -/
theorem tsum_indicator_preimage_add_tsum_indicator_le (πA : A'.Coarsening A)
    (πB : B'.Coarsening B) (M : A.Matching B) {M' : A'.Matching B'} {HA : A'.ComponentHistory}
    {HB : B'.ComponentHistory} (hM' : M'.PreservesHistory HA HB)
    (hC : A'.cubeSystem.IsShift B'.cubeSystem) {m : ℕ}
    (honto : ∀ κ' ∈ HB.youngSet m, πB.toFun κ' ∈ range M → κ' ∈ range M')
    {d f : A'.expansion.Index → ℝ} {g : B'.expansion.Index → ℝ} (hd₀ : 0 ≤ d)
    (hd : ∀ κ, d κ ≤ f κ + g (M' κ)) (hf : Summable f) (hg₀ : 0 ≤ g) (hg : Summable g) :
    ∑' κ, (πA.toFun ⁻¹' A.youngSet m).indicator d κ +
        ∑' κ', (πB.toFun ⁻¹' (M '' A.youngSet m) \ range M').indicator g κ' ≤
      ∑' κ, (HA.youngSet m).indicator d κ +
        ∑' κ, ({A'.trivialTerm}ᶜ \ HA.youngSet m).indicator f κ +
        ∑' κ', ({B'.trivialTerm}ᶜ \ HB.youngSet m).indicator g κ' := by
  set OA : Set A'.expansion.Index := {A'.trivialTerm}ᶜ \ HA.youngSet m
  have hgM : Summable fun κ ↦ g (M' κ) := hg.comp_injective M'.injective
  have h₁ := πA.tsum_indicator_preimage_le HA m
    (fun h : A.trivialTerm ∈ A.youngSet m ↦ h.2 (mem_singleton _)) hd₀ hd (hf.add hgM)
  rw [indicator_add OA f fun κ ↦ g (M' κ),
    (hf.indicator OA).tsum_add (hgM.indicator OA)] at h₁
  have h₂ := tsum_indicator_image_add_tsum_indicator_le πB M hM' hC honto hg₀ hg
  have himage : ∑' κ, OA.indicator (fun κ ↦ g (M' κ)) κ = ∑' κ', (M' '' OA).indicator g κ' := by
    rw [← M'.injective.tsum_eq (f := (M' '' OA).indicator g)
      (support_indicator_subset.trans (image_subset_range _ _))]
    refine tsum_congr fun κ ↦ ?_
    rw [indicator_image M'.injective]
    rfl
  linarith

/-- **The bound of the young pairs of coarse terms** ([WL] `sec:cauchy-proof`). Assume
the fine matching preserves histories, commutes with the two coarsenings and reaches every
young key of run B over the range of the coarse matching. Assume also the estimates of the
young fine pairs (expected from `thm:lf-comparison` and Supplement
`prop:dressed-loops-two-runs`), the large-field weights of `prop:large-field-weight` and
the integrated form of `eq:term-bound` for the fine terms.

A pair young by its labels can contain old keys, since histories continue through relics
of the second class (`eq:history-quantities`, Supplement `def:matched-terms`). We compare
only the young fine pairs and charge the remaining terms of each run to `lem:old-component`
at volume `m + 1`. For `1 ≤ C_P ≤ B_h`, `C_P + C_w ≤ B_h + 1` and `δ = max δA δB`,
the sum of mass and numerator differences in absolute value is at most `r (Z_A + Z_B)`,
where `r = θ (1 + 2δ) + δ (e^{-C_P(m+1)} + e^{Bₑ} e^{-(C_P-1)(m+1)})`. -/
theorem youngPairBound_of_coarsening_of_numeratorBoundWith (πA : A'.Coarsening A)
    (πB : B'.Coarsening B)
    (M : A.Matching B) {M' : A'.Matching B'} {HA : A'.ComponentHistory}
    {HB : B'.ComponentHistory} (hM' : M'.PreservesHistory HA HB)
    (hC : A'.cubeSystem.IsShift B'.cubeSystem) (hcomm : ∀ κ, πB.toFun (M' κ) = M (πA.toFun κ))
    {m : ℕ} (honto : ∀ κ' ∈ HB.youngSet m, πB.toFun κ' ∈ range M → κ' ∈ range M')
    {Bₑ Cw Bh CP δA δB b θ : ℝ} (hTA : A'.NumeratorBoundWith HA.volume Bₑ Cw)
    (hTB : B'.NumeratorBoundWith HB.volume Bₑ Cw)
    (hLA : A'.LargeFieldWeightWith HA.volume Bh δA)
    (hLB : B'.LargeFieldWeightWith HB.volume Bh δB) (hCP : 1 ≤ CP) (hBh : CP ≤ Bh)
    (hCw : CP + Cw ≤ Bh + 1) (h : M'.YoungPairEstimateWith HA b m θ) (hb : 0 ≤ b)
    (hbh : b ≤ Bh) (hθ : 0 ≤ θ) :
    M.YoungPairBound m (θ * (1 + 2 * max δA δB) +
      max δA δB * oldComponentFactor Bₑ 0 CP (TwoRunTerms.oldVolume m)) := by
  classical
  have hCw' : Cw ≤ Bh := by linarith
  have hsNA := hTA.summable_norm_termNumerator hLA hCw'
  have hsNB := hTB.summable_norm_termNumerator hLB hCw'
  set F := oldComponentFactor Bₑ 0 CP (TwoRunTerms.oldVolume m)
  set dK : A'.expansion.Index → ℝ := fun κ ↦
    |B'.mass (M' κ) - A'.mass κ| + ‖B'.termNumerator (M' κ) - A'.termNumerator κ‖
  set nA : A'.expansion.Index → ℝ := fun κ ↦ ‖A'.mass κ‖ + ‖A'.termNumerator κ‖
  set nB : B'.expansion.Index → ℝ := fun κ' ↦ ‖B'.mass κ'‖ + ‖B'.termNumerator κ'‖
  have hdK : ∀ κ, dK κ ≤ nA κ + nB (M' κ) := fun κ ↦ by
    have h₁ := norm_sub_le (B'.mass (M' κ)) (A'.mass κ)
    have h₂ := norm_sub_le (B'.termNumerator (M' κ)) (A'.termNumerator κ)
    simp only [dK, nA, nB, ← Real.norm_eq_abs]
    linarith
  -- the decomposition along the coarsenings
  have hdec := (summable_and_tsum_indicator_le_of_coarsening πA πB M M' hcomm hsNA hsNB
    (A.youngSet m)).2
  -- the fine terms over young coarse terms: young pairs, and old terms of the two runs
  have hsplit := tsum_indicator_preimage_add_tsum_indicator_le πA πB M hM' hC honto
    (fun κ ↦ by positivity) hdK (summable_norm_mass.add hsNA) (fun _ ↦ by positivity)
    (summable_norm_mass.add hsNB)
  simp only [dK, nA, nB] at hsplit
  -- the young fine pairs by their estimates, the old fine terms by `lem:old-component`
  have hY := h.youngPairBoundWith hM' hC hLA hLB hb hbh hθ
  have hOA := (HA.summable_and_tsum_indicator_old_le_of_numeratorBoundWith hTA hLA hCP hBh hCw m).2
  have hOB := (HB.summable_and_tsum_indicator_old_le_of_numeratorBoundWith hTB hLB hCP hBh hCw m).2
  -- the masses of the trivial terms
  have hF : 0 ≤ F := oldComponentFactor_nonneg Bₑ 0 CP (TwoRunTerms.oldVolume m)
  have hδA := hLA.nonneg (zero_le_one.trans (hCP.trans hBh))
  have hmax : 0 ≤ F * max δA δB := mul_nonneg hF (hδA.trans (le_max_left _ _))
  have k₁ : F * δA * A'.mass A'.trivialTerm ≤ F * max δA δB * A.totalMass :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hF)
      (πA.totalMass_eq ▸ mass_le_totalMass _) (mass_nonneg _) hmax
  have k₂ : F * δB * B'.mass B'.trivialTerm ≤ F * max δA δB * B.totalMass :=
    mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) hF)
      (πB.totalMass_eq ▸ mass_le_totalMass _) (mass_nonneg _) hmax
  rw [YoungPairBoundWith, ← πA.totalMass_eq, ← πB.totalMass_eq] at hY
  unfold YoungPairBound
  linarith only [hdec, hsplit, hY, hOA, hOB, k₁, k₂]

/-- **Young coarse pairs with pointwise loop bounds** ([WL] `sec:cauchy-proof`).
Assume the matching, young fine pair estimates and history weights of
`youngPairBound_of_coarsening_of_numeratorBoundWith`, and `eq:term-bound` with exponent
`Bₑ + I` for both runs. For `1 ≤ C_P ≤ B_h`, `C_P + C_w ≤ B_h + 1` and `δ = max δA δB`,
the sum of absolute mass and numerator differences is at most `r (Z_A + Z_B)`, where
`r = θ (1 + 2δ) + δ (e^{-C_P(m+1)} + e^{Bₑ+I} e^{-(C_P-1)(m+1)})`. -/
theorem youngPairBound_of_coarsening (πA : A'.Coarsening A) (πB : B'.Coarsening B)
    (M : A.Matching B) {M' : A'.Matching B'} {HA : A'.ComponentHistory}
    {HB : B'.ComponentHistory} (hM' : M'.PreservesHistory HA HB)
    (hC : A'.cubeSystem.IsShift B'.cubeSystem) (hcomm : ∀ κ, πB.toFun (M' κ) = M (πA.toFun κ))
    {m : ℕ} (honto : ∀ κ' ∈ HB.youngSet m, πB.toFun κ' ∈ range M → κ' ∈ range M')
    {Bₑ I Cw Bh CP δA δB b θ : ℝ} (hTA : A'.DressedLoopBoundWith HA.volume (Bₑ + I) Cw)
    (hTB : B'.DressedLoopBoundWith HB.volume (Bₑ + I) Cw)
    (hLA : A'.LargeFieldWeightWith HA.volume Bh δA)
    (hLB : B'.LargeFieldWeightWith HB.volume Bh δB) (hCP : 1 ≤ CP) (hBh : CP ≤ Bh)
    (hCw : CP + Cw ≤ Bh + 1) (h : M'.YoungPairEstimateWith HA b m θ) (hb : 0 ≤ b)
    (hbh : b ≤ Bh) (hθ : 0 ≤ θ) :
    M.YoungPairBound m (θ * (1 + 2 * max δA δB) +
      max δA δB * oldComponentFactor Bₑ I CP (TwoRunTerms.oldVolume m)) := by
  simpa only [oldComponentFactor_add_zero] using
    youngPairBound_of_coarsening_of_numeratorBoundWith πA πB M hM' hC hcomm honto
      hTA.numeratorBoundWith hTB.numeratorBoundWith hLA hLB hCP hBh hCw h hb hbh hθ

@[deprecated (since := "2027-01-01")]
alias youngPairBound_of_coarsening_of_numerators :=
  youngPairBound_of_coarsening_of_numeratorBoundWith

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
