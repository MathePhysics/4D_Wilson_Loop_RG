module

public import CoreLean.WilsonLoop.Proof.MatchedHistoryWeight
public import CoreLean.WilsonLoop.Proof.StoppingTermsScale
public import CoreLean.WilsonLoop.Core.StepLift

/-!
# The histories of the components of the terms at the stopping step

[WL] `eq:history-quantities` gives every component `X` of the region of large fields of a term at
the stopping step a *history volume* `P(X)`, the volume of its history: through the mergers, and
through every component of the second class (a relic continues the history of the component it
replaces); and [WL] (the definition of the birth scale before `eq:young-old`) gives it a *birth*
`b(X)`, the least order at which its history has large fields.  Here the birth is an order within
the run, `b(X) ≥ 1`: the order `k` of run A is the shared scale `k`, the order `k + 1` of run
B is the shared scale `k`, so the order `1` of run B is its extra step, the shared scale `0`,
which can have large fields ([WL] `eq:coupling-difference` and the paragraph before it, Supplement
`S-def:matched-terms`(iii)).  The young pairs of `eq:young-old` are those whose components are born
at the orders `≥ K' - m`, and the weights of `lem:term-bound`, `prop:large-field-weight` and
`lem:old-component` are read from the volumes.

The label of a term shows only a part of this history: a treatment of the second class changes the
label in the components it treats and erases the large fields of the treated region below its order
(the proof of [WL] `lem:matched-decomposition`), so that the birth read from the label
(`Label.birthScale`) is at least that of [WL] and the volume read from the label
(`Label.historyVolume`) at most that of [WL].  This file takes the histories of the components as
data with these two comparisons and the count of `cor:unmatched-old`
(`StoppingTerms.ComponentHistory`), of which the history read from the labels is one instance
(`StoppingTerms.labelHistory`).

## Main definitions

* `StoppingTerms.ComponentHistory T`: births `b(X) ≥ 1` (orders within the run) and history
  volumes `P(X)` of the components of the terms, with `b(X)` at most the birth read from the
  label, `P(X)` at least the volume read from the label, and `K' + 1 - b(X) ≤ P(X)`
  (`cor:unmatched-old`).
* `StoppingTerms.labelHistory T`: the history read from the labels.
* `StoppingTerms.ComponentHistory.youngSet`, `ComponentHistory.historyWeight`: the nontrivial young
  terms at the depth `m` ([WL] `eq:young-old`) and the history factors `∏_X e^{b P(X)}`.
* `StoppingTerms.ComponentHistory.totalVolume`: the history volume `P = ∑_X P(X)` of a term.
* `StoppingTerms.Matching.componentEquiv`: the components of matched terms correspond by the
  preimage under the blocking.
* `StoppingTerms.Matching.PreservesHistory M HA HB`: the matching keeps the histories: the lift of a
  component is born one order later, at the same shared scale, with the same volume (Supplement
  `S-def:matched-terms`(iii)).
* `StoppingTerms.Matching.YoungPairBoundWith`: the bound of the young pairs of a history.

## Main statements

* `StoppingTerms.ComponentHistory.youngSet_labelHistory`,
  `StoppingTerms.ComponentHistory.historyWeight_labelHistory`: the label's history gives the young
  set and the history factors of `Proof/TwoRunTerms.lean` and `Proof/HistoryWeight.lean`;
  `ComponentHistory.youngSet_subset`: young terms are young by their labels.
* `StoppingTerms.ComponentHistory.historyWeight_eq_exp`: `∏_X e^{b P(X)} = e^{b P}`, with the cases
  of the labels `StoppingTerms.historyWeight_eq_exp` and
  `StoppingTerms.historyWeight_eq_exp_historyVolume_univ`.
* `StoppingTerms.ComponentHistory.exists_add_two_le_volume_of_notMem_youngSet`: a nontrivial term
  which is not young at the depth `m` has a component of volume at least `m + 2`
  ([WL] `cor:unmatched-old`).
* `ComponentHistory.summable_and_tsum_youngSet_historyWeight_mul_mass_le` restricts the
  weighted mass bound of [WL] `prop:large-field-weight` to the nontrivial young terms.
* `StoppingTerms.Matching.PreservesHistory.apply_mem_youngSet_iff`,
  `StoppingTerms.Matching.PreservesHistory.historyWeight_apply`: matched terms are young together
  and have the same history factor; `StoppingTerms.Matching.labelHistory_preservesHistory`: if the
  cube system of run B is a shift of that of run A, every matching keeps the histories read from
  the labels.

## References

* [WL] `eq:history-quantities`, `eq:young-old`, `lem:matched-decomposition`, `cor:unmatched-old`,
  `sec:cauchy-proof`; Supplement `S-def:matched-terms`(iii), `S-lem:matched-terms`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

/-! ### The components of labels which agree at the shared scales -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- **The components of `Z_{n+1}` of run B are the lifts of the components of `Z_n` of run A**,
at every order `n` when run B has no large field at its extra step (`Z^B_1 = ∅`; for `n ≥ 1` this
is `AgreeShifted.largeComponents_eq_map`). -/
theorem AgreeShifted.largeComponents_eq_map_of_Z_one (hC : C.IsShift C')
    (h : ℓ.AgreeShifted ℓ') (hZ : ℓ'.Z 1 = ∅) :
    ℓ'.largeComponents =
      ℓ.largeComponents.map (hC.isLift_pi ℓ.ord_le ℓ'.ord_le).cubeEquiv.finsetCongr.toEmbedding
    := by
  rw [largeComponents, largeComponents, h.largeCubes_succ_of_Z_one hC hZ ℓ.ord_le ℓ'.ord_le,
    Cubes.touchComponents_map_castEquiv]

end Label

namespace StoppingTerms

variable {W W' : ℂ} {L K' : ℕ}

/-- The fine sites of a component are nonempty. -/
theorem Component.sites_nonempty {T : StoppingTerms W L K'} {ℓ : T.expansion.Index}
    (X : T.Component ℓ) : X.sites.Nonempty :=
  CubeGrid.unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents X.2)

/-! ### Component histories -/

/-- **The histories of the components of the terms** ([WL] `eq:history-quantities`, Supplement
`S-def:matched-terms`(iii)): for every component `X` of every term, a birth `b(X) ≥ 1`, an order
within the run, and a history volume `P(X)`.  [WL] reads them from the history of `X` by descent
(the birth scale before `eq:young-old`): the least order with large fields in its history, the
minimum at a merger, continued through the relics of the second class.  The data asks what the
proofs use: the history contains the one shown by the label (born no later, of no smaller volume,
`Label.birthScale`, `Label.historyVolume`), and it meets the regions of large fields at every order
from its birth to the step `K'`, each contributing at least `1` to the volume (`cor:unmatched-old`,
`Label.sub_le_historyVolume_of_birthScale_le`). -/
structure ComponentHistory (T : StoppingTerms W L K') where
  /-- The birth `b(X)` of a component, an order within the run. -/
  birth : ∀ ℓ, T.Component ℓ → ℕ
  /-- The history volume `P(X)` of a component. -/
  volume : ∀ ℓ, T.Component ℓ → ℕ
  /-- `b(X) ≥ 1`: the orders of a run start at `1` (in run B the order `1` is the extra step, the
  shared scale `0`, which can have large fields). -/
  one_le_birth : ∀ ℓ X, 1 ≤ birth ℓ X
  /-- The component is born no later than the label shows. -/
  birth_le_birthScale : ∀ ℓ (X : T.Component ℓ), birth ℓ X ≤ (T.label ℓ).birthScale X.sites
  /-- The history volume is at least the volume shown by the label. -/
  historyVolume_le_volume :
    ∀ ℓ (X : T.Component ℓ), (T.label ℓ).historyVolume X.sites ≤ volume ℓ X
  /-- The count of [WL] `cor:unmatched-old`: `P(X) ≥ K' + 1 - b(X)`. -/
  sub_birth_le_volume : ∀ ℓ (X : T.Component ℓ), K' + 1 - birth ℓ X ≤ volume ℓ X

/-- **The history read from the labels**: the births `Label.birthScale` and the history
volumes `Label.historyVolume` of the components, read from the labels of the terms. -/
def labelHistory (T : StoppingTerms W L K') : T.ComponentHistory where
  birth ℓ X := (T.label ℓ).birthScale X.sites
  volume ℓ X := (T.label ℓ).historyVolume X.sites
  one_le_birth _ X := Label.one_le_birthScale X.sites_nonempty
  birth_le_birthScale _ _ := le_rfl
  historyVolume_le_volume _ _ := le_rfl
  sub_birth_le_volume _ X := Label.sub_le_historyVolume_of_birthScale_le X.2 le_rfl

namespace ComponentHistory

variable {T : StoppingTerms W L K'} (H : T.ComponentHistory)

/-! #### Transports -/

/-- The histories of the terms divided by a constant (`StoppingTerms.smulMeasure`, with the same
labels and components). -/
@[simps]
def smulMeasure (c : ℝ≥0) (hc : c ≠ 0) : (T.smulMeasure c hc).ComponentHistory where
  birth := H.birth
  volume := H.volume
  one_le_birth := H.one_le_birth
  birth_le_birthScale := H.birth_le_birthScale
  historyVolume_le_volume := H.historyVolume_le_volume
  sub_birth_le_volume := H.sub_birth_le_volume

/-- The histories of the terms of an equal number (`StoppingTerms.castNumber`). -/
@[simps]
def castNumber {W'' : ℂ} (h : W = W'') : (T.castNumber h).ComponentHistory where
  birth := H.birth
  volume := H.volume
  one_le_birth := H.one_le_birth
  birth_le_birthScale := H.birth_le_birthScale
  historyVolume_le_volume := H.historyVolume_le_volume
  sub_birth_le_volume := H.sub_birth_le_volume

/-- The histories of the terms at an equal step (`StoppingTerms.castStep`). -/
def castStep {K'' : ℕ} (h : K' = K'') : (T.castStep h).ComponentHistory := by
  subst h
  exact H

@[simp]
theorem castStep_rfl : H.castStep rfl = H :=
  rfl

/-- The bound of the dressed loops with the volumes of a history, at an equal step. -/
@[simp]
theorem dressedLoopBoundWith_castStep_iff {K'' : ℕ} (h : K' = K'') {B Cw : ℝ} :
    (T.castStep h).DressedLoopBoundWith (H.castStep h).volume B Cw ↔
      T.DressedLoopBoundWith H.volume B Cw := by
  subst h
  rfl

/-- `prop:large-field-weight` with the volumes of a history, at an equal step. -/
@[simp]
theorem largeFieldWeightWith_castStep_iff {K'' : ℕ} (h : K' = K'') {Bh δ : ℝ} :
    (T.castStep h).LargeFieldWeightWith (H.castStep h).volume Bh δ ↔
      T.LargeFieldWeightWith H.volume Bh δ := by
  subst h
  rfl

/-! #### Young terms and history factors -/

/-- A term is *young at the order `j`* if all its components are born at the orders `≥ j`
([WL] `eq:young-old`). -/
def IsYoung (j : ℕ) (ℓ : T.expansion.Index) : Prop :=
  ∀ X, j ≤ H.birth ℓ X

/-- **The nontrivial young terms at the depth `m`** ([WL] `eq:young-old`): the terms other than
`ℓ₀` whose components are born at the orders `≥ K' - m`. -/
def youngSet (m : ℕ) : Set T.expansion.Index :=
  {ℓ | H.IsYoung (K' - m) ℓ} \ {T.trivialTerm}

/-- **The history factor** `∏_X e^{b P(X)} = e^{b P}` of a term ([WL] `sec:cauchy-proof`). -/
def historyWeight (b : ℝ) (ℓ : T.expansion.Index) : ℝ :=
  ∏ X, Real.exp (b * H.volume ℓ X)

theorem historyWeight_pos (b : ℝ) (ℓ : T.expansion.Index) : 0 < H.historyWeight b ℓ :=
  prod_pos fun _ _ ↦ Real.exp_pos _

/-- **The history volume `P = ∑_X P(X)` of a term** ([WL] `thm:lf-comparison`), with the volumes of
the component history `H`. -/
def totalVolume (ℓ : T.expansion.Index) : ℝ :=
  ∑ X, (H.volume ℓ X : ℝ)

theorem totalVolume_nonneg (ℓ : T.expansion.Index) : 0 ≤ H.totalVolume ℓ :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The history volume does not change when the terms are divided by a constant. -/
@[simp]
theorem totalVolume_smulMeasure (c : ℝ≥0) (hc : c ≠ 0) (ℓ : T.expansion.Index) :
    (H.smulMeasure c hc).totalVolume ℓ = H.totalVolume ℓ :=
  rfl

/-- The history volume of the history read from the labels. -/
theorem totalVolume_labelHistory (ℓ : T.expansion.Index) :
    T.labelHistory.totalVolume ℓ = ∑ X, T.historyVolume ℓ X :=
  rfl

/-- `∏_X e^{b P(X)} = e^{b P}`. -/
theorem historyWeight_eq_exp (b : ℝ) (ℓ : T.expansion.Index) :
    H.historyWeight b ℓ = Real.exp (b * H.totalVolume ℓ) := by
  rw [historyWeight, totalVolume, mul_sum, Real.exp_sum]

theorem one_le_historyWeight {b : ℝ} (hb : 0 ≤ b) (ℓ : T.expansion.Index) :
    1 ≤ H.historyWeight b ℓ := by
  rw [historyWeight_eq_exp]
  exact Real.one_le_exp (mul_nonneg hb (H.totalVolume_nonneg ℓ))

theorem isYoung_zero (ℓ : T.expansion.Index) : H.IsYoung 0 ℓ :=
  fun _ ↦ Nat.zero_le _

/-- A term is young at the order `1`: its components are born at the orders `≥ 1`. -/
theorem isYoung_one (ℓ : T.expansion.Index) : H.IsYoung 1 ℓ :=
  H.one_le_birth ℓ

theorem mem_youngSet {m : ℕ} {ℓ : T.expansion.Index} :
    ℓ ∈ H.youngSet m ↔ H.IsYoung (K' - m) ℓ ∧ ℓ ≠ T.trivialTerm :=
  Iff.rfl

/-- **The label's history gives the young terms of the labels** (`StoppingTerms.youngSet`). -/
theorem youngSet_labelHistory (m : ℕ) : T.labelHistory.youngSet m = T.youngSet m := by
  ext ℓ
  simp only [youngSet, StoppingTerms.youngSet, IsYoung, Label.IsYoung, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  exact and_congr_left' ⟨fun h X hX ↦ h ⟨X, hX⟩, fun h X ↦ h X.1 X.2⟩

/-- **The label's history gives the history factors of the labels**
(`StoppingTerms.historyWeight`). -/
@[simp]
theorem historyWeight_labelHistory (b : ℝ) (ℓ : T.expansion.Index) :
    T.labelHistory.historyWeight b ℓ = T.historyWeight b ℓ :=
  rfl

/-- **A young term is young by its label** ([WL] `eq:young-old`): its components are born no
later than their labels show. -/
theorem youngSet_subset (m : ℕ) : H.youngSet m ⊆ T.youngSet m := by
  rw [← youngSet_labelHistory]
  exact fun ℓ hℓ ↦ ⟨fun X ↦ (hℓ.1 X).trans (H.birth_le_birthScale ℓ X), hℓ.2⟩

/-- **A term which is not young at the order `j` has a component of volume at least `K' + 2 - j`**
([WL] `cor:unmatched-old`): a component born before `j`, with the count `K' + 1 - b(X) ≤ P(X)`. -/
theorem exists_le_volume_of_not_isYoung {j : ℕ} {ℓ : T.expansion.Index} (h : ¬ H.IsYoung j ℓ) :
    ∃ X, K' + 2 - j ≤ H.volume ℓ X := by
  simp only [IsYoung, not_forall, not_le] at h
  obtain ⟨X, hX⟩ := h
  exact ⟨X, le_trans (by omega) (H.sub_birth_le_volume ℓ X)⟩

/-- **A nontrivial term which is not young at the depth `m` has a component of volume at least
`m + 2`** ([WL] `cor:unmatched-old`): it is not young at the order `K' - m`. -/
theorem exists_add_two_le_volume_of_notMem_youngSet {m : ℕ} {ℓ : T.expansion.Index}
    (hℓ : ℓ ∉ H.youngSet m) (h₀ : ℓ ≠ T.trivialTerm) : ∃ X, m + 2 ≤ H.volume ℓ X := by
  have hy : ¬ H.IsYoung (K' - m) ℓ := fun hy ↦ hℓ ⟨hy, h₀⟩
  have hm : m < K' := by
    by_contra! hm
    exact hy (by rw [Nat.sub_eq_zero_of_le hm]; exact H.isYoung_zero ℓ)
  obtain ⟨X, hX⟩ := H.exists_le_volume_of_not_isYoung hy
  exact ⟨X, le_trans (by omega) hX⟩

/-- **The masses with their history factors** ([WL] `prop:large-field-weight` with the weights
`ω(X) = e^{b P(X)}`, `0 ≤ b ≤ B_h`): `∑_{ℓ ≠ ℓ₀} Z_ℓ e^{b P} ≤ δ_LF Z_{ℓ₀}`. -/
theorem summable_and_tsum_indicator_mass_mul_historyWeight_le {Bh δ b : ℝ}
    (h : T.LargeFieldWeightWith H.volume Bh δ) (hb : 0 ≤ b) (hbh : b ≤ Bh) :
    Summable (fun ℓ ↦ T.mass ℓ * H.historyWeight b ℓ) ∧
      ∑' ℓ, ({T.trivialTerm}ᶜ : Set T.expansion.Index).indicator
        (fun ℓ ↦ T.mass ℓ * H.historyWeight b ℓ) ℓ ≤ δ * T.mass T.trivialTerm :=
  h.summable_and_tsum_le _ (fun _ _ ↦ Real.one_le_exp (mul_nonneg hb (Nat.cast_nonneg _)))
    fun _ _ ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hbh (Nat.cast_nonneg _))

/-- The weighted masses of the nontrivial young terms of [WL] `eq:young-old` are summable
with the same bound as for all nontrivial terms. The large-field weight estimate is assumed
here (expected from [WL] `prop:large-field-weight`). -/
theorem summable_and_tsum_youngSet_historyWeight_mul_mass_le (m : ℕ) {Bh δ b : ℝ}
    (h : T.LargeFieldWeightWith H.volume Bh δ) (hb : 0 ≤ b) (hbh : b ≤ Bh) :
    Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight b i * T.mass i) ∧
      ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight b l * T.mass l) i ≤
        δ * T.mass T.trivialTerm := by
  obtain ⟨hs, ht⟩ := H.summable_and_tsum_indicator_mass_mul_historyWeight_le h hb hbh
  have heq : (fun i ↦ H.historyWeight b i * T.mass i) = (fun i ↦ T.mass i * H.historyWeight b i) :=
    funext fun _ ↦ mul_comm _ _
  rw [heq]
  refine ⟨hs.indicator _, ((hs.indicator _).tsum_le_tsum ?_ (hs.indicator _)).trans ht⟩
  exact Set.indicator_le_indicator_of_subset (fun _ hi ↦ hi.2) fun i ↦
    mul_nonneg (T.mass_nonneg i) (H.historyWeight_pos b i).le

end ComponentHistory

/-! ### The history factors of the labels -/

section LabelHistory

variable {T : StoppingTerms W L K'}

/-- `∏_X e^{b P(X)} = e^{b P}`: `ComponentHistory.historyWeight_eq_exp` for the history read from
the labels. -/
theorem historyWeight_eq_exp (b : ℝ) (ℓ : T.expansion.Index) :
    T.historyWeight b ℓ = Real.exp (b * ∑ X, T.historyVolume ℓ X) :=
  T.labelHistory.historyWeight_eq_exp b ℓ

/-- `∏_X e^{b P(X)} = e^{b V}`, with the total history volume `V = P(𝕋)` of the label: the
history volume of the region of large fields is that of the whole torus
(`Label.historyVolume_Z`). -/
theorem historyWeight_eq_exp_historyVolume_univ (b : ℝ) (ℓ : T.expansion.Index) :
    T.historyWeight b ℓ = Real.exp (b * (T.label ℓ).historyVolume univ) := by
  rw [historyWeight_eq_exp, sum_historyVolume, Label.historyVolume_Z]

theorem one_le_historyWeight {b : ℝ} (hb : 0 ≤ b) (ℓ : T.expansion.Index) :
    1 ≤ T.historyWeight b ℓ :=
  T.labelHistory.one_le_historyWeight hb ℓ

end LabelHistory

/-! ### Matched terms and their histories -/

namespace Matching

variable {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)} (M : A.Matching B)

/-- **The components of matched terms correspond** ([WL] `lem:matched-decomposition`, Supplement
`S-lem:matched-terms`): the components of the term of run B are the lifts of those of the term of
run A (`Label.AgreeShifted.largeComponents_eq_map_of_Z_one`), for the cube system of run B a shift
of that of run A. -/
def componentEquiv (hC : A.cubeSystem.IsShift B.cubeSystem) (ℓ : A.expansion.Index) :
    A.Component ℓ ≃ B.Component (M ℓ) :=
  (hC.isLift_pi (A.label ℓ).ord_le (B.label (M ℓ)).ord_le).cubeEquiv.finsetCongr.subtypeEquiv
    fun X ↦ by
      rw [(M.label_agree ℓ).largeComponents_eq_map_of_Z_one hC (M.Z_one_eq_empty ℓ),
        mem_map_equiv, Equiv.symm_apply_apply]

/-- The sites of the lift of a component are the preimage of its sites under the blocking. -/
theorem sites_componentEquiv (hC : A.cubeSystem.IsShift B.cubeSystem) (ℓ : A.expansion.Index)
    (X : A.Component ℓ) :
    (M.componentEquiv hC ℓ X).sites = blockPreimage A.cubeSystem.L B.cubeSystem.size X.sites :=
  (hC.isLift_pi (A.label ℓ).ord_le (B.label (M ℓ)).ord_le).unionSites_map X.1

/-- **A matching keeps the histories** (Supplement `S-def:matched-terms`(iii), with
`S-lem:matched-terms`): a component of the matched term of run B whose sites are the preimage under
the blocking of those of a component of the term of run A is born one order later, at the same
shared scale, and has the same history volume.  For the histories read from the labels this holds
for every matching if the cube system of run B is a shift of that of run A
(`labelHistory_preservesHistory`). -/
structure PreservesHistory (HA : A.ComponentHistory) (HB : B.ComponentHistory) : Prop where
  /-- The lift of a component is born one order later. -/
  birth_eq : ∀ ℓ (X : A.Component ℓ) (X' : B.Component (M ℓ)),
    X'.sites = blockPreimage A.cubeSystem.L B.cubeSystem.size X.sites →
      HB.birth (M ℓ) X' = HA.birth ℓ X + 1
  /-- The lift of a component has the same history volume. -/
  volume_eq : ∀ ℓ (X : A.Component ℓ) (X' : B.Component (M ℓ)),
    X'.sites = blockPreimage A.cubeSystem.L B.cubeSystem.size X.sites →
      HB.volume (M ℓ) X' = HA.volume ℓ X

variable {M} {HA : A.ComponentHistory} {HB : B.ComponentHistory}

namespace PreservesHistory

/-- A matching which keeps the histories keeps them when the runs are divided by constants. -/
theorem smulMeasure (h : M.PreservesHistory HA HB) {cA cB : ℝ≥0} (hA : cA ≠ 0) (hB : cB ≠ 0) :
    (M.smulMeasure hA hB).PreservesHistory (HA.smulMeasure cA hA) (HB.smulMeasure cB hB) :=
  ⟨h.birth_eq, h.volume_eq⟩

variable (h : M.PreservesHistory HA HB) (hC : A.cubeSystem.IsShift B.cubeSystem)
include h hC

theorem birth_componentEquiv (ℓ : A.expansion.Index) (X : A.Component ℓ) :
    HB.birth (M ℓ) (M.componentEquiv hC ℓ X) = HA.birth ℓ X + 1 :=
  h.birth_eq ℓ X _ (M.sites_componentEquiv hC ℓ X)

theorem volume_componentEquiv (ℓ : A.expansion.Index) (X : A.Component ℓ) :
    HB.volume (M ℓ) (M.componentEquiv hC ℓ X) = HA.volume ℓ X :=
  h.volume_eq ℓ X _ (M.sites_componentEquiv hC ℓ X)

/-- **Matched terms are young at the same shared scale** ([WL] `eq:young-old`): the term of run B
is young at the order `j + 1` iff that of run A is young at the order `j`. -/
theorem isYoung_succ_iff (j : ℕ) (ℓ : A.expansion.Index) :
    HB.IsYoung (j + 1) (M ℓ) ↔ HA.IsYoung j ℓ := by
  simp only [ComponentHistory.IsYoung, ← (M.componentEquiv hC ℓ).forall_congr_right,
    h.birth_componentEquiv hC, Nat.add_le_add_iff_right]

/-- **Matched terms are young pairs together** ([WL] `eq:young-old`): at the depth `m`, the term of
run B (at the step `K' + 1`, the order `K' + 1 - m`) is a nontrivial young term iff the term of run
A (at the step `K'`, the order `K' - m`) is. -/
theorem apply_mem_youngSet_iff {m : ℕ} {ℓ : A.expansion.Index} :
    M ℓ ∈ HB.youngSet m ↔ ℓ ∈ HA.youngSet m := by
  have h₀ : M ℓ ≠ B.trivialTerm ↔ ℓ ≠ A.trivialTerm :=
    not_congr (M.map_trivialTerm ▸ M.injective.eq_iff)
  rw [ComponentHistory.mem_youngSet, ComponentHistory.mem_youngSet, h₀]
  refine and_congr_left' ?_
  rcases le_or_gt m K' with hm | hm
  · rw [show K' + 1 - m = K' - m + 1 by omega, h.isYoung_succ_iff hC]
  · rw [show K' + 1 - m = 0 by omega, show K' - m = 0 by omega]
    exact iff_of_true (HB.isYoung_zero _) (HA.isYoung_zero _)

/-- **Matched terms have the same history factor** ([WL] `sec:cauchy-proof`, which uses one `P`
for the two terms of a young pair). -/
theorem historyWeight_apply (b : ℝ) (ℓ : A.expansion.Index) :
    HB.historyWeight b (M ℓ) = HA.historyWeight b ℓ := by
  rw [ComponentHistory.historyWeight, ComponentHistory.historyWeight,
    ← (M.componentEquiv hC ℓ).prod_comp]
  simp only [h.volume_componentEquiv hC]

end PreservesHistory

variable (M) in
/-- **Every matching keeps the histories read from the labels** (Supplement `S-lem:matched-terms`,
`Label.AgreeShifted.birthScale_blockPreimage`, `Label.AgreeShifted.historyVolume_blockPreimage`),
for the cube system of run B a shift of that of run A. -/
theorem labelHistory_preservesHistory (hC : A.cubeSystem.IsShift B.cubeSystem) :
    M.PreservesHistory A.labelHistory B.labelHistory where
  birth_eq ℓ X X' hX := by
    change (B.label (M ℓ)).birthScale X'.sites = (A.label ℓ).birthScale X.sites + 1
    rw [hX]
    exact (M.label_agree ℓ).birthScale_blockPreimage hC (M.Z_one_eq_empty ℓ) X.sites_nonempty
  volume_eq ℓ X X' hX := by
    change (B.label (M ℓ)).historyVolume X'.sites = (A.label ℓ).historyVolume X.sites
    rw [hX]
    exact (M.label_agree ℓ).historyVolume_blockPreimage hC (M.Z_one_eq_empty ℓ) X.sites

variable (M) in
/-- **Matched terms have the same history factor** ([WL] `sec:cauchy-proof`, which uses one `P` for
the two terms of a young pair): `e^{b P_B(M ℓ)} = e^{b P_A(ℓ)}`, for the cube system of run B a
shift of that of run A. -/
theorem historyWeight_apply (hC : A.cubeSystem.IsShift B.cubeSystem) (b : ℝ)
    (ℓ : A.expansion.Index) : B.historyWeight b (M ℓ) = A.historyWeight b ℓ :=
  (M.labelHistory_preservesHistory hC).historyWeight_apply hC b ℓ

variable (M) in
/-- **The bound of the young pairs of a history** at the depth `m` ([WL] `sec:cauchy-proof`): the
bound `StoppingTerms.Matching.YoungPairBound` over the young terms of the history `HA`. -/
def YoungPairBoundWith (HA : A.ComponentHistory) (m : ℕ) (r : ℝ) : Prop :=
  ∑' ℓ, (HA.youngSet m).indicator (fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ℓ ≤
    r * (A.totalMass + B.totalMass)

/-- The bound of the young pairs of the history read from the labels is
`StoppingTerms.Matching.YoungPairBound`. -/
@[simp]
theorem youngPairBoundWith_labelHistory_iff {m : ℕ} {r : ℝ} :
    M.YoungPairBoundWith A.labelHistory m r ↔ M.YoungPairBound m r := by
  rw [YoungPairBoundWith, ComponentHistory.youngSet_labelHistory]
  rfl

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
