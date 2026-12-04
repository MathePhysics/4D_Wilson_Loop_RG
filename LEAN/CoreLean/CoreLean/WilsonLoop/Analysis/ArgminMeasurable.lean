import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Parametrised minimisation: the set of minimisers and the measurability of its suprema

Let `Γ ⊆ X × Y` be a relation (the *constraint graph*), whose fibre `Prod.mk x ⁻¹' Γ` over a
parameter `x : X` is the set of admissible configurations for `x`, let `A : Y → γ` be an action
and `φ : Y → β` an observable. This file studies, without any choice of minimiser,

* the minimal value `minVal Γ A x = ⨅ y ∈ Γ_x, A y` (equal to `⊤` on an empty fibre);
* the set of minimisers `argmin Γ A x = {y ∈ Γ_x | A y = minVal Γ A x}`;
* the largest value of the observable over the minimisers, `argminSup Γ A φ x`, and the variant
  `argminSupOrTop Γ A φ x`, equal to `⊤` on an empty fibre;
* the largest value of the observable over the configurations whose action is below a level `c`,
  `sublevelSup Γ A φ c x`.

## Main results

When `Y` is compact, `Γ` is closed and `A` is lower semicontinuous:

* `CoreLean.WilsonLoop.lowerSemicontinuous_minVal`: the minimal value is lower semicontinuous
  in the parameter;
* `CoreLean.WilsonLoop.isCompact_argmin`, `CoreLean.WilsonLoop.argmin_nonempty_iff`: the set of
  minimisers is compact, and nonempty exactly when the fibre is;
* `CoreLean.WilsonLoop.iInf_sublevelSup_eq_argminSupOrTop`: if moreover `φ` is upper
  semicontinuous and `A` does not take the value `⊤`, the largest value of `φ` over the
  minimisers is the limit of its largest values over the near-minimisers,
  `⨅ c > minVal Γ A x, sublevelSup Γ A φ c x = argminSupOrTop Γ A φ x`; for a real action
  `CoreLean.WilsonLoop.iInf_nearMinSup_eq_argminSup` states it with the `δ`-near-minimisers,
  `A y < minVal Γ A x + δ`;
* `CoreLean.WilsonLoop.measurable_argminSupOrTop`, `CoreLean.WilsonLoop.measurable_argminSup`:
  if moreover `Y` is perfectly normal (e.g. metrisable) and `A` and `φ` are continuous, both
  functions are Borel measurable in the parameter. The proof needs no measurable selection:
  `{x | t < sublevelSup Γ A φ c x}` is the projection of the trace on `Γ` of an open subset of
  `X × Y`, a countable union of projections of closed sets, which are closed since `Y` is
  compact.
* `CoreLean.WilsonLoop.measurable_of_measurableSet_graph`: a map between standard Borel spaces
  whose graph is measurable is measurable (the Borel graph theorem, from the Lusin–Souslin
  theorem). `CoreLean.WilsonLoop.measurable_of_mem_argmin` applies it to a selection of the
  minimisers when they are unique.

## Intended use

The plaquette test of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:cube-minimiser`(ii), `eq:plaquette-test`, l.12784) evaluates a gauge-invariant observable
(a supremum of plaquette deviations) at the minimiser of the action among the configurations
on a support with prescribed averages. Defining it as the largest value of the observable over
*all* minimisers (and `∞` when there is none) needs no choice of minimiser, agrees with the
Core's definition once the minimiser is unique up to gauge, and is Borel measurable in the
data by `measurable_argminSupOrTop`, with `X` the space of data, `Y` the compact space of
configurations, `Γ` the closed graph of the constraint, `A` the action and `φ` the
observable.
-/

open Set Filter Topology MeasureTheory

namespace CoreLean.WilsonLoop

variable {X Y γ β : Type*}

section Definitions

variable [CompleteLattice γ] [CompleteLattice β]

/-- The minimal value of `A` on the fibre of `Γ` over `x`; it is `⊤` when the fibre is empty. -/
def minVal (Γ : Set (X × Y)) (A : Y → γ) (x : X) : γ :=
  ⨅ y ∈ Prod.mk x ⁻¹' Γ, A y

/-- The set of minimisers of `A` on the fibre of `Γ` over `x`. -/
def argmin (Γ : Set (X × Y)) (A : Y → γ) (x : X) : Set Y :=
  {y | (x, y) ∈ Γ ∧ A y = minVal Γ A x}

/-- The largest value of `φ` over the minimisers of `A` on the fibre of `Γ` over `x`; it is `⊥`
when the fibre is empty. -/
def argminSup (Γ : Set (X × Y)) (A : Y → γ) (φ : Y → β) (x : X) : β :=
  ⨆ y ∈ argmin Γ A x, φ y

/-- The largest value of `φ` over the minimisers of `A` on the fibre of `Γ` over `x`, with the
value `⊤` when the fibre is empty. -/
def argminSupOrTop (Γ : Set (X × Y)) (A : Y → γ) (φ : Y → β) (x : X) : β :=
  ⨅ _ : (Prod.mk x ⁻¹' Γ).Nonempty, argminSup Γ A φ x

/-- The largest value of `φ` over the points of the fibre of `Γ` over `x` at which `A` is
below the level `c`. -/
def sublevelSup (Γ : Set (X × Y)) (A : Y → γ) (φ : Y → β) (c : γ) (x : X) : β :=
  ⨆ y ∈ {y | (x, y) ∈ Γ ∧ A y < c}, φ y

variable {Γ : Set (X × Y)} {A : Y → γ} {φ : Y → β} {x : X} {y : Y} {c : γ}

/-- The minimal value is at most the action of every point of the fibre. -/
theorem minVal_le (h : (x, y) ∈ Γ) : minVal Γ A x ≤ A y :=
  biInf_le (fun y => A y) h

/-- A lower bound of the minimal value is a lower bound of the action on the fibre. -/
theorem le_minVal_iff : c ≤ minVal Γ A x ↔ ∀ y, (x, y) ∈ Γ → c ≤ A y :=
  le_iInf₂_iff

/-- The minimal value on an empty fibre is `⊤`. -/
theorem minVal_eq_top (h : Prod.mk x ⁻¹' Γ = ∅) : minVal Γ A x = ⊤ := by
  rw [minVal, h, iInf_emptyset]

/-- The minimisers lie in the fibre. -/
theorem argmin_subset : argmin Γ A x ⊆ Prod.mk x ⁻¹' Γ := fun _ hy => hy.1

/-- The minimisers are the points of the fibre at which `A` is at most the minimal value. -/
theorem argmin_eq : argmin Γ A x = Prod.mk x ⁻¹' Γ ∩ A ⁻¹' Iic (minVal Γ A x) := by
  ext y
  exact and_congr_right fun h => ⟨le_of_eq, fun h' => le_antisymm h' (minVal_le h)⟩

/-- On an empty fibre `argminSup` is `⊥`. -/
theorem argminSup_eq_bot (h : Prod.mk x ⁻¹' Γ = ∅) : argminSup Γ A φ x = ⊥ := by
  rw [argminSup, Set.subset_empty_iff.1 (argmin_subset.trans h.subset), iSup_emptyset]

/-- On a nonempty fibre `argminSupOrTop` is `argminSup`. -/
theorem argminSupOrTop_of_nonempty (h : (Prod.mk x ⁻¹' Γ).Nonempty) :
    argminSupOrTop Γ A φ x = argminSup Γ A φ x :=
  iInf_pos h

/-- On an empty fibre `argminSupOrTop` is `⊤`. -/
theorem argminSupOrTop_of_not_nonempty (h : ¬(Prod.mk x ⁻¹' Γ).Nonempty) :
    argminSupOrTop Γ A φ x = ⊤ :=
  iInf_neg h

/-- `sublevelSup` is monotone in the level. -/
theorem sublevelSup_mono_level (x : X) : Monotone fun c => sublevelSup Γ A φ c x :=
  fun _ _ hcc' => biSup_mono fun _ hy => ⟨hy.1, hy.2.trans_le hcc'⟩

/-- Below a level above the minimal value, every minimiser is a near-minimiser. -/
theorem argminSup_le_sublevelSup (hc : minVal Γ A x < c) :
    argminSup Γ A φ x ≤ sublevelSup Γ A φ c x :=
  biSup_mono fun _ hy => ⟨hy.1, hy.2 ▸ hc⟩

end Definitions

section Linear

variable [CompleteLinearOrder γ] [CompleteLattice β]
  {Γ : Set (X × Y)} {A : Y → γ} {x : X} {c : γ}

/-- The minimal value is below `c` exactly when the action is below `c` somewhere on the
fibre. -/
theorem minVal_lt_iff : minVal Γ A x < c ↔ ∃ y, (x, y) ∈ Γ ∧ A y < c := by
  simp only [minVal, iInf_lt_iff, mem_preimage, exists_prop]

end Linear

section Topology

variable [TopologicalSpace X] [TopologicalSpace Y] [CompleteLinearOrder γ]
  {Γ : Set (X × Y)} {A : Y → γ} {x : X}

/-- The fibres of a closed relation are closed. -/
theorem isClosed_fiber (hΓ : IsClosed Γ) (x : X) : IsClosed (Prod.mk x ⁻¹' Γ) :=
  hΓ.preimage (continuous_const.prodMk continuous_id)

/-- If `Y` is compact and `Γ ⊆ X × Y` and `F ⊆ Y` are closed, then the set of parameters whose
fibre meets `F` is closed. -/
theorem isClosed_setOf_exists_mem_fiber [CompactSpace Y] (hΓ : IsClosed Γ) {F : Set Y}
    (hF : IsClosed F) : IsClosed {x | ∃ y ∈ F, (x, y) ∈ Γ} := by
  have h : {x | ∃ y ∈ F, (x, y) ∈ Γ} = Prod.fst '' (Γ ∩ univ ×ˢ F) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and,
      Prod.exists, exists_and_right, exists_eq_right]
    exact exists_congr fun y => and_comm
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hΓ.inter (isClosed_univ.prod hF))

omit [TopologicalSpace X] in
/-- A lower semicontinuous action attains its minimal value on a nonempty compact fibre. -/
theorem exists_mem_argmin (hΓ : IsCompact (Prod.mk x ⁻¹' Γ)) (hA : LowerSemicontinuous A)
    (hne : (Prod.mk x ⁻¹' Γ).Nonempty) : ∃ y, y ∈ argmin Γ A x := by
  obtain ⟨y, hy, hmin⟩ := (hA.lowerSemicontinuousOn _).exists_isMinOn hne hΓ
  exact ⟨y, hy, le_antisymm (le_minVal_iff.2 fun y' hy' => hmin hy') (minVal_le hy)⟩

/-- The set of minimisers of a lower semicontinuous action is closed. -/
theorem isClosed_argmin (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A) :
    IsClosed (argmin Γ A x) := by
  rw [argmin_eq]
  exact (isClosed_fiber hΓ x).inter (hA.isClosed_preimage _)

variable [CompactSpace Y]

/-- The minimisers form a nonempty set exactly when the fibre is nonempty. -/
theorem argmin_nonempty_iff (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A) :
    (argmin Γ A x).Nonempty ↔ (Prod.mk x ⁻¹' Γ).Nonempty :=
  ⟨fun h => h.mono argmin_subset, exists_mem_argmin (isClosed_fiber hΓ x).isCompact hA⟩

/-- The set of minimisers of a lower semicontinuous action is compact. -/
theorem isCompact_argmin (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A) :
    IsCompact (argmin Γ A x) :=
  (isClosed_argmin hΓ hA).isCompact

/-- The minimal value is at most `c < ⊤` exactly when some point of the fibre has action at
most `c`. -/
theorem minVal_le_iff (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A) {c : γ} (hc : c ≠ ⊤) :
    minVal Γ A x ≤ c ↔ ∃ y, (x, y) ∈ Γ ∧ A y ≤ c := by
  refine ⟨fun h => ?_, fun ⟨y, hy, hyc⟩ => (minVal_le hy).trans hyc⟩
  rcases (Prod.mk x ⁻¹' Γ).eq_empty_or_nonempty with he | hne
  · rw [minVal_eq_top he, top_le_iff] at h
    exact absurd h hc
  · obtain ⟨y, hy, hyx⟩ := (argmin_nonempty_iff hΓ hA).2 hne
    exact ⟨y, hy, hyx ▸ h⟩

/-- **Lower semicontinuity of the minimal value.** If `Y` is compact, `Γ` is closed and `A` is
lower semicontinuous, then the minimal value of `A` on the fibre of `Γ` over `x` is lower
semicontinuous in `x`. -/
theorem lowerSemicontinuous_minVal (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A) :
    LowerSemicontinuous (minVal Γ A) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp only [Iic_top, preimage_univ, isClosed_univ]
  have h : minVal Γ A ⁻¹' Iic c = {x | ∃ y ∈ A ⁻¹' Iic c, (x, y) ∈ Γ} := by
    ext x
    simp only [mem_preimage, mem_Iic, minVal_le_iff hΓ hA hc, mem_ofPred_eq]
    exact exists_congr fun y => and_comm
  rw [h]
  exact isClosed_setOf_exists_mem_fiber hΓ (hA.isClosed_preimage c)

/-- **The observable at the minimisers is the limit of its values at the near-minimisers.**
If `Y` is compact, `Γ` is closed, `A` is lower semicontinuous and does not take the value `⊤`,
and `φ` is upper semicontinuous with values in a densely ordered complete linear order, then the
largest value of `φ` over the minimisers is the infimum over the levels `c` above the minimal
value of the largest value of `φ` over the points of the fibre where `A < c`. On an empty fibre
both sides are `⊤`. -/
theorem iInf_sublevelSup_eq_argminSupOrTop [CompleteLinearOrder β] [DenselyOrdered β]
    {φ : Y → β} (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A)
    (hA_top : ∀ y, A y ≠ ⊤) (hφ : UpperSemicontinuous φ) (x : X) :
    ⨅ (c) (_ : minVal Γ A x < c), sublevelSup Γ A φ c x = argminSupOrTop Γ A φ x := by
  rcases (Prod.mk x ⁻¹' Γ).eq_empty_or_nonempty with he | hne
  · rw [argminSupOrTop_of_not_nonempty (not_nonempty_iff_eq_empty.2 he), minVal_eq_top he]
    simp only [not_top_lt, iInf_false, iInf_top]
  rw [argminSupOrTop_of_nonempty hne]
  refine le_antisymm (le_of_forall_gt fun s hs => ?_)
    (le_iInf₂ fun c hc => argminSup_le_sublevelSup hc)
  obtain ⟨s', hs', hs's⟩ := exists_between hs
  -- the points of the fibre where `φ ≥ s'` are not minimisers, so `A` is larger there
  have key : ∃ c, minVal Γ A x < c ∧ ∀ y, (x, y) ∈ Γ → A y < c → φ y < s' := by
    set K := Prod.mk x ⁻¹' Γ ∩ φ ⁻¹' Ici s' with hK
    have hKc : IsCompact K :=
      ((isClosed_fiber hΓ x).inter (hφ.isClosed_preimage s')).isCompact
    have hK_argmin : ∀ y ∈ K, minVal Γ A x < A y := fun y hy => by
      refine (minVal_le hy.1).lt_of_ne fun h => ?_
      have : φ y ≤ argminSup Γ A φ x := le_biSup φ ⟨hy.1, h.symm⟩
      exact (hs'.trans_le hy.2).not_ge this
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · obtain ⟨y₀, hy₀, hy₀x⟩ := (argmin_nonempty_iff hΓ hA).2 hne
      refine ⟨⊤, hy₀x ▸ (hA_top y₀).lt_top, fun y hy _ => not_le.1 fun h => ?_⟩
      exact (hKe ▸ (⟨hy, h⟩ : y ∈ K) : y ∈ (∅ : Set Y))
    · obtain ⟨y₁, hy₁, hmin⟩ := (hA.lowerSemicontinuousOn _).exists_isMinOn hKne hKc
      exact ⟨A y₁, hK_argmin y₁ hy₁, fun y hy hy₁y => not_le.1 fun h =>
        (hy₁y.trans_le (hmin ⟨hy, h⟩)).false⟩
  obtain ⟨c, hc, hcs⟩ := key
  refine (iInf₂_le c hc).trans_lt (lt_of_le_of_lt ?_ hs's)
  exact iSup₂_le fun y hy => (hcs y hy.1 hy.2).le

end Topology

section Measurability

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [PerfectlyNormalSpace Y]
  {Γ : Set (X × Y)}

/-- If `Y` is compact and perfectly normal (e.g. compact metrisable) and `Γ ⊆ X × Y` is closed,
then for every open `V ⊆ Y` the set of parameters whose fibre meets `V` is Borel: it is a
countable union of closed sets. -/
theorem measurableSet_setOf_exists_mem_fiber (hΓ : IsClosed Γ) {V : Set Y} (hV : IsOpen V) :
    MeasurableSet {x | ∃ y ∈ V, (x, y) ∈ Γ} := by
  obtain ⟨F, hF, hVF⟩ := isGδ_iff_eq_iInter_nat.1 hV.isClosed_compl.isGδ
  have h : {x | ∃ y ∈ V, (x, y) ∈ Γ} = ⋃ n, {x | ∃ y ∈ (F n)ᶜ, (x, y) ∈ Γ} := by
    rw [← compl_compl V, hVF, compl_iInter]
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨y, ⟨n, hn⟩, hy⟩ => ⟨n, y, hn, hy⟩, fun ⟨n, y, hn, hy⟩ => ⟨y, ⟨n, hn⟩, hy⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_setOf_exists_mem_fiber hΓ (hF n).isClosed_compl).measurableSet

variable [CompleteLinearOrder γ]
  [CompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
  [MeasurableSpace β] [BorelSpace β] {A : Y → γ} {φ : Y → β}

/-- The largest value of a lower semicontinuous observable over the points of the fibre where an
upper semicontinuous action is below a level is Borel measurable in the parameter. -/
theorem measurable_sublevelSup (hΓ : IsClosed Γ) (hA : UpperSemicontinuous A)
    (hφ : LowerSemicontinuous φ) (c : γ) : Measurable (sublevelSup Γ A φ c) := by
  refine measurable_of_Ioi fun t => ?_
  have h : sublevelSup Γ A φ c ⁻¹' Ioi t = {x | ∃ y ∈ A ⁻¹' Iio c ∩ φ ⁻¹' Ioi t, (x, y) ∈ Γ} := by
    ext x
    simp only [sublevelSup, mem_preimage, mem_Ioi, lt_iSup_iff, mem_ofPred_eq, mem_inter_iff,
      mem_Iio, exists_prop]
    exact ⟨fun ⟨y, ⟨hy, hyc⟩, hyt⟩ => ⟨y, ⟨hyc, hyt⟩, hy⟩,
      fun ⟨y, ⟨hyc, hyt⟩, hy⟩ => ⟨y, ⟨hy, hyc⟩, hyt⟩⟩
  rw [h]
  exact measurableSet_setOf_exists_mem_fiber hΓ
    ((hA.isOpen_preimage c).inter (hφ.isOpen_preimage t))

variable [TopologicalSpace γ] [OrderTopology γ] [DenselyOrdered γ]
  [TopologicalSpace.SeparableSpace γ] [DenselyOrdered β]

/-- **Measurability of the observable at the minimisers.** If `Y` is compact and perfectly
normal (e.g. compact metrisable), `Γ` is closed, the action `A` is continuous and does not take
the value `⊤`, and the observable `φ` is continuous, then the largest value of `φ` over the
minimisers, `⊤` on an empty fibre, is Borel measurable in the parameter. -/
theorem measurable_argminSupOrTop (hΓ : IsClosed Γ) (hA : Continuous A) (hA_top : ∀ y, A y ≠ ⊤)
    (hφ : Continuous φ) : Measurable (argminSupOrTop Γ A φ) := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense γ
  have hm (d : γ) : MeasurableSet {x | minVal Γ A x < d} := by
    have h : {x | minVal Γ A x < d} = {x | ∃ y ∈ A ⁻¹' Iio d, (x, y) ∈ Γ} := by
      ext x
      simp only [mem_ofPred_eq, minVal_lt_iff, mem_preimage, mem_Iio]
      exact exists_congr fun y => and_comm
    rw [h]
    exact measurableSet_setOf_exists_mem_fiber hΓ (isOpen_Iio.preimage hA)
  have h : argminSupOrTop Γ A φ = fun x =>
      ⨅ d ∈ D, Set.piecewise {x | minVal Γ A x < d} (sublevelSup Γ A φ d) (fun _ => ⊤) x := by
    funext x
    rw [← iInf_sublevelSup_eq_argminSupOrTop hΓ hA.lowerSemicontinuous hA_top
      hφ.upperSemicontinuous x]
    have hp : ∀ d, Set.piecewise {x | minVal Γ A x < d} (sublevelSup Γ A φ d) (fun _ => ⊤) x =
        ⨅ (_ : minVal Γ A x < d), sublevelSup Γ A φ d x := fun d => by
      by_cases hd : minVal Γ A x < d
      · rw [Set.piecewise_eq_of_mem _ _ _ hd, iInf_pos hd]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hd, iInf_neg hd]
    simp only [hp]
    refine le_antisymm (le_iInf₂ fun d _ => le_iInf fun hd => iInf₂_le d hd) ?_
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨d, hdD, hmd, hdc⟩ := hDd.exists_between hc
    exact (iInf₂_le d hdD).trans <| (iInf_le _ hmd).trans (sublevelSup_mono_level x hdc.le)
  rw [h]
  exact Measurable.biInf D hDc fun d _ =>
    (measurable_sublevelSup hΓ hA.upperSemicontinuous hφ.lowerSemicontinuous d).piecewise
      (hm d) measurable_const

/-- **Measurability of the observable at the minimisers.** Under the hypotheses of
`measurable_argminSupOrTop`, the largest value of `φ` over the minimisers, `⊥` on an empty
fibre, is Borel measurable in the parameter. -/
theorem measurable_argminSup (hΓ : IsClosed Γ) (hA : Continuous A) (hA_top : ∀ y, A y ≠ ⊤)
    (hφ : Continuous φ) : Measurable (argminSup Γ A φ) := by
  classical
  have hS : MeasurableSet {x | ∃ y ∈ univ, (x, y) ∈ Γ} :=
    (isClosed_setOf_exists_mem_fiber hΓ isClosed_univ).measurableSet
  have h : argminSup Γ A φ =
      Set.piecewise {x | ∃ y ∈ univ, (x, y) ∈ Γ} (argminSupOrTop Γ A φ) (fun _ => ⊥) := by
    funext x
    by_cases hx : x ∈ {x | ∃ y ∈ univ, (x, y) ∈ Γ}
    · obtain ⟨y, -, hy⟩ := hx
      rw [Set.piecewise_eq_of_mem _ _ _
          (show x ∈ {x | ∃ y ∈ univ, (x, y) ∈ Γ} from ⟨y, mem_univ y, hy⟩),
        argminSupOrTop_of_nonempty ⟨y, hy⟩]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      exact argminSup_eq_bot (eq_empty_of_forall_notMem fun y hy => hx ⟨y, mem_univ y, hy⟩)
  rw [h]
  exact (measurable_argminSupOrTop hΓ hA hA_top hφ).piecewise hS measurable_const

end Measurability

section NearMinimisers

variable [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [CompleteLinearOrder β]
  [DenselyOrdered β] {Γ : Set (X × Y)} {A : Y → ℝ} {φ : Y → β}

/-- The largest value of `φ` over the `δ`-near-minimisers of a real action `A`: the points `y`
of the fibre of `Γ` over `x` with `A y < minVal Γ A x + δ`. It is `⊥` when the fibre is
empty. -/
noncomputable def nearMinSup (Γ : Set (X × Y)) (A : Y → ℝ) (φ : Y → β) (δ : ℝ) (x : X) : β :=
  sublevelSup Γ (fun y => (A y : EReal)) φ (minVal Γ (fun y => (A y : EReal)) x + δ) x

/-- **The observable at the minimisers is the limit of its values at the near-minimisers.**
If `Y` is compact, `Γ` is closed, the real action `A` is lower semicontinuous and `φ` is upper
semicontinuous, then the largest value of `φ` over the minimisers is the infimum over `δ > 0`
of its largest value over the `δ`-near-minimisers. -/
theorem iInf_nearMinSup_eq_argminSup (hΓ : IsClosed Γ) (hA : LowerSemicontinuous A)
    (hφ : UpperSemicontinuous φ) (x : X) :
    ⨅ (δ : ℝ) (_ : 0 < δ), nearMinSup Γ A φ δ x =
      argminSup Γ (fun y => (A y : EReal)) φ x := by
  set B : Y → EReal := fun y => (A y : EReal)
  have hB : LowerSemicontinuous B :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hA EReal.coe_strictMono.monotone
  rcases (Prod.mk x ⁻¹' Γ).eq_empty_or_nonempty with he | hne
  · have hsub : ∀ c : EReal, sublevelSup Γ B φ c x = ⊥ := fun c =>
      iSup₂_eq_bot.2 fun y hy => absurd (he.subset hy.1) (notMem_empty y)
    rw [argminSup_eq_bot he]
    exact (iInf₂_eq_bot _).2 fun b hb => ⟨1, one_pos, (hsub _).trans_lt hb⟩
  obtain ⟨y₀, -, hy₀⟩ := (argmin_nonempty_iff hΓ hB).2 hne
  rw [← argminSupOrTop_of_nonempty (A := B) (φ := φ) hne, ← iInf_sublevelSup_eq_argminSupOrTop
    hΓ hB (fun y => EReal.coe_ne_top (A y)) hφ x]
  have hm : minVal Γ B x = (A y₀ : EReal) := hy₀.symm
  refine le_antisymm (le_iInf₂ fun c hc => ?_) (le_iInf₂ fun δ hδ => iInf₂_le _ ?_)
  · rw [hm] at hc
    induction c using EReal.rec with
    | bot => exact absurd hc not_lt_bot
    | coe c =>
      refine (iInf₂_le (c - A y₀) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hc))).trans_eq ?_
      rw [nearMinSup, hm, ← EReal.coe_add, add_sub_cancel]
    | top =>
      refine (iInf₂_le 1 one_pos).trans (sublevelSup_mono_level x le_top)
  · rw [hm, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hδ)

end NearMinimisers

section BorelGraph

/-- **The Borel graph theorem.** A map from a standard Borel space to a standard Borel space
whose graph is measurable is measurable. It follows from the Lusin–Souslin theorem: the
preimage of a measurable set `s` is the injective image under `Prod.fst` of the measurable set
of the points of the graph lying over `s`. -/
theorem measurable_of_measurableSet_graph [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y}
    (hf : MeasurableSet {p : X × Y | f p.1 = p.2}) : Measurable f := by
  intro s hs
  have h : f ⁻¹' s = Prod.fst '' ({p : X × Y | f p.1 = p.2} ∩ univ ×ˢ s) := by
    ext x
    refine ⟨fun hx => ⟨(x, f x), ⟨rfl, mem_univ x, hx⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x', y⟩, ⟨hxy, -, hy⟩, rfl⟩
    change f x' ∈ s
    rw [show f x' = y from hxy]
    exact hy
  rw [h]
  refine (hf.inter (MeasurableSet.univ.prod hs)).image_of_measurable_injOn measurable_fst ?_
  rintro ⟨x, y⟩ ⟨hxy, -⟩ ⟨x', y'⟩ ⟨hxy', -⟩ (rfl : x = x')
  exact Prod.ext rfl ((hxy : f x = y).symm.trans hxy')

variable [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] [CompactSpace Y]
  [CompleteLinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [SecondCountableTopology γ]
  [MeasurableSpace γ] [BorelSpace γ] {Γ : Set (X × Y)} {A : Y → γ}

/-- **Measurability of a unique minimiser.** Let `X` be Polish, `Y` compact Polish, `Γ` closed
and `A` continuous. If the minimiser over every parameter with nonempty fibre is unique, then a
map `s` which picks it on those parameters, and is a constant `y₀` on the others, is
measurable. -/
theorem measurable_of_mem_argmin (hΓ : IsClosed Γ) (hA : Continuous A)
    (huniq : ∀ x, (argmin Γ A x).Subsingleton) {s : X → Y} {y₀ : Y}
    (hs : ∀ x, (Prod.mk x ⁻¹' Γ).Nonempty → s x ∈ argmin Γ A x)
    (hs₀ : ∀ x, ¬(Prod.mk x ⁻¹' Γ).Nonempty → s x = y₀) : Measurable s := by
  have hm : Measurable (minVal Γ A) :=
    (lowerSemicontinuous_minVal hΓ hA.lowerSemicontinuous).measurable
  set E := {x | ∃ y ∈ univ, (x, y) ∈ Γ}
  have hE : MeasurableSet E := (isClosed_setOf_exists_mem_fiber hΓ isClosed_univ).measurableSet
  have h : {p : X × Y | s p.1 = p.2} =
      (Γ ∩ {p | A p.2 ≤ minVal Γ A p.1}) ∪ Eᶜ ×ˢ {y₀} := by
    ext ⟨x, y⟩
    by_cases hx : (Prod.mk x ⁻¹' Γ).Nonempty
    · have hxE : x ∈ E := let ⟨y', hy'⟩ := hx; ⟨y', mem_univ y', hy'⟩
      have hy : y ∈ argmin Γ A x ↔ (x, y) ∈ Γ ∧ A y ≤ minVal Γ A x := by
        rw [argmin_eq]
        exact Iff.rfl
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_compl_iff, hxE,
        not_true_eq_false, false_and, or_false, ← hy]
      exact ⟨fun h => h ▸ hs x hx, fun h => huniq x (hs x hx) h⟩
    · have hxE : x ∉ E := fun ⟨y', _, hy'⟩ => hx ⟨y', hy'⟩
      have hxΓ : (x, y) ∉ Γ := fun h => hx ⟨y, h⟩
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_prod, mem_compl_iff, hxE,
        not_false_eq_true, true_and, hxΓ, false_and, false_or, mem_singleton_iff, hs₀ x hx]
      exact eq_comm
  refine measurable_of_measurableSet_graph ?_
  rw [h]
  exact (hΓ.measurableSet.inter (measurableSet_le (hA.measurable.comp measurable_snd)
    (hm.comp measurable_fst))).union (hE.compl.prod (measurableSet_singleton y₀))

end BorelGraph

end CoreLean.WilsonLoop
