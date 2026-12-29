module

public import CoreLean.WilsonLoop.Core.OperationGluing
public import CoreLean.WilsonLoop.Core.StepConstantLocality
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The numbers of a label — `lem:numbers-form`

The number `Ẽ_t` of a term of a density of the construction (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:local-density`) is a sum of numbers over the pairs
`(i, □)` of an order `i` and a cube `□` of `𝗌_i`.  `lem:numbers-form` gives their form,
`eq:numbers-form`: the number of the step to the order `i`, `ε_i(□; Ω_i, Λ^♮_i)`
(`eq:step-numbers`), where `Λ^♮_i` is `Λ_i` with the relic regions of the scale `i` filled in, and,
in a relic region, the share of the cube in the constant of the region.  This file defines these
numbers for a label and proves how a step and an operation change them, the induction steps of
`lem:numbers-form`; that they are constant away from the regions of large fields; and that the
trivial index is that of the term of small fields.

## Main definitions

* `CoreLean.WilsonLoop.Label.filledΛ`: the sets `Λ^♮_i`.
* `CoreLean.WilsonLoop.Label.relicShare`: the numbers `β(i, □)`.
* `CoreLean.WilsonLoop.Label.numberAt`: the numbers `e(i, □)` of `eq:numbers-form`.
* `CoreLean.WilsonLoop.Density.HistoryIndexing.HasSmallFieldTerm`: the trivial index is that of a
  term without large fields.

## Main statements

* `Label.numberAt_top`, `Label.numberAt_eq_of_disjoint_Z`: the numbers of the term of small fields,
  which are those of every term at the pairs for which `□^{∼1}` does not meet `Z_i`.
* `Label.numberAt_step_castSucc`, `Label.numberAt_step_last`: the numbers after a step.
* `Label.numberAt_rLabel`: the numbers after an operation are those of the label in which all the
  treated components are regions of small fields, with the shares of the constants of the components
  of the second class.
* `Label.sum_relicShare`: the shares of the relic regions add up to their constants.
* `HasSmallFieldTerm.initial`, `HasSmallFieldTerm.step`, `HasSmallFieldTerm.operation`: the trivial
  index stays the index of a term without large fields.

## Implementation notes

* **What is missing of `lem:numbers-form`.**  That the numbers `Ẽ_t` of the densities of the
  construction are, up to a constant which is the same for all the terms, the sums of these numbers
  reads the actions of the new terms of a step and of an operation, which the library does not form
  yet (`Core/StepConstantLocality.lean`, `Core/OperationGluing.lean`).
* The numbers `a = ½ dim 𝔤 log (2π/γ_r)` and `b = 3 dim 𝔤 log L` of `eq:step-numbers` are arbitrary
  here, as in `stepConstantAt`, and so are the constants `κ` of the relic regions; the Core has
  `κ = -c_X`, as `prop:operation-locality` subtracts `c_X` from the number.

## References

* Core, `eq:step-numbers`, `lem:numbers-form`, `eq:numbers-form`, `prop:operation-locality`,
  `lem:step-constant-locality`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-- The cube `□` of a slot lies in its enlargement `□^{∼w}`. -/
theorem CubeSystem.HistorySlot.sites_subset_nbhd {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
    (q : C.HistorySlot n hn) (w : ℕ) : q.sites ⊆ q.nbhd w := by
  have hd := C.m_side_dvd_s q.succ_le
  rw [CubeSystem.HistorySlot.sites, ← unionSites_singleton, ← unionSites_refine hd]
  exact unionSites_mono (subset_enlargeIter w _)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The filled sets `Λ^♮_i` -/

variable (ℓ) in
/-- **The set `Λ^♮_j`** (Core, `lem:numbers-form`): the union of `Λ_j` and of the sets `X` of the
relic regions `(X, j)` of the label. -/
def filledΛ (j : ℕ) : Finset (Site C.size) := ℓ.Λ j ∪ (ℓ.relicsAt j).biUnion Prod.snd

theorem mem_filledΛ {j : ℕ} {x : Site C.size} :
    x ∈ ℓ.filledΛ j ↔ x ∈ ℓ.Λ j ∨ ∃ r ∈ ℓ.relics, r.1 = j ∧ x ∈ r.2 := by
  simp only [filledΛ, mem_union, mem_biUnion, mem_relicsAt, and_assoc]

variable (ℓ) in
theorem Λ_subset_filledΛ (j : ℕ) : ℓ.Λ j ⊆ ℓ.filledΛ j := subset_union_left

variable (ℓ) in
theorem filledΛ_subset_Ω (j : ℕ) : ℓ.filledΛ j ⊆ ℓ.Ω j := fun x hx₀ ↦ by
  obtain hx | ⟨r, hr, rfl, hx⟩ := mem_filledΛ.1 hx₀
  exacts [ℓ.Λ_subset_Ω j hx, ℓ.relic_subset_Ω r hr hx]

variable (ℓ) in
theorem isUnion_filledΛ {j : ℕ} (hj : j ≤ n) :
    (C.pi j (hj.trans ℓ.ord_le)).IsUnion (ℓ.filledΛ j) := fun x hx₀ y hy ↦ by
  obtain hx | ⟨r, hr, rfl, hx⟩ := mem_filledΛ.1 hx₀
  · exact ℓ.Λ_subset_filledΛ j (ℓ.isUnion_Λ j hj x hx hy)
  · obtain ⟨hm, c, l, -, h⟩ := ℓ.relic_box r hr
    have hu : (C.pi r.1 hm).IsUnion r.2 :=
      h ▸ (isUnion_unionSites _).of_dvd (C.pi_side_dvd_r hm)
    exact mem_filledΛ.2 (.inr ⟨r, hr, rfl, hu x hx hy⟩)

/-- **The filled sets after an operation** (Core, the proof of `lem:numbers-form`): the components
of both classes are filled in, those of the second as relic regions. -/
theorem filledΛ_rLabel (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) {j : ℕ} (hj : j ≤ n) :
    (ℓ.rLabel ρ hLR).filledΛ j = ℓ.filledΛ j ∪ ρ.region := by
  ext x
  simp only [mem_union, mem_filledΛ, mem_rLabel_relics]
  have hreg : x ∈ ρ.region → x ∈ (ℓ.rLabel ρ hLR).Λ j ∨ ∃ r, ((∃ X ∈ ρ.treated \ ρ.first,
      (n, (C.pi n ℓ.ord_le).unionSites X) = r) ∨ r ∈ ℓ.relics ∧ ¬ r.2 ⊆ ρ.region) ∧
        r.1 = j ∧ x ∈ r.2 := fun h ↦ by
    rcases hj.lt_or_eq with hj | rfl
    · rw [rLabel_Λ_of_lt _ _ hj]
      exact .inl (mem_union_right _ h)
    · obtain ⟨X, hX, hx⟩ := ρ.mem_region.1 h
      by_cases hXf : X ∈ ρ.first
      · rw [rLabel_Λ_self]
        exact .inl (mem_union_right _ (ρ.mem_firstRegion.2 ⟨X, hXf, hx⟩))
      · exact .inr ⟨_, .inl ⟨X, mem_sdiff.2 ⟨hX, hXf⟩, rfl⟩, rfl, hx⟩
  constructor
  · rintro (h | ⟨r, ⟨X, hX, rfl⟩ | ⟨hr, -⟩, hrj, hx⟩)
    · rcases hj.lt_or_eq with hj | rfl
      · rw [rLabel_Λ_of_lt _ _ hj, mem_union] at h
        exact h.imp_left .inl
      · rw [rLabel_Λ_self, mem_union] at h
        exact h.imp .inl (ρ.firstRegion_subset_region ·)
    · exact .inr (ρ.unionSites_subset_region (mem_sdiff.1 hX).1 hx)
    · exact .inl (.inr ⟨r, hr, hrj, hx⟩)
  · rintro ((h | ⟨r, hr, hrj, hx⟩) | h)
    · exact .inl (Λ_subset_rLabel_Λ ρ hLR j h)
    · by_cases hrZ : r.2 ⊆ ρ.region
      · exact hreg (hrZ hx)
      · exact .inr ⟨r, .inr ⟨hr, hrZ⟩, hrj, hx⟩
    · exact hreg h

/-! ### The numbers -/

variable {hn : n ≤ C.k}

open Classical in
variable (ℓ) in
/-- **The number `β(i, □)`** (Core, `lem:numbers-form`): the share of `□` in the constant `κ` of the
relic region `(X, i)` with `□ ⊆ X`, "divided equally over the cubes of `𝗌_i` in `X`"; zero if there
is none. -/
def relicShare (κ : ℕ × Finset (Site C.size) → ℝ) (q : C.HistorySlot n hn) : ℝ :=
  ∑ r ∈ ℓ.relics.filter fun r ↦ r.1 = (q.1 : ℕ) + 1 ∧ q.sites ⊆ r.2,
    κ r / #((C.s ((q.1 : ℕ) + 1) q.succ_le).inner r.2)

/-- **The shares of the relic regions add up to their constants.** -/
theorem sum_relicShare (κ : ℕ × Finset (Site C.size) → ℝ) :
    ∑ q : C.HistorySlot n hn, ℓ.relicShare κ q = ∑ r ∈ ℓ.relics, κ r := by
  classical
  simp only [relicShare, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨h1, hrn⟩ := ℓ.relic_scale r hr
  obtain ⟨⟨m, X⟩, rfl⟩ : ∃ r', r' = r := ⟨r, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only at h1; omega⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single ⟨m, hrn⟩ fun i hi ↦ sum_eq_zero fun b _ ↦
    ite_eq_right fun h ↦ hi (Fin.ext (Nat.succ_injective h.1).symm)]
  -- a relic region contains a cube of `𝗌_m`
  obtain ⟨hm, c, l, -, h⟩ := ℓ.relic_box _ hr
  obtain ⟨x, hx⟩ := (ℓ.relic_box _ hr).nonempty
  have hu : (C.s (m + 1) hm).IsUnion X := by
    rw [show X = _ from h]
    exact (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hm)
  have hne : (#((C.s (m + 1) hm).inner X) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_inner.2 (hu x hx)))
  calc
    _ = ∑ b ∈ (C.s (m + 1) hm).inner X, κ (m + 1, X) / #((C.s (m + 1) hm).inner X) := by
      rw [← sum_filter]
      exact sum_congr (Finset.ext fun b ↦ by simp [CubeSystem.HistorySlot.sites]) fun _ _ ↦ rfl
    _ = κ (m + 1, X) := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]

variable {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) (g ε : ℕ → ℝ) (a b : ℝ)
  (κ : ℕ × Finset (Site C.size) → ℝ)

variable (ℓ) in
/-- **The number `e(i, □)` of a label** (Core, `eq:numbers-form`): `ε_i(□; Ω_i, Λ^♮_i) + β(i, □)`,
with the number `ε_i` of the step to the order `i` (`eq:step-numbers`, `stepConstantAt`), for the
couplings `g` and the thresholds `ε` of the orders and the constants `κ` of the relic regions. -/
def numberAt (q : C.HistorySlot n hn) : ℝ :=
  stepConstantAt hG q.succ_le (g q.1) (ε q.1) a b q.2 (ℓ.Ω (q.1 + 1)) (ℓ.filledΛ (q.1 + 1)) +
    ℓ.relicShare κ q

/-- **The numbers of the term of small fields** (Core, `eq:numbers-form`):
`e(i, □; 𝔥_⋆) = ε_i(□; 𝕋, 𝕋)`. -/
theorem numberAt_top (q : C.HistorySlot n hn) : (top C n hn).numberAt hG g ε a b κ q =
    stepConstantAt hG q.succ_le (g q.1) (ε q.1) a b q.2 univ univ := by
  have hq : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  simp [numberAt, relicShare, filledΛ, relicsAt, hq]

/-- **The numbers away from the regions of large fields** (Core, `lem:numbers-form`): "`e(i, □; 𝔥_t)
= e(i, □; 𝔥_⋆)` unless `□^{∼1}` … meets the region `Z_i`". -/
theorem numberAt_eq_of_disjoint_Z {q : C.HistorySlot n hn}
    (h : Disjoint (q.nbhd 1) (ℓ.Z (q.1 + 1))) :
    ℓ.numberAt hG g ε a b κ q = (top C n hn).numberAt hG g ε a b κ q := by
  have hq : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  have hΛ : ∀ x ∈ q.nbhd 1, x ∈ ℓ.Λ (q.1 + 1) := fun x hx ↦
    by_contra fun hx' ↦ disjoint_left.1 h hx (mem_compl.2 hx')
  have hβ : ℓ.relicShare κ q = 0 := by
    refine sum_eq_zero fun r hr ↦ absurd (mem_filter.1 hr) ?_
    rintro ⟨hr, hrq, hqr⟩
    obtain ⟨x, hx⟩ := q.sites_nonempty
    exact disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) (hqr hx)
      (hrq ▸ hΛ x (q.sites_subset_nbhd 1 hx))
  rw [numberAt_top, numberAt, hβ, add_zero]
  refine stepConstantAt_congr hG q.succ_le _ _ a b
    ((ℓ.isUnion_Ω _ hq).of_dvd (C.cells_side_dvd_pi q.succ_le)) isUnion_univ
    ((ℓ.isUnion_filledΛ hq).of_dvd (C.cells_side_dvd_pi q.succ_le)) isUnion_univ
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact iff_of_true (ℓ.Λ_subset_Ω _ (hΛ x hx)) (mem_univ x)
  · exact iff_of_true (ℓ.Λ_subset_filledΛ _ (hΛ x hx)) (mem_univ x)

/-! ### The numbers after a step -/

section Step

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

theorem filledΛ_step_of_le {j : ℕ} (hj : j ≤ n) : (ℓ.step σ hLR).filledΛ j = ℓ.filledΛ j := by
  rw [filledΛ, step_Λ_of_ne _ _ (by omega)]
  rfl

theorem filledΛ_step_succ :
    (ℓ.step σ hLR).filledΛ (n + 1) = (C.r (n + 1) hk).unionSites σ.newΛ := by
  ext x
  rw [mem_filledΛ, step_Λ_succ]
  refine or_iff_left ?_
  rintro ⟨r, hr, hrn, -⟩
  have := (ℓ.relic_scale r hr).2
  omega

/-- **The numbers of the orders `i ≤ n` after a step** are the old ones (Core, the proof of
`lem:numbers-form`, "a step"). -/
theorem numberAt_step_castSucc (q : C.HistorySlot n hk.le) :
    (ℓ.step σ hLR).numberAt (hn := hk) hG g ε a b κ (q.castSucc (hk := hk)) =
      ℓ.numberAt hG g ε a b κ q := by
  have hq : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  change stepConstantAt hG q.succ_le (g q.1) (ε q.1) a b q.2 ((ℓ.step σ hLR).Ω (q.1 + 1))
    ((ℓ.step σ hLR).filledΛ (q.1 + 1)) + ℓ.relicShare κ q = _
  rw [step_Ω_of_ne _ _ (by omega), filledΛ_step_of_le _ _ hq, numberAt]

/-- **The numbers of the order `n + 1` after a step** are `ε_{n+1}(□; Ω_{n+1}, Λ_{n+1})` (Core, the
proof of `lem:numbers-form`, "a step"). -/
theorem numberAt_step_last (c : (C.s (n + 1) hk).Idx) :
    (ℓ.step σ hLR).numberAt hG g ε a b κ (.last hk c) =
      stepConstantAt hG hk (g n) (ε n) a b c ((C.r (n + 1) hk).unionSites σ.region)
        ((C.r (n + 1) hk).unionSites σ.newΛ) := by
  have hβ : (ℓ.step σ hLR).relicShare κ (.last hk c) = 0 := by
    refine sum_eq_zero fun r hr ↦ absurd (mem_filter.1 hr) ?_
    rintro ⟨hr, hrq, -⟩
    have h := (ℓ.relic_scale r hr).2
    have h' : r.1 = n + 1 := hrq
    omega
  rw [numberAt, hβ, add_zero]
  change stepConstantAt hG hk (g n) (ε n) a b c ((ℓ.step σ hLR).Ω (n + 1))
    ((ℓ.step σ hLR).filledΛ (n + 1)) = _
  rw [step_Ω_succ, filledΛ_step_succ]

end Step

/-! ### The numbers after an operation -/

section Operation

variable (ρ : ℓ.RChoice)

/-- **The choice in which all the treated components are of the first class**: its new label is that
of the term "in which the components of `𝒳` are regions of small fields" (Core, the proofs of
`prop:operation-locality` and `lem:numbers-form`). -/
@[simps]
def RChoice.allFirst : ℓ.RChoice where
  treatable := ρ.treatable
  treated := ρ.treated
  first := ρ.treated
  subset_treatable := ρ.subset_treatable
  treated_subset := ρ.treated_subset
  first_subset := Subset.rfl
  isRelicBox X hX := by simp at hX
  distGE := ρ.distGE

variable (hLR : 27 < C.L * C.R n)

open Classical in
/-- **The numbers after an operation** (Core, the proof of `lem:numbers-form`, "an operation"):
those of the label in which all the treated components are regions of small fields, and, for a cube
of a component `Y` of the second class and `i = n`, its share of the constant of `Y`. -/
theorem numberAt_rLabel (q : C.HistorySlot n hn) :
    (ℓ.rLabel ρ hLR).numberAt hG g ε a b κ q =
      (ℓ.rLabel ρ.allFirst hLR).numberAt hG g ε a b κ q +
        ∑ r ∈ ((ρ.treated \ ρ.first).image fun X ↦ (n, (C.pi n ℓ.ord_le).unionSites X)).filter
            fun r ↦ r.1 = (q.1 : ℕ) + 1 ∧ q.sites ⊆ r.2,
          κ r / #((C.s ((q.1 : ℕ) + 1) q.succ_le).inner r.2) := by
  have hq : (q.1 : ℕ) + 1 ≤ n := q.1.isLt
  have hreg : ρ.allFirst.region = ρ.region := rfl
  have hr : (ℓ.rLabel ρ.allFirst hLR).relics = ℓ.relics.filter fun r ↦ ¬ r.2 ⊆ ρ.region := by
    rw [rLabel_relics, hreg]
    simp
  rw [numberAt, numberAt, rLabel_Ω_of_le _ _ hq, rLabel_Ω_of_le _ _ hq, filledΛ_rLabel _ _ hq,
    filledΛ_rLabel _ _ hq, hreg, add_assoc, relicShare, relicShare, hr, rLabel_relics, filter_union,
    sum_union, add_comm (∑ _ ∈ _, _)]
  refine disjoint_left.2 fun r h h' ↦ ?_
  obtain ⟨X, hX, rfl⟩ := mem_image.1 (mem_filter.1 h).1
  exact (mem_filter.1 (mem_filter.1 h').1).2 (ρ.unionSites_subset_region (mem_sdiff.1 hX).1)

end Operation

end Label

/-! ### The term of small fields -/

namespace Density

namespace HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {A : Type}

/-- **The trivial index is that of a term without large fields** (Core, `lem:numbers-form`:
"`𝔥_⋆` is the index of a term, the term of small fields"). -/
def HasSmallFieldTerm {hn : n ≤ C.k} (I : ϱ.HistoryIndexing hn A) : Prop :=
  ∃ t, I.index t = (fun _ ↦ I.trivialMark) ∧ (ϱ.term t).label = Label.top C n hn

namespace HasSmallFieldTerm

theorem initial [CompactSpace G.carrier] (g : ℕ → ℝ) (a : A) :
    (initialIndexing (C := C) (G := G) g A a).HasSmallFieldTerm :=
  ⟨default, funext fun q ↦ q.1.elim0, Label.zero_eq_top _⟩

variable [CompactSpace G.carrier] [NeZero N]

/-- **A step keeps the term of small fields** (Core, the proof of `lem:numbers-form`): the new term
with the trivial index is formed with `Ω_{n+1} = Λ_{n+1} = 𝕋` and `𝖱 = ∅`. -/
theorem step {hk : n < C.k} {I : ϱ.HistoryIndexing hk.le A} (h : I.HasSmallFieldTerm)
    (m : StepMarks A I.trivialMark) {c : DensityConstants C G} (σ : ϱ.StepData c hk) :
    (I.step m σ).HasSmallFieldTerm := by
  obtain ⟨t, ht, hℓ⟩ := h
  have hΛ := Label.noLargeFields_iff_eq_top.2 hℓ
  refine ⟨⟨t, Label.univStepTermIndex hΛ⟩,
    funext (CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q ↦ ?_, fun b ↦ ?_⟩), ?_⟩
  · rw [index_step, stepIndex_castSucc, ht]
    rfl
  · rw [index_step, stepIndex_last, Label.StepTermIndex.answers]
    simpa using m.mark_trivial
  · exact (label_term_step_eq_top_iff ϱ σ _ _).2 ⟨hℓ, rfl⟩

/-- **An operation keeps the term of small fields** (Core, the proof of `lem:numbers-form`): the new
term with the trivial index is formed with `𝒳 = ∅`. -/
theorem operation {hn : n ≤ C.k} {I : ϱ.HistoryIndexing hn A} (h : I.HasSmallFieldTerm)
    {m : OperationMarks A I.trivialMark} {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) {S : ϱ.ComponentSets}
    (hS : ∀ t, S t ⊆ (ϱ.term t).label.smallOldComponents P.toOperationParams) (hF : I.IsFresh m)
    (hJ : ∀ i, i ∈ J) : (HistoryIndexing.operation D hL 𝔫 s c 𝔱 hS hF).HasSmallFieldTerm := by
  obtain ⟨t, ht, hℓ⟩ := h
  have hX : ∀ X, ¬ (ϱ.term t).label.IsSmallOld P.toOperationParams X := fun X hX ↦ by
    have := hX.mem_largeComponents
    rw [Label.largeComponents_eq_empty_of_Z_eq_empty (by rw [hℓ, Label.top_Z le_rfl])] at this
    exact notMem_empty _ this
  refine ⟨⟨⟨t, hJ t⟩, fun _ ↦ 1,
    { choice := .ofSmallOld P.toOperationParams (S t) ∅ ∅ (fun X hX ↦ absurd hX (notMem_empty X))
        (empty_subset _) (empty_subset _)
      treatsSmallOld := fun X hX ↦ absurd hX (notMem_empty X)
      treatable_eq := rfl }⟩, funext fun q ↦ ?_, ?_⟩
  · rw [index_operation, Label.operationIndex_of_forall_not fun X h _ ↦
      absurd (Label.mem_smallOldComponents.1 (hS t h)) (hX X), ht]
    rfl
  · exact label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 hℓ _ _

end HasSmallFieldTerm

end HistoryIndexing

end Density

end WilsonLoop

end CoreLean
