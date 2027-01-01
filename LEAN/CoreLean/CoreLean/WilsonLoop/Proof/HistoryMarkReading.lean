module

public import CoreLean.WilsonLoop.Proof.TwinBirthMap

/-!
# Reading treatments from the final history

For the twin in [WL] `lem:matched-decomposition`, `birthExceptions` records exactly the
second-class answers at birth among the operations omitted by the twin. The answers of
one operation give the bounds needed to skip it, even when the final history has further
actions at the same site (Core `lem:operation-gluing`, Supplement `S-def:matched-terms`(iii)).

* `RecordsYoungRegions` tracks the scale-one field or relic of a surviving young region.
* `RetainsWindow` tracks the components joined to a remaining mark at the next step.
  Condition (iv) prevents any later treatment in the window from separating them.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.CubeSystem

open Cubes CubeGrid Density

variable {C : CubeSystem} {n i : ℕ} {hn : n ≤ C.k} {hi : i ≤ C.k}
  {𝔥 : C.HistorySlot n hn → HistoryMark} {O : Set ℕ}

/-- The sites where a skipped treatment adds to `Ω_j` at birth (Core, after
`lem:r-integrals`). A left component makes no change and the first class is born later. -/
def birthExceptions (𝔥 : C.HistorySlot n hn → HistoryMark) (O : Set ℕ) (j : ℕ) :
    Set (Site C.size) :=
  {x | j ∈ O ∧ birthMap 𝔥 O x = j ∧
    (markAt 𝔥 j x).2.map (fun o ↦ (o.1, o.2.1)) = some (true, false)}

@[simp]
theorem mem_birthExceptions {x : Site C.size} :
    x ∈ birthExceptions 𝔥 O i ↔ i ∈ O ∧ birthMap 𝔥 O x = i ∧
      (markAt 𝔥 i x).2.map (fun o ↦ (o.1, o.2.1)) = some (true, false) := Iff.rfl

/-- A site with a remaining mark belongs to a recorded birth region
(Core `def:treated-components`(iv)). -/
theorem exists_birthRegion_of_isRemaining (hin : i ≤ n) {x : Site C.size}
    (h : OperationMarks.historyMark.IsRemaining (markAt 𝔥 i x)) :
    ∃ Y, BirthRegion 𝔥 i Y ∧ x ∈ Y := by
  cases i with
  | zero =>
    rw [markAt_zero] at h
    exact absurd h (OperationMarks.not_isRemaining_of_mem_plain
      OperationMarks.historyMark.trivial_mem)
  | succ j =>
    let q : C.HistorySlot n hn := ⟨⟨j, hin⟩, (C.s (j + 1) (hin.trans hn)).cubeOf x⟩
    have hxq : x ∈ q.sites := mem_sites_cubeOf x
    have hq : (q.1 : ℕ) + 1 = j + 1 := rfl
    rw [markAt_of_mem hq hxq] at h
    obtain ⟨c, hc⟩ := q.exists_sites_subset (hj := hin.trans hn) hq
    have hc' : c ∈ C.remainingCubes .historyMark 𝔥 (j + 1) (hin.trans hn) :=
      mem_remainingCubes.2 ⟨q, hq, hc, h⟩
    obtain ⟨Y, hY, hcY⟩ := exists_mem_touchComponents hc'
    refine ⟨_, .inr ⟨_, Y, hY, rfl⟩, mem_unionSites.2 ?_⟩
    rwa [mem_sites.1 (hc hxq)]

/-- Read a skipped operation from the final marks. Every marked component is born at
or after this order, strictly after for the first class ([WL] `lem:matched-decomposition`). -/
theorem birthMap_of_operationIndex {ℓ : Label C i} {P : OperationParams}
    {S : Finset (Finset (C.pi i hi).Idx)} (hS : S ⊆ ℓ.smallOldComponents P)
    {𝔤 : C.HistorySlot i hi → HistoryMark} (hp : OperationMarks.historyMark.PlainAt 𝔤)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) (hin : i ≤ n) (ho : i ∈ O)
    (he : markAt (ℓ.operationIndex .historyMark 𝔤 p) i = markAt 𝔥 i)
    (X : Finset (C.pi i hi).Idx) (hX : X ∈ S) (x : Site C.size)
    (hx : x ∈ (C.pi i hi).unionSites X) :
    i < birthMap 𝔥 O x ∨ birthMap 𝔥 O x = i ∧ X ∉ p.2.choice.first ∧
      (X ∈ p.2.choice.treated → x ∈ birthExceptions 𝔥 O i) := by
  have hu := Label.mem_smallOldComponents.1 (hS hX)
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hi hu.one_le x
  have hm : markAt 𝔥 i x = OperationMarks.historyMark.mark (𝔤 q)
      (Label.operationAnswers p X) := by
    rw [← he, markAt_of_mem hq hxq, Label.operationIndex_of_mem hS hq hX
      ((q.sites_subset_iff_of_mem hxq hu.isUnion_r).2 hx)]
  by_cases hf : X ∈ p.2.choice.first
  · have hx' : x ∈ firstSites 𝔥 i := by
      rwa [mem_firstSites, hm, Label.isFirstClass_operationAnswers_iff (hp q hq)]
    have hE : BirthRegion 𝔥 i (firstSites 𝔥 i) := .inl rfl
    have := hE.birthOrder_le_birthMap hin ho hx'
    rw [birthOrder_firstSites] at this
    exact .inl this
  have hrem : OperationMarks.historyMark.IsRemaining (markAt 𝔥 i x) := by
    rw [hm, OperationMarks.isRemaining_mark_iff (hp q hq)]
    exact decide_eq_false hf
  obtain ⟨Y, hY, hxY⟩ := exists_birthRegion_of_isRemaining hin hrem
  rcases (le_birthOrder.trans (hY.birthOrder_le_birthMap hin ho hxY)).eq_or_lt with heq | hlt
  · refine .inr ⟨heq.symm, hf, fun ht ↦ mem_birthExceptions.2 ⟨ho, heq.symm, ?_⟩⟩
    rw [hm]
    change some (decide (X ∈ p.2.choice.treated), decide (X ∈ p.2.choice.first)) = _
    simp [ht, hf]
  exact .inl hlt

/-- The last step answers of a fresh term recover its region of large fields
(Core `lem:step-gluing`). -/
theorem stepSites_stepOptIndex {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {ϱ : Density C G i} {hk : i < C.k} {𝔤 : ϱ.TermMarks hk.le} {c : DensityConstants C G}
    (σ : Option (ϱ.StepData c hk)) (a : ℝ) (t : ((ϱ.stepOpt σ).mulFactor a).Index) :
    stepSites (stepOptIndex .historyMark 𝔤 a σ t) (i + 1) =
      (((ϱ.stepOpt σ).mulFactor a).term t).label.Z (i + 1) := by
  cases σ with
  | none => exact t.elim
  | some σ =>
    obtain ⟨j, p⟩ := t
    rw [label_term_mulFactor_stepOpt_some, Label.Z, Label.step_Λ_succ,
      Label.StepTermIndex.newΛ_choice, ← unionSites_compl]
    exact stepSites_index p (𝔤 j)

variable {j : ℕ} {y : Site C.size}

/-- The order and the remaining answer at an exceptional site (Core `lem:operation-gluing`). -/
theorem remaining_of_mem_birthExceptions (hy : y ∈ birthExceptions 𝔥 O j) :
    j ≤ n ∧ OperationMarks.historyMark.IsRemaining (markAt 𝔥 j y) := by
  have he := (mem_birthExceptions.1 hy).2.2
  constructor
  · by_contra! h
    cases j with
    | zero => omega
    | succ j => rw [markAt_succ_of_le (Nat.le_of_lt_succ h)] at he; contradiction
  · generalize markAt 𝔥 j y = a at he ⊢
    rcases a with ⟨b, _ | o⟩
    · contradiction
    · exact (OperationMarks.isRemaining_mark_iff (StepMarks.historyMark_mem_plain b)
        (o := o)).2 (congrArg Prod.snd (Option.some.inj he))

/-- The remaining cubes are read pointwise from the marks (Core `def:treated-components`(iv)). -/
theorem mem_remainingCubes_iff_markAt {hj : j ≤ C.k} {c : (C.r j hj).Idx} :
    c ∈ C.remainingCubes .historyMark 𝔥 j hj ↔
      ∃ y ∈ (C.r j hj).sites c, OperationMarks.historyMark.IsRemaining (markAt 𝔥 j y) := by
  constructor
  · intro hc
    obtain ⟨q, hq, hqc, hr⟩ := mem_remainingCubes.1 hc
    obtain ⟨x, hx⟩ := q.sites_nonempty
    exact ⟨x, hqc hx, by rwa [markAt_of_mem hq hx]⟩
  · rintro ⟨x, hx, hr⟩
    cases j with
    | zero =>
      rw [markAt_zero] at hr
      exact absurd hr
        (OperationMarks.not_isRemaining_of_mem_plain OperationMarks.historyMark.trivial_mem)
    | succ j =>
      by_cases h : j < n
      · let q : C.HistorySlot n hn := ⟨⟨j, h⟩, (C.s (j + 1) hj).cubeOf x⟩
        have hxq : x ∈ q.sites := mem_sites_cubeOf x
        have hq : (q.1 : ℕ) + 1 = j + 1 := rfl
        obtain ⟨d, hd⟩ := q.exists_sites_subset (hj := hj) hq
        have : d = c := (mem_sites.1 (hd hxq)).symm.trans (mem_sites.1 hx)
        subst d
        rw [markAt_of_mem hq hxq] at hr
        exact mem_remainingCubes.2 ⟨q, hq, hd, hr⟩
      rw [markAt_succ_of_le (le_of_not_gt h)] at hr
      exact absurd hr
        (OperationMarks.not_isRemaining_of_mem_plain OperationMarks.historyMark.trivial_mem)

/-- The marks read at sites determine the remaining cubes (Core `def:treated-components`(iv)). -/
theorem remainingCubes_congr {hj : j ≤ C.k} {𝔤 : C.HistorySlot i hi → HistoryMark}
    (he : markAt 𝔥 j = markAt 𝔤 j) :
    C.remainingCubes .historyMark 𝔥 j hj = C.remainingCubes .historyMark 𝔤 j hj := by
  ext c
  rw [mem_remainingCubes_iff_markAt, mem_remainingCubes_iff_markAt, he]

variable {P : ℕ → OperationParams} {ℓ : Label C n}

/-- Earlier first-class answers are unchanged (Core `lem:operation-gluing`). -/
theorem firstSites_operationIndex_of_lt {Q : OperationParams}
    {S : Finset (Finset (C.pi n hn).Idx)} (p : ℓ.Orientations S × ℓ.SmallOldChoice Q S)
    (hj : j < n) :
    firstSites (ℓ.operationIndex .historyMark 𝔥 p) j = firstSites 𝔥 j := by
  ext x
  rw [mem_firstSites, mem_firstSites]
  cases j with
  | zero => simp
  | succ j =>
    rw [markAt_succ_of_lt (Nat.lt_of_succ_lt hj), markAt_succ_of_lt (Nat.lt_of_succ_lt hj),
      Label.operationIndex_of_forall_not fun _ _ hq ↦ (hj.ne hq).elim]

private theorem unionSites_subset_Z_sdiff_firstRegion {Q : OperationParams}
    {S : Finset (Finset (C.pi n hn).Idx)} (p : ℓ.SmallOldChoice Q S)
    {X : Finset (C.pi n hn).Idx} (hu : ℓ.IsSmallOld Q X) (hf : X ∉ p.choice.first) :
    (C.pi n hn).unionSites X ⊆ ℓ.Z n \ p.choice.firstRegion := by
  intro x hx
  refine mem_sdiff.2 ⟨hu.unionSites_subset_Z hx, fun hx' ↦ ?_⟩
  obtain ⟨W, hw, hxw⟩ := p.choice.mem_firstRegion.1 hx'
  exact hf ((hu.eq_of_mem (p.treatsSmallOld W (p.choice.first_subset hw)) hx hxw).symm ▸ hw)

private theorem mem_rLabel_Z_of_notMem_region (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) (hx : y ∈ ℓ.Z i) (hy : y ∉ ρ.region) :
    y ∈ (ℓ.rLabel ρ hLR).Z i := by
  exact mem_compl.2 fun hΛ ↦ mem_compl.1 hx
    (((Label.rLabel_agreeIn _ _).mem_Λ_iff (mem_compl.2 hy) _).1 hΛ)

/-- A surviving region of old order one retains its scale-one field or its relic
([WL] `lem:matched-decomposition`, Core `def:treated-components`, `lem:r-integrals`). -/
def RecordsYoungRegions (P : ℕ → OperationParams) (𝔥 : C.HistorySlot n hn → HistoryMark)
    (ℓ : Label C n) : Prop :=
  ∀ j ≤ n, (P j).oldOrder j < 2 → ∀ E, BirthRegion 𝔥 j E → ∀ y ∈ E, y ∈ ℓ.Z j →
    C.IsRelicBox j E ∧ E ⊆ ℓ.Z j ∧ ((ℓ.Z 1 ∩ E).Nonempty ∨ (j, E) ∈ ℓ.relics)

/-- A step keeps all earlier large fields and relics. Its own answers are plain
(Core `lem:step-gluing`). -/
theorem RecordsYoungRegions.step {hk : n < C.k} {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    (h : RecordsYoungRegions P 𝔥 ℓ) (q : ℓ.StepTermIndex hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    RecordsYoungRegions P (q.index .historyMark 𝔥) (ℓ.step q.choice hLR) := by
  intro j hj ho E hE y hy hz
  have hj' : j ≤ n := by
    by_contra! hlt
    obtain rfl := le_antisymm hj hlt
    rcases hE with rfl | ⟨_, Y, hY, -⟩
    · let r : C.HistorySlot (n + 1) hk :=
        HistorySlot.last hk ((C.s (n + 1) hk).cubeOf y)
      have hyr : y ∈ r.sites := mem_sites_cubeOf y
      rw [mem_firstSites, markAt_of_mem (j := n + 1) (q := r) rfl hyr] at hy
      dsimp only [r] at hy
      rw [q.index_last] at hy
      exact OperationMarks.not_isFirstClass_of_mem_plain (StepMarks.historyMark_mem_plain _) hy
    · rw [Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain,
        remainingCubes_of_lt n.lt_succ_self] at hY
      obtain ⟨c, hc, -⟩ := mem_touchComponents.1 hY
      exact notMem_empty c hc
  have he : BirthRegion 𝔥 j E := by
    simpa only [BirthRegion, firstSites_castSucc (q.index_castSucc .historyMark 𝔥) hj',
      Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain] using hE
  rw [Label.step_Z_of_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le hj'))] at hz ⊢
  have hn' : 1 ≠ n + 1 := by
    rintro e
    have : j = 0 := by omega
    simp [this] at hz
  rw [Label.step_Z_of_ne _ _ hn']
  exact h j hj' ho E he y hy hz

/-- A later treatment erases a whole surviving box or misses it. A new box left
untreated contains a scale-one field, and one treated in the second class is a relic
(Core `def:treated-components`, the new label after `lem:r-integrals`). -/
theorem RecordsYoungRegions.operation (h : RecordsYoungRegions P 𝔥 ℓ)
    {S : Finset (Finset (C.pi n hn).Idx)} (hS : S ⊆ ℓ.smallOldComponents (P n))
    (hp : OperationMarks.historyMark.PlainAt 𝔥)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice (P n) S) (hLR : 27 < C.L * C.R n) :
    RecordsYoungRegions P (ℓ.operationIndex .historyMark 𝔥 p)
      (ℓ.rLabel p.2.choice hLR) := by
  intro j hj ho E hE y hy hz
  rcases hj.eq_or_lt with rfl | hj
  · rw [Label.rLabel_Z_self] at hz ⊢
    rcases hE with rfl | ⟨_, Y, hY, rfl⟩
    · rw [firstSites_operationIndex hS hp] at hy
      exact ((mem_sdiff.1 hz).2 hy).elim
    obtain ⟨X, hX, hf, rfl⟩ :=
      (Label.mem_touchComponents_remainingCubes_operationIndex hS hp).1 hY
    have hu := Label.mem_smallOldComponents.1 (hS hX)
    rw [hu.unionSites_cover]
    refine ⟨hu.isRelicBox, unionSites_subset_Z_sdiff_firstRegion p.2 hu hf, ?_⟩
    by_cases ht : X ∈ p.2.choice.treated
    · exact .inr ((Label.mem_rLabel_relics _ _).2 (.inl ⟨X, mem_sdiff.2 ⟨ht, hf⟩, rfl⟩))
    have h1 := Nat.le_of_lt_succ ho
    obtain ⟨x, hx⟩ := hu.inter_Z_nonempty h1 hu.one_le
    refine .inl ⟨x, mem_inter.2 ⟨?_, (mem_inter.1 hx).2⟩⟩
    apply mem_rLabel_Z_of_notMem_region _ _ (mem_inter.1 hx).1
    intro hr
    obtain ⟨W, hw, hxw⟩ := p.2.choice.mem_region.1 hr
    exact ht ((hu.eq_of_mem (p.2.treatsSmallOld W hw) (mem_inter.1 hx).2 hxw).symm ▸ hw)
  simp only [BirthRegion, firstSites_operationIndex_of_lt p hj,
    Label.remainingCubes_operationIndex_of_lt hj] at hE
  have hz' := Label.rLabel_Z_subset _ _ j hz
  obtain ⟨hb, hs, hr⟩ := h j hj.le ho E hE y hy hz'
  have hnot : y ∉ p.2.choice.region := fun hy' ↦ mem_compl.1 hz
    (by rw [Label.rLabel_Λ_of_lt _ _ hj]; exact mem_union_right _ hy')
  have hd := (p.2.choice.subset_or_disjoint_region hb.isDinfPreconnected
    (hs.trans (ℓ.Z_mono hj.le))).resolve_left (fun hsub ↦ hnot (hsub hy))
  have keep : ∀ {i x}, x ∈ E → x ∈ ℓ.Z i → x ∈ (ℓ.rLabel p.2.choice hLR).Z i :=
    fun {_ _} hx hxi ↦ mem_rLabel_Z_of_notMem_region _ _ hxi (disjoint_left.1 hd hx)
  refine ⟨hb, fun x hx ↦ keep hx (hs hx), hr.imp ?_ ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hz, he⟩ := mem_inter.1 hx
    exact ⟨x, mem_inter.2 ⟨keep he hz, he⟩⟩
  · exact fun hr ↦ (Label.mem_rLabel_relics _ _).2 (.inr ⟨hr, fun hs ↦ hnot (hs hy)⟩)

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

private theorem recordsYoungRegions_stepOpt {ϱ : Density C G n} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ t, RecordsYoungRegions P (𝔥 t) (ϱ.term t).label)
    {c : DensityConstants C G} (σ : Option (ϱ.StepData c hk)) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    RecordsYoungRegions P (stepOptIndex .historyMark 𝔥 a σ i)
      (((ϱ.stepOpt σ).mulFactor a).term i).label := by
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    rw [label_term_mulFactor_stepOpt_some]
    exact (h t).step q _

/-- Read the surviving young regions of every term (Core `lem:operation-gluing`,
[WL] `lem:matched-decomposition`). -/
theorem _root_.CoreLean.WilsonLoop.RunData.recordsYoungRegions_run (𝔇 : RunData C G)
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index),
      RecordsYoungRegions (fun j ↦ (𝔇.op j).toOperationParams) (𝔇.runMarks f₀ a n hn t)
        ((𝔇.run f₀ a n hn).term t).label := by
  intro n hn
  induction n with
  | zero =>
    intro t j hj _ _ _ y _ hz
    rw [Nat.le_zero.1 hj, Label.Z_zero] at hz
    exact (notMem_empty y hz).elim
  | succ n ih =>
    rintro ⟨⟨i, _⟩, p⟩
    have hf := recordsYoungRegions_stepOpt (ih (Nat.le_of_succ_le hn))
      (𝔇.stepData (𝔇.runForm f₀ a n _) hn) (a n) i
    exact hf.operation (Density.markedOldComponents_subset i)
      (plainAt_stepOptIndex StepMarks.historyMark_mem_plain _ _) p (C.lt_L_mul_R_of_le_L 𝔇.hL _)



/-- What survives of the marks in the window starting at `H` (Core
`def:treated-components`(iv)). A remaining component protects the whole component
it meets at the next step, including that component's other predecessors. -/
def RetainsWindow (H : ℕ) (𝔥 : C.HistorySlot n hn → HistoryMark) (ℓ : Label C n) : Prop :=
  ∀ j (hj : j ≤ n), H ≤ j →
    ℓ.Z j ⊆ stepSites 𝔥 j \ firstSites 𝔥 j ∧
    (C.r j (hj.trans hn)).unionSites (C.remainingCubes .historyMark 𝔥 j (hj.trans hn)) ⊆ ℓ.Z j ∧
    ∀ (hlt : j < n) (A : Finset (C.r (j + 1) (hlt.trans_le hn)).Idx),
      A ∈ touchComponents ((C.r (j + 1) (hlt.trans_le hn)).meeting (stepSites 𝔥 (j + 1))) →
      ¬Disjoint ((C.r (j + 1) (hlt.trans_le hn)).unionSites A)
        ((C.r j (hj.trans hn)).unionSites (C.remainingCubes .historyMark 𝔥 j (hj.trans hn))) →
      (C.r (j + 1) (hlt.trans_le hn)).unionSites A ⊆ ℓ.Z (j + 1) ∧
      (stepSites 𝔥 j \ firstSites 𝔥 j) ∩
        (C.r (j + 1) (hlt.trans_le hn)).unionSites A ⊆ ℓ.Z j

variable {H : ℕ}

/-- A fresh step preserves the window. Its new components see every surviving
predecessor before the operation (Core `def:treated-components`(iv)). -/
theorem retainsWindow_stepOpt {ϱ : Density C G n} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ t, RetainsWindow H (𝔥 t) (ϱ.term t).label)
    (hZ : ∀ t, stepSites (𝔥 t) n \ firstSites (𝔥 t) n = (ϱ.term t).label.Z n)
    {c : DensityConstants C G} (σ : Option (ϱ.StepData c hk)) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    RetainsWindow H (stepOptIndex .historyMark 𝔥 a σ i)
      (((ϱ.stepOpt σ).mulFactor a).term i).label := by
  have hs := stepSites_stepOptIndex (𝔤 := 𝔥) σ a i
  have hp := plainAt_stepOptIndex (𝔥 := 𝔥) (a := a) StepMarks.historyMark_mem_plain σ i
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    rw [label_term_mulFactor_stepOpt_some] at hs ⊢
    change stepSites (q.index .historyMark (𝔥 t)) (n + 1) = _ at hs
    change RetainsWindow H (q.index .historyMark (𝔥 t)) _
    intro j hj hh
    have hc := q.index_castSucc .historyMark (𝔥 t)
    rcases hj.eq_or_lt with rfl | hj
    · refine ⟨?_, ?_, fun hlt ↦ (lt_irrefl _ hlt).elim⟩
      · intro x hx
        refine mem_sdiff.2 ⟨hs.symm ▸ hx, fun hf ↦ ?_⟩
        obtain ⟨r, hr, hxr⟩ := C.exists_slot_of_site hk (Nat.succ_pos n) x
        rw [mem_firstSites, markAt_of_mem hr hxr] at hf
        exact OperationMarks.not_isFirstClass_of_mem_plain (hp r hr) hf
      · rw [Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain,
          remainingCubes_of_lt n.lt_succ_self]
        simp
    have hj' := Nat.le_of_lt_succ hj
    rw [Label.step_Z_of_ne _ _ hj.ne, stepSites_castSucc hc hj', firstSites_castSucc hc hj',
      Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain]
    obtain ⟨hsub, hrem, hf⟩ := h t j hj' hh
    refine ⟨hsub, hrem, fun _ A hA hmeet ↦ ?_⟩
    rcases hj'.eq_or_lt with rfl | hlt
    · rw [hs] at hA
      have hu : (C.r j.succ hk).IsUnion ((ϱ.term t).label.step q.choice
          (σ.setting t).hLR |>.Z (j + 1)) := by
        rw [Label.Z, Label.step_Λ_succ]
        exact (isUnion_unionSites _).compl
      rw [hu.meeting_eq_inner] at hA
      exact ⟨(unionSites_mono (subset_of_mem_touchComponents hA)).trans
        hu.unionSites_inner.subset, inter_subset_left.trans (hZ t).subset⟩
    rw [stepSites_castSucc hc hlt] at hA
    rw [Label.step_Z_of_ne _ _ (Nat.succ_lt_succ hlt).ne]
    exact hf hlt A hA hmeet

/-- No component marked for treatment can meet a remaining mark in the window
(Core `def:treated-components`(iv)). -/
theorem disjoint_remainingCubes {Q : OperationParams} {X : Finset (C.pi n hn).Idx}
    (hX : X ∈ ℓ.markedOldComponents .historyMark Q 𝔥)
    (hj : j < n) (hQ : Q.oldOrder n ≤ j) :
    Disjoint ((C.pi n hn).unionSites X) ((C.r j (hj.le.trans hn)).unionSites
      (C.remainingCubes .historyMark 𝔥 j (hj.le.trans hn))) := by
  obtain ⟨hu, hm⟩ := Label.mem_markedOldComponents.1 hX
  refine disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨q, hq, hqx, hr⟩ := mem_remainingCubes.1 (mem_unionSites.1 hx')
  subst j
  exact hm q (hqx.trans (hu.isUnion_r.of_dvd (C.r_side_dvd_r_of_le hj.le hn) x hx))
    hQ hj hr

/-- The operation keeps the surviving components in its window (Core
`def:treated-components`(iv), the new label after `lem:r-integrals`). -/
theorem RetainsWindow.operation {Q : OperationParams} (h : RetainsWindow H 𝔥 ℓ)
    (hH : Q.IsActive C n → Q.oldOrder n ≤ H)
    (hp : OperationMarks.historyMark.PlainAt 𝔥)
    (p : ℓ.Orientations (ℓ.markedOldComponents .historyMark Q 𝔥) ×
      ℓ.SmallOldChoice Q (ℓ.markedOldComponents .historyMark Q 𝔥))
    (hLR : 27 < C.L * C.R n) :
    RetainsWindow H (ℓ.operationIndex .historyMark 𝔥 p) (ℓ.rLabel p.2.choice hLR) := by
  intro j hj hh
  rcases hj.eq_or_lt with rfl | hj
  · rw [Label.rLabel_Z_self, firstSites_operationIndex Label.markedOldComponents_subset hp,
      stepSites_operationIndex]
    refine ⟨sdiff_subset_sdiff ((h _ le_rfl hh).1.trans sdiff_subset) Subset.rfl, ?_,
      fun hlt ↦ (lt_irrefl _ hlt).elim⟩
    intro x hx
    obtain ⟨X, hX, hf, hxX⟩ :=
      (Label.mem_remainingCubes_operationIndex Label.markedOldComponents_subset hp).1
        (mem_unionSites.1 hx)
    have hu := (Label.mem_markedOldComponents.1 hX).1
    have hx' := hu.unionSites_cover ▸ mem_unionSites.2 hxX
    exact unionSites_subset_Z_sdiff_firstRegion p.2 hu hf hx'
  rw [firstSites_operationIndex_of_lt p hj, stepSites_operationIndex, stepSites_operationIndex,
    Label.remainingCubes_operationIndex_of_lt hj]
  obtain ⟨hsub, hrem, hf⟩ := h j hj.le hh
  let R := (C.r j (hj.le.trans hn)).unionSites (C.remainingCubes .historyMark 𝔥 j _)
  have hd : Disjoint p.2.choice.region R := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨X, hX, hxX⟩ := p.2.choice.mem_region.1 hx
    exact disjoint_left.1 (disjoint_remainingCubes (p.2.treated_subset hX) hj
      ((hH (p.2.treatsSmallOld X hX).isActive).trans hh)) hxX hx'
  have keep : ∀ {i x}, x ∈ ℓ.Z i → x ∉ p.2.choice.region → x ∈ (ℓ.rLabel p.2.choice hLR).Z i :=
    fun {_ _} ↦ mem_rLabel_Z_of_notMem_region _ _
  refine ⟨(Label.rLabel_Z_subset _ _ _).trans hsub,
    fun _ hx ↦ keep (hrem hx) (disjoint_left.1 hd.symm hx), ?_⟩
  intro _ A hA hm
  obtain ⟨hz, hs⟩ := hf hj A hA hm
  have ha : Disjoint ((C.r (j + 1) (hj.trans_le hn)).unionSites A) p.2.choice.region := by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨X, hX, hxX⟩ := p.2.choice.mem_region.1 hx'
    have hAX := (p.2.treatsSmallOld X hX).unionSites_subset_of_isTouchConn
      (C.r_side_dvd_r_of_le hj hn) (isTouchConn_of_mem_touchComponents hA)
      (hz.trans (ℓ.Z_mono hj)) (not_disjoint_iff.2 ⟨x, hx, hxX⟩)
    exact hm (hd.mono_left (hAX.trans (p.2.choice.unionSites_subset_region hX)))
  exact ⟨fun _ hx ↦ keep (hz hx) (disjoint_left.1 ha hx),
    fun _ hx ↦ keep (hs hx) (disjoint_left.1 ha (mem_inter.1 hx).2)⟩

/-- The window is retained in every prefix whose active old orders are bounded by
`H` ([WL] `lem:matched-decomposition`, Core `def:treated-components`(iv)). -/
theorem _root_.CoreLean.WilsonLoop.RunData.retainsWindow_run (𝔇 : RunData C G)
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ C.k),
      (∀ j ≤ n, (𝔇.op j).IsActive C j → (𝔇.op j).oldOrder j ≤ H) →
      ∀ t, RetainsWindow H (𝔇.runMarks f₀ a n hn t) ((𝔇.run f₀ a n hn).term t).label := by
  intro n hn
  induction n with
  | zero =>
    intro _ t j hj hh
    obtain rfl := Nat.le_zero.1 hj
    refine ⟨by simp, remainingMarksIn_zero 0 _ hh, fun h ↦ (lt_irrefl _ h).elim⟩
  | succ n ih =>
    rintro hh ⟨⟨i, _⟩, p⟩
    have hf := retainsWindow_stepOpt (ih (Nat.le_of_succ_le hn)
      (fun j hj ↦ hh j (hj.trans n.le_succ)))
      (fun t ↦ (𝔇.recordsBirths_run f₀ a n _ t).last)
      (𝔇.stepData (𝔇.runForm f₀ a n _) hn) (a n) i
    exact hf.operation (hh _ le_rfl)
      (plainAt_stepOptIndex StepMarks.historyMark_mem_plain _ _) p (C.lt_L_mul_R_of_le_L 𝔇.hL _)

end CoreLean.WilsonLoop.CubeSystem
