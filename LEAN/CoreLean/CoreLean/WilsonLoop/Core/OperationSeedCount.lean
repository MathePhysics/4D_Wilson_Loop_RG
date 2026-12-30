module

public import CoreLean.WilsonLoop.Core.SummedFactors
public import CoreLean.WilsonLoop.Core.OperationSeedConditions
public import CoreLean.WilsonLoop.Core.OperationSeedMeasurable

/-!
# Summing the chain weights inside a seed

Core (`BALABAN_CORE.tex`), `lem:operation-seeds`(iii), `prop:summed-factors`.
We keep the original term of each history. At a step record the region of the
parent inside the component and all the new marks there. At the preceding order
this region is a union of whole components. The estimate therefore iterates,
without comparing relic suprema on different history sets.
-/

@[expose] public section

open Finset
open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {hk : n < C.k}

namespace Label

/-- A union of whole components of the large field region. -/
def SeedSlice (ℓ : Label C n) (S : Finset (Site C.size)) : Prop :=
  S ⊆ ℓ.Z n ∧ ∀ X : ℓ.largeComponents, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X.1,
    x ∈ S → (C.pi n ℓ.ord_le).unionSites X.1 ⊆ S

/-- Product over the components of a slice in `lem:operation-seeds`(iii). -/
def seedProduct {ℓ : Label C n} (S : Finset (Site C.size)) (W : ℓ.largeComponents → ℝ≥0∞) :=
  ∏ X : ℓ.largeComponents with (C.pi n ℓ.ord_le).unionSites X.1 ⊆ S, W X

variable {ℓ : Label C n} {ℓ' : Label C (n + 1)} {S : Finset (Site C.size)}

theorem SeedSlice.parent (h : ℓ'.SeedSlice S) (hz : ℓ.Z n ⊆ ℓ'.Z (n + 1)) :
    ℓ.SeedSlice (ℓ.Z n ∩ S) := by
  obtain ⟨g, hg⟩ := exists_component_map n.le_succ hz
  refine ⟨inter_subset_left, fun X x hx hs ↦ subset_inter (unionSites_subset_Z_of_mem_largeComponents X.2) ?_⟩
  have hX := (hg X (g X)).2 rfl
  exact hX.trans (h.2 _ x (hX hx) (mem_inter.1 hs).2)

/-- Collecting the products of the old components inside the new ones. -/
theorem SeedSlice.prod_parent (h : ℓ'.SeedSlice S) (hz : ℓ.Z n ⊆ ℓ'.Z (n + 1))
    (W : ℓ.largeComponents → ℝ≥0∞) :
    seedProduct S (fun X : ℓ'.largeComponents ↦
      seedProduct ((C.pi (n + 1) ℓ'.ord_le).unionSites X.1) W) =
    seedProduct (ℓ.Z n ∩ S) W := by
  obtain ⟨g, hg⟩ := exists_component_map n.le_succ hz
  have hiff (Z : ℓ.largeComponents) :
      (C.pi n ℓ.ord_le).unionSites Z.1 ⊆ ℓ.Z n ∩ S ↔
      (C.pi (n + 1) ℓ'.ord_le).unionSites (g Z).1 ⊆ S := by
    have hx := (hg Z (g Z)).2 rfl
    refine ⟨fun hZ ↦ ?_, fun hs ↦ subset_inter (unionSites_subset_Z_of_mem_largeComponents Z.2)
      (hx.trans hs)⟩
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Z.2
    have hm : (C.pi n ℓ.ord_le).centre c ∈ (C.pi n ℓ.ord_le).unionSites Z.1 :=
      mem_unionSites.2 (by rwa [cubeOf_centre])
    exact h.2 _ _ (hx hm) (mem_inter.1 (hZ hm)).2
  unfold seedProduct
  rw [← prod_fiberwise_of_maps_to (g := g)
    (t := univ.filter fun X : ℓ'.largeComponents ↦
      (C.pi (n + 1) ℓ'.ord_le).unionSites X.1 ⊆ S)
    (fun Z hZ ↦ (mem_filter_univ _).2 ((hiff Z).1 (mem_filter.1 hZ).2))]
  refine prod_congr rfl fun X hX ↦ prod_congr ?_ fun _ _ ↦ rfl
  ext Z
  simp only [mem_filter, mem_univ, true_and, hg, hiff]
  exact ⟨fun e ↦ ⟨e.symm ▸ (mem_filter.1 hX).2, e⟩, And.right⟩

theorem SeedSlice.card_le {U : Finset (C.r n hn).Idx} (h : ℓ.SeedSlice ((C.r n hn).unionSites U)) :
    #U ≤ ∑ X : ℓ.largeComponents with (C.pi n hn).unionSites X.1 ⊆ (C.r n hn).unionSites U,
      #(cover (C.pi n hn) (C.r n hn) X.1) := by
  refine (card_le_card ?_).trans (card_biUnion_le (t := fun X : ℓ.largeComponents ↦
    cover (C.pi n hn) (C.r n hn) X.1))
  intro c hc
  have hx : (C.r n hn).centre c ∈ (C.r n hn).unionSites U :=
    mem_unionSites.2 (by rwa [cubeOf_centre])
  have hm := mem_unionSites_compAt (h.1 hx)
  exact mem_biUnion.2 ⟨⟨_, compAt_mem_largeComponents (h.1 hx)⟩,
    (mem_filter_univ _).2 (h.2 _ _ hm hx), mem_cover.2 ⟨_, mem_unionSites.1 hm,
      by rw [parent_cubeOf (C.pi_side_dvd_r hn), cubeOf_centre]⟩⟩

end Label

namespace StepFrame

variable {Φ : StepFrame C G} {K : StepConsts G} {a x : ℝ}
  {ϱ : IndexedDensity C G n hk.le} {ϱ' ϱ'' : IndexedDensity C G (n + 1) hk}
  {W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞}

/-- The sum over distinct restrictions of histories to a fixed union of components. -/
def SeedSummable (ρ : IndexedDensity C G n hn)
    (w : ∀ i : ρ.density.Index, (ρ.density.term i).label.largeComponents → ℝ≥0∞) : Prop :=
  ∀ (U : Finset (C.r n hn).Idx) {ι : Type} (s : Finset ι) (i : ι → ρ.density.Index),
    (∀ b ∈ s, (ρ.density.term (i b)).label.SeedSlice ((C.r n hn).unionSites U)) →
    (∀ b ∈ s, ∀ d ∈ s, C.AgreeOn ((C.r n hn).unionSites U) (ρ.index (i b)) (ρ.index (i d)) → b = d) →
    ∑ b ∈ s, seedProduct ((C.r n hn).unionSites U) (w (i b)) ≤ 1

theorem IsStepOf.seedProduct_step (H : Φ.IsStepOf hk K a ϱ ϱ') (hx : 0 ≤ x)
    (W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞)
    (i : ϱ'.density.Index) {U : Finset (C.r (n + 1) hk).Idx}
    (h : (ϱ'.density.term i).label.SeedSlice ((C.r (n + 1) hk).unionSites U)) :
    let j := (H.parent i).1
    let S := (C.r (n + 1) hk).unionSites U
    seedProduct S (stepWeight H x W i) ≤ ENNReal.ofReal (Real.exp (-(x * #U))) *
      seedProduct ((ϱ.density.term j).label.Z n ∩ S) (W j) := by
  intro j S
  obtain ⟨d, hd⟩ := H.isStepTermOf i
  have hl : (ϱ'.density.term i).label = stepLabel d.T (H.parent i).2.region
      (H.parent i).2.R (H.parent i).2.newΛ := congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hd
  have hz : (ϱ.density.term j).label.Z n ⊆ (ϱ'.density.term i).label.Z (n + 1) := by
    rw [hl]
    exact Z_subset_Z_step _ d.T.hLR
  rw [← h.prod_parent hz]
  unfold seedProduct stepWeight
  rw [prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
    ← Real.exp_sum, sum_neg_distrib, ← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h.card_le) hx)))) le_rfl

/-- The number of bits allowed per cube. This also pays for recording the operation
marks, even if they are recorded separately at every slot. -/
def seedMarkBits (L M : ℕ) : ℕ := L ^ 4 + Fintype.card Density.HistoryMark * M ^ 4

private theorem seedMarkBudget (U : Finset (C.r (n + 1) hk).Idx) :
    let A := refine (C.r n hk.le) (C.r (n + 1) hk) U
    let B := refine (C.s (n + 1) hk) (C.r (n + 1) hk) U
    #(A.powerset ×ˢ (univ : Finset (B → Density.HistoryMark))) ≤
      2 ^ (seedMarkBits C.L C.M * #U) := by
  intro A B
  have hr : (C.r (n + 1) hk).side / (C.r n hk.le).side ≤ C.L := by
    refine Nat.div_le_of_le_mul ?_
    rw [C.r_side, C.r_side, pow_succ]
    calc
      _ ≤ C.M * C.R n * (C.L ^ n * C.L) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk)))
      _ = _ := (mul_assoc _ _ _).symm
  have hs : (C.r (n + 1) hk).side / (C.s (n + 1) hk).side ≤ C.M := by
    refine Nat.div_le_of_le_mul ?_
    rw [C.r_side, C.s_side, mul_assoc, mul_comm, mul_assoc (C.L * C.M₂)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)))
  have hA : #A ≤ C.L ^ 4 * #U := by
    rw [card_refine (C.r_side_dvd_r_of_le n.le_succ hk), mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr 4)
  have hB : #B ≤ C.M ^ 4 * #U := by
    rw [card_refine (C.s_side_dvd_r hk), mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 4)
  rw [card_product, card_powerset, card_univ, Fintype.card_fun, Fintype.card_coe,
    seedMarkBits, add_mul, pow_add, mul_assoc, pow_mul 2 (Fintype.card Density.HistoryMark)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hA)
    ((Nat.pow_le_pow_right Fintype.card_pos hB).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _))

/-- **Counting histories of a step in a union of components**. The last marks may
include the marks of an operation with empty first class. No restriction is put on
the histories outside the union. -/
theorem SeedSummable.step (hw : SeedSummable ϱ W) (H : Φ.IsStepOf hk K a ϱ ϱ')
    (hidx : ∀ i (q : C.HistorySlot n hk.le), ¬q.sites ⊆ (ϱ.density.term i).label.Z n →
      ϱ.index i q = .trivial)
    (hx : 0 ≤ x) (hb : 2 ^ seedMarkBits C.L C.M * Real.exp (-x) ≤ 1)
    (U : Finset (C.r (n + 1) hk).Idx) {ι : Type} (s : Finset ι) (i : ι → ϱ'.density.Index)
    (h : ∀ b ∈ s, (ϱ'.density.term (i b)).label.SeedSlice ((C.r (n + 1) hk).unionSites U))
    (m : ι → (C.s (n + 1) hk).Idx → Density.HistoryMark)
    (hinj : ∀ b ∈ s, ∀ d ∈ s,
      C.AgreeOn ((C.r (n + 1) hk).unionSites U) (ϱ.index (H.parent (i b)).1)
        (ϱ.index (H.parent (i d)).1) →
      (∀ c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) U, m b c = m d c) → b = d) :
    ∑ b ∈ s, seedProduct ((C.r (n + 1) hk).unionSites U) (stepWeight H x W (i b)) ≤ 1 := by
  let S := (C.r (n + 1) hk).unionSites U
  let j := fun b ↦ (H.parent (i b)).1
  let Z := fun b ↦ (ϱ.density.term (j b)).label.Z n
  let A := refine (C.r n hk.le) (C.r (n + 1) hk) U
  let B := refine (C.s (n + 1) hk) (C.r (n + 1) hk) U
  let T := A.powerset ×ˢ (univ : Finset (B → Density.HistoryMark))
  let f : ι → Finset (C.r n hk.le).Idx × (B → Density.HistoryMark) :=
    fun b ↦ ((C.r n hk.le).inner (Z b) ∩ A, fun c ↦ m b c.1)
  have hf : ∀ b ∈ s, f b ∈ T := fun b _ ↦ mem_product.2
    ⟨mem_powerset.2 inter_subset_right, mem_univ _⟩
  have he (b : ι) : (C.r n hk.le).unionSites (f b).1 = Z b ∩ S := by
    unfold f A
    rw [unionSites_inter, unionSites_refine (C.r_side_dvd_r_of_le n.le_succ hk),
      (ϱ.density.term (j b)).formation.confinedRelics.isUnion_r_Z_self.unionSites_inner]
  have hz (b : ι) : Z b ⊆ (ϱ'.density.term (i b)).label.Z (n + 1) := by
    obtain ⟨d, hd⟩ := H.isStepTermOf (i b)
    have hl : (ϱ'.density.term (i b)).label = stepLabel d.T (H.parent (i b)).2.region
        (H.parent (i b)).2.R (H.parent (i b)).2.newΛ :=
      congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hd
    rw [hl]
    exact Z_subset_Z_step _ d.T.hLR
  rw [← sum_fiberwise_of_maps_to hf]
  refine (sum_le_sum (g := fun _ ↦ ENNReal.ofReal (Real.exp (-(x * #U)))) ?_).trans ?_
  · intro t _
    have het (b : ι) (hb : b ∈ s.filter fun b ↦ f b = t) :
        (C.r n hk.le).unionSites t.1 = Z b ∩ S := (mem_filter.1 hb).2 ▸ he b
    have hp := hw t.1 (s.filter fun b ↦ f b = t) j
      (fun b hb ↦ (het b hb).symm ▸ (h b (mem_filter.1 hb).1).parent (hz b)) (by
        intro b hbt d hdt hag
        have hbd := (mem_filter.1 hbt).2.trans (mem_filter.1 hdt).2.symm
        refine hinj b (mem_filter.1 hbt).1 d (mem_filter.1 hdt).1 ?_
          (fun c hc ↦ congrFun (congrArg Prod.snd hbd) ⟨c, hc⟩)
        intro q hq
        by_cases hu : q.sites ⊆ (C.r n hk.le).unionSites t.1
        · exact hag hu
        have hi (l : ι) (hl : l ∈ s.filter fun b ↦ f b = t) : ϱ.index (j l) q = .trivial :=
          hidx _ _ fun hq' ↦ hu ((het l hl).symm ▸ subset_inter hq' hq)
        exact (hi b hbt).trans (hi d hdt).symm)
    refine le_trans ?_ ((mul_le_mul' le_rfl hp).trans_eq (mul_one _))
    rw [mul_sum]
    exact sum_le_sum fun b hb ↦ by
      rw [het b hb]
      exact H.seedProduct_step hx W _ (h b (mem_filter.1 hb).1)
  · rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul' (Nat.cast_le.2 (seedMarkBudget U)) le_rfl).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_one]
    push_cast
    rw [pow_mul, mul_comm x, ← mul_neg, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) hb

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {ν : LumpedNumbers}

private theorem seedMarkInjective {U : Finset (C.r (n + 1) hk).Idx}
    {u v : C.HistorySlot (n + 1) hk → Density.HistoryMark}
    (h : ∀ q : C.HistorySlot n hk.le, q.sites ⊆ (C.r (n + 1) hk).unionSites U →
      u q.castSucc = v q.castSucc)
    (hm : ∀ c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) U,
      u (.last hk c) = v (.last hk c)) :
    C.AgreeOn ((C.r (n + 1) hk).unionSites U) u v := by
  suffices ∀ q : C.HistorySlot (n + 1) hk, q.sites ⊆ (C.r (n + 1) hk).unionSites U →
      u q = v q from fun q ↦ this q
  exact CubeSystem.HistorySlot.forall_succ_iff.2 ⟨h, fun c hc ↦ hm c
    (mem_refine.2 ((sites_subset_unionSites_iff (C.s_side_dvd_r hk)).1 hc))⟩

theorem SeedSummable.fresh (hw : SeedSummable ϱ W) (H : Φ.IsStepOf hk K a ϱ ϱ')
    (hidx : ∀ i (q : C.HistorySlot n hk.le), ¬q.sites ⊆ (ϱ.density.term i).label.Z n →
      ϱ.index i q = .trivial)
    (hx : 0 ≤ x) (hb : 2 ^ seedMarkBits C.L C.M * Real.exp (-x) ≤ 1) :
    SeedSummable ϱ' (stepWeight H x W) := by
  intro U ι s i h hi
  refine hw.step H hidx hx hb U s i h (fun b c ↦ ϱ'.index (i b) (.last hk c))
    fun b hbs d hds hag hm ↦ hi b hbs d hds (seedMarkInjective (fun q hq ↦ ?_) hm)
  exact ((H.isStepChild (i b)).exists_formed.2.1 q).trans
    ((hag hq).trans ((H.isStepChild (i d)).exists_formed.2.1 q).symm)

/-- **The same count after an operation**. The first class is empty in the
representative term. Hence the operation leaves the components and the earlier
marks unchanged and its extra factor is at most one. -/
theorem SeedSummable.operation (hw : SeedSummable ϱ W) (H : Φ.IsStepOf hk K a ϱ ϱ')
    (O : Φ.IsOperationOf hL K op ν ϱ' ϱ'')
    (hidx : ∀ i (q : C.HistorySlot n hk.le), ¬q.sites ⊆ (ϱ.density.term i).label.Z n →
      ϱ.index i q = .trivial)
    (hx : 0 ≤ x) (hb : 2 ^ seedMarkBits C.L C.M * Real.exp (-x) ≤ 1) :
    SeedSummable ϱ'' (operationWeight O (stepWeight H x W)) := by
  intro U ι s i h hi
  let j := fun b ↦ (O.part (i b)).1
  have hc (b : ι) (X) (hX : X ∈ (ϱ'.density.term (j b)).label.largeComponents) :
      X ∈ (ϱ''.density.term (i b)).label.largeComponents := by
    obtain ⟨hp, -, D, w, F, hF, 𝒜, T, hT, -, -, -, hform⟩ := O.part_spec (i b)
    have hl : (ϱ''.density.term (i b)).label = (ϱ'.density.term (j b)).label.rLabel
        (O.part (i b)).2.2.choice (C.lt_L_mul_R_of_le_L hL (n + 1)) :=
      congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hform
    rw [hl]
    exact mem_largeComponents_rLabel.2 ⟨hX, by rw [hp]; exact notMem_empty X⟩
  have hm (b : ι) (q : C.HistorySlot n hk.le) :
      ϱ''.index (i b) q.castSucc = ϱ.index (H.parent (j b)).1 q := by
    have ho : IsOperationChild (op (n + 1)) (j b) (i b) :=
      ⟨O.part (i b), rfl, (O.part_spec (i b)).1, (O.part_spec (i b)).2.1⟩
    obtain ⟨_, _, -, -, -, -, hq, -⟩ := ho.exists_term O H.plainAt
    refine (hq q.castSucc (fun _ _ he ↦ ?_)).trans ((H.isStepChild (j b)).exists_formed.2.1 q)
    exact absurd (Nat.succ.inj he) q.1.isLt.ne
  have hs : ∀ b ∈ s, (ϱ'.density.term (j b)).label.SeedSlice ((C.r (n + 1) hk).unionSites U) := by
    intro b hb
    refine ⟨fun y hy ↦ ?_, fun X ↦ (h b hb).2 ⟨X.1, hc b _ X.2⟩⟩
    have hy' := (h b hb).1 hy
    exact unionSites_subset_Z_of_mem_largeComponents
      ((O.part_spec (i b)).2.2.mem_largeComponents (compAt_mem_largeComponents hy')) (mem_unionSites_compAt hy')
  refine le_trans (sum_le_sum ?_) (hw.step H hidx hx hb U s j hs
    (fun b c ↦ ϱ''.index (i b) (.last hk c)) (fun b hb d hd hag he ↦ hi b hb d hd
      (seedMarkInjective (fun q hq ↦ (hm b q).trans ((hag hq).trans (hm d q).symm)) he)))
  intro b _
  let e : (ϱ''.density.term (i b)).label.largeComponents ≃
      (ϱ'.density.term (j b)).label.largeComponents :=
    ⟨fun X ↦ ⟨X.1, (O.part_spec (i b)).2.2.mem_largeComponents X.2⟩,
      fun X ↦ ⟨X.1, hc b _ X.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  unfold seedProduct
  refine (prod_le_prod (g := fun X ↦ stepWeight H x W (j b) (e X)) ?_).trans_eq
    (prod_equiv e (fun X ↦ by simp only [mem_filter, mem_univ]; rfl) (fun _ _ ↦ rfl))
  intro X _
  unfold operationWeight
  exact mul_le_of_le_one_left' (by split <;> norm_num)

namespace Run

variable {𝔠 : CreditData} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ}

/-- **Summability for restricted histories** (Core, `lem:operation-seeds`(iii)).
The counting hypothesis is `forSmall_count` with the number `seedMarkBits`. -/
theorem seedSummable_chainWeight (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    (𝓡 : Φ.Run op hL ν K n hn) : ∀ j (hj : j ≤ n),
      SeedSummable (𝓡.after j hj) (𝓡.chainWeight 𝔠.e j hj)
  | 0, _ => by
    intro U ι s i _ hi
    have hs : #s ≤ 1 := card_le_one.2 fun b hb d hd ↦ hi b hb d hd fun q _ ↦ Fin.elim0 q.1
    simp only [seedProduct, chainWeight, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hs
  | j + 1, hj => by
    rw [chainWeight]
    exact (seedSummable_chainWeight hΦ hb 𝓡 j (Nat.le_of_succ_le hj)).operation
      (𝓡.isStepOf j hj) (𝓡.isOperationOf j hj) (𝓡.after_isConstructed j _).index_eq
      (Real.rpow_nonneg (hΦ.logInv_nonneg j ((Nat.le_of_succ_le hj).trans hn)) _) (hb j (hj.trans hn))

open Density.HistoryIndexing.Seed

variable {𝓡 : Φ.Run op hL ν K n hk.le}
local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ')
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams (op (n + 1)))

/-- **Sum over all assignments of marks to one component** in
`lem:operation-seeds`(iii). The representatives may have arbitrary exteriors. -/
theorem sum_seedMarkWeight [Fintype 𝕊] (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    (hnext : 𝓡.IsNext hk ϱ') (i : 𝕊 → ϱ'.density.Index)
    (hi : ∀ σ : 𝕊, σ.1.component ∈ ϱ'.oldComponents (op (n + 1)) (i σ))
    (hm : ∀ σ : 𝕊, ∀ q (hq : q.sites ⊆ (C.r (n + 1) hk).unionSites σ.1.cubes),
      ϱ'.index (i σ) q = σ.1.marks ⟨q, hq⟩)
    (U : Finset (C.r (n + 1) hk).Idx) :
    ∑ σ : 𝕊 with σ.1.cubes = U,
      stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)
        (i σ) ⟨σ.1.component, (mem_smallOldComponents.1 (mem_filter.1 (hi σ)).1).mem_largeComponents⟩ ≤ 1 := by
  let S := (C.r (n + 1) hk).unionSites U
  let s := univ.filter fun σ : 𝕊 ↦ σ.1.cubes = U
  let Y := fun σ : 𝕊 ↦ (⟨σ.1.component, (mem_smallOldComponents.1
    (mem_filter.1 (hi σ)).1).mem_largeComponents⟩ : (ϱ'.density.term (i σ)).label.largeComponents)
  have he (σ : 𝕊) (hσ : σ ∈ s) : (C.pi (n + 1) hk).unionSites (Y σ).1 = S := by
    change (C.pi (n + 1) hk).unionSites (refine _ _ σ.1.cubes) = S
    rw [unionSites_refine (C.pi_side_dvd_r hk), (mem_filter.1 hσ).2]
  have hs : ∀ σ ∈ s, (ϱ'.density.term (i σ)).label.SeedSlice S := by
    intro σ hσ
    rw [← he σ hσ]
    refine ⟨unionSites_subset_Z_of_mem_largeComponents (Y σ).2, fun X y hy hy' ↦ ?_⟩
    exact (congrArg (C.pi (n + 1) hk).unionSites
      (eq_of_mem_unionSites_of_mem_largeComponents X.2 (Y σ).2 hy hy')).subset
  have hinj : ∀ σ ∈ s, ∀ τ ∈ s, C.AgreeOn S (ϱ'.index (i σ)) (ϱ'.index (i τ)) → σ = τ := by
    rintro ⟨⟨u, a⟩, ha⟩ hu ⟨⟨v, b⟩, hb⟩ hv hag
    have eu : u = U := (mem_filter.1 hu).2
    have ev : v = U := (mem_filter.1 hv).2
    subst u v
    refine Subtype.ext (CubeSystem.HistorySeed.ext rfl (heq_of_eq (funext fun q ↦ ?_)))
    exact (hm ⟨⟨U, a⟩, ha⟩ q.1 q.2).symm.trans
      ((hag q.2).trans (hm ⟨⟨U, b⟩, hb⟩ q.1 q.2))
  have hw := (seedSummable_chainWeight hΦ hb 𝓡 n le_rfl).fresh hnext.isStepOf
    (𝓡.after_isConstructed n le_rfl).index_eq (Real.rpow_nonneg (hΦ.logInv_nonneg n hk.le) _) (hb n hk)
  refine le_trans (sum_le_sum ?_) (hw U s i hs hinj)
  intro σ hσ
  have h1 : univ.filter (fun X : (ϱ'.density.term (i σ)).label.largeComponents ↦
      (C.pi (n + 1) hk).unionSites X.1 ⊆ S) = {Y σ} := by
    refine eq_singleton_iff_unique_mem.2 ⟨(mem_filter_univ _).2 (he σ hσ).subset, fun X hX ↦ ?_⟩
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents X.2
    have hx : (C.pi (n + 1) hk).centre c ∈ (C.pi (n + 1) hk).unionSites X.1 :=
      mem_unionSites.2 (by rwa [cubeOf_centre])
    exact Subtype.ext (eq_of_mem_unionSites_of_mem_largeComponents X.2 (Y σ).2 hx
      ((he σ hσ).symm.subset ((mem_filter.1 hX).2 hx)))
  unfold seedProduct
  rw [h1, prod_singleton]

end Run

end StepFrame

namespace StepFrame.Run

open MeasureTheory OperationTerms Density.HistoryIndexing.Seed
open scoped NNReal

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L}
  {op : ℕ → ROperationParams} {ν : LumpedNumbers} {K : StepConsts G}
  {𝓡 : Φ.Run op hL ν K n hk.le} {ϱ : IndexedDensity C G (n + 1) hk}
  {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' CM e α κ' : ℝ} {𝔠 : CreditData}


private theorem seedFactorCost (F : ℝ≥0∞) (b d c u : ℝ) (h : u ≤ c) :
    F * ENNReal.ofReal (Real.exp b) ≤ ENNReal.ofReal (Real.exp (b + d - u)) *
      (F * ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (-d))) := by
  rw [mul_comm (ENNReal.ofReal (Real.exp (b + d - u))), mul_assoc F, mul_assoc F,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith only [h])))

/-- **Mass with the history weight retained** (`lem:operation-seeds`(iii)).
The relative factor, including every relic supremum, is that of the ancestor
of the chosen representative. -/
theorem HasLocalTerms.operationSeedMassWeighted (H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ)
    (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (i : ϱ.density.Index) (ρ : (ϱ.density.term i).label.SmallOldChoice
      (op (n + 1)).toOperationParams (ϱ.oldComponents (op (n + 1)) i))
    (X : ρ.choice.treated)
    (r : SignedPerm (Fin 4) → (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op (n + 1)) i))
    (hr : ∀ R, (r R).extend X.1 = R)
    (x : (ϱ.density.term i).Field) (V : GField G (C.cellNum (n + 1))) :
    let T := fun R ↦ H.choose_spec.choose i (r R, ρ)
    ∀ q : ∀ R, (ϱ.form i).RField (op (n + 1)) ρ.choice X.1 → (T R).SeedPoint X,
      ∫⁻ ψ, ENNReal.ofReal ‖(T ψ.1).seedWeight Φ hL op ν (r ψ.1).extend X x V ψ.2 (q ψ.1 ψ.2)‖
        ∂seedMeasure (ϱ.formed i) (op (n + 1)) ρ.choice X x ≤
      ENNReal.ofReal (Real.exp (CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e -
        𝔠.reserve Φ.s (n + 1))) *
      stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)
        i ⟨X.1, ρ.choice.treated_subset X.2⟩ := by
  intro T q
  obtain ⟨l, hi, hch⟩ := 𝓡.exists_lineage_of_index n le_rfl (hnext.isStepOf.parent i).1
  have hl := isLineage_of_eq_parent (𝓡 := 𝓡) hch
  have hc : Φ.IsStepChild K (Φ.stepFactor ϱ) (l n le_rfl) i := by
    rw [hi]
    exact hnext.isStepOf.isStepChild i
  let b := CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e
  let d := 100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e
  let W := stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)
    i ⟨X.1, ρ.choice.treated_subset X.2⟩
  let z := b + d - 𝔠.reserve Φ.s (n + 1)
  unfold seedMeasure
  rw [Measure.lintegral_sigma, tsum_fintype]
  refine (sum_le_sum (g := fun _ ↦ (384 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Real.exp z) * W)) ?_).trans_eq ?_
  · intro R _
    rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (by norm_num)]
    rw [show ((384 : ℝ≥0) : ℝ≥0∞) = 384 by norm_num]
    obtain ⟨hh, Y, hY, hm⟩ := H.choose_spec.choose_spec.2.2 i (r R, ρ) l hl hc X
    have hw := creditWeight_mul_exp_le_stepWeight hΦ.toIsCreditSystem hnext
      (creditWeight_le_chainWeight hΦ 𝓡) hch hi (ρ.treated_subset X.2)
      (ρ.choice.treated_subset X.2) hh Y hY
    have h1 := MassLe.lintegral_seedWeight_le hm x V (q R)
    have hμ : (ϱ.form i).refMeasure (op (n + 1)) ρ.choice (fun _ ↦ R) X.1 =
        (ϱ.form i).refMeasure (op (n + 1)) ρ.choice (r R).extend X.1 := by
      unfold DensityTerm.ComponentForm.refMeasure
      rw [hr]
    erw [hμ]
    refine mul_le_mul' le_rfl (h1.trans (le_trans ?_ (mul_le_mul' le_rfl hw)))
    have hr₁ := hΦ.toIsCreditSystem.reserve_le_credit (hh.trans hk.le) Y.1
      (sInf {u | 𝓡.clocks _ hh (l _ hh) Y u})
    have hr₂ := hΦ.reserve_anti _ _ (Nat.le_succ_of_le hh) hk
    exact seedFactorCost _ b d _ _ (hr₂.trans hr₁)
  · rw [sum_const, card_univ, card_signedPerm, nsmul_eq_mul, ← mul_assoc]
    change _ * (ENNReal.ofReal (Real.exp z) * W) = ENNReal.ofReal (Real.exp z) * W
    norm_num [ENNReal.mul_inv_cancel]

local notation "𝕊" => Density.HistoryIndexing.Seed (IndexedDensity.indexing ϱ)
  Density.OperationMarks.historyMark (ROperationParams.toOperationParams (op (n + 1)))

/-- A reading of a seed in a term with its marks, at fixed exterior fields.
The pair may vary measurably with the fields, or be fixed. The estimate itself
holds for every choice of arguments, using the zero extension of `seedWeight`. -/
structure SeedIntegralData (H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ) (σ : 𝕊) where
  i : ϱ.density.Index
  marks : ∀ q (hq : q.sites ⊆ (C.r (n + 1) hk).unionSites σ.1.cubes),
    ϱ.index i q = σ.1.marks ⟨q, hq⟩
  choice : (ϱ.density.term i).label.SmallOldChoice (op (n + 1)).toOperationParams
    (ϱ.oldComponents (op (n + 1)) i)
  treated : σ.1.component ∈ choice.choice.treated
  first : σ.1.component ∈ choice.choice.first
  r : SignedPerm (Fin 4) → (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op (n + 1)) i)
  orientation : ∀ R, (r R).extend σ.1.component = R
  x : (ϱ.density.term i).Field
  V : GField G (C.cellNum (n + 1))
  q : ∀ R, (ϱ.form i).RField (op (n + 1)) choice.choice σ.1.component →
    (H.choose_spec.choose i (r R, choice)).SeedPoint ⟨σ.1.component, treated⟩

namespace SeedIntegralData

/-- Read a component of the first class at a common pair, keeping all the other
orientations fixed. The choice may be `IndexedDensity.seedChoice` in `t_F`. -/
def ofSeedPoint (H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ)
    (σ : 𝕊) (i : ϱ.density.Index)
    (hm : ∀ q (hq : q.sites ⊆ (C.r (n + 1) hk).unionSites σ.1.cubes),
      ϱ.index i q = σ.1.marks ⟨q, hq⟩)
    (p : ϱ.Choice (op (n + 1)) i) (hf : σ.1.component ∈ p.2.choice.first)
    (x : (ϱ.density.term i).Field) (V : GField G (C.cellNum (n + 1)))
    (q : BdArgs N C.size (n + 1) univ) : SeedIntegralData H σ where
  i := i
  marks := hm
  choice := p.2
  treated := p.2.choice.first_subset hf
  first := hf
  r R X := if X.1 = σ.1.component then R else p.1 X
  orientation R := by
    rw [Orientations.extend_of_mem _ (p.2.treated_subset (p.2.choice.first_subset hf))]
    exact ite_eq_left rfl
  x := x
  V := V
  q _ _ := (q.1.restrict (subset_univ _), q.2)

variable {H : 𝓡.HasLocalTerms heM₁ E₁ β' CM e α κ' ϱ}
variable {σ : ϱ.indexing.Seed Density.OperationMarks.historyMark (op (n + 1)).toOperationParams}
variable (A : SeedIntegralData H σ)

/-- Orientation and reference fields in `eq:component-operation`. -/
abbrev Space : Type := Σ _ : SignedPerm (Fin 4),
  (ϱ.form A.i).RField (op (n + 1)) A.choice.choice σ.1.component

def seedMeasureSpace : Measure A.Space :=
  seedMeasure (ϱ.formed A.i) (op (n + 1)) A.choice.choice ⟨σ.1.component, A.treated⟩ A.x

instance : SigmaFinite A.seedMeasureSpace := by
  have hs (t : FormedTerm C G (n + 1)) (P : ROperationParams) (ρ : t.1.label.RChoice)
      (X : ρ.treated) (x : t.1.Field) : SigmaFinite (seedMeasure t P ρ X x) := inferInstance
  exact hs (ϱ.formed A.i) (op (n + 1)) A.choice.choice ⟨σ.1.component, A.treated⟩ A.x

def weight (w : A.Space) : ℂ :=
  (H.choose_spec.choose A.i (A.r w.1, A.choice)).seedWeight Φ hL op ν (A.r w.1).extend
    ⟨σ.1.component, A.treated⟩ A.x A.V w.2 (A.q w.1 w.2)

/-- **The complex weight of the seed is Borel** (`lem:operation-seeds`(iii), (iv)).
The two hypotheses about arguments say that on each orientation part the term
is read on its domain, at real points or along a family. -/
theorem measurable_weight
    (hB : ∀ R, (H.choose_spec.choose A.i (A.r R, A.choice)).IsSeedBorel)
    (hbox : ∀ R, ∀ Y ∈ A.choice.choice.treated, (ϱ.density.term A.i).label.IsBoxWeightMeasurable
      (op (n + 1)) Y (Φ.c.stageNumbers Φ.s.g) ((A.r R).extend Y) ν.smallness)
    (hread : ∀ R,
      let t := ϱ.formed A.i
      let ρ := A.choice.choice
      let T := H.choose_spec.choose A.i (A.r R, A.choice)
      let X : ρ.treated := ⟨σ.1.component, A.treated⟩
      let y := replaceField (t := t) (ρ := ρ) (op (n + 1))
        ⟨X.1, ρ.treated_subset X.2⟩ A.x A.V
      let S := {ψ | Φ.IsOperationPoint hL op ν t (A.r R).extend ρ (y ψ).1 (y ψ).2}
      let F := fun ψ : S ↦ t.1.fluct (y ψ).1
      let p := fun ψ : S ↦ operationPending t (op (n + 1)) ρ (y ψ).1 (y ψ).2
      (∀ ψ : S, A.q R ψ.1 ∈ T.lumpedArguments Φ hL op X (F ψ) (p ψ)) ∧
      (T.lumped X).term.IsSeedRead G {(T.lumped X).cube} F p (fun ψ : S ↦ A.q R ψ.1)) :
    Measurable A.weight := by
  refine measurable_seedWeight_sigma fun R ↦ ?_
  exact (hB R).measurable_seedWeight_zero (hL := hL) (ν := ν) (r := (A.r R).extend)
    ⟨σ.1.component, A.treated⟩ A.x A.V (hbox R) (A.q R) (hread R).1 (hread R).2

def mass : ℝ≥0 := (∫⁻ w, ENNReal.ofReal ‖A.weight w‖ ∂A.seedMeasureSpace).toNNReal

theorem mass_eq (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠) :
    (A.mass : ℝ≥0∞) = ∫⁻ w, ENNReal.ofReal ‖A.weight w‖ ∂A.seedMeasureSpace :=
  ENNReal.coe_toNNReal ((H.operationSeedMass hnext hΦ A.i A.choice
    ⟨σ.1.component, A.treated⟩ A.r A.orientation A.x A.V A.q).trans_lt ENNReal.ofReal_lt_top).ne

variable [Fintype (ϱ.indexing.Seed Density.OperationMarks.historyMark (op (n + 1)).toOperationParams)]

/-- **Mass summed over the marks of a fixed component** (Core, `lem:operation-seeds`(iii)).
The two numerical inputs are `forSmall_count` and `forSmall_seedChainCost`. -/
theorem seedMassSup_le (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    {b : ℝ} (hc : (op (n + 1)).IsActive C (n + 1) →
      CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e ≤ b)
    (D : ∀ σ : 𝕊, SeedIntegralData H σ) :
    (seedMassSup (fun σ ↦ (D σ).mass) : ℝ) ≤ Real.exp (b - 𝔠.reserve Φ.s (n + 1)) := by
  let z := Real.exp (b - 𝔠.reserve Φ.s (n + 1))
  change seedMassSup (fun σ ↦ (D σ).mass) ≤ (⟨z, (Real.exp_pos _).le⟩ : ℝ≥0)
  refine Finset.sup_le fun U _ ↦ ENNReal.coe_le_coe.1 ?_
  have h := sum_seedMarkWeight hΦ hb hnext (fun σ ↦ (D σ).i)
    (fun σ ↦ (D σ).choice.treated_subset (D σ).treated) (fun σ ↦ (D σ).marks) U
  rw [ENNReal.ofNNReal_finsetSum]
  refine le_trans ?_ ((mul_le_mul' (le_refl (ENNReal.ofReal z)) h).trans_eq
    ((mul_one _).trans (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le)))
  rw [mul_sum]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [mass_eq (D σ) hnext hΦ]
  have ha := ((D σ).choice.treatsSmallOld _ (D σ).treated).isActive
  exact (H.operationSeedMassWeighted hnext hΦ (D σ).i (D σ).choice ⟨_, (D σ).treated⟩
    (D σ).r (D σ).orientation (D σ).x (D σ).V (D σ).q).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub (hc ha) le_rfl))) le_rfl)

open Cubes
open PolymerGrid (NotSim)

/-- **The system of seeds of an operation** (Core, `def:seed-data`(i)–(iii),
`lem:operation-seeds`(v)). The list of terms includes every connected domain
touching a body, even when the difference vanishes. -/
def operationSeedSystem (hnext : 𝓡.IsNext hk ϱ) (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (i₀ : ϱ.density.Index) (D : ∀ σ : 𝕊, SeedIntegralData H σ)
    (hw : ∀ σ, Measurable (D σ).weight) :
    Cubes.SeedSystem (C.pi (n + 1) hk).num (fun σ ↦ (D σ).Space) where
  toSeedFamilies := Density.HistoryIndexing.seedFamilies Density.OperationMarks.historyMark
    (op (n + 1)).toOperationParams i₀ hnext.isConstructed.isLocal.2.1.labelsLocal
    hnext.isConstructed.isLocal.2.2
  measure σ := (D σ).seedMeasureSpace
  sigmaFinite _ := inferInstance
  majorant σ w := ‖(D σ).weight w‖₊
  measurable_majorant σ := (hw σ).nnNorm
  mass σ := (D σ).mass
  lintegral_majorant_le σ := by
    rw [(D σ).mass_eq hnext hΦ]
    exact lintegral_mono fun w ↦ (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm.le
  terms F := (Cubes.domains (C.pi (n + 1) hk).num).filter fun Y ↦
    ∃ σ ∈ F, NotSim Y (σ.1.body (op (n + 1)).width)
  isConn_of_mem_terms _ _ _ hY := Cubes.mem_domains.1 (mem_filter.1 hY).1
  exists_notSim_of_mem_terms _ _ _ hY := (mem_filter.1 hY).2
  mem_terms_union_iff F E _ _ Y _ hfar := by
    rw [mem_filter, mem_filter]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨σ, hσ, hy⟩
      exact ⟨σ, (mem_union.1 hσ).resolve_right (fun he ↦ hfar σ he hy), hy⟩
    · rintro ⟨σ, hσ, hy⟩
      exact ⟨σ, mem_union_left _ hσ, hy⟩

/-- **The size and the mass at a cube** in `lem:operation-seeds`, with the
cost estimate of `forSmall_seedChainCost`. -/
theorem isBounded_operationSeedSystem (hnext : 𝓡.IsNext hk ϱ)
    (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hb : ∀ j < C.k, 2 ^ seedMarkBits C.L C.M * Real.exp (-logInv (Φ.s.ĝ j) ^ 𝔠.e) ≤ 1)
    {CS C₁₄ : ℝ} (hc : (op (n + 1)).IsActive C (n + 1) →
      CM * ((op (n + 1)).depth + 1) * logInv (Φ.s.ĝ (n + 1)) ^ e +
        100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e ≤
      4 * CS * logInv (Φ.s.ĝ (n + 1)) ^ e * CreditData.stepsToTreatment C op (n + 1) +
        2 * C₁₄ * (C.M : ℝ) ^ 5 + 2)
    (i₀ : ϱ.density.Index) (D : ∀ σ : 𝕊, SeedIntegralData H σ)
    (hw : ∀ σ, Measurable (D σ).weight) :
    (operationSeedSystem hnext hΦ i₀ D hw).IsBounded
      (operationSeedSize (op (n + 1)).width (C.R (n + 1)))
      (operationSeedTau (op (n + 1)).width (CreditData.stepsToTreatment C op (n + 1)) C.M
        CS C₁₄ 𝔠.cstar e 𝔠.pstar (logInv (Φ.s.ĝ (n + 1)))) := by
  have h := isBounded_operationSeed (operationSeedSystem hnext hΦ i₀ D hw) (fun _ ↦ rfl)
  refine ⟨h.card_body_le, fun Q ↦ (h.sum_mass_le Q).trans ?_⟩
  have hsup := seedMassSup_le hnext hΦ hb hc D
  unfold CreditData.reserve CreditData.gain at hsup
  rw [show 𝔠.cstar * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar / 4 =
      𝔠.cstar / 4 * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar by ring] at hsup
  exact mul_le_mul_of_nonneg_left hsup (by positivity)

end SeedIntegralData

end StepFrame.Run

end CoreLean.WilsonLoop

end
