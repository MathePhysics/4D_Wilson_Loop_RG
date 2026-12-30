module

public import CoreLean.WilsonLoop.Core.ChainWeight

/-!
# The sums of the weights over the histories

Core (`BALABAN_CORE.tex`), the proof of `prop:summed-factors`: the two counts. After a step the term is determined by the old term and the marks of the cubes of `𝗌_{n+1}` in the new region, after an operation by the old term and, for every component on
which the operation may act, the orientation or the mark of a component left untreated.

* `StepFrame.IsWeightSummable`: the sum over the terms with a given region of large fields of the products of the weights is at most one.
* `StepFrame.IsWeightSummable.step`: a step, for `2^{(L⁴ + 3 M⁴)} e^{-x} ≤ 1`.
* `StepFrame.IsWeightSummable.operation`: an operation.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

namespace Label

/-- The component of a larger region which contains a component of a region of large fields. -/
theorem exists_component_map {n m : ℕ} (hnm : n ≤ m) {ℓ : Label C n} {ℓ' : Label C m} (hZ : ℓ.Z n ⊆ ℓ'.Z m) :
    ∃ g : ℓ.largeComponents → ℓ'.largeComponents, ∀ Z X, (C.pi n ℓ.ord_le).unionSites Z.1 ⊆ (C.pi m ℓ'.ord_le).unionSites X.1 ↔ g Z = X := by
  have hx : ∀ Z : ℓ.largeComponents, ∃ x, x ∈ (C.pi n ℓ.ord_le).unionSites Z.1 := fun Z ↦ by
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Z.2
    exact ⟨(C.pi n ℓ.ord_le).centre c, mem_unionSites.2 (by rwa [cubeOf_centre])⟩
  choose x hx using hx
  have hxZ : ∀ Z, x Z ∈ ℓ'.Z m := fun Z ↦ hZ (unionSites_subset_Z_of_mem_largeComponents Z.2 (hx Z))
  refine ⟨fun Z ↦ ⟨ℓ'.compAt (x Z), compAt_mem_largeComponents (hxZ Z)⟩, fun Z X ↦ ⟨fun h ↦ Subtype.ext (compAt_eq_of_mem X.2 (h (hx Z))), ?_⟩⟩
  rintro rfl y hy
  have h1 : ℓ'.compAt (x Z) = ℓ'.compAt y := compAt_eq_of_mem_component hnm hZ Z.2 (hx Z) hy
  show y ∈ (C.pi m ℓ'.ord_le).unionSites (ℓ'.compAt (x Z))
  rw [h1]
  exact mem_unionSites_compAt (hZ (unionSites_subset_Z_of_mem_largeComponents Z.2 hy))

/-- The product over the old components, by the components of the new region. -/
theorem prod_prod_components {n m : ℕ} (hnm : n ≤ m) {ℓ : Label C n} {ℓ' : Label C m} (hZ : ℓ.Z n ⊆ ℓ'.Z m) (W : ℓ.largeComponents → ℝ≥0∞) :
    ∏ X : ℓ'.largeComponents, ∏ Z : ℓ.largeComponents with (C.pi n ℓ.ord_le).unionSites Z.1 ⊆ (C.pi m ℓ'.ord_le).unionSites X.1, W Z = ∏ Z, W Z := by
  obtain ⟨g, hg⟩ := exists_component_map hnm hZ
  simp only [hg]
  exact prod_fiberwise _ _ _

/-- The cubes of the region of large fields are covered by those of the components. -/
theorem card_le_sum_card_cover {n : ℕ} {ℓ : Label C n} {U : Finset (C.r n ℓ.ord_le).Idx} (hU : ℓ.Z n = (C.r n ℓ.ord_le).unionSites U) : #U ≤ ∑ X : ℓ.largeComponents, #(cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X.1) := by
  refine (card_le_card fun c hc ↦ ?_).trans (card_biUnion_le (s := univ) (t := fun X : ℓ.largeComponents ↦ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X.1))
  have hx : (C.r n ℓ.ord_le).centre c ∈ ℓ.Z n := hU ▸ mem_unionSites.2 (by rwa [cubeOf_centre])
  exact mem_biUnion.2 ⟨⟨_, compAt_mem_largeComponents hx⟩, mem_univ _, mem_cover.2 ⟨_, mem_unionSites.1 (mem_unionSites_compAt hx), by rw [parent_cubeOf (C.pi_side_dvd_r ℓ.ord_le), cubeOf_centre]⟩⟩

end Label

theorem prod_ite_mem_coe {α : Type*} {L A : Finset α} (hA : A ⊆ L) (c : ℝ≥0∞) : ∏ X : L, (if X.1 ∈ A then c else 1) = c ^ #A := by
  rw [prod_coe_sort L fun X ↦ if X ∈ A then c else 1, prod_ite_mem, inter_eq_right.2 hA, prod_const]

/-- **The count of a family by its parents and its marks**: every member has a parent, one of finitely many marks, and these two determine it. If the weights of the parents have a sum of at most one for each value of `r`, with values in `S`, and a
member has at most `E` times the weight of its parent, the sum over the members is at most `#S · #M · E`. -/
theorem tsum_le_card_mul_card_mul {κ ι R M : Type*} [Fintype M] {F : κ → ℝ≥0∞} {w : ι → ℝ≥0∞} {E : ℝ≥0∞} {P : ι → R → Prop} (S : Finset R) (p : κ → ι) (m : κ → M) (r : κ → R) (hinj : ∀ i j, p i = p j → m i = m j → i = j) (hr : ∀ i, r i ∈ S)
    (hP : ∀ i, P (p i) (r i)) (hF : ∀ i, F i ≤ E * w (p i)) (hw : ∀ U, ∑' i : {i // P i U}, w i ≤ 1) : ∑' i, F i ≤ #S * (Fintype.card M * E) := by
  let g : (Σ V : S, {i // P i V.1} × M) → ℝ≥0∞ := fun t ↦ E * w t.2.1.1
  let f : κ → Σ V : S, {i // P i V.1} × M := fun i ↦ ⟨⟨r i, hr i⟩, ⟨p i, hP i⟩, m i⟩
  have hf : Function.Injective f := fun i j h ↦
    hinj i j (congrArg (fun t : Σ V : S, {i // P i V.1} × M ↦ t.2.1.1) h) (congrArg (fun t : Σ V : S, {i // P i V.1} × M ↦ t.2.2) h)
  calc ∑' i, F i ≤ ∑' i, g (f i) := tsum_le_tsum hF
    _ ≤ ∑' t, g t := tsum_comp_le_tsum_of_injective hf g
    _ = ∑ V : S, ∑' i : {i // P i V.1}, ∑ _m : M, E * w i.1 := by
        refine (tsum_sigma' g).trans ((tsum_fintype _).trans (sum_congr rfl fun V _ ↦ ?_))
        exact tsum_prod'.trans (tsum_congr fun i ↦ tsum_fintype _)
    _ = ∑ V : S, (Fintype.card M * E) * ∑' i : {i // P i V.1}, w i.1 := sum_congr rfl fun V _ ↦ by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i ↦ by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ _V : S, (Fintype.card M * E) * 1 := sum_le_sum fun V _ ↦ mul_le_mul' le_rfl (hw V.1)
    _ = #S * (Fintype.card M * E) := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]

namespace StepFrame

/-- **The sums of the products of the weights are at most one** (Core, `eq:summed-factors` for the weights), for every region of large fields. -/
def IsWeightSummable {n : ℕ} {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn) (W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞) : Prop :=
  ∀ U : Finset (C.r n hn).Idx, ∑' i : {i // (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U}, ∏ X, W i.1 X ≤ 1

/-- **The count of a step** (Core, the proof of `prop:summed-factors`, "A step"). -/
theorem IsWeightSummable.step {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞}
    (hW : IsWeightSummable ϱ W) (H : Φ.IsStepOf hk K a ϱ ϱ') (hidx : ∀ i (q : C.HistorySlot (n + 1) hk), ¬q.sites ⊆ (ϱ'.density.term i).label.Z (n + 1) → ϱ'.index i q = .trivial) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : 2 ^ (C.L ^ 4 + 3 * C.M ^ 4) * Real.exp (-x) ≤ 1) : IsWeightSummable ϱ' (stepWeight H x W) := by
  intro U
  -- the region of the parent
  have hZ : ∀ i', (ϱ.density.term (H.parent i').1).label.Z n ⊆ (ϱ'.density.term i').label.Z (n + 1) := fun i' ↦ by
    obtain ⟨d, hd⟩ := H.isStepTermOf i'
    have h : (ϱ'.density.term i').label = stepLabel d.T (H.parent i').2.region (H.parent i').2.R (H.parent i').2.newΛ := congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hd
    rw [h]
    exact Label.Z_subset_Z_step _ d.T.hLR
  have hrr := C.r_side_dvd_r_of_le n.le_succ hk
  have hun : ∀ i, (C.r n hk.le).unionSites ((C.r n hk.le).inner ((ϱ.density.term i).label.Z n)) = (ϱ.density.term i).label.Z n := fun i ↦ (ϱ.density.term i).formation.confinedRelics.isUnion_r_Z_self.unionSites_inner
  -- the product of the weights
  have hprod : ∀ i' : {i' // (ϱ'.density.term i').label.Z (n + 1) = (C.r (n + 1) hk).unionSites U}, ∏ X, stepWeight H x W i'.1 X ≤ ENNReal.ofReal (Real.exp (-(x * #U))) * ∏ Z, W (H.parent i'.1).1 Z := fun i' ↦ by
    unfold stepWeight
    rw [prod_mul_distrib, Label.prod_prod_components n.le_succ (hZ i'.1), ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum, sum_neg_distrib, ← mul_sum, ← Nat.cast_sum]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Label.card_le_sum_card_cover i'.2)) hx0)))) le_rfl
  -- the old term, its region, and the marks determine the new term
  obtain ⟨S, hS⟩ : ∃ S, S = refine (C.r n hk.le) (C.r (n + 1) hk) U := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = refine (C.s (n + 1) hk) (C.r (n + 1) hk) U := ⟨_, rfl⟩
  have hreg : ∀ i' : {i' // (ϱ'.density.term i').label.Z (n + 1) = (C.r (n + 1) hk).unionSites U}, (C.r n hk.le).inner ((ϱ.density.term (H.parent i'.1).1).label.Z n) ∈ S.powerset := fun i' ↦ by
    rw [mem_powerset, hS, ← unionSites_subset_unionSites, hun, unionSites_refine hrr]
    exact (hZ i'.1).trans i'.2.subset
  have hinj : ∀ i' j' : {i' // (ϱ'.density.term i').label.Z (n + 1) = (C.r (n + 1) hk).unionSites U}, (H.parent i'.1).1 = (H.parent j'.1).1 → (fun b : B ↦ (H.parent i'.1).2.answers b.1) = (fun b : B ↦ (H.parent j'.1).2.answers b.1) → i' = j' := fun i' j' h1 h2 ↦ by
    refine Subtype.ext (ϱ'.injective_index (funext (CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q ↦ ?_, fun b ↦ ?_⟩)))
    · have h3 := Density.HistoryIndexing.stepIndex_castSucc ϱ.indexing Density.StepMarks.historyMark _ (H.parent i'.1).2 q
      have h4 := Density.HistoryIndexing.stepIndex_castSucc ϱ.indexing Density.StepMarks.historyMark _ (H.parent j'.1).2 q
      rw [← H.index_eq] at h3 h4
      exact h3.trans ((congrArg (fun i ↦ ϱ.index i q) h1).trans h4.symm)
    · by_cases hb : b ∈ B
      · have h3 := Density.HistoryIndexing.stepIndex_last ϱ.indexing Density.StepMarks.historyMark _ (H.parent i'.1).2 b
        have h4 := Density.HistoryIndexing.stepIndex_last ϱ.indexing Density.StepMarks.historyMark _ (H.parent j'.1).2 b
        rw [← H.index_eq] at h3 h4
        exact h3.trans ((congrArg (fun a ↦ Density.StepMarks.historyMark.mark a) (congrFun h2 ⟨b, hb⟩)).trans h4.symm)
      · have hb' : ¬(C.s (n + 1) hk).sites b ⊆ (C.r (n + 1) hk).unionSites U := fun h3 ↦ by
          rw [hB, mem_refine] at hb
          exact hb ((sites_subset_unionSites_iff (C.s_side_dvd_r hk)).1 h3)
        have hs : (CubeSystem.HistorySlot.last hk b).sites = (C.s (n + 1) hk).sites b := rfl
        have h3 : ∀ l : {i' // (ϱ'.density.term i').label.Z (n + 1) = (C.r (n + 1) hk).unionSites U}, ϱ'.index l.1 (CubeSystem.HistorySlot.last hk b) = .trivial := fun l ↦
          hidx l.1 (CubeSystem.HistorySlot.last hk b) (by rw [hs, l.2]; exact hb')
        exact (h3 i').trans (h3 j').symm
  -- the numbers of the regions and of the marks
  have hLR : (C.r (n + 1) hk).side / (C.r n hk.le).side ≤ C.L := by
    refine Nat.div_le_of_le_mul ?_
    rw [C.r_side, C.r_side, pow_succ]
    calc C.M * C.R (n + 1) * (C.L ^ n * C.L) ≤ C.M * C.R n * (C.L ^ n * C.L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk)))
      _ = C.M * C.R n * C.L ^ n * C.L := (mul_assoc _ _ _).symm
  have hMR : (C.r (n + 1) hk).side / (C.s (n + 1) hk).side ≤ C.M := by
    refine Nat.div_le_of_le_mul ?_
    rw [C.r_side, C.s_side, mul_assoc, mul_comm, mul_assoc (C.L * C.M₂)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)))
  have hcS : #S.powerset ≤ 2 ^ (C.L ^ 4 * #U) := by
    rw [card_powerset, hS, card_refine hrr, mul_comm]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hLR 4))
  have hcB : Fintype.card (B → Bool × Bool × Bool) ≤ 2 ^ (3 * C.M ^ 4 * #U) := by
    rw [Fintype.card_fun, Fintype.card_coe, hB, card_refine (C.s_side_dvd_r hk), show Fintype.card (Bool × Bool × Bool) = 2 ^ 3 from rfl, ← pow_mul, mul_comm #U, ← mul_assoc]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMR 4)))
  have hsum := tsum_le_card_mul_card_mul (κ := {i' // (ϱ'.density.term i').label.Z (n + 1) = (C.r (n + 1) hk).unionSites U}) (ι := ϱ.density.Index) (R := Finset (C.r n hk.le).Idx) (M := B → Bool × Bool × Bool) (F := fun i' ↦ ∏ X, stepWeight H x W i'.1 X)
    (w := fun i ↦ ∏ Z, W i Z) (E := ENNReal.ofReal (Real.exp (-(x * #U)))) (P := fun i V ↦ (ϱ.density.term i).label.Z n = (C.r n hk.le).unionSites V) S.powerset (fun i' ↦ (H.parent i'.1).1) (fun i' b ↦ (H.parent i'.1).2.answers b.1)
    (fun i' ↦ (C.r n hk.le).inner ((ϱ.density.term (H.parent i'.1).1).label.Z n)) hinj hreg (fun i' ↦ (hun (H.parent i'.1).1).symm) hprod hW
  refine hsum.trans ?_
  calc #S.powerset * (Fintype.card (B → Bool × Bool × Bool) * ENNReal.ofReal (Real.exp (-(x * #U))))
      ≤ (2 ^ (C.L ^ 4 * #U) : ℕ) * ((2 ^ (3 * C.M ^ 4 * #U) : ℕ) * ENNReal.ofReal (Real.exp (-(x * #U)))) := mul_le_mul' (Nat.cast_le.2 hcS) (mul_le_mul' (Nat.cast_le.2 hcB) le_rfl)
    _ = ENNReal.ofReal ((2 ^ (C.L ^ 4 + 3 * C.M ^ 4) * Real.exp (-x)) ^ #U) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, add_mul, pow_add]
        push_cast
        rw [show (#U : ℝ) * -x = -(x * #U) by ring]
        ring
    _ ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ (by positivity) hx)

/-- The mark of a part of the operation: the term, and for every component on which the operation may act its orientation, or nothing if it is left untreated. -/
def operationMark {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} {P : ROperationParams}
    (p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)) :
    Σ i, (ϱ.oldComponents P i → Option (SignedPerm (Fin 4))) :=
  ⟨p.1, fun X ↦ if X.1 ∈ p.2.2.choice.treated then some (p.2.1 X) else none⟩

/-- **The mark determines the index of a part without a first class.** -/
theorem operationIndex_eq_of_operationMark_eq {n : ℕ} {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} {P : ROperationParams}
    {p p' : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)} (hp : p.2.2.choice.first = ∅) (hp' : p'.2.2.choice.first = ∅)
    (h : operationMark p = operationMark p') : operationIndex ϱ P p = operationIndex ϱ P p' := by
  rw [operationIndex_of_first_eq_empty hp, operationIndex_of_first_eq_empty hp']
  obtain ⟨i, r, ρ⟩ := p
  obtain ⟨i', r', ρ'⟩ := p'
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : i = i' := h1
  have h3 := fun X hX ↦ congrFun (eq_of_heq h2) ⟨X, hX⟩
  dsimp only at hp hp' h3 ⊢
  refine congrArg _ (Label.eq_of_operationAnswers_eq fun X hX ↦ Label.operationAnswers_eq_iff.2 ?_)
  have h4 := h3 X hX
  have h5 : X ∈ ρ.choice.treated ↔ X ∈ ρ'.choice.treated := by
    by_cases h6 : X ∈ ρ.choice.treated <;> by_cases h7 : X ∈ ρ'.choice.treated <;> simp_all
  refine ⟨h5, by rw [hp, hp'], ?_⟩
  rw [Label.Orientations.extend_of_mem _ hX, Label.Orientations.extend_of_mem _ hX, hp, hp', sdiff_empty, sdiff_empty]
  show (if X ∈ ρ.choice.treated then r ⟨X, hX⟩ else 1) = if X ∈ ρ'.choice.treated then r' ⟨X, hX⟩ else 1
  by_cases h6 : X ∈ ρ.choice.treated
  · rw [ite_eq_left h6, ite_eq_left (h5.1 h6)] at h4 ⊢
    exact Option.some.inj h4
  · rw [ite_eq_right h6, ite_eq_right fun h7 ↦ h6 (h5.2 h7)]

/-- **The count of an operation** (Core, the proof of `prop:summed-factors`, "An operation"). -/
theorem IsWeightSummable.operation {n : ℕ} {hn : n ≤ C.k} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {ϱ ϱ' : IndexedDensity C G n hn} {W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞}
    (hW : IsWeightSummable ϱ W) (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ') : IsWeightSummable ϱ' (operationWeight H W) := by
  intro U
  -- the components and the region are those of the old term
  have hcomp : ∀ i' X, X ∈ (ϱ.density.term (H.part i').1).label.largeComponents → X ∈ (ϱ'.density.term i').label.largeComponents := fun i' X hX ↦ by
    obtain ⟨hp, -, D, w, F, hF, 𝒜, S, hS, -, -, -, hform⟩ := H.part_spec i'
    have hlab : (ϱ'.density.term i').label = (ϱ.density.term (H.part i').1).label.rLabel (H.part i').2.2.choice (C.lt_L_mul_R_of_le_L hL n) := congrArg (fun t : FormedTerm C G n ↦ t.1.label) hform
    rw [hlab]
    exact Label.mem_largeComponents_rLabel.2 ⟨hX, by rw [hp]; exact notMem_empty X⟩
  have hreg : ∀ i', (ϱ.density.term (H.part i').1).label.Z n = (ϱ'.density.term i').label.Z n := fun i' ↦ by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact Label.unionSites_subset_Z_of_mem_largeComponents (hcomp i' _ (Label.compAt_mem_largeComponents hx)) (Label.mem_unionSites_compAt hx)
    · exact Label.unionSites_subset_Z_of_mem_largeComponents ((H.part_spec i').2.2.mem_largeComponents (Label.compAt_mem_largeComponents hx)) (Label.mem_unionSites_compAt hx)
  -- the product of the weights
  have hprod : ∀ i', ∏ X, operationWeight H W i' X = (768 : ℝ≥0∞)⁻¹ ^ #(ϱ.oldComponents (op n) (H.part i').1) * ∏ X, W (H.part i').1 X := fun i' ↦ by
    let e : (ϱ'.density.term i').label.largeComponents ≃ (ϱ.density.term (H.part i').1).label.largeComponents := {
      toFun X := ⟨X.1, (H.part_spec i').2.2.mem_largeComponents X.2⟩
      invFun X := ⟨X.1, hcomp i' X.1 X.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    have h1 : ∏ X, operationWeight H W i' X = ∏ X : (ϱ.density.term (H.part i').1).label.largeComponents, (if X.1 ∈ ϱ.oldComponents (op n) (H.part i').1 then (768 : ℝ≥0∞)⁻¹ else 1) * W (H.part i').1 X :=
      Fintype.prod_equiv e _ _ fun X ↦ rfl
    have h2 : ϱ.oldComponents (op n) (H.part i').1 ⊆ (ϱ.density.term (H.part i').1).label.largeComponents := fun X hX ↦ (Label.mem_smallOldComponents.1 (mem_filter.1 hX).1).mem_largeComponents
    rw [h1, prod_mul_distrib]
    refine congrArg (· * _) (Eq.trans (prod_congr rfl fun X _ ↦ ?_) (prod_ite_mem_coe h2 _))
    congr
  -- the term and its marks determine the new term
  let g : (Σ i, (ϱ.oldComponents (op n) i → Option (SignedPerm (Fin 4)))) → ℝ≥0∞ := fun t ↦ if (ϱ.density.term t.1).label.Z n = (C.r n hn).unionSites U then (768 : ℝ≥0∞)⁻¹ ^ #(ϱ.oldComponents (op n) t.1) * ∏ X, W t.1 X else 0
  let f : {i' // (ϱ'.density.term i').label.Z n = (C.r n hn).unionSites U} → Σ i, (ϱ.oldComponents (op n) i → Option (SignedPerm (Fin 4))) := fun i' ↦ operationMark (H.part i'.1)
  have hf : Function.Injective f := fun i' j' h ↦
    Subtype.ext (ϱ'.injective_index ((H.part_spec i'.1).2.1.trans ((operationIndex_eq_of_operationMark_eq (H.part_spec i'.1).1 (H.part_spec j'.1).1 h).trans (H.part_spec j'.1).2.1.symm)))
  have hgf : ∀ i' : {i' // (ϱ'.density.term i').label.Z n = (C.r n hn).unionSites U}, ∏ X, operationWeight H W i'.1 X = g (f i') := fun i' ↦ by
    rw [hprod]
    exact (ite_eq_left ((hreg i'.1).trans i'.2)).symm
  have hcard : ∀ k : ℕ, (385 : ℝ≥0∞) ^ k * (768 : ℝ≥0∞)⁻¹ ^ k ≤ 1 := fun k ↦ by
    rw [← mul_pow, ← div_eq_mul_inv]
    exact pow_le_one₀ zero_le (ENNReal.div_le_of_le_mul (by norm_num))
  calc ∑' i' : {i' // (ϱ'.density.term i').label.Z n = (C.r n hn).unionSites U}, ∏ X, operationWeight H W i'.1 X
      = ∑' i', g (f i') := tsum_congr hgf
    _ ≤ ∑' t, g t := tsum_comp_le_tsum_of_injective hf g
    _ = ∑' i, ∑ m : ϱ.oldComponents (op n) i → Option (SignedPerm (Fin 4)), g ⟨i, m⟩ := (tsum_sigma' g).trans (tsum_congr fun i ↦ tsum_fintype _)
    _ ≤ ∑' i, {i | (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U}.indicator (fun i ↦ ∏ X, W i X) i := tsum_le_tsum fun i ↦ by
        by_cases hi : (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U
        · rw [Set.indicator_of_mem (show i ∈ {i | (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U} from hi)]
          have h1 : ∀ m : ϱ.oldComponents (op n) i → Option (SignedPerm (Fin 4)), g ⟨i, m⟩ = (768 : ℝ≥0∞)⁻¹ ^ #(ϱ.oldComponents (op n) i) * ∏ X, W i X := fun m ↦ ite_eq_left hi
          rw [sum_congr rfl fun m _ ↦ h1 m, sum_const, card_univ, Fintype.card_fun, Fintype.card_option, card_signedPerm, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
          push_cast
          exact (mul_le_mul' (hcard _) le_rfl).trans_eq (one_mul _)
        · exact (sum_eq_zero fun m _ ↦ ite_eq_right hi).trans_le zero_le
    _ = ∑' i : {i // (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U}, ∏ X, W i.1 X := (tsum_subtype {i | (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U} fun i ↦ ∏ X, W i X).symm
    _ ≤ 1 := hW U

end StepFrame

end CoreLean.WilsonLoop

end
