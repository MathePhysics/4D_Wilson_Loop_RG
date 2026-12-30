module

public import CoreLean.WilsonLoop.Core.LargeFieldInduction

/-!
# The weight of a chain of components

Core (`BALABAN_CORE.tex`), the proof of `prop:summed-factors`. The numbers `V_n(Z; t)` (`StepFrame.creditWeight`) are bounded by weights which pass from a density to the next one by a simple rule: a step multiplies the weights of the old
components in a component of the new region and gives `exp(-ℓ_n^𝖾)` for every cube of the component, and an operation divides the weight of a component on which it may act by `768`. The Core begins the product again where components merge;
the rule here holds for all components.

* `StepFrame.stepWeight`, `StepFrame.operationWeight`, `StepFrame.Run.chainWeight`: the weights.
* `StepFrame.IsSummedSystem`: the conditions of `prop:summed-factors` on the numbers.
* `StepFrame.Run.creditWeight_mul_exp_le_stepWeight`: the lower bound of the weight of a small and old component by the number `V_h` of its old region.
* `StepFrame.Run.creditWeight_le_chainWeight`, `StepFrame.Run.creditWeight_le_stepWeight`: the numbers `V_n` are at most the weights.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

/-- The cover of a set of cubes in a cube of side `w s_j` has at most `w⁴` cubes. -/
theorem CubeSystem.InCube.card_cover_le {j w : ℕ} (hj : j ≤ C.k) {Y : Finset (C.pi j hj).Idx} (h : C.InCube j w ((C.pi j hj).unionSites Y)) : #(cover (C.pi j hj) (C.r j hj) Y) ≤ w ^ 4 := by
  obtain ⟨_, c, hc⟩ := h
  refine (isSmall_iff_exists_subset_box.2 ⟨c, fun d hd ↦ ?_⟩).card_le
  obtain ⟨e, he, rfl⟩ := mem_cover.1 hd
  have h1 := mem_unionSites.1 (hc (mem_unionSites.2 (by rwa [cubeOf_centre e]) : (C.pi j hj).centre e ∈ (C.pi j hj).unionSites Y))
  rwa [← parent_cubeOf (C.pi_side_dvd_r hj), cubeOf_centre] at h1

namespace StepFrame

/-! ### The weights -/

/-- **The weights after a step**: the product of the weights of the old components in the component, with `e^{-x}` for every cube of `𝗋_{n+1}` in it (Core, `eq:summed-step`). -/
def stepWeight {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (H : Φ.IsStepOf hk K a ϱ ϱ') (x : ℝ)
    (W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞) (i' : ϱ'.density.Index) (X : (ϱ'.density.term i').label.largeComponents) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x * #(cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1)))) *
    ∏ Z : (ϱ.density.term (H.parent i').1).label.largeComponents with (C.pi n hk.le).unionSites Z.1 ⊆ (C.pi (n + 1) hk).unionSites X.1, W (H.parent i').1 Z

/-- **The weights after an operation**: a component on which the operation may act has the factor `1/768 = 1/(2·384)`. -/
def operationWeight {n : ℕ} {hn : n ≤ C.k} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {ϱ ϱ' : IndexedDensity C G n hn} (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ')
    (W : ∀ i : ϱ.density.Index, (ϱ.density.term i).label.largeComponents → ℝ≥0∞) (i' : ϱ'.density.Index) (X : (ϱ'.density.term i').label.largeComponents) : ℝ≥0∞ :=
  (if X.1 ∈ ϱ.oldComponents (op n) (H.part i').1 then (768 : ℝ≥0∞)⁻¹ else 1) * W (H.part i').1 ⟨X.1, (H.part_spec i').2.2.mem_largeComponents X.2⟩

/-- **The weights of the components along a sequence of densities**. -/
def Run.chainWeight {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (e : ℝ) :
    ∀ (j : ℕ) (hj : j ≤ n) (i : (𝓡.after j hj).density.Index), ((𝓡.after j hj).density.term i).label.largeComponents → ℝ≥0∞
  | 0, _ => fun _ _ ↦ 1
  | j + 1, hj => operationWeight (𝓡.isOperationOf j hj) (stepWeight (𝓡.isStepOf j hj) (logInv (Φ.s.ĝ j) ^ e) (𝓡.chainWeight e j (Nat.le_of_succ_le hj)))

/-- **The conditions of `prop:summed-factors`** (Core): those of `prop:large-field-factors`, where the numbers of the credits are formed with one unit more than the cost of a step, and two more conditions on the numbers. The first one pays for the
chain of a small and old component from the order `h`, the second one for the number of the marks of a step. -/
structure IsSummedSystem (Φ : StepFrame C G) (op : ℕ → ROperationParams) (hL : 28 ≤ C.L) (s₀ : LumpedNumbers) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData) : Prop
    extends IsCreditSystem Φ op hL s₀ K heM₁ E₁ β' 𝔠 where
  stepFactor_sub : ∀ (n : ℕ) (hk : n < C.k), Φ.HasStepFactorBound op K heM₁ E₁ β' { 𝔠 with CS := 𝔠.CS - 1 } hk
  chain : ∀ n < C.k, (op (n + 1)).IsActive C (n + 1) →
    16 * 𝔠.boxCredit C Φ.s (n + 1) + 𝔠.stepCredit Φ.s (n + 1) * CreditData.maxClock C op (n + 1) + 100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e + 7 ≤ 𝔠.gain Φ.s (n + 1)
  count : ∀ n < C.k, 2 ^ (C.L ^ 4 + 3 * C.M ^ 4) * Real.exp (-logInv (Φ.s.ĝ n) ^ 𝔠.e) ≤ 1

namespace Run

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {n : ℕ}

/-! ### The chain of a small and old component -/

section Chain

variable {hk : n < C.k} {𝓡 : Φ.Run op hL s₀ K n hk.le} {ϱ : IndexedDensity C G (n + 1) hk} {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index} {X : Finset (C.pi (n + 1) hk).Idx}

/-- A set in `X` which contains `Z_j ∩ X` contains exactly one component of the term of the order `j`. -/
theorem prod_components_eq (hX : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X) {j : ℕ} {hj : j ≤ n} (hag : AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) j hj)
    {Y : ((𝓡.after j hj).density.term (i j hj)).label.largeComponents} (hY : (C.pi j (hj.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z j ∩ (C.pi (n + 1) hk).unionSites X) {S : Finset (Site C.size)}
    (hSX : S ⊆ (C.pi (n + 1) hk).unionSites X) (hS : (ϱ.density.term i').label.Z j ∩ (C.pi (n + 1) hk).unionSites X ⊆ S) (W : ((𝓡.after j hj).density.term (i j hj)).label.largeComponents → ℝ≥0∞) :
    ∏ Z : ((𝓡.after j hj).density.term (i j hj)).label.largeComponents with (C.pi j (hj.trans hk.le)).unionSites Z.1 ⊆ S, W Z = W Y := by
  have h1 : univ.filter (fun Z : ((𝓡.after j hj).density.term (i j hj)).label.largeComponents ↦ (C.pi j (hj.trans hk.le)).unionSites Z.1 ⊆ S) = {Y} := by
    refine eq_singleton_iff_unique_mem.2 ⟨(mem_filter_univ _).2 (hY.trans_subset hS), fun Z hZ ↦ Subtype.ext ?_⟩
    obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Z.2
    have hx : (C.pi j (hj.trans hk.le)).centre c ∈ (C.pi j (hj.trans hk.le)).unionSites Z.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
    exact Label.IsSmallOld.eq_component hag.label Y.2 hY Z.2 hx (hSX ((mem_filter_univ _).1 hZ hx))
  rw [h1, prod_singleton]

/-- **The weight of the chain of a small and old component** (Core, the proof of `prop:summed-factors`, "An operation"): from the order `h` to `n + 1` the component contains exactly one component of the order before and no operation has acted on it, so
that its weight is at least the number `V_h` of its old region with the costs of the steps. -/
theorem creditWeight_mul_exp_le_stepWeight (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) (hnext : 𝓡.IsNext hk ϱ)
    (hA : ∀ j (hj : j ≤ n) l Y, Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj) l Y ≤ 𝓡.chainWeight 𝔠.e j hj l Y)
    (hi : ∀ m (hm : m < n), i m hm.le = ((𝓡.isStepOf m hm).parent ((𝓡.isOperationOf m hm).part (i (m + 1) hm)).1).1) (hi' : i n le_rfl = (hnext.isStepOf.parent i').1) (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') (hXm : X ∈ (ϱ.density.term i').label.largeComponents)
    (hh : (op (n + 1)).oldOrder (n + 1) ≤ n) (Y : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents)
    (hY : (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X) :
    Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after _ hh) (𝓡.clocks _ hh) (i _ hh) Y * ENNReal.ofReal (Real.exp (-(100 ^ 4 * ∑ j ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (n + 1), logInv (Φ.s.ĝ j) ^ 𝔠.e))) ≤
      stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl) i' ⟨X, hXm⟩ := by
  obtain ⟨hXs, hXr⟩ := mem_filter.1 hX
  have hXo : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X := Label.mem_smallOldComponents.1 hXs
  have hlin : 𝓡.IsLineage i := isLineage_of_eq_parent hi
  have hag := agreesNear_of_isLineage hlin (by rw [hi']; exact hnext.isStepOf.isStepChild i') (fun j hj ↦ hΦ.width_ge _ j.succ_pos hj) hX
  -- the cost of a step
  have hstep : ∀ (j : ℕ) (hj : j ≤ n), (op (n + 1)).oldOrder (n + 1) ≤ j → ∀ (Q : ℕ), Q ≤ 100 ^ 4 → ∀ v : ℝ≥0∞, v * ENNReal.ofReal (Real.exp (-(100 ^ 4 * ∑ m ∈ Ico ((op (n + 1)).oldOrder (n + 1)) (j + 1), logInv (Φ.s.ĝ m) ^ 𝔠.e))) ≤
      ENNReal.ofReal (Real.exp (-(logInv (Φ.s.ĝ j) ^ 𝔠.e * Q))) * (v * ENNReal.ofReal (Real.exp (-(100 ^ 4 * ∑ m ∈ Ico ((op (n + 1)).oldOrder (n + 1)) j, logInv (Φ.s.ĝ m) ^ 𝔠.e)))) := fun j hj hhj Q hQ v ↦ by
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [sum_Ico_succ_top hhj]
    have h1 := mul_le_mul_of_nonneg_left (show (Q : ℝ) ≤ 100 ^ 4 by exact_mod_cast hQ) (Real.rpow_nonneg (hΦ.logInv_nonneg j (hj.trans hk.le)) 𝔠.e)
    linarith only [h1]
  have key : ∀ (j : ℕ) (hhj : (op (n + 1)).oldOrder (n + 1) ≤ j) (hj : j ≤ n) (Y' : ((𝓡.after j hj).density.term (i j hj)).label.largeComponents), (C.pi j (hj.trans hk.le)).unionSites Y'.1 = (ϱ.density.term i').label.Z j ∩ (C.pi (n + 1) hk).unionSites X →
      Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after _ hh) (𝓡.clocks _ hh) (i _ hh) Y * ENNReal.ofReal (Real.exp (-(100 ^ 4 * ∑ m ∈ Ico ((op (n + 1)).oldOrder (n + 1)) j, logInv (Φ.s.ĝ m) ^ 𝔠.e))) ≤ 𝓡.chainWeight 𝔠.e j hj (i j hj) Y' := fun j hhj ↦ by
    induction j, hhj using Nat.le_induction with
    | base =>
      intro hj Y' hY'
      obtain rfl : Y' = Y := Subtype.ext (unionSites_injective (hY'.trans hY.symm))
      rw [Ico_self, sum_empty, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
      exact hA _ hh _ _
    | succ j hhj ih =>
      intro hj Y' hY'
      have hj' : j ≤ n := Nat.le_of_succ_le hj
      obtain ⟨Y₁, hY₁m, hY₁⟩ := hXo.exists_component hhj (by omega) (hag j hj' hhj).label
      have h1 := ih hj' ⟨Y₁, hY₁m⟩ hY₁
      have hsp := (𝓡.isOperationOf j hj).part_spec (i (j + 1) hj)
      have hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt ((𝓡.fresh j hj).index l) := fun l ↦ (𝓡.isStepOf j hj).plainAt l
      -- the operation of the order `j + 1` may not act on `Y'`
      have hno : Y'.1 ∉ (𝓡.fresh j hj).oldComponents (op (j + 1)) ((𝓡.isOperationOf j hj).part (i (j + 1) hj)).1 := fun hold ↦ by
        have hYs : ((𝓡.fresh j hj).density.term ((𝓡.isOperationOf j hj).part (i (j + 1) hj)).1).label.IsSmallOld (op (j + 1)).toOperationParams Y'.1 := Label.mem_smallOldComponents.1 (mem_filter.1 hold).1
        obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Y'.2
        have hx : (C.pi (j + 1) (hj.trans hk.le)).centre c ∈ (C.pi (j + 1) (hj.trans hk.le)).unionSites Y'.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
        obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site (hj.trans hk.le) (Nat.succ_pos j) ((C.pi (j + 1) (hj.trans hk.le)).centre c)
        have hqY := (q.sites_subset_iff_of_mem hxq hYs.isUnion_r).2 hx
        have hrem := isRemaining_of_mem_oldComponents hpl hsp.1 hq hold hqY
        rw [← hsp.2.1] at hrem
        obtain ⟨⟨m, hm⟩, c'⟩ := q
        obtain rfl : m = j := by simpa using hq
        rw [(hag (m + 1) hj (hhj.trans m.le_succ)).index m hm c'] at hrem
        exact hXr ⟨⟨m, by omega⟩, c'⟩ (hqY.trans (hY'.subset.trans inter_subset_right)) (hhj.trans m.le_succ) (Nat.succ_lt_succ (Nat.lt_of_succ_le hj)) hrem
      have hQ : #(cover (C.pi (j + 1) (hj.trans hk.le)) (C.r (j + 1) (hj.trans hk.le)) Y'.1) ≤ 100 ^ 4 := CubeSystem.InCube.card_cover_le _ (hY' ▸ hXo.inCube_inter (j + 1) (hhj.trans j.le_succ) (hj.trans n.le_succ))
      show _ ≤ operationWeight (𝓡.isOperationOf j hj) (stepWeight (𝓡.isStepOf j hj) (logInv (Φ.s.ĝ j) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e j hj')) (i (j + 1) hj) Y'
      unfold operationWeight stepWeight
      rw [ite_eq_right hno, one_mul, ← hi j hj, prod_components_eq hXo (hag j hj' hhj) (Y := ⟨Y₁, hY₁m⟩) hY₁ (hY'.subset.trans inter_subset_right)
        ((inter_subset_inter_right (Label.Z_mono _ j.le_succ)).trans hY'.superset)]
      exact (hstep j hj' hhj _ hQ _).trans (mul_le_mul' le_rfl h1)
  obtain ⟨Y₁, hY₁m, hY₁⟩ := hXo.exists_component hh n.lt_succ_self (hag n le_rfl hh).label
  have h1 := key n hh le_rfl ⟨Y₁, hY₁m⟩ hY₁
  unfold stepWeight
  rw [← hi', prod_components_eq hXo (hag n le_rfl hh) (Y := ⟨Y₁, hY₁m⟩) hY₁ subset_rfl inter_subset_right]
  exact (hstep n le_rfl hh _ (CubeSystem.InCube.card_cover_le _ hXo.inCube) _).trans (mul_le_mul' le_rfl h1)

end Chain

/-! ### The numbers `V_n` are at most the weights -/

/-- **A step** (Core, `eq:summed-step`): the numbers `V_{n+1}` of the fresh density are at most the weights. -/
theorem creditWeight_le_stepWeight (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk} (hnext : 𝓡.IsNext hk ϱ)
    (hA : ∀ l Y, Φ.creditWeight op K heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl) l Y ≤ 𝓡.chainWeight 𝔠.e n le_rfl l Y) (i' : ϱ.density.Index) (X : (ϱ.density.term i').label.largeComponents) :
    Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) i' X ≤ stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl) i' X := by
  have hΦ' := hΦ.toIsCreditSystem
  have hc := hΦ.clock (n + 1) hk
  have hb := Nat.sInf_mem (s := {b | Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ i' X b}) (factorBounds_fresh hΦ' 𝓡 hnext i' X).1
  have h1 := factor_mul_exp_credit_le (CS₁ := 𝔠.CS - 1) (fun i Z ↦ (factorBounds hΦ' 𝓡 n le_rfl i Z).1) (fun i ↦ (𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term i) (fun i ↦ (𝓡.last.density.term i).formation.confinedRelics)
    (hΦ.step n hk) (hΦ'.stepCredit_nonneg hk.le) hL hc.K₁_pos hc.K₁_le (hc.ϑ_pos n n.lt_succ_self) (hc.toReal_ϑ n n.lt_succ_self) (hΦ.stepFactor_sub n hk) (fun i X b hb ↦ 𝓡.clock_succ_le_maxClock (hΦ.clock n hk.le) le_rfl X.2 hb)
    (𝓡.isSmallOfPos_clocks n le_rfl) ⟨_, hnext.isStepOf.index_eq i'⟩ X hb
  rw [sub_sub_cancel, one_mul] at h1
  have h2 := h1.trans (prod_le_prod fun Z _ ↦ hA _ Z)
  unfold stepWeight
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl h2)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  rfl

/-- `e^{-7} ≤ 1/768`. -/
theorem ofReal_exp_le_inv_mul {x y : ℝ} (h : x + 7 ≤ y) : ENNReal.ofReal (Real.exp x) ≤ (768 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp y) := by
  have h1 : (768 : ℝ) ≤ Real.exp 7 := by
    have h2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 7
    rw [← Real.exp_nat_mul] at h2
    refine le_trans (by norm_num) (h2.trans_eq (by norm_num))
  have h2 : ENNReal.ofReal (Real.exp x) * 768 ≤ ENNReal.ofReal (Real.exp y) := by
    calc ENNReal.ofReal (Real.exp x) * 768 = ENNReal.ofReal (Real.exp x * 768) := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (Real.exp y) := ENNReal.ofReal_le_ofReal (by
          calc Real.exp x * 768 ≤ Real.exp x * Real.exp 7 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ = Real.exp (x + 7) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.2 h)
  rw [mul_comm, ← ENNReal.div_eq_inv_mul.trans (mul_comm _ _)]
  exact (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))).2 h2

theorem mul_exp_mul_exp_le (t : ℝ≥0∞) {a b c d : ℝ} (h : a + b + 7 ≤ c + d) :
    t * ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) ≤ (768 : ℝ≥0∞)⁻¹ * (t * ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp d)) := by
  rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, mul_left_comm]
  exact mul_le_mul' le_rfl (ofReal_exp_le_inv_mul h)

/-- **An operation** (Core, `eq:summed-operation`): the numbers `V_{n+1}` of the density after the operation are at most the weights. -/
theorem creditWeight_le_operationWeight (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ ϱ' : IndexedDensity C G (n + 1) hk} (hnext : 𝓡.IsNext hk ϱ) (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ') {w : ℕ} (hw : Φ.IsConstructed w ϱ')
    (hA : ∀ j (hj : j ≤ n) l Y, Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj) l Y ≤ 𝓡.chainWeight 𝔠.e j hj l Y) (i' : ϱ'.density.Index) (X : (ϱ'.density.term i').label.largeComponents) :
    Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ' (IsOperationClock (op (n + 1)) (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) ϱ') i' X ≤
      operationWeight H (stepWeight hnext.isStepOf (logInv (Φ.s.ĝ n) ^ 𝔠.e) (𝓡.chainWeight 𝔠.e n le_rfl)) i' X := by
  have hΦ' := hΦ.toIsCreditSystem
  have hfresh := factorBounds_fresh hΦ' 𝓡 hnext
  have hB := creditWeight_le_stepWeight hΦ 𝓡 hnext fun l Y ↦ hA n le_rfl l Y
  have hsec := hΦ.secondClass n hk 𝓡 ϱ ϱ' w hnext H hw fun j hj ↦ factorBounds hΦ' 𝓡 j hj
  have hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l) := fun l ↦ hnext.isStepOf.plainAt l
  obtain ⟨hp, hidx, hterm⟩ := H.part_spec i'
  have hX : X.1 ∈ (ϱ.density.term (H.part i').1).label.largeComponents := hterm.mem_largeComponents X.2
  have hden := hnext.isConstructed.isStepDensity.isDensity.term (H.part i').1
  have hrel := hnext.isStepOf.relicsAt_eq_empty (H.part i').1
  have h8 := hΦ.width_ge (n + 1) n.succ_pos hk
  -- the clock
  obtain ⟨b₀, hb₀⟩ : ∃ b, IsOperationClock (op (n + 1)) (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) ϱ' i' X b := by
    by_cases hc : X.1 ∈ ϱ.oldComponents (op (n + 1)) (H.part i').1
    · exact ⟨0, _, hp, hidx, by rw [ite_eq_left hc]⟩
    · obtain ⟨b, hb⟩ := (hfresh (H.part i').1 ⟨X.1, hX⟩).1
      exact ⟨b, _, hp, hidx, by rw [ite_eq_right hc]; exact hb⟩
  obtain ⟨p₂, hp₂, hidx₂, hb⟩ := Nat.sInf_mem (s := {b | IsOperationClock (op (n + 1)) (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) ϱ' i' X b}) ⟨b₀, hb₀⟩
  rw [fst_eq_of_operationIndex_eq hpl hp₂ hp (hidx₂.symm.trans hidx)] at hb
  unfold creditWeight operationWeight
  generalize sInf {b | IsOperationClock (op (n + 1)) (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) ϱ' i' X b} = b at hb ⊢
  by_cases hc : X.1 ∈ ϱ.oldComponents (op (n + 1)) (H.part i').1
  · rw [ite_eq_left hc] at hb ⊢
    subst hb
    have hXo : (ϱ.density.term (H.part i').1).label.IsSmallOld (op (n + 1)).toOperationParams X.1 := Label.mem_smallOldComponents.1 (mem_filter.1 hc).1
    -- the lineage and the old region
    obtain ⟨i, hi, hch⟩ := 𝓡.exists_lineage_of_index n le_rfl (hnext.isStepOf.parent (H.part i').1).1
    have hlin : 𝓡.IsLineage i := isLineage_of_eq_parent hch
    have hchild : Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) (H.part i').1 := by
      rw [hi]
      exact hnext.isStepOf.isStepChild _
    obtain ⟨hh, Y, hY, -⟩ := exists_old_factor_le hΦ' 𝓡 hlin hchild hc
    have hYu : ∀ Y' : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents, (C.pi _ (hh.trans hk.le)).unionSites Y'.1 = (ϱ.density.term (H.part i').1).label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X.1 → Y' = Y :=
      fun Y' hY' ↦ Subtype.ext (unionSites_injective (hY'.trans hY.symm))
    -- the factor of the component
    have hfac : Φ.factor op K heM₁ E₁ β' (ϱ'.formed i') X ≤ Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) Y * ENNReal.ofReal (Real.exp (-𝔠.gain Φ.s (n + 1))) := by
      have hg : -𝔠.cstar * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar = -𝔠.gain Φ.s (n + 1) := by
        rw [CreditData.gain, neg_mul]
      rw [← hg]
      by_cases ht : X.1 ∈ (H.part i').2.2.choice.treated
      · obtain ⟨hh', Y', hY', h1⟩ := hsec i (H.part i').1 i' hlin hchild _ _ (H.part i').2.2.treatsSmallOld hp hterm X hc ht
        rw [hYu Y' hY'] at h1
        exact h1
      · refine hterm.factor_le_of_untreated hden (H.part i').2.2.treatsSmallOld h8 hrel K heM₁ E₁ β' X hX ((H.part i').2.2.treatable_eq.symm.subset hc) ht fun R ↦ ?_
        obtain ⟨hh', Y', hY', h1⟩ := hΦ.untreated n hk 𝓡 ϱ hnext i (H.part i').1 hlin hchild ⟨X.1, hX⟩ hc R
        rw [hYu Y' hY'] at h1
        exact h1
    have hchain := creditWeight_mul_exp_le_stepWeight hΦ' hnext hA hch hi hc hX hh Y hY
    have h2 := credit_zero_le (𝔠 := 𝔠) (op := op) (Φ := Φ) (hn := hk) (hΦ'.boxCredit_nonneg hk) hXo
    have h3 := hΦ.chain n hk hXo.isActive
    have h4 := hΦ'.reserve_le_credit (hh.trans hk.le) Y.1 (sInf {b | 𝓡.clocks _ hh (i _ hh) Y b})
    have h5 := hΦ.reserve_anti _ (n + 1) (hh.trans n.le_succ) hk
    refine (mul_le_mul' hfac le_rfl).trans (le_trans ?_ (mul_le_mul' le_rfl hchain))
    exact mul_exp_mul_exp_le _ (by linarith only [h2, h3, h4, h5])
  · rw [ite_eq_right hc] at hb ⊢
    rw [one_mul]
    have ht : X.1 ∉ (H.part i').2.2.choice.treated := fun ht ↦ hc ((H.part i').2.2.treatable_eq.subset ((H.part i').2.2.choice.subset_treatable ht))
    exact ((mul_le_mul' (hterm.factor_le hden (H.part i').2.2.treatsSmallOld h8 hrel K heM₁ E₁ β' X hX ht) le_rfl).trans
      (factor_mul_exp_le_creditWeight (hΦ'.stepCredit_nonneg hk) ⟨X.1, hX⟩ hb)).trans (hB (H.part i').1 ⟨X.1, hX⟩)

/-- The weights of the first densities. -/
theorem chainWeight_truncate {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (e : ℝ) {m : ℕ} (hm : m ≤ n) : ∀ j (hj : j ≤ m), (𝓡.truncate hm).chainWeight e j hj = 𝓡.chainWeight e j (hj.trans hm)
  | 0, _ => rfl
  | j + 1, hj => by
      show operationWeight (𝓡.isOperationOf j (hj.trans hm)) (stepWeight (𝓡.isStepOf j (hj.trans hm)) (logInv (Φ.s.ĝ j) ^ e) ((𝓡.truncate hm).chainWeight e j (Nat.le_of_succ_le hj))) = _
      rw [chainWeight_truncate 𝓡 e hm j]
      rfl

/-- **The numbers `V_n` are at most the weights** (Core, the proof of `prop:summed-factors`, "The weight of a chain"), for the densities after their operations. -/
theorem creditWeight_le_chainWeight (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠) : ∀ {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n) (i : (𝓡.after j hj).density.Index) (X : ((𝓡.after j hj).density.term i).label.largeComponents),
    Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj) i X ≤ 𝓡.chainWeight 𝔠.e j hj i X := by
  intro n
  induction n with
  | zero =>
      intro hn 𝓡 j hj i X
      obtain rfl := Nat.le_zero.1 hj
      exact (factorBounds hΦ.toIsCreditSystem 𝓡 0 le_rfl).creditWeight_le_one i X
  | succ n ih =>
      intro hn 𝓡 j hj
      have h0 : ∀ m (hm : m ≤ n) l Y, Φ.creditWeight op K heM₁ E₁ β' 𝔠 (𝓡.after m (hm.trans n.le_succ)) (𝓡.clocks m (hm.trans n.le_succ)) l Y ≤ 𝓡.chainWeight 𝔠.e m (hm.trans n.le_succ) l Y := fun m hm l Y ↦ by
        have h1 := ih (𝓡.truncate n.le_succ) m hm l Y
        rw [clocks_truncate, chainWeight_truncate] at h1
        exact h1
      rcases hj.lt_or_eq with h | rfl
      · exact h0 j (Nat.lt_succ_iff.1 h)
      have h3 := creditWeight_le_operationWeight hΦ (𝓡.truncate n.le_succ) (𝓡.isNext_truncate n.lt_succ_self) (𝓡.isOperationOf n n.lt_succ_self) (𝓡.after_isConstructed (n + 1) le_rfl) (ih (𝓡.truncate n.le_succ))
      rw [clocks_truncate, chainWeight_truncate] at h3
      exact h3

end Run

end StepFrame

end CoreLean.WilsonLoop

end
