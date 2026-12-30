module

public import CoreLean.WilsonLoop.Core.ClockBound
public import CoreLean.WilsonLoop.Core.CreditNumbers

/-!
# The factors of the regions of large fields

Core (`BALABAN_CORE.tex`), `prop:large-field-factors`, the induction along the construction: the bound `eq:large-field-factor` passes through a step (`HasFactorBounds.step`) and through an operation (`Run.factor_bounds_operation`),
and the initial density has no region of large fields.

* `StepFrame.Run.truncate`: the first densities of a sequence.
* `StepFrame.IsCreditSystem`: the conditions on the numbers, and the factors after a step and after an operation.
* `StepFrame.Run.factorBounds`: the bound for all densities of a sequence.
* `StepFrame.Run.factorBounds_fresh`: the bound for the fresh density after a sequence.
* `StepFrame.Run.exists_old_factor_le`: the last statement of the proposition.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}

namespace Run

variable {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn)

/-- **The first densities of a sequence.** -/
def truncate {m : ℕ} (hm : m ≤ n) : Φ.Run op hL s₀ K m (hm.trans hn) where
  after j hj := 𝓡.after j (hj.trans hm)
  fresh j hj := 𝓡.fresh j (hj.trans_le hm)
  zero := 𝓡.zero
  index_zero := 𝓡.index_zero
  isStepOf j hj := 𝓡.isStepOf j (hj.trans_le hm)
  isOperationOf j hj := 𝓡.isOperationOf j (hj.trans_le hm)
  after_isConstructed j hj := 𝓡.after_isConstructed j (hj.trans hm)
  fresh_isConstructed j hj := 𝓡.fresh_isConstructed j (hj.trans_le hm)
  fresh_isFresh j hj := 𝓡.fresh_isFresh j (hj.trans_le hm)

/-- The clocks of the first densities. -/
theorem clocks_truncate {m : ℕ} (hm : m ≤ n) : ∀ j (hj : j ≤ m), (𝓡.truncate hm).clocks j hj = 𝓡.clocks j (hj.trans hm)
  | 0, _ => rfl
  | j + 1, hj => by
      show IsOperationClock (op (j + 1)) (Φ.IsFreshClock K (Φ.stepFactor (𝓡.fresh j (hj.trans hm))) ((𝓡.truncate hm).clocks j (Nat.le_of_succ_le hj)) (𝓡.fresh j (hj.trans hm))) (𝓡.after (j + 1) (hj.trans hm)) = _
      rw [clocks_truncate hm j]
      rfl

/-- Every fresh density of a sequence is the next one of the densities before it. -/
theorem isNext_truncate {m : ℕ} (hm : m < n) : (𝓡.truncate hm.le).IsNext (hm.trans_le hn) (𝓡.fresh m hm) :=
  ⟨𝓡.isStepOf m hm, 𝓡.fresh_isConstructed m hm, 𝓡.fresh_isFresh m hm⟩

end Run

/-- **The conditions of `prop:large-field-factors`** (Core) on a frame, the operations, and the credit: the conditions of the clocks, `eq:credit-condition` with the numbers of the step (1), and the factors of the components after a step
(`lem:step-relative-factor`), of the untreated components (`lem:untreated-factor`), and of those of the second class (`lem:second-class-factor`, which reads the bounds of the earlier orders). -/
structure IsCreditSystem (Φ : StepFrame C G) (op : ℕ → ROperationParams) (hL : 28 ≤ C.L) (s₀ : LumpedNumbers) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData) : Prop where
  clock : ∀ n ≤ C.k, Φ.IsClockSystem op n
  CS_nonneg : 0 ≤ 𝔠.CS
  cstar_nonneg : 0 ≤ 𝔠.cstar
  logInv_nonneg : ∀ j ≤ C.k, 0 ≤ logInv (Φ.s.ĝ j)
  credit : 𝔠.HasCreditCondition C Φ.s op
  step : ∀ n < C.k, 𝔠.IsStepBounded C Φ.s op n
  reserve_anti : ∀ i j, i ≤ j → j ≤ C.k → 𝔠.reserve Φ.s j ≤ 𝔠.reserve Φ.s i
  width_ge : ∀ j, 1 ≤ j → j ≤ C.k → 8 ≤ (op j).width
  stepFactor : ∀ (n : ℕ) (hk : n < C.k), Φ.HasStepFactorBound op K heM₁ E₁ β' 𝔠 hk
  untreated : ∀ (n : ℕ) (hk : n < C.k) (𝓡 : Φ.Run op hL s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk), 𝓡.IsNext hk ϱ → 𝓡.HasUntreatedFactors heM₁ E₁ β' 𝔠.cstar 𝔠.pstar ϱ
  secondClass : ∀ (n : ℕ) (hk : n < C.k) (𝓡 : Φ.Run op hL s₀ K n hk.le) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) (w : ℕ), 𝓡.IsNext hk ϱ → Φ.IsOperationOf hL K op s₀ ϱ ϱ' → Φ.IsConstructed w ϱ' →
    (∀ j (hj : j ≤ n), Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj)) → 𝓡.HasSecondClassFactors heM₁ E₁ β' 𝔠.cstar 𝔠.pstar ϱ ϱ'

variable {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData}

namespace IsCreditSystem

variable (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠)

include hΦ

theorem stepCredit_nonneg {j : ℕ} (hj : j ≤ C.k) : 0 ≤ 𝔠.stepCredit Φ.s j :=
  mul_nonneg (mul_nonneg (by norm_num) hΦ.CS_nonneg) (Real.rpow_nonneg (hΦ.logInv_nonneg j hj) _)

theorem cubeCost_nonneg {j : ℕ} (hj : j ≤ C.k) : 0 ≤ 𝔠.cubeCost Φ.s j :=
  mul_nonneg (mul_nonneg (by norm_num) hΦ.CS_nonneg) (Real.rpow_nonneg (hΦ.logInv_nonneg j hj) _)

theorem boxCredit_nonneg {j : ℕ} (hj : j ≤ C.k) : 0 ≤ 𝔠.boxCredit C Φ.s j :=
  mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans (CreditData.one_le_rareFactor j))) (hΦ.cubeCost_nonneg hj)

/-- The gain of a failure pays the credit of a component in a cube of side `100s_j` with the clock zero. -/
theorem credit_le_gain {j : ℕ} (hj : j ≤ C.k) : 16 * 𝔠.boxCredit C Φ.s j + 𝔠.stepCredit Φ.s j * CreditData.maxClock C op j ≤ 𝔠.gain Φ.s j := by
  have h1 := hΦ.credit j hj
  have h2 := hΦ.stepCredit_nonneg hj
  have h3 := hΦ.cubeCost_nonneg hj
  have h4 : 𝔠.boxCredit C Φ.s j ≤ 48 * 𝔠.cubeCost Φ.s j := by
    have h5 := mul_le_mul_of_nonneg_right (CreditData.rareFactor_le (C := C) j) h3
    unfold CreditData.boxCredit
    linarith only [h5]
  have h5 : 0 ≤ 𝔠.stepCredit Φ.s j * CreditData.maxClock C op j := mul_nonneg h2 (Nat.cast_nonneg _)
  linarith only [h1, h2, h3, h4, h5]

/-- The credit of a component is at least the reserve. -/
theorem reserve_le_credit {j : ℕ} (hj : j ≤ C.k) (Y : Finset (C.pi j hj).Idx) (b : ℕ) : 𝔠.reserve Φ.s j ≤ 𝔠.credit C Φ.s op hj Y b := by
  have h3 := mul_nonneg (hΦ.stepCredit_nonneg hj) (Nat.cast_nonneg (α := ℝ) (CreditData.maxClock C op j - b))
  have h4 := mul_nonneg (hΦ.boxCredit_nonneg hj) (Nat.cast_nonneg (α := ℝ) (boxCount (cover (C.pi j hj) (C.r j hj) Y)))
  unfold CreditData.credit CubeSystem.componentCredit
  split_ifs
  · linarith only [h3, h4]
  · linarith only [h3]

end IsCreditSystem

namespace Run

variable {n : ℕ}

/-- A positive clock belongs to a small component, along a sequence. -/
theorem isSmallOfPos_clocks {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n) : (𝓡.clocks j hj).IsSmallOfPos := by
  cases j with
  | zero => exact fun i X b hb hb0 ↦ absurd (show b = 0 from hb) hb0.ne'
  | succ m => exact (isSmallOfPos_isFreshClock _ _).operation

/-- The bound for the fresh density, from that of the density before. -/
theorem factorBounds_step (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk} (hϱ : 𝓡.IsNext hk ϱ)
    (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl)) : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) := by
  have hc := hΦ.clock (n + 1) hk
  exact h.step hϱ.isStepOf (fun i ↦ (𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term i) (fun i ↦ (𝓡.last.density.term i).formation.confinedRelics) (hΦ.step n hk) (hΦ.stepCredit_nonneg hk.le) hL hc.K₁_pos hc.K₁_le (hc.ϑ_pos n n.lt_succ_self)
    (hc.toReal_ϑ n n.lt_succ_self) (hΦ.stepFactor n hk) (fun i X b hb ↦ 𝓡.clock_succ_le_maxClock (hΦ.clock n hk.le) le_rfl X.2 hb) (𝓡.isSmallOfPos_clocks n le_rfl)

/-- **The factors of the regions of large fields** (Core, `prop:large-field-factors`, `eq:large-field-factor`): the bound holds for the components of all densities of a sequence after their operations. -/
theorem factorBounds (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) : ∀ {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n), Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj) := by
  intro n
  induction n with
  | zero =>
      intro hn 𝓡 j hj
      obtain rfl := Nat.le_zero.1 hj
      intro i X
      have h0 : ((𝓡.after 0 hj).density.term i).label.largeComponents = ∅ := largeComponents_eq_empty_of_Z_eq_empty (Label.Z_zero _)
      exact absurd (h0.subset X.2) (notMem_empty _)
  | succ n ih =>
      intro hn 𝓡 j hj
      have h0 : ∀ i (hi : i ≤ n), Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 (𝓡.after i (hi.trans n.le_succ)) (𝓡.clocks i (hi.trans n.le_succ)) := fun i hi ↦ by
        have h1 := ih (𝓡.truncate n.le_succ) i hi
        rw [clocks_truncate] at h1
        exact h1
      rcases hj.lt_or_eq with h | rfl
      · exact h0 j (Nat.lt_succ_iff.1 h)
      have hnext := 𝓡.isNext_truncate n.lt_succ_self
      have h1 := ih (𝓡.truncate n.le_succ)
      have h2 := (𝓡.truncate n.le_succ).factorBounds_step hΦ hnext (h1 n le_rfl)
      have h3 := factor_bounds_operation h2 hnext (𝓡.isOperationOf n n.lt_succ_self) h1 (hΦ.untreated n hn _ _ hnext) (hΦ.secondClass n hn _ _ _ _ hnext (𝓡.isOperationOf n n.lt_succ_self) (𝓡.after_isConstructed (n + 1) le_rfl) h1) (hΦ.width_ge _ n.succ_pos hn)
        (fun j hj ↦ hΦ.boxCredit_nonneg (hj.trans hn)) (fun j hj ↦ hΦ.stepCredit_nonneg (hj.trans hn)) (fun j hj ↦ hΦ.reserve_anti j _ hj hn) (hΦ.credit_le_gain hn)
      rw [clocks_truncate] at h3
      exact h3

/-- **The factors of the regions of large fields** (Core, `prop:large-field-factors`), for the fresh density after a sequence. -/
theorem factorBounds_fresh (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk} (hϱ : 𝓡.IsNext hk ϱ) :
    Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ) :=
  𝓡.factorBounds_step hΦ hϱ (factorBounds hΦ 𝓡 n le_rfl)

/-- The bound at the reserve alone. -/
theorem factor_le_reserve (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n) (i : (𝓡.after j hj).density.Index) (Y : ((𝓡.after j hj).density.term i).label.largeComponents) :
    Φ.factor op K heM₁ E₁ β' ((𝓡.after j hj).formed i) Y ≤ ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s j)) := by
  obtain ⟨⟨b, hb⟩, h1⟩ := factorBounds hΦ 𝓡 j hj i Y
  exact (h1 b hb).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hΦ.reserve_le_credit (hj.trans hn) Y.1 b))))

/-- **The old region of a small and old component** (Core, the last statement of `prop:large-field-factors`): `Z_h ∩ X` is a component of the region of large fields of the term of the order `h` from which the term is formed, and its relative
factor is at most `exp(-¼ c_⋆ ℓ_h^{p_⋆})`. The torus is larger than `200s_h` by the condition on its size (`IsClockSystem`, `def:admissible`). -/
theorem exists_old_factor_le (hΦ : Φ.IsCreditSystem op hL s₀ K heM₁ E₁ β' 𝔠) {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk} {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index}
    (hi : 𝓡.IsLineage i) (hi' : Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i') {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') :
    ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, ∃ Y : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents,
      (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X ∧
      Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) Y ≤ ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s ((op (n + 1)).oldOrder (n + 1)))) := by
  obtain ⟨hh, hext, -⟩ := 𝓡.exists_untreatedChain hi hi' (fun j hj ↦ hΦ.width_ge _ j.succ_pos hj) hX
  have hXo : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X := Label.mem_smallOldComponents.1 (mem_filter.1 hX).1
  obtain ⟨Y, hYm, hY⟩ := hXo.exists_component le_rfl hXo.oldOrder_lt hext
  exact ⟨hh, ⟨Y, hYm⟩, hY, factor_le_reserve hΦ 𝓡 _ hh (i _ hh) ⟨Y, hYm⟩⟩

end Run

end StepFrame

end CoreLean.WilsonLoop

end
