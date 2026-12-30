module

public import CoreLean.WilsonLoop.Core.CreditRunStep
public import CoreLean.WilsonLoop.Core.OldOperationComponents
public import CoreLean.WilsonLoop.Core.OperationFactor
public import CoreLean.WilsonLoop.Core.UntreatedFactor
public import CoreLean.WilsonLoop.Core.UntreatedLineage

/-!
# The factors of the components after an operation

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (4): the bound `eq:large-field-factor` for a fresh density gives the bound for the density which the operation forms from it.

* `StepFrame.Run.exists_isLineage`: every term of a fresh density has a lineage.
* `StepFrame.Run.HasSecondClassFactors`: the conclusion of `lem:second-class-factor`.
* `StepFrame.HasFactorBounds.operation`: the bounds after an operation, from the bounds of the components on which it may act.
* `StepFrame.Run.factor_bounds_operation`: the induction step for a sequence of densities.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

namespace StepFrame

/-! ### The operation on one density -/

section Operation

variable {n : ℕ} {hn : n ≤ C.k} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {ϱ ϱ' : IndexedDensity C G n hn} {clk : Clocks ϱ}

/-- The credit of a component on which the operation may act, with the clock zero: it has at most sixteen boxes. -/
theorem credit_zero_le (hμ : 0 ≤ 𝔠.boxCredit C Φ.s n) {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n hn).Idx} (hX : ℓ.IsSmallOld P X) :
    𝔠.credit C Φ.s op hn X 0 ≤ 𝔠.reserve Φ.s n + 16 * 𝔠.boxCredit C Φ.s n + 𝔠.stepCredit Φ.s n * CreditData.maxClock C op n := by
  have h1 : (boxCount (cover (C.pi n hn) (C.r n hn) X) : ℝ) ≤ 16 := by exact_mod_cast hX.isSmall_cover.boxCount_le
  have h2 := mul_le_mul_of_nonneg_left h1 hμ
  unfold CreditData.credit CubeSystem.componentCredit
  rw [Nat.sub_zero]
  split_ifs
  · linarith only [h2]
  · linarith only [hμ]

/-- **The factors of the components after an operation** (Core, the proof of `prop:large-field-factors`, step (4)). The hypotheses `hunt`, `hsec` bound the factors of the components which the operation leaves untreated, with the weights
`1 - P_X`, and those of the components of the second class. -/
theorem HasFactorBounds.operation (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ clk) (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ') (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l))
    (hden : ∀ i, (ϱ.density.term i).IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp) (hrel : ∀ i, (ϱ.density.term i).label.relicsAt n = ∅) (h8 : 8 ≤ (op n).width) (hμ : 0 ≤ 𝔠.boxCredit C Φ.s n)
    (hcond : 16 * 𝔠.boxCredit C Φ.s n + 𝔠.stepCredit Φ.s n * CreditData.maxClock C op n ≤ 𝔠.gain Φ.s n)
    (hunt : ∀ (i : ϱ.density.Index) (X : (ϱ.density.term i).label.largeComponents), X.1 ∈ ϱ.oldComponents (op n) i → ∀ R : SignedPerm (Fin 4),
      ENNReal.ofReal (Real.exp ((ϱ.density.term i).numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi n hn).unionSites X.1) + (ϱ.density.term i).boundaryCost Φ.c ((C.pi n hn).unionSites X.1) +
            (ϱ.density.term i).cellCost Φ.c ((C.pi n hn).unionSites X.1) E₁ β' Φ.s.ĝ)) *
          weightedMass Φ.c Φ.Sp (ϱ.form i) (op n) heM₁ (2 * (op n).aStar) Φ.s.g X (fun x ψ ↦
            ENNReal.ofReal (1 - (ϱ.density.term i).operationAverageFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X.1 R s₀ ((ϱ.form i).replace X x ψ))) ≤ ENNReal.ofReal (Real.exp (-(𝔠.reserve Φ.s n + 𝔠.gain Φ.s n))))
    (hsec : ∀ (i : ϱ.density.Index) (i' : ϱ'.density.Index) (r : Finset (C.pi n (ϱ.formed i).1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : (ϱ.formed i).1.label.RChoice), ρ.TreatsSmallOld (op n).toOperationParams → ρ.first = ∅ →
      Φ.IsOperationTermOf hL K op s₀ ϱ.density.couplings (ϱ.formed i) r ρ (ϱ'.formed i') → ∀ X : (ϱ'.density.term i').label.largeComponents, X.1 ∈ ϱ.oldComponents (op n) i → X.1 ∈ ρ.treated →
        Φ.factor op K heM₁ E₁ β' (ϱ'.formed i') X ≤ ENNReal.ofReal (Real.exp (-(𝔠.reserve Φ.s n + 𝔠.gain Φ.s n)))) :
    Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ' (IsOperationClock (op n) clk ϱ') := by
  intro i' X
  refine ⟨?_, fun b hb ↦ ?_⟩
  · obtain ⟨p, hp, hidx, hterm⟩ := H.exists_part i'
    have hX : X.1 ∈ (ϱ.density.term p.1).label.largeComponents := hterm.mem_largeComponents X.2
    by_cases hc : X.1 ∈ ϱ.oldComponents (op n) p.1
    · exact ⟨0, p, hp, hidx, by rw [ite_eq_left hc]⟩
    · obtain ⟨b, hb⟩ := (h p.1 ⟨X.1, hX⟩).1
      exact ⟨b, p, hp, hidx, by rw [ite_eq_right hc]; exact hb⟩
  · obtain ⟨p, hp, hidx, hb⟩ := hb
    obtain ⟨r, ρ, hρ, htr, hfirst, hterm, -⟩ := IsOperationChild.exists_term H hpl ⟨p, rfl, hp, hidx⟩
    have hX : X.1 ∈ (ϱ.density.term p.1).label.largeComponents := hterm.mem_largeComponents X.2
    by_cases hc : X.1 ∈ ϱ.oldComponents (op n) p.1
    · rw [ite_eq_left hc] at hb
      subst hb
      have h1 : Φ.factor op K heM₁ E₁ β' (ϱ'.formed i') X ≤ ENNReal.ofReal (Real.exp (-(𝔠.reserve Φ.s n + 𝔠.gain Φ.s n))) := by
        by_cases ht : X.1 ∈ ρ.treated
        · exact hsec p.1 i' r ρ hρ hfirst hterm X hc ht
        · exact hterm.factor_le_of_untreated (hden p.1) hρ h8 (hrel p.1) K heM₁ E₁ β' X hX (htr ▸ hc) ht (hunt p.1 ⟨X.1, hX⟩ hc)
      have h2 := credit_zero_le (𝔠 := 𝔠) (op := op) (Φ := Φ) (hn := hn) hμ (Label.mem_smallOldComponents.1 (mem_filter.1 hc).1)
      exact h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith only [h2, hcond])))
    · rw [ite_eq_right hc] at hb
      have ht : X.1 ∉ ρ.treated := fun ht ↦ hc (htr ▸ ρ.subset_treatable ht)
      exact (hterm.factor_le (hden p.1) hρ h8 (hrel p.1) K heM₁ E₁ β' X hX ht).trans ((h p.1 ⟨X.1, hX⟩).2 b hb)

/-- A positive clock belongs to a small component, also after an operation. -/
theorem Clocks.IsSmallOfPos.operation {P : ROperationParams} (h : clk.IsSmallOfPos) : (IsOperationClock P clk ϱ').IsSmallOfPos := by
  rintro i' X b ⟨p, -, -, hb⟩ hpos
  split_ifs at hb
  · exact absurd hb hpos.ne'
  · exact h p.1 X b hb hpos

end Operation

/-! ### The sequence of densities -/

namespace Run

/-- The term and the regions from which a term is formed by a step. -/
def _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.parent {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (H : Φ.IsStepOf hk K a ϱ ϱ') (i' : ϱ'.density.Index) :
    Σ i, (ϱ.density.term i).label.StepTermIndex hk := H.exists_index.choose i'

theorem _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.index_eq {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (H : Φ.IsStepOf hk K a ϱ ϱ') (i' : ϱ'.density.Index) :
    ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark (H.parent i').1 (H.parent i').2 := H.exists_index.choose_spec.2.1 i'

theorem _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.isStepTermOf {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (H : Φ.IsStepOf hk K a ϱ ϱ') (i' : ϱ'.density.Index) :
    Φ.IsStepTermOf hk K ϱ.density.couplings a (ϱ.formed (H.parent i').1) (H.parent i').2 (ϱ'.formed i') := H.exists_index.choose_spec.1 i'

theorem _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.isStepChild {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (H : Φ.IsStepOf hk K a ϱ ϱ') (i' : ϱ'.density.Index) :
    Φ.IsStepChild K a (H.parent i').1 i' := ⟨_, H.isStepTermOf i', H.index_eq i'⟩

/-- The part of the operation, without a first class, from which a term is formed. -/
def _root_.CoreLean.WilsonLoop.StepFrame.IsOperationOf.part {n : ℕ} {hn : n ≤ C.k} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {ϱ ϱ' : IndexedDensity C G n hn} (H : Φ.IsOperationOf hL K op s ϱ ϱ') (i' : ϱ'.density.Index) :
    Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) × (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams (ϱ.oldComponents (op n) i) := (H.exists_part i').choose

theorem _root_.CoreLean.WilsonLoop.StepFrame.IsOperationOf.part_spec {n : ℕ} {hn : n ≤ C.k} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {ϱ ϱ' : IndexedDensity C G n hn} (H : Φ.IsOperationOf hL K op s ϱ ϱ') (i' : ϱ'.density.Index) :
    (H.part i').2.2.choice.first = ∅ ∧ ϱ'.index i' = operationIndex ϱ (op n) (H.part i') ∧ Φ.IsOperationTermOf hL K op s ϱ.density.couplings (ϱ.formed (H.part i').1) (H.part i').2.1.extend (H.part i').2.2.choice (ϱ'.formed i') := (H.exists_part i').choose_spec

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le) {ϱ : IndexedDensity C G (n + 1) hk}

/-- The indices of a fresh density have no mark of an operation of its order. -/
theorem _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.plainAt {a : ℝ} {ϱ₀ : IndexedDensity C G n hk.le} (H : Φ.IsStepOf hk K a ϱ₀ ϱ) (l : ϱ.density.Index) : Density.OperationMarks.historyMark.PlainAt (ϱ.index l) := by
  obtain ⟨π, hπ, hπi, -⟩ := H.exists_index
  exact (IsStepChild.exists_formed (Φ := Φ) (K := K) ⟨(π l).2, hπ l, hπi l⟩).2.2

/-- A term of a fresh density has no relic region of its order. -/
theorem _root_.CoreLean.WilsonLoop.StepFrame.IsStepOf.relicsAt_eq_empty {a : ℝ} {ϱ₀ : IndexedDensity C G n hk.le} (H : Φ.IsStepOf hk K a ϱ₀ ϱ) (l : ϱ.density.Index) : (ϱ.density.term l).label.relicsAt (n + 1) = ∅ := by
  obtain ⟨π, hπ, -⟩ := H.exists_index
  obtain ⟨d, hd⟩ := hπ l
  have h : (ϱ.density.term l).label = stepLabel d.T (π l).2.region (π l).2.R (π l).2.newΛ := congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hd
  rw [h]
  exact Label.relicsAt_step _ _

/-- **Every term has a lineage** (Core, `thm:step-density`(i), `thm:r-operation`(i)): the terms from which it is formed. -/
theorem exists_lineage_of_index {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) (j : ℕ) (hj : j ≤ n) (l : (𝓡.after j hj).density.Index) : ∃ i : ∀ m (hm : m ≤ j), (𝓡.after m (hm.trans hj)).density.Index, i j le_rfl = l ∧
    ∀ m (hm : m < j), i m hm.le = ((𝓡.isStepOf m (hm.trans_le hj)).parent ((𝓡.isOperationOf m (hm.trans_le hj)).part (i (m + 1) hm)).1).1 := by
  induction j with
  | zero =>
    refine ⟨fun m hm ↦ (Nat.le_zero.1 hm).symm.rec (motive := fun m _ ↦ ∀ h : m ≤ n, (𝓡.after m h).density.Index) (fun _ ↦ l) (hm.trans hj), rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ j ih =>
    obtain ⟨i, hi, hch⟩ := ih (Nat.le_of_succ_le hj) ((𝓡.isStepOf j hj).parent ((𝓡.isOperationOf j hj).part l).1).1
    obtain ⟨i₁, h1, h2⟩ : ∃ i₁ : ∀ m (hm : m ≤ j + 1), (𝓡.after m (hm.trans hj)).density.Index, (∀ m (hm : m ≤ j), i₁ m (hm.trans (Nat.le_succ j)) = i m hm) ∧ i₁ (j + 1) le_rfl = l :=
      ⟨fun m hm ↦ if h : m ≤ j then i m h else
          (show j + 1 = m by omega).rec (motive := fun m _ ↦ ∀ h : m ≤ n, (𝓡.after m h).density.Index) (fun _ ↦ l) (hm.trans hj),
        fun m hm ↦ dite_eq_left hm, dite_eq_right (by omega : ¬ j + 1 ≤ j)⟩
    refine ⟨i₁, h2, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | rfl
    · rw [h1 m hm'.le, h1 (m + 1) hm']
      exact hch m hm'
    · rw [h1 m le_rfl, hi, h2]

variable {𝓡} in
/-- The terms from which a term is formed are a lineage. -/
theorem isLineage_of_eq_parent {hn : n ≤ C.k} {𝓡 : Φ.Run op hL s₀ K n hn} {i : ∀ m (hm : m ≤ n), (𝓡.after m hm).density.Index} (h : ∀ m (hm : m < n), i m hm.le = ((𝓡.isStepOf m hm).parent ((𝓡.isOperationOf m hm).part (i (m + 1) hm)).1).1) : 𝓡.IsLineage i := fun m hm ↦ by
  refine ⟨((𝓡.isOperationOf m hm).part (i (m + 1) hm)).1, ?_, ?_⟩
  · rw [h m hm]
    exact (𝓡.isStepOf m hm).isStepChild _
  · have h1 := (𝓡.isOperationOf m hm).part_spec (i (m + 1) hm)
    exact ⟨_, rfl, h1.1, h1.2.1⟩

variable {𝓡} in
/-- Every term of the fresh density after a sequence has a lineage. -/
theorem exists_isLineage (h : 𝓡.IsNext hk ϱ) (i' : ϱ.density.Index) : ∃ i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index, 𝓡.IsLineage i ∧ Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i' := by
  obtain ⟨i, hi, hch⟩ := 𝓡.exists_lineage_of_index n le_rfl (h.isStepOf.parent i').1
  exact ⟨i, isLineage_of_eq_parent hch, by rw [hi]; exact h.isStepOf.isStepChild i'⟩

variable (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ)

/-- **The factors of the components of the second class** (Core, `lem:second-class-factor`), for the density `ϱ'` which the operation forms from the fresh density `ϱ` of the order `n + 1` after the sequence `𝓡`. Let `X` be a component of
the second class of the term `i''`, formed from the term `i'` of `ϱ`, and let the terms `i j` of the orders `j ≤ n` be those from which `i'` is formed. Then `Z_h ∩ X` is a component of the region of large fields of `i h`, and
`𝔗^rel_{n+1}(X) ≤ 𝔗^rel_h(Z_h ∩ X) exp(-c_⋆ ℓ^{p_⋆})`. -/
def HasSecondClassFactors (cstar pstar : ℝ) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index) (i'' : ϱ'.density.Index), 𝓡.IsLineage i → Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i' →
    ∀ (r : Finset (C.pi (n + 1) (ϱ.formed i').1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : (ϱ.formed i').1.label.RChoice), ρ.TreatsSmallOld (op (n + 1)).toOperationParams → ρ.first = ∅ →
      Φ.IsOperationTermOf hL K op s₀ ϱ.density.couplings (ϱ.formed i') r ρ (ϱ'.formed i'') → ∀ X : (ϱ'.density.term i'').label.largeComponents, X.1 ∈ ϱ.oldComponents (op (n + 1)) i' → X.1 ∈ ρ.treated →
        ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, ∃ Y : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents,
          (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X.1 ∧
          Φ.factor op K heM₁ E₁ β' (ϱ'.formed i'') X ≤ Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) Y * ENNReal.ofReal (Real.exp (-cstar * logInv (Φ.s.ĝ (n + 1)) ^ pstar))

variable {𝓡 heM₁ E₁ β'}

/-- **The factors after an operation, for a sequence of densities** (Core, the proof of `prop:large-field-factors`, step (4)): the bounds of the earlier orders, of the fresh density, and the factors of the untreated components and of those
of the second class give the bounds of the density after the operation. -/
theorem factor_bounds_operation {𝔠 : CreditData} {ϱ' : IndexedDensity C G (n + 1) hk} {clk : Clocks ϱ} (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ clk) (hnext : 𝓡.IsNext hk ϱ) (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ')
    (hprev : ∀ j (hj : j ≤ n), Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 (𝓡.after j hj) (𝓡.clocks j hj)) (hunt : 𝓡.HasUntreatedFactors heM₁ E₁ β' 𝔠.cstar 𝔠.pstar ϱ) (hsec : 𝓡.HasSecondClassFactors heM₁ E₁ β' 𝔠.cstar 𝔠.pstar ϱ ϱ')
    (h8 : 8 ≤ (op (n + 1)).width) (hμ : ∀ j ≤ n + 1, 0 ≤ 𝔠.boxCredit C Φ.s j) (hω : ∀ j ≤ n + 1, 0 ≤ 𝔠.stepCredit Φ.s j) (hι : ∀ j ≤ n + 1, 𝔠.reserve Φ.s (n + 1) ≤ 𝔠.reserve Φ.s j)
    (hcond : 16 * 𝔠.boxCredit C Φ.s (n + 1) + 𝔠.stepCredit Φ.s (n + 1) * CreditData.maxClock C op (n + 1) ≤ 𝔠.gain Φ.s (n + 1)) :
    Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ' (IsOperationClock (op (n + 1)) clk ϱ') := by
  -- the factor of the old region
  have hold : ∀ (j : ℕ) (hj : j ≤ n) (i : (𝓡.after j hj).density.Index) (Y : ((𝓡.after j hj).density.term i).label.largeComponents),
      Φ.factor op K heM₁ E₁ β' ((𝓡.after j hj).formed i) Y * ENNReal.ofReal (Real.exp (-𝔠.cstar * logInv (Φ.s.ĝ (n + 1)) ^ 𝔠.pstar)) ≤ ENNReal.ofReal (Real.exp (-(𝔠.reserve Φ.s (n + 1) + 𝔠.gain Φ.s (n + 1)))) := fun j hj i Y ↦ by
    obtain ⟨⟨b, hb⟩, h1⟩ := hprev j hj i Y
    refine (mul_le_mul' (h1 b hb) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : 𝔠.reserve Φ.s j ≤ 𝔠.credit C Φ.s op (hj.trans hk.le) Y.1 b := by
      have h3 := mul_nonneg (hω j (hj.trans (Nat.le_succ n))) (Nat.cast_nonneg (α := ℝ) (CreditData.maxClock C op j - b))
      have h4 := mul_nonneg (hμ j (hj.trans (Nat.le_succ n))) (Nat.cast_nonneg (α := ℝ) (boxCount (cover (C.pi j (hj.trans hk.le)) (C.r j (hj.trans hk.le)) Y.1)))
      unfold CreditData.credit CubeSystem.componentCredit
      split_ifs
      · linarith only [h3, h4]
      · linarith only [h3]
    have h5 := hι j (hj.trans (Nat.le_succ n))
    rw [CreditData.gain]
    linarith only [h2, h5]
  refine h.operation H (fun l ↦ hnext.isStepOf.plainAt l) (fun i ↦ hnext.isConstructed.isStepDensity.isDensity.term i) (fun i ↦ hnext.isStepOf.relicsAt_eq_empty i) h8 (hμ _ le_rfl) hcond (fun i' X hX R ↦ ?_) fun i' i'' r ρ hρ hfirst hterm X hX hXt ↦ ?_
  · obtain ⟨i, hi, hi'⟩ := exists_isLineage hnext i'
    obtain ⟨hh, Y, -, h1⟩ := hunt i i' hi hi' X hX R
    exact h1.trans (hold _ hh _ Y)
  · obtain ⟨i, hi, hi'⟩ := exists_isLineage hnext i'
    obtain ⟨hh, Y, -, h1⟩ := hsec i i' i'' hi hi' r ρ hρ hfirst hterm X hX hXt
    exact h1.trans (hold _ hh _ Y)

end Run

end StepFrame

end CoreLean.WilsonLoop

end
