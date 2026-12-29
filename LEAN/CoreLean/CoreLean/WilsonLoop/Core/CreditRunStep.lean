module

public import CoreLean.WilsonLoop.Core.CreditStep
public import CoreLean.WilsonLoop.Core.StepComponentPieces

/-!
# The factors of the components of a fresh density

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (3): the bound `eq:large-field-factor` for a density gives the bound for the fresh density which a step forms from it.

* `CoreTerm.stepComp_inl_eq_iff`, `CoreTerm.card_oldIn`: the old components in a component of the new region.
* `StepFrame.HasStepFactorBound`: the bound of the relative factor after a step, `lem:step-relative-factor`, with the numbers of the credits.
* `StepFrame.creditWeight`: the number `V_n(Z; t)` of `prop:summed-factors`, the factor of a component with the exponential of its credit.
* `StepFrame.factor_mul_exp_credit_le`: the count of a step for these numbers, `eq:summed-step`.
* `StepFrame.HasFactorBounds.step`: the induction step.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k}

/-- The region of large fields of a label with confined relic regions is a union of cubes of `𝗋_n`. -/
theorem Label.ConfinedRelics.isUnion_r_Z_self {m : ℕ} {ℓ : Label C m} (h : ℓ.ConfinedRelics) : (C.r m ℓ.ord_le).IsUnion (ℓ.Z m) := by
  cases m with
  | zero =>
    intro x hx
    rw [ℓ.Z_zero] at hx
    exact absurd hx (notMem_empty x)
  | succ m => exact h.isUnion_r_Z le_rfl (Nat.le_add_left 1 m)

namespace StepFrame

/-- The factors of the components of equal terms. -/
theorem factor_congr {m : ℕ} {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {t u : FormedTerm C G m} (h : t = u) (X : t.1.label.largeComponents) (hX : X.1 ∈ u.1.label.largeComponents) :
    Φ.factor op K heM₁ E₁ β' t X = Φ.factor op K heM₁ E₁ β' u ⟨X.1, hX⟩ := by
  subst h
  rfl

namespace StepTermData

variable {K : StepConsts G} {D : DensityCouplings N C} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D t p)

include d in
/-- An old component belongs to the component of the new region in which it lies. -/
theorem stepComp_inl_eq_iff {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents) (Z : t.1.label.largeComponents) :
    stepComp d.T p.region p.R p.newΛ (.inl Z) = X ↔ (C.pi n hk.le).unionSites Z.1 ⊆ (C.pi (n + 1) hk).unionSites X := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, stepComp_inl d.T hx]
    exact Label.mem_unionSites_compAt (Label.Z_subset_step_Z _ d.T.hLR (Label.unionSites_subset_Z_of_mem_largeComponents Z.2 hx))
  · obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents Z.2
    have hx : (C.pi n hk.le).centre c ∈ (C.pi n hk.le).unionSites Z.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
    rw [stepComp_inl d.T hx]
    exact Label.compAt_eq_of_mem hX (h hx)

/-- The number of the old components in a component of the new region. -/
theorem card_oldIn {ϱ : IndexedDensity C G n hk.le} {i : ϱ.density.Index} {p : (ϱ.formed i).1.label.StepTermIndex hk} (d : Φ.StepTermData hk K D (ϱ.formed i) p) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (stepLabel d.T p.region p.R p.newΛ).largeComponents) : Fintype.card (OldIn d.T p.region p.R p.newΛ X) = #(ϱ.componentsIn i ((C.pi (n + 1) hk).unionSites X)) := by
  rw [← card_univ]
  refine card_bij (fun Z _ ↦ Z.1.1) (fun Z _ ↦ mem_filter.2 ⟨Z.1.2, (d.stepComp_inl_eq_iff hX Z.1).1 Z.2⟩) (fun Z _ Z' _ h ↦ Subtype.ext (Subtype.ext h)) fun Z hZ ↦ ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hZ
  exact ⟨⟨⟨Z, h1⟩, (d.stepComp_inl_eq_iff hX ⟨Z, h1⟩).2 h2⟩, mem_univ _, rfl⟩

end StepTermData

variable (Φ) in
/-- **The bound of the relative factor after a step** (Core, `lem:step-relative-factor`), with the numbers of the credits: a failure gains `c_n`, and a cube of the component costs `C_𝖲 ℓ_n^𝖾`. -/
def HasStepFactorBound (op : ℕ → ROperationParams) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData) (hk : n < C.k) : Prop :=
  ∀ (D : DensityCouplings N C) (t : FormedTerm C G n) (p : t.1.label.StepTermIndex hk) (d : Φ.StepTermData hk K D t p), t.1.IsDensityTerm Φ.c D Φ.Sp → ∀ (a : ℝ) (X : (stepLabel d.T p.region p.R p.newΛ).largeComponents),
    Φ.factor op K heM₁ E₁ β' (d.formed a) X ≤ (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' t Z.1) *
      ENNReal.ofReal (Real.exp (-(𝔠.gain Φ.s n * d.failures X) + 𝔠.CS * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)))

/-- A positive clock belongs to a small component. -/
def Clocks.IsSmallOfPos {hn : n ≤ C.k} {ϱ : IndexedDensity C G n hn} (clk : Clocks ϱ) : Prop :=
  ∀ i X b, clk i X b → 0 < b → C.IsSmallComponent hn (cover (C.pi n hn) (C.r n hn) X)

theorem isSmallOfPos_isFreshClock {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} (clk : Clocks ϱ) (ϱ' : IndexedDensity C G (n + 1) hk) : (Φ.IsFreshClock K a clk ϱ').IsSmallOfPos := by
  rintro i' X b ⟨i, p, d, hX, -, -, h⟩ hb
  split_ifs at h with hc
  · exact hc.2.1
  · exact absurd h hb.ne'

/-- **The number `V_n(Z; t)`** (Core, `prop:summed-factors`): the relative factor of a component with the exponential of its credit, at the least of its clocks. -/
def creditWeight {hn : n ≤ C.k} (Φ : StepFrame C G) (op : ℕ → ROperationParams) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData) (ϱ : IndexedDensity C G n hn) (clk : Clocks ϱ) (i : ϱ.density.Index)
    (X : (ϱ.density.term i).label.largeComponents) : ℝ≥0∞ :=
  Φ.factor op K heM₁ E₁ β' (ϱ.formed i) X * ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hn X (sInf {b | clk i X b})))

/-- The number `V_n(Z; t)` is at least the one at any clock. -/
theorem factor_mul_exp_le_creditWeight {hn : n ≤ C.k} {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} (hω : 0 ≤ 𝔠.stepCredit Φ.s n) {ϱ : IndexedDensity C G n hn}
    {clk : Clocks ϱ} {i : ϱ.density.Index} (X : (ϱ.density.term i).label.largeComponents) {b : ℕ} (hb : clk i X b) :
    Φ.factor op K heM₁ E₁ β' (ϱ.formed i) X * ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hn X b)) ≤ Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ clk i X := by
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hω))))
  exact Nat.cast_le.2 (Nat.sub_le_sub_left (Nat.sInf_le hb) _)

/-- The numbers `V_n(Z; t)` are at most one (Core, `eq:large-field-factor`). -/
theorem HasFactorBounds.creditWeight_le_one {hn : n ≤ C.k} {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {ϱ : IndexedDensity C G n hn} {clk : Clocks ϱ}
    (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ clk) (i : ϱ.density.Index) (X : (ϱ.density.term i).label.largeComponents) : Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ clk i X ≤ 1 := by
  obtain ⟨h1, h2⟩ := h i X
  refine (mul_le_mul' (h2 _ (Nat.sInf_mem (s := {b | clk i X b}) h1)) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- **The count of a step for the numbers `V_n`** (Core, `eq:summed-step`): if the factor of the step costs `C ℓ_n^𝖾` for a cube and the credits are formed with `C_𝖲`, the difference `C_𝖲 - C` is left for every cube of the component. -/
theorem factor_mul_exp_credit_le {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' CS₁ : ℝ} {𝔠 : CreditData} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk}
    {clk : Clocks ϱ} (hex : ∀ i (Z : (ϱ.density.term i).label.largeComponents), ∃ b, clk i Z b) (hden : ∀ i, (ϱ.density.term i).IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp) (hconf : ∀ i, (ϱ.density.term i).label.ConfinedRelics)
    (hc : 𝔠.IsStepBounded C Φ.s op n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n) (hL : 28 ≤ C.L) (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n)
    (hfac : Φ.HasStepFactorBound op K heM₁ E₁ β' { 𝔠 with CS := CS₁ } hk) (hN : ∀ i (X : (ϱ.density.term i).label.largeComponents) b, clk i X b → b + 1 ≤ CreditData.maxClock C op n) (hsm : clk.IsSmallOfPos)
    {i : ϱ.density.Index} {i' : ϱ'.density.Index} (hi : ∃ p, ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i p) (X : (ϱ'.density.term i').label.largeComponents) {b : ℕ} (hb : Φ.IsFreshClock K a clk ϱ' i' X b) :
    Φ.factor op K heM₁ E₁ β' (ϱ'.formed i') X * ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hk X b)) *
        ENNReal.ofReal (Real.exp ((𝔠.CS - CS₁) * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1))) ≤
      ∏ Z : (ϱ.density.term i).label.largeComponents with (C.pi n hk.le).unionSites Z.1 ⊆ (C.pi (n + 1) hk).unionSites X.1, Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ clk i Z := by
  obtain ⟨i₀, p, d, hX, hd, hidx, hb⟩ := hb
  -- the parent is determined by the index
  obtain rfl : i₀ = i := by
    obtain ⟨p', hp'⟩ := hi
    refine ϱ.injective_index (funext fun q ↦ ?_)
    have h1 := Density.HistoryIndexing.stepIndex_castSucc ϱ.indexing Density.StepMarks.historyMark i₀ p q
    have h2 := Density.HistoryIndexing.stepIndex_castSucc ϱ.indexing Density.StepMarks.historyMark i p' q
    exact h1.symm.trans ((congrFun (hidx.symm.trans hp') _).trans h2)
  have hcd := d.card_oldIn hX
  -- clocks of the old components in the component
  obtain ⟨bf, hbf, hb'⟩ : ∃ bf : OldIn d.T p.region p.R p.newΛ X.1 → ℕ, (∀ Z, clk i₀ Z.1.1 (bf Z)) ∧
      if d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ∧ Fintype.card (OldIn d.T p.region p.R p.newΛ X.1) = 1 then ∃ Z, b = bf Z + 1 else b = 0 := by
    by_cases hc : d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1) ∧ #(ϱ.componentsIn i₀ ((C.pi (n + 1) hk).unionSites X.1)) = 1
    · rw [ite_eq_left hc] at hb
      obtain ⟨Z, hZ, b₁, hb₁, rfl⟩ := hb
      obtain ⟨h1, h2⟩ := mem_filter.1 hZ
      obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : OldIn d.T p.region p.R p.newΛ X.1, Z₀.1.1 = Z := ⟨⟨⟨Z, h1⟩, (d.stepComp_inl_eq_iff hX ⟨Z, h1⟩).2 h2⟩, rfl⟩
      refine ⟨fun _ ↦ b₁, fun Z' ↦ ?_, ?_⟩
      · rw [Fintype.card_le_one_iff.1 (hcd.trans hc.2.2).le Z' Z₀, hZ₀]
        exact hb₁
      · rw [ite_eq_left ⟨hc.1, hc.2.1, hcd.trans hc.2.2⟩]
        exact ⟨Z₀, rfl⟩
    · rw [ite_eq_right hc] at hb
      choose bf hbf using fun Z : OldIn d.T p.region p.R p.newΛ X.1 ↦ hex i₀ Z.1
      exact ⟨bf, hbf, by rw [ite_eq_right fun h1 ↦ hc ⟨h1.1, h1.2.1, hcd.symm.trans h1.2.2⟩]; exact hb⟩
  have hun := (hconf i₀).isUnion_r_Z_self
  have key : 𝔠.credit C Φ.s op hk X.1 b + 𝔠.CS * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) ≤
      ∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z) + 𝔠.gain Φ.s n * d.failures ⟨X.1, hX⟩ := hc.credit_step_le hk hL (fun Z : OldIn d.T p.region p.R p.newΛ X.1 ↦ cover (C.pi n hk.le) (C.r n hk.le) Z.1.1) (fun Z ↦ (isTouchConn_of_mem_touchComponents Z.1.2).cover (C.pi_side_dvd_r hk.le)) bf
      (fun Z hZ ↦ hsm i₀ _ _ (hbf Z) hZ) (fun Z ↦ hN i₀ Z.1 _ (hbf Z)) (compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) (d.failures ⟨X.1, hX⟩) b
      (d.boxCount_compCubes_le hK hK1 hϑ hϑc hun ⟨X.1, hX⟩) (fun hf ↦ by
        obtain ⟨h1, h2⟩ := d.compCubes_eq_of_failures_eq_zero hK hK1 hϑ hϑc hun ⟨X.1, hX⟩ hf
        exact ⟨h1, fun Z hZ ↦ ⟨(h2 Z hZ).1, fun h3 ↦ ((h2 Z hZ).2 h3).1⟩⟩) hb'
  have hfo := hfac ϱ.density.couplings (ϱ.formed i₀) p d (hden i₀) a ⟨X.1, hX⟩
  -- the numbers of the old components
  have hprod : (∏ Z : OldIn d.T p.region p.R p.newΛ X.1, Φ.factor op K heM₁ E₁ β' (ϱ.formed i₀) Z.1) * ENNReal.ofReal (Real.exp (∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z))) ≤
      ∏ Z : (ϱ.density.term i₀).label.largeComponents with (C.pi n hk.le).unionSites Z.1 ⊆ (C.pi (n + 1) hk).unionSites X.1, Φ.creditWeight op K heM₁ E₁ β' 𝔠 ϱ clk i₀ Z := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← prod_mul_distrib]
    refine (prod_le_prod fun Z _ ↦ factor_mul_exp_le_creditWeight hω Z.1 (hbf Z)).trans_eq ?_
    exact (prod_subtype (p := fun Z ↦ stepComp d.T p.region p.R p.newΛ (.inl Z) = X.1) _ (fun Z ↦ (mem_filter_univ Z).trans (d.stepComp_inl_eq_iff hX Z).symm) _).symm
  refine (mul_le_mul' (mul_le_mul' ((factor_congr hd X hX).trans_le hfo) le_rfl) le_rfl).trans (le_trans ?_ hprod)
  rw [mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have h1 : -(𝔠.gain Φ.s n * d.failures ⟨X.1, hX⟩) + CS₁ * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1) +
      (𝔠.credit C Φ.s op hk X.1 b + (𝔠.CS - CS₁) * logInv (Φ.s.ĝ n) ^ 𝔠.e * #(compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1)) ≤
      ∑ Z : OldIn d.T p.region p.R p.newΛ X.1, 𝔠.credit C Φ.s op hk.le Z.1.1 (bf Z) := by
    linarith only [key]
  exact h1

/-- **The factors of the components of a fresh density** (Core, the proof of `prop:large-field-factors`, step (3)). -/
theorem HasFactorBounds.step {op : ℕ → ROperationParams} {K : StepConsts G} {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {clk : Clocks ϱ}
    (h : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ clk) (H : Φ.IsStepOf hk K a ϱ ϱ') (hden : ∀ i, (ϱ.density.term i).IsDensityTerm Φ.c ϱ.density.couplings Φ.Sp) (hconf : ∀ i, (ϱ.density.term i).label.ConfinedRelics)
    (hc : 𝔠.IsStepBounded C Φ.s op n) (hω : 0 ≤ 𝔠.stepCredit Φ.s n) (hL : 28 ≤ C.L) (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) (hϑ : 0 < Φ.s.ϑ n) (hϑc : (Φ.c.ϑ n).toReal = Φ.s.ϑ n) (hfac : Φ.HasStepFactorBound op K heM₁ E₁ β' 𝔠 hk)
    (hN : ∀ i (X : (ϱ.density.term i).label.largeComponents) b, clk i X b → b + 1 ≤ CreditData.maxClock C op n) (hsm : clk.IsSmallOfPos) :
    Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ' (Φ.IsFreshClock K a clk ϱ') := by
  intro i' X
  refine ⟨?_, fun b hb ↦ ?_⟩
  · -- there is a clock
    obtain ⟨π, h1, h2, -⟩ := H.exists_index
    obtain ⟨d, hd⟩ := h1 i'
    have hX : X.1 ∈ (stepLabel d.T (π i').2.region (π i').2.R (π i').2.newΛ).largeComponents := by
      have h3 : X.1 ∈ (ϱ'.formed i').1.label.largeComponents := X.2
      rw [hd] at h3
      exact h3
    by_cases hc : d.failures ⟨X.1, hX⟩ = 0 ∧ C.IsSmallComponent hk (cover (C.pi (n + 1) hk) (C.r (n + 1) hk) X.1) ∧ #(ϱ.componentsIn (π i').1 ((C.pi (n + 1) hk).unionSites X.1)) = 1
    · obtain ⟨Z, hZ⟩ := card_pos.1 (hc.2.2.symm ▸ one_pos)
      obtain ⟨b, hb⟩ := (h (π i').1 ⟨Z, (mem_filter.1 hZ).1⟩).1
      exact ⟨b + 1, (π i').1, (π i').2, d, hX, hd, h2 i', by rw [ite_eq_left hc]; exact ⟨Z, hZ, b, hb, rfl⟩⟩
    · exact ⟨0, (π i').1, (π i').2, d, hX, hd, h2 i', by rw [ite_eq_right hc]⟩
  · obtain ⟨i, p, -, -, -, hidx, -⟩ := id hb
    have h1 := factor_mul_exp_credit_le (CS₁ := 𝔠.CS) (fun i Z ↦ (h i Z).1) hden hconf hc hω hL hK hK1 hϑ hϑc hfac hN hsm ⟨p, hidx⟩ X hb
    rw [sub_self, zero_mul, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h1
    have h2 := h1.trans (prod_le_one fun Z _ ↦ h.creditWeight_le_one i Z)
    refine ((ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne') (.inl ENNReal.ofReal_ne_top)).2 h2).trans_eq ?_
    rw [ENNReal.div_eq_inv_mul, mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]

end StepFrame

end CoreLean.WilsonLoop

end
