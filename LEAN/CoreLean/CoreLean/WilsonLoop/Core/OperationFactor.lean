module

public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.OperationBareDensity
public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.UntreatedChainConfigs

/-!
# The factors of the untreated components after an operation

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (4): the relative factor of a component on which the operation does not act is at most the old one, and that of a component which the operation leaves untreated is
at most the old one with the weight `1 - P_X`, for the orientation of the box at which it is largest.

* `CoreTerm.weightedMass_sum_le`, `CoreTerm.mul_weightedMass_mean_le`: the factor with a sum and with a mean of weights.
* `DensityTerm.ComponentForm.ROperationData.relativeFactor_rNewTerm_le`: the relative factor of an untreated component after an operation.
* `StepFrame.IsOperationTermOf.factor_le`, `StepFrame.IsOperationTermOf.factor_le_of_untreated`: the two cases.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-! ### Sums and means of weights -/

namespace CoreTerm

variable {t : CoreTerm C G n} (c : DensityConstants C G) (Sp : DensitySpaces N C) (f : t.ComponentForm) (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents)

/-- The factor with a sum of weights is at most the sum of the factors. -/
theorem weightedMass_sum_le {ι : Type*} (s : Finset ι) (p : ι → t.Field → f.Φ X → ℝ≥0∞) :
    weightedMass c Sp f P heM₁ a g X (fun x ψ ↦ ∑ i ∈ s, p i x ψ) ≤ ∑ i ∈ s, weightedMass c Sp f P heM₁ a g X (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := weightedMass_const_mul_le c Sp f P heM₁ a g X 0 fun _ _ ↦ 1
    simpa using h
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (weightedMass_add_le c Sp f P heM₁ a g X _ _).trans (add_le_add le_rfl ih)

/-- The factor with a mean of weights is at most every common bound of the factors. -/
theorem mul_weightedMass_mean_le {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → t.Field → f.Φ X → ℝ≥0∞) {A B : ℝ≥0∞} (h : ∀ i, A * weightedMass c Sp f P heM₁ a g X (p i) ≤ B) :
    A * weightedMass c Sp f P heM₁ a g X (fun x ψ ↦ ((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) * ∑ i, p i x ψ) ≤ B := by
  have h0 : (Fintype.card ι : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc A * weightedMass c Sp f P heM₁ a g X (fun x ψ ↦ ((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) * ∑ i, p i x ψ)
      ≤ A * (((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) * ∑ i, weightedMass c Sp f P heM₁ a g X (p i)) :=
        mul_le_mul' le_rfl ((weightedMass_const_mul_le c Sp f P heM₁ a g X _ _).trans (mul_le_mul' le_rfl (weightedMass_sum_le c Sp f P heM₁ a g X univ p)))
    _ = ((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) * ∑ i, A * weightedMass c Sp f P heM₁ a g X (p i) := by rw [mul_left_comm, mul_sum]
    _ ≤ ((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) * ∑ _i : ι, B := mul_le_mul' le_rfl (sum_le_sum fun i _ ↦ h i)
    _ = B := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, inv_mul_cancel₀ h0, ENNReal.coe_one, one_mul]

end CoreTerm

/-! ### The operation -/

namespace DensityTerm.ComponentForm.ROperationData

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {ρ : t.label.RChoice} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}
  {c : DensityConstants C G} {w : f.RWeights P ρ} {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C (RPending f P ρ)} {S : Set (f.RSpace P hL ρ)} {hS : MeasurableSet S}
  {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- **The number `a_X` of an untreated component does not decrease** under an operation. -/
theorem componentFactorExponent_le_rNewTerm (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width) {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents)
    (hYt : Y ∉ ρ.treated) {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} (g : ℕ → ℝ) (y : f.RSpace P hL ρ) :
    t.label.componentFactorExponent Y c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data (D.basePoint y)) ≤
      (D.rNewTerm hL r c w F hF 𝒜 S hS).label.componentFactorExponent Y c heM₁ a (invCouplingSq g (D.rNewTerm hL r c w F hF 𝒜 S hS).action.cutoff n) ((D.rNewTerm hL r c w F hF 𝒜 S hS).data y) := by
  refine le_iInf₂ fun U hU ↦ componentFactorExponent_le_of_eqOn (fun x hx ↦ ?_) ?_
  · exact invCouplingSq_congr_cutoff fun i hi ↦ (hk.cutoff Y hY hYt i hi x hx).symm
  · refine componentConfigs_rLabel_subset (hLR := C.lt_L_mul_R_of_le_L hL n) hρ h8 hY hYt _ (D.rBlock y) ?_
    rw [← D.data_rNewTerm hL r c w F hF 𝒜 S hS y]
    exact hU

/-- **The relative factor of an untreated component after an operation** (Core, the proof of `prop:large-field-factors`, step (4)): it is at most the old one with the weight `θ`, if `θ` bounds the quotient of the factors of the measures. -/
theorem relativeFactor_rNewTerm_le (ht : t.IsDensityTerm c Dc Sp) (hk : D.IsKept hL 𝒜 S) (hρ : ρ.TreatsSmallOld P.toOperationParams) (h8 : 8 ≤ P.width) (hrel : t.label.relicsAt n = ∅)
    (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hY : Y.1 ∈ t.label.largeComponents) (hYt : Y.1 ∉ ρ.treated) {θ : t.Field → ℝ≥0∞}
    (hwt : ∀ y : f.RSpace P hL ρ, (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞) ≤ θ (D.basePoint y) * f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1)
    (op : ℕ → ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (g ĝ : ℕ → ℝ) (γr E₁ β' : ℝ) :
    relativeFactor c g op γr Sp heM₁ E₁ β' ĝ (D.rNewForm hL r c w F hF 𝒜 S hS) Y ≤
      ENNReal.ofReal (Real.exp (t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites Y.1) + t.boundaryCost c ((C.pi n t.label.ord_le).unionSites Y.1) + t.cellCost c ((C.pi n t.label.ord_le).unionSites Y.1) E₁ β' ĝ)) *
        weightedMass c Sp f (op n) heM₁ (2 * (op n).aStar) g ⟨Y.1, hY⟩ (fun x ψ ↦ θ (f.replace ⟨Y.1, hY⟩ x ψ)) := by
  have hrel' : ∀ q ∈ t.label.relics, q.1 < n := fun q hq ↦
    lt_of_le_of_ne (t.label.relic_scale q hq).2 fun h1 ↦ notMem_empty q (hrel ▸ Label.mem_relicsAt.2 ⟨hq, h1⟩)
  have hfree : t.label.componentBonds Y.1 ∩ t.label.toDomainSeq.layerBonds n t.label.ord_le = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    refine (Label.mem_componentBonds.1 h1).2 ?_
    rw [Label.haarBonds_eq_innerBonds _ hrel]
    exact Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 h2).1
  rw [← numbersCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S) (hQ := hS) hρ h8 hY hYt hrel',
    ← boundaryCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S) (hQ := hS) hρ h8 hY hYt,
    ← cellCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S) (hQ := hS) hρ h8 hY hYt]
  refine mul_le_mul' le_rfl ?_
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : f.RSpace P hL ρ → ℝ≥0∞, p₁ = fun y ↦ EReal.exp (-(ENNReal.toEReal ((D.rNewTerm hL r c w F hF 𝒜 S hS).label.componentFactorExponent Y.1 c heM₁ (2 * (op n).aStar)
    (invCouplingSq g (D.rNewTerm hL r c w F hF 𝒜 S hS).action.cutoff n) ((D.rNewTerm hL r c w F hF 𝒜 S hS).data y)))) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : t.Field → ℝ≥0∞, p = fun x ↦ θ x * EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent Y.1 c heM₁ (2 * (op n).aStar) (invCouplingSq g t.action.cutoff n) (t.data x)))) := ⟨_, rfl⟩
  have h := leastMass_bareDensity_rNewTerm_le_of_weight_le (F := F) (hF := hF) (hS := hS) (r := r) (c := c) ht hk hρ h8 Y hY hYt hfree (op n) (op n) (p₁ := p₁) (p := p) hwt fun y ↦ by
    rw [hp₁, hp]
    dsimp only
    rw [mul_comm]
    exact mul_le_mul' le_rfl (EReal.exp_monotone (EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (componentFactorExponent_le_rNewTerm hk hρ h8 hY hYt g y))))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rw [componentMass_eq_leastMass]
    refine congrArg (leastMass (D.rNewForm hL r c w F hF 𝒜 S hS) (op n) Y) (funext fun x ↦ funext fun ψ ↦ ?_)
    rw [massDensity_eq, hp₁]
  · unfold weightedMass
    refine congrArg (leastMass f (op n) ⟨Y.1, hY⟩) (funext fun x ↦ funext fun ψ ↦ ?_)
    rw [massDensity_eq, hp, mul_assoc]

/-- **The factor of the measure of a component which the operation may treat and leaves untreated** (Core, `def:r-operation`(ii)), with the mean over the orientations of the box. -/
theorem weight_rNewTerm_le_mean {𝔫 : StageNumbers C G} {s : ℝ} (hw : D.IsOperationWeights hL r 𝔫 s w) (Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hYa : Y.1 ∈ ρ.treatable) (hYt : Y.1 ∉ ρ.treated)
    (y : f.RSpace P hL ρ) : (w.weight Y (D.rBlock y) (y.2 Y) : ℝ≥0∞) ≤
      ((Fintype.card (SignedPerm (Fin 4)) : ℝ≥0)⁻¹ : ℝ≥0) * (∑ R : SignedPerm (Fin 4), ENNReal.ofReal (1 - t.operationAverageFactor P hL 𝔫 Y.1 R s (D.basePoint y))) * f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1 := by
  have h0 : ∀ R, 0 ≤ 1 - t.operationAverageFactor P hL 𝔫 Y.1 R s (D.basePoint y) := fun R ↦ (t.one_sub_operationAverageFactor_mem_Icc P hL 𝔫 (D.basePoint y)).1
  rw [← ENNReal.ofReal_sum_of_nonneg fun R _ ↦ h0 R, ← ENNReal.ofReal_coe_nnreal (p := (Fintype.card (SignedPerm (Fin 4)) : ℝ≥0)⁻¹), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_coe_nnreal (p := f.weight Y.1 (t.toBlock (D.basePoint y)) (y.2 Y).1), ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) (sum_nonneg fun R _ ↦ h0 R)), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((hw.untreated y Y hYa hYt).trans_le (le_of_eq ?_))
  rw [card_signedPerm]
  push_cast
  ring

end DensityTerm.ComponentForm.ROperationData

namespace StepFrame

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {D₀ : DensityCouplings N C} {t u : FormedTerm C G n} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice} {Dc : DensityCouplings N C}

/-- A component of the new label is one of the old label, if there is no first class. -/
theorem IsOperationTermOf.mem_largeComponents (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) {X : Finset (C.pi n t.1.label.ord_le).Idx} (hX : X ∈ u.1.label.largeComponents) : X ∈ t.1.label.largeComponents := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, -, -, -, rfl⟩ := h
  exact ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL n)).1 hX).1

/-- **A component on which the operation may not act keeps its factor** (Core, the proof of `prop:large-field-factors`, step (4)). -/
theorem IsOperationTermOf.factor_le (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp) (hρ : ρ.TreatsSmallOld (op n).toOperationParams) (h8 : 8 ≤ (op n).width) (hrel : t.1.label.relicsAt n = ∅)
    (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (X : u.1.label.largeComponents) (hX : X.1 ∈ t.1.label.largeComponents) (hXt : X.1 ∉ ρ.treated) :
    Φ.factor op K heM₁ E₁ β' u X ≤ Φ.factor op K heM₁ E₁ β' t ⟨X.1, hX⟩ := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, hw, hk, -, rfl⟩ := h
  refine (D.relativeFactor_rNewTerm_le ht hk hρ h8 hrel X hX hXt (θ := fun _ ↦ 1) (fun y ↦ ?_) op heM₁ Φ.s.g Φ.s.ĝ K.𝔫.F.γr E₁ β').trans (le_of_eq ?_)
  · rw [one_mul]
    exact ENNReal.coe_le_coe.2 (D.weight_rNewTerm_le (c := Φ.c) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hw X hXt y)
  · rw [weightedMass_one]
    rfl

/-- **The factor of a component which the operation leaves untreated** (Core, the proof of `prop:large-field-factors`, step (4)): it is at most every bound of the old one with the weights `1 - P_X`, for all orientations of the box. -/
theorem IsOperationTermOf.factor_le_of_untreated (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) (ht : t.1.IsDensityTerm Φ.c Dc Φ.Sp) (hρ : ρ.TreatsSmallOld (op n).toOperationParams) (h8 : 8 ≤ (op n).width) (hrel : t.1.label.relicsAt n = ∅)
    (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (X : u.1.label.largeComponents) (hX : X.1 ∈ t.1.label.largeComponents) (hXa : X.1 ∈ ρ.treatable) (hXt : X.1 ∉ ρ.treated) {B : ℝ≥0∞}
    (hB : ∀ R : SignedPerm (Fin 4), ENNReal.ofReal (Real.exp (t.1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi n t.1.label.ord_le).unionSites X.1) + t.1.boundaryCost Φ.c ((C.pi n t.1.label.ord_le).unionSites X.1) +
          t.1.cellCost Φ.c ((C.pi n t.1.label.ord_le).unionSites X.1) E₁ β' Φ.s.ĝ)) *
        weightedMass Φ.c Φ.Sp t.2 (op n) heM₁ (2 * (op n).aStar) Φ.s.g ⟨X.1, hX⟩ (fun x ψ ↦ ENNReal.ofReal (1 - t.1.operationAverageFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X.1 R s (t.2.replace ⟨X.1, hX⟩ x ψ))) ≤ B) :
    Φ.factor op K heM₁ E₁ β' u X ≤ B := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, hw, hk, -, rfl⟩ := h
  exact (D.relativeFactor_rNewTerm_le ht hk hρ h8 hrel X hX hXt
    (θ := fun x ↦ ((Fintype.card (SignedPerm (Fin 4)) : ℝ≥0)⁻¹ : ℝ≥0) * ∑ R : SignedPerm (Fin 4), ENNReal.ofReal (1 - t.1.operationAverageFactor (op n) hL (Φ.c.stageNumbers Φ.s.g) X.1 R s x))
    (D.weight_rNewTerm_le_mean (c := Φ.c) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS) hw X hXa hXt) op heM₁ Φ.s.g Φ.s.ĝ K.𝔫.F.γr E₁ β').trans (mul_weightedMass_mean_le _ _ _ _ _ _ _ _ _ hB)

end StepFrame

end CoreLean.WilsonLoop

end
