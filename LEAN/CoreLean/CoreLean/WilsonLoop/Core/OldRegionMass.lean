module

public import CoreLean.WilsonLoop.Core.BareDensity
public import CoreLean.WilsonLoop.Core.ComponentMassBound
public import CoreLean.WilsonLoop.Core.OldComponentOrders
public import CoreLean.WilsonLoop.Core.OldRegionFactor
public import CoreLean.WilsonLoop.Core.OldRegionFields

/-!
# The integral over the fields of the old region

The second display of `lem:old-region-factor` (Core, `BALABAN_CORE.tex`): the integral of `χ_{h,1/2}(F) R_X(F)` against `λ_h` is at most `e^{ω'} 𝔗_h(Z)`, where `R_X(F)` is a measurable majorant of the exponential of minus the action
of the old region with the numbers `Ĉ` of its relic regions.

* `Label.OldRegionFields.exists_majorant_ofComponentForm`: the majorant and the bound of its integral.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.OldRegionFields

/-- The fields of a component `Y ⊆ X` of the term of the order `h`, as a part of the fields of the old region. -/
def componentField {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (hf : f.StateLocal) (H : HistoryTests C G) (hX : ℓ.IsSmallOld P.toOperationParams X) (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X)) (base : f.Fields)
    (Y : t.label.largeComponents) (hYX : (C.pi _ t.label.ord_le).unionSites Y.1 ⊆ (C.pi n ℓ.ord_le).unionSites X) : (ofComponentForm f hf H hX hA base).Φ → f.Φ Y.1 :=
  fun ξ : ∀ Z : {Z : t.label.largeComponents // (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, f.Φ Z.1 ↦ ξ ⟨Y, hYX⟩

theorem measurable_componentField {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (hf : f.StateLocal) (H : HistoryTests C G) (hX : ℓ.IsSmallOld P.toOperationParams X) (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X))
    (base : f.Fields) (Y : t.label.largeComponents) (hYX : (C.pi _ t.label.ord_le).unionSites Y.1 ⊆ (C.pi n ℓ.ord_le).unionSites X) : Measurable (componentField f hf H hX hA base Y hYX) :=
  measurable_pi_apply (X := fun Z : {Z : t.label.largeComponents // (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X} ↦ f.Φ Z.1) ⟨Y, hYX⟩

/-- **The integral over the old region is bounded by its factor** (Core, `lem:old-region-factor`, the second display), for the term `t` of the order `h` from which the label arises in `X`, and its component `Y` with the sites `Z_h ∩ X`: the function
`exp(-A(g''⁻² χ_{W_h}, U_{h,1/2}(F))) ∏ e^Ĉ` has a measurable majorant `R` where the density of `λ_h` and `χ_{h,1/2}` do not vanish, with `∫ R χ_{h,1/2} dλ_h ≤ e^η 𝔗_h(Y)`. -/
theorem exists_majorant_ofComponentForm {c : DensityConstants C G} {Sp : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {g : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hbd : ℓ.HasOldRegionFactorBound P X c heM₁ g η) (hsep : ℓ.Separated)
    {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) (hX : ℓ.IsSmallOld P.toOperationParams X) {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (hf : f.StateLocal) (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X))
    (base : f.Fields) (Y : t.label.largeComponents) (hY : (C.pi _ t.label.ord_le).unionSites Y.1 = ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hcut : ∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (C.pi _ t.label.ord_le).unionSites Y.1, t.action.cutoff i x = φ i x) (P₀ : ROperationParams) :
    let O := ofComponentForm f hf c.historyTests hX hA base
    ∃ R : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ → ℝ≥0∞, Measurable R ∧
      (∀ p, O.density p ≠ 0 → ℓ.boxHalfFactorAt P X (c.stageNumbers g) (O.data p) ≠ 0 →
        ENNReal.ofReal (Real.exp (-(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) ((ℓ.boxHalfMinimiser P X (c.stageNumbers g) (O.data p)).extend (O.data p).background).toConfig).re)) *
          ∏ q ∈ t.relicsIn Y.1, t.relicSup Sp f Y q (componentField f hf c.historyTests hX hA base Y (hY.subset.trans inter_subset_right) p.2) ≤ R p) ∧
      ∫⁻ p, R p ∂O.measure (c.stageNumbers g) ≤ ENNReal.ofReal (Real.exp η) * t.componentMass c Sp f P₀ heM₁ (2 * P.aStar) g Y := by
  intro O
  have hYX : (C.pi _ t.label.ord_le).unionSites Y.1 ⊆ (C.pi n ℓ.ord_le).unionSites X := hY.subset.trans inter_subset_right
  obtain ⟨e, he⟩ : ∃ e, e = componentField f hf c.historyTests hX hA base Y hYX := ⟨_, rfl⟩
  have hem : Measurable e := he ▸ measurable_componentField f hf c.historyTests hX hA base Y hYX
  rw [← he]
  -- `Y` is the only component in `X`
  have huniq : ∀ Z : {Z : t.label.largeComponents // (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X}, Z = ⟨Y, hYX⟩ := fun ⟨Z, hZ⟩ ↦ by
    obtain ⟨d, hd⟩ := Label.nonempty_of_mem_largeComponents Z.2
    have hx : (C.pi _ t.label.ord_le).centre d ∈ (C.pi _ t.label.ord_le).unionSites Z.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
    exact Subtype.ext (Subtype.ext (Label.IsSmallOld.eq_component hA Y.2 hY Z.2 hx (hZ hx)))
  letI hU : Unique {Z : t.label.largeComponents // (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X} := ⟨⟨⟨Y, hYX⟩⟩, huniq⟩
  -- the fields outside the component
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) → t.Field, x₀ = fun V ↦ f.fibrePoint base fun b ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := ⟨_, rfl⟩
  have hx₀m : Measurable x₀ := by
    rw [hx₀]
    have h₂ : Measurable fun (V : ℓ.oldHaarBonds P.toOperationParams X → G.carrier) (b : t.haarBonds) ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then V ⟨b, h⟩ else 1 := by
      refine .of_eval fun b ↦ ?_
      split_ifs with h
      exacts [measurable_pi_apply _, measurable_const]
    exact f.measurable_fibrePoint.comp (measurable_const.prodMk h₂)
  have hpt : ∀ p : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ, f.replace Y (x₀ p.1) (e p.2) = oldRegionPoint f base p := fun p ↦ by
    rw [hx₀, he]
    refine f.split.injective ?_
    rw [DensityTerm.ComponentForm.split_replace, DensityTerm.ComponentForm.split_fibrePoint]
    refine Eq.trans ?_ (DensityTerm.ComponentForm.split_fibrePoint _ _).symm
    refine Prod.ext rfl (funext fun Z ↦ ?_)
    by_cases hZ : Z = Y
    · subst hZ
      refine (Function.update_self ..).trans ?_
      dsimp only
      rw [dite_eq_left hYX]
      rfl
    · have hZX : ¬ (C.pi _ t.label.ord_le).unionSites Z.1 ⊆ (C.pi n ℓ.ord_le).unionSites X := fun h ↦ hZ (congrArg Subtype.val (huniq ⟨Z, h⟩))
      refine (Function.update_of_ne hZ ..).trans ?_
      dsimp only
      rw [dite_eq_right hZX]
  obtain ⟨F, hF, h1, h2⟩ := t.exists_bound_componentMass c Sp f P₀ heM₁ (2 * P.aStar) g Y
  have hFm : Measurable fun p : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ ↦ F (x₀ p.1) (e p.2) :=
    hF.comp ((hx₀m.comp measurable_fst).prodMk (hem.comp measurable_snd))
  refine ⟨fun p ↦ ENNReal.ofReal (Real.exp η) * (F (x₀ p.1) (e p.2) / O.density p), (hFm.div O.measurable_density.coe_nnreal_ennreal).const_mul _, fun p hd hχ ↦ ?_, ?_⟩
  · -- the majorant
    have hdens : O.density p = if c.historyTests.regionTest (P.oldOrder n) t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd Y.1) (t.toBlock (oldRegionPoint f base p)) = 0 then 0 else
        f.weight Y.1 (t.toBlock (oldRegionPoint f base p)) (e p.2) := by
      rw [he]
      exact Fintype.prod_unique _
    have hm := h1 (x₀ p.1) (e p.2)
    rw [massDensity_eq, bareDensity, hpt p] at hm
    have hχ' : c.historyTests.regionTest (P.oldOrder n) t.label.ord_le (t.label.densityTestRegion ∩ t.label.testNbhd Y.1) (t.toBlock (oldRegionPoint f base p)) ≠ 0 := fun h ↦ hd (by rw [hdens, ite_eq_left h])
    rw [ite_eq_right hχ'] at hm hdens
    rw [← hdens] at hm
    have ha := hbd (O.data p) hχ t.label hA Y.1 (subset_inter (Label.unionSites_subset_Z_of_mem_largeComponents Y.2) hYX) φ t.action.cutoff hφ hcut
    have hnn : 0 ≤ (weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) ((ℓ.boxHalfMinimiser P X (c.stageNumbers g) (O.data p)).extend (O.data p).background).toConfig).re :=
      re_plaquetteAction_nonneg (fun q ↦ Set.indicator_nonneg (fun x _ ↦ hsep.invCouplingSq_nonneg hφ g x) _) (GField.isGaugeField_toConfig _)
    obtain ⟨A, hAdef⟩ : ∃ A, A = (weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) ((ℓ.boxHalfMinimiser P X (c.stageNumbers g) (O.data p)).extend (O.data p).background).toConfig).re := ⟨_, rfl⟩
    rw [← hAdef] at ha hnn ⊢
    have hexp : ENNReal.ofReal (Real.exp (-A)) ≤ ENNReal.ofReal (Real.exp η) * EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent Y.1 c heM₁ (2 * P.aStar) (invCouplingSq g t.action.cutoff (P.oldOrder n)) (O.data p)))) := by
      have h3 : ENNReal.ofReal (Real.exp (-(A + η))) ≤ EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent Y.1 c heM₁ (2 * P.aStar) (invCouplingSq g t.action.cutoff (P.oldOrder n)) (O.data p)))) := by
        rw [← EReal.exp_coe, EReal.coe_neg]
        refine EReal.exp_monotone (EReal.neg_le_neg_iff.2 ((EReal.coe_ennreal_le_coe_ennreal_iff.2 ha).trans ?_))
        rw [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hnn hη)]
      refine (le_of_eq ?_).trans (mul_le_mul' le_rfl h3)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    refine (mul_le_mul' hexp le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hd)) (Or.inl ENNReal.coe_ne_top)).2 ((le_of_eq ?_).trans hm))
    rw [mul_assoc, mul_comm (∏ q ∈ t.relicsIn Y.1, _)]
    rfl
  · -- the integral
    refine (lintegral_mono' (O.measure_le _) le_rfl).trans ?_
    refine (lintegral_withDensity_eq_lintegral_mul _ O.measurable_density.coe_nnreal_ennreal (g := fun p ↦ ENNReal.ofReal (Real.exp η) * (F (x₀ p.1) (e p.2) / O.density p))
      ((hFm.div O.measurable_density.coe_nnreal_ennreal).const_mul _)).trans_le ?_
    have hle : ∀ p, (O.density p : ℝ≥0∞) * (ENNReal.ofReal (Real.exp η) * (F (x₀ p.1) (e p.2) / O.density p)) ≤ ENNReal.ofReal (Real.exp η) * F (x₀ p.1) (e p.2) := fun p ↦ by
      rw [mul_left_comm]
      exact mul_le_mul' le_rfl ENNReal.mul_div_le
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_const_mul _ hFm]
    refine mul_le_mul' le_rfl ?_
    rw [lintegral_prod _ hFm.aemeasurable]
    refine (lintegral_mono fun V ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
    rw [he]
    exact ((measurePreserving_piUnique fun Z : {Z : t.label.largeComponents // (C.pi _ t.label.ord_le).unionSites Z ⊆ (C.pi n ℓ.ord_le).unionSites X} ↦ f.τ Z.1).lintegral_comp (hF.comp measurable_prodMk_left)).trans_le (h2 (x₀ V))

end Label.OldRegionFields

end CoreLean.WilsonLoop

end
