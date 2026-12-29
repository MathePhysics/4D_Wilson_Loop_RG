module

public import CoreLean.WilsonLoop.Core.OldRegionMass
public import CoreLean.WilsonLoop.Core.TreatedMass

/-!
# The integral over the fields of a treated component

The second display of `prop:lumped-real` with `lem:old-region-factor` (Core, `BALABAN_CORE.tex`): a function of the fields `f = (B', (B_j), (A'_j), F)` of a treated component which is at most
`e^K exp(-(γ/8) ∑_j ∑_b |A'_j(b)|²) exp(-A(g''⁻² χ_{W_h}, U_{h,1/2}(F))) ∏ e^Ĉ` has an integral against `μ_X^r` of at most `e^{K + η} m_X 𝔗_h(Z)`.

* `Label.OldRegionFields.ae_measure`: the tests and the density do not vanish almost everywhere.
* `Label.IsSmallOld.lintegral_treatedMeasure_le`: the bound of the integral.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks Cubes CubeGrid GaugeGroup CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
/-- **The support of `χ_{h,1/2} λ_h`**: at almost every field of the old region the density of `λ_h` and the test function do not vanish. -/
theorem OldRegionFields.ae_measure (𝔫 : StageNumbers C G) (O : ℓ.OldRegionFields G P X) : ∀ᵐ p ∂O.measure 𝔫, O.density p ≠ 0 ∧ ℓ.boxHalfFactorAt P X 𝔫 (O.data p) ≠ 0 := by
  refine (ae_withDensity_iff (O.measurable_boxHalfFactorAt_data 𝔫).ennreal_ofReal).2 ?_
  refine (ae_withDensity_iff O.measurable_density.coe_nnreal_ennreal).2 (ae_of_all _ fun p hd hχ ↦ ⟨ENNReal.coe_ne_zero.1 hd, fun h ↦ hχ ?_⟩)
  rw [h, ENNReal.ofReal_zero]

/-- **The integral over the fields of a treated component** (Core, `prop:lumped-real`, the second display, with `lem:old-region-factor` and the mass `m_X`), for the term `t` of the order `h` from which the label arises in `X`, and its component `Y`
with the sites `Z_h ∩ X`. The bound of the function is needed where the measure `λ_h` and `χ_{h,1/2}` do not vanish. -/
theorem IsSmallOld.lintegral_treatedMeasure_le {c : DensityConstants C G} {Sp : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {g : ℕ → ℝ} {η : ℝ} (hη : 0 ≤ η) (hbd : ℓ.HasOldRegionFactorBound P X c heM₁ g η) (hsep : ℓ.Separated)
    {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ) (hX : ℓ.IsSmallOld P.toOperationParams X) {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm) (hf : f.StateLocal) (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X))
    (base : f.Fields) (Y : t.label.largeComponents) (hY : (C.pi _ t.label.ord_le).unionSites Y.1 = ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hcut : ∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (C.pi _ t.label.ord_le).unionSites Y.1, t.action.cutoff i x = φ i x) (P₀ : ROperationParams) (hL : 28 ≤ C.L) (T : ℕ → ℝ≥0∞) (R : SignedPerm (Fin 4))
    (hg : ∀ m < P.depth, 0 < (c.stageNumbers g).g (P.oldOrder n + m)) (hδ : ∀ m < P.depth, P.δ' (P.oldOrder n + m) ≤ 1 / 2) {γ : ℝ} (hγ : 0 < γ) (Kc : ℝ) :
    let O := OldRegionFields.ofComponentForm f hf c.historyTests hX hA base
    ∀ E : hX.TreatedVariables hL (c.stageNumbers g) O R → ℝ≥0∞,
      (∀ q, O.density q.2 ≠ 0 → ℓ.boxHalfFactorAt P X (c.stageNumbers g) (O.data q.2) ≠ 0 →
        E q ≤ ENNReal.ofReal (Real.exp Kc) * (ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ m, ∑ b, ‖q.1.2.2 m b‖ ^ 2)) *
          (ENNReal.ofReal (Real.exp (-(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq g φ n)) ((ℓ.boxHalfMinimiser P X (c.stageNumbers g) (O.data q.2)).extend (O.data q.2).background).toConfig).re)) *
            ∏ r ∈ t.relicsIn Y.1, t.relicSup Sp f Y r (OldRegionFields.componentField f hf c.historyTests hX hA base Y (hY.subset.trans inter_subset_right) q.2.2)))) →
      ∫⁻ q, E q ∂hX.treatedMeasure hL (c.stageNumbers g) T O R ≤
        ENNReal.ofReal (Real.exp Kc) * (ENNReal.ofReal (∏ m : Fin P.depth, Real.sqrt (8 * Real.pi / γ) ^ (Module.finrank ℝ (LieSpace (c.stageNumbers g).cubeTest.hG) * #(ℓ.componentOuterBonds X (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)))) *
          (ENNReal.ofReal (Real.exp η) * t.componentMass c Sp f P₀ heM₁ (2 * P.aStar) g Y)) := by
  intro O E hE
  obtain ⟨M, hM, hle, hint⟩ := OldRegionFields.exists_majorant_ofComponentForm (Sp := Sp) hη hbd hsep hφ hX f hf hA base Y hY hcut P₀
  obtain ⟨w, hw⟩ : ∃ w : hX.FluctVariables hL (c.stageNumbers g) R → ℝ≥0∞, w = fun f ↦ ENNReal.ofReal (Real.exp (-(γ / 8) * ∑ m, ∑ b, ‖f.2.2 m b‖ ^ 2)) := ⟨_, rfl⟩
  have hwm : Measurable w := by
    rw [hw]
    fun_prop
  have hae : ∀ᵐ q ∂hX.treatedMeasure hL (c.stageNumbers g) T O R, E q ≤ ENNReal.ofReal (Real.exp Kc) * (w q.1 * M q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (O.ae_measure (c.stageNumbers g))] with q hq
    refine (hE q hq.1 hq.2).trans (mul_le_mul' le_rfl ?_)
    rw [hw]
    exact mul_le_mul' le_rfl (hle q.2 hq.1 hq.2)
  refine (lintegral_mono_ae hae).trans ?_
  refine (lintegral_const_mul (ENNReal.ofReal (Real.exp Kc)) (f := fun q : hX.TreatedVariables hL (c.stageNumbers g) O R ↦ w q.1 * M q.2) ((hwm.comp measurable_fst).mul (hM.comp measurable_snd))).trans_le (mul_le_mul' le_rfl ?_)
  refine (lintegral_prod_mul (μ := hX.fluctVariableMeasure hL (c.stageNumbers g) T R) (ν := O.measure (c.stageNumbers g)) hwm.aemeasurable hM.aemeasurable).trans_le (mul_le_mul' ?_ hint)
  rw [hw]
  exact hX.lintegral_exp_fluctVariableMeasure_le hL T R hg hδ hγ

end CoreLean.WilsonLoop.Label

end
