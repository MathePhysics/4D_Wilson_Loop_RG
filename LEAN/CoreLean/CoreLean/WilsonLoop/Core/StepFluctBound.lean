module

public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.StepHistory
public import CoreLean.WilsonLoop.Core.StepTermClauses

@[expose] public section

/-!
# The bounds of the outer variable of a step

Core, `lem:step-term`: where the function under the operation of the new term does not vanish, the outer variable `A'^out` of the step has the bounds of the class `𝔉` of the fluctuation fields. At all outer
bonds `g‖A'‖ < 1/64`, by the domain of the change of variables, and `g‖A'‖ ≤ (π/2)C₁₂ε_n + ϑ_n`, since the outer field is a fluctuation of the domain and the change of variables moves it by less than `ϑ_n`;
at the bonds of `𝖻^∂(Λ_{n+1})` the variable is below the threshold of the region (`lem:region-cascade`(i)).

* `HistoryTests.StepIdentitySetting.outer_bounds`: the three bounds.
* `CoreTerm.stepFluct_mem_fluctClass`: **the fluctuation fields of the new term lie in the class `𝔉` of its formation**, if those of the old term do.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The change of variables moves a variable by at most the threshold**: `g‖A'(b)‖ ≤ g‖Ψ(A')(b)‖ + ϑ`, if `g‖A'(b)‖ ≤ 1/64` and the boundary field has the bound `ϑ/24` and `1/32` at the bond. -/
theorem mul_norm_le_boundaryBondMap {β : Type*} {hG : G.LieInput} {g ϑ : ℝ} (hg : 0 < g) (hϑ : 0 ≤ ϑ) {Sb Tb : Set β} {F : β → LieSpace hG} {b : β} {X : LieSpace hG} (hX : g * ‖val X‖ ≤ 1 / 64)
    (hF : b ∈ Sb → 24 * ‖val (F b)‖ ≤ ϑ ∧ ‖val (F b)‖ ≤ 1 / 32) : g * ‖val X‖ ≤ g * ‖val (boundaryBondMap g ϑ Sb Tb F b X)‖ + ϑ := by
  by_cases hb : b ∈ Sb
  · obtain ⟨h1, h2⟩ := hF hb
    have hm := norm_val_boundaryShift_sub_le (H := F b) (X := X) hg (boundaryWeight_nonneg g ϑ Tb b X) (boundaryWeight_le_one g ϑ Tb b X) (by linarith only [hX]) h2
    rw [← boundaryBondMap_of_mem (Tb := Tb) (ϑ := ϑ) hb] at hm
    have h3 : (1 + 256 * (g * ‖val X‖)) * ‖val (F b)‖ ≤ 5 * ‖val (F b)‖ := mul_le_mul_of_nonneg_right (by linarith only [hX]) (norm_nonneg _)
    have h4 : g * ‖val X‖ ≤ g * (‖val (boundaryBondMap g ϑ Sb Tb F b X)‖ + ‖val (boundaryBondMap g ϑ Sb Tb F b X) - val X‖) :=
      mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans_eq rfl) hg.le
    have h5 := norm_nonneg (val (F b))
    rw [mul_add] at h4
    linarith only [h1, h3, h4, h5, hm]
  · rw [boundaryBondMap_of_notMem hb]
    exact le_add_of_nonneg_right hϑ

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- **The bounds of the outer variable** at a field of the support at which the outer tests do not vanish. -/
theorem outer_bounds {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε) (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) (hg : 0 < T.g)
    (hw : w ∈ T.regularSet Ω Vout) (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) (T.fibreField Ω w (T.outField Ω Vout)) ≠ 0)
    (hAo : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ)
    (h0 : (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerTests Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout ≠ 0) (u : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ) :
    T.g * ‖val (Aout u)‖ < 1 / 64 ∧ T.g * ‖val (Aout u)‖ ≤ H.stepRadius O n + (H.ϑ n).toReal ∧
      ∀ b, C.unitBond n hk b = u.1 → b ∈ C.bondsAtBoundary hk Ω Λ → ENNReal.ofReal (T.g * ‖val (Aout u)‖) < t' := by
  have hS := T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _
      ((T.containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)) hw hP
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout with hSdef
  have hst := T.minimiserSetting
  have hHolds : B.Holds O H K.eM₁ K.R₂ := hB C H hst
  -- the domain of the change of variables
  have hsub := (Label.StepChoice.ofCascade Ω R Λ).outerBonds_subset_stepUnitBonds Λ
  let v : ℓ.stepUnitBonds (.ofCascade Ω R Λ) := ⟨u.1, hsub u.2⟩
  have hv : extendFluct S.P.hG hsub Aout v = Aout u := extendFluct_apply_of_mem hsub Aout u.2
  have hD : extendFluct S.P.hG hsub Aout ∈ S.preDomain := hAo
  have h64 : T.g * ‖val (Aout u)‖ < 1 / 64 := by
    have h1 := ((H.stepPreDomain_eq S.P ℓ _ S.hLR S.W.sites S.V S.Vn S.g).subset hD).1 v
    rwa [hv] at h1
  refine ⟨h64, ?_, fun b hb hbΛ => ?_⟩
  · -- the outer field is in the domain, and the change of variables moves the variable by at most `5η`
    have h1 : S.outerField Λ Aout ∈ fluctDomain S.P.hG S.g (H.stepRadius O n) := by
      by_contra h2
      exact h0 (by unfold BoundaryChangeStep.outerTests; rw [Set.indicator_of_notMem h2, mul_zero])
    have h2 : T.g * ‖val (S.change (extendFluct S.P.hG hsub Aout) v)‖ ≤ H.stepRadius O n := h1 u
    have h3 := mul_norm_le_boundaryBondMap (hG := S.P.hG) (Sb := C.bondOfUnitBond n hk (ℓ.stepUnitBonds (.ofCascade Ω R Λ)) ⁻¹' S.boundaryBonds)
      (Tb := C.bondOfUnitBond n hk (ℓ.stepUnitBonds (.ofCascade Ω R Λ)) ⁻¹' ↑(C.fluctTestBonds hk Ω)) (F := fun t => S.boundaryField (C.bondOfUnitBond n hk (ℓ.stepUnitBonds (.ofCascade Ω R Λ)) t))
      (b := v) (X := extendFluct S.P.hG hsub Aout v) hg (ENNReal.toReal_nonneg (a := H.ϑ n)) (by rw [hv]; exact h64.le) fun hb =>
        have hH := hHolds.norm_boundaryField_le S hS hb
        ⟨(mul_le_mul_of_nonneg_left hH (by norm_num)).trans hS.twentyFour_mul_fieldBound_le, hH.trans hS.fieldBound_le⟩
    have h4 := h3.trans (add_le_add_left h2 _)
    rwa [hv] at h4
  · -- the variable is below the threshold of the region
    have h1 : C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (C.fluctOnBonds n hk _ Aout)) ≠ 0 := by
      intro h2
      refine h0 ?_
      unfold BoundaryChangeStep.outerTests BoundaryChangeStep.regionChangeWeight
      rw [show C.regionIndicator hk (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).region R t' Λ (fluctMagnitude S.g (C.fluctOnBonds n hk _ Aout)) = 0 from h2]
      simp only [zero_mul, mul_zero]
    have h2 := CubeSystem.regionIndicator_ne_zero_iff.1 h1
    have h3 := CubeSystem.lt_of_mem_bondsAtBoundary_cascadeRegion (R := R) (h2.symm ▸ hbΛ)
    have h4 : C.fluctOnBonds n hk _ Aout b = Aout u := by
      have h5 : C.unitBond n hk b ∈ (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).outerBonds Λ := hb ▸ u.2
      exact (dite_eq_left h5).trans (congrArg Aout (Subtype.ext hb))
    unfold fluctMagnitude at h3
    rwa [h4] at h3

end HistoryTests.StepIdentitySetting

/-- The class `𝔉` of a formation reads the fields of the scales up to its order. -/
theorem Label.Formation.mem_fluctClass_congr {s : StepNumbers} {K₁ K₂ : ℝ} : ∀ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) {F F' : ScaleForms N C.size}, (∀ i ≤ n, F i = F' i) →
    F ∈ f.fluctClass G s K₁ K₂ → F' ∈ f.fluctClass G s K₁ K₂
  | _, _, .zero, _, _, _, _ => Set.mem_univ _
  | _, _, .step f _ _ _, _, _, h, hF => ⟨f.mem_fluctClass_congr (fun i hi => h i (hi.trans (Nat.le_succ _))) hF.1, h _ le_rfl ▸ hF.2⟩
  | _, _, .operation f _ _, _, _, h, hF => f.mem_fluctClass_congr h hF

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞} {Q : Set (t.stepTermField c f T Ω R Λ)}

/-- Where the function under the operation of the new term does not vanish the outer tests do not vanish. -/
theorem outerTests_ne_zero {y : t.stepTermField c f T Ω R Λ} (hw : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y))
    (h : t.stepTermIntegrand c f T hT Ω R t' Λ y ≠ 0) :
    ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R
      (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0 := by
  have hAo := by_contra fun hA => h (StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain (T := T.componentFibre hT f (stepTermFibre y)) (Ω := Ω) (R := R) (t' := t')
    (w := stepTermW y) hA)
  have h1 : (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
      (f.fibreReducedIntegrand c (stepTermFibre y)) (stepTermW y) (stepTermVout y)
      (stepTermAout y) ≠ 0 := h
  rw [StepIdentitySetting.stepTermIntegrand_of_mem hw hAo] at h1
  exact right_ne_zero_of_mul (ne_of_eq_of_ne (((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).regionOuterFactor_eq
    (Λ := Λ) (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y)).symm (right_ne_zero_of_mul (smul_ne_zero_iff.1 h1).1))

/-- **The fluctuation fields of the new term lie in the class `𝔉` of its formation** (Core, `lem:step-term`), if those of the old term do. -/
theorem stepFluct_mem_fluctClass (hf : f.StateLocal) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {s : StepNumbers} {K₁ K₂ : ℝ} (hold : ∀ x ∈ t.history, t.fluct x ∈ t.formation.fluctClass G s K₁ K₂)
    (hg : T.g = s.g n) (hg0 : 0 < s.g n) (h₁ : 0 ≤ K₁ * s.ϑ n) (ht' : t' ≤ ENNReal.ofReal (K₁ * s.ϑ n)) (h₂ : c.historyTests.stepRadius O n + (c.historyTests.ϑ n).toReal ≤ K₂ * s.ϑ n)
    {y : t.stepTermField c f T Ω R Λ} (hy : HasOldField hT y) (hys : y ∈ t.stepTermSupport c f T hT Ω R Λ)
    (ho : ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R
      (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0) :
    t.stepFluct c f T Ω R Λ y ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).fluctClass G s K₁ K₂ := by
  obtain ⟨x, hx, e⟩ := exists_fluct_stepTermBase hf hB hN hΛn hR hϑ hy
  refine ⟨t.formation.mem_fluctClass_congr (fun i hi => ?_) (hold x hx), ?_⟩
  · rw [stepFluct_of_ne y (Nat.lt_succ_of_le hi).ne, e]
  · rw [stepFluct_self]
    intro b hb
    rw [hΛ] at hb ⊢
    have h := (T.componentFibre hT f (stepTermFibre y)).outer_bounds hB hN hΛn (hg.symm ▸ hg0) hys.1 hys.2.1 hys.2.2 ho ⟨_, hb⟩
    rw [fluctForm_centre, show C.fluctOnBonds n hk _ (stepTermAout y) b = stepTermAout y ⟨_, hb⟩ from dite_eq_left hb]
    have hgT : (T.componentFibre hT f (stepTermFibre y)).g = s.g n := hg
    rw [hgT] at h
    refine ⟨(stepTermAout y ⟨_, hb⟩).val_mem, h.1, ?_, fun hbΛ => ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ hg0, mul_comm]
      exact h.2.1.trans h₂
    · rw [← mul_div_assoc, le_div_iff₀ hg0, mul_comm]
      exact (ENNReal.ofReal_le_ofReal_iff h₁).1 ((h.2.2 b rfl hbΛ).le.trans ht')

end CoreTerm

end WilsonLoop

end CoreLean

end
