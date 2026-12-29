module

public import CoreLean.WilsonLoop.Core.BoundaryFieldBound
public import CoreLean.WilsonLoop.Core.StepHistory
public import CoreLean.WilsonLoop.Core.StepNewExponent

/-!
# The boundary fields of the new label at the background of a step

Core, the proof of `thm:step-density`: at a field at which the function under the operation of the new term does not vanish, the new data have a history and are regular on the support of the step,
so that all the boundary fields of the new label at the background `U_{n+1}` lie in `𝔤` and are small (`MinimiserConstants.IsBoundaryFieldConstants`).

## Main statements

* `CoreTerm.boundaryFields_fieldStep`.

## References

* Core, `thm:step-density`, `def:history`, `prop:history-regular`, `lem:localised-background`.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

/-- **The boundary fields of the new label at the background of the step** lie in `𝔤` and are at most `C_h c_h e^{-δ M₂ R_i}`, and the averages of the
background are close to the localised fields, where there is a field of the old term. -/
theorem boundaryFields_fieldStep {ch Ch δh : ℝ} (hK : K.IsBoundaryFieldConstants hr hG eMc ch Ch δh) {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hf : f.StateLocal)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω) (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hε : c.historyTests.newDataConstant T.ε ≤ ch) (hnum : c.historyTests.OldTestsNumbers O 0) (hε₀ : 2 * (c.historyTests.ε 0).toReal ≤ ch)
    (hR50 : ∀ i, 1 ≤ i → i ≤ C.k → 50 ≤ C.R i) {y : t.stepTermField c f T Ω R Λ} (hy : HasOldField hT y) :
    ∀ (i : ℕ) (μ : Fin 4) (x : Site C.size), (μ, x) ∈ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds i →
      (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background i μ x ∈ G.lie ∧
      ‖(t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams (fieldStep hT y).background i μ x‖ ≤ Ch * (Real.exp (-(δh * (C.M₂ * C.R i))) * ch) ∧
      ∀ (m : ℕ) (hm : m + 1 ≤ C.k), i = m + 1 →
        ‖(((fieldAverage C.toScales c.boundaryParams.hr m (Nat.le_of_succ_le hm) (fieldStep hT y).background μ ((C.cells m (Nat.le_of_succ_le hm)).cubeOf x) *
          ((t.formation.step hk (.ofCascade Ω R Λ) T.hLR).localFields c.boundaryParams (fieldStep hT y).background i μ x)⁻¹ : G.carrier) :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
  have hs := T.minimiserSetting
  have hw := hy.1
  have hhist := hasHistory_stepTermData ht hf hB hN hΛn hR hϑ hy
  have h5 : (stepLabel T Ω R Λ).toDomainSeq = t.label.stepSeq T.hLR Ω := Label.toDomainSeq_step (hLR := T.hLR) (.ofCascade Ω R Λ)
  -- the data and the background on the support of the step
  have h7 : ∀ D : DomainSeq C.toScales C.eM C.eM_le_mT 27, t.label.stepSeq T.hLR Ω = D →
      IsRegularData c.cubeTest.hr D (T.W Ω).sites (t.stepTermData c f T Ω R Λ y) ch ∧
        stepBackgroundField c.cubeTest.hr D (T.W Ω).sites c.cubeTest.hG c.historyTests.𝔱 c.cubeTest.a₀v c.cubeTest.a₁v (t.stepTermData c f T Ω R Λ y) =
          (fieldStep hT y).background := by
    rintro _ rfl
    exact ⟨IsRegularData.mono hw hε, ((T.componentFibre hT f (stepTermFibre y)).background_fibreStep (σ := .ofCascade Ω R Λ) hw).symm⟩
  obtain ⟨h8, h9⟩ := h7 _ h5.symm
  obtain ⟨hc0, -, -, H⟩ := hK
  have hcube : c.cubeTest = K.cubeTestParams hr hG C eMc hs.eMc_le_mT := hs.cubeTest_eq
  have hO := hs.holds T.isOldTestsConstants
    (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports.usesAxialOrMeanTransports
  have ha₀ : c.cubeTest.a₀v = K.a₀v := congrArg CubeTestParams.a₀v hcube
  have hc : c.cubeTest.a₀v ≤ regAvgSmallConst G c.cubeTest.r C.L := by
    have h : ∀ P : CubeTestParams C G, P = K.cubeTestParams hr hG C eMc hs.eMc_le_mT → P.a₀v ≤ regAvgSmallConst G P.r C.L := by
      rintro _ rfl
      exact hs.L_eq.symm ▸ K.a₀v_le_regAvgSmallConst
    exact h _ hcube
  exact H hs.L_eq hs.eMc_le_mT c.boundaryParams hcube (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports hN.M_le hR50
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) ((T.W Ω).congr h5.symm) hc0.le le_rfl h8
    (fun p hp h1 h2 => (Label.Formation.HasHistory.plaqDev_zero_le hO hnum c.M₁_le (ha₀ ▸ K.a₀v_pos.le) hc _ hhist hp h1 h2).trans hε₀) _ h9.symm

end CoreTerm

end WilsonLoop

end CoreLean

end
