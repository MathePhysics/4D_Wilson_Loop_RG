module

public import CoreLean.WilsonLoop.Core.LayerPlaquettes
public import CoreLean.WilsonLoop.Core.StepBoundaryBound
public import CoreLean.WilsonLoop.Core.StepRegularSet

/-!
# The data of the new term are regular in every layer

Core, `prop:history-regular`(i), the step: the plaquettes of the new data in the layers `j ≤ n` are plaquettes of the old data in the same layers, and those of the layer `n + 1` are bounded by the tests of
the new cubes. So the numbers of the layers do not change along a step.

## Main statements

* `CoreTerm.plaqDev_stepTermData_le`.

## References

* Core `prop:history-regular`, `lem:old-tests`, `thm:step-density`.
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

/-- **The plaquettes of the new data in the layers** (Core, `prop:history-regular`(i), a step), where there is a field of the old term: if those of the old data in the
layers `j ≤ n` with their corners in `X` are at most `δ_j` where the tests of the step pass, so are those of the new data, and those of the layer `n + 1` are at most `2(1 + κ_s)ε_{n+1}`. -/
theorem plaqDev_stepTermData_le (hf : f.StateLocal) {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {X : Finset (Site C.size)} {δ : ℕ → ℝ}
    (hold : ∀ x ∈ t.history, t.testFunction c x ≠ 0 → c.historyTests.StepTestsPass t.label (.ofCascade Ω R Λ) (t.data x n) →
      ∀ j (hj : j ≤ C.k), j ≤ n → ∀ p ∈ t.label.toDomainSeq.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ X →
        (plaqDev (dataPlaqField c.hr t.label.toDomainSeq (t.data x) j hj) p : ℝ) ≤ δ j)
    (htop : 2 * ((1 + c.historyTests.κs) * (c.historyTests.ε (n + 1)).toReal) ≤ δ (n + 1)) {y : t.stepTermField c f T Ω R Λ} (hy : HasOldField hT y) :
    ∀ j (hj : j ≤ C.k), j ≤ n + 1 → ∀ p ∈ (stepLabel T Ω R Λ).toDomainSeq.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ X →
      (plaqDev (dataPlaqField c.hr (stepLabel T Ω R Λ).toDomainSeq (t.stepTermData c f T Ω R Λ y) j hj) p : ℝ) ≤ δ j := by
  obtain ⟨-, hχt, A, -, V, hV, hext, hTP, hx, hχ⟩ := hy
  have hdx := hf.data_fibrePoint_restrict (stepTermFibre y) hext
  intro j hj hjn p hp hpX
  obtain ⟨hp0, ⟨x₀, hx₀, hx₀Ω⟩, hp1⟩ := (stepLabel T Ω R Λ).toDomainSeq.mem_layerPlaquettes.1 hp
  rcases hjn.lt_or_eq with hjn | rfl
  · have hjn' : j ≤ n := Nat.lt_succ_iff.1 hjn
    have hΩ : (stepLabel T Ω R Λ).toDomainSeq.Ω j = t.label.toDomainSeq.Ω j := t.label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR hjn.ne
    have hp' : p ∈ t.label.toDomainSeq.layerPlaquettes j hj := t.label.toDomainSeq.mem_layerPlaquettes.2 ⟨hp0, ⟨x₀, hx₀, hΩ ▸ hx₀Ω⟩, fun z hz hzΩ => by
      rcases hjn'.lt_or_eq with h | rfl
      · exact hp1 z hz ((t.label.step_Ω_of_ne (.ofCascade Ω R Λ) T.hLR (by omega : j + 1 ≠ n + 1)).symm.subset hzΩ)
      · have h1 : z ∈ t.label.Ω (j + 1) := hzΩ
        rw [t.label.Ω_of_lt (j + 1) (Nat.lt_succ_self j)] at h1
        exact Finset.notMem_empty _ h1⟩
    have h1 := hold _ hx hχ (by rw [hdx, Function.update_self]; exact hTP) j hj hjn' p hp' hpX
    refine le_of_eq_of_le (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => ?_))) h1
    rw [hdx, dataPlaqField_congr_seq hj hΩ fun _ _ => rfl]
    refine dataPlaqField_apply_congr hj (fun i hi => ?_) ?_
    · rw [stepTermData_of_lt y (hi.trans_le hjn'), Function.update_of_ne (hi.trans_le hjn').ne]
    · rcases hjn'.lt_or_eq with h | rfl
      · rw [stepTermData_of_lt y h, Function.update_of_ne h.ne]
      · rw [stepTermData_self, Function.update_self, hV]
        refine (c.historyTests.stepField_apply_of_notMem fun hs => ?_).symm
        have hΩ' := (Label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR).symm.subset
        rcases C.mem_stepBonds.1 hs with h3 | h3
        exacts [hp1 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).1) (hΩ' h3), hp1 _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hj (mem_bondsIn.1 hb).2) (hΩ' h3)]
  · have hΩ : (stepLabel T Ω R Λ).toDomainSeq.Ω (n + 1) = (t.label.stepSeq T.hLR Ω).Ω (n + 1) := (Label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR).trans (Label.stepSeq_Ω_succ (hLR := T.hLR) Ω).symm
    rw [dataPlaqField_congr_seq hj hΩ fun _ _ => rfl]
    refine le_of_eq_of_le ?_ ((T.plaqDev_le_threshold_of_regionTest_ne_zero hχt (ne_of_lt hp0) hx₀ ((Label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR).subset hx₀Ω)).trans htop)
    exact congrArg (fun F => (plaqDev F p : ℝ)) (c.historyTests.dataPlaqField_stepNewData_top (hLR := T.hLR))

end CoreTerm

end WilsonLoop

end CoreLean

end
