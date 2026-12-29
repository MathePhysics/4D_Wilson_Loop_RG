module

public import CoreLean.WilsonLoop.Core.BoundaryFieldBound
public import CoreLean.WilsonLoop.Core.StepFieldRegular
public import CoreLean.WilsonLoop.Core.StepRegionSupport

@[expose] public section

/-!
# The boundary fields at the two backgrounds of a step

Core, `def:boundary-field`, `prop:boundary-potentials`. The old boundary terms of a step are formed at two backgrounds: that of the step, which is the minimiser of the new label, and the old background
`U_n(A)`, which is the minimiser of the old label for the data `V_n(A)`. The boundary fields of the old label are defined at both, and at the second one they have their values in `𝔤`.

* `HistoryTests.BoundaryChangeStep.isBoundaryDefined_background`: the boundary fields of the old label are defined at the background of the step.
* `HistoryTests.BoundaryChangeStep.isBoundaryDefined_oldBackground`: they are defined at the old background for regular data `V_n(A)`.
* `HistoryTests.BoundaryChangeStep.boundaryFields_oldBackground_mem`: they have their values in `𝔤` there.
-/

open Matrix Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks
open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit RetainedVariational SeqDom DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {c : DensityConstants C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (S : c.historyTests.BoundaryChangeStep K.eM₁ K.R₂ σ)

/-- A support contains the sites which touch `Ω_1`. -/
theorem DomainSeq.Support.mem_of_touch {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {m : ℕ} {hm : m ≤ S.mT + S.k} {R₂ : ℕ} (W : D.Support m hm R₂) (hR₂ : 0 < R₂) :
    ∀ x ∈ D.Ω 1, ∀ z, Touch x z → z ∈ W.sites := fun x hx z hz =>
  W.mem_of_dinf_le z x hx ((Blocks.dinf_comm z x).trans_le (le_trans hz (Nat.mul_pos (Nat.mul_pos hR₂ (pow_pos S.L_pos _)) S.L_pos)))

namespace HistoryTests.BoundaryChangeStep

/-- **The boundary fields of the old label are defined at the background of the step.** -/
theorem isBoundaryDefined_background (hs : c.historyTests.MinimiserSetting K hr hG eMc) (h𝔱 : c.historyTests.𝔱 = TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG)
    {ε₀ : ℝ} (hK : K.IsBoundaryDefinedConst eMc ε₀) (f : ℓ.Formation) {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀)
    (hreg : IsRegularData c.historyTests.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites (Data.afterStep c.historyTests.cubeTest.hr n hk S.V S.Vn) ε)
    (hbare : ∀ p ∈ plaquettesIn ((f.step hk σ S.hLR).stepSets 1 \ (ℓ.step σ S.hLR).Ω 1), (plaqDev (Data.afterStep c.historyTests.cubeTest.hr n hk S.V S.Vn).background p : ℝ) ≤ ε) :
    f.IsBoundaryDefined c.boundaryParams S.background := by
  have hcube : c.boundaryParams.toCubeTestParams = K.cubeTestParams hr hG C eMc hs.eMc_le_mT := hs.cubeTest_eq
  have hyp := hs.minimiserHyp hs.eMc_le_eM (ℓ.step σ S.hLR).toDomainSeq S.W
  have hR₂ : 0 < K.R₂ := by have := K.one_lt_L; have := K.twentyOne_mul_le_R₂; omega
  have h := hK hs.L_eq c.boundaryParams (congrArg CubeTestParams.r hcube) (congrArg CubeTestParams.eMc hcube) (congrArg CubeTestParams.M₁ hcube) (congrArg CubeTestParams.a₀v hcube)
    (congrArg CubeTestParams.a₁v hcube) (f.step hk σ S.hLR) hyp.containsLayerBlocks (S.W.containsΩOneBonds hR₂) hyp.minimalOrbit (S.W.mem_of_touch hR₂)
    (𝔱 := TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG) hε hε₀ hreg hbare
  have e : S.background = (axialMinimiser c.boundaryParams.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites c.boundaryParams.hG (TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG)
      c.boundaryParams.a₀v c.boundaryParams.a₁v (Data.afterStep c.historyTests.cubeTest.hr n hk S.V S.Vn)).extend (Data.afterStep c.historyTests.cubeTest.hr n hk S.V S.Vn).background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, h𝔱]
    rfl
  rw [e]
  exact h.1

variable {S} {A : S.unitBonds → LieSpace S.P.hG}

/-- The old background is the extension of the minimiser for the data `V_n(A)` on the support of the step, at the orders `n ≥ 1`. -/
theorem oldBackground_eq_extend (hs : c.historyTests.MinimiserSetting K hr hG eMc) (h𝔱 : c.historyTests.𝔱 = TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG)
    (hn : n ≠ 0) (hW : S.W.sites = ℓ.supportPlus) :
    S.oldBackground A = (axialMinimiser c.boundaryParams.hr ℓ.toDomainSeq S.W.sites c.boundaryParams.hG (TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG)
      c.boundaryParams.a₀v c.boundaryParams.a₁v (S.fieldData A)).extend (S.fieldData A).background := by
  let W' : ℓ.toDomainSeq.Support K.eM₁ _ K.R₂ := ⟨S.W.sites, S.W.isUnion, fun x y hy h => S.W.mem_of_dinf_le x y (ℓ.Ω_subset_step_Ω σ S.hLR 1 hy) h⟩
  have hyp : ℓ.toDomainSeq.MinimiserHyp c.historyTests.cubeTest.hr S.W.sites c.historyTests.cubeTest.hG c.historyTests.cubeTest.a₀v c.historyTests.cubeTest.a₁v K.B₃ := hs.minimiserHyp hs.eMc_le_eM ℓ.toDomainSeq W'
  rw [hW] at hyp ⊢
  rw [oldBackground, Label.backgroundField, Label.background_eq_axialMinimiser hn hyp.containsLayerBlocks hyp.minimalOrbit hyp.a₁v_nonneg hyp.a₀v_nonneg hyp.a₀v_le, h𝔱]
  rfl

/-- **The boundary fields of the old label are defined at the old background.** -/
theorem isBoundaryDefined_oldBackground (hs : c.historyTests.MinimiserSetting K hr hG eMc) (h𝔱 : c.historyTests.𝔱 = TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG)
    (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus) {ε₀ : ℝ} (hK : K.IsBoundaryDefinedConst eMc ε₀) (f : ℓ.Formation) {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀)
    (hreg : IsRegularData c.historyTests.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A) ε)
    (hbare : n ≠ 0 → ∀ p ∈ plaquettesIn (f.stepSets 1 \ ℓ.Ω 1), (plaqDev (S.fieldData A).background p : ℝ) ≤ ε) :
    f.IsBoundaryDefined c.boundaryParams (S.oldBackground A) := by
  rcases eq_or_ne n 0 with hn | hn
  · exact f.isBoundaryDefined_of_ord_eq_zero _ _ hn
  have hcube : c.boundaryParams.toCubeTestParams = K.cubeTestParams hr hG C eMc hs.eMc_le_mT := hs.cubeTest_eq
  let W' : ℓ.toDomainSeq.Support K.eM₁ _ K.R₂ := ⟨S.W.sites, S.W.isUnion, fun x y hy h => S.W.mem_of_dinf_le x y (ℓ.Ω_subset_step_Ω σ S.hLR 1 hy) h⟩
  have hyp := hs.minimiserHyp hs.eMc_le_eM ℓ.toDomainSeq W'
  have hR₂ : 0 < K.R₂ := by have := K.one_lt_L; have := K.twentyOne_mul_le_R₂; omega
  rw [oldBackground_eq_extend hs h𝔱 hn (hW hn)]
  exact hK hs.L_eq c.boundaryParams (congrArg CubeTestParams.r hcube) (congrArg CubeTestParams.eMc hcube) (congrArg CubeTestParams.M₁ hcube) (congrArg CubeTestParams.a₀v hcube)
    (congrArg CubeTestParams.a₁v hcube) f hyp.containsLayerBlocks (W'.containsΩOneBonds hR₂) hyp.minimalOrbit (W'.mem_of_touch hR₂) hε hε₀ hreg (hbare hn)

/-- **The boundary fields of the old label at the old background have their values in `𝔤`.** -/
theorem boundaryFields_oldBackground_mem (hs : c.historyTests.MinimiserSetting K hr hG eMc)
    (h𝔱 : c.historyTests.𝔱 = TransportRule.mean C.toScales c.historyTests.cubeTest.hr c.historyTests.cubeTest.hG) (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus)
    {ch Ch δh : ℝ} (hK : K.IsBoundaryFieldConstants hr hG eMc ch Ch δh) (hM : (C.L + 9) * C.M₂ ≤ C.M) (hR : ∀ i, 1 ≤ i → i ≤ C.k → 50 ≤ C.R i) (f : ℓ.Formation) {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ ch)
    (hreg : IsRegularData c.historyTests.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A) ε)
    (hbare : n ≠ 0 → ∀ p : Site (C.cellNum 0) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ f.stepSets 1) →
      (∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ ℓ.Ω 1) → (plaqDev (S.fieldData A 0) p : ℝ) ≤ ε) (i : ℕ) (μ : Fin 4) (x : Site C.size) :
    f.boundaryFields c.boundaryParams (S.oldBackground A) i μ x ∈ G.lie := by
  by_cases hx : (μ, x) ∈ f.boundaryBonds i
  · have H : ∀ {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation), n = 0 → ∀ b, b ∉ f.boundaryBonds i := fun f => by
      induction f with
      | zero => exact fun _ _ hb => Set.notMem_empty _ hb
      | step => exact fun h => absurd h (Nat.succ_ne_zero _)
      | operation _ _ _ ih => exact fun h b hb => ih h b hb.1
    have hn : n ≠ 0 := fun h0 => H f h0 _ hx
    let W' : ℓ.toDomainSeq.Support K.eM₁ _ K.R₂ := ⟨S.W.sites, S.W.isUnion, fun x y hy h => S.W.mem_of_dinf_le x y (ℓ.Ω_subset_step_Ω σ S.hLR 1 hy) h⟩
    refine (hK.2.2.2 hs.L_eq hs.eMc_le_mT c.boundaryParams hs.cubeTest_eq h𝔱 hM hR f W' hε hε₀ hreg (hbare hn) _ ?_ i μ x hx).1
    rw [oldBackground_eq_extend hs h𝔱 hn (hW hn), show c.boundaryParams.𝔱 = _ from h𝔱]
  · rw [Label.Formation.boundaryFields_eq_zero_of_notMem _ _ hx]
    exact G.zero_mem_lie

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
