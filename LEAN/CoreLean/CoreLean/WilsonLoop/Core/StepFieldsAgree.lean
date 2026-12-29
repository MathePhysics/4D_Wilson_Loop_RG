module

public import CoreLean.WilsonLoop.Core.StepZetaFactors
public import CoreLean.WilsonLoop.Core.StepTermExponent

@[expose] public section

/-!
# The local fields of the components at a fibre of the step

At a fibre of the step where the hypotheses of `prop:boundary-change` hold, the local field formed with the fields of a component is the field
`V^{(n)}_𝖸` of the step near the component, and the tests of the deviation of the component are those of the field `V_n(A)` of the step
(Core, `eq:step-operation`, the proof of `thm:step-density`).

* `BoundaryChangeConstants.LocalisedFieldClose.localisedField_eq_of_data`: `V^{(n)}_𝖸` reads `V_{n+1} = M(V_n)` and `V_n` on the bonds of the layers.
* `BoundaryChangeConstants.LocalisedFieldClose.fillField_eq_localisedField`: the local field of a component is `V^{(n)}_𝖸` near the component.
* `CoreTerm.compField_eq_of_mem_stepTestCubes`, `CoreTerm.compDeviation_eq_deviation`: the fields and the tests of a component at a fibre.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace BoundaryChangeConstants.LocalisedFieldClose

variable {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants}
  {eM₁ R₂ : ℕ} (h : B.LocalisedFieldClose O H eM₁ R₂)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (hS : S.Hyp B O)
  (ha₁ : 0 ≤ S.P.a₁v) (ha₀ : 0 ≤ S.P.a₀v) (hc : S.P.a₀v ≤ regAvgSmallConst G S.P.r C.L)

include h hS in
/-- The averages of the minimiser of the step on the bonds of the layers in `𝖸` are `V_{n+1} = M(V_n)` and `V_n`. -/
theorem average_eq_of_mem_boundaryRegion {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds i hi)
    (h1 : (C.cells i hi).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n) (h2 : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n) :
    fieldAverage C.toScales S.P.hr i hi (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) b.1 b.2 = Data.afterStep H.cubeTest.hr n hk S.V S.Vn i b.1 b.2 :=
  h.average_eq S hS i hi b hb (hS.Λ_subset ((ℓ.step σ S.hLR).boundaryRegion_subset_outerRegion n h1))
    (hS.Λ_subset ((ℓ.step σ S.hLR).boundaryRegion_subset_outerRegion n h2))

section Data

variable {V₁ : GField G (C.cellNum (n + 1))} {V₀ : GField G (C.cellNum n)}
  (h₁ : ∀ b ∈ C.toScales.bondsMeeting (n + 1) hk ((ℓ.step σ S.hLR).Ω (n + 1)), (C.cells (n + 1) hk).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n →
    (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n → V₁ b.1 b.2 = stepAverage C.toScales H.cubeTest.hr n hk S.Vn b.1 b.2)
  (h₀ : ∀ b ∉ C.toScales.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)), (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n →
    (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n → V₀ b.1 b.2 = S.Vn b.1 b.2)

include h hS h₁ in
theorem data_succ_eq_average : ∀ b ∈ C.toScales.bondsMeeting (n + 1) hk ((ℓ.step σ S.hLR).Ω (n + 1)),
    (C.cells (n + 1) hk).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n → (C.cells (n + 1) hk).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n →
      V₁ b.1 b.2 = fieldAverage C.toScales S.P.hr (n + 1) hk (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) b.1 b.2 := fun d hd h3 h4 => by
  have hl : d ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds (n + 1) hk := by
    refine (ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 ⟨Scales.mem_bondsMeeting.1 hd, ?_, ?_⟩ <;>
    · rw [show (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1 + 1) = ∅ from (ℓ.step σ S.hLR).Ω_of_lt _ (Nat.lt_succ_self _)]
      exact notMem_empty _
  rw [h₁ d hd h3 h4, h.average_eq_of_mem_boundaryRegion S hS hk hl h3 h4, Data.afterStep_succ]

include h hS h₀ in
theorem data_eq_average : ∀ b ∉ C.toScales.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)),
    (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n → (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n →
      V₀ b.1 b.2 = fieldAverage C.toScales S.P.hr n hk.le (H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn) b.1 b.2 := fun d hd h3 h4 => by
  have h5 := not_or.1 fun h5 => hd (Scales.mem_bondsMeeting.2 h5)
  have hY : (C.cells n hk.le).centre d.2 ∈ (ℓ.step σ S.hLR).Ω n := (ℓ.step σ S.hLR).Λ_subset_Ω n ((ℓ.step σ S.hLR).boundaryRegion_subset n h3)
  have hl : d ∈ (ℓ.step σ S.hLR).toDomainSeq.layerBonds n hk.le := (ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 ⟨.inl hY, h5.1, h5.2⟩
  rw [h₀ d hd h3 h4, h.average_eq_of_mem_boundaryRegion S hS hk.le hl h3 h4, Data.afterStep_self]

variable {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ S.hLR).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ S.hLR).boundaryRegion n)
include h hS ha₁ ha₀ hc h₁ h₀ hb hb'

/-- **The field `V^{(n)}_𝖸` of a step is the local field of every pair of fields which agree with `V_{n+1} = M(V_n)` and `V_n` on the bonds of the
layers in `𝖸`.** -/
theorem localisedField_eq_of_data :
    (ℓ.step σ S.hLR).toDomainSeq.localisedField S.P.toBoundaryNumbers ((ℓ.step σ S.hLR).boundaryRegion n) n hk V₁ V₀ b.1 b.2 = S.localisedField b.1 b.2 := by
  obtain ⟨hRM, hWL, hW, ⟨B₃, hM⟩, -⟩ := h.minimal S hS
  exact Label.step_localisedField_congr_layers hRM hWL hW hM ha₁ ha₀ hc (h.data_succ_eq_average S hS h₁) (h.data_eq_average S hS h₀) hb hb'

/-- **The local field formed with the fields in a component is `V^{(n)}_𝖸` at the bonds of `𝖸` which start in the component.** -/
theorem fillField_eq_localisedField {X : Finset (C.pi (n + 1) (ℓ.step σ S.hLR).ord_le).Idx} (hX : X ∈ (ℓ.step σ S.hLR).largeComponents)
    (hbX : (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) (ℓ.step σ S.hLR).ord_le).unionSites X) :
    Label.fillField S.P σ S.hLR ((C.pi (n + 1) (ℓ.step σ S.hLR).ord_le).unionSites X) V₁ V₀ b.1 b.2 = S.localisedField b.1 b.2 := by
  obtain ⟨hRM, hWL, hW, ⟨B₃, hM⟩, hreg⟩ := h.minimal S hS
  have hside : 3 * C.L ^ (n + 1) ≤ (C.r (n + 1) hk).side := by
    have hR : 1 ≤ C.R (n + 1) := Nat.pos_of_ne_zero fun h0 => by
      have := S.hLR
      rw [h0] at this
      omega
    rw [C.r_side (j := n + 1) hk]
    exact Nat.mul_le_mul_right _ ((C.three_le_L.trans C.L_le_M).trans (Nat.le_mul_of_pos_right _ hR))
  refine Eq.trans ?_ (Label.fillField_eq hRM hWL hW hM ha₁ ha₀ hc hreg ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi hk))
    (fun x y hx hy hxy hxX => ?_) hb hb' hbX)
  · refine Label.step_localisedField_congr_layers hRM hWL hW hM ha₁ ha₀ hc (fun d hd h3 h4 => ?_) (fun d hd h3 h4 => ?_) hb hb'
    · unfold Scales.fill
      split_ifs
      exacts [h.data_succ_eq_average S hS h₁ d hd h3 h4, rfl]
    · unfold Scales.fill
      split_ifs
      exacts [h.data_eq_average S hS h₀ d hd h3 h4, rfl]
  · have hZ : ∀ {z}, z ∉ (ℓ.step σ S.hLR).Λ (n + 1) → z ∈ (ℓ.step σ S.hLR).Z (n + 1) := fun hz => mem_compl.2 hz
    have h5 := Label.compAt_step_eq_of_dinf_le (hZ hx) (hZ hy) (hxy.trans hside)
    rw [← Label.compAt_eq_of_mem hX hxX, ← h5]
    exact Label.mem_unionSites_compAt (hZ hy)

end Data

end BoundaryChangeConstants.LocalisedFieldClose

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} (hT : T.HasReferenceFamilies) {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
  {w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier}

variable (R Λ φ v w) in
/-- The step of the fibre of the fields `φ` of the components, of `V^{out}_n = v` and of `W = w`. -/
abbrev fibreStepAt : c.historyTests.BoundaryChangeStep K.eM₁ K.R₂ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ) :=
  (T.componentFibre hT f φ).fibreStep (.ofCascade Ω R Λ) w v

variable (T φ v w) in
/-- The block field `V_{n+1}` of the fibre. -/
abbrev newFieldAt : GField G (C.cellNum (n + 1)) := c.historyTests.stepNewField t.label T.hLR Ω w (outAt f Ω φ v)

variable (hw : w ∈ (T.componentFibre hT f φ).regularSet Ω v)

include hw in
/-- The average of the field of the fibre is the block field. -/
theorem stepAverage_fibreStepAt : stepAverage C.toScales c.historyTests.cubeTest.hr n hk (fibreStepAt R Λ hT φ v w).Vn = newFieldAt T φ v w :=
  c.historyTests.stepAverage_stepField ((T.componentFibre hT f φ).isStepCoordinatePoint_stepRadius hw)
    ((T.componentFibre hT f φ).norm_lieForm_stepScaledFluct_zero_le Ω)

/-- The field of the fibre is `V^{out}_n` at the bonds with no end in `Ω_{n+1}`. -/
theorem fibreStepAt_Vn_of_notMem {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ C.stepBonds hk (Ω : Finset _)) :
    (fibreStepAt R Λ hT φ v w).Vn b.1 b.2 = outAt f Ω φ v b.1 b.2 :=
  c.historyTests.stepField_apply_of_notMem hb

variable {B : BoundaryChangeConstants} (hB : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hS : (fibreStepAt R Λ hT φ v w).Hyp B O)
  {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)

include hw hB hS hX in
/-- **The local field of a component is `V^{(n)}_𝖸` of the step of the fibre** at the bonds of `𝖸` which start in the component. -/
theorem compField_eq_localisedField {b : Fin 4 × Site (C.cellNum n)} (hb : (C.cells n hk.le).centre b.2 ∈ (stepLabel T Ω R Λ).boundaryRegion n)
    (hb' : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (stepLabel T Ω R Λ).boundaryRegion n)
    (hbX : (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) :
    compField T R Λ X (newFieldAt T φ v w) φ v b.1 b.2 = (fibreStepAt R Λ hT φ v w).localisedField b.1 b.2 := by
  have hM := T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _ (T.support (.ofCascade Ω R Λ))
  refine hB.fillField_eq_localisedField (fibreStepAt R Λ hT φ v w) hS hM.a₁v_nonneg hM.a₀v_nonneg hM.a₀v_le
    (fun d _ _ _ => (congrFun (congrFun (stepAverage_fibreStepAt hT hw) d.1) d.2).symm) (fun d hd _ _ => (fibreStepAt_Vn_of_notMem hT fun h => hd ?_).symm)
    hb hb' hX hbX
  rw [Label.step_Ω_succ]
  exact Scales.mem_bondsMeeting.2 (C.mem_stepBonds.1 h)

/-- A site within `L a_n` of `S^{∼2}_{n+1}` lies in `𝖸`. -/
theorem _root_.CoreLean.WilsonLoop.Label.mem_boundaryRegion_of_dinf_enlargedS_le {ℓ : Label C n} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    (hM : (C.L + 9) * C.M₂ ≤ C.M) {x y : Site C.size} (hx : x ∈ (ℓ.step σ hLR).enlargedS (n + 1) hk) (hxy : Blocks.dinf x y ≤ C.L ^ (n + 1)) :
    y ∈ (ℓ.step σ hLR).boundaryRegion n := by
  by_contra hn
  have h1 := Label.side_le_dinf_add_of_mem_enlargedS σ hLR hx hn
  have hR : 0 < C.R (n + 1) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hLR
    omega
  have hM₂ : 0 < C.M₂ := pow_pos C.L_pos _
  have h2 : 5 * C.M₂ ≤ C.M := (Nat.mul_le_mul_right _ (by omega)).trans hM
  have h3 : C.L ^ (n + 1) ≤ C.M₂ * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hM₂ hR)
  have h5 : 0 < C.L ^ (n + 1) := pow_pos C.L_pos _
  have h4 : 5 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  rw [C.r_side (j := n + 1) hk, C.m_side (j := n + 1) hk] at h1
  omega

/-- **The ends of the bonds of the tests of the deviation of the cubes of `𝗌_{n+1}` in `S_{n+1}` lie in `𝖸`.** -/
theorem _root_.CoreLean.WilsonLoop.Label.centre_mem_boundaryRegion_of_mem_deviationBonds {ℓ : Label C n} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (hM : (C.L + 9) * C.M₂ ≤ C.M) {d : (C.s (n + 1) hk).Idx} (hd : d ∈ (C.s (n + 1) hk).inner σ.newS)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk d) :
    (C.cells n hk.le).centre b.2 ∈ (ℓ.step σ hLR).boundaryRegion n ∧ (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (ℓ.step σ hLR).boundaryRegion n := by
  have hS : cubeSupport C (n + 1) hk d 2 ⊆ (ℓ.step σ hLR).enlargedS (n + 1) hk :=
    (ℓ.step σ hLR).cubeSupport_subset_enlargedS (by rw [ℓ.step_S_succ σ hLR]; exact hd)
  have hstep : Blocks.dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ (n + 1) :=
    (((C.cells n hk.le).dinf_centre_add_unit_le b.2 b.1).trans_eq (C.cells_side n hk.le)).trans (Nat.pow_le_pow_right C.L_pos n.le_succ)
  have h0 : ∀ x : Site C.size, Blocks.dinf x x ≤ C.L ^ (n + 1) := fun x => by rw [Blocks.dinf_self]; exact Nat.zero_le _
  rcases Scales.mem_bondsMeeting.1 (C.stepStarBonds_subset _ _ _ hb) with h | h
  · exact ⟨Label.mem_boundaryRegion_of_dinf_enlargedS_le σ hLR hM (hS h) (h0 _), Label.mem_boundaryRegion_of_dinf_enlargedS_le σ hLR hM (hS h) hstep⟩
  · exact ⟨Label.mem_boundaryRegion_of_dinf_enlargedS_le σ hLR hM (hS h) ((Blocks.dinf_comm _ _).trans_le hstep),
      Label.mem_boundaryRegion_of_dinf_enlargedS_le σ hLR hM (hS h) (h0 _)⟩

variable (hM : (C.L + 9) * C.M₂ ≤ C.M)

include hw hB hS hX hM in
/-- **The local field of a component is `V^{(n)}_𝖸` at the bonds of the local tests of the component.** -/
theorem compField_eq_of_mem_stepTestCubes {d : (C.s (n + 1) hk).Idx} (hdS : d ∈ stepTestCubes Ω R Λ)
    (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk d) :
    compField T R Λ X (newFieldAt T φ v w) φ v b.1 b.2 = (fibreStepAt R Λ hT φ v w).localisedField b.1 b.2 := by
  obtain ⟨h1, h2⟩ := Label.centre_mem_boundaryRegion_of_mem_deviationBonds (.ofCascade Ω R Λ) T.hLR hM hdS hb
  exact compField_eq_localisedField hT hw hB hS hX h1 h2
    (Label.mem_component_of_touch hX (Label.centre_mem_component hX hd) (mem_compl.2 (Label.mem_boundaryRegion.1 h1).2) (touch_of_mem_deviationBonds hb).1)

include hw hB hS hX hM in
/-- **The test of the deviation of a cube of a component which is not contained in `Ω_{n+1}` is that of the field `V_n(A)`** at `A = Ψ_{n+1}(A'^{out})`. -/
theorem compDeviation_eq_deviation (hr' : B.c_bc ≤ c.historyTests.cubeTest.r)
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hA : (fibreStepAt R Λ hT φ v w).outerVariable Λ A ∈ (fibreStepAt R Λ hT φ v w).preDomain) {V' : GField G (C.cellNum n)}
    (hV' : (fibreStepAt R Λ hT φ v w).IsStepField ((fibreStepAt R Λ hT φ v w).fluct ((fibreStepAt R Λ hT φ v w).change
      ((fibreStepAt R Λ hT φ v w).outerVariable Λ A))) V') {d : (C.s (n + 1) hk).Idx}
    (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X) (hdΩ : Label.sCube hk d ∉ (Ω : Finset _)) :
    compDeviation T R Λ X (newFieldAt T φ v w) φ v A d = c.historyTests.deviation n hk d V' := by
  have hav : stepAverage C.toScales c.historyTests.cubeTest.hr n hk V' = newFieldAt T φ v w := hV'.stepAverage_eq.trans (stepAverage_fibreStepAt hT hw)
  unfold compDeviation HistoryTests.deviation CubeTestParams.deviationTest
  rw [hav]
  split_ifs
  · rfl
  refine bondsDeviation_congr (fun b hb => ?_) fun _ _ => rfl
  unfold compStepField
  split_ifs with hbΩ
  · have hbS : b ∈ (stepLabel T Ω R Λ).stepBoundaryBonds n hk := Label.mem_stepBoundaryBonds_of_notMem (.ofCascade Ω R Λ) T.hLR hM hdΩ hb hbΩ
    obtain ⟨h1, h2⟩ := Label.centre_mem_boundaryRegion_of_mem_boundaryBonds (σ := .ofCascade Ω R Λ) (hLR := T.hLR) hM hbS
    refine Eq.trans ?_ (hB.stepField_apply_eq hr' (fibreStepAt R Λ hT φ v w) hS hA hV' hbS (CubeSystem.notMem_fluctTestBonds_of_notMem hM hdΩ hb)).symm
    have h3 := compField_eq_localisedField hT hw hB hS hX h1 h2
      (Label.mem_component_of_touch hX (Label.centre_mem_component hX hd) (mem_compl.2 (Label.mem_boundaryRegion.1 h1).2) (touch_of_mem_deviationBonds hb).1)
    rw [fluctuatedField_apply, fluctuatedField_apply, h3]
    exact congrArg (fun a => expChart (T.g • a) * _) (congrFun (Scales.fluctOnBonds_extendFluct _ A) b).symm
  · exact ((hV'.apply_of_notMem b hbΩ).trans (fibreStepAt_Vn_of_notMem hT hbΩ)).symm

end CoreTerm

end WilsonLoop

end CoreLean

end
