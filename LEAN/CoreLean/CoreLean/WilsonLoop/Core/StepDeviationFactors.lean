module

public import CoreLean.WilsonLoop.Core.StepFactors
public import CoreLean.WilsonLoop.Core.ComponentField

@[expose] public section

/-!
# The local factors of the tests of the deviation

The factors of `ζ(Ω^c_{n+1})` and of the local tests `χ'^{loc}_n(S_{n+1})` of the deviation which belong to one component of `Z_{n+1}` (Core,
`eq:step-operation`, the proof of `thm:step-density`). They read `V_{n+1}`, `V^{out}_n`, the outer variable, and the local field `V^{(n)}_𝖸`, in the
component only.

* `CoreTerm.compField`: the local field formed with the fields in the component.
* `CoreTerm.compStepField`: the field `V_n` at the bonds of the tests of the cubes which are not contained in `Ω_{n+1}`.
* `CoreTerm.LocalWeights.zeta`: the factors of `ζ(Ω^c_{n+1})`.
* `CoreTerm.LocalWeights.localTests`: the factors of `χ'^{loc}_n(S_{n+1})`.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem}

/-- The sites of `□^{∼4}` are at a distance of at most half the side of a cube of `𝗋_{n+1}` from the centre of `□`. -/
theorem CubeSystem.two_mul_dinf_centre_le {n : ℕ} {hk : n < C.k} (hM : (C.L + 9) * C.M₂ ≤ C.M) {c : (C.s (n + 1) hk).Idx} {z : Site C.size}
    (hz : z ∈ cubeSupport C (n + 1) hk c 4) : 2 * Blocks.dinf z ((C.s (n + 1) hk).centre c) ≤ (C.r (n + 1) hk).side := by
  rw [cubeSupport, unionSites_enlargeIter_refine (C.m_side_dvd_s hk), singleton_biUnion] at hz
  have hz' : Blocks.dinf z ((C.s (n + 1) hk).centre c) ≤ ((C.s (n + 1) hk).side - 1) / 2 + 4 * (C.m (n + 1) hk).side := mem_siteBox.1 hz
  rw [C.s_side (j := n + 1) hk, C.m_side (j := n + 1) hk] at hz'
  rw [C.r_side (j := n + 1) hk]
  have h1 := Nat.mul_le_mul_right (C.R (n + 1) * C.L ^ (n + 1)) hM
  have e1 : (C.L + 9) * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) =
      C.L * C.M₂ * C.R (n + 1) * C.L ^ (n + 1) + 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) := by ring
  have e2 : C.M * (C.R (n + 1) * C.L ^ (n + 1)) = C.M * C.R (n + 1) * C.L ^ (n + 1) := by ring
  omega

variable {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-! ### The local fields -/

variable (f Ω) in
/-- The field `V^{out}_n` at a value `φ` of the fields of the components of `Z_n`. -/
abbrev outAt (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier) : GField G (C.cellNum n) := GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)

variable (T R Λ) in
/-- **The local field `V^{(n)}_𝖸` formed with the fields in a component.** -/
def compField (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) : GField G (C.cellNum n) :=
  Label.fillField T.minimiserSetting.boundaryParams (.ofCascade Ω R Λ) T.hLR ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) V (outAt f Ω φ v)

open Classical in
variable (T R Λ) in
/-- **The field `V_n` near the bonds of the tests outside `Ω_{n+1}`**: `e^{i g_n A'} V^{(n)}_𝖸` on the bonds with an end in `Ω_{n+1}`, and `V^{out}_n` on
the others (`BoundaryChangeConstants.LocalisedFieldClose.stepField_apply_eq`). -/
def compStepField (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    GField G (C.cellNum n) := fun μ y =>
  if (μ, y) ∈ C.stepBonds hk (Ω : Finset _) then fluctuatedField T.g (C.fluctOnBonds n hk _ A) (compField T R Λ X V φ v) μ y else outAt f Ω φ v μ y

/-- The reference field of the test of the deviation of a cube at the block field `V_{n+1}`. -/
abbrev cubeRef (c : DensityConstants C G) (hk : n < C.k) (V : GField G (C.cellNum (n + 1))) (d : (C.s (n + 1) hk).Idx) : GField G (C.cellNum n) :=
  c.historyTests.cubeTest.cubeReferenceField c.historyTests.𝔱 n hk d V

open Classical in
variable (T R Λ) in
/-- **The test of the deviation of a cube which is not contained in `Ω_{n+1}`.** -/
def compDeviation (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)
    (d : (C.s (n + 1) hk).Idx) : ℝ≥0∞ :=
  if c.historyTests.cubeTest.test (n + 1) hk d V = ⊤ then ⊤ else cubeDeviation n hk d (compStepField T R Λ X V φ v A) (cubeRef c hk V d)

/-! ### Measurability -/

section Measurable

variable {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}

variable (c f Ω R Λ) in
/-- The space of the arguments of the local factors. -/
abbrev StepArg : Type := GField G (C.cellNum (n + 1)) × f.Fields × (t.label.stepOutBonds Ω → G.carrier) ×
  ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)

theorem measurable_outAt : Measurable fun p : StepArg c f Ω R Λ => outAt f Ω p.2.1 p.2.2.1 :=
  (GField.measurable_glue _).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (f.measurable_rest.comp (measurable_fst.comp measurable_snd)))

theorem measurable_outerFluct (b : Fin 4 × Site (C.cellNum n)) : Measurable fun p : StepArg c f Ω R Λ => C.fluctOnBonds n hk _ p.2.2.2 b :=
  (Scales.continuous_fluctOnBonds_apply b).measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

theorem measurable_compField : Measurable fun p : StepArg c f Ω R Λ => compField T R Λ X p.1 p.2.1 p.2.2.1 := by
  have h1 : Measurable fun p : StepArg c f Ω R Λ => (p.1, outAt f Ω p.2.1 p.2.2.1) := measurable_fst.prodMk measurable_outAt
  have h2 := (Label.measurable_fillField (P := T.minimiserSetting.boundaryParams) (σ := .ofCascade Ω R Λ) (hLR := T.hLR)
    ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X)).comp h1
  unfold compField
  exact h2

theorem measurable_compStepField : Measurable fun p : StepArg c f Ω R Λ => compStepField T R Λ X p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 := (continuous_fluctuatedField (hG := c.historyTests.cubeTest.hG) (m := C.cellNum n) T.g).measurable.comp
    ((measurable_pi_iff.2 (measurable_outerFluct (f := f) (Ω := Ω) (R := R) (Λ := Λ) (c := c))).prodMk (measurable_compField (T := T) (X := X)))
  refine Measurable.of_eval fun μ => Measurable.of_eval fun y => ?_
  unfold compStepField
  split_ifs
  · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp h1)
  · exact (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp measurable_outAt)

include T in
theorem measurable_cubeRef (d : (C.s (n + 1) hk).Idx) : Measurable fun p : StepArg c f Ω R Λ => cubeRef c hk p.1 d :=
  ((measurable_evaluationField n hk (T.minimiserSetting.measurable_cubeMinimiser hk d)).comp
    (Measurable.of_eval (measurable_cubeData C c.historyTests.cubeTest.hr (n + 1) hk))).comp measurable_fst

theorem measurable_compDeviation (d : (C.s (n + 1) hk).Idx) :
    Measurable fun p : StepArg c f Ω R Λ => compDeviation T R Λ X p.1 p.2.1 p.2.2.1 p.2.2.2 d := by
  refine Measurable.ite ?_ measurable_const (measurable_cubeDeviation measurable_compStepField (measurable_cubeRef (T := T) d) d)
  exact ((c.historyTests.cubeTest.measurable_test (n + 1) hk d).comp measurable_fst) (measurableSet_singleton _)

omit [NeZero N] in
theorem _root_.CoreLean.WilsonLoop.HistoryTests.measurable_gaugeFactor (H : HistoryTests C G) (g : ℝ) (y : (C.cells (n + 1) hk).Idx) :
    Measurable fun V => H.gaugeFactor hk g V y :=
  (measurable_const.mul (H.𝔱.measurable_axialCutoff _ _ _ _)).mul (Real.measurable_exp.comp (measurable_const.mul (H.𝔱.measurable_gaugeFixingFunction _ _ _)))

end Measurable

/-! ### Locality -/

omit [NeZero N] in
/-- The gauge fixing factor at a point reads the field at the bonds in the cube of `𝗋_{n+1}` of the point. -/
theorem _root_.CoreLean.WilsonLoop.HistoryTests.gaugeFactor_congr (H : HistoryTests C G) (g : ℝ) {y : (C.cells (n + 1) hk).Idx} {V V' : GField G (C.cellNum n)}
    (h : ∀ b : Fin 4 × Site (C.cellNum n), (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2) = Label.cellCube hk y →
      (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = Label.cellCube hk y → V b.1 b.2 = V' b.1 b.2) :
    H.gaugeFactor hk g V y = H.gaugeFactor hk g V' y := by
  have hw : ∀ w : Site (C.cellNum n), parent (C.cells n hk.le) (C.cells (n + 1) hk) w = y →
      (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre w) = Label.cellCube hk y := fun w hw => by
    rw [← parent_cubeOf (C.cells_side_dvd_r hk), cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ hk n.le_succ) w, hw, Label.cellCube,
      cubeOf_centre_eq_parent (C.cells_side_dvd_r hk)]
  have h1 : ∀ z ∈ C.offCentrePoints n hk {y}, H.𝔱.transport n hk V z = H.𝔱.transport n hk V' z := fun z hz => by
    refine H.𝔱.transport_congr n hk V V' z fun b hb => ?_
    obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
    have hy := mem_singleton.1 (Scales.mem_offCentrePoints.1 hz).1
    exact h b (hw _ ((mem_children.1 h2).trans hy)) (hw _ ((mem_children.1 h3).trans hy))
  rw [HistoryTests.gaugeFactor, HistoryTests.gaugeFactor, H.𝔱.axialCutoff_congr _ _ h1, H.𝔱.gaugeFixingFunction_congr _ h1]

section Local

variable {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {V V' : GField G (C.cellNum (n + 1))}
  {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier}
  {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG} {d : (C.s (n + 1) hk).Idx}

include hX

theorem mem_bondsNear_of_mem_cubeSupport (hM : (C.L + 9) * C.M₂ ≤ C.M) (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X)
    {b : Fin 4 × Site (C.cellNum (n + 1))} (hb : b ∈ bondsIn (n := C.cellNum (n + 1)) ((C.cells (n + 1) hk).pointsIn (cubeSupport C (n + 1) hk d 4))) :
    b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X) :=
  ⟨⟨_, Label.centre_mem_component hX hd, CubeSystem.two_mul_dinf_centre_le hM (mem_pointsIn.1 (mem_bondsIn.1 hb).1)⟩,
    ⟨_, Label.centre_mem_component hX hd, CubeSystem.two_mul_dinf_centre_le hM (mem_pointsIn.1 (mem_bondsIn.1 hb).2)⟩⟩

theorem test_eq_of_bondsNear (hM : (C.L + 9) * C.M₂ ≤ C.M) (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X)
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2) :
    c.historyTests.cubeTest.test (n + 1) hk d V = c.historyTests.cubeTest.test (n + 1) hk d V' :=
  c.historyTests.cubeTest.test_congr fun b hb => hV b (mem_bondsNear_of_mem_cubeSupport hX hM hd hb)

theorem cubeRef_eq_of_bondsNear (hM : (C.L + 9) * C.M₂ ≤ C.M) (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X)
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ deviationBonds n hk d) : cubeRef c hk V d b.1 b.2 = cubeRef c hk V' d b.1 b.2 :=
  c.historyTests.cubeTest.cubeReferenceField_apply_congr c.historyTests.𝔱 (fun b hb => hV b (mem_bondsNear_of_mem_cubeSupport hX hM hd hb))
    (deviationBonds_subset_bondsWithin d hb)

/-- **The local field formed with the fields in a component reads the fields of the component.** -/
theorem compField_eq (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b) :
    compField T R Λ X V φ v = compField T R Λ X V' φ' v' := by
  refine Label.fillField_congr (fun b h1 h2 => hV b ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩) fun b h1 h2 => glue_rest_congr T hX hφ hv ?_ ?_
  · rw [Blocks.dinf_self]
    exact Nat.zero_le _
  · rw [Blocks.dinf_self]
    exact Nat.zero_le _
  · rwa [Label.step_Ω_succ] at h1
  · rwa [Label.step_Ω_succ] at h2

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
include hΛ

theorem compStepField_eq (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X)
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk d) :
    compStepField T R Λ X V φ v A b.1 b.2 = compStepField T R Λ X V' φ' v' A' b.1 b.2 := by
  unfold compStepField
  split_ifs with h
  · rw [fluctuatedField_apply, fluctuatedField_apply, compField_eq hX hV hφ hv, fluctOnBonds_eq_of_mem_deviationBonds hΛ hX hA hd hb]
  · have h1 := not_or.1 fun h1 => h (C.mem_stepBonds.2 h1)
    exact glue_rest_eq_of_touch hX hφ hv (Label.centre_mem_component hX hd) (touch_of_mem_deviationBonds hb).1 h1.1 (touch_of_mem_deviationBonds hb).2 h1.2

/-- **The test of the deviation of a cube of a component reads the fields of the component.** -/
theorem compDeviation_eq (hM : (C.L + 9) * C.M₂ ≤ C.M) (hd : Label.sCube hk d ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X)
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) :
    compDeviation T R Λ X V φ v A d = compDeviation T R Λ X V' φ' v' A' d := by
  unfold compDeviation
  rw [test_eq_of_bondsNear hX hM hd hV]
  split_ifs
  · rfl
  · exact bondsDeviation_congr (fun b hb => compStepField_eq hX hΛ hd hV hφ hv hA hb) fun b hb => cubeRef_eq_of_bondsNear hX hM hd hV hb

omit hΛ in
theorem gaugeFactor_outAt_eq (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    {y : (C.cells (n + 1) hk).Idx} (hy : Label.cellCube hk y ∈ Label.compCubes (.ofCascade Ω R Λ) T.hLR X) (hyΩ : Label.cellCube hk y ∉ (Ω : Finset _)) :
    c.historyTests.gaugeFactor hk T.g (outAt f Ω φ v) y = c.historyTests.gaugeFactor hk T.g (outAt f Ω φ' v') y := by
  refine c.historyTests.gaugeFactor_congr T.g fun b h1 h2 => ?_
  have hx : (C.cells (n + 1) hk).centre y ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X := by
    rw [← Label.unionSites_compCubes hX, mem_unionSites]
    exact hy
  refine glue_rest_eq_of_touch hX hφ hv hx (by rw [h1]; exact near_refl _ _) (fun h => hyΩ ?_) (by rw [h2]; exact near_refl _ _) fun h => hyΩ ?_
  · rw [← h1]
    exact mem_unionSites.1 h
  · rw [← h2]
    exact mem_unionSites.1 h

end Local

end CoreTerm

end WilsonLoop

end CoreLean

end
