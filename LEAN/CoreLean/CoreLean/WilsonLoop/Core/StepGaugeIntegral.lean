module

public import CoreLean.WilsonLoop.Core.StepComponentAction
public import CoreLean.WilsonLoop.Core.GaugeFixingWeight
public import CoreLean.WilsonLoop.Core.ZetaProduct
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# The integral of the gauge fixing over the fields of a component

The factors of the gauge fixing at the points of a component `𝒳` read the field `V^{out}_n` on the bonds of
the blocks of these points. These bonds are Haar distributed bonds of `𝒳` with no end in `Ω_{n+1}`, so that
the factors are functions of the field on the bonds of `𝒳` only, and `lem:gauge-fixing-weight` gives
their integral (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-component-factor`, "The field
of the layer `n` and the gauge fixing").

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.gaugeExt`: the field on the bonds of a component, continued by the identity.
* `CoreLean.WilsonLoop.CoreTerm.gaugePart`: the factors of the gauge fixing of a pair, without the exponentials at
  the points of a set `𝖯₀`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.gaugeFactor_gaugeExt`: the factors read the bonds of the component.
* `CoreLean.WilsonLoop.CoreTerm.lintegral_gaugePart_le`: the integral.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

namespace CoreTerm

open DensityTerm.ComponentForm Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {P : Finset (C.s (n + 1) hk).Idx} {y : (C.cells (n + 1) hk).Idx}

/-- **The bonds of the blocks of the points of the gauge fixing in `𝒳`** are bonds of `V^{out}_n` in `𝒳`. -/
theorem mem_stepOutBonds_of_cubeOf_eq (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    (hy : y ∈ (t.label.gaugePointsOff hk P (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X))
    {b : Fin 4 × Site (C.cellNum n)} (h1 : (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre b.2) = cellCube hk y)
    (h2 : (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre (b.2 + unit _ b.1)) = cellCube hk y) :
    ∃ h : b ∈ t.label.stepOutBonds Ω, stepComp T Ω R Λ (.inr (.inl ⟨b, h⟩)) = X := by
  obtain ⟨hy1, hyX⟩ := mem_filter.1 hy
  obtain ⟨hyP, hyΩ⟩ := mem_filter.1 hy1
  have hD : cellCube hk y ∈ t.label.D₁ hk := t.label.D₂_subset_D₁ hk (mem_unionSites.1 (mem_filter.1 hyP).2)
  have hΛ : ∀ x, (C.r (n + 1) hk).cubeOf x = cellCube hk y → x ∉ t.label.Z n := fun x hx hxZ ↦ by
    refine mem_compl.1 hD (subset_enlargeIter 4 _ (mem_meet.2 ⟨(C.pi n hk.le).cubeOf x, ?_, _, cubeOf_mem_largeCubes hxZ, near_refl 1 _⟩))
    exact (parent_cubeOf (C.pi_side_dvd_r_succ hk) x).trans hx
  have hhaar : b ∈ t.label.haarBonds := by
    by_contra h
    exact (exists_mem_Z_of_notMem_haarBonds h).elim (hΛ _ h1) (hΛ _ h2)
  have hout : b ∈ t.label.stepOutBonds Ω := t.label.mem_stepOutBonds.2 ⟨hhaar, fun h ↦ hyΩ (mem_unionSites.2 ?_)⟩
  · refine ⟨hout, compAt_eq_of_mem hX ?_⟩
    rw [← unionSites_compCubes hX, mem_unionSites]
    exact (congrArg (· ∈ compCubes _ _ _) h1).mpr hyX
  · rcases C.mem_stepBonds.1 h with h | h
    · exact (congrArg (· ∈ (Ω : Finset _)) h1).mp (mem_unionSites.1 h)
    · exact (congrArg (· ∈ (Ω : Finset _)) h2).mp (mem_unionSites.1 h)

variable (T Ω R Λ X) in
open Classical in
/-- **A field on the bonds of `V^{out}_n` in a component**, continued by the identity. -/
def gaugeExt (v : BondIn T Ω R Λ X → G.carrier) : GField G (C.cellNum n) :=
  GField.glue (t.label.stepOutBonds Ω) (fun b ↦ if h : stepComp T Ω R Λ (.inr (.inl b)) = X then v ⟨b, h⟩ else 1) 1

theorem gaugeExt_apply (v : BondIn T Ω R Λ X → G.carrier) {b : Fin 4 × Site (C.cellNum n)} (h : b ∈ t.label.stepOutBonds Ω)
    (hb : stepComp T Ω R Λ (.inr (.inl ⟨b, h⟩)) = X) : gaugeExt T Ω R Λ X v b.1 b.2 = v ⟨⟨b, h⟩, hb⟩ :=
  (GField.glue_of_mem h).trans (dite_eq_left hb)

/-- **The factors of the gauge fixing at the points of a component read the bonds of the component.** -/
theorem gaugeFactor_gaugeExt (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    (hy : y ∈ (t.label.gaugePointsOff hk P (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X)) {V : GField G (C.cellNum n)}
    {v : BondIn T Ω R Λ X → G.carrier} (hv : ∀ b : BondIn T Ω R Λ X, V b.1.1.1 b.1.1.2 = v b) (g : ℝ) :
    c.historyTests.gaugeFactor hk g V y = c.historyTests.gaugeFactor hk g (gaugeExt T Ω R Λ X v) y :=
  c.historyTests.gaugeFactor_congr g fun b h1 h2 ↦ by
    obtain ⟨h, hb⟩ := mem_stepOutBonds_of_cubeOf_eq hX hy h1 h2
    exact (hv ⟨⟨b, h⟩, hb⟩).trans (gaugeExt_apply v h hb).symm

/-- The cutoff of the axial gauge at the points of a component reads the bonds of the component. -/
theorem axialCutoff_gaugeExt (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {P₀ : Finset (C.cells (n + 1) hk).Idx}
    (hP₀ : P₀ ⊆ (t.label.gaugePointsOff hk P (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X)) {V : GField G (C.cellNum n)}
    {v : BondIn T Ω R Λ X → G.carrier} (hv : ∀ b : BondIn T Ω R Λ X, V b.1.1.1 b.1.1.2 = v b) (ε : ℝ) :
    c.𝔱.axialCutoff n hk ε P₀ V = c.𝔱.axialCutoff n hk ε P₀ (gaugeExt T Ω R Λ X v) := by
  refine c.𝔱.axialCutoff_congr _ _ fun z hz ↦ c.𝔱.transport_congr n hk _ _ z fun b hb ↦ ?_
  have hy := (Scales.mem_offCentrePoints.1 hz).1
  have hw : ∀ w : Site (C.cellNum n), parent (C.cells n hk.le) (C.cells (n + 1) hk) w = parent (C.cells n hk.le) (C.cells (n + 1) hk) z →
      (C.r (n + 1) hk).cubeOf ((C.cells n hk.le).centre w) = cellCube hk (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) := fun w hw ↦ by
    rw [← parent_cubeOf (C.cells_side_dvd_r hk), cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ hk n.le_succ) w, hw, cellCube,
      cubeOf_centre_eq_parent (C.cells_side_dvd_r hk)]
  obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
  obtain ⟨h, hb⟩ := mem_stepOutBonds_of_cubeOf_eq hX (hP₀ hy) (hw _ (mem_children.1 h2)) (hw _ (mem_children.1 h3))
  exact (hv ⟨⟨b, h⟩, hb⟩).trans (gaugeExt_apply v h hb).symm

variable (T Ω R Λ X) in
/-- **The factors of the gauge fixing** at the points of a set `Y`, without the exponentials at the points of `𝖯₀` (Core, the proof of `lem:step-component-factor`),
as a function of the field on the bonds of the component. -/
def gaugePart (g : ℝ) (Y P₀ : Finset (C.cells (n + 1) hk).Idx) (v : BondIn T Ω R Λ X → G.carrier) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ y ∈ Y \ P₀, c.historyTests.gaugeFactor hk g (gaugeExt T Ω R Λ X v) y) *
    ((gaugeNormalisation G g (c.ε n).toReal ^ ((C.L ^ 4 - 1) * #P₀))⁻¹ * c.𝔱.axialCutoff n hk (c.ε n).toReal P₀ (gaugeExt T Ω R Λ X v)))

theorem measurable_gaugeExt : Measurable (gaugeExt T Ω R Λ X) := by
  have key : ∀ b : t.label.stepOutBonds Ω, Measurable fun v : BondIn T Ω R Λ X → G.carrier ↦
      if h : stepComp T Ω R Λ (.inr (.inl b)) = X then v ⟨b, h⟩ else 1 := fun b ↦ by
    by_cases h : stepComp T Ω R Λ (.inr (.inl b)) = X
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_const
  exact (GField.measurable_glue _).comp ((Measurable.of_eval key).prodMk measurable_const)

theorem measurable_gaugePart (g : ℝ) (Y P₀ : Finset (C.cells (n + 1) hk).Idx) : Measurable (gaugePart T Ω R Λ X g Y P₀) :=
  (((Finset.measurable_prod _ fun y _ ↦ (c.historyTests.measurable_gaugeFactor g y).comp measurable_gaugeExt)).mul
    (measurable_const.mul ((c.𝔱.measurable_axialCutoff n hk _ _).comp measurable_gaugeExt))).ennreal_ofReal

/-- **The integral of the gauge fixing over the fields of a component** (Core, the proof of `lem:step-component-factor`, "The field of the layer `n` and the
gauge fixing"): the normalised factors integrate to one, and each point of `𝖯₀` costs the factor `(C_v (ε_n/g_n)^d)^{L⁴-1}`. -/
theorem lintegral_gaugePart_le {rσ g : ℝ} {hG' : G.LieInput} (hrσ : IsHaarDensityRadius hG' rσ) (hg : 0 < g) (hgε : g ≤ (c.ε n).toReal)
    (hε : (c.ε n).toReal ≤ min c.r (2 * rσ / Real.pi)) (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {Y P₀ : Finset (C.cells (n + 1) hk).Idx}
    (hY : Y ⊆ (t.label.gaugePointsOff hk P (Ω : Finset _)).filter (cellCube hk · ∈ compCubes (.ofCascade Ω R Λ) T.hLR X)) (hP₀ : P₀ ⊆ Y) :
    ∫⁻ v, gaugePart T Ω R Λ X g Y P₀ v ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal ((4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG') *
        ((c.ε n).toReal / g) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG')) ^ ((C.L ^ 4 - 1) * #P₀)) := by
  classical
  have hinj : Function.Injective fun b : BondIn T Ω R Λ X ↦ (⟨b.1.1, mem_univ _⟩ : ((univ : Finset (Fin 4 × Site (C.cellNum n))) : Type _)) :=
    fun b b' h ↦ by
      have h' : b.1.1 = b'.1.1 := congrArg (fun z : ((univ : Finset (Fin 4 × Site (C.cellNum n))) : Type _) ↦ z.1) h
      exact Subtype.ext (Subtype.ext h')
  have hmp := measurePreserving_pi_comp (X := fun _ ↦ G.carrier) (fun _ ↦ haar G) hinj
  refine (hmp.lintegral_comp (measurable_gaugePart g Y P₀)).symm.trans_le ?_
  refine le_trans (lintegral_mono fun v ↦ le_of_eq ?_) (c.𝔱.lintegral_gaugeFixingWeight_mul_axialCutoff_le c.hr hrσ hg hgε hε hP₀
    (B := univ) (fun b hb ↦ absurd (mem_univ b) hb) 1)
  have hv : ∀ b : BondIn T Ω R Λ X, GField.glue (univ : Finset (Fin 4 × Site (C.cellNum n))) v 1 b.1.1.1 b.1.1.2 = v ⟨b.1.1, mem_univ _⟩ :=
    fun b ↦ GField.glue_of_mem (mem_univ _)
  unfold gaugePart
  rw [← axialCutoff_gaugeExt hX (hP₀.trans hY) hv, prod_congr rfl fun y hy ↦ (gaugeFactor_gaugeExt hX (hY (mem_sdiff.1 hy).1) hv g).symm, prod_gaugeFactor]
  unfold TransportRule.gaugeFixingWeight
  exact congrArg ENNReal.ofReal (congrArg (· * _) (mul_assoc _ _ _))

end CoreTerm

end CoreLean.WilsonLoop

end

end
