module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
public import CoreLean.WilsonLoop.Core.StepField
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.BorelSpace.ContinuousOn

/-!
# The field of the step identity is Borel in all its variables

On the right of `eq:step-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`) the field `eq:step-field` is integrated over the fluctuation `A`, the field
`W ∈ 𝒲(V^{out}_n)` and the field `V^{out}_n` on the bonds outside the region, continued by a fixed
field `F`.  The reference field `V^{ref}_W` (`stepReference`) depends on `(V^{out}_n, W)`, and the
set `𝒲` on `V^{out}_n`.  This file proves that the field, the Jacobian `𝒥(V^{ref}_W, B̃)` and the
factor `z(V^{ref}_W)` of the central bonds are Borel functions of all these variables on the
domain of the integrals, in the setting of `thm:minimiser`.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.stepOuterDomain`: the pairs `(V^{out}_n, W)` with
  `W ∈ 𝒲(V^{out}_n)`, the domain `T₂` of the integrals over `V^{out}_n` and `W`.
* `CoreLean.WilsonLoop.HistoryTests.stepDomain`: the domain `T₃ = T₂ × {g_n ‖A‖_∞ ≤ a}` of the
  three integrals (`fluctDomain`).

## Main statements

* `GField.measurable_swap_glue_left`: `(V^{out}_n, W) ↦ (W, V^{out}_n ∪ F)`, the arguments of the
  functions of the step, is Borel.
* `HistoryTests.measurableSet_stepOuterDomain`, `measurableSet_stepDomain`: `T₂` and `T₃` are Borel
  sets.
* `HistoryTests.mapsTo_stepReference_fluctChartDomain`: `(V^{out}_n, W, B̃) ↦ (V^{ref}_W, B̃)`
  maps `T₂ × {‖B̃‖_∞ ≤ a_8}` into the domain of the coordinates (`fluctChartDomain`).
* `HistoryTests.measurable_stepNewField_glue`, `measurable_stepReference_glue`: the field
  `(W, M(V^{out}_n))` and `V^{ref}_W` are Borel in `(V^{out}_n, W)`.
* `HistoryTests.measurable_stepField_domRestrict`: the field `eq:step-field` is Borel on `T₃`
  (`thm:fluctuation-coordinates`(iii)).
* `HistoryTests.measurable_fluctJacobian_stepReference_domRestrict`: `𝒥(V^{ref}_W, B̃)` is Borel
  on `T₂ × {‖B̃‖_∞ ≤ a_8}` (`eq:jacobian`).
* `HistoryTests.measurable_centralFactor_stepReference_domRestrict`: `z(V^{ref}_W)` is Borel on
  `T₂` (`eq:step-constant`, `def:step-weights`(iii)).

## Implementation notes

* **Functions on a domain.**  The field reads the coordinates `Ψ` and the classical choices in
  them off their domain, where nothing is claimed about them; so the statements are about the
  restrictions to the domains (`Set.domRestrict`).  Each is a map continuous on the domain of the
  coordinates (`continuousOn_fluctCoord_prod`, `continuousOn_fluctJacobian`) or on the domain of
  `det(L q_c)` (`measurable_centralFactor`), after the Borel map `(V^{out}_n, W) ↦ V^{ref}_W`
  (`measurable_stepReference`, in the setting of `thm:minimiser`), which sends the domain of the
  integrals into it (`ContinuousOn.measurable_domRestrict_comp`, `Measurable.domRestrict_comp`).
* **The variables.**  `V^{out}_n` is a field on the bonds `Label.stepOutBonds`, continued by an
  arbitrary fixed field `F`, as in `stepTerm`; the case of a step of `thm:fluctuation-coordinates`
  (`IsStepReferenceFamily`) is assumed at every `V^{out}_n`, as the setting of `thm:step-identity`
  provides it (a field of the setting; ledger #639).  The Core states only the continuity in
  `(W, A)` at a fixed `V^{out}_n` (`continuousOn_stepField`); the joint measurability in
  `V^{out}_n` is what the integral over it, and the exchange of the sum over the sets `𝖱` with the
  integrals, use.
* **The radius.**  The bound `a_8` of the fluctuation is any number with
  `(2 + 4 L³ C_ul) a_8 ≤ a_7`, the first condition of `eq:coordinates-constant`, which is all the
  domain of the coordinates needs; the setting of `thm:step-identity` takes `(π/2) C₁₂ ε_n`.
* **Elaboration.**  Several proofs elaborate a composition before its expected type
  (`exact (h :)`): unified against the statement, the heavy definitions of the step are unfolded.
* `GField.measurable_swap_glue_left` belongs with the gluing (`Lattice/Glue.lean`); it is stated
  here so that the many importers of that file are not rebuilt for it.

## References

* Core, `thm:step-identity` and its proof, `thm:fluctuation-coordinates`(iii), `eq:jacobian`,
  `eq:step-constant`, `def:step-weights`(iii), `def:coordinate-setting`.
-/

@[expose] public section

open MeasureTheory Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace GField

/-- **`(v, x) ↦ (x, v ∪ V)` is measurable**, for a field `V` continued on `B` by the values `v`
(`measurable_glue_left`): the order of the arguments `(W, V^{out}_n)` of the functions of the step,
from the order `(V^{out}_n, W)` of its integrals. -/
theorem measurable_swap_glue_left {m : ℕ} {G : GaugeGroup N} {B : Finset (Fin 4 × Site m)}
    {β : Type*} [MeasurableSpace β] (V : GField G m) :
    Measurable fun p : (B → G.carrier) × β ↦ (p.2, glue B p.1 V) :=
  measurable_snd.prodMk ((measurable_glue_left V).comp measurable_fst)

end GField

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk)

/-! ### The domain of the integrals over `V^{out}_n` and `W` -/

section Domain

variable (W : Finset (Site C.size)) (V : Data G C.toScales) (F : GField G (C.cellNum n)) (ε : ℝ)

/-- **The domain `T₂` of the integrals over `V^{out}_n` and `W`** on the right of
`eq:step-identity` (Core, `thm:step-identity`): the pairs of a field `V^{out}_n` on the Haar
distributed bonds with no end in `Ω_{n+1}` (`Label.stepOutBonds`) and of a field `W` on
`𝖼(Ω_{n+1})` with `W ∈ 𝒲` (`stepRegularSet`) at `V^{out}_n` continued by the fixed field `F`. -/
def stepOuterDomain :
    Set ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) :=
  {p | p.2 ∈ H.stepRegularSet ℓ hLR Ω W V ε (GField.glue (ℓ.stepOutBonds Ω) p.1 F)}

variable {H ℓ hLR Ω V F W ε} in
@[simp]
theorem mem_stepOuterDomain
    {p : (ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)} :
    p ∈ H.stepOuterDomain ℓ hLR Ω W V F ε ↔
      p.2 ∈ H.stepRegularSet ℓ hLR Ω W V ε (GField.glue (ℓ.stepOutBonds Ω) p.1 F) :=
  Iff.rfl

/-- **`T₂` is a Borel set** (Core, `thm:step-identity`): `𝒲` is a Borel set of `(W, V^{out}_n)`
(`measurableSet_stepRegularSet`), and the gluing to `F` is measurable. -/
theorem measurableSet_stepOuterDomain : MeasurableSet (H.stepOuterDomain ℓ hLR Ω W V F ε) := by
  exact ((H.measurableSet_stepRegularSet ℓ hLR Ω W V ε).preimage
    (GField.measurable_swap_glue_left (B := ℓ.stepOutBonds Ω) F) :)

/-- **The domain `T₃` of the three integrals** on the right of `eq:step-identity` (Core,
`thm:step-identity`): the triples `((V^{out}_n, W), A)` with `W ∈ 𝒲(V^{out}_n)` (`stepOuterDomain`)
and `g_n ‖A‖_∞ ≤ a` (`fluctDomain`; the Core: `a = (π/2) C₁₂ ε_n`). -/
def stepDomain (g a : ℝ) :
    Set (((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)) :=
  H.stepOuterDomain ℓ hLR Ω W V F ε ×ˢ fluctDomain H.cubeTest.hG g a

variable {H ℓ hLR Ω V F W ε} in
@[simp]
theorem mem_stepDomain {g a : ℝ}
    {q : ((ℓ.stepOutBonds Ω → G.carrier) × ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
      (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG)} :
    q ∈ H.stepDomain ℓ hLR Ω W V F ε g a ↔
      q.1 ∈ H.stepOuterDomain ℓ hLR Ω W V F ε ∧ q.2 ∈ fluctDomain H.cubeTest.hG g a :=
  Iff.rfl

/-- **`T₃` is a Borel set** (Core, `thm:step-identity`): `measurableSet_stepOuterDomain`,
`measurableSet_fluctDomain`. -/
theorem measurableSet_stepDomain (g a : ℝ) : MeasurableSet (H.stepDomain ℓ hLR Ω W V F ε g a) :=
  (H.measurableSet_stepOuterDomain ℓ hLR Ω W V F ε).prod (measurableSet_fluctDomain _ _)

variable {H ℓ hLR Ω V F W ε} in
/-- **`(V^{out}_n, W, B̃) ↦ (V^{ref}_W, B̃)` maps `T₂ × {‖B̃‖_∞ ≤ a_8}` into the domain of the
coordinates** (Core, `thm:fluctuation-coordinates`), when the case of a step
(`IsStepReferenceFamily`) holds at every `V^{out}_n`: `IsReferenceFamily.mapsTo_fluctChartDomain` at
each `V^{out}_n`. -/
theorem mapsTo_stepReference_fluctChartDomain {a₈ : ℝ}
    (hfam : ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
      H.IsStepReferenceFamily ℓ hLR Ω W V ε (GField.glue (ℓ.stepOutBonds Ω) Vout F)) :
    MapsTo (Prod.map (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ↦
          H.stepReference ℓ hLR Ω W V p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F)) id)
      (H.stepOuterDomain ℓ hLR Ω W V F ε ×ˢ
        {B | ‖lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).starBonds B‖ ≤ a₈})
      (fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈) :=
  fun q hq ↦ ((hfam q.1.1).isCoordinateSetting q.1.2 hq.1).mk_mem_fluctChartDomain hq.2

end Domain

/-! ### Measurability in the setting of `thm:minimiser` -/

section Measurability

variable {V : Data G C.toScales} (F : GField G (C.cellNum n)) [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc) {heM₁ : K.eM₁ ≤ C.mT + C.k}
  (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) {ε : ℝ}

variable {H ℓ hLR Ω}

omit [NeZero N] in
/-- **The field `(W, M(V^{out}_n))` of `T^{(n+1)}` is Borel in `(V^{out}_n, W)`** (Core, implicit
in the proof of `thm:step-identity`), with `V^{out}_n` continued by the fixed field
(`measurable_stepNewField`). -/
theorem measurable_stepNewField_glue :
    Measurable fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ↦
      H.stepNewField ℓ hLR Ω p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F) := by
  exact ((H.measurable_stepNewField ℓ hLR Ω).comp (GField.measurable_swap_glue_left F) :)

include hS in
/-- **The reference field `V^{ref}_W` is Borel in `(V^{out}_n, W)`** (Core, implicit in the proof
of `thm:step-identity`), with `V^{out}_n` continued by the fixed field, in the setting of
`thm:minimiser` (`measurable_stepReference`). -/
theorem measurable_stepReference_glue :
    Measurable fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ↦
      H.stepReference ℓ hLR Ω W.sites V p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F) := by
  exact ((H.measurable_stepReference ℓ hLR Ω V hS W).comp (GField.measurable_swap_glue_left F) :)

variable (hfam : ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
  H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))
  {a₈ : ℝ} (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
    unitFixedRadius H.cubeTest.r C.L)
include hS hfam ha₈

/-- **The field `eq:step-field` is Borel on `T₃`** (Core, `thm:fluctuation-coordinates`(iii),
`thm:step-identity`): its restriction to the triples `((V^{out}_n, W), A)` with `W ∈ 𝒲(V^{out}_n)`
and `g_n ‖A‖_∞ ≤ a` (`stepDomain`) is measurable, for `g_n ≥ 0` and `0 ≤ a ≤ a_8`, where `a_8` is
any number with `(2 + 4 L³ C_ul) a_8 ≤ a_7` (the first condition of `eq:coordinates-constant`).
The coordinates `Ψ` are continuous on their domain (`continuousOn_fluctCoord_prod`), into which
`((V^{out}_n, W), A) ↦ (V^{ref}_W, g_n A)` maps `T₃` Borel-measurably.  More general than the
Core, which states the continuity in `(W, A)` at a fixed `V^{out}_n` only
(`continuousOn_stepField`). -/
theorem measurable_stepField_domRestrict {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈) :
    Measurable ((H.stepDomain ℓ hLR Ω W.sites V F ε g a).domRestrict fun q ↦
      H.stepField ℓ hLR Ω W.sites V g q.2 q.1.2 (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F)) := by
  have hm := C.three_le_cellNum_succ hk
  -- `((V^{out}_n, W), A) ↦ (V^{ref}_W, g_n A)` is Borel, and maps `T₃` into the chart's domain
  have hκ : Measurable fun q : ((ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
      (H.stepReference ℓ hLR Ω W.sites V q.1.2 (GField.glue _ q.1.1 F),
        H.stepScaledFluct ℓ hLR Ω g q.2) :=
    ((measurable_stepReference_glue (V := V) F hS W).comp measurable_fst).prodMk
      ((H.continuous_stepScaledFluct ℓ hLR Ω g).measurable.comp measurable_snd)
  have hmaps : MapsTo (fun q : ((ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)) ×
        (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) ↦
      (H.stepReference ℓ hLR Ω W.sites V q.1.2 (GField.glue _ q.1.1 F),
        H.stepScaledFluct ℓ hLR Ω g q.2)) (H.stepDomain ℓ hLR Ω W.sites V F ε g a)
      (fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈) :=
    fun q hq ↦ mapsTo_stepReference_fluctChartDomain hfam (x := (q.1, _))
      ⟨(mem_stepDomain.1 hq).1,
        (H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg ha (mem_stepDomain.1 hq).2).trans haa₈⟩
  have hΨ := (continuousOn_fluctCoord_prod H.cubeTest.hr C.odd_L (by omega)
    ha₈).measurable_domRestrict_comp (Set.measurable_restrict_apply _ hκ) hmaps
  -- glue `Ψ` to `V^{out}_n` off `𝖻(Ω_{n+1})`, and cast back to `T^{(n)}`
  have hVo : Measurable fun q : H.stepDomain ℓ hLR Ω W.sites V F ε g a ↦
      (GField.glue (ℓ.stepOutBonds Ω) q.1.1.1 F).cast
        (C.L_mul_cellNum_succ (j := n) (by omega)).symm :=
    (GField.continuous_cast _).measurable.comp
      ((GField.measurable_glue_left F).comp (measurable_fst.comp
        (measurable_fst.comp measurable_subtype_coe)))
  exact ((GField.continuous_cast (C.L_mul_cellNum_succ (j := n) (by omega))).measurable.comp
    ((GField.measurable_glue _).comp (hΨ.prodMk hVo)) :)

/-- **The Jacobian `𝒥(V^{ref}_W, B̃)` is Borel on `T₂ × {‖B̃‖_∞ ≤ a_8}`** (Core, `eq:jacobian`,
`thm:fluctuation-coordinates`(iii)), for any `a_8` with `(2 + 4 L³ C_ul) a_8 ≤ a_7` (the first
condition of `eq:coordinates-constant`): `𝒥` is continuous on the domain of the coordinates
(`continuousOn_fluctJacobian`), into which `(V^{out}_n, W, B̃) ↦ (V^{ref}_W, B̃)` maps it
(`mapsTo_stepReference_fluctChartDomain`).  The Core leaves this measurability implicit. -/
theorem measurable_fluctJacobian_stepReference_domRestrict :
    Measurable ((H.stepOuterDomain ℓ hLR Ω W.sites V F ε ×ˢ
        {B | ‖lieForm H.cubeTest.hG (ℓ.stepCoordinateSets hLR Ω).starBonds B‖ ≤ a₈}).domRestrict
      fun q ↦ fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
        (H.stepReference ℓ hLR Ω W.sites V q.1.2 (GField.glue (ℓ.stepOutBonds Ω) q.1.1 F)).toConfig
        q.2) := by
  have hκ : Measurable (Prod.map (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
      ((ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier) ↦
        H.stepReference ℓ hLR Ω W.sites V p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F))
      (id : ((ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG) → _)) :=
    (measurable_stepReference_glue (V := V) F hS W).prodMap measurable_id
  exact ((continuousOn_fluctJacobian H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk)
    ha₈).measurable_domRestrict_comp (Set.measurable_restrict_apply _ hκ)
    (mapsTo_stepReference_fluctChartDomain hfam) :)

omit ha₈ in
/-- **The factor `z(V^{ref}_W)` of the central bonds is Borel on `T₂`** (Core, `eq:step-constant`,
`def:step-weights`(iii)): the loops of the bonds of `𝖼(Ω_{n+1})` of a setting of the coordinates
lie strictly inside the ball (`IsCoordinateSetting.avgLoopsLtAt`), where `z` is Borel
(`measurable_centralFactor`).  The Core leaves this measurability implicit. -/
theorem measurable_centralFactor_stepReference_domRestrict :
    Measurable ((H.stepOuterDomain ℓ hLR Ω W.sites V F ε).domRestrict
      fun p ↦ centralFactor H.cubeTest.hG H.cubeTest.r C.L
        (H.stepReference ℓ hLR Ω W.sites V p.2 (GField.glue (ℓ.stepOutBonds Ω) p.1 F)).toConfig
        (ℓ.stepCoordinateSets hLR Ω).coarse) :=
  (measurable_centralFactor H.cubeTest.hG C.odd_L H.cubeTest.hr.lt_one.le _).domRestrict_comp
    ((measurable_stepReference_glue (V := V) F hS W).comp measurable_subtype_coe)
    fun p hp _ hc ↦ ((hfam p.1).isCoordinateSetting p.2 hp).avgLoopsLtAt H.cubeTest.hr C.odd_L
      (by have := C.three_le_cellNum_succ hk; omega) hc

end Measurability

end HistoryTests

end WilsonLoop

end CoreLean
