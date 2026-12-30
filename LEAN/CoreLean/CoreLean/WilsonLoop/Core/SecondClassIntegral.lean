module

public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.Core.ComponentMassBound
public import CoreLean.WilsonLoop.Core.ROperationNewTerm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# The mass of a component of the second class

Core (`BALABAN_CORE.tex`), the proof of `lem:second-class-factor`, step (5): "at fixed `v` and `r` the measure `τ⁰_X` consists of Haar measure `dw` outside the box, the slice measure, and `Π♭_X dμ^r_X`". After an operation the fields of a component `X` of
the second class are its old fields and the field `V_n` on its box and on the old Haar distributed bonds near it. The change of variables of the stages (`ComponentIntegral.IsChangeOfVariables`, `lem:stage-coordinates`(iii)) carries the old fields to the
field `W = V_n` on the bonds of `X` off the box and the coordinates `β` of the integral `𝐓'_n(X)`. So the least constant of a density which a function `B` of the old fields bounds is at most the supremum over `W` of the integral of `B` over `β`.

* `ROperationData.newNearFields`: the old fields near `X` which the new fields of `X` contain, and their law.
* `ROperationData.leastMass_rNewForm_le`: the bound of the least constant.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

section Fields

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {ρ : t.label.RChoice} {X : Finset (C.pi n t.label.ord_le).Idx}

omit [NeZero N] [CompactSpace G.carrier] in
/-- An old Haar distributed bond near a treated component has a new field of the component. -/
theorem mem_fieldBonds_of_mem_nearHaarBonds (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ t.label.nearHaarBonds P X) : b ∈ ρ.fieldBonds P X :=
  Label.RChoice.mem_fieldBonds.2 ⟨hX, Label.offBoxBonds_subset_regionBonds (Label.mem_nearHaarBonds.1 hb).1, fun h ↦ (Label.mem_slabBonds.1 h).2 (Label.mem_nearHaarBonds.1 hb).2⟩

/-- **The old fields near a treated component**, as a part of the new fields of the component: `V_n` on the old Haar distributed bonds near it, and its old fields. -/
def newNearFields (hX : X ∈ ρ.treated) (ψ : f.RField P ρ X) : f.NearFields P X :=
  (fun b ↦ ψ.2 ⟨b, mem_fieldBonds_of_mem_nearHaarBonds hX b.2⟩, ψ.1)

omit [NeZero N] in
/-- **The law of these fields** is the product of the Haar measure and `τ_X`: the Dirac masses of the reference measure are on bonds of the box. -/
theorem measurePreserving_newNearFields (hX : X ∈ ρ.treated) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) :
    MeasurePreserving (newNearFields (f := f) (P := P) hX) (f.refMeasure P ρ r X) ((Measure.pi fun _ ↦ haar G).prod (f.τ X)) := by
  have hinj : Function.Injective fun b : t.label.nearHaarBonds P X ↦ (⟨b, mem_fieldBonds_of_mem_nearHaarBonds hX b.2⟩ : ρ.fieldBonds P X) := fun b b' h ↦ Subtype.ext (congrArg (fun z : ρ.fieldBonds P X ↦ z.1) h)
  have hT : ∀ b : t.label.nearHaarBonds P X, (⟨b, mem_fieldBonds_of_mem_nearHaarBonds hX b.2⟩ : ρ.fieldBonds P X) ∉ {b : ρ.fieldBonds P X | b.1 ∈ t.label.boxGaugeTreeAt P X (r X)} := fun b hb ↦
    (Label.mem_offBoxBonds.1 (Label.mem_nearHaarBonds.1 b.2).1).2 (Scales.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb)
  obtain ⟨ν, hν⟩ : ∃ ν : ρ.fieldBonds P X → Measure G.carrier, ν = fun b ↦ if b.1 ∈ t.label.boxGaugeTreeAt P X (r X) then Measure.dirac 1 else haar G := ⟨_, rfl⟩
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    rw [hν]
    dsimp only
    split_ifs <;> infer_instance
  have h1 := measurePreserving_pi_comp ν hinj
  have h2 : Measure.piDiracOn {b : ρ.fieldBonds P X | b.1 ∈ t.label.boxGaugeTreeAt P X (r X)} 1 (haar G) = Measure.pi ν :=
    Measure.piDiracOn_eq_pi_of _ _ _ (fun b hb ↦ by rw [hν]; exact ite_eq_left hb) fun b hb ↦ by rw [hν]; exact ite_eq_right hb
  rw [← h2, show (fun b : t.label.nearHaarBonds P X ↦ ν ⟨b, mem_fieldBonds_of_mem_nearHaarBonds hX b.2⟩) = fun _ ↦ haar G from funext fun b ↦ by rw [hν]; exact ite_eq_right (hT b)] at h1
  exact Measure.measurePreserving_swap.comp ((MeasurePreserving.id (f.τ X)).prod h1)

end Fields

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {c : DensityConstants C G} {ρ : t.label.RChoice} {w : f.RWeights P ρ}
  {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C (RPending f P ρ)} {Q : Set (f.RSpace P hL ρ)} {hQ : MeasurableSet Q}

/-- The bonds of the exceptional case in a component of the second class have no end in its box. -/
theorem freeBonds_rNewTerm_subset {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.treated) (hX1 : X ∉ ρ.first) : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).freeBonds P X ⊆ t.label.offBoxBonds P X := fun b hb ↦ by
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hb
  have h3 : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).formation.relicBox (fun _ ↦ P) X = t.label.treatedBox P.toOperationParams X := t.formation.relicBox_operation (fun _ ↦ P) ρ (C.lt_L_mul_R_of_le_L hL n) hX hX1
  rw [h3] at h2
  exact Label.mem_offBoxBonds.2 ⟨(Label.mem_componentBonds.1 (mem_inter.1 h1).1).1, h2⟩

/-- **The least constant of a component of the second class** (Core, the proof of `lem:second-class-factor`, step (5)): let the integral `K` over the old fields of `X` be a change of variables on `A` which gives fields over `V_n`, and let the density `d` be
at most `B` at the old fields in `A`, and vanish off `A`. If the integral of `B` over the coordinates is at most `M` for every field `W` on the bonds of `X` off its box, then the least constant of `d` is at most `M`. -/
theorem leastMass_rNewForm_le (X : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.largeComponents) (hX : X.1 ∈ ρ.treated) (hX1 : X.1 ∉ ρ.first) {K : f.ComponentIntegral P ⟨X.1, ρ.treated_subset hX⟩} {A : Set (f.NearFields P X.1)}
    (hK : K.IsChangeOfVariables A) (hover : K.IsOverSlab) {B : f.NearFields P X.1 → ℝ≥0∞} (hB : Measurable B) {d : f.RSpace P hL ρ → f.RField P ρ X.1 → ℝ≥0∞} (hd : ∀ x ψ, d x ψ ≤ A.indicator B (newNearFields hX ψ)) {M : ℝ≥0∞}
    (hM : ∀ W, ∫⁻ β, K.dens (W, β) * B (K.oldFields (W, β)) ∂K.ν ≤ M) :
    leastMass (D.rNewForm hL r c w F hF 𝒜 Q hQ) P X d ≤ M := by
  have hXl := ρ.treated_subset hX
  have hsub := freeBonds_rNewTerm_subset (D := D) (hL := hL) (r := r) (c := c) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (hQ := hQ) hX hX1
  -- the field on the free bonds, as a function of the old fields near the component
  obtain ⟨g, hg⟩ : ∃ g : f.NearFields P X.1 → (D.rNewTerm hL r c w F hF 𝒜 Q hQ).freeBonds P X.1 → G.carrier,
      g = fun p b ↦ if h : b.1 ∈ t.label.nearHaarBonds P X.1 then p.1 ⟨b.1, h⟩ else f.rest (Function.update D.base ⟨X.1, hXl⟩ p.2) b.1.1 b.1.2 := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    refine measurable_pi_iff.2 fun b ↦ ?_
    by_cases h : b.1 ∈ t.label.nearHaarBonds P X.1
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply b.1.2).comp ((measurable_pi_apply b.1.1).comp (f.measurable_rest.comp ((measurable_update D.base).comp measurable_snd)))
  have hslab : ∀ b ∈ (D.rNewTerm hL r c w F hF 𝒜 Q hQ).freeBonds P X.1, b ∉ t.label.nearHaarBonds P X.1 → b ∈ t.label.slabBonds P X.1 := fun b hb hn ↦
    Label.mem_slabBonds.2 ⟨hsub hb, fun h ↦ hn (Label.mem_nearHaarBonds.2 ⟨hsub hb, h⟩)⟩
  have hfree : ∀ (x : f.RSpace P hL ρ) (ψ : f.RField P ρ X.1), freeField (D.rNewForm hL r c w F hF 𝒜 Q hQ) P X x ψ = g (newNearFields hX ψ) := fun x ψ ↦ by
    funext b
    obtain ⟨y, hy⟩ : ∃ y : f.RSpace P hL ρ, y = (x.1, Function.update x.2 X ψ) := ⟨_, rfl⟩
    have hyX : y.2 X = ψ := by rw [hy]; exact Function.update_self ..
    have hreg : b.1 ∈ t.label.regionBonds X.1 := Label.offBoxBonds_subset_regionBonds (hsub b.2)
    have h1 : freeField (D.rNewForm hL r c w F hF 𝒜 Q hQ) P X x ψ b = D.rRest hL y.2 b.1.1 b.1.2 := by
      rw [hy]
      exact GField.glue_of_notMem (Label.notMem_haarBonds_rLabel (mem_sdiff.2 ⟨hX, hX1⟩) hreg)
    rw [h1, hg]
    by_cases h : b.1 ∈ t.label.nearHaarBonds P X.1
    · simp only [h, ↓reduceDIte]
      rw [rRest_of_mem y.2 X (mem_fieldBonds_of_mem_nearHaarBonds hX h), hyX]
      rfl
    · simp only [h, ↓reduceDIte]
      have hs := hslab b.1 b.2 h
      rw [rRest_of_notMem_fieldBonds y.2 X hreg fun h' ↦ (Label.RChoice.mem_fieldBonds.1 h').2.2 hs]
      refine f.rest_congr ⟨X.1, hXl⟩ _ _ ?_ b.1 (Label.mem_componentBonds.2 ⟨hreg, (Label.mem_slabBonds.1 hs).2⟩)
      rw [Function.update_self]
      exact (RFields.joinAt_of_notMem _ _ hXl hX1).trans (congrArg (fun z : f.RField P ρ X.1 ↦ z.1) hyX)
  have hgK : ∀ p, K.dens p ≠ 0 → g (K.oldFields p) = fun b ↦ p.1 ⟨b.1, hsub b.2⟩ := fun p hp ↦ by
    funext b
    rw [hg]
    by_cases h : b.1 ∈ t.label.nearHaarBonds P X.1
    · simp only [h, ↓reduceDIte]
      rfl
    · simp only [h, ↓reduceDIte]
      exact hover p hp _ (Function.update_self ..) b.1 (hslab b.1 b.2 h)
  have hNm : Measurable (newNearFields (f := f) (P := P) hX) := (measurePreserving_newNearFields hX r).measurable
  refine sInf_le ⟨fun _ ψ ↦ A.indicator B (newNearFields hX ψ), ((hB.indicator hK.measurableSet).comp hNm).comp measurable_snd, hd, fun x q hq ↦ ?_⟩
  have hqB : Measurable fun p ↦ q (g p) * B p := (hq.comp hgm).mul hB
  have hdm : Measurable fun p ↦ (K.dens p : ℝ≥0∞) := K.measurable_dens.coe_nnreal_ennreal
  have hrest := measurePreserving_pi_comp (fun _ : t.label.offBoxBonds P X.1 ↦ haar G) (e := fun b : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).freeBonds P X.1 ↦ (⟨b.1, hsub b.2⟩ : t.label.offBoxBonds P X.1))
    fun b b' h ↦ Subtype.ext (congrArg (fun z : t.label.offBoxBonds P X.1 ↦ z.1) h)
  calc ∫⁻ ψ, q (freeField (D.rNewForm hL r c w F hF 𝒜 Q hQ) P X x ψ) * A.indicator B (newNearFields hX ψ) ∂f.refMeasure P ρ r X.1
      = ∫⁻ ψ, A.indicator (fun p ↦ q (g p) * B p) (newNearFields hX ψ) ∂f.refMeasure P ρ r X.1 := lintegral_congr fun ψ ↦ by
        rw [hfree x ψ]
        by_cases h : newNearFields hX ψ ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    _ = ∫⁻ p in A, q (g p) * B p ∂((Measure.pi fun _ ↦ haar G).prod (f.τ X.1)) := by
        rw [(measurePreserving_newNearFields hX r).lintegral_comp (hqB.indicator hK.measurableSet), lintegral_indicator hK.measurableSet]
    _ = ∫⁻ p, K.dens p * (q (g (K.oldFields p)) * B (K.oldFields p)) ∂((Measure.pi fun _ ↦ haar G).prod K.ν) := by
        rw [← hK.map_oldFields, lintegral_map hqB K.measurable_oldFields]
        exact lintegral_withDensity_eq_lintegral_mul _ hdm (hqB.comp K.measurable_oldFields)
    _ = ∫⁻ p, q (fun b ↦ p.1 ⟨b.1, hsub b.2⟩) * (K.dens p * B (K.oldFields p)) ∂((Measure.pi fun _ ↦ haar G).prod K.ν) := lintegral_congr fun p ↦ by
        by_cases h : K.dens p = 0
        · rw [h, ENNReal.coe_zero, zero_mul, zero_mul, mul_zero]
        · rw [hgK p h, mul_left_comm]
    _ = ∫⁻ W, q (fun b ↦ W ⟨b.1, hsub b.2⟩) * ∫⁻ β, K.dens (W, β) * B (K.oldFields (W, β)) ∂K.ν ∂Measure.pi fun _ ↦ haar G := by
        have h2 : Measurable fun p ↦ (K.dens p : ℝ≥0∞) * B (K.oldFields p) := hdm.mul (hB.comp K.measurable_oldFields)
        refine (lintegral_prod _ (((hq.comp hrest.measurable).comp measurable_fst).mul h2).aemeasurable).trans ?_
        exact lintegral_congr fun W ↦ lintegral_const_mul (q fun b ↦ W ⟨b.1, hsub b.2⟩) (f := fun β ↦ (K.dens (W, β) : ℝ≥0∞) * B (K.oldFields (W, β))) (h2.comp measurable_prodMk_left)
    _ ≤ ∫⁻ W, q (fun b ↦ W ⟨b.1, hsub b.2⟩) * M ∂Measure.pi fun _ ↦ haar G := lintegral_mono fun W ↦ mul_le_mul' le_rfl (hM W)
    _ = M * ∫⁻ v, q v ∂Measure.pi fun _ ↦ haar G := by
        refine (lintegral_mul_const _ (hq.comp hrest.measurable)).trans ((mul_comm _ _).trans ?_)
        exact congrArg (M * ·) (hrest.lintegral_comp hq)

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
