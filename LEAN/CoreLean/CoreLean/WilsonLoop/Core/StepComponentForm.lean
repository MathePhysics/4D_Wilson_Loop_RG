module

public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.Core.StepTermDensity
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdLeftComm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiFiberwise
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiRegroup

@[expose] public section

/-!
# The measure of the term after a step as a product over the components

The operation of the label after a step "is the image of a measure which is the Haar measure of the field `V_{n+1}` on the bonds of `T^{(n+1)}` with an end
in `Ω_{n+1}` times measures of the fields in the components of `Z_{n+1}`" (Core, the proof of `thm:step-density`). The fields of the new term are the
fields of the components of `Z_n`, the field `V^{out}_n`, the field `W` on `𝖼(Ω_{n+1})`, and the outer variable (`CoreTerm.stepTermField`). Each component
of `Z_n`, each bond of `V^{out}_n`, and each outer bond lies in one component of `Z_{n+1}` (`stepComp`), and the block field at a bond of a component which
carries no Haar measure reads the fields of this component only (`stepRest_congr`). So the reference measure is a product over the components
(`measurePreserving_stepSplit`), and with densities `w_X` of the components the new term has a component form (`stepComponentForm`).
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-! ### The component of a field -/

/-- The label after the step. -/
abbrev stepLabel : Label C (n + 1) := t.label.step (.ofCascade Ω R Λ) T.hLR

/-- The indices of the fields of the new term other than `W`: the components of `Z_n`, the bonds of `V^{out}_n`, and the outer bonds. -/
abbrev StepIdx : Type := t.label.largeComponents ⊕ (t.label.stepOutBonds Ω ⊕ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ)

open Classical in
/-- **The site of a field**: a site of the component, the first end of a bond of `V^{out}_n`, an end outside `Λ` of an outer bond. -/
def stepSite : StepIdx (t := t) Ω R Λ → Site C.size
  | .inl X => (C.pi n t.label.ord_le).centre (Label.nonempty_of_mem_largeComponents X.2).choose
  | .inr (.inl b) => (C.cells n hk.le).centre b.1.2
  | .inr (.inr u) =>
    if (C.cells n hk.le).centre (C.bondOfUnitBond n hk _ u).2 ∈ (C.r (n + 1) hk).unionSites Λ then
      (C.cells n hk.le).centre ((C.bondOfUnitBond n hk _ u).2 + unit _ (C.bondOfUnitBond n hk _ u).1)
    else (C.cells n hk.le).centre (C.bondOfUnitBond n hk _ u).2

/-- **The component of `Z_{n+1}` of a field.** -/
def stepComp (i : StepIdx (t := t) Ω R Λ) : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx := (stepLabel T Ω R Λ).compAt (stepSite Ω R Λ i)

variable {Ω R Λ}

/-- The site of a field lies in `Z_{n+1}`. -/
theorem stepSite_mem_Z (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (i : StepIdx (t := t) Ω R Λ) :
    stepSite Ω R Λ i ∈ (stepLabel T Ω R Λ).Z (n + 1) := by
  rcases i with X | b | u
  · refine Label.Z_subset_step_Z _ T.hLR (Label.unionSites_subset_Z_of_mem_largeComponents X.2 (mem_unionSites.2 ?_))
    rw [stepSite, cubeOf_centre]
    exact (Label.nonempty_of_mem_largeComponents X.2).choose_spec
  · exact Label.mem_step_Z_of_notMem_region _ T.hLR fun h => (t.label.mem_stepOutBonds.1 b.2).2 (C.mem_stepBonds.2 (Or.inl h))
  · rw [Label.mem_step_Z, hΛ]
    have hu : C.unitBond n hk (C.bondOfUnitBond n hk _ u) ∈ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ := by
      rw [Scales.unitBond_bondOfUnitBond]
      exact u.2
    have h1 := (Scales.mem_unitStarBondsOut.1 hu).2
    rw [Scales.mem_bondsWithin] at h1
    simp only [stepSite]
    split_ifs with h
    · exact fun h2 => h1 ⟨h, h2⟩
    · exact h

theorem stepComp_mem (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (i : StepIdx (t := t) Ω R Λ) :
    stepComp T Ω R Λ i ∈ (stepLabel T Ω R Λ).largeComponents :=
  Label.compAt_mem_largeComponents (stepSite_mem_Z T hΛ i)

/-- The component of `Z_{n+1}` of a component of `Z_n` is that of each of its sites. -/
theorem stepComp_inl {X : t.label.largeComponents} {x : Site C.size} (hx : x ∈ (C.pi n t.label.ord_le).unionSites X.1) :
    stepComp T Ω R Λ (.inl X) = (stepLabel T Ω R Λ).compAt x := by
  refine Label.compAt_eq_of_mem_component n.le_succ (Label.Z_subset_step_Z _ T.hLR) X.2 (mem_unionSites.2 ?_) hx
  rw [stepSite, cubeOf_centre]
  exact (Label.nonempty_of_mem_largeComponents X.2).choose_spec

/-! ### The block field off the Haar distributed bonds -/

/-- **The field `V^{out}_n` near a component reads the fields of this component**: at a bond of `T^{(n)}` with both ends in the component and outside
`Ω_{n+1}`. -/
theorem glue_rest_congr {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier} {X' : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    (hX' : X' ∈ (stepLabel T Ω R Λ).largeComponents) (hφ : ∀ X, stepComp T Ω R Λ (.inl X) = X' → φ X = φ' X)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X' → v b = v' b) {b : Fin 4 × Site (C.cellNum n)}
    (h1 : (C.cells n hk.le).centre b.2 ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X' \ (C.r (n + 1) hk).unionSites (Ω : Finset _))
    (h2 : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈
      (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X' \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) :
    GField.glue (t.label.stepOutBonds Ω) v (f.rest φ) b.1 b.2 = GField.glue (t.label.stepOutBonds Ω) v' (f.rest φ') b.1 b.2 := by
  by_cases hb : (b.1, b.2) ∈ t.label.stepOutBonds Ω
  · rw [GField.glue_of_mem hb, GField.glue_of_mem hb]
    exact hv ⟨_, hb⟩ (Label.compAt_eq_of_mem hX' (mem_sdiff.1 h1).1)
  · rw [GField.glue_of_notMem hb, GField.glue_of_notMem hb]
    have hs : (b.1, b.2) ∉ C.stepBonds hk (Ω : Finset _) := fun h => by
      rcases C.mem_stepBonds.1 h with h | h
      exacts [(mem_sdiff.1 h1).2 h, (mem_sdiff.1 h2).2 h]
    have hH : (b.1, b.2) ∉ t.label.haarBonds := fun h => hb (t.label.mem_stepOutBonds.2 ⟨h, hs⟩)
    -- an end of the bond lies in the region of large fields of the old label
    obtain ⟨z, hz, hzX, hzb⟩ : ∃ z ∈ t.label.Z n, z ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X' ∧
        ∀ Y : Finset (Site C.size), z ∈ Y → (b.1, b.2) ∈ C.bondsMeeting n t.label.ord_le Y := by
      by_cases hi : (b.1, b.2) ∈ t.label.innerBonds
      · have hrel : (b.1, b.2) ∈ t.label.relicBonds := by_contra fun h => hH (t.label.mem_haarBonds.2 ⟨hi, h⟩)
        obtain ⟨q, hq, hqn, hbq⟩ := t.label.mem_relicBonds.1 hrel
        have hZ : q.2 ⊆ t.label.Z n := fun x hx => mem_compl.2 fun h => disjoint_left.1 (t.label.relic_disjoint_Λ q hq) hx (hqn ▸ h)
        rcases Scales.mem_bondsMeeting.1 hbq with h | h
        · exact ⟨_, hZ h, (mem_sdiff.1 h1).1, fun Y hY => Scales.mem_bondsMeeting.2 (Or.inl hY)⟩
        · exact ⟨_, hZ h, (mem_sdiff.1 h2).1, fun Y hY => Scales.mem_bondsMeeting.2 (Or.inr hY)⟩
      · exact ⟨_, t.label.compl_Ω_subset_Z n (mem_compl.2 fun h => hi (Scales.mem_bondsMeeting.2 (Or.inl h))), (mem_sdiff.1 h1).1,
          fun Y hY => Scales.mem_bondsMeeting.2 (Or.inl hY)⟩
    have hX := Label.compAt_mem_largeComponents hz
    refine f.rest_congr ⟨_, hX⟩ φ φ' (hφ _ ?_) (b.1, b.2) (mem_sdiff.2 ⟨hzb _ (Label.mem_unionSites_compAt hz), hH⟩)
    exact (stepComp_inl T (X := ⟨_, hX⟩) (Label.mem_unionSites_compAt hz)).trans (Label.compAt_eq_of_mem hX' hzX)

/-- **The block field of the new term at a bond of a component which carries no Haar measure reads the fields of this component only.** -/
theorem stepRest_congr {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier}
    {X' : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    (hX' : X' ∈ (stepLabel T Ω R Λ).largeComponents) (hφ : ∀ X, stepComp T Ω R Λ (.inl X) = X' → φ X = φ' X)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X' → v b = v' b) {μ : Fin 4} {y : Site (C.cellNum (n + 1))}
    (hy : (μ, y) ∈ C.bondsMeeting (n + 1) hk ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X'))
    (hyΩ : (μ, y) ∉ (stepLabel T Ω R Λ).haarBonds) :
    stepAverage C.toScales c.historyTests.cubeTest.hr n hk (GField.glue (t.label.stepOutBonds Ω) v (f.rest φ)) μ y =
      stepAverage C.toScales c.historyTests.cubeTest.hr n hk (GField.glue (t.label.stepOutBonds Ω) v' (f.rest φ')) μ y := by
  set X₀ := (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X' with hX₀
  -- both ends lie outside the region `Ω_{n+1}`
  rw [Label.haarBonds_step, DomainSeq.coarse_stepCoordinateSets, Label.stepSeq_Ω_succ, Scales.mem_bondsMeeting, not_or] at hyΩ
  have hZ1 := Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR hyΩ.1
  have hZ2 := Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR hyΩ.2
  have hd : Blocks.dinf ((C.cells (n + 1) hk).centre y) ((C.cells (n + 1) hk).centre (y + unit _ μ)) ≤ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).side :=
    ((C.cells (n + 1) hk).dinf_centre_add_unit_le y μ).trans (Nat.le_of_dvd (C.pi (n + 1) hk).side_pos (C.cells_side_dvd_pi hk))
  have hc := Label.compAt_eq_of_dinf_le hZ1 hZ2 hd
  -- and in the component
  have hin : (C.cells (n + 1) hk).centre y ∈ X₀ ∧ (C.cells (n + 1) hk).centre (y + unit _ μ) ∈ X₀ := by
    rcases Scales.mem_bondsMeeting.1 hy with h | h
    · refine ⟨h, ?_⟩
      have h3 := Label.mem_unionSites_compAt hZ2
      rwa [hc, Label.compAt_eq_of_mem hX' h] at h3
    · refine ⟨?_, h⟩
      have h3 := Label.mem_unionSites_compAt hZ1
      rwa [← hc, Label.compAt_eq_of_mem hX' h] at h3
  have hU : (C.cells (n + 1) hk).IsUnion (X₀ \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) :=
    ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi hk)).sdiff ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk))
  refine stepAverage_apply_congr c.historyTests.cubeTest.hr hk hU le_rfl (mem_sdiff.2 ⟨hin.1, hyΩ.1⟩) (mem_sdiff.2 ⟨hin.2, hyΩ.2⟩) fun b hb => ?_
  have hb' := mem_bondsIn.1 hb
  exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (glue_rest_congr T hX' hφ hv (CubeGrid.mem_pointsIn.1 hb'.1) (CubeGrid.mem_pointsIn.1 hb'.2))

/-! ### The splitting of the fields -/

variable (c f Ω R Λ) in
/-- The type of a field of the new term. -/
def StepFieldType : StepIdx (t := t) Ω R Λ → Type
  | .inl X => f.Φ X
  | .inr (.inl _) => G.carrier
  | .inr (.inr _) => LieSpace c.historyTests.cubeTest.hG

instance (i : StepIdx (t := t) Ω R Λ) : MeasurableSpace (StepFieldType c f Ω R Λ i) :=
  match i with
  | .inl X => f.measurableSpace X
  | .inr (.inl _) => inferInstanceAs (MeasurableSpace G.carrier)
  | .inr (.inr _) => inferInstanceAs (MeasurableSpace (LieSpace c.historyTests.cubeTest.hG))

variable (c f Ω R Λ) in
/-- The measure of a field of the new term: the measure of a component of `Z_n`, the Haar measure, or the Lebesgue measure. -/
def stepFieldMeasure : ∀ i : StepIdx (t := t) Ω R Λ, Measure (StepFieldType c f Ω R Λ i)
  | .inl X => f.τ X
  | .inr (.inl _) => haar G
  | .inr (.inr _) => (volume : Measure (LieSpace c.historyTests.cubeTest.hG))

instance (i : StepIdx (t := t) Ω R Λ) : SigmaFinite (stepFieldMeasure c f Ω R Λ i) :=
  match i with
  | .inl X => f.sigmaFinite X
  | .inr (.inl _) => inferInstanceAs (SigmaFinite (haar G))
  | .inr (.inr _) => inferInstanceAs (SigmaFinite (volume : Measure (LieSpace c.historyTests.cubeTest.hG)))

variable (f) in
/-- **The fields of the new term in a component `X` of `Z_{n+1}`.** -/
abbrev StepCompField (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : Type :=
  ∀ i : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X}, StepFieldType c f Ω R Λ i

open Classical in
variable (f) in
/-- The reference measure of a component: the product of the measures of its fields. -/
def stepCompMeasure (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : Measure (StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) :=
  Measure.pi fun i => stepFieldMeasure c f Ω R Λ i

open Classical in
instance (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : SigmaFinite (stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun i : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X} => stepFieldMeasure c f Ω R Λ i))

variable (c f Ω R Λ) in
/-- The fields other than `W` as one family. -/
def stepIdxEquiv : (f.Fields × ((t.label.stepOutBonds Ω → G.carrier) ×
    ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG))) ≃ᵐ ∀ i, StepFieldType c f Ω R Λ i :=
  ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.sumPiEquivProdPi fun i => StepFieldType c f Ω R Λ (.inr i)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (StepFieldType c f Ω R Λ)).symm

theorem measurePreserving_stepIdxEquiv : MeasurePreserving (stepIdxEquiv c f Ω R Λ)
    (f.componentMeasure.prod ((Measure.pi fun _ : t.label.stepOutBonds Ω => haar G).prod
      (volume : Measure ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)))) (Measure.pi (stepFieldMeasure c f Ω R Λ)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm fun i => stepFieldMeasure c f Ω R Λ (.inr i)
  have h2 := measurePreserving_sumPiEquivProdPi_symm (stepFieldMeasure c f Ω R Λ)
  have h3 := (MeasurePreserving.id f.componentMeasure).prod h1
  exact h2.comp h3

/-- The bonds of `𝖼(Ω_{n+1})` as the Haar distributed bonds of the new label. -/
def stepHaarEquiv : ((t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ≃ᵐ ((stepLabel T Ω R Λ).haarBonds → G.carrier) :=
  MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (Equiv.subtypeEquivRight fun b => by rw [Label.haarBonds_step, Label.StepChoice.ofCascade_region])

theorem measurePreserving_stepHaarEquiv : MeasurePreserving (stepHaarEquiv T (Ω := Ω) (R := R) (Λ := Λ)) (Measure.pi fun _ => haar G)
    (Measure.pi fun _ => haar G) :=
  measurePreserving_piCongrLeft (fun _ => haar G) _

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)

variable (f) in
/-- **The splitting of the fields of the new term** into the field on the Haar distributed bonds and the fields of the components of `Z_{n+1}`. -/
def stepSplit : t.stepTermField c f T Ω R Λ ≃ᵐ ((stepLabel T Ω R Λ).haarBonds → G.carrier) ×
    ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X :=
  (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodLeftComm' _ _ _)).trans (MeasurableEquiv.prodLeftComm' _ _ _)).trans
    ((stepHaarEquiv T).prodCongr ((stepIdxEquiv c f Ω R Λ).trans (MeasurableEquiv.piFiberwise (stepComp_mem T hΛ) (StepFieldType c f Ω R Λ))))

open Classical in
/-- **The reference measure of the new term is the product of the Haar measure and of the measures of the components.** -/
theorem measurePreserving_stepSplit : MeasurePreserving (stepSplit f T hΛ) (t.stepTermMeasure c f T Ω R Λ)
    ((Measure.pi fun _ => haar G).prod (Measure.pi fun X : (stepLabel T Ω R Λ).largeComponents => stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ) X)) := by
  have h1 := (MeasurePreserving.id f.componentMeasure).prod (measurePreserving_prodLeftComm'
    (Measure.pi fun _ : t.label.stepOutBonds Ω => haar G) (Measure.pi fun _ : (t.label.stepCoordinateSets T.hLR Ω).coarse => haar G)
    (volume : Measure ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)))
  have h2 := measurePreserving_prodLeftComm' f.componentMeasure (Measure.pi fun _ : (t.label.stepCoordinateSets T.hLR Ω).coarse => haar G)
    ((Measure.pi fun _ : t.label.stepOutBonds Ω => haar G).prod
      (volume : Measure ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)))
  have h3 := (measurePreserving_piFiberwise (stepComp_mem T hΛ) (stepFieldMeasure c f Ω R Λ)).comp (measurePreserving_stepIdxEquiv (c := c) (f := f))
  exact ((measurePreserving_stepHaarEquiv T).prod h3).comp (h2.comp h1)

/-! ### The component form -/

/-- **A family of densities of the components of `Z_{n+1}`** for the new term (Core, the proof of `thm:step-density`, "the measures `τ_X`"). -/
structure StepWeights where
  /-- The density of a component. -/
  weight : ∀ X, GField G (C.cellNum (n + 1)) → StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X → ℝ≥0
  measurable_weight : ∀ X, Measurable fun p : GField G (C.cellNum (n + 1)) × StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X => weight X p.1 p.2
  weight_bounded : ∀ X φ, ∃ B : ℝ≥0, ∀ V, weight X V φ ≤ B
  weight_congr : ∀ X (V V' : GField G (C.cellNum (n + 1))) φ,
    (∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2) → weight X V φ = weight X V' φ

variable {T}

/-- The density of the new term with respect to its reference measure. -/
def StepWeights.total (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (y : t.stepTermField c f T Ω R Λ) : ℝ≥0 :=
  ∏ X : (stepLabel T Ω R Λ).largeComponents, w.weight X (t.stepTermToBlock c f T Ω R Λ y) ((stepSplit f T hΛ y).2 X)

theorem StepWeights.measurable_total (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) : Measurable (w.total hΛ) :=
  Finset.measurable_prod _ fun X _ => (w.measurable_weight X).comp
    (f := fun y : t.stepTermField c f T Ω R Λ => (t.stepTermToBlock c f T Ω R Λ y, (stepSplit f T hΛ y).2 X))
    ((t.measurable_stepTermToBlock c f T Ω R Λ).prodMk ((measurable_pi_apply X).comp (measurable_snd.comp (stepSplit f T hΛ).measurable)))

/-- **The labelled term after the step** with the densities `w` of the components and an integrand. -/
def stepDensityTerm (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F) :
    DensityTerm C G (n + 1) where
  Field := t.stepTermField c f T Ω R Λ
  measure := (t.stepTermMeasure c f T Ω R Λ).withDensity fun y => (w.total hΛ y : ℝ≥0∞)
  toBlock := t.stepTermToBlock c f T Ω R Λ
  measurable_toBlock := t.measurable_stepTermToBlock c f T Ω R Λ
  integrand := F
  measurable_integrand := hF
  label := stepLabel T Ω R Λ

/-- The fields of the components of `Z_n` in the fields of the components of `Z_{n+1}`. -/
def stepPhi (ψ : ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) : f.Fields :=
  fun X => ψ ⟨_, stepComp_mem T hΛ (.inl X)⟩ ⟨.inl X, rfl⟩

/-- The field `V^{out}_n` in the fields of the components of `Z_{n+1}`. -/
def stepV (ψ : ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X) : t.label.stepOutBonds Ω → G.carrier :=
  fun b => ψ ⟨_, stepComp_mem T hΛ (.inr (.inl b))⟩ ⟨.inr (.inl b), rfl⟩

/-- A field of a component of two families which agree on the component. -/
theorem stepCompField_congr {ψ ψ' : ∀ X : (stepLabel T Ω R Λ).largeComponents, StepCompField f T (Ω := Ω) (R := R) (Λ := Λ) X} :
    ∀ (i : StepIdx (t := t) Ω R Λ) (X : (stepLabel T Ω R Λ).largeComponents), stepComp T Ω R Λ i = X → ψ X = ψ' X →
      ψ ⟨_, stepComp_mem T hΛ i⟩ ⟨i, rfl⟩ = ψ' ⟨_, stepComp_mem T hΛ i⟩ ⟨i, rfl⟩
  | i, ⟨_, _⟩, rfl, h => congrFun h ⟨i, rfl⟩

/-- **The block field of the new term in the split fields.** -/
theorem stepTermToBlock_eq (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermToBlock c f T Ω R Λ y = GField.glue (stepLabel T Ω R Λ).haarBonds (stepSplit f T hΛ y).1
      (stepAverage C.toScales c.historyTests.cubeTest.hr n hk
        (GField.glue (t.label.stepOutBonds Ω) (stepV hΛ (stepSplit f T hΛ y).2) (f.rest (stepPhi hΛ (stepSplit f T hΛ y).2)))) := by
  funext μ x
  have hB : (stepLabel T Ω R Λ).haarBonds = (t.label.stepCoordinateSets T.hLR Ω).coarse := Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR
  by_cases h : (μ, x) ∈ (stepLabel T Ω R Λ).haarBonds
  · rw [GField.glue_of_mem h, stepTermToBlock, stepNewField, GField.glue_of_mem (hB ▸ h)]
    exact (Equiv.piCongrLeft_apply_apply (fun _ => G.carrier) (Equiv.subtypeEquivRight fun b => by
      rw [Label.haarBonds_step, Label.StepChoice.ofCascade_region]) (stepTermW y) ⟨(μ, x), hB ▸ h⟩).symm
  · rw [GField.glue_of_notMem h, stepTermToBlock, stepNewField, GField.glue_of_notMem fun h1 => h (hB ▸ h1)]
    rfl

/-- **The component form of the term after the step** (Core, `def:density`(iv), the proof of `thm:step-density`): the Haar measure of `V_{n+1}` on the
bonds with an end in `Ω_{n+1}` and the measures of the components of `Z_{n+1}` with the densities `w`. -/
def stepComponentForm (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F) :
    (stepDensityTerm hΛ w F hF).ComponentForm where
  Φ := StepCompField f T (Ω := Ω) (R := R) (Λ := Λ)
  τ := stepCompMeasure f T (Ω := Ω) (R := R) (Λ := Λ)
  weight := w.weight
  measurable_weight := w.measurable_weight
  weight_bounded := w.weight_bounded
  weight_congr := w.weight_congr
  rest ψ := stepAverage C.toScales c.historyTests.cubeTest.hr n hk (GField.glue (t.label.stepOutBonds Ω) (stepV hΛ ψ) (f.rest (stepPhi hΛ ψ)))
  measurable_rest := by
    have h1 : Measurable (stepPhi (f := f) (T := T) hΛ) := Measurable.of_eval fun X =>
      (measurable_pi_apply (⟨.inl X, rfl⟩ : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = stepComp T Ω R Λ (.inl X)})).comp (measurable_pi_apply _)
    have h2 : Measurable (stepV (f := f) (T := T) hΛ) := Measurable.of_eval fun b =>
      (measurable_pi_apply (⟨.inr (.inl b), rfl⟩ : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = stepComp T Ω R Λ (.inr (.inl b))})).comp
        (measurable_pi_apply _)
    exact (measurable_stepAverage _ _ _ _).comp ((GField.measurable_glue _).comp (h2.prodMk (f.measurable_rest.comp h1)))
  split := stepSplit f T hΛ
  measurePreserving_split := by
    have h := (measurePreserving_stepSplit (f := f) T hΛ).withDensity_comp (g := fun p =>
      ((∏ X : (stepLabel T Ω R Λ).largeComponents, w.weight X (GField.glue (stepLabel T Ω R Λ).haarBonds p.1
        (stepAverage C.toScales c.historyTests.cubeTest.hr n hk
          (GField.glue (t.label.stepOutBonds Ω) (stepV hΛ p.2) (f.rest (stepPhi hΛ p.2))))) (p.2 X) : ℝ≥0) : ℝ≥0∞))
    have e : (fun y => (w.total hΛ y : ℝ≥0∞)) = fun y => ((∏ X : (stepLabel T Ω R Λ).largeComponents,
        w.weight X (GField.glue (stepLabel T Ω R Λ).haarBonds (stepSplit f T hΛ y).1 (stepAverage C.toScales c.historyTests.cubeTest.hr n hk
          (GField.glue (t.label.stepOutBonds Ω) (stepV hΛ (stepSplit f T hΛ y).2) (f.rest (stepPhi hΛ (stepSplit f T hΛ y).2)))))
            ((stepSplit f T hΛ y).2 X) : ℝ≥0) : ℝ≥0∞) := funext fun y => by
      rw [StepWeights.total, stepTermToBlock_eq hΛ y]
    refine ⟨h.measurable, Eq.trans ?_ h.map_eq⟩
    exact congrArg (fun g => Measure.map (stepSplit f T hΛ) ((t.stepTermMeasure c f T Ω R Λ).withDensity g)) e
  toBlock_eq y := stepTermToBlock_eq hΛ y
  rest_congr X' ψ ψ' h b hb := by
    obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb
    exact stepRest_congr T X'.2 (fun X hX => stepCompField_congr hΛ (.inl X) X' hX h) (fun b hX => stepCompField_congr hΛ (.inr (.inl b)) X' hX h) hb1 hb2

end CoreTerm

end WilsonLoop

end CoreLean

end
