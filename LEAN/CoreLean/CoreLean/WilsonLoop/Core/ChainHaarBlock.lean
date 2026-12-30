module

public import CoreLean.WilsonLoop.Core.ChainOuterWeight
public import CoreLean.WilsonLoop.Core.LocalHaarBlocks

/-!
# The Haar distributed data of an old component along the steps

Core (`BALABAN_CORE.tex`), `lem:stage-coordinates`(iii), `def:component-measure`, and the proof of `lem:second-class-factor`, steps (4), (5): let `X` be a small and old component of a term which is formed from a term of the order `h` by steps and by
operations none of which acts on it. The data `V_j`, `h ≤ j < n`, on the Haar distributed bonds of `X` are independent variables of the measure `τ_X`. The other variables of `X` determine the outer variables `A'_j` of the steps in `X` and the fields
of the order `h` in `Z_h ∩ X`.

* `CoreTerm.stepNewHaarBlock`: the block of a component of the new term of a step from blocks of the old components in it, and `CoreTerm.isLocalOn_stepNewHaarBlock`: its local form, where the component contains one old component.
* `DensityTerm.ComponentForm.ROperationData.rNewHaarBlock`, `isLocalOn_rNewHaarBlock`: the same for an untreated component of the new term of an operation.
* `StepFrame.UntreatedChain.exists_haarBlock`: the block along the steps.
* `StepFrame.UntreatedChain.split_fst_eq`: the field of the order `h` at the bonds in `X`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### One step -/

namespace CoreTerm

variable {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {X : (stepLabel T Ω R Λ).largeComponents}

/-- The Haar distributed variables of a field of the component `X` of the new term: those of the block of an old component, one for the value of `V^{out}_n` at a bond, and none for a value of the outer variable. -/
def stepIdxHaar (κ : OldIn T Ω R Λ X.1 → Type) : {i : StepIdx (t := t) Ω R Λ // stepComp T Ω R Λ i = X.1} → Type
  | ⟨.inl Z, h⟩ => κ ⟨Z, h⟩
  | ⟨.inr (.inl _), _⟩ => PUnit
  | ⟨.inr (.inr _), _⟩ => PEmpty

instance (κ : OldIn T Ω R Λ X.1 → Type) [∀ Z, Fintype (κ Z)] : ∀ i, Fintype (stepIdxHaar κ i)
  | ⟨.inl Z, h⟩ => inferInstanceAs (Fintype (κ ⟨Z, h⟩))
  | ⟨.inr (.inl _), _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨.inr (.inr _), _⟩ => inferInstanceAs (Fintype PEmpty)

/-- The bonds of the Haar distributed variables of a field of the component `X`. -/
def stepIdxHaarBond {κ : OldIn T Ω R Λ X.1 → Type} (bond : ∀ Z, κ Z → C.toScales.Bond) : ∀ i, stepIdxHaar κ i → C.toScales.Bond
  | ⟨.inl Z, h⟩, k => bond ⟨Z, h⟩ k
  | ⟨.inr (.inl b), _⟩, _ => ⟨n, b.1⟩
  | ⟨.inr (.inr _), _⟩, k => k.elim

/-- The product factor of the measure of a field of the component `X` for the Haar measure. -/
def stepIdxHaarFactor {κ : OldIn T Ω R Λ X.1 → Type} [∀ Z, Fintype (κ Z)] {bond : ∀ Z, κ Z → C.toScales.Bond} (b : ∀ Z : OldIn T Ω R Λ X.1, f.HaarBlock Z.1 (κ Z) (bond Z)) :
    ∀ i, (stepFieldMeasure c f Ω R Λ i.1).PiFactor.{0} (haar G) (stepIdxHaar κ i)
  | ⟨.inl Z, h⟩ => (b ⟨Z, h⟩).factor
  | ⟨.inr (.inl _), _⟩ => .unit (haar G)
  | ⟨.inr (.inr _), _⟩ => .empty (κ := PEmpty) _ (haar G)

variable (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F}
  {𝒜 : TermAction N C t.Pending} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} {κ : OldIn T Ω R Λ X.1 → Type} [∀ Z, Fintype (κ Z)] {bond : ∀ Z, κ Z → C.toScales.Bond}

/-- **The Haar distributed data of a component of the new term of a step** (Core, `lem:stage-coordinates`(iii), the proof of `lem:step-term`): from blocks of the old components in `X` on bonds of the scales below `n`, the block of `X` on the bonds of these
blocks and on the bonds of `V^{out}_n` in `X`. -/
def stepNewHaarBlock (b : ∀ Z : OldIn T Ω R Λ X.1, f.HaarBlock Z.1 (κ Z) (bond Z)) (hb : ∀ Z k, (bond Z k).1 < n) :
    (stepNewForm hΛ (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (S := S) (hS := hS)).HaarBlock X (Σ i, stepIdxHaar κ i) fun k ↦ stepIdxHaarBond bond k.1 k.2 where
  factor := .pi fun i ↦ stepIdxHaarFactor b i
  data_eq y := by
    rintro ⟨⟨Z | d | u, hi⟩, k⟩
    · exact (stepTermData_toBond_of_lt (T := T) (Λ := Λ) y (hb ⟨Z, hi⟩ k)).trans ((b ⟨Z, hi⟩).fibreData_toBond _ k)
    · exact stepTermData_toBond_stepOutBond (T := T) (Λ := Λ) y d
    · exact k.elim

/-- **The block of a component which contains one old component is in local form on the layers** (Core, `lem:stage-coordinates`), if the block of the old component is, for a form whose state is local. A bond of a layer `j ≤ n` which meets `X` meets an old
component in `X`, or it is a bond of `V^{out}_n`. -/
theorem isLocalOn_stepNewHaarBlock (hf : f.StateLocal) (b : ∀ Z : OldIn T Ω R Λ X.1, f.HaarBlock Z.1 (κ Z) (bond Z)) (hb : ∀ Z k, (bond Z k).1 < n)
    (hl : ∀ Z : OldIn T Ω R Λ X.1, (b Z).IsLocalOn (t.label.componentLayerBonds Z.1.1)) (huniq : ∀ Z Z' : OldIn T Ω R Λ X.1, Z = Z') :
    (stepNewHaarBlock hΛ (w := w) (hF := hF) (𝒜 := 𝒜) (hS := hS) b hb).IsLocalOn ((stepLabel T Ω R Λ).componentLayerBonds X.1) := by
  intro (x : t.stepTermField c f T Ω R Λ) (y : t.stepTermField c f T Ω R Λ) h₁ h₂ h₃
  rintro ⟨j, d⟩ ⟨⟨hjn, hlay, hmeet⟩, hd⟩
  have hφ : ∀ Z' : t.label.largeComponents, stepComp T Ω R Λ (.inl Z') ≠ X.1 → stepTermFibre x Z' = stepTermFibre y Z' := fun Z' hZ' ↦
    congrFun (h₂ ⟨_, stepComp_mem T hΛ (.inl Z')⟩ fun h ↦ hZ' (congrArg Subtype.val h)) ⟨.inl Z', rfl⟩
  have hrest : ∀ Z : OldIn T Ω R Λ X.1, ((b Z).factor.equiv (stepTermFibre x Z.1)).2 = ((b Z).factor.equiv (stepTermFibre y Z.1)).2 := fun Z ↦ congrFun h₃ ⟨.inl Z.1, Z.2⟩
  -- the data of the fibres on the layers of an old component in `X`, off the bonds of its block
  have key : ∀ Z : OldIn T Ω R Λ X.1, ∀ e ∈ t.label.componentLayerBonds Z.1.1, (∀ k, bond Z k ≠ e) → (f.fibreData (stepTermFibre x)).toBond e = (f.fibreData (stepTermFibre y)).toBond e := fun Z e he hne ↦ by
    refine hl Z _ _ (by simp only [split_fibrePoint]) (fun Z' hZ' ↦ ?_) ?_ ⟨he, fun ⟨k, hk'⟩ ↦ hne k hk'⟩
    · simp only [split_fibrePoint]
      exact hφ Z' fun h ↦ hZ' (congrArg Subtype.val (huniq ⟨Z', h⟩ Z))
    · simp only [split_fibrePoint]
      exact hrest Z
  have hdk : ∀ (Z : OldIn T Ω R Λ X.1) (k : κ Z), bond Z k ≠ ⟨j, d⟩ := fun Z k hk' ↦ hd ⟨⟨⟨.inl Z.1, Z.2⟩, k⟩, hk'⟩
  -- an old component which a bond of `X` meets lies in `X`
  have hold : ∀ Y : t.label.largeComponents, d ∈ C.bondsMeeting j (hjn.trans hk) ((C.pi n t.label.ord_le).unionSites Y.1) → stepComp T Ω R Λ (.inl Y) = X.1 := fun Y hY ↦ by
    refine Label.eq_of_mem_bondsMeeting_largeComponents hjn (stepComp_mem T hΛ (.inl Y)) X.2 (Scales.bondsMeeting_mono (fun z hz ↦ ?_) hY) hmeet
    rw [stepComp_inl T hz]
    exact Label.mem_unionSites_compAt (Label.Z_subset_step_Z _ T.hLR (Label.unionSites_subset_Z_of_mem_largeComponents Y.2 hz))
  dsimp only at hjn hlay hmeet
  change (t.stepTermData c f T Ω R Λ x).toBond ⟨j, d⟩ = (t.stepTermData c f T Ω R Λ y).toBond ⟨j, d⟩
  rcases Nat.lt_or_ge j n with hj | hj
  · -- the layers below `n`
    rw [stepTermData_toBond_of_lt x hj, stepTermData_toBond_of_lt y hj]
    rw [Label.layerBonds_step_of_lt _ _ _ _ hj] at hlay
    have h1 := hlay
    rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff, Scales.mem_bondsMeeting (Ω := t.label.toDomainSeq.Ω (j + 1)), not_or] at h1
    have hz : (C.cells j (hj.le.trans t.label.ord_le)).centre d.2 ∈ t.label.Z n := t.label.Z_mono hj (t.label.compl_Ω_subset_Z (j + 1) (mem_compl.2 h1.2.1))
    obtain ⟨Y, hY⟩ : ∃ Y : t.label.largeComponents, Y.1 = t.label.compAt ((C.cells j (hj.le.trans t.label.ord_le)).centre d.2) := ⟨⟨_, Label.compAt_mem_largeComponents hz⟩, rfl⟩
    have hdY : d ∈ C.bondsMeeting j (hj.le.trans t.label.ord_le) ((C.pi n t.label.ord_le).unionSites Y.1) := Scales.mem_bondsMeeting.2 (.inl (hY ▸ Label.mem_unionSites_compAt hz))
    exact key ⟨Y, hold Y hdY⟩ _ ((Label.mk_mem_componentLayerBonds hj.le).2 ⟨hlay, hdY⟩) (hdk ⟨Y, hold Y hdY⟩)
  rcases hjn.lt_or_eq with hj' | rfl
  · -- the layer `n`
    obtain rfl : n = j := by omega
    simp only [Data.toBond_apply, stepTermData, stepNewData, Data.withStep_self]
    rw [Label.layerBonds_step_self, mem_sdiff] at hlay
    by_cases hdo : d ∈ t.label.stepOutBonds Ω
    · have hsite := stepSite_mem_Z T hΛ (.inr (.inl ⟨d, hdo⟩))
      have hcomp : stepComp T Ω R Λ (.inr (.inl ⟨d, hdo⟩)) = X.1 :=
        Label.eq_of_mem_bondsMeeting_largeComponents n.le_succ (stepComp_mem T hΛ _) X.2 (Scales.mem_bondsMeeting.2 (.inl (Label.mem_unionSites_compAt hsite))) hmeet
      exact absurd ⟨⟨⟨.inr (.inl ⟨d, hdo⟩), hcomp⟩, PUnit.unit⟩, rfl⟩ hd
    simp only [stepTermOutField, GField.glue_of_notMem hdo]
    have hdh : d ∉ t.label.haarBonds := fun h ↦ hdo ((Label.mem_stepOutBonds _).2 ⟨h, hlay.2⟩)
    obtain ⟨Y, hY, hdY⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hdh
    have hrest' (φ : f.Fields) : (f.fibreData φ).toBond ⟨n, d⟩ = f.rest φ d.1 d.2 := by
      rw [fibreData, Data.toBond_apply, hf.data_self, toBlock_fibrePoint, GField.glue_of_notMem hdh]
    rw [← hrest', ← hrest']
    exact key ⟨⟨Y, hY⟩, hold ⟨Y, hY⟩ hdY⟩ _ ((Label.mk_mem_componentLayerBonds le_rfl).2 ⟨hlay.1, hdY⟩) (hdk ⟨⟨Y, hY⟩, hold ⟨Y, hY⟩ hdY⟩)
  · -- the layer `n + 1`
    have hdh : d ∈ (stepLabel T Ω R Λ).haarBonds := by
      rw [Label.haarBonds_eq_innerBonds _ (Label.relicsAt_step _ _)]
      rwa [Label.layerBonds_self] at hlay
    simp only [Data.toBond_apply, stepTermData, stepNewData, Data.withStep_succ]
    change t.stepTermToBlock c f T Ω R Λ x d.1 d.2 = t.stepTermToBlock c f T Ω R Λ y d.1 d.2
    rw [stepTermToBlock_eq hΛ x, stepTermToBlock_eq hΛ y, GField.glue_of_mem hdh, GField.glue_of_mem hdh]
    exact congrFun h₁ ⟨d, hdh⟩

end CoreTerm

/-! ### One operation -/

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ C.L) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4))
  (c : DensityConstants C G) {ρ : t.label.RChoice} (w : f.RWeights P ρ) (F : f.RSpace P hL ρ → ℂ) (hF : Measurable F) (𝒜 : TermAction N C (RPending f P ρ)) (S : Set (f.RSpace P hL ρ)) (hS : MeasurableSet S)
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- On the bonds of the scales below `n` the data of the new term are the old ones. -/
theorem toBond_data_rNewTerm_of_lt (y : f.RSpace P hL ρ) {b : C.toScales.Bond} (hb : b.1 < n) :
    ((D.rNewTerm hL r c w F hF 𝒜 S hS).data y).toBond b = (t.data (D.basePoint y)).toBond b := by
  rw [Data.toBond_apply, data_rNewTerm, Label.RChoice.newData_of_ne hb.ne]
  rfl

/-- **The Haar distributed data of an untreated component of the new term of an operation** (Core, `def:r-operation`, `thm:r-operation`(v)): those in the old term. -/
def rNewHaarBlock {Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents} (hYm : Y.1 ∈ t.label.largeComponents) (hYf : Y.1 ∉ ρ.first) (B : f.HaarBlock ⟨Y.1, hYm⟩ κ bond) (hb : ∀ k, (bond k).1 < n) :
    (D.rNewForm hL r c w F hF 𝒜 S hS).HaarBlock Y κ bond where
  factor := (B.factor.prod _).comp (μ' := f.refMeasure P ρ r Y) (.refl _) (.id _)
  data_eq y k := by
    rw [D.toBond_data_rNewTerm_of_lt hL r c w F hF 𝒜 S hS y (hb k), B.data_eq, D.split_basePoint_snd_of_notMem hL y hYm hYf]
    rfl

/-- **The block of an untreated component is in local form on the layers**, if its block in the old term is. -/
theorem isLocalOn_rNewHaarBlock {Y : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents} (hYo : Y.1 ∈ t.label.largeComponents) (hYf : Y.1 ∉ ρ.first) (hY : Y.1 ∉ ρ.treated) {B : f.HaarBlock ⟨Y.1, hYo⟩ κ bond}
    (hb : ∀ k, (bond k).1 < n) (hB : B.IsLocalOn (t.label.componentLayerBonds Y.1)) :
    (D.rNewHaarBlock hL r c w F hF 𝒜 S hS hYo hYf B hb).IsLocalOn ((D.rNewTerm hL r c w F hF 𝒜 S hS).label.componentLayerBonds Y.1) := by
  intro (x : f.RSpace P hL ρ) (y : f.RSpace P hL ρ) h₁ h₂ h₃
  replace h₁ : x.1 = y.1 := h₁
  replace h₂ (Z : (D.rNewTerm hL r c w F hF 𝒜 S hS).label.largeComponents) (hZ : Z ≠ Y) : x.2 Z = y.2 Z := h₂ Z hZ
  replace h₃ : (B.factor.equiv (x.2 Y).1).2 = (B.factor.equiv (y.2 Y).1).2 := congrArg Prod.fst h₃
  rintro ⟨j, d⟩ ⟨hlay, hd⟩
  have hold := ρ.componentLayerBonds_rLabel_subset _ (C.lt_L_mul_R_of_le_L hL n) hYo hY hlay
  -- the new data on the layers which meet `Y` are the old ones
  have hnew (z : f.RSpace P hL ρ) : ((D.rNewTerm hL r c w F hF 𝒜 S hS).data z).toBond ⟨j, d⟩ = (t.data (D.basePoint z)).toBond ⟨j, d⟩ := by
    obtain ⟨hjn, -, hmeet⟩ := hlay
    rcases hjn.lt_or_eq with hj | rfl
    · exact D.toBond_data_rNewTerm_of_lt hL r c w F hF 𝒜 S hS z hj
    rw [Data.toBond_apply, D.data_rNewTerm, Label.RChoice.newData_self_of_notMem]
    · rfl
    intro hd'
    obtain ⟨X, hX, hdX⟩ := ρ.mem_bondsMeeting_region.1 hd'
    exact hY (Label.eq_of_mem_regionBonds (ρ.treated_subset hX) hYo hdX hmeet ▸ hX)
  rw [hnew, hnew]
  refine hB _ _ ?_ (fun Z hZ ↦ ?_) ?_ ⟨hold, hd⟩
  · -- the Haar distributed field `V_n` of the old label
    simp only [basePoint, split_fibrePoint]
    funext b
    simp only [GField.restrict_apply, rBlock]
    by_cases hbn : b.1 ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).haarBonds
    · rw [GField.glue_of_mem hbn, GField.glue_of_mem hbn, h₁]
    rw [GField.glue_of_notMem hbn, GField.glue_of_notMem hbn]
    obtain ⟨Z, hZ, hbZ⟩ := Label.exists_mem_regionBonds_of_notMem_haarBonds_rLabel b.2 hbn
    have hZo := ρ.treated_subset (mem_sdiff.1 hZ).1
    have hbZ' := Label.RChoice.mem_fieldBonds_of_mem_haarBonds (P := P) hZo hbZ b.2 hbn
    let Z' : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents := ⟨Z, Label.mem_largeComponents_rLabel.2 ⟨hZo, (mem_sdiff.1 hZ).2⟩⟩
    rw [rRest_of_mem x.2 Z' hbZ', rRest_of_mem y.2 Z' hbZ', h₂ Z' fun h ↦ hY (congrArg Subtype.val h ▸ (mem_sdiff.1 hZ).1)]
  · -- the fields of the other components
    simp only [basePoint, split_fibrePoint]
    change x.2.joinAt _ Z.1 Z.2 = y.2.joinAt _ Z.1 Z.2
    by_cases hZf : Z.1 ∈ ρ.first
    · rw [RFields.joinAt_of_mem _ _ _ hZf, RFields.joinAt_of_mem _ _ _ hZf]
    rw [RFields.joinAt_of_notMem _ _ _ hZf, RFields.joinAt_of_notMem _ _ _ hZf]
    have hZY : Z.1 ≠ Y.1 := fun h ↦ hZ (Subtype.ext h)
    let Z' : (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).largeComponents := ⟨Z.1, Label.mem_largeComponents_rLabel.2 ⟨Z.2, hZf⟩⟩
    exact congrArg Prod.fst (h₂ Z' fun h ↦ hZY (congrArg Subtype.val h ▸ rfl))
  · -- the rest of the block
    rw [D.split_basePoint_snd_of_notMem hL x hYo hYf, D.split_basePoint_snd_of_notMem hL y hYo hYf]
    exact h₃

end DensityTerm.ComponentForm.ROperationData

/-! ### The chain -/

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The Haar distributed data of an old component along the steps** (Core, `lem:stage-coordinates`(iii), the proof of `lem:second-class-factor`, steps (4), (5)): a block of `Z_j ∩ X` on bonds of the scales below `j`, among them all Haar distributed bonds
of the scales from `h` on, in local form on the layers. Its other variables determine the fields of the old region `Z_h ∩ X` and the outer variables of `X` in the steps. -/
theorem exists_haarBlock (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ∃ (κ : Type) (_ : Fintype κ) (bond : κ → C.toScales.Bond) (B : t.2.HaarBlock Y κ bond), (∀ k, (bond k).1 < j) ∧ (∀ e ∈ t.1.label.componentHaarBonds Y.1, h ≤ e.1 → e ∈ Set.range bond) ∧
      B.IsLocalOn (t.1.label.componentLayerBonds Y.1) ∧ ∀ x y, (B.factor.equiv ((t.2.split x).2 Y)).2 = (B.factor.equiv ((t.2.split y).2 Y)).2 →
        (t₀.2.split (b x)).2 Y₀ = (t₀.2.split (b y)).2 Y₀ ∧ ∀ m (hm : m < n), h ≤ m → m < j → ∀ e ∈ ℓ.componentOuterBonds X m hm,
          t.1.fluct x (m + 1) e.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre e.2) = t.1.fluct y (m + 1) e.1 ((C.cells m (hm.le.trans ℓ.ord_le)).centre e.2) := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    refine ⟨PEmpty, inferInstance, fun k ↦ k.elim, .empty, fun k ↦ k.elim, fun e he hhe ↦ absurd (Label.fst_lt_of_mem_componentHaarBonds he) hhe.not_gt, HaarBlock.isLocalOn_empty _, fun x y hxy ↦ ⟨?_, fun m hm h1 h2 ↦ absurd h2 h1.not_gt⟩⟩
    exact (HaarBlock.empty : t₀.2.HaarBlock Y PEmpty fun k ↦ k.elim).factor.equiv.injective (Prod.ext (Subsingleton.elim _ _) hxy)
  | @step j t b hk Dc p d a ht hc ih =>
    revert Y
    intro (Y : (stepLabel d.T p.region p.R p.newΛ).largeComponents) hY
    have := d.isWide
    have hhj := hc.le
    have hjn' : j < n := hjn
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨Z, hZ, huniq, hcomp, -, -⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn' hext' Y hY
    obtain ⟨κ, _, bond, B, hb, hcov, hl, hrest⟩ := ih hjn'.le hext'.of_step Z.1 hZ
    obtain ⟨B', hB'⟩ : ∃ B' : ∀ Z' : OldIn d.T p.region p.R p.newΛ Y.1, t.2.HaarBlock Z'.1 κ bond, B' Z = B := ⟨fun Z' ↦ (huniq Z').symm ▸ B, rfl⟩
    have hl' : ∀ Z' : OldIn d.T p.region p.R p.newΛ Y.1, (B' Z').IsLocalOn (t.1.label.componentLayerBonds Z'.1.1) := fun Z' ↦ by
      obtain rfl := huniq Z'
      rw [hB']
      exact hl
    have huniq' : ∀ Z₁ Z₂ : OldIn d.T p.region p.R p.newΛ Y.1, Z₁ = Z₂ := fun Z₁ Z₂ ↦ (huniq Z₁).trans (huniq Z₂).symm
    obtain ⟨Bn, hBn⟩ : ∃ Bn, Bn = stepNewHaarBlock hΛ (w := d.weights) (hF := d.measurable_F) (𝒜 := d.𝒜) (hS := d.measurableSet_S) (κ := fun _ ↦ κ) (bond := fun _ ↦ bond) B' fun _ ↦ hb := ⟨_, rfl⟩
    have hBl : Bn.IsLocalOn ((stepLabel d.T p.region p.R p.newΛ).componentLayerBonds Y.1) := by
      rw [hBn]
      exact isLocalOn_stepNewHaarBlock hΛ hf B' (fun _ ↦ hb) hl' huniq'
    refine ⟨_, inferInstance, _, Bn.mulIntegrand _ (CoreTerm.measurable_historyFactor _ a), ?_, ?_, hBl.mulIntegrand _ (CoreTerm.measurable_historyFactor _ a), ?_⟩
    · rintro ⟨⟨Z' | d' | u, hi⟩, k⟩
      exacts [(hb k).trans j.lt_succ_self, j.lt_succ_self, k.elim]
    · intro e he hhe
      have he' : e ∈ (stepLabel d.T p.region p.R p.newΛ).componentHaarBonds Y.1 := he
      obtain ⟨hej, hel⟩ := Label.mem_componentHaarBonds.1 he'
      rcases (Nat.lt_succ_iff.1 hej).lt_or_eq with hlt | heq
      · obtain ⟨Z', hZ', hZY, heZ⟩ := Label.exists_mem_componentHaarBonds_of_mem_componentHaarBonds_step _ _ Y.2 he' hlt
        obtain ⟨x, hx⟩ := Label.nonempty_of_mem_largeComponents hZ'
        have hx' : (C.pi j t.1.label.ord_le).centre x ∈ (C.pi j t.1.label.ord_le).unionSites Z' := mem_unionSites.2 (by rwa [cubeOf_centre])
        have hZin : stepComp d.T p.region p.R p.newΛ (.inl ⟨Z', hZ'⟩) = Y.1 := (stepComp_inl d.T (X := ⟨Z', hZ'⟩) hx').trans (Label.compAt_eq_of_mem Y.2 (hZY hx'))
        have hZ1 : Z' = Z.1.1 := congrArg (fun z : OldIn d.T p.region p.R p.newΛ Y.1 ↦ z.1.1) (huniq ⟨⟨Z', hZ'⟩, hZin⟩)
        obtain ⟨k, hk'⟩ := hcov e (hZ1 ▸ heZ) hhe
        exact ⟨⟨⟨.inl Z.1, Z.2⟩, k⟩, hk'⟩
      · obtain ⟨i, e⟩ := e
        obtain rfl : i = j := heq
        rw [Label.layerHaarBonds_step_self, mem_inter] at hel
        have hsite := stepSite_mem_Z d.T hΛ (.inr (.inl ⟨e, hel.1⟩))
        have hin : stepComp d.T p.region p.R p.newΛ (.inr (.inl ⟨e, hel.1⟩)) = Y.1 :=
          Label.eq_of_mem_bondsMeeting_largeComponents i.le_succ (stepComp_mem d.T hΛ _) Y.2 (Scales.mem_bondsMeeting.2 (.inl (Label.mem_unionSites_compAt hsite))) hel.2
        exact ⟨⟨⟨.inr (.inl ⟨e, hel.1⟩), hin⟩, PUnit.unit⟩, rfl⟩
    · intro (x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) (y : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) hxy
      have hxy' : (Bn.factor.equiv ((stepSplit t.2 d.T hΛ x).2 Y)).2 = (Bn.factor.equiv ((stepSplit t.2 d.T hΛ y).2 Y)).2 := hxy
      rw [hBn] at hxy'
      have hZr : (B.factor.equiv (stepTermFibre x Z.1)).2 = (B.factor.equiv (stepTermFibre y Z.1)).2 := by
        rw [← hB']
        exact congrFun hxy' ⟨.inl Z.1, Z.2⟩
      have hA : ∀ u : (Label.StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ, stepComp d.T p.region p.R p.newΛ (.inr (.inr u)) = Y.1 → stepTermAout x u = stepTermAout y u := fun u hu ↦
        congrFun hxy' ⟨.inr (.inr u), hu⟩
      refine ⟨(hrest _ _ (by simpa only [oldPoint, split_fibrePoint] using hZr)).1, fun m hm hhm hmj e he ↦ ?_⟩
      change t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ x (m + 1) e.1 _ = t.1.stepFluct Φ.c t.2 d.T p.region p.R p.newΛ y (m + 1) e.1 _
      rcases (Nat.lt_succ_iff.1 hmj).lt_or_eq with hlt | rfl
      · rw [stepFluct_of_ne x (by omega), stepFluct_of_ne y (by omega)]
        exact (hrest _ _ (by simpa only [stepTermBase, split_fibrePoint] using hZr)).2 m hm hhm hlt e he
      · rw [stepFluct_self, stepFluct_self, fluctForm_centre, fluctForm_centre]
        by_cases heT : C.unitBond m hk e ∈ (Label.StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ
        · have hu := hA ⟨_, heT⟩ ?_
          · rw [Prod.mk.eta, Scales.fluctOnBonds_of_mem _ heT, Scales.fluctOnBonds_of_mem _ heT, hu]
          · have hsite := stepSite_mem_Z d.T hΛ (.inr (.inr ⟨_, heT⟩))
            have hbu : C.bondOfUnitBond m hk _ (⟨_, heT⟩ : {u // u ∈ (Label.StepChoice.ofCascade (ℓ := t.1.label) p.region p.R p.newΛ).outerBonds p.newΛ}) = e := (C.unitBond m hk).symm_apply_apply e
            refine Label.eq_of_mem_bondsMeeting_largeComponents m.le_succ (stepComp_mem d.T hΛ _) Y.2 (b := e) ?_ ?_
            · have h1 := Label.mem_unionSites_compAt hsite
              rw [stepComp]
              generalize (stepLabel d.T p.region p.R p.newΛ).compAt (stepSite p.region p.R p.newΛ (.inr (.inr ⟨_, heT⟩))) = W at h1 ⊢
              simp only [stepSite, hbu] at h1
              split_ifs at h1
              exacts [Scales.mem_bondsMeeting.2 (.inr h1), Scales.mem_bondsMeeting.2 (.inl h1)]
            · rw [hY]
              exact (mem_inter.1 he).2
        · rw [Prod.mk.eta, Scales.fluctOnBonds_of_notMem _ heT, Scales.fluctOnBonds_of_notMem _ heT]
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    have hYf : Y.1 ∉ ρ.first := fun h1 ↦ hYt (ρ.first_subset h1)
    obtain ⟨κ, _, bond, B, hb, hcov, hl, hrest⟩ := ih hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs
    refine ⟨κ, inferInstance, bond, D.rNewHaarBlock hL r Φ.c w F hF 𝒜 S' hS' hYm hYf B hb, hb, fun e he hhe ↦ hcov e ?_ hhe, D.isLocalOn_rNewHaarBlock hL r Φ.c w F hF 𝒜 S' hS' hYm hYf hYt hb hl, ?_⟩
    · rwa [← Label.componentHaarBonds_rLabel_of_notMem_treated ρ (C.lt_L_mul_R_of_le_L hL j) hYm hYt]
    · intro (x : t.2.RSpace P' hL ρ) (y : t.2.RSpace P' hL ρ) hxy
      have hxy' : (B.factor.equiv (x.2 Y).1).2 = (B.factor.equiv (y.2 Y).1).2 := congrArg Prod.fst hxy
      have h1 := hrest (D.basePoint x) (D.basePoint y) (by rwa [D.split_basePoint_snd_of_notMem hL x hYm hYf, D.split_basePoint_snd_of_notMem hL y hYm hYf])
      refine ⟨h1.1, fun m hm hhm hmj e he ↦ ?_⟩
      rw [D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' x, D.fluct_rNewTerm hL r Φ.c w F hF 𝒜 S' hS' y]
      exact h1.2 m hm hhm hmj e he

/-- **The field of the order `h` in `X`** (Core, `def:component-measure`, the variable `V_h` of the old region): at a Haar distributed bond of the order `h` with both ends in `X` the field `V_h` is the datum of the later label, on a Haar distributed bond
of the component if the later order is larger, or it is the same for all fields. -/
theorem split_fst_eq (hc : Φ.UntreatedChain hL K S t₀ t b) (hf₀ : t₀.2.StateLocal) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (e : t₀.1.haarBonds) (he : e.1 ∈ C.bondsWithin h t₀.1.label.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    ((∀ x, (t₀.2.split (b x)).1 e = (t.1.data x).toBond ⟨h, e.1⟩) ∧ (h < j → (⟨h, e.1⟩ : C.toScales.Bond) ∈ t.1.label.componentHaarBonds Y.1) ∧
      (h = j → ∃ e' ∈ t.1.label.haarBonds, (⟨j, e'⟩ : C.toScales.Bond) = ⟨h, e.1⟩)) ∨ ∀ x y, (t₀.2.split (b x)).1 e = (t₀.2.split (b y)).1 e := by
  subst hSX
  induction hc with
  | refl =>
    refine .inl ⟨fun x ↦ ?_, fun h1 ↦ absurd h1 (lt_irrefl _), fun _ ↦ ⟨e.1, e.2, rfl⟩⟩
    rw [Data.toBond_apply, hf₀.data_self, t₀.2.toBlock_eq x, GField.glue_of_mem e.2]
    rfl
  | @step j t b hk Dc p d a ht hc ih =>
    revert Y
    intro (Y : (stepLabel d.T p.region p.R p.newΛ).largeComponents) hY
    have := d.isWide
    have hhj := hc.le
    have hjn' : j < n := hjn
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hΛ := d.isRegionStep.newΛ_eq
    have hf := d.isRegionStep.stateLocal
    obtain ⟨Z, hZ, -, hcomp, -, -⟩ := hX.exists_oldIn hΛ (hh.trans hhj) hjn' hext' Y hY
    rcases ih hjn'.le hext'.of_step Z.1 hZ with ⟨h1, h2, h3⟩ | h1
    swap
    · exact .inr fun x y ↦ h1 _ _
    rcases hhj.lt_or_eq with hlt | rfl
    · -- a later step
      refine .inl ⟨fun (x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) ↦ (h1 _).trans ?_, fun _ ↦ ?_, fun h4 ↦ absurd h4 (by omega)⟩
      · change _ = (t.1.stepTermData Φ.c t.2 d.T p.region p.R p.newΛ x).toBond ⟨h, e.1⟩
        rw [stepTermData_toBond_of_lt x hlt, fibreData, Data.toBond_apply, Data.toBond_apply,
          hf.data_eq (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x)) (t.2.fibrePoint (stepTermFibre x) 1) (by rw [oldPoint, split_fibrePoint, split_fibrePoint])]
        exact congrFun (congrFun (Function.update_of_ne hlt.ne _ _) _) _
      · refine Label.mem_componentHaarBonds_step_of_subset (.ofCascade p.region p.R p.newΛ) d.T.hLR ?_ (h2 hlt)
        rw [hZ]
        refine Subset.trans ?_ hY.symm.subset
        exact inter_subset_inter_right (ℓ.Z_mono (Nat.le_succ j))
    · -- the step from the order `h`
      obtain ⟨e', he', heq⟩ := h3 rfl
      obtain rfl : e' = e.1 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      have hval : ∀ x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, (t.1.data (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x))).toBond ⟨h, e.1⟩ =
          if h : e.1 ∈ t.1.label.stepOutBonds p.region then stepTermVout x ⟨e.1, h⟩ else 1 := fun x ↦ by
        rw [Data.toBond_apply, hf.data_self, oldPoint, toBlock_fibrePoint, GField.glue_of_mem he']
      by_cases hout : e.1 ∈ t.1.label.stepOutBonds p.region
      · refine .inl ⟨fun (x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ) ↦ (h1 _).trans ((hval x).trans ?_), fun _ ↦ ?_, fun h4 ↦ absurd h4 (by omega)⟩
        · rw [dite_eq_left hout]
          exact (stepTermData_toBond_stepOutBond (T := d.T) (Λ := p.newΛ) x ⟨e.1, hout⟩).symm
        · change (⟨h, e.1⟩ : C.toScales.Bond) ∈ (stepLabel d.T p.region p.R p.newΛ).componentHaarBonds Y.1
          refine Label.mem_componentHaarBonds.2 ⟨h.lt_succ_self, ?_⟩
          rw [Label.layerHaarBonds_step_self]
          refine mem_inter.2 ⟨hout, Scales.mem_bondsMeeting.2 (.inl ?_)⟩
          have hsite : (C.cells h hk.le).centre e.1.2 ∈ (stepLabel d.T p.region p.R p.newΛ).Z (h + 1) := stepSite_mem_Z d.T hΛ (.inr (.inl ⟨e.1, hout⟩))
          exact hcomp _ (Scales.mem_bondsWithin.1 he).1 hsite ▸ Label.mem_unionSites_compAt hsite
      · have h1' : ∀ x : t.1.stepTermField Φ.c t.2 d.T p.region p.R p.newΛ, (t₀.2.split (b (oldPoint t.2 p.region (stepTermFibre x) (stepTermVout x)))).1 e = 1 := fun x ↦
          ((h1 _).trans (hval x)).trans (dite_eq_right hout)
        exact .inr fun x y ↦ (h1' x).trans (h1' y).symm
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hhj := hc.le
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    -- the bond does not meet the region of the operation
    obtain ⟨he1, he2⟩ := Scales.mem_bondsWithin.1 he
    have hreg : e.1 ∉ C.bondsMeeting h t₀.1.label.ord_le ρ.region := fun h1 ↦ (Scales.mem_bondsMeeting.1 h1).elim (disjoint_left.1 hS he1) (disjoint_left.1 hS he2)
    rcases ih hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs with ⟨h1, h2, h3⟩ | h1
    swap
    · exact .inr fun x y ↦ h1 _ _
    refine .inl ⟨fun (x : t.2.RSpace P' hL ρ) ↦ (h1 _).trans ?_, fun h4 ↦ ?_, fun h4 ↦ ?_⟩
    · rcases hhj.lt_or_eq with hlt | rfl
      · exact (D.toBond_data_rNewTerm_of_lt hL r Φ.c w F hF 𝒜 S' hS' x hlt).symm
      · dsimp only
        rw [Data.toBond_apply, Data.toBond_apply, D.data_rNewTerm, Label.RChoice.newData_self_of_notMem hreg]
    · change _ ∈ (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)).componentHaarBonds Y.1
      rw [Label.componentHaarBonds_rLabel_of_notMem_treated ρ (C.lt_L_mul_R_of_le_L hL j) hYm hYt]
      exact h2 h4
    · subst h4
      obtain ⟨e', he', heq⟩ := h3 rfl
      obtain rfl : e' = e.1 := eq_of_heq (Sigma.mk.inj_iff.1 heq).2
      exact ⟨e.1, (Label.mem_haarBonds_rLabel ρ (C.lt_L_mul_R_of_le_L hL h)).2 ⟨.inl he', fun W hW hbW ↦ hreg (ρ.mem_bondsMeeting_region.2 ⟨W, (mem_sdiff.1 hW).1, hbW⟩)⟩, rfl⟩

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
