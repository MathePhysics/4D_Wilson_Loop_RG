module

public import CoreLean.WilsonLoop.Core.ComponentWalkForm
public import CoreLean.WilsonLoop.Core.ComponentGeometry
public import CoreLean.WilsonLoop.Core.InnerLink
public import CoreLean.WilsonLoop.Core.StepRegularFactor

@[expose] public section

/-!
# The Gaussian weights of the components as local factors

The weight `e^{-½⟨A_𝒳, 𝔨_𝒳A_𝒳⟩}` of a component (Core, `def:component-weight`, `lem:component-weight`(i), (ii)) is a function of the outer variable in the
component and of the fields `V_{n+1}` and `V_n` near it. The fields `U_ι` of the walks which stay near the component are formed here with `V_{n+1}` near the
component and with `V^{out}_n` in the component, and with the trivial field elsewhere, so that the weight is local with no hypothesis.

* `measurable_transportedData`, `DomainSeq.measurable_transportedMinimiser`: the localised minimal configurations of the walks are Borel functions of the data.
* `ActStep.dataOf_of_key`, `ActStep.dataOf_of_forall_ne`: the values of a function on unit bonds as a function on the bonds of the layers.
* `CoreTerm.compWalkField`: the field `U_ι` of a component; `CoreTerm.outerComp`: the component of a bond of the layers.
* `CoreTerm.outerMass`: the square of the outer variable on a component.
* `CoreTerm.compWeightForm`: the form at the outer variable, and `CoreTerm.LocalWeights.gauss`: the factors.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField GaugeGroup
open CoreLean.WilsonLoop (lieForm)

namespace ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {L m : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {T : Finset (Fin 4 × Site (L * m))}

/-- The value of a function on `T` at the bond of the layers which corresponds to a bond of `T`. -/
theorem dataOf_of_key (B : T → LieSpace hG) {u : T} {c : LBond (walkSeq S n mw hmw hC)} (h : key S n (u.1.1, u.1.2.cast e.symm) = c.1) :
    A.dataOf e T B c = LieSpace.val (B u) := by
  refine (A.lif_of_key _ h).trans ?_
  have hu : ((u.1.1, u.1.2.cast e.symm) : Bd S n) ∈ bondsOf e T := by
    show (u.1.1, (u.1.2.cast e.symm).cast e) ∈ T
    rw [Site.cast_cast_symm]
    exact u.2
  refine (formOf_of_mem e B hu).trans (congrArg (fun p => LieSpace.val (B p)) (Subtype.ext ?_))
  exact Prod.ext rfl (Site.cast_cast_symm _ _)

/-- The value of a function on `T` at a bond of the layers which corresponds to no bond of `T`. -/
theorem dataOf_of_forall_ne (B : T → LieSpace hG) {c : LBond (walkSeq S n mw hmw hC)} (h : ∀ u : T, key S n (u.1.1, u.1.2.cast e.symm) ≠ c.1) :
    A.dataOf e T B c = 0 := by
  classical
  refine Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hb
  · refine formOf_of_notMem e B fun hT => h ⟨_, hT⟩ (Eq.trans ?_ hb)
    exact congrArg (key S n) (Prod.ext rfl (Site.cast_symm_cast _ _))
  · rfl

theorem continuous_dataOf : Continuous fun B : T → LieSpace hG => A.dataOf (S := S) (n := n) e T B := by
  refine continuous_pi fun c => ?_
  by_cases h : ∃ u : T, key S n (u.1.1, u.1.2.cast e.symm) = c.1
  · obtain ⟨u, hu⟩ := h
    simp only [A.dataOf_of_key e _ hu]
    exact LieSpace.continuous_val.comp (continuous_apply u)
  · simp only [A.dataOf_of_forall_ne e _ fun u hu => h ⟨u, hu⟩]
    exact continuous_const

end ActStep

end WalkFamilies

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

section Transported

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The data with the transport factor are a Borel function of `V_{n+1}` and `V_n`.** -/
theorem measurable_transportedData (S : Scales) (hr : G.IsLogRadius r) (𝔱 : TransportRule G S) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) => transportedData S hr 𝔱 Ω n hn p.1 p.2 := by
  have h0 : ∀ i μ (y : Site (S.cellNum i)), Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) =>
      mixedData S hr Ω n hn p.1 p.2 i μ y := fun i μ y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply μ).comp ((measurable_pi_apply i).comp (measurable_mixedData S hr Ω n hn)))
  have h1 : ∀ z, Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) => outerTransport 𝔱 Ω n hn p.2 z := fun z => by
    unfold outerTransport
    split_ifs
    exacts [measurable_const, (𝔱.measurable_transport n hn _).comp measurable_snd]
  refine Measurable.of_eval fun i => Measurable.of_eval fun μ => Measurable.of_eval fun y => ?_
  unfold transportedData
  split_ifs with h
  exacts [((h1 _).inv.mul (h0 i μ y)).mul (h1 _), h0 i μ y]

theorem DomainSeq.measurable_transportedMinimiser {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R)
    (Y : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) :
    Measurable fun p : GField G (S.cellNum (n + 1)) × GField G (S.cellNum n) => D.transportedMinimiser P Y n hn p.1 p.2 :=
  measurable_measurableAxialMinimiser.comp
    (measurable_transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn)

end Transported

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

section Defs

variable (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- The boundary change of the step at the trivial field: its sequence, its bonds, and its numbers are those of the step at every field. -/
abbrev refStep : c.historyTests.BoundaryChangeStep K.eM₁ K.R₂ (.ofCascade (ℓ := t.label) Ω R Λ) := T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1

/-- The two sizes of the lattice of the scale `n` at the step. -/
theorem refStep_size_eq : nn (SequenceAverages.hS (refStep T Ω R Λ).seqDom) (refStep T Ω R Λ).seqDom.mT (refStep T Ω R Λ).seqDom.k n = C.L * C.cellNum (n + 1) :=
  (refStep T Ω R Λ).size_eq

/-- The bond of the lattice of the scale `n` in the walk setting which corresponds to an outer bond. -/
def outerBd (u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) : Bd (refStep T Ω R Λ).seqDom n :=
  (u.1.1, u.1.2.cast (refStep_size_eq T Ω R Λ).symm)

/-- The sites near a component: those within half the side of a cube of `𝗋_{n+1}`. -/
def nearSites (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : Finset (Site C.size) := by
  classical exact univ.filter fun x => ∃ y ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X, 2 * Blocks.dinf x y ≤ (C.r (n + 1) hk).side

variable {T Ω R Λ} in
theorem mem_nearSites {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} {x : Site C.size} :
    x ∈ nearSites T Ω R Λ X ↔ ∃ y ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X, 2 * Blocks.dinf x y ≤ (C.r (n + 1) hk).side := by
  unfold nearSites
  exact mem_filter.trans (and_iff_right (mem_univ x))

/-- The cubes of `π_n` in the setting of the walks. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.eM_add_le (C : CubeSystem) {n : ℕ} (hk : n < C.k) : C.eM + n ≤ C.mT + C.k :=
  Nat.add_le_add C.eM_le_mT hk.le

/-- **The field `U_ι` of a component** (Core, `def:component-weight`(iii)) for a walk with the set `Xw`: the minimal configuration on the support of the walk,
for `V_{n+1}` near the component and `V^{out}_n` in the component. -/
def compWalkField (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (Xw : Set (Site (SequenceAverages.N0 (refStep T Ω R Λ).seqDom))) :
    GField G (SequenceAverages.N0 (refStep T Ω R Λ).seqDom) :=
  (((stepLabel T Ω R Λ).toDomainSeq.transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers
    ((stepLabel T Ω R Λ).toDomainSeq.walkSupport (C.eM_add_le hk) Xw) n hk (C.fill (n + 1) hk (nearSites T Ω R Λ X) V)
    (C.fill n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) (outAt f Ω φ v))).extend 1).cast
      (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0

variable {T Ω R Λ} in
theorem measurable_compWalkField (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx)
    (Xw : Set (Site (SequenceAverages.N0 (refStep T Ω R Λ).seqDom))) :
    Measurable fun p : StepArg c f Ω R Λ => compWalkField T Ω R Λ X p.1 p.2.1 p.2.2.1 Xw := by
  have h1 : Measurable (C.toScales.fill (G := G) (n + 1) hk (nearSites T Ω R Λ X)) := Scales.measurable_fill
  have h2 : Measurable (C.toScales.fill (G := G) n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _))) :=
    Scales.measurable_fill
  have h3 : Measurable fun p : StepArg c f Ω R Λ => (C.fill (n + 1) hk (nearSites T Ω R Λ X) p.1,
      C.fill n hk.le ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (C.r (n + 1) hk).unionSites (Ω : Finset _)) (outAt f Ω p.2.1 p.2.2.1)) :=
    (h1.comp measurable_fst).prodMk (h2.comp measurable_outAt)
  have h4 := ((stepLabel T Ω R Λ).toDomainSeq.measurable_transportedMinimiser T.minimiserSetting.boundaryParams.toBoundaryNumbers
    ((stepLabel T Ω R Λ).toDomainSeq.walkSupport (C.eM_add_le hk) Xw) n hk).comp h3
  have h5 := (GField.continuous_cast (G := G) (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0).measurable.comp ((SupportField.continuous_extend 1).measurable.comp h4)
  unfold compWalkField
  exact h5

variable {T Ω R Λ} in
/-- **The field `U_ι` of a component reads the fields in the component, and `V_{n+1}` near it.** -/
theorem compWalkField_congr {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents)
    {V V' : GField G (C.cellNum (n + 1))} {φ φ' : f.Fields} {v v' : t.label.stepOutBonds Ω → G.carrier}
    (hV : ∀ b ∈ C.bondsNear (n + 1) hk ((C.pi (n + 1) hk).unionSites X), V b.1 b.2 = V' b.1 b.2)
    (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y) (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b)
    (Xw : Set (Site (SequenceAverages.N0 (refStep T Ω R Λ).seqDom))) :
    compWalkField T Ω R Λ X V φ v Xw = compWalkField T Ω R Λ X V' φ' v' Xw := by
  unfold compWalkField
  rw [Scales.fill_congr (V' := V') fun b h1 h2 => hV b ⟨mem_nearSites.1 h1, mem_nearSites.1 h2⟩,
    Scales.fill_congr (V' := outAt f Ω φ' v') fun b h1 h2 => glue_rest_congr T hX hφ hv h1 h2]

variable {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}

open Classical in
/-- **The component of a bond of the layers**: that of the outer bond to which it corresponds. -/
def outerComp (b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)) : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx :=
  if h : ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1 then stepComp T Ω R Λ (.inr (.inr h.choose)) else ∅

/-- The neighbourhood `𝒳_Ω^{[m]}` of a component in the setting of the walks. -/
def outerRegion (m : ℕ) (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    Set (Site (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC))) :=
  (refStep T Ω R Λ).compRegion (hmw := hmw) (hC := hC) m (Label.compCubes (.ofCascade Ω R Λ) T.hLR X)

end Defs

variable {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD)

/-- The component of the bond of the layers which corresponds to an outer bond. -/
theorem outerComp_of_key {b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)}
    {u : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ} (hu : key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1) :
    outerComp T Ω R Λ b = stepComp T Ω R Λ (.inr (.inr u)) := by
  have h : ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1 := ⟨u, hu⟩
  have h1 : h.choose = u := by
    have h2 := key_injective (S := (refStep T Ω R Λ).seqDom) (n := n) hk.le (h.choose_spec.trans hu.symm)
    have h4 : h.choose.1.1 = u.1.1 := (congrArg Prod.fst h2 :)
    refine Subtype.ext (Prod.ext h4 ?_)
    have h3 := congrArg (fun q : Bd (refStep T Ω R Λ).seqDom n => q.2.cast (refStep_size_eq T Ω R Λ)) h2
    simpa only [outerBd, Site.cast_cast_symm] using h3
  unfold outerComp
  rw [dite_eq_left h, h1]

/-- **The outer variable as a function on the bonds of the layers.** -/
def outerData (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ :=
  A₀.dataOf (refStep_size_eq T Ω R Λ) _ A

theorem continuous_outerData : Continuous fun A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG =>
    outerData A₀ A :=
  A₀.continuous_dataOf (refStep_size_eq T Ω R Λ)

/-- The outer variable on the bonds of the layers of a component is that on the outer bonds of the component. -/
theorem outerData_congr {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) (b : LBond (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC))
    (hb : outerComp T Ω R Λ b = X) :
    outerData A₀ A b = outerData A₀ A' b := by
  unfold outerData
  by_cases h : ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = b.1
  · obtain ⟨u, hu⟩ := h
    rw [A₀.dataOf_of_key _ A hu, A₀.dataOf_of_key _ A' hu, hA u ((outerComp_of_key hu).symm.trans hb)]
  · rw [A₀.dataOf_of_forall_ne _ A fun u hu => h ⟨u, hu⟩, A₀.dataOf_of_forall_ne _ A' fun u hu => h ⟨u, hu⟩]

/-- **The fields `U_ι` of a component**, for the walks of the terms of the form. -/
def compWalkFields (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier) (ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)) :
    GField G (SequenceAverages.N0 (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)) :=
  compWalkField T Ω R Λ X V φ v (A₀.outerX _ ι)

theorem measurable_compWalkFields (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (ι : A₀.outerI ((refStep T Ω R Λ).innerSet Λ)) :
    Measurable fun p : StepArg c f Ω R Λ => compWalkFields A₀ X p.1 p.2.1 p.2.2.1 ι :=
  measurable_compWalkField X _

variable (hγr : 0 ≤ F.γr) (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ)

/-- **The form `⟨A_𝒳, 𝔨_𝒳A_𝒳⟩` of a component at the outer variable** (Core, `def:component-weight`(iv)), for the walks which stay in `𝒳_Ω^{[m]}`. -/
def compWeightForm (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G (C.cellNum (n + 1))) (φ : f.Fields)
    (v : t.label.stepOutBonds Ω → G.carrier)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) : ℝ :=
  A₀.walkValue (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) hγr hSb X (compWalkFields A₀ X V φ v) (outerData A₀ A)

theorem measurable_compWeightForm (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    Measurable fun p : StepArg c f Ω R Λ => compWeightForm A₀ hγr hSb m X p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h1 : Measurable fun p : StepArg c f Ω R Λ => p.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h2 := A₀.measurable_walkValue (comp := outerComp T Ω R Λ) (Yc := outerRegion T Ω R Λ m) hγr hSb T.minimiserSetting.boundaryParams.hr X
    (V := fun ι (p : StepArg c f Ω R Λ) => compWalkFields A₀ X p.1 p.2.1 p.2.2.1 ι) (measurable_compWalkFields A₀ X) h1 (continuous_outerData A₀)
  unfold compWeightForm
  exact h2

variable (T Ω R Λ) in
open Classical in
/-- **The square of the outer variable on a component**, `∑_b |A(b)|²` over the outer bonds of `X`. -/
def outerMass (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) : ℝ :=
  ∑ u with stepComp T Ω R Λ (.inr (.inr u)) = X, ‖A u‖ ^ 2

theorem outerMass_congr {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx}
    {A A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG}
    (hA : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u) : outerMass T Ω R Λ X A = outerMass T Ω R Λ X A' :=
  Finset.sum_congr rfl fun u hu ↦ by rw [hA u (Finset.mem_filter.1 hu).2]

theorem measurable_outerMass (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    Measurable (outerMass T Ω R Λ X) :=
  Finset.measurable_sum _ fun u _ ↦ ((measurable_pi_apply u).norm).pow_const 2

variable (γw : ℝ)

open Classical in
/-- **The Gaussian weights of the components** (Core, `def:component-weight`, `lem:component-weight`(i), (ii)) as local factors. The weight is set to zero at
the fields at which `⟨A_𝒳, 𝔨_𝒳A_𝒳⟩ < ½γ_w ∑_b |A(b)|²`. With the constant `γ₀` of the form of the unit lattice there are no such fields where the integrand of the new
term does not vanish (`RegionObjs.weight_lower`), so the density is that with the weight `e^{-½𝔨_𝒳}`, and the bound holds at every field at which the weight does not vanish. -/
def LocalWeights.gauss : LocalWeights f T Ω R Λ :=
  LocalWeights.ofReal (fun X V φ v A => if 1 / 2 * γw * outerMass T Ω R Λ X.1 A ≤ compWeightForm A₀ hγr hSb m X.1 V φ v A then
      Real.exp (-(1 / 2) * compWeightForm A₀ hγr hSb m X.1 V φ v A) else 0)
    (fun X => Measurable.ite (measurableSet_le (((measurable_outerMass X.1).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).const_mul _)
        (measurable_compWeightForm A₀ hγr hSb m X.1))
      (Real.measurable_exp.comp ((measurable_compWeightForm A₀ hγr hSb m X.1).const_mul _)) measurable_const)
    (fun X φ v A => by
      obtain ⟨B, hB⟩ := A₀.exists_abs_walkValue_le (comp := outerComp T Ω R Λ) (Yc := outerRegion T Ω R Λ m) hγr hSb (outerData A₀ A)
      refine ⟨Real.exp (1 / 2 * B), fun V => ?_⟩
      split_ifs
      · refine Real.exp_le_exp.2 ?_
        have h1 := (abs_le.1 (hB X.1 (compWalkFields A₀ X.1 V φ v))).1
        unfold compWeightForm
        linarith only [h1]
      · exact (Real.exp_pos _).le)
    fun X V V' φ φ' v v' A A' hV hφ hv hA => by
      have h1 : compWeightForm A₀ hγr hSb m X.1 V φ v A = compWeightForm A₀ hγr hSb m X.1 V' φ' v' A' :=
        A₀.walkValue_congr hγr hSb (fun ι _ => compWalkField_congr X.2 hV hφ hv _) (outerData_congr A₀ hA)
      show (if _ then _ else _) = (if _ then _ else _)
      rw [h1, outerMass_congr hA]

end CoreTerm

end WilsonLoop

end CoreLean

end
