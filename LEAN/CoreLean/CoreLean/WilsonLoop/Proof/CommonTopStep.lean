module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.StepParent
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# One flat term positive on a set of block fields — [WL] `lem:background-averages`

The estimates for carried groups in [WL] `prop:carried-real`(i) are read on an old term
at the averages of later backgrounds. Different indices of a density can have the same
label. To use a single old term, we choose its index before varying the block field.

## Main definitions

* `Density.IsCommonPositiveTopAt` says of an index that its term has the label of the trivial
  term of [WL] `sec:reference-gas` and is continuous at every point of one set and positive on
  another; `Density.HasCommonPositiveTop` asks for one such index.
* `ParameterConstants.ChainRunSetting.parent`: the term of `ϱ^h_n` from which a term of
  `ϱ^h_{n+1}` is made.

## Main statements

* `Density.hasCommonPositiveTop_initial` starts the induction for any set of fields.
* `RunData.exists_isCommonPositiveTopAt_next` carries the property through the 𝐑-operation, to an
  index made from the given one.
* `ParameterConstants.ChainRunSetting.exists_isCommonPositiveTopAt_succ` propagates the property
  from the torus references of a set to the set itself in one step of the run, from an index to
  one of its children.
* `RunData.hasCommonPositiveTop_next` and `ChainRunSetting.hasCommonPositiveTop_succ` are the
  same statements without the index.

## Implementation notes

The fresh term is the full-torus extension of the old term. The operation treats no
components of that extension. Both choices are independent of the field, including when
the set of fields is empty. Continuity is carried on `ParameterConstants.TubeSetting.topReach`.

## References

* [WL] `lem:background-averages`, `prop:carried-real`(i), `sec:reference-gas`.
* Core `def:step-operation`, `thm:step-density`, `lem:step-term`, `def:r-operation`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

namespace Density

/-- The term `i` is without large fields, continuous at every point of `U` and strictly positive
at every point of `T` in its block coordinate ([WL] `lem:background-averages`,
`sec:reference-gas`). -/
def IsCommonPositiveTopAt {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} (ϱ : Density C G n) (hn : n ≤ C.k)
    (U T : Set (GField G (C.cellNum n))) (i : ϱ.Index) : Prop :=
  ∃ h : (ϱ.term i).label = Label.top C n hn, ∃ hf : Nonempty (ϱ.term i).ComponentForm,
    (∀ W ∈ U, ContinuousAt (fun V ↦ (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)) W) ∧
    ∀ V ∈ T, 0 < (ϱ.term i).integrand
      (((ϱ.term i).blockEquiv (Label.Z_eq_empty_of_eq_top h) hf).symm V)

/-- One term without large fields is continuous at every point of `U` and strictly positive
at every point of `T` in its block coordinate ([WL] `lem:background-averages`,
`sec:reference-gas`). Even when `T` is empty, the index, its label and component form, and
the continuity on `U` are required. -/
def HasCommonPositiveTop {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} (ϱ : Density C G n) (hn : n ≤ C.k)
    (U T : Set (GField G (C.cellNum n))) : Prop :=
  ∃ i, ϱ.IsCommonPositiveTopAt hn U T i

variable {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {ϱ : Density C G n} {hn : n ≤ C.k}
  {U U' T T' : Set (GField G (C.cellNum n))}

/-- The label of the term is that without large-field regions. -/
theorem IsCommonPositiveTopAt.noLargeFields {i : ϱ.Index}
    (h : ϱ.IsCommonPositiveTopAt hn U T i) : (ϱ.term i).label.NoLargeFields :=
  Label.noLargeFields_iff_eq_top.2 h.choose

/-- The property passes to smaller sets. -/
theorem IsCommonPositiveTopAt.mono {i : ϱ.Index} (h : ϱ.IsCommonPositiveTopAt hn U T i)
    (hU : U' ⊆ U) (hT : T' ⊆ T) : ϱ.IsCommonPositiveTopAt hn U' T' i := by
  obtain ⟨hi, hf, hc, hp⟩ := h
  exact ⟨hi, hf, fun W hW ↦ hc W (hU hW), fun V hV ↦ hp V (hT hV)⟩

/-- The same index works on smaller sets, in particular on a subset of the averages in
[WL] `lem:background-averages`. -/
theorem HasCommonPositiveTop.mono (h : ϱ.HasCommonPositiveTop hn U T)
    (hU : U' ⊆ U) (hT : T' ⊆ T) : ϱ.HasCommonPositiveTop hn U' T' :=
  h.imp fun _ hi ↦ hi.mono hU hT

/-- On a singleton this is the pointwise condition of [WL] `sec:reference-gas`. -/
@[simp]
theorem hasCommonPositiveTop_singleton {V : GField G (C.cellNum n)} :
    ϱ.HasCommonPositiveTop hn U {V} ↔ ϱ.HasContinuousPositiveTopTerm hn U V := by
  simp [HasCommonPositiveTop, IsCommonPositiveTopAt, HasContinuousPositiveTopTerm]

/-- At order zero the same term works for all sets of averages in [WL]
`lem:background-averages`. The initial density has just one index, so its pointwise
positivity holds for that index at every block field. -/
theorem hasCommonPositiveTop_initial (g : ℕ → ℝ) (h0 : 0 ≤ C.k)
    (U T : Set (GField G (C.cellNum 0))) :
    (initial (C := C) (G := G) g).HasCommonPositiveTop h0 U T := by
  have h := hasContinuousPositiveTopTerm_initial_of_blockField g h0 U
  obtain ⟨i, hi, hf, hc, -⟩ := h 1
  refine ⟨i, hi, hf, hc, fun V _ ↦ ?_⟩
  obtain ⟨j, _, _, -, hp⟩ := h V
  obtain rfl := Subsingleton.elim j i
  exact hp

end Density

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The 𝐑-operation keeps a common positive term, at an index made from the given one** (Core
`def:r-operation`, [WL] `sec:reference-gas`). A term without large fields has operation
data and no marked components. With the empty choice, its integrand in block coordinates
is multiplied by the same positive orientation weight at every field. -/
theorem RunData.exists_isCommonPositiveTopAt_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U T : Set (GField G (C.cellNum (n + 1)))}
    {i : (𝔇.fresh f hk a).Index} (h : (𝔇.fresh f hk a).IsCommonPositiveTopAt hk U T i) :
    ∃ p : (𝔇.next f hk 𝔥 a).Index, p.1.1 = i ∧
      (𝔇.next f hk 𝔥 a).IsCommonPositiveTopAt hk U T p := by
  obtain ⟨hi, _, hc, hp⟩ := h
  have hS : 𝔇.oldComponents f hk 𝔥 a i ⊆
      ((𝔇.fresh f hk a).term i).label.smallOldComponents (𝔇.op (n + 1)).toOperationParams :=
    Density.markedOldComponents_subset i
  have hJ : (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1))
      (𝔇.oldComponents f hk 𝔥 a i) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s :=
    DensityTerm.ComponentForm.HasROperationData.of_noLargeFields _
      (Label.noLargeFields_iff_eq_top.2 hi) hS
  have hS₀ := Label.eq_empty_of_subset_smallOldComponents_of_eq_top hS hi
  let p : (𝔇.next f hk 𝔥 a).Index := ⟨⟨i, hJ⟩, fun _ ↦ 1, .empty _ _⟩
  have hf : Nonempty ((𝔇.next f hk 𝔥 a).term p).ComponentForm := ⟨𝔇.nextForm f hk 𝔥 a p⟩
  have he := Density.integrand_rCoreMeanOn_blockEquiv_symm (𝔇.nextData f hk 𝔥 a)
    (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱
    (i := p.1) hi hS₀ p.2.1 p.2.2 hf
  have hℓ : ((𝔇.next f hk 𝔥 a).term p).label = Label.top C (n + 1) hk := by
    apply Density.label_term_rCoreMeanOn_of_eq_top
    exact hi
  refine ⟨p, rfl, hℓ, hf, fun W hW ↦ ?_, fun V hV ↦ ?_⟩
  · exact ((hc W hW).mul continuousAt_const).congr
      (Filter.Eventually.of_forall fun V ↦ (he V).symm)
  · exact (he V).symm ▸
      mul_pos (hp V hV) (Complex.zero_lt_real.2 (Label.orientationWeight_pos _ _))

/-- The 𝐑-operation preserves a common positive term of the fresh density (Core
`def:r-operation`, [WL] `sec:reference-gas`; `RunData.exists_isCommonPositiveTopAt_next`). -/
theorem RunData.hasCommonPositiveTop_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} {U T : Set (GField G (C.cellNum (n + 1)))}
    (h : (𝔇.fresh f hk a).HasCommonPositiveTop hk U T) :
    (𝔇.next f hk 𝔥 a).HasCommonPositiveTop hk U T :=
  have ⟨_, hi⟩ := h
  have ⟨p, _, hp⟩ := 𝔇.exists_isCommonPositiveTopAt_next hi
  ⟨p, hp⟩

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  (Z : PC.ChainRunSetting G P eMc O Hc) {n : ℕ} (hn : n + 1 ≤ Z.k)
  (T : Set (GField G (Z.setting.cubeSystem.cellNum (n + 1))))

/-- **The term of origin**: the term of `ϱ^h_n` from which a term of
`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` is made ([WL] `eq:carried-step`; `RunData.nextParent`). -/
def parent (p : (Z.density (n + 1) hn).Index) : (Z.density n (Nat.le_of_succ_le hn)).Index :=
  Z.runData.nextParent
    (f := Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) p

/-- The fresh term of `F_{n+1} T ϱ^h_n` from which a term of `ϱ^h_{n+1}` is made is without
large-field regions (`RunData.HasFlatFreshTerm`). -/
def HasFlatFreshTerm (p : (Z.density (n + 1) hn).Index) : Prop :=
  Z.runData.HasFlatFreshTerm
    (f := Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) p

/-- A term of `ϱ^h_n` is the origin of at most one term of `ϱ^h_{n+1}` whose fresh term is without
large-field regions (`RunData.eq_of_nextParent_eq`). -/
theorem eq_of_parent_eq {p p' : (Z.density (n + 1) hn).Index} (h : Z.HasFlatFreshTerm hn p)
    (h' : Z.HasFlatFreshTerm hn p') (hp : Z.parent hn p = Z.parent hn p') : p = p' :=
  RunData.eq_of_nextParent_eq h h' hp

/-- One history step followed by the 𝐑-operation carries a flat term positive at
the torus references of `T` to a flat term positive on `T`, which is made from it ([WL]
`lem:background-averages`, `prop:carried-real`(i), `eq:carried-step`). Continuity at every point
of `topReach` passes to the next order. The new region test must be nonzero on `T`, and at the
references we assume membership in the old `topReach` and continuity and nonvanishing of the old
label test. For background averages these conditions are expected from `lem:background-averages`.

The full-torus step index is chosen once, before applying the positivity estimate at each
field (Core `def:step-operation`, `thm:step-density`, `lem:step-term`). -/
theorem exists_isCommonPositiveTopAt_succ {i : (Z.density n (Nat.le_of_succ_le hn)).Index}
    (hT : ∀ V ∈ T, Z.runData.c.historyTests.regionTest (n + 1) hn univ V ≠ 0 ∧
      ContinuousAt (Z.runData.c.historyTests.labelTest
        (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn)))
        (Z.runData.c.historyTests.torusReference hn V) ∧
      Z.runData.c.historyTests.labelTest (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn))
        (Z.runData.c.historyTests.torusReference hn V) ≠ 0 ∧
      Z.runData.c.historyTests.torusReference hn V ∈
        Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
    (h : (Z.density n (Nat.le_of_succ_le hn)).IsCommonPositiveTopAt (Nat.le_of_succ_le hn)
      (Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
      (Z.runData.c.historyTests.torusReference hn '' T) i) :
    ∃ p, Z.parent hn p = i ∧ Z.HasFlatFreshTerm hn p ∧
      (Z.density (n + 1) hn).IsCommonPositiveTopAt hn
        (Z.setting.topReach Z.runData Z.run.β Z.run.x (n + 1) hn) T p := by
  obtain ⟨hi, _, hc, hp⟩ := h
  obtain ⟨σ, -, hσ⟩ := Z.runData.exists_stepData_eq_some
    (Z.setting.exists_isConstruction_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData hn
      (Z.isStepNumbers n hn))
  have hmem : σ ∈ Z.runData.stepData
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn := hσ
  have hF := Z.setting.stepData_factorHyp_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_lt hn)) σ hmem
  have hΛ := Label.noLargeFields_iff_eq_top.2 hi
  have φ : (σ.componentForm i).Fields := fun X ↦
    (Label.isEmpty_largeComponents_of_Z_eq_empty (Label.Z_eq_empty_of_eq_top hi)).elim X
  suffices h : ∃ j, Density.stepOptParent (σ := Z.runData.stepData
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn) j = i ∧
      (Z.runData.fresh
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn)) hn
        (TubeSetting.historyCoeff Z.run.β Z.run.x n)).IsCommonPositiveTopAt hn
          (Z.setting.topReach Z.runData Z.run.β Z.run.x (n + 1) hn) T j by
    obtain ⟨j, hj, hjT⟩ := h
    obtain ⟨p, hp, hpT⟩ := Z.runData.exists_isCommonPositiveTopAt_next hjT
    refine ⟨p, (congrArg Density.stepOptParent hp).trans hj, ?_, hpT⟩
    subst hp
    exact hjT.noLargeFields
  dsimp only [RunData.fresh]
  rw [hσ]
  refine ⟨⟨i, Label.univStepTermIndex hΛ⟩, rfl, Density.label_term_mulFactor_step_univ σ _ hΛ,
    ⟨Density.stepOptComponentForm _ (some σ) _⟩, fun W hW ↦ ?_, fun V hV ↦ ?_⟩
  · exact Density.continuousAt_integrand_term_mulFactor_step_univ σ _ hΛ (hF i) hc φ
      ((Z.setting.mem_topReach_succ Z.runData Z.run.β Z.run.x hn).1 hW σ hmem i hi φ) _
  · obtain ⟨hχV, hχc, hχ, hreach⟩ := hT V hV
    exact Density.integrand_term_mulFactor_step_univ_pos_of_blockField σ _ hΛ (hF i)
      (Z.setting.isPositive_historyDensity Z.runData Z.run.β Z.run.x n _ i) hχV
      (hi ▸ hχc) (hi ▸ hχ) (hc _ hreach) (hp _ (Set.mem_image_of_mem _ hV))
      (DensityTerm.toBlock_blockEquiv_symm _ _ _)

/-- One history step followed by the 𝐑-operation carries a single flat term positive at
the torus references of `T` to a single flat term positive on `T` ([WL]
`lem:background-averages`, `prop:carried-real`(i)), under the conditions of
`exists_isCommonPositiveTopAt_succ`. -/
theorem hasCommonPositiveTop_succ
    (hT : ∀ V ∈ T, Z.runData.c.historyTests.regionTest (n + 1) hn univ V ≠ 0 ∧
      ContinuousAt (Z.runData.c.historyTests.labelTest
        (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn)))
        (Z.runData.c.historyTests.torusReference hn V) ∧
      Z.runData.c.historyTests.labelTest (Label.top Z.setting.cubeSystem n (Nat.le_of_succ_le hn))
        (Z.runData.c.historyTests.torusReference hn V) ≠ 0 ∧
      Z.runData.c.historyTests.torusReference hn V ∈
        Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
    (h : (Z.density n (Nat.le_of_succ_le hn)).HasCommonPositiveTop (Nat.le_of_succ_le hn)
      (Z.setting.topReach Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le hn))
      (Z.runData.c.historyTests.torusReference hn '' T)) :
    (Z.density (n + 1) hn).HasCommonPositiveTop hn
      (Z.setting.topReach Z.runData Z.run.β Z.run.x (n + 1) hn) T :=
  have ⟨_, hi⟩ := h
  have ⟨p, _, _, hp⟩ := Z.exists_isCommonPositiveTopAt_succ hn T hT hi
  ⟨p, hp⟩

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
