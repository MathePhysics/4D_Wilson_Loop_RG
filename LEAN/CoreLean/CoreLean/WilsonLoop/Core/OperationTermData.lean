module

public import CoreLean.WilsonLoop.Core.GaugeOfBoxes
public import CoreLean.WilsonLoop.Core.OperationPointData
public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.OuterSurfaceData

/-!
# The data of the term at the centre of a treated component

Core, `lem:last-test-background`(i), `lem:label-data-background`: the real centre of an operation is formed, near a treated component, with the data of the term at a point of the operation, in the gauge of the boxes. So these data are regular, they are the data of the centre on
the bonds which meet `W_h^{∼1}`, they are close to `1` between `W_h^{∼1}` and `W_h^{∼3}`, and the plaquettes of their background have the bounds of the layers.

## Main statements

* `OperationFamily.exists_termData`: the data and their four properties.

## References

* Core `lem:last-test-background`, `lem:label-data-background`, `prop:history-regular`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The data of the term at the centre of a treated component** (Core, `lem:last-test-background`(i), `lem:label-data-background`, `prop:history-regular`): for a treated component in the domain of the second link there are data `V₂`, those of the term in the gauge of the boxes, which
are regular with every constant `ε` which bounds those of the term, are the data of the real centre on the bonds which meet `W_h^{∼1}`, and have the bound of the centre of the component on the bonds between `W_h^{∼1}` and `W_h^{∼3}`; and the plaquettes of their background have the bounds of the term. -/
theorem OperationFamily.exists_termData (S : OperationFamily G K T f c ϖ a C n) (hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) {ε : ℝ} (ha₁ : ε ≤ B.Kₘ.a₁v) (hδ : ∀ j ≤ n, S.Φ.δd j ≤ ε) (hcc : S.HasCentreComponents)
    {X : Finset (C.pi n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXs : (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.Y₂) :
    ∃ V₂ : Data G C.toScales, IsRegularData S.A.𝔫.cubeTest.hr S.ℓ.toDomainSeq S.ℓ.supportPlus V₂ ε ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsMeeting i hi (S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1) → V₂ i b.1 b.2 = S.centre.oldField i b.1 b.2) ∧
      (∀ (hh : (S.op n).oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum ((S.op n).oldOrder n))), C.bondCells hh b ⊆ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 3 \ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 1 →
        ‖((V₂ ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (S.ς * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n)) ∧
      ∀ l ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ S.ℓ.supportPlus ∩ S.ℓ.Ω l → ¬ plaqCorners x μ ν ⊆ S.ℓ.Ω (l + 1) →
        (plaqDev (S.ℓ.backgroundField S.A.𝔫.cubeTest S.A.𝔫.𝔱 V₂) (x, μ, ν) : ℝ) ≤ S.Φ.lay n l * (C.spacing 0 / C.spacing l) ^ 2 := by
  have hn : 1 ≤ n := S.one_le.trans S.lt.le
  have hS : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := S.minimiserSetting hMc
  have hXs' : S.ℓ.IsSmallOld S.ops X := S.A.h𝒳 X hX
  have hXY₂ : X ⊆ S.D.Y₂ := (C.pi n S.ℓ.ord_le).unionSites_subset_unionSites.1 hXs
  obtain ⟨x, V, w, hp⟩ := (S.hcentre S.D S.hD).2 X hX hXY₂
  have hcomp := hcc.component X hX hXs
  have hreg : IsRegularData S.Φ.c.hr S.ℓ.toDomainSeq S.ℓ.supportPlus (S.t.1.data x) ε := S.ht.regularLayers.dataRegular hn hδ x hp.point.mem_history hp.point.testFunction_ne_zero
  have hreg' : IsRegularData S.A.𝔫.cubeTest.hr S.ℓ.toDomainSeq S.ℓ.supportPlus (S.t.1.data x) ε := by
    rw [S.h𝔫]
    exact hreg
  -- the background of the term
  have hbg : S.t.1.backgroundField x = S.ℓ.backgroundField S.A.𝔫.cubeTest S.A.𝔫.𝔱 (S.t.1.data x) := by
    rw [CoreTerm.backgroundField_eq, S.ht.axial hn x, Label.backgroundField_eq, S.h𝔫]
    rfl
  -- the data of the last stage at this point
  have hav : ∀ b ∈ C.outerBonds n S.ℓ.ord_le ((C.pi n S.ℓ.ord_le).unionSites X) (S.ℓ.treatedBox S.ops X),
      C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.ℓ.stageData S.ops X S.A.𝔫.cubeTest.hr (S.t.1.data x) S.ops.depth n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := hcc.averages x V hp.point X hX
  have hyp := hp.gauge.labelDataHyp X hX (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) hav (S.t.1.data x) fun _ _ _ _ _ ↦ rfl
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) := ⟨_, rfl⟩
  have hdat : (S.A.centre.label X).data.toComplex = hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) V₀
      ((S.ℓ.stageData S.ops X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) S.ops.depth).toComplex.bondRows V₀) ((S.t.1.data x).gauge w).toComplex := by
    rw [hV₀]
    exact hp.label.data_eq
  refine ⟨(S.t.1.data x).gauge w, (isRegularData_gauge_iff S.A.𝔫.cubeTest.hr S.ℓ.toDomainSeq S.ℓ.supportPlus (S.t.1.data x) w ε).2 hreg', fun i hi b hb hb₁ ↦ ?_, fun hh b hb ↦ ?_, fun l hl μ ν y hy hy' ↦ ?_⟩
  · have hin : i ≤ n := by
      by_contra h
      have hemp : S.ℓ.toDomainSeq.Ω i = ∅ := S.ℓ.Ω_of_lt i (Nat.lt_of_not_le h)
      rcases ((DomainSeq.mem_layerBonds _).1 hb).1 with h₁ | h₁
      · exact Finset.notMem_empty _ (hemp.le h₁)
      · exact Finset.notMem_empty _ (hemp.le h₁)
    have hbX : b ∈ C.bondsMeeting i hi ((C.pi n S.ℓ.ord_le).unionSites X) := Scales.bondsMeeting_mono (hXs'.oldNbhd_subset_unionSites le_rfl hXs'.oldOrder_lt (by norm_num)) hb₁
    have h₁ : S.centre.oldField i b.1 b.2 = ((S.v Complex.I).f X).old i b.1 b.2 := BodyCentre.chainOf_oldField (𝒵 := S.A.centre) S.A.h𝒳 (f := (S.v Complex.I).f) hX hin (hi := hi) hbX
    rw [h₁, hp.fields_eq]
    rfl
  · obtain ⟨hbℓ, hb₃, hb₁⟩ := hXs'.mem_layerBonds_inside S.A.hL S.A.𝔫 hb
    have hbox : b ∈ hXs'.boxBonds S.A.hL ((S.op n).oldOrder n) hh := (hXs'.inside_cases S.A.hL S.A.𝔫 hbℓ hb₃ hb₁).2.2.1
    have hBd : b ∈ hXs'.stageDataBonds S.A.hL S.A.𝔫 S.ops.depth ((S.op n).oldOrder n) hh := hXs'.boxBonds_subset_stageDataBonds S.A.hL S.A.𝔫 _ hh hbox
    have hlt : ‖((((S.ℓ.stageData S.ops X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) S.ops.depth).toComplex ((S.op n).oldOrder n) b.1 b.2 * (V₀ ((S.op n).oldOrder n) b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
      rw [hV₀]
      exact hyp.norm_sub_one_lt _ hh b hbox
    have e₁ : (S.A.centre.label X).data.toComplex ((S.op n).oldOrder n) b.1 b.2 = (S.ℓ.stageData S.ops X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) S.ops.depth).toComplex ((S.op n).oldOrder n) b.1 b.2 := by
      rw [hdat, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh hBd, ComplexData.piecewise_apply_of_mem hh hbox]
      exact expU_I_smul_bondRows_mul hlt
    have e₂ : S.ℓ.stageData S.ops X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) S.ops.depth ((S.op n).oldOrder n) = (S.t.1.data x).gauge w ((S.op n).oldOrder n) := Label.stageData_apply_of_le_oldOrder _ _ le_rfl
    have h := hcomp.centre_le _ hh S.lt b hbox
    rw [Data.toComplex_apply, Data.toComplex_apply, e₂] at e₁
    rwa [e₁] at h
  · have hmin := (hS.minimiserHyp_supportPlus S.ℓ).toMinimiserUniquenessHyp
    have hreg₁ : IsRegularData S.A.𝔫.cubeTest.hr S.ℓ.toDomainSeq S.ℓ.supportPlus (S.t.1.data x) S.A.𝔫.cubeTest.a₁v := hreg'.mono (ha₁.trans_eq hS.a₁v_eq.symm)
    rw [Label.backgroundField_gauge hmin hreg₁ w, plaqDev_gauge, ← hbg, coe_plaqDev]
    exact (S.ht.regularLayers hn x hp.point.mem_history hp.point.testFunction_ne_zero).2 l hl μ ν y hy hy'

end CoreLean.WilsonLoop

end
