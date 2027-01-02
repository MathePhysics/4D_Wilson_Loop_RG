module

public import CoreLean.WilsonLoop.Core.RealCentreRegular

/-!
# The real centre of an operation in the layer zero

Core, `def:chain-pair`(i), (ii), `lem:third-gauge-regular`.

* `DomainSeq.IsCentreAt.field_eq_data_zero`: a centre is its datum `V₀` on the bonds of its support with no end in `Ω₁`.
* `forSmall_centreZero`: on the bonds with no end in `Ω₁` the real centre of the third link is the gauge field of the argument, and next to the old regions it is the old field.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Lattices SeqDom PairConcrete SequenceAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A centre is its datum `V₀` in the layer zero** (Core, `def:minimal`, `def:support`): on a bond with both ends in the support and no end in `Ω₁` the minimal configuration is the datum of the scale zero, since its average of the order zero is the field itself. -/
theorem DomainSeq.IsCentreAt.field_eq_data_zero {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀ a₁ B₃ ε : ℝ} {Kd : BackgroundFieldNumbers}
    {V : Data G S} {Z : MinimiserCentre G S} (hZ : D.IsCentreAt hr hG W a₀ a₁ Kd ε V Z) (H : D.MinimiserUniquenessHyp hr W hG a₀ a₁ B₃) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ a₁) (hV : IsRegularData hr D W V ε)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) (h₁ : b.2 ∉ D.Ω 1) (h₂ : b.2 + unit _ b.1 ∉ D.Ω 1) :
    Z.field.toConfig b.1 b.2 = (V 0 b.1 (b.2.cast S.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hmem : SupportField.restrict W Z.field ∈ fieldsWithData hr D W V := by
    rw [hZ.restrict_field]
    exact (H.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) hε₀ hε₁ hV).2
  have hl : ((b.1, b.2.cast S.cellNum_zero.symm) : Fin 4 × Site (S.cellNum 0)) ∈ D.layerBonds 0 (Nat.zero_le _) := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
  obtain ⟨hb₁, hb₂⟩ : b.2 ∈ W ∧ b.2 + unit _ b.1 ∈ W := mem_bondsIn.1 hb
  have e₁ : (S.cells 0 (Nat.zero_le _)).centre ((b.1, b.2.cast S.cellNum_zero.symm) : Fin 4 × Site (S.cellNum 0)).2 = b.2 := S.centre_cells_zero_cast b.2
  have e₂ : (S.cells 0 (Nat.zero_le _)).centre (((b.1, b.2.cast S.cellNum_zero.symm) : Fin 4 × Site (S.cellNum 0)).2 + unit _ ((b.1, b.2.cast S.cellNum_zero.symm) : Fin 4 × Site (S.cellNum 0)).1) = b.2 + unit _ b.1 := S.centre_cells_zero_cast_add_unit b.2 b.1
  have h : fieldAverage S hr 0 (Nat.zero_le _) ((SupportField.restrict W Z.field).extend V.background) b.1 (b.2.cast S.cellNum_zero.symm) = V 0 b.1 (b.2.cast S.cellNum_zero.symm) :=
    hmem 0 (Nat.zero_le _) (b.1, b.2.cast S.cellNum_zero.symm) hl (e₁.symm ▸ hb₁) (e₂.symm ▸ hb₂)
  rw [Scales.fieldAverage_zero_apply S hr (Nat.zero_le _) S.cellNum_zero, Site.cast_cast] at h
  have h' : ((SupportField.restrict W Z.field).extend V.background).toConfig b.1 b.2 = Z.field.toConfig b.1 b.2 := SupportField.eqOnBondsIn_toConfig_extend_restrict W Z.field V.background b hb
  rw [← h', ← h]
  rfl

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- **The real centre of the third link in the layer zero** (Core, `def:chain-pair`(i), (ii)): on a bond of its support with no end in `Ω₁` it is the gauge field of the argument, if no end lies in `W_h^{∼1}` for a component in `Y₁`, and the old field otherwise. -/
theorem forSmall_centreZero (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasThirdField →
    ∀ b : Fin 4 × Site C.size, b ∈ bondsIn S.sites → b.2 ∉ S.ℓ.Ω 1 → b.2 + unit _ b.1 ∉ S.ℓ.Ω 1 →
      (b.2 ∉ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1 → b.2 + unit _ b.1 ∉ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1 → S.link.field.toConfig b.1 b.2 = S.centre.base.toConfig b.1 b.2) ∧
        (b.2 ∈ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1 ∨ b.2 + unit _ b.1 ∈ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1 →
          S.link.field.toConfig b.1 b.2 = (S.centre.oldField 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) := by
  refine (forSmall_linkData B).mono ?_
  intro K T f c ϖ a C n S hdat hthird b hb h₁ h₂
  obtain ⟨-, -, -, -, hfit, -, -, hCd, ⟨heM₁, V, hV⟩, hreg, hcen, -⟩ := hdat hthird
  have hK₀ : S.Φ.c.minimiser.IsMinimalOrbit S.Φ.c.hr S.Φ.c.hG := S.hmin.isMinimalOrbit (hr := B.hr) (hG := B.hG) B.hKₘ
  have hε₀ : 0 < S.Φ.nb.ε := by rw [S.hnb]; exact K.hε.1
  have hε₁ : S.Φ.nb.ε ≤ S.Φ.c.minimiser.a₁v := (le_mul_of_one_le_left hε₀.le S.Φ.nb.Kd.one_le_Cd').trans hCd
  have H : S.seq.MinimiserHyp S.Φ.c.hr S.sites S.Φ.c.hG S.Φ.c.minimiser.a₀v S.Φ.c.minimiser.a₁v S.Φ.c.minimiser.B₃ := hV ▸ hK₀.minimiserHyp hfit V
  have hsub : S.seq.Ω 1 ⊆ S.ℓ.Ω 1 := DomainSeq.localisedSeq_Ω_subset 1
  have hdata : S.link.field.toConfig b.1 b.2 = (S.link.data 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
    hcen.field_eq_data_zero H.toMinimiserUniquenessHyp hε₀.le hε₁ hreg hb (fun h ↦ h₁ (hsub h)) fun h ↦ h₂ (hsub h)
  have hl : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∈ S.ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _) := DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
  have e₁ : (C.toScales.cells 0 (Nat.zero_le _)).centre ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).2 = b.2 := C.toScales.centre_cells_zero_cast b.2
  have e₂ : (C.toScales.cells 0 (Nat.zero_le _)).centre (((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).2 + unit _ ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)).1) = b.2 + unit _ b.1 := C.toScales.centre_cells_zero_cast_add_unit b.2 b.1
  have hlab : S.link.data 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) = S.centre.realLabelData S.ops S.ξ.treated S.A.𝔫.toBoundaryParams.hr S.D.Y₁ 0 b.1 (b.2.cast C.toScales.cellNum_zero.symm) := Data.piecewise_apply_of_mem (Nat.zero_le _) hl
  rw [hdata, hlab, ChainCentre.realLabelData]
  refine ⟨fun k₁ k₂ ↦ ?_, fun k ↦ ?_⟩
  · have hF : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∉ C.toScales.bondsMeeting 0 (Nat.zero_le _) (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1) := fun h ↦ by
      have h' := Scales.mem_bondsMeeting.1 h
      rw [e₁, e₂] at h'
      exact h'.elim k₁ k₂
    have hX : ∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∉ C.toScales.bondsWithin 0 (Nat.zero_le _) (S.ℓ.componentInterior X) := fun X hX h ↦ by
      have h' := (Scales.mem_bondsWithin.1 h).1
      rw [e₁] at h'
      have hold : b.2 ∉ S.ℓ.Ω S.old := fun h ↦ h₁ (S.ℓ.toDomainSeq.Ω_anti S.one_le h)
      have hin : b.2 ∈ S.ℓ.oldNbhd X S.old 0 := (S.A.h𝒳 X (mem_componentsIn.1 hX).1).sdiff_Ω_oldOrder_subset (Finset.mem_sdiff.2 ⟨componentInterior_subset X h', hold⟩)
      exact k₁ (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (Nat.zero_le 1) hin⟩)
    have h := gluedLabelData_of_notMem (F := S.centre.oldField) (VX := S.centre.labelData) (A := Data.averages S.A.𝔫.toBoundaryParams.hr S.centre.base) hF hX
    rw [h, Data.averages_apply_of_le S.A.𝔫.toBoundaryParams.hr S.centre.base (Nat.zero_le _), Scales.fieldAverage_zero_apply C.toScales S.A.𝔫.toBoundaryParams.hr (Nat.zero_le _) C.toScales.cellNum_zero, Site.cast_cast]
    rfl
  · have hF : ((b.1, b.2.cast C.toScales.cellNum_zero.symm) : Fin 4 × Site (C.toScales.cellNum 0)) ∈ C.toScales.bondsMeeting 0 (Nat.zero_le _) (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1) := by
      refine Scales.mem_bondsMeeting.2 ?_
      rw [e₁, e₂]
      exact k
    rw [gluedLabelData_of_mem_chainNbhd (F := S.centre.oldField) (VX := S.centre.labelData) (A := Data.averages S.A.𝔫.toBoundaryParams.hr S.centre.base) hF]

end CoreLean.WilsonLoop

end
