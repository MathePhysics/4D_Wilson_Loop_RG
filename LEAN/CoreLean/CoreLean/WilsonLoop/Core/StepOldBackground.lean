module

public import CoreLean.WilsonLoop.Core.OldSequenceMinimal
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.StepLandauOperators

@[expose] public section

/-!
# The old background of a step is a minimal configuration for the moved data

Core (`BALABAN_CORE.tex`), the proof of `lem:step-term` with `prop:action-fluctuation`: at the field `V_n(A) = e^{iB'(A)}V^{(n)}` of a step the background
`U_n(A)` of the old label is a minimal configuration of the old sequence for the data with this field at scale `n`. On the support `W` of the step
this is the configuration `U_n` of the identity (i) of `prop:localised-action`, for the data `movedData` at the background `U_{n+1}` of the step.

* `Label.truncate_toDomainSeq_step`: the sequence of the new label up to the order `n` is the sequence of the old label.
* `HistoryTests.BoundaryChangeStep.isMinimal_oldBackground`: the old background on `W` is minimal for the data `fieldData A`.
* `HistoryTests.BoundaryChangeStep.supportedMinimalField_oldBackground`: it is the minimal field for the moved data.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace
open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit RetainedVariational SeqDom BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- **The sequence of the new label up to the order `n` is the sequence of the old label** (Core, `def:step-setting`). -/
theorem Label.truncate_toDomainSeq_step {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).toDomainSeq.truncate n = ℓ.toDomainSeq := by
  refine DomainSeq.ext (funext fun j ↦ ?_)
  rcases Nat.lt_or_ge n j with h | h
  · rw [DomainSeq.truncate_Ω_of_lt h]
    exact (ℓ.Ω_of_lt j h).symm
  · rw [DomainSeq.truncate_Ω_of_le h, ℓ.toDomainSeq_step_Ω hLR σ]
    exact Function.update_of_ne (by omega) ..

variable [CompactSpace G.carrier]

/-- **At the order `0` the minimal field is the datum**: if the sequence has no domain `Ω_1`, the datum `V₀` on `W` is minimal for the data `V`, once
it is regular. -/
theorem isMinimal_restrict_background {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} (hD : ∀ j, 1 ≤ j → D.Ω j = ∅) {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {W : Finset (Site S.size)} {a : ℝ} {V : Data G S}
    (hV : SupportField.restrict W V.background ∈ regularFields D W hG a) : IsMinimal hr D W hG a V (SupportField.restrict W V.background) := by
  have h0 : ∀ (U : GField G S.size) (hj : 0 ≤ S.k) (b : Fin 4 × Site (S.cellNum 0)), fieldAverage S hr 0 hj U b.1 b.2 = U b.1 (b.2.cast S.cellNum_zero) :=
    fun U hj b ↦ Scales.fieldAverage_zero_apply S hr hj S.cellNum_zero U b.1 b.2
  have hbg : ∀ b : Fin 4 × Site (S.cellNum 0), V.background b.1 (b.2.cast S.cellNum_zero) = V 0 b.1 b.2 := fun b ↦ GField.cast_apply_cast ..
  refine ⟨⟨hV, fun j hj b hb hb₁ hb₂ ↦ ?_⟩, fun U hU ↦ ?_⟩
  · obtain rfl | h := Nat.eq_zero_or_pos j
    · rw [SupportField.extend_restrict, h0, hbg]
    · rcases (D.mem_layerBonds.1 hb).1 with h1 | h1 <;> simp [hD j h] at h1
  · refine le_of_eq (congrArg SupportField.action (funext fun b ↦ ?_))
    obtain ⟨⟨μ, x⟩, hbW⟩ := b
    have hb := mem_bondsIn.1 hbW
    have e₁ := S.centre_cells_zero_cast x
    have e₂ := S.centre_cells_zero_cast_add_unit x μ
    have hL : (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) := D.mem_layerBonds.2
      ⟨Or.inl (by rw [D.Ω_zero]; exact mem_univ _), by rw [hD 1 le_rfl]; exact notMem_empty _, by rw [hD 1 le_rfl]; exact notMem_empty _⟩
    have h := hU.2 0 (Nat.zero_le _) _ hL ((congrArg (· ∈ W) e₁).mpr hb.1) ((congrArg (· ∈ W) e₂).mpr hb.2)
    rw [h0, Site.cast_cast_symm, SupportField.extend_of_mem _ _ hbW] at h
    have h2 := hbg (μ, x.cast S.cellNum_zero.symm)
    rw [Site.cast_cast_symm] at h2
    exact h2.trans h.symm

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The old background of a step on its support is minimal for the data at the field `V_n(A)`** (Core, the proof of `lem:step-term`). At the orders
`n ≥ 1` the support of the step is the set `W⁺` of the label, on which the theorem of the minimal orbit holds and the data are regular; at the order `0`
the background is the datum, which is regular on the support. -/
theorem isMinimal_oldBackground {A : S.unitBonds → LieSpace S.P.hG} (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus)
    (hWL : n ≠ 0 → ℓ.toDomainSeq.ContainsLayerBlocks ℓ.supportPlus) {B₃ : ℝ}
    (hO : n ≠ 0 → MinimalOrbit H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃) (ha₁ : 0 ≤ H.cubeTest.a₁v)
    (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hreg : n ≠ 0 → IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus (S.fieldData A) H.cubeTest.a₁v)
    (hreg₀ : n = 0 → SupportField.restrict S.W.sites (S.fieldData A).background ∈ regularFields ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v) :
    IsMinimal H.cubeTest.hr ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v (S.fieldData A)
      (SupportField.restrict S.W.sites (S.oldBackground A)) := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [oldBackground, Label.backgroundField_of_ord_eq_zero _ _ hn]
    exact isMinimal_restrict_background (fun j hj ↦ ℓ.Ω_of_lt j (by omega)) _ _ (hreg₀ hn)
  · rw [hW hn, oldBackground, Label.backgroundField, SupportField.restrict_extend,
      Label.background_eq_axialMinimiser hn (hWL hn) (hO hn) ha₁ ha₀ hc]
    exact isMinimal_axialMinimiser C.two_mul_L_le_mul_pow_eM (hWL hn) ℓ.containsΩOneBonds_supportPlus (hO hn) ha₁ (hreg hn)

/-- **The old background of a step is the minimal configuration for the moved data** (Core, `prop:action-fluctuation`, the proof of `lem:step-term`):
on the support `W` of the step the background `U_n(A)` of the old label is a minimal field of the old sequence for the data `movedData` at the
background `U_{n+1}` of the step and the field `B'(A)`. This is the hypothesis on `U_n` in the identity (i) of `prop:localised-action`. -/
theorem supportedMinimalField_oldBackground {A : S.unitBonds → LieSpace S.P.hG} {ε₁ : ℝ} (hR₂ : 2 ≤ R₂) (hε : 0 ≤ ε₁) (hεc : ε₁ ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (ha₀ : 0 ≤ H.cubeTest.a₀v) (hc : H.cubeTest.a₀v ≤ regAvgSmallConst G H.cubeTest.r C.L)
    (hU : SupportField.restrict S.W.sites S.background ∈ regularFields (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG ε₁)
    (hUV : SupportField.restrict S.W.sites S.background ∈
      fieldsWithData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites (Data.afterStep H.cubeTest.hr n hk S.V S.Vn))
    (hX : IsMinimal H.cubeTest.hr ℓ.toDomainSeq S.W.sites H.cubeTest.hG H.cubeTest.a₀v (S.fieldData A)
      (SupportField.restrict S.W.sites (S.oldBackground A))) :
    SupportedMinimalField (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n) H.cubeTest.hG
      (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))) H.cubeTest.a₀v
      (movedData (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)
        ((S.moveField A).cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)))
      ((SupportField.restrict S.W.sites (S.oldBackground A)).toSupported (oldSeq (ℓ.step σ S.hLR).toDomainSeq.toSeqDom n)
        ((ℓ.step σ S.hLR).toDomainSeq.size_eq_N0_oldSeq n)) := by
  have hbg : (SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background = S.background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend]
  have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites σ.region := by
    rw [ℓ.toDomainSeq_step_Ω S.hLR σ, Function.update_self]
  refine DomainSeq.supportedMinimalField_movedData (ℓ.step σ S.hLR).toDomainSeq H.cubeTest.hr H.cubeTest.hG C.two_mul_L_le_mul_pow_eM
    (S.W.supportCollar (hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))) hε hεc
    (DomainSeq.regularFields_subset_of_Ω_subset _ _ ((ℓ.step σ S.hLR).toDomainSeq.truncate_Ω_subset n) _ _ _ hU) (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background ?_ ?_ ha₀ hc
    (by rw [Label.truncate_toDomainSeq_step]; exact hX)
  · intro j hj hjn b hb hb₁ hb₂
    rw [hUV j hj b ?_ hb₁ hb₂, Data.afterStep_of_lt hjn, S.fieldData_of_ne A hjn.ne]
    have h := ((ℓ.step σ S.hLR).toDomainSeq.truncate n).mem_layerBonds.1 hb
    rw [DomainSeq.truncate_Ω_of_le hjn.le, DomainSeq.truncate_Ω_of_le (Nat.succ_le_of_lt hjn)] at h
    exact (ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2 h
  · intro hj b hb hb₁ hb₂
    rw [S.fieldData_self A, S.stepField_eq_blockField A, Form1.cast_apply_cast]
    by_cases hbs : (b.1, b.2) ∈ C.stepBonds hk σ.region
    · rw [S.blockField_apply_of_mem hbs, GField.coe_move_apply, S.evaluationField_eq, hbg]
    · rw [S.blockField_apply_of_notMem hbs, S.moveField_apply_of_notMem hbs, smul_zero, expU_zero, one_mul, hUV n hj b ?_ hb₁ hb₂,
        Data.afterStep_self]
      have h := ((ℓ.step σ S.hLR).toDomainSeq.truncate n).mem_layerBonds.1 hb
      rw [DomainSeq.truncate_Ω_of_le le_rfl] at h
      have h' : ∀ x, x ∈ (ℓ.step σ S.hLR).toDomainSeq.Ω (n + 1) → x ∈ (C.r (n + 1) hk).unionSites σ.region := fun x hx ↦ hΩ ▸ hx
      exact (ℓ.step σ S.hLR).toDomainSeq.mem_layerBonds.2
        ⟨h.1, fun h1 ↦ hbs (C.mem_stepBonds.2 (Or.inl (h' _ h1))), fun h1 ↦ hbs (C.mem_stepBonds.2 (Or.inr (h' _ h1)))⟩

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
