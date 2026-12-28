module

public import CoreLean.SupportActionDifference
public import CoreLean.WilsonLoop.Core.StepOldBackground
public import CoreLean.WilsonLoop.Core.StepGaussianWeight
public import CoreLean.WilsonLoop.Core.CellCentreDistance

@[expose] public section

/-!
# The difference of the actions of the two backgrounds of a step

Core (`BALABAN_CORE.tex`), the proof of `lem:step-term` with `prop:action-fluctuation`: the backgrounds `U_n(A)` and `U_{n+1}` of a step are both equal to
the datum `V₀` on the bonds which do not meet `Ω_1`. So the difference of their actions on the torus is the difference of the actions on the support `W`.

* `DomainSeq.extend_eq_background_of_fieldsWithData`: a field with the data `V` is `V₀` on the bonds which do not meet `Ω_1`.
* `HistoryTests.BoundaryChangeStep.action_oldBackground_sub`: the difference of the actions.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace
open Lattices SequenceAverages SeqDom RetainedVariational Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A field with the data `V` on a support, continued by `V₀`, is `V₀` on the bonds which do not meet `Ω_1`** (Core, `def:support`(ii)): these are bonds
of the layer `Γ_0`, at which the average of the order `0` is the field. -/
theorem DomainSeq.extend_eq_background_of_fieldsWithData {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {r : ℝ}
    (hr : G.IsLogRadius r) {W : Finset (Site S.size)} {V : Data G S} {X : SupportField G W} (hX : X ∈ fieldsWithData hr D W V) {μ : Fin 4}
    {x : Site S.size} (h₁ : x ∉ D.Ω 1) (h₂ : x + unit _ μ ∉ D.Ω 1) : X.extend V.background μ x = V.background μ x := by
  by_cases hb : (μ, x) ∈ bondsIn W
  swap
  · exact SupportField.extend_of_notMem _ _ hb
  have hbW := mem_bondsIn.1 hb
  have e₁ := S.centre_cells_zero_cast x
  have e₂ := S.centre_cells_zero_cast_add_unit x μ
  have hL : (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) := D.mem_layerBonds.2
    ⟨Or.inl (by rw [D.Ω_zero]; exact mem_univ _), fun h ↦ h₁ ((congrArg (· ∈ D.Ω 1) e₁).mp h), fun h ↦ h₂ ((congrArg (· ∈ D.Ω 1) e₂).mp h)⟩
  have h := hX 0 (Nat.zero_le _) _ hL ((congrArg (· ∈ W) e₁).mpr hbW.1) ((congrArg (· ∈ W) e₂).mpr hbW.2)
  have h0 := Scales.fieldAverage_zero_apply S hr (Nat.zero_le _) S.cellNum_zero (X.extend V.background) μ (x.cast S.cellNum_zero.symm)
  rw [Site.cast_cast_symm] at h0
  have h2 : V.background μ ((x.cast S.cellNum_zero.symm).cast S.cellNum_zero) = V 0 μ (x.cast S.cellNum_zero.symm) := GField.cast_apply_cast ..
  rw [Site.cast_cast_symm] at h2
  exact h0.symm.trans (h.trans h2.symm)

namespace HistoryTests.BoundaryChangeStep

variable [NeZero N] {C : CubeSystem} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  (S : H.BoundaryChangeStep eM₁ R₂ σ)

omit [NeZero N] in
/-- **The two backgrounds of a step agree on the bonds which do not meet `Ω_1`**: both are the datum `V₀` there. -/
theorem oldBackground_eq_background_of_notMem {A : S.unitBonds → LieSpace S.P.hG} (hW : n ≠ 0 → S.W.sites = ℓ.supportPlus)
    (hUV : SupportField.restrict S.W.sites S.background ∈
      fieldsWithData H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites (Data.afterStep H.cubeTest.hr n hk S.V S.Vn))
    (hX : SupportField.restrict S.W.sites (S.oldBackground A) ∈ fieldsWithData H.cubeTest.hr ℓ.toDomainSeq S.W.sites (S.fieldData A))
    {μ : Fin 4} {x : Site C.size} (h₁ : x ∉ (ℓ.step σ S.hLR).toDomainSeq.Ω 1) (h₂ : x + unit _ μ ∉ (ℓ.step σ S.hLR).toDomainSeq.Ω 1) :
    S.oldBackground A μ x = S.background μ x := by
  have hbg : (SupportField.restrict S.W.sites S.background).extend (Data.afterStep H.cubeTest.hr n hk S.V S.Vn).background = S.background := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend]
  have h := DomainSeq.extend_eq_background_of_fieldsWithData _ H.cubeTest.hr hUV h₁ h₂
  rw [hbg] at h
  rw [h]
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = (C.r 1 hk).unionSites σ.region := by
      rw [ℓ.toDomainSeq_step_Ω S.hLR σ]
      exact Function.update_self ..
    have hb : (μ, x.cast C.cellNum_zero.symm) ∉ C.stepBonds hk σ.region := fun hb ↦ (C.mem_stepBonds.1 hb).elim
      (fun h ↦ h₁ (hΩ ▸ (congrArg (· ∈ (C.r 1 hk).unionSites σ.region) (C.centre_cells_zero_cast x)).mp h))
      fun h ↦ h₂ (hΩ ▸ (congrArg (· ∈ (C.r 1 hk).unionSites σ.region) (C.centre_cells_zero_cast_add_unit x μ)).mp h)
    rw [oldBackground, Label.backgroundField_of_ord_eq_zero _ _ rfl, Data.background, Data.background, S.fieldData_self A, Data.afterStep_self,
      GField.cast_apply_eq, GField.cast_apply_eq]
    exact H.stepField_apply_of_notMem (b := (μ, x.cast C.cellNum_zero.symm)) hb
  · have hΩ : (ℓ.step σ S.hLR).toDomainSeq.Ω 1 = ℓ.toDomainSeq.Ω 1 := by
      rw [ℓ.toDomainSeq_step_Ω S.hLR σ]
      exact Function.update_of_ne (by omega) ..
    rw [hΩ] at h₁ h₂
    have hold : (SupportField.restrict S.W.sites (S.oldBackground A)).extend (S.fieldData A).background = S.oldBackground A := by
      rw [hW hn, oldBackground, Label.backgroundField, SupportField.restrict_extend]
    have h' := DomainSeq.extend_eq_background_of_fieldsWithData _ H.cubeTest.hr hX h₁ h₂
    rw [hold] at h'
    rw [h', Data.background, Data.background, S.fieldData_of_ne A (Ne.symm hn), Data.afterStep_of_lt (Nat.pos_of_ne_zero hn)]

/-- **The difference of the actions of the two backgrounds is the difference on the support** (Core, the proof of `lem:step-term`,
`prop:action-fluctuation`), with the background `U_{n+1}` on the support, continued by the trivial field. -/
theorem action_oldBackground_sub {A : S.unitBonds → LieSpace S.P.hG} (hR₂ : 2 ≤ R₂) (h : ∀ (μ : Fin 4) (x : Site C.size),
      x ∉ (ℓ.step σ S.hLR).toDomainSeq.Ω 1 → x + unit _ μ ∉ (ℓ.step σ S.hLR).toDomainSeq.Ω 1 → S.oldBackground A μ x = S.background μ x) :
    action (S.oldBackground A).toConfig - action S.background.toConfig =
      actionOn (ℓ.step σ S.hLR).toDomainSeq.toSeqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
          ((S.oldBackground A).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) -
        actionOn (ℓ.step σ S.hLR).toDomainSeq.toSeqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
          (S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) := by
  set D := (ℓ.step σ S.hLR).toDomainSeq with hD
  have hsub : actionOn D.toSeqDom (Site.cast D.size_eq_N0 '' (S.W.sites : Set (Site C.size))) (S.supportBackground.toConfig.cast D.size_eq_N0) =
      actionOn D.toSeqDom (Site.cast D.size_eq_N0 '' (S.W.sites : Set (Site C.size))) (S.background.toConfig.cast D.size_eq_N0) := by
    refine actionOn_congr _ ?_
    rw [← SupportField.toSupported_restrict, ← SupportField.toSupported_restrict, supportBackground, SupportField.restrict_extend]
  rw [hsub, ← action_cast D.size_eq_N0, ← action_cast D.size_eq_N0]
  refine action_sub_eq_actionOn_sub D.toSeqDom (D := Site.cast D.size_eq_N0 '' {x | ∃ y ∈ D.Ω 1, dinf x y ≤ 1})
    ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)) ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)) ?_ ?_
  · rintro x _ ⟨y, ⟨z, hz, hyz⟩, rfl⟩ hd
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    refine ⟨x, S.W.mem_of_dinf_le_two_mul (hR₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))) hz ?_, rfl⟩
    rw [D.ef_eq_emb, D.ef_eq_emb, Site.cast_cast, Site.cast_cast, Site.cast_rfl, Site.cast_rfl, D.sp_toSeqDom] at hd
    have h3 : (dinf x y : ℝ) ≤ 3 := le_of_mul_le_mul_right ((Scales.dist_emb x y).symm.trans_le hd) (C.spacing_pos 0)
    have h4 : dinf x y ≤ 3 := by exact_mod_cast h3
    have := dinf_triangle x y z
    have := C.three_le_L
    omega
  · intro μ x hx
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    rw [Config.cast_apply_cast, Config.cast_apply_cast, GField.toConfig_apply, GField.toConfig_apply, h μ x ?_ ?_]
    · refine fun h1 ↦ hx ⟨⟨x, ⟨x, h1, by simp⟩, rfl⟩, ⟨x + unit _ μ, ⟨x, h1, dinf_add_unit x μ⟩, Site.cast_add_unit ..⟩⟩
    · refine fun h1 ↦ hx ⟨⟨x, ⟨x + unit _ μ, h1, (dinf_comm _ _).trans_le (dinf_add_unit x μ)⟩, rfl⟩, ⟨x + unit _ μ, ⟨x + unit _ μ, h1, by simp⟩, Site.cast_add_unit ..⟩⟩

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
