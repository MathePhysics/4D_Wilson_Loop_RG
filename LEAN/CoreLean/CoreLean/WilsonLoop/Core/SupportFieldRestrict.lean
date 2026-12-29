module

public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# Restrictions of fields given on a set of bonds

A field on the bonds of a set `X` restricts to the bonds of a smaller set `Y` through a background,
`SupportField.restrict Y (U.extend 1)` (`Core/RegularFields.lean`).  This file compares the
continuations of the restriction and of the field, and restricts the regular fields `𝔘_X(α)` of the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:regular-fields`(i), `def:support`(i)).

## Main statements

* `CoreLean.WilsonLoop.SupportField.eqOnBondsIn_toConfig_extend_restrict`: the restriction of a
  gauge field to `Y`, continued by any background, agrees with it on the bonds of `Y`.
* `CoreLean.WilsonLoop.SupportField.eqOnBondsIn_of_toSupported_eq`: a field on `Y` which is the
  restriction of a configuration of upstream's torus agrees with it on the bonds of `Y`.
* `CoreLean.WilsonLoop.SupportField.restrict_mem_regularFields`: the restriction of a field of
  `𝔘_X(α)` to a set `Y ⊆ X` lies in `𝔘_Y(α)`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.SupportField

variable {N : ℕ} {G : GaugeGroup N}

/-- **The restriction of a gauge field to `Y`, continued by a background, agrees with the field on
the bonds of `Y`.** -/
theorem eqOnBondsIn_toConfig_extend_restrict {n : ℕ} [NeZero n] (Y : Finset (Site n))
    (V B : GField G n) :
    EqOnBondsIn Y ((SupportField.restrict Y V).extend B).toConfig V.toConfig :=
  fun _ hb ↦ congrArg Subtype.val (SupportField.extend_of_mem B _ hb)

/-- **A field on `Y` which is the restriction of a configuration of upstream's torus** agrees with
this configuration on the bonds of `Y` (Core, `def:support`); `toSupported_restrict` is the case of
a restriction. -/
theorem eqOnBondsIn_of_toSupported_eq {n : ℕ} [NeZero n] {S' : Lattices.SeqDom}
    {h : n = SequenceAverages.N0 S'} {Y : Finset (Site n)} {U : SupportField G Y}
    {F : Config N (SequenceAverages.N0 S')}
    (hU : U.toSupported S' h =
      RetainedVariational.restrictSupport S' (Site.cast h '' (Y : Set (Site n))) F)
    (B : GField G n) : EqOnBondsIn Y (U.extend B).toConfig (F.cast h.symm) := fun b hb ↦ by
  have h' := congrFun hU (bondsInEquiv S' h Y ⟨b, hb⟩)
  rw [toSupported_bondsInEquiv] at h'
  rw [GField.toConfig_apply, extend_of_mem B U hb, h']
  exact (Config.cast_apply_cast h.symm F b.1 (b.2.cast h)).symm.trans
    (congrArg _ (Site.cast_cast_symm h.symm b.2))

/-- **The restriction of a regular field is regular** (Core, `def:regular-fields`(i),
`def:support`(i)): the conditions of `𝔘_Y(α)` are conditions of `𝔘_X(α)` for `Y ⊆ X`. -/
theorem restrict_mem_regularFields {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {X Y : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}
    {U : SupportField G X} (hU : U ∈ regularFields D X hG α) (hY : Y ⊆ X) :
    SupportField.restrict Y (U.extend 1) ∈ regularFields D Y hG α := by
  refine ⟨fun j hj p hp ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · rw [plaqDev_extend_congr 1 (U.extend 1) _ (plaquettesIn_mono inter_subset_left hp),
      extend_restrict]
    exact hU.1 j hj p (plaquettesIn_mono (inter_subset_inter_right hY) hp)
  · rw [current_congr_of_eqOnBondsIn _ hG (eqOnBondsIn_toConfig_extend_restrict Y _ 1) hb]
    exact hU.2 j hj b (innerBondsIn_mono hY hb) hbj

end CoreLean.WilsonLoop.SupportField
