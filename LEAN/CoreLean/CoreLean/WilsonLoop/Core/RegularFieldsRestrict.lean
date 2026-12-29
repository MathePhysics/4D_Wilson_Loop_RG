module

public import CoreLean.WilsonLoop.Core.SupportedConfigBridge
public import CoreLean.WilsonLoop.Core.PlaqDevLE

/-!
# The regular fields of a restriction — `def:regular-fields`, `def:support`, `eq:base-setting`

The set `𝔘_W(α)` of the regular fields on a set `W` of fine sites (`regularFields`, Core,
`def:regular-fields`(i) and `def:support`(i)) asks bounds of the plaquettes of `W ∩ Ω_j` and of the
current at the inner bonds of `W` in `Ω_j`.  These read the field on the bonds of `W` only.  So a
field of the torus lies in `𝔘_W(α)` on restriction exactly when the bounds hold for the field
itself, the restriction to a smaller set of a regular field is regular, and a field regular for a
sequence is regular for every sequence with smaller domains.  This is how the Core passes from the
membership of a member of the chain in `𝔘_{W⁺}(α)` for one sequence to the bounds
`eq:base-setting` on `W⁺` for another sequence (the remark after `def:chain-members`: "the domains
of the outer part are contained in those of the cut sequence … the bounds `eq:base-setting` for the
outer part on `W⁺`, with the constant `α`, therefore follow from `U_{1,2} ∈ 𝔘_{W⁺}(α)` for the cut
sequence").  Upstream states these bounds as `WalkLocal.RetainedBaseFieldBounds`, for any
continuation of the field off `W`.

## Main statements

* `CoreLean.WilsonLoop.restrict_mem_regularFields_iff`: the restriction of a field of the torus to
  `W` lies in `𝔘_W(α)` iff the field has the bounds of `𝔘_W(α)`.
* `CoreLean.WilsonLoop.restrict_mem_regularFields_of_subset`: restriction to a smaller set.
* `CoreLean.WilsonLoop.regularFields_subset_of_Ω_subset`: `𝔘_W(α)` of a sequence lies in that of
  every sequence with smaller domains.
* `CoreLean.WilsonLoop.retainedBaseFieldBounds_extend_iff`: for `α ≥ 0`, a field on `W`, continued
  by any background, has upstream's bounds `RetainedBaseFieldBounds` on (the transport of) `W` iff
  it lies in `𝔘_W(α)`; `retainedBaseFieldBounds_iff_restrict_mem_regularFields` is the form for a
  field of the torus.

## References

* Core, `def:regular-fields`(i), `def:support`(i), `lem:base-setting` (`eq:base-setting`), the
  remark after `def:chain-members`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open LatticePaths SupportCont BlockHolonomies RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {hG : G.LieInput} {α : ℝ}

/-- **The restriction of a field of the torus to `W` lies in `𝔘_W(α)` iff the field has the bounds
of `𝔘_W(α)`** (Core, `def:regular-fields`(i), `def:support`(i)): the plaquettes of `W ∩ Ω_j` and
the current at the inner bonds of `W` read the field on the bonds of `W` only
(`SupportField.plaqDev_extend_congr`, `SupportField.current_extend_congr`). -/
theorem restrict_mem_regularFields_iff (V : GField G S.size) :
    SupportField.restrict W V ∈ regularFields D W hG α ↔
      D.PlaqDevLE W α V ∧
      (∀ j ≤ S.k, ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
        ‖current (S.spacing 0 : ℂ) hG V.toConfig b.1 b.2‖ ≤ α / S.spacing j ^ 3) := by
  refine and_congr (forall₂_congr fun j _ ↦ forall₂_congr fun p hp ↦ ?_)
    (forall₂_congr fun j _ ↦ forall₂_congr fun b hb ↦ ?_)
  · rw [SupportField.plaqDev_extend_congr 1 V _ (plaquettesIn_mono inter_subset_left hp),
      SupportField.extend_restrict]
  · rw [SupportField.current_extend_congr _ hG 1 V _ hb, SupportField.extend_restrict]

/-- **A field on `W` lies in `𝔘_W(α)` iff its continuation by any background has the bounds of
`𝔘_W(α)`** (Core, `def:regular-fields`(i), `def:support`(i): the bounds read the field on the bonds
of `W` only; `restrict_mem_regularFields_iff`). -/
theorem mem_regularFields_iff_extend (U : SupportField G W) (B : GField G S.size) :
    U ∈ regularFields D W hG α ↔
      D.PlaqDevLE W α (U.extend B) ∧
      (∀ j ≤ S.k, ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
        ‖current (S.spacing 0 : ℂ) hG (U.extend B).toConfig b.1 b.2‖ ≤ α / S.spacing j ^ 3) := by
  rw [← restrict_mem_regularFields_iff, SupportField.restrict_extend]

/-- **The restriction of a regular field to a smaller set is regular** (Core, `def:support`(i)):
the plaquettes of `W' ∩ Ω_j` are plaquettes of `W ∩ Ω_j`, and the inner bonds of `W'` are inner
bonds of `W`.  Upstream's `RetainedVariational.retained_comparison_restrict_regular` is the same
statement for its supported configurations (with smaller domains at once). -/
theorem restrict_mem_regularFields_of_subset (hW : W' ⊆ W) {V : GField G S.size}
    (hV : SupportField.restrict W V ∈ regularFields D W hG α) :
    SupportField.restrict W' V ∈ regularFields D W' hG α := by
  rw [restrict_mem_regularFields_iff] at hV ⊢
  exact ⟨hV.1.mono (fun _ ↦ subset_rfl) hW le_rfl,
    fun j hj b hb ↦ hV.2 j hj b (innerBondsIn_mono hW hb)⟩

/-- **The restriction of a regular field on `W`, continued by any background, to a smaller set is
regular** (`restrict_mem_regularFields_of_subset`). -/
theorem SupportField.restrict_extend_mem_regularFields (hW : W' ⊆ W) {U : SupportField G W}
    (hU : U ∈ regularFields D W hG α) (B : GField G S.size) :
    SupportField.restrict W' (U.extend B) ∈ regularFields D W' hG α :=
  restrict_mem_regularFields_of_subset hW (by rwa [SupportField.restrict_extend])

/-- **`𝔘_W(α)` of a sequence lies in `𝔘_W(α)` of every sequence with smaller domains** (Core, the
remark after `def:chain-members`): the bounds at a point of `Ω'_j ⊆ Ω_j` are those of the index
`j` for both sequences.  `RetainedGauge.RegularField.of_Ω_subset` is the same statement for
upstream's regular fields of the torus. -/
theorem regularFields_subset_of_Ω_subset {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ}
    {D' : DomainSeq S e' he' R'} (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) :
    regularFields D W hG α ⊆ regularFields D' W hG α :=
  fun _ hU ↦
    ⟨DomainSeq.PlaqDevLE.mono (D := D) (D' := D') hU.1 hΩ subset_rfl le_rfl,
    fun j hj b hb hbj ↦ hU.2 j hj b hb (bondsIn_mono (hΩ j) hbj)⟩

/-! ### Upstream's bounds `eq:base-setting` -/

variable [NeZero R]

/-- **A field on `W` continued by any background has upstream's bounds `eq:base-setting` on `W`
iff it lies in `𝔘_W(α)`**, for `α ≥ 0` (Core, `lem:base-setting`, `def:support`(i)): upstream's
`RetainedBaseFieldBounds` on the transport of `W` reads the plaquettes with corners in `W` and the
current at the bonds whose six plaquettes lie in `W`, hence the field on the bonds of `W` only; for
the continuation by `1` it is `𝔘_W(α)` (`supportedRegularField_toSupported_iff`). -/
theorem retainedBaseFieldBounds_extend_iff (hα : 0 ≤ α) (U : SupportField G W)
    (B : GField G S.size) :
    WalkLocal.RetainedBaseFieldBounds hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        ((U.extend B).toConfig.cast D.size_eq_N0) α ↔ U ∈ regularFields D W hG α := by
  rw [← supportedRegularField_toSupported_iff hG α U hα, SupportedRegularField,
    SupportField.supportedConfigValue_toSupported]
  simp only [SupportField.toSupported_mem, implies_true, true_and]
  refine forall₂_congr fun j _ ↦ and_congr ?_ ?_
  · rw [D.image_cast_inter_toDomSeq_Ω, plaqBoundHS_cast_iff, plaqBoundHS_cast_iff]
    refine forall₃_congr fun μ ν x ↦ imp_congr_right fun hx ↦ ?_
    rw [plaq_congr_of_bondsIn (SupportField.eqOnBondsIn_extend B 1 U)
      ((plaqIn_coe_iff.1 hx).trans inter_subset_left)]
  · refine forall_congr' fun μ ↦ ?_
    rw [Site.forall_cast D.size_eq_N0, Site.forall_cast D.size_eq_N0]
    refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun hx ↦ ?_
    rw [six_plaqIn_image_cast, six_plaqIn_coe_iff] at hx
    rw [current_cast, current_cast, SupportField.current_extend_congr _ hG B 1 U hx]

/-- **A field of the torus has upstream's bounds `eq:base-setting` on `W` iff its restriction lies
in `𝔘_W(α)`**, for `α ≥ 0` (`retainedBaseFieldBounds_extend_iff`). -/
theorem retainedBaseFieldBounds_iff_restrict_mem_regularFields (hα : 0 ≤ α)
    (V : GField G S.size) :
    WalkLocal.RetainedBaseFieldBounds hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
        (V.toConfig.cast D.size_eq_N0) α ↔ SupportField.restrict W V ∈ regularFields D W hG α := by
  conv_lhs => rw [← SupportField.extend_restrict (D := W) V]
  exact retainedBaseFieldBounds_extend_iff hα _ V

end WilsonLoop

end CoreLean
