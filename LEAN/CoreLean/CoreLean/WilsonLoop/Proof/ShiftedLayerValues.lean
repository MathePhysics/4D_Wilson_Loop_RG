module

import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.ConstraintLocality
import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.TwoRunSequence
public import CoreLean.WilsonLoop.Proof.YoungLayerMesh

/-!
# The blocking artefact at a minimum with prescribed layer values

The data of the two runs in Supplement `def:equal-data` are specified on the determining
bonds. In Lean each run carries a field at every order. On the whole torus the values on
those bonds suffice to apply the second bound of `eq:two-minima` to the given minimum of
run B, even when its data differ elsewhere from the shift of the data of run A.

## Main statements

* `DomainSeq.IsShift.eqOnLayers_shift_iff` identifies the bonds to compare across the shift.
* `DomainSeq.IsShift.isRegularData_iff_of_layer_values` transfers regularity with the same
  constant, as needed for `MinimalOrbit.mem_regularFields_of_isMinimal`.
* `DomainSeq.IsShift.isMinimal_shift_and_average_mem` preserves the minimum on run B and
  shows that its first average has the prescribed data of run A.
* `Label.exists_norm_action_average_sub_le_of_layer_values` bounds the action difference
  between this average and the original field by a multiple of the layer sum.

## Implementation notes

The extra layer of run B is empty. The field there is arbitrary, as is the background
used to extend a field on the whole torus. Only the regularity transfer needs the
separation bound of Core `def:regular-data`.

At the cut the comparison is made after completing and aligning the data, as in the
proof of Supplement `eq:cut-equal`. The shift of the domains alone says nothing about
their values. The results here concern the whole torus in `prop:two-run-stopping`.

## References

* Supplement `def:equal-data`, `prop:two-minima`, `eq:cut-equal`, `prop:two-run-stopping`.
* Core `def:regular-fields`, `def:regular-data`, `def:minimal`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

namespace DomainSeq.IsShift

variable {N : ℕ} {G : GaugeGroup N} {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S'.mT} {R R' : ℕ} {h : S.IsShift S'}
  {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}

/-- On the torus, agreement with the shifted data on the layers of run B is equivalent
to equality on each bond of layer `j` of run A at order `j + 1` of run B (Supplement
`def:equal-data`). This includes order one of run B even when `S.k = 0`. -/
theorem eqOnLayers_shift_iff (hD : D.IsShift h D') (V : Data G S) (V' : Data G S')
    (X : GField G (S'.cellNum 0)) :
    V'.EqOnLayers D' univ (V.shift h X) ↔
      ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
        V' (j + 1) b.1 (b.2.cast (h.cellNum_succ j).symm) = V j b.1 b.2 := by
  constructor
  · rintro H j hj ⟨μ, y⟩ hb
    have hj' := h.succ_le_k_iff.2 hj
    have heq := H.layer (j + 1) hj' _ ((hD.cast_mem_layerBonds_succ_iff hj hj').2 hb)
      (mem_univ _) (mem_univ _)
    rwa [Data.shift_succ, GField.cast_apply_cast] at heq
  · intro H
    constructor
    rintro (_ | j) hj' ⟨μ, y⟩ hb _ _
    · simp [hD.layerBonds_zero] at hb
    · have hj := h.succ_le_k_iff.1 hj'
      obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_succ j).symm y
      rw [Data.shift_succ, GField.cast_apply_cast]
      exact H j hj _ ((hD.cast_mem_layerBonds_succ_iff hj hj').1 hb)

/-- The first fact after Supplement `def:equal-data` for data agreeing on the shared
layer bonds. The separation in Core `def:regular-data` is needed on run B to read the
missing sides of data plaquettes from these bonds. -/
theorem isRegularData_iff_of_layer_values [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} (hD : D.IsShift h D') {V : Data G S} {V' : Data G S'}
    (heq : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      V' (j + 1) b.1 (b.2.cast (h.cellNum_succ j).symm) = V j b.1 b.2)
    (hRM : 2 * S'.L ≤ R' * S'.L ^ e') {ε : ℝ} :
    IsRegularData hr D' univ V' ε ↔ IsRegularData hr D univ V ε := by
  have hlayers := (hD.eqOnLayers_shift_iff V V' 1).2 heq
  exact (hlayers.isRegularData_iff_of_univ hRM).trans (hD.isRegularData_shift_univ_iff hr 1 V)

/-- For equal layer values, a whole-torus minimum of run B (Core `def:minimal`) remains
minimal for the shifted data with any finest field `X`. Its first average satisfies the
constraints of run A (Supplement `def:equal-data`), the starting point for the gap in
`prop:two-minima`. No minimality of the average is asserted. -/
theorem isMinimal_shift_and_average_mem [CompactSpace G.carrier] {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {α : ℝ} (hD : D.IsShift h D')
    {V : Data G S} {V' : Data G S'}
    (heq : ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj,
      V' (j + 1) b.1 (b.2.cast (h.cellNum_succ j).symm) = V j b.1 b.2)
    {U : SupportField G univ} (hm : IsMinimal hr D' univ hG α V' U)
    (X : GField G (S'.cellNum 0)) (B : GField G S'.size) :
    IsMinimal hr D' univ hG α (V.shift h X) U ∧
    SupportField.restrict univ (h.average hr (U.extend B)) ∈ fieldsWithData hr D univ V := by
  have hlayers := (hD.eqOnLayers_shift_iff V V' X).2 heq
  have hfields := D'.containsLayerBlocks_univ.fieldsWithData_congr (hr := hr) hlayers
  have hmin := (isMinimal_congr hfields U).1 hm
  exact ⟨hmin, (hD.mem_fieldsWithData_shift_iff hr X V).1 hmin.1.2⟩

end DomainSeq.IsShift

/-- The blocking artefact of Supplement `prop:two-minima` at the given whole-torus
minimum of run B. The exponent `β` here is `β₀` of `eq:two-minima`. The coefficient
for the action comparison in `prop:two-run-stopping` is `B * ε ^ 2`.

Agreement on the determining bonds is assumed here (expected after completing the data
as in `eq:cut-equal`). The B minimum and the equal-data bounds at the chosen minimiser
constants are assumed here (expected from `def:equal-data` and Core `thm:minimiser`).
The threshold on `K.eM₁` precedes the choice of `K`, which then fixes the smallness
threshold and the bound uniformly over labels and fields.

Run B's domain sequence has separation `R = 27` and any block exponent `e'` equal to run
A's `C.eM`. The equality is a hypothesis, so that the matched labels of two runs apply,
whose exponents agree only propositionally (`CubeSystem.IsShift.eM_eq`). -/
theorem Label.exists_norm_action_average_sub_le_of_layer_values
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (hL : 5 ≤ L) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ m₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → m₀ ≤ K.eM₁ →
      ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
      ∀ {C : CubeSystem} {n : ℕ} (d : Label C n) {S' : Scales}
        {h : C.toScales.IsShift S'} {e' : ℕ} {he' : e' ≤ S'.mT} {D' : DomainSeq S' e' he' 27},
      e' = C.eM → d.toDomainSeq.IsShift h D' →
      ∀ {V : Data G C.toScales} {ε : ℝ}, K.EqualData hr d.toDomainSeq V ε → ε ≤ c →
      ∀ {V' : Data G S'} (U : GField G S'.size),
        (∀ j (hj : j ≤ C.k), ∀ b ∈ d.toDomainSeq.layerBonds j hj,
          V' (j + 1) b.1 (b.2.cast (h.cellNum_succ j).symm) = V j b.1 b.2) →
        IsMinimal hr D' univ hG K.a₀v V' (SupportField.restrict univ U) →
        ‖action (h.average hr U).toConfig - action U.toConfig‖ ≤
          B * ε ^ 2 * d.layerMeshSum β := by
  obtain ⟨m₀, H⟩ := exists_norm_action_average_sub_le_of_isMinimal hr hG hL hβ hβ₁
  refine ⟨m₀, fun K hK hm ↦ ?_⟩
  obtain ⟨c, B, hc, hB, hart⟩ := H K hK hm
  refine ⟨c, B, hc, hB, ?_⟩
  intro C n d S' h e' he' D' hee hD V ε E hε V' U heq hmin
  subst hee
  have hshift := (hD.isMinimal_shift_and_average_mem heq hmin 1 1).1
  simpa only [SupportField.extend_restrict_univ, Label.layerMeshSum] using hart hD E hε 1 hshift

end CoreLean.WilsonLoop
