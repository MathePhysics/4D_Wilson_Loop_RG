module

public import CoreLean.WilsonLoop.Proof.OperationSpecies

/-!
# Transport in the flat subtraction of the R-operation

The flat part of a new group is its reference value times the transport of the background along
its interval. The transport has norm at most `e^{zσ}` with a small rate `z`. This file pays that
exponential, together with the count of the cubes, out of the size weight `e^{7νσ/4}`.

## Main statements

* `DressedLoopForm.productionSize_le_of_transport`: the production size after subtraction of a
  reference value times a transport of norm at most `e`.
* `TermGroup.operationWeight_exp_mul_le`: the weight of the operation with the transport
  exponential in the size majorant.
* `DressedLoopForm.tsum_operationWeight_le_of_transport`: the sum of the weights of the operation
  after subtraction, from the sum with the weight `e^{7νσ/4}` before subtraction.
* `DressedLoopForm.speciesProduction_le_of_transport` combines this sum with the ordinary
  cross and wrapping estimates.

## Implementation notes

The majorants `A` of the insertion before subtraction and `R` of the reference value are separate
and may be infinite. The sum with the weight `e^{7νσ/4}` and the bound of the transport are
hypotheses here.

## References

Supplement `prop:operation-groups`(iv), `eq:operation-group-size`, `eq:operation-production`.
[WL] `cor:production-bound`, `lem:cross-wrapping`(i).
-/

public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {Λ : ℝ}

/-- The weight of Supplement `eq:operation-production` with the transport exponential `e^{zσ}`,
`z ≤ ν/64`, in the size majorant. The cube count and the transport cost `νσ/64` each, and
`25/16 + 2/64 + 416/2916 < 7/4`. -/
theorem TermGroup.operationWeight_exp_mul_le {hk : k ≤ C.k} (c : DressedLoopConstants Λ)
    (hΛ : 0 < Λ) (S : TermGroup C γ hk → ℝ≥0∞) (W : TermGroup C γ hk) {u z : ℝ} (hu : 0 ≤ u)
    (hz : z ≤ c.ν / 64) (hcard : (#W.2.domain : ℝ) ≤ u * W.2.size)
    (hext : W.extent ≤ 512 * Λ * W.2.size + 3 * boxConstant + 1) :
    W.operationWeight c (fun W ↦ ENNReal.ofReal (Real.exp (z * W.2.size)) * S W) ≤
      ENNReal.ofReal (64 * u / c.ν *
        Real.exp (13 / 8 * extentRate c.ν Λ * (3 * boxConstant + 1))) *
        (ENNReal.ofReal (Real.exp (7 / 4 * c.ν * W.2.size)) * S W) := by
  have hν := c.ν_pos
  have hexp : z * W.2.size ≤ c.ν * W.2.size / 64 := by
    linarith only [mul_le_mul_of_nonneg_right hz W.2.size_nonneg]
  calc W.operationWeight c (fun W ↦ ENNReal.ofReal (Real.exp (z * W.2.size)) * S W)
    _ = ENNReal.ofReal (Real.exp (z * W.2.size)) * W.operationWeight c S := by
      rw [operationWeight, operationWeight, mul_left_comm]
    _ ≤ ENNReal.ofReal (Real.exp (c.ν * W.2.size / 64)) * W.operationWeight c S := by gcongr
    _ ≤ _ := W.operationWeight_le c hΛ S hu hcard hext
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

namespace DressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}

/-- Triangle inequality at the subtraction of a reference value times a transport ([WL]
`cor:production-bound`, `lem:cross-wrapping`(i)). `A` bounds the insertion before subtraction,
`R` the reference value and `e ≥ 1` the transport. For an unsplit insertion take the term zero. -/
theorem productionSize_le_of_transport {F : DressedLoopForm t γ (d := d)}
    {W : TermGroup C γ t.label.ord_le} {A R e : ℝ≥0∞} (he : 1 ≤ e)
    (href : ‖F.subtracted W‖ₑ ≤ R)
    (hsub : ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧ ‖Y‖ₑ ≤ A ∧ ‖T‖ₑ ≤ e * R) :
    F.productionSize W ≤ 2 * (e * (A + R)) := by
  -- The majorant `e A + (e - 1) R` of the insertion leaves room for one further `R`.
  have hsplit : e * A + (e - 1) * R + R = e * (A + R) := by
    rw [add_assoc, ← add_one_mul, tsub_add_cancel_of_le he, mul_add]
  rw [← hsplit]
  refine productionSize_le_twice_of_sub href fun x hx ↦ ?_
  obtain ⟨Y, T, heq, hY, hT⟩ := hsub x hx
  refine ⟨Y, T, heq, (hY.trans (le_mul_of_one_le_left' he)).trans le_self_add, hT.trans ?_⟩
  rw [hsplit]
  exact mul_le_mul' le_rfl le_add_self

/-- **The sum of the operation after the flat subtraction** (Supplement `prop:operation-groups`(iv),
`eq:operation-production`; [WL] `lem:cross-wrapping`(i)). On the groups of `P`, `A` bounds the
insertion before subtraction and `R` its reference value, and the subtracted term is bounded by
`e^{zσ} R` with `z ≤ ν/64`. For nonempty `P` the cube count forces `0 ≤ u`. We assume the bound
on the sum of `A + R` with weight `e^{7νσ/4}` before subtraction, the cube count and extent
bounds, and the insertion, reference and transport estimates (expected from the proof of
`prop:operation-groups`(iv)). -/
theorem tsum_operationWeight_le_of_transport (c : DressedLoopConstants Λ)
    (F : DressedLoopForm t γ (d := d)) (P : Set (TermGroup C γ t.label.ord_le))
    (A R : TermGroup C γ t.label.ord_le → ℝ≥0∞) (u z B : ℝ)
    (hΛ : 0 < Λ) (hzν : z ≤ c.ν / 64)
    (hP : ∀ W ∈ P, (#W.2.domain : ℝ) ≤ u * W.2.size ∧
      W.extent ≤ 512 * Λ * W.2.size + 3 * boxConstant + 1)
    (href : ∀ W ∈ P, ‖F.subtracted W‖ₑ ≤ R W)
    (hsub : ∀ W ∈ P, ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧
      ‖Y‖ₑ ≤ A W ∧ ‖T‖ₑ ≤ ENNReal.ofReal (Real.exp (z * W.2.size)) * R W)
    (hsum : ∑' W, P.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 4 * c.ν * W.2.size)) * (A W + R W)) W ≤
        ENNReal.ofReal B) :
    ∑' W, P.indicator (TermGroup.operationWeight c F.productionSize) W ≤
      ENNReal.ofReal (2 * (64 * u / c.ν *
        Real.exp (13 / 8 * extentRate c.ν Λ * (3 * boxConstant + 1)) * B)) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨W₀, hW₀⟩
  · rw [Set.indicator_empty, tsum_zero]
    exact zero_le
  have hu : 0 ≤ u :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hP W₀ hW₀).1) W₀.2.size_pos
  have hν := c.ν_pos
  have hz : max z 0 ≤ c.ν / 64 := max_le hzν (by positivity)
  refine tsum_operationWeight_le
    (S := fun W ↦ ENNReal.ofReal (Real.exp (max z 0 * W.2.size)) * (A W + R W))
    (fun W hW ↦ productionSize_le_of_transport ?_ (href W hW) ?_) ?_
  · rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    exact mul_nonneg (le_max_right _ _) W.2.size_nonneg
  · intro x hx
    obtain ⟨Y, T, heq, hY, hT⟩ := hsub W hW x hx
    refine ⟨Y, T, heq, hY, hT.trans (mul_le_mul' ?_ le_rfl)⟩
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) W.2.size_nonneg))
  rw [ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul' le_rfl hsum)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  by_cases hW : W ∈ P
  · rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW]
    exact TermGroup.operationWeight_exp_mul_le c hΛ (fun W ↦ A W + R W) W hu hz
      (hP W hW).1 (hP W hW).2
  · rw [Set.indicator_of_notMem hW]
    exact zero_le

/-- Both bounds of [WL] `eq:species-production` at a traversal or cube, allowing the flat
transport to cost `e^{zσ}` for any `z ≤ ν/64`. We assume the bound on the sum of `A + R` with
weight `e^{7νσ/4}` before subtraction, the geometry on `P`, and the insertion, reference and
transport estimates (expected from the proof of Supplement `prop:operation-groups`(iv)).
We also assume the interaction bound of `def:dressed-loop`, the ordinary estimates outside
`P` and smallness after subtraction (expected from [WL] `cor:production-bound` and
`lem:cross-wrapping`(i)). The factor two in `hB` already accounts for subtraction. -/
theorem speciesProduction_le_of_transport
    (c : DressedLoopConstants Λ) (F : DressedLoopForm t γ (d := d))
    (p : (κ × ℕ) ⊕ (C.pi k t.label.ord_le).Idx) (P : Set (TermGroup C γ t.label.ord_le))
    (b νx : ℝ) (D : ℕ∞)
    (A R : TermGroup C γ t.label.ord_le → ℝ≥0∞) (z B : ℝ)
    (hΛ : 0 < Λ) (hb : 0 ≤ b) (hzν : z ≤ c.ν / 64)
    (hB : 2 * (64 * unitConstant Λ / c.ν *
      Real.exp (13 / 8 * extentRate c.ν Λ * (3 * boxConstant + 1)) * B) ≤ b / 2)
    (hν : νx ≤ min (extentRate c.ν Λ) (c.ν / (2 * unitConstant Λ)))
    (hc : c.catt ≤ min (extentRate c.ν Λ / 8) (c.ν / (14 * boxConstant * unitConstant Λ)))
    (hD : ∀ i i', i ≠ i' → ∀ q q', D ≤ dinf ((γ i).get q).site ((γ i').get q').site)
    (hP : ∀ W ∈ P, W ∈ F.groups ∧ W.IsMadeAt p ∧ IsTouchConn W.2.domain ∧
      (#W.2.domain : ℝ) ≤ unitConstant Λ * W.2.size ∧ F.θ W ≤ c.ν * W.2.size / 16)
    (hext : ∀ W ∈ P, W.extent ≤ 512 * Λ * W.2.size + 3 * boxConstant + 1)
    (href : ∀ W ∈ P, ‖F.subtracted W‖ₑ ≤ R W)
    (hsub : ∀ W ∈ P, ∀ x ∈ F.stepSpace, ∃ Y T,
      F.insertion W (x.1.restrict (subset_univ _)) x.2 = Y - T ∧
      ‖Y‖ₑ ≤ A W ∧ ‖T‖ₑ ≤ ENNReal.ofReal (Real.exp (z * W.2.size)) * R W)
    (hsum : ∑' W, P.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (7 / 4 * c.ν * W.2.size)) * (A W + R W)) W ≤
        ENNReal.ofReal B)
    (hx : ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D))
    (hw : ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p ∧ W ∉ P}.indicator
      (F.productionWeight c) W ≤
        ENNReal.ofReal (3 / 2 * b * Real.exp (-(c.catt * C.cellNum k / C.M)))) :
    (∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * expDecay (νx / (C.M * (C.L : ℝ) ^ k)) D) ∧
    (∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W) ≤
      ENNReal.ofReal (2 * b * Real.exp (-(c.catt * C.cellNum k / C.M))) := by
  refine speciesProduction_le_of_productionSize c F p P b νx D _ hΛ hb hB hν hc hD hP ?_ hx hw
  exact tsum_operationWeight_le_of_transport c F P A R (unitConstant Λ) z B hΛ hzν
    (fun W hW ↦ ⟨(hP W hW).2.2.2.1, hext W hW⟩) href hsub hsum

end DressedLoopForm

end CoreLean.WilsonLoop
