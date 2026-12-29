module

public import CoreLean.WilsonLoop.Core.FreeDataActionOnBonds
public import CoreLean.WilsonLoop.Core.HolomorphicRemainder
public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Lattice.ConfigMove

/-!
# The quadratic tail on the polydisc of the data of a label

## Main definitions

* `CoreLean.WilsonLoop.Label.OuterCoordinates` is the space of `𝔠` on the outer bonds.
* `CoreLean.WilsonLoop.Label.IsSmallOld.OrderCoordinates` is the space of the variables
  `x = (B', (g_j B_j)_j)` on the box bonds and the stars of the stages.

## Main statements

In the namespace `CoreLean.WilsonLoop.Label.IsSmallOld`:
* `isNearRealFields_and_analyticAt` gives the hypotheses on the family of fields in
  `HasSupportMovedMinimiser.exists_labelData_complex_analytic` throughout the closed polydisc.
* `norm_quadraticTail_sub_zero_le` is Core `cor:label-data-orders`(ii).

## Implementation notes

The centre of the box field and of the stage coordinates is zero.  The product of two open
balls of radius `r_⋄` is then exactly the polydisc of the Core in the scaled variables.  All
norms are supremum norms of matrix operator norms.  The fields are extended by zero off their
bonds only when supplying the arguments of `IsNearRealFields`.  Scaling by `g_j` respects the
line `t ↦ t • x` along which the first derivative is evaluated.

## References

* Core, `cor:label-data-orders`(ii), `lem:label-data-complex`, `def:label-data`.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open GaugeGroup AverageHolo

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hG : G.LieInput}

section Coordinates

variable (ℓ P X hG)

/-- The exponents `𝔠` on the outer bonds in `X` (Core, `lem:label-data-complex`). -/
abbrev OuterCoordinates :=
  C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X) →
    G.lieCSubmodule hG

/-- The scaled forms `g_j B_j` on `D*_j`, for `h ≤ j < n` (Core, `lem:label-data-complex`). -/
abbrev ComplexStageCoordinates :=
  (j : Finset.Ico (P.oldOrder n) n) →
    (ℓ.stageCoordinateSets P X j (Finset.mem_Ico.mp j.2).2).starBonds → G.lieCSubmodule hG

end Coordinates

/-- The averages `e^{i𝔠} V`, unchanged off the outer bonds (Core, `lem:label-data-complex`). -/
def OuterCoordinates.move (c : ℓ.OuterCoordinates P X hG) (V : GField G (C.cellNum n)) :
    Config N (C.cellNum n) :=
  moveC V.toConfig (fun μ y ↦ extendLieC hG _ c (μ, y))

@[simp] theorem OuterCoordinates.move_zero (V : GField G (C.cellNum n)) :
    (0 : ℓ.OuterCoordinates P X hG).move V = V.toConfig := by
  rw [OuterCoordinates.move, map_zero]
  exact moveC_zero _

/-- Extend the stage coordinates by zero to the forms of `def:label-data`. -/
def ComplexStageCoordinates.toForms (A : ℓ.ComplexStageCoordinates P X hG) :
    StageForms N C n P := fun m hm μ y ↦
  extendLieC hG _ (A ⟨P.oldOrder n + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hm⟩⟩) (μ, y)

@[simp] theorem ComplexStageCoordinates.toForms_zero (m : ℕ) (hm : P.oldOrder n + m < n) :
    (0 : ℓ.ComplexStageCoordinates P X hG).toForms m hm = 0 := by
  funext μ y
  simp [ComplexStageCoordinates.toForms]

/-- Extending the coordinates of a stage by zero preserves their bound
(Core, `lem:label-data-complex`). -/
theorem ComplexStageCoordinates.norm_toForms_le (A : ℓ.ComplexStageCoordinates P X hG)
    (m : ℕ) (hm : P.oldOrder n + m < n) : ‖A.toForms m hm‖ ≤ ‖A‖ := by
  let j : Finset.Ico (P.oldOrder n) n :=
    ⟨P.oldOrder n + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hm⟩⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun μ ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun y ↦ ?_
  exact (norm_le_pi_norm (extendLieC hG _ (A j)) (μ, y)).trans
    ((norm_extendLieC_le _).trans (norm_le_pi_norm A j))

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}

private theorem analyticAt_extendLieC_form {k : ℕ} [NeZero k] {s : Finset (Fin 4 × Site k)}
    {A : E → ↥s → G.lieCSubmodule hG} (hA : AnalyticAt ℂ A p) :
    AnalyticAt ℂ (fun q ↦ fun μ y ↦ extendLieC hG s (A q) (μ, y)) p := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun y ↦ ?_
  exact analyticAt_pi_iff.1 (((extendLieC hG s).analyticAt _).comp hA) (μ, y)

/-- The outer averages of `lem:label-data-complex` are analytic in the exponents. -/
theorem OuterCoordinates.analyticAt_move {c : E → ℓ.OuterCoordinates P X hG}
    (hc : AnalyticAt ℂ c p) (V : GField G (C.cellNum n)) (b : Fin 4 × Site (C.cellNum n)) :
    AnalyticAt ℂ (fun q ↦ ((c q).move V b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) p :=
  analyticAt_moveC_apply (U := fun _ ↦ V.toConfig) (fun _ _ ↦ analyticAt_const)
    (analyticAt_extendLieC_form hc) b.1 b.2

/-- Each stage form of `lem:label-data-complex` is analytic in the scaled coordinates. -/
theorem ComplexStageCoordinates.analyticAt_toForms {A : E → ℓ.ComplexStageCoordinates P X hG}
    (hA : AnalyticAt ℂ A p) (m : ℕ) (hm : P.oldOrder n + m < n) :
    AnalyticAt ℂ (fun q ↦ (A q).toForms m hm) p :=
  analyticAt_extendLieC_form (analyticAt_pi_iff.1 hA
    ⟨P.oldOrder n + m, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hm⟩⟩)

end Analytic

namespace IsSmallOld

variable {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}

section Coordinates

variable (hX hL)

/-- The rows `B'` on the bonds of `𝐁₀` (Core, `def:label-data`). -/
abbrev BoxCoordinates (hG : G.LieInput) :=
  (i : Fin (C.k + 1)) → hX.boxBonds hL i (Nat.le_of_lt_succ i.isLt) → G.lieCSubmodule hG

/-- The variables in which the constant and linear terms are removed in
Core `cor:label-data-orders`(ii), with the maximum of the box and stage norms. -/
abbrev OrderCoordinates (hG : G.LieInput) :=
  hX.BoxCoordinates hL hG × ℓ.ComplexStageCoordinates P X hG

end Coordinates

/-- The field `B'` of `def:label-data`, extended by zero off the box bonds. -/
def BoxCoordinates.toField (B : hX.BoxCoordinates hL hG) (i : ℕ) :
    Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ :=
  if hi : i ≤ C.k then extendLieC hG _ (B ⟨i, Nat.lt_succ_of_le hi⟩) else 0

@[simp] theorem BoxCoordinates.toField_zero :
    (0 : hX.BoxCoordinates hL hG).toField = 0 := by
  funext i
  simp [BoxCoordinates.toField]

/-- The box field of `lem:label-data-complex` is analytic in its rows. -/
theorem BoxCoordinates.analyticAt_toField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E} {B : E → hX.BoxCoordinates hL hG} (hB : AnalyticAt ℂ B p) (i : ℕ) (hi : i ≤ C.k) :
    AnalyticAt ℂ (fun q ↦ (B q).toField i) p := by
  simp only [BoxCoordinates.toField, dite_eq_left hi]
  exact ((extendLieC hG (hX.boxBonds hL i hi)).analyticAt _).comp
    (analyticAt_pi_iff.1 hB ⟨i, Nat.lt_succ_of_le hi⟩)

/-- The product of the two closed balls about zero maps to the closed set of
`lem:label-data-complex`, with zero box and stage coordinates at the centre. -/
theorem isNearRealFields_zero {r : ℝ} (V : GField G (C.cellNum n))
    {c : ℓ.OuterCoordinates P X hG} {x : hX.OrderCoordinates hL hG}
    (hc : ‖c‖ ≤ r) (hx : ‖x‖ ≤ r) :
    hX.IsNearRealFields hL V (hG := hG) 0 (fun _ _ ↦ 0) r
      (c.move V) x.1.toField x.2.toForms := by
  refine ⟨?_, ?_, fun _ _ μ y ↦ extendLieC_mem_lieC _ (μ, y), ?_⟩
  · intro b _
    exact ⟨_, extendLieC_mem_lieC c b, (norm_le_pi_norm _ b).trans
      ((norm_extendLieC_le c).trans hc), rfl⟩
  · intro i hi b _
    rw [BoxCoordinates.toField, dite_eq_left hi, Pi.zero_apply, Pi.zero_apply, sub_zero]
    exact ⟨extendLieC_mem_lieC _ b, (norm_le_pi_norm _ b).trans
      ((norm_extendLieC_le _).trans ((norm_le_pi_norm x.1 _).trans ((norm_fst_le x).trans hx)))⟩
  · intro m hm
    simp only [StageCoordinates.toForms, map_zero, sub_zero]
    exact (x.2.norm_toForms_le m hm).trans ((norm_snd_le x).trans hx)

/-- **The four family hypotheses of `exists_labelData_complex_analytic`** at any point of the
closed polydisc about the zero box and stage fields (Core, `lem:label-data-complex` and
`cor:label-data-orders`(ii)).  The exponents of the outer move, the box field and the scaled
stage forms vary jointly in the product coordinates. -/
theorem isNearRealFields_and_analyticAt {r : ℝ} (V : GField G (C.cellNum n))
    {p : ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG}
    (hp : p ∈ closedBall 0 r ×ˢ closedBall 0 r) :
    hX.IsNearRealFields hL V (hG := hG) 0 (fun _ _ ↦ 0) r
      (p.1.move V) p.2.1.toField p.2.2.toForms ∧
    (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      AnalyticAt ℂ (fun q ↦ (q.1.move V b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) p) ∧
    (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
      AnalyticAt ℂ (fun q ↦ q.2.1.toField i b) p) ∧
    ∀ m hm, AnalyticAt ℂ (fun q ↦ q.2.2.toForms m hm) p := by
  refine ⟨isNearRealFields_zero V (mem_closedBall_zero_iff.mp hp.1)
    (mem_closedBall_zero_iff.mp hp.2), ?_, ?_, ?_⟩
  · exact fun b _ ↦ OuterCoordinates.analyticAt_move analyticAt_fst V b
  · exact fun i hi b _ ↦ analyticAt_pi_iff.1
      (BoxCoordinates.analyticAt_toField (analyticAt_fst.comp analyticAt_snd) i hi) b
  · exact ComplexStageCoordinates.analyticAt_toForms (analyticAt_snd.comp analyticAt_snd)

section Estimate

variable {P : ROperationParams} {hX : ℓ.IsSmallOld P.toOperationParams X}

/-- **The variation of the terms of order at least two** (Core, `cor:label-data-orders`(ii)).
For a holomorphic function on the open polydisc of radius `r = r_⋄` around the origin, bounded
relative to its central value by `S`, the change of the tail under an outer move of size at most
`ρ` is bounded by `24 S (δ'_n / r)² ρ / r`.  The bound holds also for complex `x`.  The threshold
comparison and the smallness condition on `δ'_n` are explicit hypotheses. -/
theorem norm_quadraticTail_sub_zero_le
    {Φ : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG → ℂ}
    {r S ρ : ℝ} (hr : 0 < r)
    (hΦ : AnalyticOnNhd ℂ Φ (ball 0 r ×ˢ ball 0 r))
    (hS : ∀ p ∈ ball 0 r ×ˢ ball 0 r, ‖Φ p - Φ 0‖ ≤ S)
    (hδ : ∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ P.δ' n) (hδr : P.δ' n ≤ r / 2)
    {c : ℓ.OuterCoordinates P.toOperationParams X hG} (hc : ‖c‖ ≤ ρ) (hρ : ρ ≤ r / 4)
    {x : hX.OrderCoordinates hL hG} (hB : ‖x.1‖ ≤ P.δ' n)
    (hA : ∀ j, ‖x.2 j‖ ≤ P.δ' j) :
    ‖quadraticTail Φ c x - quadraticTail Φ 0 x‖ ≤ 24 * S * (P.δ' n / r) ^ 2 * ρ / r := by
  have hx : ‖x‖ ≤ P.δ' n := by
    rw [Prod.norm_def]
    refine max_le hB ((pi_norm_le_iff_of_nonneg (P.δ'_pos n).le).2 fun j ↦ ?_)
    obtain ⟨hj, hj'⟩ := Finset.mem_Ico.mp j.2
    exact (hA j).trans (hδ j hj hj'.le)
  have hS₀ : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨mem_ball_self hr, mem_ball_self hr⟩)
  have h := norm_quadraticTail_sub_le hr hr hΦ.differentiableOn hS
    (hc.trans (by linarith)) (d := 0) (by rw [norm_zero]; positivity)
    (hx.trans_lt (hδr.trans_lt (half_lt_self hr)))
  rw [sub_zero] at h
  exact h.trans (by gcongr; norm_num)

end Estimate

end IsSmallOld

end CoreLean.WilsonLoop.Label
