module

public import CoreLean.WilsonLoop.Core.LocalisationChart
public import CoreLean.WilsonLoop.Core.StepLocalisationRows
public import CoreLean.WilsonLoop.Core.StepLocalisationField
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The field with parameters on the full old sequence of a step

## Main definitions

* `StepLocalisationChart` is a chart of the field with parameters (`LocalisationChart`) at a step
  of [WL] `sec:localisation-expansion`, with the bonds of the step as the selection, a full old
  sequence and the step background as the configuration of the quadruple.

## Main statements

* `StepLocalisationChart.norm_field_le`, `StepLocalisationChart.norm_Dfw_field_le`: on the full
  old sequence the units of the layers are those of the step ([WL] `eq:localised-h-bound`).
* `StepLocalisationChart.exists_isLocalisationField` derives [WL] (b), (c) from the chart.
  Only the identification of the real move at one, (a′), is needed separately.

## Implementation notes

The general properties of the field (holomorphy, support, locality, bounds in the units of the
layers) are those of `LocalisationChart`, for any old sequence.  Changing units multiplies the
field by `a_n` and its differences by `a_n²`.

## References

* Core `prop:parameter-field`(iii)–(v), `lem:step-field`(i), `eq:parameter-step-field`.
* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  PartitionUnity MultiscaleAverages Cubes CubeGrid

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {H : HistoryTests C G} {e R n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}

local notation "Idx" => CubeGrid.Idx (C.pi n hk.le)
local notation "Fine" T:max => Form1 N (SequenceAverages.N0 T)

/-- A chart of the field with parameters at a step of [WL] `sec:localisation-expansion`
(`LocalisationChart`, with the bonds `𝖻(Ω_{n+1})` of the step as the selection), on a full old
sequence (the label before the step has no large fields), whose quadruple has the step background
as its configuration.  The choice of the families of Core `lem:second-operator-walks` and of the
remaining entries `v.2 = (0, 0, J(U_{n+1}))` belongs to the construction of [WL]'s `𝐇`. Its
identification at one with the block background up to gauge is a separate requirement (a′),
`StepLocalisationChart.RealisesBlockField`. -/
structure StepLocalisationChart (S : H.BoundaryChangeStep e R σ) (hG : G.LieInput)
    (κ : ℝ) extends
    LocalisationChart C.toScales C.eM hk.le (C.pi n hk.le) hG κ (C.stepBonds hk σ.region) where
  /-- The sole layer of the old sequence is `Γ_n = T⁽ⁿ⁾` (Core `eq:layers`). -/
  full : T.IsFull n
  /-- The moved configuration on the fine lattice is the step background `U_{n+1}`. -/
  config : (Quad.move (S := T) U v).U = S.background.toConfig.cast size_eq

namespace StepLocalisationChart

variable {S : H.BoundaryChangeStep e R σ} {hG : G.LieInput} {κ ε CH : ℝ}
  (D : StepLocalisationChart S hG κ)
  (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ D.c₁₂)
  (hbound : 4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) *
    Real.exp (112 * κ) * Real.sqrt N ≤ CH)

local notation "Φ" => Quad.move (S := D.T) D.U D.v
local notation "a" => sp D.T.L D.T.k n

/-- On the full old sequence every site lies in the layer `n`. -/
private theorem vectorBlockSpacing_eq (x : Site (SequenceAverages.N0 D.T)) :
    vectorBlockSpacing D.T x = a := by
  rw [vectorBlockSpacing_eq_sp, D.full.sc_eq]

private theorem norm_Dfw (A : Fine D.T) (μ ν : Fin 4) (x : Site C.size) :
    ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν
      (Form1.cast D.size_eq.symm ((a : ℂ) • A) μ) x‖ =
    a ^ 2 * ‖Dfw (PairConcrete.aC D.T) (Φ).U ν (A μ) (x.cast D.size_eq)‖ := by
  have hη : ((C.L : ℂ) ^ n)⁻¹ = (a : ℂ)⁻¹ * PairConcrete.aC D.T := by
    have hp := (a0_pos D.T).ne'
    rw [← D.L_eq, sp, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp), mul_one]
  rw [← Dfw_cast D.size_eq, Form1.cast_cast, D.config, hη, Dfw_mul_spacing, inv_inv,
    Pi.smul_apply, Form1.cast_rfl, Dfw_smul_form, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Lattices.sp_pos (k := D.T.k) D.T.Lpos n), ← mul_assoc, sq]

variable {s : (C.pi n hk.le).Idx → ℂ} {B : Form1 N (C.cellNum n)}

include hradius hbound in
/-- The supremum bound on the full lattice ([WL] `eq:localised-h-bound`). -/
theorem norm_field_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    ‖D.field s B‖ ≤ CH * ‖B‖ := by
  have hp := Lattices.sp_pos (k := D.T.k) D.T.Lpos n
  have h := mul_nonneg (D.normConst_nonneg hbound) (norm_nonneg B)
  refine (pi_norm_le_iff_of_nonneg h).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h).2 fun x ↦ ?_
  have hx := D.vectorBlockSpacing_mul_norm_field_apply_le hradius hbound hs hB μ x
  rw [D.vectorBlockSpacing_eq] at hx
  exact le_of_mul_le_mul_left hx hp

include hradius hbound in
/-- The bound on the covariant differences ([WL] `eq:localised-h-bound`). -/
theorem norm_Dfw_field_le (hs : ‖s‖ < Real.exp κ) (hB : ‖B‖ < ε) :
    ∀ μ ν x, ‖Dfw ((C.L : ℂ) ^ n)⁻¹ S.background.toConfig ν (D.field s B μ) x‖ ≤ CH * ‖B‖ := by
  intro μ ν x
  have h := D.vectorBlockSpacing_sq_mul_norm_Dfw_increment_le hradius hbound hs hB
    (x.cast D.size_eq)
  rw [D.vectorBlockSpacing_eq] at h
  rw [LocalisationChart.field, D.norm_Dfw]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (ν, μ)) (sq_nonneg _)).trans h

/-- The real identification (a′) of [WL] `sec:localisation-expansion`, Core
`prop:action-fluctuation` and `thm:background-field`(iii), at the field of this chart. -/
abbrev RealisesBlockField (ε : ℝ) : Prop := S.MovesToBlockBackground ε D.field

include hradius hbound in
/-- The field on the grid of [WL] satisfies (b), (c) and reads only the step bonds.
The separate real ball `εᵣ` is used only for (a′) (Core `prop:action-fluctuation`). -/
theorem exists_isLocalisationField (hκ : 0 < κ) (hε : 0 < ε) {εᵣ : ℝ}
    (hmove : D.RealisesBlockField εᵣ) :
    ∃ F, S.IsLocalisationField (Real.exp κ) ε εᵣ CH F := by
  let F : LocalisationField G C.size (C.cellNum n) Idx :=
    { toFun := D.field
      paramRadius := Real.exp κ
      fieldRadius := ε
      normConst := CH
      one_lt_paramRadius := Real.one_lt_exp_iff.mpr hκ
      fieldRadius_pos := hε
      normConst_nonneg := D.normConst_nonneg hbound
      differentiableOn := by
        rintro ⟨t, B⟩ ⟨ht, hB⟩
        exact (D.differentiableAt_field hradius (mem_ball_zero_iff.mp ht)
          (mem_ball_zero_iff.mp hB)).differentiableWithinAt
      mem_lieC := fun t B _ _ _ ↦ D.field_mem_lieC t B
      norm_le := fun _ _ ht hB ↦ D.norm_field_le hradius hbound ht hB
      toFun_zero_left := fun B hB ↦ funext fun μ ↦ funext fun x ↦ D.field_eq_zero hradius
        (s := 0) (A := ∅) (by rw [norm_zero]; exact Real.exp_pos _) hB (fun _ _ ↦ rfl) μ x
        (Finset.notMem_empty _) }
  refine ⟨F, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, hmove⟩
  · intro A s B hp hs
    exact D.field_eq_zero hradius (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2 hs
  · intro A Y s t B B' hp hp' hs ht hY hst hBB μ x hx
    obtain ⟨hs', hB⟩ := F.mem_domain.mp hp
    obtain ⟨ht', hB'⟩ := F.mem_domain.mp hp'
    exact D.field_eq_of_mem_component hradius hs' ht' hB hB' hs ht hY hst hBB μ x hx
  · intro s B B' _ _ h
    exact D.field_eq_of_eqOn s fun b hb ↦ h b.1 b.2 hb
  · intro s B hp
    exact D.norm_Dfw_field_le hradius hbound (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2

end StepLocalisationChart

end CoreLean.WilsonLoop
