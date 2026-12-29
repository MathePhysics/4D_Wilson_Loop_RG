module

public import CoreLean.WilsonLoop.Core.LocalisationChart
public import CoreLean.WilsonLoop.Core.LocalisationLocality

/-!
# The field of the localisation expansion of a chart

A chart of the field with parameters (`LocalisationChart`, Core `prop:parameter-field`,
`lem:step-field`) on the grid of a general old sequence carries a field of the localisation
expansion ([WL] `sec:localisation-expansion`, `LocalisationField`), local for the walls of the grid
`π_n` (`prop:parameter-field`(iii), (iv)).  This file builds that field, for any constant `K` which
bounds the field of the chart on its polydisc.

## Main definitions

* `LocalisationChart.toLocalisationField`: the field `𝐇(s, B') = a_n(𝓗_n(s; 𝔟) - 𝓗_n(s; 0))` of a
  chart, on the polydisc `‖s‖ < e^κ`, `‖B'‖ < ε` with `e^{112κ}√N ε ≤ c₁₂`, with a constant `K` of
  the bound `‖𝐇(s, B')‖ ≤ K ‖B'‖`.

## Main statements

* `LocalisationChart.norm_field_le`: with `a_j ≥ a_0`, `‖𝐇(s, B')‖ ≤ L^n C_𝐇 ‖B'‖` on the
  polydisc of any chart.
* `LocalisationChart.isLocal_toLocalisationField`: the field is local for the walls of `π_n`
  (Core `prop:parameter-field`(iii), (iv); [WL] `sec:localisation-expansion`(b)).

## Implementation notes

The constant `K` is an argument: on a general old sequence the chart bounds the field in the units
`a_j` of the layer of a site, which gives `K = L^n C_𝐇` (`LocalisationChart.norm_field_le`); on a
full old sequence the units are those of the step and `K = C_𝐇`
(`StepLocalisationChart.norm_field_le`).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:parameter-field`(iii), (iv),
  `lem:step-field`(i).
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion` (a)–(c).
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace LocalisationChart

variable [NeZero N] {S : Scales} {e n : ℕ} {G : GaugeGroup N} {hn : n ≤ S.k}
  {g : CubeGrid S.size} {hG : G.LieInput} {κ ε CH K : ℝ}
  {E : Finset (Fin 4 × Site (S.cellNum n))} (X : LocalisationChart S e hn g hG κ E)

/-- **The field in the units of the fine lattice** (Core `lem:step-field`(i)): with `a_j ≥ a_0`,
`‖𝐇(s, B')‖ ≤ L^n C_𝐇 ‖B'‖` on the polydisc of the chart. -/
theorem norm_field_le (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂)
    (hbound : 4 * X.C₁₉ * X.T.toContSeq.c1 (1 / 2) (X.θ / 2) * Real.exp (112 * κ) *
      Real.sqrt N ≤ CH) {s : g.Idx → ℂ} {B : Form1 N (S.cellNum n)} (hs : ‖s‖ < Real.exp κ)
    (hB : ‖B‖ < ε) : ‖X.field s B‖ ≤ (X.T.L : ℝ) ^ n * CH * ‖B‖ := by
  have hη := SequenceAverages.a0_pos X.T
  have h0 : 0 ≤ (X.T.L : ℝ) ^ n * CH * ‖B‖ :=
    mul_nonneg (mul_nonneg (by positivity) (X.normConst_nonneg hbound)) (norm_nonneg B)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h0).2 fun x ↦ ?_
  have hx := X.vectorBlockSpacing_mul_norm_field_apply_le hradius hbound hs hB μ x
  have hv : SequenceAverages.a0 X.T ≤ WalkLocal.vectorBlockSpacing X.T (x.cast X.size_eq) :=
    le_mul_of_one_le_right hη.le (one_le_pow₀ (Nat.one_le_cast.mpr X.T.Lpos))
  have hsp : Lattices.sp X.T.L X.T.k n = SequenceAverages.a0 X.T * (X.T.L : ℝ) ^ n := by
    rw [Lattices.sp, mul_comm]
  rw [hsp] at hx
  refine le_of_mul_le_mul_left ?_ hη
  calc SequenceAverages.a0 X.T * ‖X.field s B μ x‖
      ≤ WalkLocal.vectorBlockSpacing X.T (x.cast X.size_eq) * ‖X.field s B μ x‖ :=
        mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ ≤ _ := hx.trans_eq (by ring)

/-- **The field of the localisation expansion of a chart** ([WL] `sec:localisation-expansion`,
Core `prop:parameter-field`, `lem:step-field`(i)): `𝐇(s, B') = a_n(𝓗_n(s; 𝔟) - 𝓗_n(s; 0))`
(`LocalisationChart.field`) on the polydisc `‖s‖ < e^κ`, `‖B'‖ < ε` with `e^{112κ}√N ε ≤ c₁₂`,
holomorphic, with values in `𝔤^c`, vanishing at `s = 0`, and bounded by `K ‖B'‖` for a constant
`K ≥ 0` which bounds the field there (`norm_field_le`, `StepLocalisationChart.norm_field_le`). -/
def toLocalisationField (hκ : 0 < κ) (hε : 0 < ε)
    (hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂) (K : ℝ) (hK₀ : 0 ≤ K)
    (hK : ∀ s B, ‖s‖ < Real.exp κ → ‖B‖ < ε → ‖X.field s B‖ ≤ K * ‖B‖) :
    LocalisationField G S.size (S.cellNum n) g.Idx where
  toFun := X.field
  paramRadius := Real.exp κ
  fieldRadius := ε
  normConst := K
  one_lt_paramRadius := Real.one_lt_exp_iff.mpr hκ
  fieldRadius_pos := hε
  normConst_nonneg := hK₀
  differentiableOn := by
    rintro ⟨t, B⟩ ⟨ht, hB⟩
    exact (X.differentiableAt_field hradius (mem_ball_zero_iff.mp ht)
      (mem_ball_zero_iff.mp hB)).differentiableWithinAt
  mem_lieC := fun t B _ _ _ ↦ X.field_mem_lieC t B
  norm_le := hK
  toFun_zero_left := fun B hB ↦ funext fun μ ↦ funext fun x ↦ X.field_eq_zero hradius
    (s := 0) (A := ∅) (by rw [norm_zero]; exact Real.exp_pos _) hB (fun _ _ ↦ rfl) μ x
    (Finset.notMem_empty _)

variable {hκ : 0 < κ} {hε : 0 < ε} {hradius : Real.exp (112 * κ) * (Real.sqrt N * ε) ≤ X.c₁₂}
  {hK₀ : 0 ≤ K} {hK : ∀ s B, ‖s‖ < Real.exp κ → ‖B‖ < ε → ‖X.field s B‖ ≤ K * ‖B‖}

@[simp]
theorem toLocalisationField_apply (s : g.Idx → ℂ) (B : Form1 N (S.cellNum n)) :
    X.toLocalisationField hκ hε hradius K hK₀ hK s B = X.field s B :=
  rfl

@[simp]
theorem paramRadius_toLocalisationField :
    (X.toLocalisationField hκ hε hradius K hK₀ hK).paramRadius = Real.exp κ :=
  rfl

@[simp]
theorem fieldRadius_toLocalisationField :
    (X.toLocalisationField hκ hε hradius K hK₀ hK).fieldRadius = ε :=
  rfl

@[simp]
theorem normConst_toLocalisationField :
    (X.toLocalisationField hκ hε hradius K hK₀ hK).normConst = K :=
  rfl

/-- **The field of a chart is local for the walls of `π_n`** (Core `prop:parameter-field`(iii),
(iv); [WL] `sec:localisation-expansion`(b)): it vanishes at the sites outside the cubes which carry
parameters, and on a wall component `Y` it reads the parameters on `Y` and the form at the bonds
whose point lies in a cube of `Y` (`field_eq_zero`, `field_eq_of_mem_component`). -/
theorem isLocal_toLocalisationField :
    (X.toLocalisationField hκ hε hradius K hK₀ hK).IsLocal (wallGraph (ZMod g.num))
      (fun _ x ↦ g.cubeOf x) (fun _ y ↦ S.pointCube n hn g y) := by
  set F := X.toLocalisationField hκ hε hradius K hK₀ hK
  refine ⟨fun A s B hp hs ↦ ?_, ?_⟩
  · exact X.field_eq_zero hradius (F.mem_domain.mp hp).1 (F.mem_domain.mp hp).2 hs
  · intro A Y s t B B' hp hp' hs ht hY hst hBB μ x hx
    obtain ⟨hs', hB⟩ := F.mem_domain.mp hp
    obtain ⟨ht', hB'⟩ := F.mem_domain.mp hp'
    exact X.field_eq_of_mem_component hradius hs' ht' hB hB' hs ht hY hst hBB μ x hx

end LocalisationChart

end CoreLean.WilsonLoop
