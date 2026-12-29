module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.TorusRegularLevel
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The field of a fluctuation is a small move of the reference field — `thm:fluctuation-coordinates`

The coordinates of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-coordinates`) put a fluctuation `B̃` on the field
`Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`, completed by the fixed field off `𝖻'`.  Completed by the
reference field itself, this is the moved gauge field `e^{iB'} V^ref` (`GField.glue_fluctCoord`),
and the move is linear in the fluctuation: `‖B'_W(B̃)‖_∞ ≤ (7/6)(1 + 2L³C_ul)‖B̃‖_∞`
(`IsCoordinateSetting.norm_lieForm_linearisedField_le_mul`, from
`IsCoordinateSetting.norm_linearisedForm_le_mul`).

On the torus, at a regular configuration `U` of the level `n + 1`, the reference field of the step
is `M^n U`, so that the field `e^{iB'(gA)} V^{(n)}` of a fluctuation (`torusMovedField`) is
`M^n U` moved by a form of the size `O(t)` for `g‖A(b)‖ ≤ t` (`exists_torusMovedField_eq_move`).

## Main statements

* `CoreLean.WilsonLoop.GField.cast_move`: the moves commute with the casts of the lattices.
* `CoreLean.WilsonLoop.GField.glue_fluctCoord`: `Ψ(W, B̃)` completed by `V^ref` is `e^{iB'}V^ref`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.norm_lieForm_linearisedField_le_mul`: the linear bound
  of `B'_W(B̃)` extended by zero, at a reference gauge field.
* `CoreLean.WilsonLoop.exists_torusMovedField_eq_move`: the field of a fluctuation of the step at
  a regular configuration is `M^n U` moved by `O(t)`.

## References

* Core `eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`(i), `prop:unit-linearising`,
  `def:step-setting`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### Moves and casts -/

section Cast

variable {G : GaugeGroup N} {n n' : ℕ}

/-- The cast of a form with values in `𝔤` has values in `𝔤`. -/
theorem Form1.cast_apply_mem (h : n = n') {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lie) :
    ∀ μ x, Form1.cast h B μ x ∈ G.lie := fun μ x ↦ by
  rw [Form1.cast_apply_eq]
  exact hB μ _

/-- **The moves commute with the casts of the lattices**: `(e^{iB}V).cast = e^{iB.cast} V.cast`. -/
theorem GField.cast_move (h : n = n') (V : GField G n) (B : Form1 N n)
    (hB : ∀ μ x, B μ x ∈ G.lie) :
    (V.move B hB).cast h =
      (V.cast h).move (Form1.cast h B) (Form1.cast_apply_mem h hB) := by
  subst h
  rfl

end Cast

/-! ### The coordinates as a move of the reference field -/

section Coordinates

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m}

/-- **`Ψ(W, B̃)` completed by the reference field is `e^{iB'} V^ref`** (Core,
`eq:fluctuation-coordinates`): the coordinates `e^{iB'_W(B̃)} V^ref_W` on `𝖻'`, completed by
`V^ref_W` off `𝖻'`, are the gauge field `V^ref_W` moved by `B'_W(B̃)` extended by zero. -/
theorem GField.glue_fluctCoord (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) :
    GField.glue S.fine (fluctCoord hG r L S V B) V =
      V.move (lieForm hG S.fine (linearisedField hG r L S V.toConfig B))
        (lieForm_apply_mem _) := by
  apply GField.toConfig_injective
  rw [show fluctCoord hG r L S V B =
      LieSpace.expChartAt (GField.restrict S.fine V) (linearisedField hG r L S V.toConfig B) from
    rfl, GField.toConfig_glue_expChartAt, GField.glue_restrict, GField.toConfig_move]

variable (hr : G.IsLogRadius r) (hL : Odd L)
include hr hL

/-- **The linear bound of `B'_W(B̃)` on `𝖻'`** (Core, the proof of
`thm:fluctuation-coordinates`), at a reference field which is a gauge field forming a setting of
the coordinates, for `(1 + 2L³C_ul)‖B̃‖_∞ ≤ a_7`: the function `B'_W(B̃)` on `𝖻'`, extended by
zero, is `B'_W(B̃)` (`IsRealCoordinateSetting.lieForm_linearisedField`), of norm at most
`(7/6)(1 + 2L³C_ul)‖B̃‖_∞` (`IsCoordinateSetting.norm_linearisedForm_le_mul`), the projection `C_W`
multiplying the norm by at most `1 + 2L³C_ul` (`IsCoordinateSetting.norm_unitProj_le`). -/
theorem IsCoordinateSetting.norm_lieForm_linearisedField_le_mul (hm : 2 ≤ m)
    {F V : GField G (L * m)} (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    {B : S.starBonds → LieSpace hG}
    (hB : (1 + 2 * L ^ 3 * unitConst r L) * ‖lieForm hG S.starBonds B‖ ≤ unitFixedRadius r L) :
    ‖lieForm hG S.fine (linearisedField hG r L S V.toConfig B)‖ ≤
      7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) * ‖lieForm hG S.starBonds B‖ := by
  have : NeZero m := ⟨by omega⟩
  have hC := (hS.norm_unitProj_le hr hL hm _).trans hB
  rw [(IsRealCoordinateSetting.of_gField hS).lieForm_linearisedField hr hL hm hC]
  exact hS.norm_linearisedForm_le_mul hr hL hm hC

end Coordinates

/-! ### The field of a fluctuation of a step on the torus -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hG : G.LieInput)

/-- **The field of a fluctuation of the step is a small move of `M^n U`** (Core,
`eq:fluctuation-coordinates`, `thm:fluctuation-coordinates`(i), `def:step-setting`(iii)): there
are numbers `β, C, c > 0`, depending on `L`, `G` and `r` only, such that for every torus with the
scale factor `L` and `2L ≤ RM`, every regular configuration `U` of the level `n + 1` with a
constant `0 ≤ α ≤ β`, and every fluctuation `A` with `g‖A(b)‖ ≤ t`, `0 ≤ g`, `0 ≤ t ≤ c`, the field
`e^{iB'(gA)} V^{(n)}` of the step (`torusMovedField`) is `M^n U` moved by a form `B` with values in
`𝔤` and `‖B‖_∞ ≤ C t`.

The reference field `V^{(n)}` is `M^n U` (the configuration `U` being the minimal configuration of
its averages) and a setting of the coordinates (`exists_isCoordinateSetting_torusReference`); the
coordinates completed by it are its move by `B'(gA)` (`GField.glue_fluctCoord`), of norm at most
`(7/6)(1 + 2L³C_ul) t` (`IsCoordinateSetting.norm_lieForm_linearisedField_le_mul`). -/
theorem exists_torusMovedField_eq_move (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 2 * S.L ≤ R * S.L ^ e →
      ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → α ≤ β → ∀ {n : ℕ} (hn : n + 1 ≤ S.k),
      ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      ∀ {g t : ℝ}, 0 ≤ g → 0 ≤ t → t ≤ c → ∀ A ∈ fluctDomain hG g t,
      ∃ (B : Form1 N (S.cellNum n)) (hB : ∀ μ x, B μ x ∈ G.lie), ‖B‖ ≤ C * t ∧
        torusMovedField hr hG S e he R a₀v a₁v n hn g (fieldAverage S hr (n + 1) hn U) A =
          (fieldAverage S hr n (by omega) U).move B hB := by
  obtain ⟨β, hβ, hset⟩ := exists_isCoordinateSetting_torusReference hG hr L
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · exact ⟨β, hβ, 1, one_pos, 1, one_pos, fun {S} hS ↦ absurd hS S.L_pos.ne'⟩
  set K := 1 + 2 * (L : ℝ) ^ 3 * unitConst r L
  have hK : 0 < K := by have := (unitConst_pos hr.pos hL0).le; positivity
  have ha₇ := unitFixedRadius_pos hr.pos hL0
  refine ⟨β, hβ, 7 / 6 * K, by positivity, unitFixedRadius r L / K, div_pos ha₇ hK,
    fun {S} hS e he R _ hRM a₀v a₁v α hα hαβ n hn U hU g t hg ht htc A hA ↦ ?_⟩
  subst hS
  have hm : 2 ≤ S.cellNum (n + 1) := (by norm_num : 2 ≤ 3).trans (S.three_le_cellNum_succ hn)
  have hset' := hset rfl hRM hα hαβ hn U hU
  -- the fluctuation `gA` has the norm at most `t`
  have hAt : ‖lieForm hG (torusStepSets S e he R n hn).starBonds (g • A)‖ ≤ t :=
    (norm_lieForm_le_iff ht).2 fun b ↦ by
      rw [Pi.smul_apply, LieSpace.val_real_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hg]
      exact hA b
  have hKt : K * ‖lieForm hG (torusStepSets S e he R n hn).starBonds (g • A)‖ ≤
      unitFixedRadius r S.L :=
    (mul_le_mul_of_nonneg_left (hAt.trans htc) hK.le).trans (by rw [mul_div_cancel₀ _ hK.ne'])
  have hX := hset'.norm_lieForm_linearisedField_le_mul hr S.odd_L hm hKt
  have h : S.L * S.cellNum (n + 1) = S.cellNum n := S.L_mul_cellNum_succ (by omega)
  refine ⟨Form1.cast h (lieForm hG (torusStepSets S e he R n hn).fine (linearisedField hG r S.L
      (torusStepSets S e he R n hn) (torusReference hr hG S e he R a₀v a₁v n hn
        (fieldAverage S hr (n + 1) hn U)).toConfig (g • A))),
    Form1.cast_apply_mem h (lieForm_apply_mem _), ?_, ?_⟩
  · rw [Form1.norm_cast]
    refine hX.trans ?_
    have := mul_le_mul_of_nonneg_left hAt hK.le
    nlinarith
  · rw [torusMovedField, GField.glue_fluctCoord, GField.cast_move]
    congr 1
    rw [torusReference_fieldAverage hn hU.1, GField.cast_cast, GField.cast_rfl]

end Torus

end CoreLean.WilsonLoop
