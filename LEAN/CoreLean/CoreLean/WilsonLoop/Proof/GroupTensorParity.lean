module

public import CoreLean.WilsonLoop.Core.EvenOddNorm
public import CoreLean.WilsonLoop.Core.UnitBprime
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzRemainder
public import CoreLean.WilsonLoop.Proof.GroupTensor

/-!
# Parity of the tensor of one component — [WL] §4

## Main statements

* `HasTensorBound.norm_evenPart_comp_le` and `HasTensorBound.norm_oddPart_comp_le`
  give the two estimates for a field with a small even part.
* `IsCoordinateSetting.norm_parts_comp_unitBprime_le` applies them to the restriction of
  `unitBprime` to the bonds of one component, with the constants of [WL] `eq:tensor-parity`.

## Implementation notes

The derivative at zero commutes with taking the even part. The two remainders each cost
`2 S_Y (b_k / ε_H)²`. For the odd part the triangle inequality applied to the two values
of the tensor already gives the first term of the bound.

## References

[WL] `lem:tensor-parity`, `lem:tensor-size`, Core `prop:unit-linearising`.
-/

@[expose] public section

noncomputable section

open Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {α E X : Type*} [Neg α] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace HasTensorBound

variable {Y : X → E} {ε S : ℝ} {B : α → X} {x : α} {b d : ℝ}

/-- **Even part** in [WL] `lem:tensor-parity`. The linear response costs only the size
`d` of the even part of the restricted field `B`. The bound holds for all `b < ε`. -/
theorem norm_evenPart_comp_le (h : HasTensorBound Y ε S) (hb : b < ε)
    (hx : ‖B x‖ ≤ b) (hn : ‖B (-x)‖ ≤ b) (he : ‖evenPart B x‖ ≤ d) :
    ‖evenPart (Y ∘ B) x‖ ≤ (d / ε + 2 * (b / ε) ^ 2) * S := by
  have hε := h.radius_pos
  have hS := h.nonneg
  have hball (z) (hz : z ∈ ball (0 : X) ε) := h.norm_le z (mem_ball_zero_iff.1 hz).le
  let L := fderiv ℂ Y 0
  let R := fun z ↦ Y (B z) - L (B z)
  have hR (z) (hz : ‖B z‖ ≤ b) : ‖R z‖ ≤ 2 * S * (b / ε) ^ 2 := by
    refine (norm_sub_fderiv_le_of_bound h.differentiableOn h.zero hball (hz.trans_lt hb)).trans ?_
    gcongr
  have hL : ‖L (evenPart B x)‖ ≤ S * (d / ε) := by
    refine (norm_fderiv_apply_le_of_bound hε h.differentiableOn hball _).trans ?_
    gcongr
  have hsum : Y ∘ B = (L ∘ B) + R := by
    funext z
    exact (add_sub_cancel _ _).symm
  rw [hsum, evenPart_add, Pi.add_apply, evenPart_comp_linearMap, Function.comp_apply]
  exact (norm_add_le _ _).trans ((add_le_add hL
    (norm_evenPart_le (hR x hx) (hR (-x) hn))).trans_eq (by ring))

/-- **Odd part** in [WL] `lem:tensor-parity`, bounded by the first term alone. -/
theorem norm_oddPart_comp_le (h : HasTensorBound Y ε S) (hb : b ≤ ε)
    (hx : ‖B x‖ ≤ b) (hn : ‖B (-x)‖ ≤ b) :
    ‖oddPart (Y ∘ B) x‖ ≤ b / ε * S := by
  have hε := h.radius_pos
  have hS := h.nonneg
  have hY (z) (hz : ‖B z‖ ≤ b) : ‖Y (B z)‖ ≤ S * (b / ε) := by
    refine (h.norm_le_mul_div (hz.trans hb)).trans ?_
    gcongr
  rw [mul_comm]
  exact norm_oddPart_le (f := Y ∘ B) (hY x hx) (hY (-x) hn)

end HasTensorBound

/-- The constant `c_ev` of [WL] `eq:tensor-parity`, with `Cul = C_ul`. -/
def tensorEvenConst (L : ℕ) (Cul c₀ ry ε : ℝ) : ℝ :=
  2 * L ^ 3 * Cul * c₀ ^ 2 * ry ^ 2 / ε + 8 * c₀ ^ 2 * ry ^ 2 / ε ^ 2

namespace IsCoordinateSetting

variable {N m L : ℕ} [NeZero m] [NeZero (L * m)] {G : GaugeGroup N} {r : ℝ}
  {T : CoordinateSets L m} {F V : Config N (L * m)}
  (hV : IsCoordinateSetting G r T F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)

include hV hr hL hm

/-- **The even part of `B'`** is quadratic ([WL] `lem:tensor-parity`). The two linear terms
`CX` and `C(-X)` cancel, leaving the errors in Core `prop:unit-linearising`(ii). -/
theorem norm_evenPart_unitBprime_le {Z : Form1 N (L * m)} {a : ℝ}
    (hZ : ‖unitProj r L V T.coarse Z‖ ≤ a) (ha : a ≤ unitFixedRadius r L) :
    ‖evenPart (unitBprime r L V T.coarse) Z‖ ≤ 2 * L ^ 3 * (unitConst r L * a ^ 2) := by
  let C := unitProj r L V T.coarse
  let B := unitBprime r L V T.coarse
  have h (z) (hz : ‖C z‖ ≤ a) : ‖(B - ⇑C) z‖ ≤ 2 * L ^ 3 * (unitConst r L * a ^ 2) := by
    have := unitConst_pos hr.pos hL.pos
    refine (hV.norm_unitLinearising_sub_le hr hL hm (hz.trans ha)).trans ?_
    gcongr
  have hneg : ‖C (-Z)‖ ≤ a := by rw [map_neg, norm_neg]; exact hZ
  simpa only [evenPart_sub, evenPart_linearMap_eq_zero, sub_zero] using
    norm_evenPart_le (f := B - ⇑C) (h Z hZ) (h (-Z) hneg)

/-- **[WL] `lem:tensor-parity`** on the support `‖Z‖ ≤ r_y ϑ_k`, for `Z = g_k A_k` on
the unit lattice. The coordinates `q` read the bonds in the component, allowing a change of
lattice indices. Only the values of the restriction `B` at the two fluctuations are used.
Take `c₀ = 1 + 2 L³ C_ul` and `S = S_Y` from `LocalisationField.hasTensorBound`. -/
theorem norm_parts_comp_unitBprime_le {ι : Type*} [Fintype ι] {hG : G.LieInput}
    {Y : (ι → G.lieCSubmodule hG) → E} {ε S c₀ ry ϑ : ℝ} (hY : HasTensorBound Y ε S)
    (hc : 1 + 2 * L ^ 3 * unitConst r L ≤ c₀) (hb : 2 * c₀ * ry * ϑ ≤ ε / 2)
    {Z : Form1 N (L * m)} (hZ : ‖Z‖ ≤ ry * ϑ) (hsmall : ‖Z‖ ≤ coordMoveRadius r L)
    (q : ι → Fin 4 × Site (L * m)) {B : α → ι → G.lieCSubmodule hG} {x : α}
    (hx : ∀ i, (B x i).val = unitBprime r L V T.coarse Z (q i).1 (q i).2)
    (hn : ∀ i, (B (-x) i).val = unitBprime r L V T.coarse (-Z) (q i).1 (q i).2) :
    ‖evenPart (Y ∘ B) x‖ ≤ tensorEvenConst L (unitConst r L) c₀ ry ε * ϑ ^ 2 * S ∧
    ‖oddPart (Y ∘ B) x‖ ≤ (2 * c₀ * ry / ε * ϑ +
      tensorEvenConst L (unitConst r L) c₀ ry ε * ϑ ^ 2) * S := by
  have hu := unitConst_pos hr.pos hL.pos
  have hε := hY.radius_pos
  have hS := hY.nonneg
  have hc₀ : 0 ≤ c₀ := (by positivity : 0 ≤ 1 + 2 * (L : ℝ) ^ 3 * unitConst r L).trans hc
  have hb₀ := (norm_nonneg _).trans hZ
  have hmove (z) (hz : ‖z‖ = ‖Z‖) (w : α)
      (hw : ∀ i, (B w i).val = unitBprime r L V T.coarse z (q i).1 (q i).2) :
      ‖B w‖ ≤ 2 * c₀ * ry * ϑ := by
    rw [mul_assoc (2 * c₀)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    change ‖(B w i).val‖ ≤ _
    rw [hw]
    refine (Form1.norm_apply_le _ _ _).trans
      ((hV.norm_unitBprime_le hr hL hm (hz.trans_le hsmall)).trans ?_)
    rw [coordMoveConst, hz]
    gcongr
  have he : ‖evenPart B x‖ ≤ 2 * L ^ 3 * (unitConst r L * (c₀ * (ry * ϑ)) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hp := hV.norm_unitProj_le_unitFixedRadius hr hL hm hsmall
    have hp' : ‖unitProj r L V T.coarse Z‖ ≤ c₀ * (ry * ϑ) :=
      (hV.norm_unitProj_le hr hL hm Z).trans (by gcongr)
    have eq : (evenPart B x i).val =
        evenPart (unitBprime r L V T.coarse) Z (q i).1 (q i).2 := by
      simp [evenPart_apply, hx, hn]
    change ‖(evenPart B x i).val‖ ≤ _
    rw [eq]
    refine (Form1.norm_apply_le _ _ _).trans
      ((hV.norm_evenPart_unitBprime_le hr hL hm le_rfl hp).trans ?_)
    gcongr
  have hpos := hb.trans_lt (half_lt_self hε)
  have hx' := hmove Z rfl x hx
  have hn' := hmove (-Z) (norm_neg _) (-x) hn
  constructor
  · refine (hY.norm_evenPart_comp_le hpos hx' hn' he).trans_eq ?_
    unfold tensorEvenConst
    ring
  · refine (hY.norm_oddPart_comp_le hpos.le hx' hn').trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by unfold tensorEvenConst; positivity)) hS

end IsCoordinateSetting

end CoreLean.WilsonLoop
