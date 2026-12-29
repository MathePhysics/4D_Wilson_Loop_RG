module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.Core.UnitAverageEstimates
public import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint
public import CoreLean.WilsonLoop.Core.UnitForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The linearising transformation to the second order

In a setting of the coordinates (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:coordinate-setting`), the linearising transformation `B ↦ B' = B - h D̃(B)` of
`prop:unit-linearising`(iii) (`unitLinearising`), with the solution `D̃(B) = C̃(B - h D̃(B))` of
`eq:unit-linearising` on `𝖼'`, is holomorphic at `B = 0`, where

* `D̃(0) = 0`, `DD̃(0) = 0` and `D²D̃(0)(X, Y) = D²C̃(0)(X, Y) = 2 C̃^{(2)}(X, Y)` on `𝖼'`: `D̃`
  vanishes to the second order because `C̃` does (`lem:unit-average-bond`(i)), and its part of the
  second order is that of `C̃`;
* hence `B' = B - h C̃^{(2)}(B) + O(B³)`: `DB'(0) = I` and `D²B'(0)(X, Y) = -2 h C̃^{(2)}(X, Y)`.

The coordinates `B'_W(B̃) = B'(C B̃)` of `eq:fluctuation-coordinates` (`linearisedForm`,
`linearisedField`) then have the derivative `B̃ ↦ C B̃` and the second derivative
`(B̃, B̃') ↦ -2 h C̃^{(2)}(C B̃, C B̃')` at `B̃ = 0`.  These are the parts of the first and the
second order of the move `B'` in the proof of `lem:remainder-local`(i), which composes them with
the expansion of the action in the move (`eq:action-fluctuation`) to the form of the unit lattice
`eq:unit-form`: the term `-2 ⟨H₁ h C̃^{(2)}(B), 𝐉⟩` is the part of the first order of the action at
the part of the second order of `B'`.

## Main statements

* `IsCoordinateSetting.unitD_zero_apply`, `IsCoordinateSetting.hasFDerivAt_unitD_apply_zero`,
  `IsCoordinateSetting.fderiv_fderiv_unitD_apply_zero`: `D̃(0) = 0`, `DD̃(0) = 0`,
  `D²D̃(0) = 2 C̃^{(2)}` on `𝖼'`.
* `IsCoordinateSetting.analyticAt_unitLinearising_zero`, `IsCoordinateSetting.unitLinearising_zero`,
  `IsCoordinateSetting.hasFDerivAt_unitLinearising_zero`,
  `IsCoordinateSetting.fderiv_fderiv_unitLinearising_zero`: `B ↦ B'` is holomorphic at `0`,
  `B'(0) = 0`, `DB'(0) = I`, `D²B'(0)(X, Y) = -2 h C̃^{(2)}(X, Y)`.
* `IsCoordinateSetting.contDiffAt_linearisedForm_zero`,
  `IsCoordinateSetting.fderiv_linearisedForm_zero`,
  `IsCoordinateSetting.fderiv_fderiv_linearisedForm_zero`: the same for `B'_W(B̃) = B'(C B̃)`.
* `IsRealCoordinateSetting.lieForm_fderiv_linearisedField_zero`,
  `IsRealCoordinateSetting.lieForm_fderiv_fderiv_linearisedField_zero`: in a real setting, the
  derivatives of the function `B'_W(B̃)` on `𝖻'`, extended by zero.

## References

* Core, `prop:unit-linearising`(ii), (iii), `eq:unit-linearising`, `lem:unit-average-bond`(i),
  (iii), `def:unit-average`, `eq:fluctuation-coordinates`, `def:unit-form`,
  `lem:remainder-local`(i).
-/

@[expose] public section

open Filter Asymptotics

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {S : CoordinateSets L m}
  {F V : Config N (L * m)}

variable (r L V) in
/-- The map `μ ↦ (L q_c)⁻¹ μ` at the central bond `b_0(c)`, the term of `c` in `h`
(`unitH_apply`). -/
private def unitHTerm (c : Fin 4 × Site m) :
    Mat →L[ℂ] Form1 N (L * m) :=
  Form1.single (unitCentralBond L c) ∘L Ring.inverse ((L : ℂ) • unitQc r L V c)

private theorem unitH_eq_sum_unitHTerm (cs : Finset (Fin 4 × Site m)) (μ : Form1 N m) :
    unitH r L V cs μ = ∑ c ∈ cs, unitHTerm r L V c (μ c.1 c.2) := by
  rw [unitH_apply]
  rfl

/-- `B' = B - Σ_{c ∈ 𝖼'} (L q_c)⁻¹ D̃(B)(c)` at the central bonds (`unitLinearising_apply`,
`unitH_apply`). -/
private theorem unitLinearising_eq_sub_sum (cs : Finset (Fin 4 × Site m)) :
    unitLinearising r L V cs =
      fun B ↦ B - ∑ c ∈ cs, unitHTerm r L V c (unitD r L V B c.1 c.2) := by
  funext B
  rw [unitLinearising_apply, unitH_eq_sum_unitHTerm]

/-- The forms near `0` are in the ball of the fixed point of `def:unit-average-bond`. -/
private theorem eventually_norm_lt_unitFixedRadius (hr : G.IsLogRadius r) (hL : Odd L) :
    ∀ᶠ B : Form1 N (L * m) in 𝓝 0, ‖B‖ < unitFixedRadius r L :=
  continuous_norm.continuousAt.eventually_lt continuousAt_const
    (by simpa using unitFixedRadius_pos hr.pos hL.pos)

namespace IsCoordinateSetting

section TwoLeM

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
include hV hr hL hm

/-- **`D̃(0) = 0` on `𝖼'`** (Core, `prop:unit-linearising`(ii): `‖D̃(B)(c)‖ ≤ C_ul ‖B‖²`). -/
theorem unitD_zero_apply {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    unitD r L V 0 c.1 c.2 = 0 := by
  simpa using hV.norm_unitD_apply_le hr hL hm (B := 0)
    (by simpa using (unitFixedRadius_pos hr.pos hL.pos).le) hc

/-- **`D̃(·)(c)` is holomorphic at `0`** for `c ∈ 𝖼'` (Core, `lem:unit-average-bond`(iii),
`analyticAt_unitD_apply_comp`). -/
theorem analyticAt_unitD_apply_zero {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    AnalyticAt ℂ (fun B ↦ unitD r L V B c.1 c.2) 0 := by
  exact analyticAt_unitD_apply_comp (V := fun _ ↦ V) hr hL hm
    (fun _ _ ↦ analyticAt_const) analyticAt_id (.of_forall fun _ ↦ hV.near c hc)
    ((eventually_norm_lt_unitFixedRadius hr hL).mono fun B hB ↦
      ((blockNorm_le_norm c B).trans hB.le))

/-- **`B ↦ B'` is holomorphic at `0`** (Core, `prop:unit-linearising`(iii)): `h` reads `D̃` on
`𝖼'` only (`unitH_apply`), where it is holomorphic (`analyticAt_unitD_apply_zero`). -/
theorem analyticAt_unitLinearising_zero :
    AnalyticAt ℂ (unitLinearising r L V S.coarse) 0 := by
  rw [unitLinearising_eq_sub_sum]
  exact analyticAt_id.sub (Finset.analyticAt_fun_sum _ fun c hc ↦
    (unitHTerm r L V c).analyticAt _ |>.comp (hV.analyticAt_unitD_apply_zero hr hL hm hc))

/-- **`B'(0) = 0`** (`unitD_zero_apply`; the argument of
`IsCoordinateSetting.linearisedForm_zero`, read on the forms of the unit lattice). -/
theorem unitLinearising_zero : unitLinearising r L V S.coarse 0 = 0 := by
  rw [unitLinearising_apply, unitH_congr (μ' := 0) fun c hc ↦
    hV.unitD_zero_apply hr hL hm hc, map_zero, sub_zero]

end TwoLeM

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
include hV hr hL hm

/-- **`D̃ = C̃ ∘ B'` near `0` on `𝖼'`** (Core, `eq:unit-linearising`;
`IsCoordinateSetting.unitD_apply_eq_unitC`). -/
theorem unitD_apply_eventuallyEq {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    (fun B ↦ unitD r L V B c.1 c.2) =ᶠ[𝓝 0]
      fun B ↦ unitC r L V (unitLinearising r L V S.coarse B) c.1 c.2 := by
  have : NeZero m := ⟨by omega⟩
  exact (eventually_norm_lt_unitFixedRadius hr hL).mono fun B hB ↦
    hV.unitD_apply_eq_unitC hr hL hm hB.le hc

/-- `C̃(·)(c)` is holomorphic at `0` for `c ∈ 𝖼'`
(`IsNearTrivialWith.analyticOnNhd_unitC_apply`). -/
private theorem analyticAt_unitC_apply_zero {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    AnalyticAt ℂ (fun B ↦ unitC r L V B c.1 c.2) 0 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  exact h.analyticOnNhd_unitC_apply hr hL (by omega)
    (unitNearRadius_le_unitRadius_div_four hr.pos hL.pos) 0
    (by simpa using unitRadius_pos hr.pos hL.pos)

/-- **`DD̃(0) = 0` on `𝖼'`** (Core, `prop:unit-linearising`(ii)): `D̃ = C̃ ∘ B'` near `0`, and
`DC̃(0) = 0` (`lem:unit-average-bond`(i), `hasFDerivAt_unitC_apply_zero`). -/
theorem hasFDerivAt_unitD_apply_zero {c : Fin 4 × Site m} (hc : c ∈ S.coarse) :
    HasFDerivAt (fun B ↦ unitD r L V B c.1 c.2) (0 : Form1 N (L * m) →L[ℂ] Mat) 0 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  have hC := hasFDerivAt_unitC_apply_zero hr hL (by omega) h
  rw [← hV.unitLinearising_zero hr hL (by omega)] at hC
  have hK := (hV.analyticAt_unitLinearising_zero hr hL (by omega)).differentiableAt.hasFDerivAt
  simpa using (hC.comp (0 : Form1 N (L * m)) hK).congr_of_eventuallyEq
    (hV.unitD_apply_eventuallyEq hr hL hm hc)

/-- **`DB'(0) = I`** (`hasFDerivAt_unitD_apply_zero`). -/
theorem hasFDerivAt_unitLinearising_zero :
    HasFDerivAt (unitLinearising r L V S.coarse)
      (ContinuousLinearMap.id ℂ (Form1 N (L * m))) 0 := by
  rw [unitLinearising_eq_sub_sum]
  simpa using (hasFDerivAt_id (0 : Form1 N (L * m))).sub (HasFDerivAt.fun_sum fun c hc ↦
    (unitHTerm r L V c).hasFDerivAt.comp (0 : Form1 N (L * m))
      (hV.hasFDerivAt_unitD_apply_zero hr hL hm hc))

/-- **`D²D̃(0)(X, Y) = 2 C̃^{(2)}(X, Y)` on `𝖼'`** (Core, `prop:unit-linearising`(ii)): the part
of the second order of `D̃ = C̃ ∘ B'` is that of `C̃`, since `DB'(0) = I` and `DC̃(0) = 0`. -/
theorem fderiv_fderiv_unitD_apply_zero {c : Fin 4 × Site m} (hc : c ∈ S.coarse)
    (X Y : Form1 N (L * m)) :
    fderiv ℂ (fderiv ℂ fun B ↦ unitD r L V B c.1 c.2) 0 X Y =
      (2 : ℂ) • unitC2Bilin r L V X Y c.1 c.2 := by
  obtain ⟨u, A, h⟩ := hV.near c hc
  have hK := hV.analyticAt_unitLinearising_zero hr hL (by omega)
  have hK₀ := hV.unitLinearising_zero hr hL (by omega)
  have hC : ContDiffAt ℂ 2 (fun B ↦ unitC r L V B c.1 c.2) (unitLinearising r L V S.coarse 0) := by
    rw [hK₀]
    exact (hV.analyticAt_unitC_apply_zero hr hL hm hc).contDiffAt
  have hC₁ : fderiv ℂ (fun B ↦ unitC r L V B c.1 c.2) 0 = 0 :=
    (hasFDerivAt_unitC_apply_zero hr hL (by omega) h).fderiv
  rw [(hV.unitD_apply_eventuallyEq hr hL hm hc).fderiv.fderiv_eq,
    show (fun B ↦ unitC r L V (unitLinearising r L V S.coarse B) c.1 c.2) =
      (fun B ↦ unitC r L V B c.1 c.2) ∘ unitLinearising r L V S.coarse from rfl,
    fderiv_fderiv_comp_apply hC hK.contDiffAt, hK₀, hC₁,
    (hV.hasFDerivAt_unitLinearising_zero hr hL hm).fderiv, unitC2Bilin_apply, smul_smul]
  simp

/-- **`D²B'(0)(X, Y) = -2 h C̃^{(2)}(X, Y)`** (Core, `prop:unit-linearising`(iii)):
`B' = B - h D̃(B)` and `D²D̃(0) = 2 C̃^{(2)}` on `𝖼'` (`fderiv_fderiv_unitD_apply_zero`). -/
theorem fderiv_fderiv_unitLinearising_zero (X Y : Form1 N (L * m)) :
    fderiv ℂ (fderiv ℂ (unitLinearising r L V S.coarse)) 0 X Y =
      -((2 : ℂ) • unitH r L V S.coarse (unitC2Bilin r L V X Y)) := by
  have h : unitLinearising r L V S.coarse =
      fun B ↦ B + ∑ c ∈ S.coarse, (-unitHTerm r L V c) (unitD r L V B c.1 c.2) := by
    rw [unitLinearising_eq_sub_sum]
    funext B
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    rfl
  have hD : ∀ c ∈ S.coarse, ContDiffAt ℂ 2 (fun B ↦ unitD r L V B c.1 c.2) 0 := fun c hc ↦
    (hV.analyticAt_unitD_apply_zero hr hL (by omega) hc).contDiffAt
  have hid : fderiv ℂ (fderiv ℂ fun B : Form1 N (L * m) ↦ B) 0 = 0 := by
    rw [show fderiv ℂ (fun B : Form1 N (L * m) ↦ B) = fun _ ↦ ContinuousLinearMap.id ℂ _ from
      funext fun _ ↦ fderiv_fun_id]
    exact fderiv_const_apply _
  set g : Form1 N (L * m) → Form1 N (L * m) :=
    fun B ↦ ∑ c ∈ S.coarse, (-unitHTerm r L V c) (unitD r L V B c.1 c.2)
  have hg : ∀ c ∈ S.coarse,
      ContDiffAt ℂ 2 (fun B ↦ (-unitHTerm r L V c) (unitD r L V B c.1 c.2)) 0 := fun c hc ↦
    (-unitHTerm r L V c).contDiff.contDiffAt.comp _ (hD c hc)
  rw [h, fderiv_fderiv_add (f := fun B ↦ B) (g := g) contDiff_id.contDiffAt
    (ContDiffAt.sum hg), fderiv_fderiv_sum _ hg, hid]
  simp only [zero_add, sum_apply, unitH_eq_sum_unitHTerm, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [show (fun B ↦ (-unitHTerm r L V c) (unitD r L V B c.1 c.2)) =
      fun B ↦ (-unitHTerm r L V c) ((fun B ↦ unitD r L V B c.1 c.2) B) from rfl,
    (-unitHTerm r L V c).fderiv_fderiv_comp_left_apply (hD c hc),
    hV.fderiv_fderiv_unitD_apply_zero hr hL hm hc, map_smul]
  simp

end IsCoordinateSetting

/-! ### The coordinates `B'_W(B̃) = B'(C B̃)` -/

section Coordinates

variable {hG : G.LieInput}

/-- The real-linear map `B̃ ↦ C B̃` of the functions on `𝖻^*` with values in `𝔤`, extended by
zero (`lieForm`), to the forms of the unit lattice; `B'_W(B̃) = B'(C B̃)` (`linearisedForm`). -/
private def unitProjLieForm (hG : G.LieInput) (V : Config N (L * m)) (S : CoordinateSets L m) :
    (S.starBonds → LieSpace hG) →L[ℝ] Form1 N (L * m) :=
  (unitProj r L V S.coarse).restrictScalars ℝ ∘L
    LinearMap.toContinuousLinearMap (lieForm hG S.starBonds)

private theorem unitProjLieForm_apply (B : S.starBonds → LieSpace hG) :
    unitProjLieForm (r := r) hG V S B = unitProj r L V S.coarse (lieForm hG S.starBonds B) :=
  rfl

private theorem linearisedForm_eq_comp :
    linearisedForm hG r L S V = unitLinearising r L V S.coarse ∘ unitProjLieForm (r := r) hG V S :=
  rfl

namespace IsCoordinateSetting

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
include hV hr hL hm

private theorem contDiffAt_unitLinearising_unitProjLieForm :
    ContDiffAt ℂ 2 (unitLinearising r L V S.coarse) (unitProjLieForm (r := r) hG V S 0) := by
  rw [map_zero]
  exact (hV.analyticAt_unitLinearising_zero hr hL (by omega)).contDiffAt

/-- **`B̃ ↦ B'_W(B̃)` is of class `C²` at `0`** (`analyticAt_unitLinearising_zero`). -/
theorem contDiffAt_linearisedForm_zero : ContDiffAt ℝ 2 (linearisedForm hG r L S V) 0 := by
  rw [linearisedForm_eq_comp]
  exact (hV.contDiffAt_unitLinearising_unitProjLieForm hr hL hm).restrict_scalars ℝ |>.comp _
    (unitProjLieForm hG V S).contDiff.contDiffAt

/-- **The derivative of `B'_W` at `0` is `C`** (Core, `eq:fluctuation-coordinates`,
`prop:unit-linearising`(iii): `DB'(0) = I`): `DB'_W(0) B̃ = C B̃`. -/
theorem fderiv_linearisedForm_zero (B : S.starBonds → LieSpace hG) :
    fderiv ℝ (linearisedForm hG r L S V) 0 B =
      unitProj r L V S.coarse (lieForm hG S.starBonds B) := by
  have hK := hV.hasFDerivAt_unitLinearising_zero hr hL hm
  rw [← map_zero (unitProjLieForm (r := r) hG V S)] at hK
  rw [linearisedForm_eq_comp,
    ((hK.restrictScalars ℝ).comp 0 (unitProjLieForm hG V S).hasFDerivAt).fderiv]
  rfl

/-- **The second derivative of `B'_W` at `0` is `-2 h C̃^{(2)}(C ·, C ·)`** (Core,
`eq:fluctuation-coordinates`, `prop:unit-linearising`(iii);
`fderiv_fderiv_unitLinearising_zero`). -/
theorem fderiv_fderiv_linearisedForm_zero (B B' : S.starBonds → LieSpace hG) :
    fderiv ℝ (fderiv ℝ (linearisedForm hG r L S V)) 0 B B' =
      -((2 : ℂ) • unitH r L V S.coarse (unitC2Bilin r L V
        (unitProj r L V S.coarse (lieForm hG S.starBonds B))
        (unitProj r L V S.coarse (lieForm hG S.starBonds B')))) := by
  have hK := hV.contDiffAt_unitLinearising_unitProjLieForm (hG := hG) hr hL hm
  rw [linearisedForm_eq_comp, show unitLinearising r L V S.coarse ∘ unitProjLieForm hG V S =
      fun B ↦ unitLinearising r L V S.coarse (unitProjLieForm (r := r) hG V S B) from rfl,
    (unitProjLieForm hG V S).fderiv_fderiv_comp_right_apply (hK.restrict_scalars ℝ),
    hK.fderiv_fderiv_restrictScalars_apply, map_zero,
    hV.fderiv_fderiv_unitLinearising_zero hr hL hm]
  rfl

/-- **`B̃ ↦ B'_W(B̃)` on `𝖻'` is of class `C²` at `0`** (`linearisedField`,
`contDiffAt_linearisedForm_zero`). -/
theorem contDiffAt_linearisedField_zero : ContDiffAt ℝ 2 (linearisedField hG r L S V) 0 := by
  rw [show linearisedField hG r L S V =
      fun B ↦ LinearMap.toContinuousLinearMap (lieRestrict hG S.fine) (linearisedForm hG r L S V B)
    from funext fun B ↦ linearisedField_eq_lieRestrict hG r L S V B]
  exact (LinearMap.toContinuousLinearMap _).contDiff.contDiffAt.comp _
    (hV.contDiffAt_linearisedForm_zero hr hL hm)

end IsCoordinateSetting

namespace IsRealCoordinateSetting

variable (hS : IsRealCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L)
  (hm : 3 ≤ m)
include hS hr hL hm

/-- In a real setting, `B'_W` as a form is the extension by zero of the function `B'_W` on `𝖻'`
near `0` (`IsRealCoordinateSetting.lieForm_linearisedField`). -/
theorem lieForm_linearisedField_eventuallyEq :
    (fun B ↦ lieForm hG S.fine (linearisedField hG r L S V B)) =ᶠ[𝓝 0]
      linearisedForm hG r L S V := by
  have hlt : ∀ᶠ B in 𝓝 (0 : S.starBonds → LieSpace hG),
      ‖unitProjLieForm (r := r) hG V S B‖ < unitFixedRadius r L :=
    ((unitProjLieForm hG V S).continuous.tendsto' 0 0 (map_zero _)).eventually
      (eventually_norm_lt_unitFixedRadius hr hL)
  exact hlt.mono fun B hB ↦ hS.lieForm_linearisedField hr hL (by omega) hB.le

/-- **The derivative of `B'_W` on `𝖻'` at `0`, extended by zero, is `C`** (Core,
`eq:fluctuation-coordinates`): in a real setting,
`lieForm (DB'_W(0) B̃) = C B̃` (`IsCoordinateSetting.fderiv_linearisedForm_zero`). -/
theorem lieForm_fderiv_linearisedField_zero (B : S.starBonds → LieSpace hG) :
    lieForm hG S.fine (fderiv ℝ (linearisedField hG r L S V) 0 B) =
      unitProj r L V S.coarse (lieForm hG S.starBonds B) := by
  have hlam := (hS.toIsCoordinateSetting.contDiffAt_linearisedField_zero (hG := hG) hr hL
    hm).differentiableAt (by norm_num)
  rw [← hS.toIsCoordinateSetting.fderiv_linearisedForm_zero hr hL hm,
    ← (hS.lieForm_linearisedField_eventuallyEq hr hL hm).fderiv_eq]
  exact ((LinearMap.toContinuousLinearMap (lieForm hG S.fine)).fderiv_comp_left_apply hlam B).symm

/-- **The second derivative of `B'_W` on `𝖻'` at `0`, extended by zero, is
`-2 h C̃^{(2)}(C ·, C ·)`** (Core, `eq:fluctuation-coordinates`, `prop:unit-linearising`(iii)): in
a real setting (`IsCoordinateSetting.fderiv_fderiv_linearisedForm_zero`). -/
theorem lieForm_fderiv_fderiv_linearisedField_zero (B B' : S.starBonds → LieSpace hG) :
    lieForm hG S.fine (fderiv ℝ (fderiv ℝ (linearisedField hG r L S V)) 0 B B') =
      -((2 : ℂ) • unitH r L V S.coarse (unitC2Bilin r L V
        (unitProj r L V S.coarse (lieForm hG S.starBonds B))
        (unitProj r L V S.coarse (lieForm hG S.starBonds B')))) := by
  rw [← hS.toIsCoordinateSetting.fderiv_fderiv_linearisedForm_zero hr hL hm,
    ← (hS.lieForm_linearisedField_eventuallyEq hr hL hm).fderiv.fderiv_eq]
  exact ((LinearMap.toContinuousLinearMap (lieForm hG S.fine)).fderiv_fderiv_comp_left_apply
    (hS.toIsCoordinateSetting.contDiffAt_linearisedField_zero (hG := hG) hr hL hm) B B').symm

end IsRealCoordinateSetting

end Coordinates

end WilsonLoop

end CoreLean
