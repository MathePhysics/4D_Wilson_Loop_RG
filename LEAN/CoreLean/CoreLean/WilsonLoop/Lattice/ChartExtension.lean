module

public import CoreLean.LP5a
public import CoreLean.NearDerivIIIComplex
public import CoreLean.RetainedHaarDensity
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace

/-!
# Holomorphic extensions in exponential charts do not depend on the centre of the chart

Let `J` be a function of the fields `V : ι → G` with values in a gauge group `G`.  Near a field `V`
it may have a holomorphic extension in the chart `B ↦ e^{iB} V`: a holomorphic function `F` of the
`B` with values in `𝔤^c`, `‖B‖ < r`, with `F(B) = J(e^{iB} V)` where `B` has values in `𝔤`.  A
configuration with values in `G^c` near the fields has the form `e^{iB} V` for many `V`, its *real
parts*.  This file shows that the value of the extension there does not depend on `V`, so that the
extensions at the fields of a set define one function of the configuration.

The argument is that of Core `lem:derived-real-part`, for an arbitrary `J`.

## Main definitions

* `CoreLean.GaugeGroup.IsChartExtension`: `F` is a holomorphic extension of `J` in the chart at `V`,
  on the ball of radius `r`.

## Main statements

* `CoreLean.GaugeGroup.eq_zero_of_forall_mem_lie`: a holomorphic function on a ball of the fields
  with values in `𝔤^c` which vanishes at those with values in `𝔤` is zero.
* `CoreLean.GaugeGroup.exists_isChartExtension_apply_eq`: two extensions, in the charts at `V` and
  `V'`, have the same value at `e^{iB} V = e^{iB'} V'`.
* `CoreLean.GaugeGroup.exists_common_chartExtension`: the extensions at the fields of a set are the
  expressions in the charts of one function on the configurations `ι → GL_N(ℂ)`.

## Implementation notes

The number `c` depends on `G` only: below it the logarithm of an element of `G` near `1` lies in
`i𝔤` (`lem:logarithm`(ii)).  For `‖B‖, ‖B'‖ < ρ ≤ c` the change of the chart takes the ball of
radius `2ρ` into that of radius `8ρ`, which is why `8ρ < r` is asked.

## References

* Core, `lem:derived-real-part`, `lem:real-points`(i), `lem:logarithm`, `lem:product`;
  `prop:box-denominator` ("The extension") for the use.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup

open RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A holomorphic extension of `J` in the chart at `V`**: `F` is holomorphic on the fields `B`
with values in `𝔤^c` and `‖B‖ < r`, and `F(B) = J(e^{iB} V)` if `B` has values in `𝔤`. -/
structure IsChartExtension (J : (ι → G.carrier) → E) (V : ι → G.carrier) (r : ℝ)
    (F : (ι → G.lieCSubmodule hG) → E) : Prop where
  /-- `F` is holomorphic on the ball. -/
  differentiableOn : DifferentiableOn ℂ F (ball 0 r)
  /-- At the fields with values in `𝔤`, `F` is `J` at the moved field. -/
  eq_of_mem_lie : ∀ B : ι → G.lieCSubmodule hG, ‖B‖ < r →
    (∀ i, (B i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → ∀ V' : ι → G.carrier,
      (∀ i, (V' i : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • (B i).1) * V i) → F B = J V'

namespace IsChartExtension

variable {J : (ι → G.carrier) → E} {V : ι → G.carrier} {r r' : ℝ}
  {F : (ι → G.lieCSubmodule hG) → E}

/-- An extension on a ball is one on every smaller ball. -/
theorem mono (h : IsChartExtension J V r F) (hr : r' ≤ r) : IsChartExtension J V r' F where
  differentiableOn := h.differentiableOn.mono (ball_subset_ball hr)
  eq_of_mem_lie B hB := h.eq_of_mem_lie B (hB.trans_le hr)

/-- The value at the centre. -/
theorem apply_zero (h : IsChartExtension J V r F) (hr : 0 < r) : F 0 = J V :=
  h.eq_of_mem_lie 0 (by simpa using hr) (fun _ ↦ G.zero_mem_lie) V fun i ↦ by simp

end IsChartExtension

/-- **A holomorphic function on a ball of the fields with values in `𝔤^c` is determined by its
values at the fields with values in `𝔤`** (Core `lem:real-points`(i), upstream's
`real_points_lieC`). -/
theorem eq_zero_of_forall_mem_lie [CompleteSpace E] (hGc : IsClosed G.mats) {r : ℝ}
    {F : (ι → G.lieCSubmodule hG) → E} (hF : DifferentiableOn ℂ F (ball 0 r))
    (h : ∀ Y, ‖Y‖ < r → (∀ i, (Y i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → F Y = 0)
    {B : ι → G.lieCSubmodule hG} (hB : ‖B‖ < r) : F B = 0 :=
  real_points_lieC G hGc hG
    (V := {Y | (∀ i, (Y i : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) ∧ ‖Y‖ < r}) isOpen_ball
    (convex_ball _ _) (fun _ hY ↦ mem_ball_zero_iff.2 hY.2) (fun _ hY ↦ hY.1)
    (fun Y₀ hY₀ ↦ ⟨r - ‖Y₀‖, sub_pos.2 hY₀.2, fun Y hYl hYn ↦ ⟨hYl, by
      linarith [norm_le_norm_add_norm_sub' Y Y₀]⟩⟩)
    ⟨0, fun _ ↦ G.zero_mem_lie, by simpa using (norm_nonneg B).trans_lt hB⟩ hF
    (fun Y hY ↦ h Y hY.2 hY.1) B (mem_ball_zero_iff.2 hB)

variable [NeZero N]

/-- **The value of an extension does not depend on the centre of the chart** (Core
`lem:derived-real-part`, for an arbitrary function `J`): there is `c > 0`, depending on `G` only,
such that extensions `F`, `F'` of `J` in the charts at `V` and `V'`, on the ball of radius `r`,
satisfy `F(B) = F'(B')` whenever `e^{iB} V = e^{iB'} V'` with `‖B‖, ‖B'‖ < ρ`, `ρ ≤ c`, `8ρ < r`.

The field `V' V⁻¹ = e^{iR}` is near `1` with `R` in `𝔤`; both `Y ↦ F'(Y)` and
`Y ↦ F(Ψ(Y, R))`, with `e^{iΨ(Y, R)} = e^{iY} e^{iR}`, are holomorphic on `‖Y‖ < 2ρ` and equal to
`J(e^{iY} V')` for `Y` with values in `𝔤`, hence equal (`lem:real-points`(i)). -/
theorem exists_isChartExtension_apply_eq (hGc : IsClosed G.mats) :
    ∃ c > (0 : ℝ), ∀ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] {J : (ι → G.carrier) → E} {V V' : ι → G.carrier} {r ρ : ℝ}
      {F F' : (ι → G.lieCSubmodule hG) → E}, IsChartExtension J V r F →
      IsChartExtension J V' r F' → ρ ≤ c → 8 * ρ < r → ∀ {B B' : ι → G.lieCSubmodule hG},
      ‖B‖ < ρ → ‖B'‖ < ρ → (∀ i, expU (Complex.I • (B i).1) * (V i : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        expU (Complex.I • (B' i).1) * V' i) → F B = F' B' := by
  obtain ⟨c, hc, hc64, hR⟩ := derived_R G hGc
  refine ⟨c, hc, ?_⟩
  intro ι E _ _ _ _ J V V' r ρ F F' hF hF' hρc hρr B B' hB hB' hBB'
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hB
  have hρ64 : ρ ≤ 1 / 64 := hρc.trans hc64
  have hlog := log_two_gt_eighth
  -- the change of the centre, `V' = e^{iR} V` with `R` in `𝔤`
  let R (i : ι) : Matrix (Fin N) (Fin N) ℂ := psi (-(B' i).1) (B i).1
  have hRi (i) := hR (V i) (V' i) _ (B i).1 (B' i).1 ρ (V i).2 (V' i).2 rfl
    (by simpa using (congrArg Units.val (hBB' i)).symm) ((norm_le_pi_norm B i).trans hB.le)
    ((norm_le_pi_norm B' i).trans hB'.le) hρc
  -- the change of the chart
  let β (Y : ι → G.lieCSubmodule hG) : ι → G.lieCSubmodule hG :=
    projL hG fun i ↦ psi (Y i).1 (R i)
  have hY {Y : ι → G.lieCSubmodule hG} (h : ‖Y‖ < 2 * ρ) (i) : ‖(Y i).1‖ ≤ 2 * ρ :=
    (norm_le_pi_norm Y i).trans h.le
  have hβ {Y : ι → G.lieCSubmodule hG} (h : ‖Y‖ < 2 * ρ) (i) : (β Y i).1 = psi (Y i).1 (R i) :=
    lieCProj_coe hG (psi_mem hG (Y i).2 (G.lie_subset_lieC (hRi i).2.2)
      (by linarith [hY h i, (hRi i).2.1]))
  have hβr {Y : ι → G.lieCSubmodule hG} (h : ‖Y‖ < 2 * ρ) : ‖β Y‖ < r :=
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (congrArg norm (hβ h i)).trans_le (derived_beta (hRi i).2.1 (hY h i) hρ64).2).trans_lt hρr
  have hβd : DifferentiableOn ℂ β (ball 0 (2 * ρ)) := fun Y hYb ↦ by
    have h := mem_ball_zero_iff.1 hYb
    refine ((projL hG).differentiableAt.comp Y
      (differentiableAt_pi.2 fun i ↦ ?_)).differentiableWithinAt
    have hp := (analyticOnNhd_psi ((Y i).1, R i)
      (show ‖(Y i).1‖ + ‖R i‖ < Real.log 2 by linarith [hY h i, (hRi i).2.1])).differentiableAt
    exact hp.comp (f := fun Y : ι → G.lieCSubmodule hG ↦ ((Y i).1, R i)) Y
      (((G.lieCSubmodule hG).subtypeL.differentiableAt.comp Y
        (differentiableAt_apply (𝕜 := ℂ) i Y)).prodMk (differentiableAt_const _))
  -- the two functions agree at the fields with values in `𝔤`, hence on the ball
  have key := eq_zero_of_forall_mem_lie hGc (r := 2 * ρ) (F := fun Y ↦ F (β Y) - F' Y)
    ((hF.differentiableOn.comp hβd fun Y hY ↦ mem_ball_zero_iff.2
      (hβr (mem_ball_zero_iff.1 hY))).sub
        (hF'.differentiableOn.mono (ball_subset_ball (by linarith)))) ?_
    (show ‖B'‖ < 2 * ρ by linarith)
  · rw [← sub_eq_zero.1 key]
    refine congrArg F (funext fun i ↦ Subtype.ext ?_)
    rw [hβ (by linarith)]
    refine (derived_beta_at ((norm_le_pi_norm B i).trans hB.le)
      ((norm_le_pi_norm B' i).trans hB'.le) (hRi i).2.1 hρ64 ?_).symm
    rw [(hRi i).1, Units.val_mul, ← mul_assoc]
    have := congrArg Units.val (hBB' i)
    simp only [Units.val_mul, expU_val] at this
    exact (congrArg (· * (((V i : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) this.symm).trans (by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        rfl)
  · intro Y hYn hYl
    let W (i : ι) : G.carrier := ⟨expU (Complex.I • (Y i).1) * V' i,
      G.carrier.mul_mem (expU_I_smul_mem (hYl i)) (V' i).2⟩
    refine sub_eq_zero.2 ((hF.eq_of_mem_lie _ (hβr hYn) (fun i ↦ ?_) W fun i ↦ Units.ext ?_).trans
      (hF'.eq_of_mem_lie Y (by linarith) hYl W fun i ↦ rfl).symm)
    · rw [hβ hYn]
      exact RetainedUnit.psi_mem_lie_ball hGc (hYl i) (hRi i).2.2
        (by linarith [hY hYn i, (hRi i).2.1])
    · simp only [W, Units.val_mul, expU_val]
      rw [hβ hYn, (derived_beta (hRi i).2.1 (hY hYn i) hρ64).1, (hRi i).1, mul_assoc,
        ← Units.val_mul, inv_mul_cancel_right]

/-- **The extensions in the charts at the fields of a set are one function of the configuration**
(Core `prop:box-denominator`, "The extension", where a function of the averages of a gauge field is
continued to those of a configuration with values in `G^c`): there is `c > 0`, depending on `G`
only, such that for a set `S` of fields, with an extension `F V` of `J` on the ball of radius `r` in
the chart at every `V ∈ S`, and `ρ ≤ c`, `8ρ < r`, a function `J'` on the configurations has
`J'(e^{iB} V) = F V B` for all `V ∈ S` and `‖B‖ < ρ`. -/
theorem exists_common_chartExtension (hGc : IsClosed G.mats) :
    ∃ c > (0 : ℝ), ∀ {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] {J : (ι → G.carrier) → E} {S : Set (ι → G.carrier)} {r ρ : ℝ}
      {F : (ι → G.carrier) → (ι → G.lieCSubmodule hG) → E},
      (∀ V ∈ S, IsChartExtension J V r (F V)) → ρ ≤ c → 8 * ρ < r →
      ∃ J' : (ι → (Matrix (Fin N) (Fin N) ℂ)ˣ) → E, ∀ V ∈ S, ∀ B : ι → G.lieCSubmodule hG,
        ‖B‖ < ρ → J' (fun i ↦ expU (Complex.I • (B i).1) * V i) = F V B := by
  classical
  obtain ⟨c, hc, H⟩ := exists_isChartExtension_apply_eq (hG := hG) hGc
  refine ⟨c, hc, fun {ι E _ _ _ _ J S r ρ F} hF hρc hρr ↦ ?_⟩
  let p (W : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (x : (ι → G.carrier) × (ι → G.lieCSubmodule hG)) : Prop :=
    x.1 ∈ S ∧ ‖x.2‖ < ρ ∧ W = fun i ↦ expU (Complex.I • (x.2 i).1) * x.1 i
  refine ⟨fun W ↦ if h : ∃ x, p W x then F h.choose.1 h.choose.2 else 0, fun V hV B hB ↦ ?_⟩
  have h : ∃ x, p (fun i ↦ expU (Complex.I • (B i).1) * V i) x := ⟨(V, B), hV, hB, rfl⟩
  refine (dite_eq_left h).trans ?_
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  exact H (hF _ h₁) (hF V hV) hρc hρr h₂ hB fun i ↦ (congrFun h₃ i).symm

end CoreLean.GaugeGroup
