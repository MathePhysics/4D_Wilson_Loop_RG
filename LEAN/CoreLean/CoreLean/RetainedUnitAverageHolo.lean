module

public import CoreLean.RetainedUnitAverageBond
public import CoreLean.SFAnalytic
public import CoreLean.PairDirichletQuadraticAnalytic

@[expose] public section

/-!
# `lem:unit-average-bond`(i), (iii): holomorphy in `A` at a fixed `u`

BALABAN_CORE.tex (`1936e8b411ec`, line 7572). At a fixed gauge transformation `u` with `u(c₋) = id` and values in `G`
the configuration of the lemma is `V_A = (e^{iA})^{u⁻¹}` on the bonds of `B¹(c)` (`VA u A`). By the covariance
`eq:unit-average-gauge`, `F(V_A; B) = G(A|_c, TB)` for every `A`, so that `F(V_A; B)` is holomorphic in `(A, B)`; its
partial derivative `L Q̃(V_A)` in `B` at `0`, the map `Lq_c`, its inverse, and `ι`, are then holomorphic in `A`, and the
selected fixed point `D̃(B)(c)` is holomorphic in `(A, B)` by the fixed-point theorem with parameters.

* `unitLog_VA_analyticAt`: `(A, B) ↦ F(V_A; B)` is holomorphic where `‖A‖_c, ‖B‖_c < r₀`;
* `Ct_VA_analyticAt`: `(A, X) ↦ C̃(X)(c)` at `V_A` is holomorphic there;
* `Dt_VA_analyticAt`: `(A, B) ↦ D̃(B)(c)` at `V_A` is holomorphic at every `(A₀, B₀)` where `A₀` satisfies the
  hypothesis of the lemma and `‖B₀‖_c < a₇`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ} {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}

lemma normC_zero : normC y h μ (0 : Form1 N n) = 0 := by
  have := normC_smul (h := h) y μ (0 : ℂ) (0 : Form1 N n)
  simpa using this

/-- `L Q̃(V) = D_BF(V; 0)` for every configuration. -/
lemma LQt_gen (V : Config N n) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h = fderiv ℂ (fun B => unitLog V B y μ h) 0 := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Qt, Qpl, smul_smul, mul_inv_cancel₀ hL, one_smul]; rfl

/-- `C̃(X)(c) = F(V; X) - D_BF(V; 0)X` for every configuration. -/
lemma Ct_gen (V : Config N n) (X : Form1 N n) :
    Ct V X y μ h = unitLog V X y μ h - fderiv ℂ (fun B => unitLog V B y μ h) 0 X := by
  rw [Ct, ← ContinuousLinearMap.smul_apply, LQt_gen]

/-- `Lq_c = D_BF(V; 0) ∘ δ_c` for every configuration. -/
lemma Lqc_gen (V : Config N n) : ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h =
    (fderiv ℂ (fun B => unitLog V B y μ h) 0).comp (deltaB (bZero y μ h)) := by
  rw [qc, ← LQt_gen, ContinuousLinearMap.smul_comp]

section FixedGauge

variable (hn : 4 * h + 2 ≤ n) (hu0 : u y = 1) (huG : ∀ z, InBc y h μ z → u z ∈ G.carrier)

include huG in
lemma norm_Tmap_of (B : Form1 N n) : ‖Tmap y μ h u B‖ = normC y h μ B := by
  rw [Tmap_apply, ← normC, normC_AdF huG]

include hn hu0 in
/-- **`F(V_A; B) = G(A|_c, TB)`** for every `A`. -/
lemma unitLog_VA (A B : Form1 N n) :
    unitLog (VA u A) B y μ h = Gfun y μ h (restrictC y h μ A) (Tmap y μ h u B) := by
  rw [unitLog_reduce hn hu0 (fun ν z _ => VA_gauge u A ν z), Gfun_restrict_left hn,
    Gfun_restrict_right hn (A' := restrictC y h μ A)]
  rfl

include hn hu0 huG in
/-- **(i), holomorphy in `(A, B)`**: `(A, B) ↦ F(V_A; B)` is holomorphic where `‖A‖_c, ‖B‖_c < r₀`. -/
theorem unitLog_VA_analyticAt (hrM : 0 < rM) {A₀ B₀ : Form1 N n} (hA : normC y h μ A₀ < r0 h rM)
    (hB : normC y h μ B₀ < r0 h rM) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => unitLog (VA u p.1) p.2 y μ h) (A₀, B₀) := by
  have e : (fun p : Form1 N n × Form1 N n => unitLog (VA u p.1) p.2 y μ h) =
      (fun q : Form1 N n × Form1 N n => Gfun y μ h q.1 q.2) ∘
        (fun p : Form1 N n × Form1 N n => (restrictCL y h μ p.1, Tmap y μ h u p.2)) := by
    funext p; exact unitLog_VA hn hu0 p.1 p.2
  rw [e]
  have hl : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (restrictCL y h μ p.1, Tmap y μ h u p.2)) (A₀, B₀) :=
    (((restrictCL y h μ).analyticAt _).comp analyticAt_fst).prod (((Tmap y μ h u).analyticAt _).comp analyticAt_snd)
  refine AnalyticAt.comp ?_ hl
  have hs : Lr h * (normC y h μ A₀ + normC y h μ B₀) ≤ 1 / 128 := by
    have h1 := Lr_mul_r0 h rM
    have hL := Lr_pos h
    nlinarith
  refine Gfun_analyticAt y μ _ ?_
  show Lr h * (normC y h μ A₀ + ‖Tmap y μ h u B₀‖) ≤ 1 / 128
  rw [norm_Tmap_of huG]; exact hs

include hn hu0 huG in
/-- `A ↦ D_BF(V_A; 0)` is holomorphic where `‖A‖_c < r₀`. -/
lemma dF_VA_analyticAt (hrM : 0 < rM) {A₀ : Form1 N n} (hA : normC y h μ A₀ < r0 h rM) :
    AnalyticAt ℂ (fun A => fderiv ℂ (fun B => unitLog (VA u A) B y μ h) 0) A₀ := by
  have h0 : normC y h μ (0 : Form1 N n) < r0 h rM := by rw [normC_zero]; exact r0_pos hrM
  have h1 := WalkLocal.partial_fderiv_joint_analyticAt
    (f := fun p : Form1 N n × Form1 N n => unitLog (VA u p.1) p.2 y μ h) (unitLog_VA_analyticAt hn hu0 huG hrM hA h0)
  have h2 : AnalyticAt ℂ (fun A : Form1 N n => (A, (0 : Form1 N n))) A₀ := analyticAt_id.prod analyticAt_const
  have h3 := h1.comp_of_eq h2 rfl
  exact h3

include hn hu0 huG in
/-- **`(A, X) ↦ C̃(X)(c)` at `V_A`** is holomorphic where `‖A‖_c, ‖X‖_c < r₀`. -/
theorem Ct_VA_analyticAt (hrM : 0 < rM) {A₀ X₀ : Form1 N n} (hA : normC y h μ A₀ < r0 h rM)
    (hX : normC y h μ X₀ < r0 h rM) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Ct (VA u p.1) p.2 y μ h) (A₀, X₀) := by
  have e : (fun p : Form1 N n × Form1 N n => Ct (VA u p.1) p.2 y μ h) = fun p =>
      unitLog (VA u p.1) p.2 y μ h - fderiv ℂ (fun B => unitLog (VA u p.1) B y μ h) 0 p.2 := by
    funext p; exact Ct_gen _ p.2
  rw [e]
  refine (unitLog_VA_analyticAt hn hu0 huG hrM hA hX).sub ?_
  exact SFAnalytic.clm_apply_analyticAt ((dF_VA_analyticAt hn hu0 huG hrM hA).comp_of_eq analyticAt_fst rfl)
    analyticAt_snd

include hn hu0 huG in
/-- `A ↦ Lq_c(V_A)` is holomorphic where `‖A‖_c < r₀`. -/
lemma Lqc_VA_analyticAt (hrM : 0 < rM) {A₀ : Form1 N n} (hA : normC y h μ A₀ < r0 h rM) :
    AnalyticAt ℂ (fun A => ((2 * h + 1 : ℕ) : ℂ) • qc (VA u A) y μ h) A₀ := by
  have e : (fun A => ((2 * h + 1 : ℕ) : ℂ) • qc (VA u A) y μ h) = fun A =>
      ((ContinuousLinearMap.compL ℂ Mat (Form1 N n) Mat).flip (deltaB (bZero y μ h)))
        (fderiv ℂ (fun B => unitLog (VA u A) B y μ h) 0) := by
    funext A; rw [Lqc_gen]; rfl
  rw [e]
  have h1 := (ContinuousLinearMap.analyticAt (E := Form1 N n →L[ℂ] Mat) (F := Mat →L[ℂ] Mat)
    ((ContinuousLinearMap.compL ℂ Mat (Form1 N n) Mat).flip (deltaB (bZero y μ h))) _).comp_of_eq (dF_VA_analyticAt hn hu0 huG hrM hA) rfl
  exact h1

include hn hu0 huG in
/-- `(A, z) ↦ ι(V_A)z = δ_c(Lq_c(V_A))⁻¹z` is holomorphic where `‖A‖_c < r₀` and `Lq_c(V_{A₀})` is invertible. -/
lemma iotaC_VA_analyticAt (hrM : 0 < rM) {A₀ : Form1 N n} {z₀ : Mat} (hA : normC y h μ A₀ < r0 h rM)
    (hU : IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc (VA u A₀) y μ h)) :
    AnalyticAt ℂ (fun p : Form1 N n × Mat => iotaC (VA u p.1) y μ h p.2) (A₀, z₀) := by
  have hinv : AnalyticAt ℂ (fun A => Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (VA u A) y μ h)) A₀ := by
    obtain ⟨w, hw⟩ := hU
    have hi := analyticAt_inverse (𝕜 := ℂ) (A := Mat →L[ℂ] Mat) w
    rw [hw] at hi
    have h1 := hi.comp_of_eq (Lqc_VA_analyticAt hn hu0 huG hrM hA) rfl
    exact h1
  have hι : AnalyticAt ℂ (fun A => iotaC (VA u A) y μ h) A₀ := by
    have e : (fun A => iotaC (VA u A) y μ h) = fun A =>
        ((ContinuousLinearMap.compL ℂ Mat Mat (Form1 N n)) (deltaB (bZero y μ h)))
          (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (VA u A) y μ h)) := by
      funext A; rfl
    rw [e]
    have h1 := (ContinuousLinearMap.analyticAt (E := Mat →L[ℂ] Mat) (F := Mat →L[ℂ] Form1 N n)
      ((ContinuousLinearMap.compL ℂ Mat Mat (Form1 N n)) (deltaB (bZero y μ h))) _).comp_of_eq hinv rfl
    exact h1
  exact SFAnalytic.clm_apply_analyticAt (hι.comp_of_eq analyticAt_fst rfl) analyticAt_snd

/-- The map of the fixed-point equation of (iii) as a function of `(A, B)` and `z`:
`Φ((A, B), z) = C̃(B - ι(V_A)z)(c)` at `V_A`. -/
def PhiA (u : Site n → GLN) (y : Site n) (μ : Fin 4) (h : ℕ) (q : (Form1 N n × Form1 N n) × Mat) : Mat :=
  Ct (VA u q.1.1) (q.1.2 - iotaC (VA u q.1.1) y μ h q.2) y μ h

omit [NeZero n] in
lemma Dt_VA_eq (a : ℝ) : (fun p : Form1 N n × Form1 N n => Dt (VA u p.1) y μ h a p.2) =
    WalkLocal.retainedDivergenceSelectedFixed (PhiA u y μ h) a := by
  funext p; rfl

include hn hu0 huG in
lemma PhiA_analyticAt (hrM : 0 < rM) {A₀ B₀ : Form1 N n} {z₀ : Mat} (hA : normC y h μ A₀ < r0 h rM)
    (hU : IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc (VA u A₀) y μ h))
    (hX : normC y h μ (B₀ - iotaC (VA u A₀) y μ h z₀) < r0 h rM) :
    AnalyticAt ℂ (PhiA u y μ h) ((A₀, B₀), z₀) := by
  have hf1 : AnalyticAt ℂ (fun q : (Form1 N n × Form1 N n) × Mat => (q.1.1, q.2)) ((A₀, B₀), z₀) :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hι0 := iotaC_VA_analyticAt hn hu0 huG hrM hA hU (z₀ := z₀)
  have hι := hι0.comp_of_eq hf1 rfl
  have hg : AnalyticAt ℂ (fun q : (Form1 N n × Form1 N n) × Mat =>
      (q.1.1, q.1.2 - iotaC (VA u q.1.1) y μ h q.2)) ((A₀, B₀), z₀) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).sub hι)
  have h1 := (Ct_VA_analyticAt hn hu0 huG hrM hA hX).comp_of_eq hg rfl
  exact h1

end FixedGauge

/-- **(iii), holomorphy in `(A, B)`**: at a fixed `u`, `(A, B) ↦ D̃(B)(c)` at `V_A` is holomorphic at every `(A₀, B₀)`
such that `A₀` satisfies the hypothesis of the lemma and `‖B₀‖_c < a₇`. -/
theorem Dt_VA_analyticAt [NeZero N] (hrM : 0 < rM) {A₀ B₀ : Form1 N n}
    (H : BondHyp G h rM y μ (VA u A₀) u A₀) (hB : normC y h μ B₀ < a7 h rM) :
    AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (VA u p.1) y μ h (a7 h rM) p.2) (A₀, B₀) := by
  rw [Dt_VA_eq]
  have hr := r0_pos (h := h) hrM
  have ha := a7_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have hA : normC y h μ A₀ < r0 h rM := norm_A0_lt H hrM
  refine (WalkLocal.retainedDivergence_selected_fixed_analytic (PhiA u y μ h) (p := (A₀, B₀)) ha ?_ ?_ ?_).1
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB.le hx
    exact PhiA_analyticAt H.hn H.u0 H.u_G hrM hA (q_unit H hrM).1 (by linarith)
  · intro x hx
    show ‖Ct (VA u A₀) (B₀ - iotaC (VA u A₀) y μ h x) y μ h‖ < a7 h rM
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB.le hx
    have hs : normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) < 3 * Lr h ^ 3 * a7 h rM := by nlinarith
    have hs0 : 0 ≤ normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) := norm_nonneg _
    refine (Ct_bound H hrM _ (by linarith)).trans_lt ?_
    have e : 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 = 3 / 16 * a7 h rM := by
      unfold a7; field_simp; ring
    calc 4 * normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) ^ 2 / r0 h rM ^ 2
        < 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 := by gcongr
      _ < a7 h rM := by rw [e]; linarith
  · intro x hx
    show ‖fderiv ℂ (fun z => Ct (VA u A₀) (B₀ - iotaC (VA u A₀) y μ h z) y μ h) x‖ ≤ 1 / 2
    obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB.le hx
    have hd : HasFDerivAt (fun z => Ct (VA u A₀) (B₀ - iotaC (VA u A₀) y μ h z) y μ h)
        ((fderiv ℂ (fun X => Ct (VA u A₀) X y μ h) (B₀ - iotaC (VA u A₀) y μ h x)).comp
          (-iotaC (VA u A₀) y μ h)) x := by
      have hCd := (Ct_analyticOn H hrM (B₀ - iotaC (VA u A₀) y μ h x)
        (show normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) < r0 h rM by linarith)).differentiableAt.hasFDerivAt
      have hin : HasFDerivAt (fun z => B₀ - iotaC (VA u A₀) y μ h z) (-iotaC (VA u A₀) y μ h) x := by
        simpa using ((iotaC (VA u A₀) y μ h).hasFDerivAt (x := x)).const_sub B₀
      exact hCd.comp x hin
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply]
    refine (Ct_deriv_bound H hrM _ (by linarith) _).trans ?_
    have hw : normC y h μ (-iotaC (VA u A₀) y μ h w) ≤ 2 * Lr h ^ 3 * ‖w‖ := by
      rw [show -iotaC (VA u A₀) y μ h w = (-1 : ℂ) • iotaC (VA u A₀) y μ h w by simp, normC_smul]
      simpa using normC_iotaC H hrM w
    have e : 16 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖w‖) / r0 h rM ^ 2 = 1 / 2 * ‖w‖ := by
      unfold a7; field_simp; ring
    have hp3 : 0 ≤ 3 * Lr h ^ 3 * a7 h rM := mul_nonneg (by positivity) ha.le
    have hn1 : 0 ≤ normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) := norm_nonneg _
    have hn2 : 0 ≤ normC y h μ (-iotaC (VA u A₀) y μ h w) := norm_nonneg _
    calc 16 * normC y h μ (B₀ - iotaC (VA u A₀) y μ h x) * normC y h μ (-iotaC (VA u A₀) y μ h w) / r0 h rM ^ 2
        ≤ 16 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖w‖) / r0 h rM ^ 2 := by
          gcongr; linarith
      _ = 1 / 2 * ‖w‖ := e

end RetainedUnit
end CoreLean

end
