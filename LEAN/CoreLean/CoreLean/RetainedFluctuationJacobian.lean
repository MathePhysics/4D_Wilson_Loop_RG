import CoreLean.RetainedHaarHolo
import CoreLean.RetainedFluctuationCoordinates
import CoreLean.RetainedCentralJacobian
import HaarChartDensity.ChangeOfVariables
import CoreLean.RetainedAdmissiblePairChartBounds

/-!
# `thm:fluctuation-coordinates`(iii): the change of variables

BALABAN_CORE.tex (`5897e58756b5`), `thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`, `eq:jacobian`.
Plan: `SECTION10_PLAN.md`, A4, (F7), (J1)–(J7).

* (J1) `CoordFamily`: the settings `σ_W`, `W ∈ 𝒲`, with common `𝖼'`, `𝖻'`, and fixed field, `W ↦ V^ref_W`
  continuous on `𝒲`, and `M(V^ref_W) = W` on `𝖼'`; `toConfig`, `formOf`, `PsiF`.
* (J2) `det_blockTriangular'`; continuity of `unitLog`, `C̃`, `(Lq_c)⁻¹`, `ι` in the configuration
  (`analyticAt_unitLog_move`, `continuousAt_unitLog`, ...); `tendsto_fixed_of_unique`; `continuousWithinAt_Dt`,
  `continuousWithinAt_Psi` (the proof's "Ψ is continuous").
* (J3) `PsiG`, `Phi` (averages on the central bonds, the field on `𝖻'^*`), `Img`; `Phi_injOn`, `continuousAt_Phi`,
  `measurableSet_Img` (Luzin–Suslin).
* (J4) the chart derivative of `Φ` (`chart_Phi_eq`, `hasFDerivAt_Ehat`), `det_Dz`; `Jac`, `measurable_Jac`;
  (J5) `lintegral_image_Phi` (library `lintegral_image_chart`), `map_Ycomb`, `lintegral_PhiImg`.
* (J6) `AcL_eq`, `det_Ac_relation` (`eq:central-change`), `Jcore` (`eq:jacobian`), `Jac_identity`;
  `lintegral_fluctuation`, `map_rho`, **`integral_fluctuation`**: `eq:fluctuation-jacobian`.
* (J7), the case of a step, is not here: it needs `W ↦ V^{(n)}_W` continuous on `𝒲`, from `thm:background-field`(iii).
-/

open Matrix MeasureTheory Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The topology of the gauge group -/

/-- `GL(N, ℂ)` is second countable (its topology is induced from `M_N(ℂ) × M_N(ℂ)ᵐᵒᵖ`). -/
instance instSecondCountableGLN : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ)ˣ := by
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
  have : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin N) (Fin N) ℂ)).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

instance instSecondCountableCarrier (G : GaugeGroup N) : SecondCountableTopology G.carrier :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instSecondCountableLie {G : GaugeGroup N} (hG : G.LieInput) : SecondCountableTopology ↥(lieSub hG) := by
  haveI := FiniteDimensional.proper ℝ ↥(lieSub hG)
  infer_instance

instance instProperLie {G : GaugeGroup N} (hG : G.LieInput) : ProperSpace ↥(lieSub hG) :=
  FiniteDimensional.proper ℝ ↥(lieSub hG)

instance instIsHaarHaar (G : GaugeGroup N) [CompactSpace G.carrier] : (WilsonLoop.haar G).IsHaarMeasure := by
  unfold WilsonLoop.haar; infer_instance

/-! ### (J2a) The determinant of a block-triangular map -/

section BlockTriangular

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **The determinant of a block-triangular map** of `ι → E`: if `D` is the identity off a set `C` of indices, and on
the vectors supported in `C` it acts by the invertible blocks `A_b`, then `det D = ∏ det A_b` (with `A_b = id` off
`C`). -/
theorem det_blockTriangular (C : Set ι) [DecidablePred (· ∈ C)] (D : (ι → E) →ₗ[ℝ] (ι → E))
    (A : ι → E →ₗ[ℝ] E) (hAid : ∀ b, b ∉ C → A b = LinearMap.id) (hAdet : ∀ b, LinearMap.det (A b) ≠ 0)
    (hnc : ∀ X b, b ∉ C → D X b = X b)
    (hc : ∀ X : ι → E, (∀ b, b ∉ C → X b = 0) → ∀ b, b ∈ C → D X b = A b (X b)) :
    LinearMap.det D = ∏ b, LinearMap.det (A b) := by
  set Dg : (ι → E) →ₗ[ℝ] (ι → E) := LinearMap.pi fun b => A b ∘ₗ LinearMap.proj b with hDg
  have hDgdet : LinearMap.det Dg = ∏ b, LinearMap.det (A b) := LinearMap.det_pi A
  set P : (ι → E) →ₗ[ℝ] (ι → E) := LinearMap.pi fun b => if b ∈ C then LinearMap.proj b else 0 with hP
  set Q : (ι → E) →ₗ[ℝ] (ι → E) := 1 - P with hQ
  have hPapp : ∀ X b, P X b = if b ∈ C then X b else 0 := fun X b => by
    simp only [hP, LinearMap.pi_apply]; split_ifs <;> simp
  have hQapp : ∀ X b, Q X b = if b ∈ C then 0 else X b := fun X b => by
    simp only [hQ, LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, hPapp]; split_ifs <;> simp
  have hDgapp : ∀ X b, Dg X b = A b (X b) := fun X b => rfl
  -- `D = D_g + PDQ`
  have hsplit : D = Dg + P ∘ₗ D ∘ₗ Q := by
    refine LinearMap.ext fun X => funext fun b => ?_
    have hX : X = P X + Q X := funext fun b' => by
      simp only [Pi.add_apply, hPapp, hQapp]; split_ifs <;> simp
    have hPX : ∀ b', b' ∉ C → P X b' = 0 := fun b' hb' => by rw [hPapp, if_neg hb']
    have h1 : D (P X) b = Dg (P X) b := by
      by_cases hb : b ∈ C
      · rw [hc _ hPX b hb, hDgapp]
      · rw [hnc _ b hb, hDgapp, hAid b hb, LinearMap.id_apply]
    have h2 : D (Q X) b = Dg (Q X) b + P (D (Q X)) b := by
      by_cases hb : b ∈ C
      · rw [hDgapp, hQapp, if_pos hb, map_zero, zero_add, hPapp, if_pos hb]
      · rw [hnc _ b hb, hDgapp, hAid b hb, LinearMap.id_apply, hPapp, if_neg hb, add_zero]
    have hDX : D X b = D (P X) b + D (Q X) b := by
      conv_lhs => rw [hX]
      rw [map_add, Pi.add_apply]
    have hDgX : Dg X b = Dg (P X) b + Dg (Q X) b := by
      conv_lhs => rw [hX]
      rw [map_add, Pi.add_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply]
    rw [hDX, h1, h2, hDgX, add_assoc]
  -- `D_g` is invertible and commutes with `P`
  have hDg0 : LinearMap.det Dg ≠ 0 := by rw [hDgdet]; exact Finset.prod_ne_zero_iff.2 fun b _ => hAdet b
  set e := LinearMap.equivOfDetNeZero Dg hDg0 with he
  set Dgi : (ι → E) →ₗ[ℝ] (ι → E) := (e.symm : (ι → E) →ₗ[ℝ] (ι → E)) with hDgi
  have hDgDgi : Dg ∘ₗ Dgi = 1 := LinearMap.ext fun X => e.apply_symm_apply X
  have hDgiDg : Dgi ∘ₗ Dg = 1 := LinearMap.ext fun X => e.symm_apply_apply X
  have hcommP : Dg ∘ₗ P = P ∘ₗ Dg := LinearMap.ext fun X => funext fun b => by
    simp only [LinearMap.comp_apply, hDgapp, hPapp]
    split_ifs <;> simp
  have hcommPi : Dgi ∘ₗ P = P ∘ₗ Dgi := by
    calc Dgi ∘ₗ P = Dgi ∘ₗ (P ∘ₗ Dg) ∘ₗ Dgi := by rw [LinearMap.comp_assoc, hDgDgi, Module.End.one_eq_id, LinearMap.comp_id]
      _ = Dgi ∘ₗ (Dg ∘ₗ P) ∘ₗ Dgi := by rw [hcommP]
      _ = P ∘ₗ Dgi := by rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hDgiDg, Module.End.one_eq_id, LinearMap.id_comp]
  have hQP : Q ∘ₗ P = 0 := LinearMap.ext fun X => funext fun b => by
    simp only [LinearMap.comp_apply, hQapp, hPapp, LinearMap.zero_apply, Pi.zero_apply]
    split_ifs <;> rfl
  -- `D = D_g (I + D_g⁻¹ P D Q)` and `det(I + D_g⁻¹ P D Q) = 1`
  have hfac : D = Dg ∘ₗ (1 - (Dgi ∘ₗ P) ∘ₗ (-(D ∘ₗ Q))) := by
    conv_lhs => rw [hsplit]
    refine LinearMap.ext fun X => ?_
    have hY : Dg (Dgi (P (D (Q X)))) = P (D (Q X)) := e.apply_symm_apply _
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      Module.End.one_apply, map_sub, map_neg, sub_neg_eq_add, map_add, hY]
  have hsyl : LinearMap.det (1 - (Dgi ∘ₗ P) ∘ₗ (-(D ∘ₗ Q))) = 1 := by
    rw [det_one_sub_comp_comm]
    have h0 : (-(D ∘ₗ Q)) ∘ₗ (Dgi ∘ₗ P) = 0 := by
      rw [hcommPi]
      refine LinearMap.ext fun X => ?_
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply]
      have := congrArg (fun T => T (Dgi X)) hQP
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      rw [this, map_zero, neg_zero]
    rw [h0, sub_zero, Module.End.one_eq_id, LinearMap.det_id]
  rw [hfac, LinearMap.det_comp, hsyl, mul_one, hDgdet]

/-- **The determinant of a block-triangular map**, without invertibility: if a block is singular, a vector of its
kernel at its index is in the kernel of `D`, and both sides vanish. -/
theorem det_blockTriangular' (C : Set ι) [DecidablePred (· ∈ C)] (D : (ι → E) →ₗ[ℝ] (ι → E))
    (A : ι → E →ₗ[ℝ] E) (hAid : ∀ b, b ∉ C → A b = LinearMap.id)
    (hnc : ∀ X b, b ∉ C → D X b = X b)
    (hc : ∀ X : ι → E, (∀ b, b ∉ C → X b = 0) → ∀ b, b ∈ C → D X b = A b (X b)) :
    LinearMap.det D = ∏ b, LinearMap.det (A b) := by
  by_cases hall : ∀ b, LinearMap.det (A b) ≠ 0
  · exact det_blockTriangular C D A hAid hall hnc hc
  push_neg at hall
  obtain ⟨b, hb⟩ := hall
  have hbC : b ∈ C := by
    by_contra hbC
    rw [hAid b hbC, LinearMap.det_id] at hb
    exact one_ne_zero hb
  obtain ⟨x, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.1 hb)
  rw [LinearMap.mem_ker] at hxk
  have hX : ∀ b', b' ∉ C → (Pi.single b x : ι → E) b' = (0 : E) := fun b' hb' => by
    rw [Pi.single_apply, if_neg (fun h : b' = b => hb' (h ▸ hbC))]
  have hD0 : D ((Pi.single b x : ι → E)) = 0 := funext fun b' => by
    by_cases hb' : b' ∈ C
    · rw [hc _ hX b' hb', Pi.zero_apply]
      by_cases he : b' = b
      · subst he; rw [Pi.single_eq_same, hxk]
      · rw [Pi.single_eq_of_ne he, map_zero]
    · rw [hnc _ b' hb', hX b' hb', Pi.zero_apply]
  have hker : LinearMap.ker D ≠ ⊥ := by
    intro hbot
    have : (Pi.single b x : ι → E) ∈ LinearMap.ker D := hD0
    rw [hbot, Submodule.mem_bot] at this
    exact hx0 (by simpa using congrFun this b)
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker]
  exact (Finset.prod_eq_zero (Finset.mem_univ b) hb).symm

end BlockTriangular

/-! ### (J2b) Continuity in the configuration -/

section ConfigContinuity

variable {n : ℕ}

lemma continuous_relBond (V₀ : Config N n) (ν : Fin 4) (z : Site n) :
    Continuous fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) :=
  Units.continuous_val.comp (Continuous.mul (f := fun V : Config N n => V ν z) (g := fun _ => (V₀ ν z)⁻¹)
    (by fun_prop) continuous_const)

/-- `L(V) = (1/i)Log(V V₀⁻¹)`, the exponent of `V` relative to `V₀`. -/
def logRel (V₀ V : Config N n) : Form1 N n := fun ν z =>
  (1 / Complex.I : ℂ) • LogM (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat)

lemma logRel_self (V₀ : Config N n) : logRel V₀ V₀ = 0 := funext fun ν => funext fun z => by
  simp only [logRel, mul_inv_cancel, Units.val_one, AxialReference.LogM_one, smul_zero, Pi.zero_apply]

lemma continuousAt_logRel (V₀ : Config N n) : ContinuousAt (logRel V₀) V₀ := by
  have h1 : ContinuousOn (LogM (N := N)) {W | ‖W - 1‖ < 1} := analyticOnNhd_LogM.continuousOn
  refine continuousAt_pi.2 fun ν => continuousAt_pi.2 fun z => ?_
  have h2 := continuous_relBond V₀ ν z
  have h3 : ContinuousAt (LogM (N := N)) (((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) := by
    refine h1.continuousAt (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    · show ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact (ContinuousAt.comp (g := LogM (N := N)) (f := fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat))
    (x := V₀) h3 h2.continuousAt).const_smul (1 / Complex.I : ℂ)

/-- `e^{iL(V)}V₀ = V` when every `V V₀⁻¹` lies within `1` of `id`. -/
lemma moveC_logRel {V₀ V : Config N n} (hV : ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1) :
    moveC V₀ (logRel V₀ V) = V := funext fun ν => funext fun z => by
  apply Units.ext
  have hV' : ‖((V ν z : GLN) : Mat) * (((V₀ ν z)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    have := hV ν z; rwa [Units.val_mul] at this
  simp only [moveC, logRel, Units.val_mul, expU_val, smul_smul]
  rw [show Complex.I * (1 / Complex.I) = 1 by field_simp, one_smul, exp_LogM hV', mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, mul_one]

lemma eventually_near_one [NeZero n] (V₀ : Config N n) :
    ∀ᶠ V in 𝓝 V₀, ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := by
  have : ∀ ν z, ∀ᶠ V in 𝓝 V₀, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := fun ν z => by
    have hc : Continuous fun V : Config N n => ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ :=
      ((continuous_relBond V₀ ν z).sub continuous_const).norm
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    show ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
    rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun z => this ν z

lemma continuous_val (t : Bond n) : Continuous fun V : Config N n => V.val t := by
  have h1 : ∀ (μ : Fin 4) (z : Site n), Continuous fun V : Config N n => V μ z := fun μ z =>
    (continuous_apply z).comp (continuous_apply μ)
  unfold Config.val
  split_ifs
  · exact h1 _ _
  · exact (h1 _ _).inv

lemma continuous_hol [NeZero n] : ∀ γ : List (Bond n), Continuous fun V : Config N n => V.hol γ
  | [] => by simp only [Config.hol, List.map_nil, List.prod_nil]; exact continuous_const
  | t :: γ => by
    have e : (fun V : Config N n => V.hol (t :: γ)) = fun V => V.val t * V.hol γ :=
      funext fun V => hol_cons (U := V) t γ
    rw [e]
    exact (continuous_val t).mul (continuous_hol γ)

lemma continuous_exp_mat : Continuous (NormedSpace.exp : Mat → Mat) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

lemma continuous_expU : Continuous fun X : Mat => expU X := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ fun X : Mat => expU X) = NormedSpace.exp := funext fun X => expU_val X
    rw [e]; exact continuous_exp_mat
  · have e : (fun X : Mat => (((expU X)⁻¹ : GLN) : Mat)) = fun X => NormedSpace.exp (-X) :=
      funext fun X => by rw [expU_inv, expU_val]
    rw [e]; exact continuous_exp_mat.comp continuous_neg

/-- `(V, B) ↦ e^{iB}V` is continuous. -/
lemma continuous_moveC : Continuous fun q : Config N n × Form1 N n => moveC q.1 q.2 := by
  refine continuous_pi fun ρ => continuous_pi fun z => ?_
  have h2 : Continuous fun q : Config N n × Form1 N n => q.2 ρ z :=
    (continuous_apply z).comp ((continuous_apply ρ).comp continuous_snd)
  have h1 : Continuous fun q : Config N n × Form1 N n => q.1 ρ z :=
    (continuous_apply z).comp ((continuous_apply ρ).comp continuous_fst)
  exact Continuous.mul (f := fun q : Config N n × Form1 N n => expU (Complex.I • q.2 ρ z))
    (g := fun q : Config N n × Form1 N n => q.1 ρ z) (continuous_expU.comp (h2.const_smul Complex.I)) h1

/-- **The average is continuous** at a configuration whose loops lie within `1` of `id`. -/
theorem continuousAt_avgM_val [NeZero n] {V₀ : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hloop : ∀ x Γ Γ', ‖((V₀.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1) :
    ContinuousAt (fun V : Config N n => ((avgM V y μ h : GLN) : Mat)) V₀ := by
  have ha : AnalyticAt ℂ (fun p : Form1 N n => ((avgM (moveC V₀ p) y μ h : GLN) : Mat)) 0 :=
    RelativeAverage.avgM_analyticAt (fun p : Form1 N n => moveC V₀ p) (fun ν z => RelativeAverage.moveC_analyticAt V₀ 0 ν z)
      y μ h (by simpa only [moveC_zero] using hloop)
  have hc := ContinuousAt.comp (g := fun p : Form1 N n => ((avgM (moveC V₀ p) y μ h : GLN) : Mat))
    (f := logRel V₀) (x := V₀) (by rw [logRel_self]; exact ha.continuousAt) (continuousAt_logRel V₀)
  refine hc.congr ?_
  filter_upwards [eventually_near_one V₀] with V hV
  simp only [Function.comp_apply]
  rw [moveC_logRel hV]

/-- **`(p, X) ↦ unitLog(e^{ip}V; X)` is holomorphic at `(0, 0)`** when the loops of `V` lie within `1` of `id`: the
averages are holomorphic there, and the quotient under the logarithm is `id` at the base point. -/
theorem analyticAt_unitLog_move0 [NeZero n] {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hloop : ∀ x Γ Γ', ‖((V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => unitLog (moveC V q.1) q.2 y μ h) (0, 0) := by
  have hev : ∀ (F : Form1 N n × Form1 N n →L[ℂ] Form1 N n) (ρ : Fin 4) (z : Site n),
      AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => Complex.I • F q ρ z) (0, 0) := fun F ρ z =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) ρ).comp F)).analyticAt
        (0, 0)).const_smul (c := Complex.I)
  have hV2 : ∀ ρ z, AnalyticAt ℂ (fun q : Form1 N n × Form1 N n =>
      (((moveC (moveC V q.1) q.2) ρ z : GLN) : Mat)) (0, 0) := fun ρ z => by
    simp only [moveC, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp (hev (ContinuousLinearMap.snd ℂ _ _) ρ z)).mul
      (((NormedSpace.exp_analytic _).comp (hev (ContinuousLinearMap.fst ℂ _ _) ρ z)).mul analyticAt_const)
  have hV1 : ∀ ρ z, AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => (((moveC V q.1) ρ z : GLN) : Mat)) (0, 0) :=
    fun ρ z => by
      simp only [moveC, Units.val_mul, expU_val]
      exact ((NormedSpace.exp_analytic _).comp (hev (ContinuousLinearMap.fst ℂ _ _) ρ z)).mul analyticAt_const
  have hb2 : moveC (moveC V (0, (0 : Form1 N n)).1) (0, (0 : Form1 N n)).2 = V := by simp only [moveC_zero]
  have hb1 : moveC V (0, (0 : Form1 N n)).1 = V := by simp only [moveC_zero]
  have h1 := RelativeAverage.avgM_analyticAt (fun q : Form1 N n × Form1 N n => moveC (moveC V q.1) q.2) hV2 y μ h
    (by rw [hb2]; exact hloop)
  have h2 := RelativeAverage.avgM_analyticAt (fun q : Form1 N n × Form1 N n => moveC V q.1) hV1 y μ h
    (by rw [hb1]; exact hloop)
  have h3 : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => (((avgM (moveC V q.1) y μ h)⁻¹ : GLN) : Mat)) (0, 0) := by
    have e3 : (fun q : Form1 N n × Form1 N n => (((avgM (moveC V q.1) y μ h)⁻¹ : GLN) : Mat)) =
        fun q => Ring.inverse ((avgM (moveC V q.1) y μ h : GLN) : Mat) := by
      funext q; rw [Ring.inverse_unit]
    rw [e3]
    exact AnalyticAt.comp (f := fun q : Form1 N n × Form1 N n => ((avgM (moveC V q.1) y μ h : GLN) : Mat))
      (analyticAt_inverse _) h2
  have hq : ‖(((avgM (moveC (moveC V (0, (0 : Form1 N n)).1) (0, (0 : Form1 N n)).2) y μ h *
      (avgM (moveC V (0, (0 : Form1 N n)).1) y μ h)⁻¹ : GLN)) : Mat) - 1‖ < 1 := by
    rw [hb2, hb1, mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  have hm : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n =>
      (((avgM (moveC (moveC V q.1) q.2) y μ h * (avgM (moveC V q.1) y μ h)⁻¹ : GLN)) : Mat)) (0, 0) := by
    simp only [Units.val_mul]; exact h1.mul h3
  exact (AnalyticAt.comp (g := LogM (N := N)) (f := fun q : Form1 N n × Form1 N n =>
    (((avgM (moveC (moveC V q.1) q.2) y μ h * (avgM (moveC V q.1) y μ h)⁻¹ : GLN)) : Mat)) (x := (0, 0))
    (analyticOnNhd_LogM _ hq) hm).fun_const_smul

/-- **`V ↦ ∂_B unitLog V(0)` is continuous** at a configuration whose loops lie within `1` of `id`. -/
theorem continuousAt_fderiv_unitLog0 [NeZero n] {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ}
    (hloop : ∀ x Γ Γ', ‖((V.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1) :
    ContinuousAt (fun V' : Config N n => fderiv ℂ (fun B => unitLog V' B y μ h) 0) V := by
  have hD := (WalkLocal.partial_fderiv_joint_analyticAt (analyticAt_unitLog_move0 hloop)).continuousAt
  have hc := ContinuousAt.comp (g := fun q : Form1 N n × Form1 N n =>
      fderiv ℂ (fun b => unitLog (moveC V (q.1, b).1) (q.1, b).2 y μ h) q.2)
    (f := fun V' : Config N n => (logRel V V', (0 : Form1 N n))) (x := V) (by simp only [logRel_self]; exact hD)
    ((continuousAt_logRel V).prodMk continuousAt_const)
  refine hc.congr ?_
  filter_upwards [eventually_near_one V] with V' hV'
  simp only [Function.comp_apply]
  rw [moveC_logRel hV']

/-- **The derivative of `unitLog V(·)(c)` vanishes along a bond outside `B¹(c)`**: the function does not depend on
the value at such a bond. -/
theorem fderiv_unitLog_deltaB [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {V : Config N n} {y : Site n} {μ : Fin 4}
    {b : Fin 4 × Site n} (hb : ¬ BondBc y h μ b.1 b.2) (hd : DifferentiableAt ℂ (fun B => unitLog V B y μ h) 0)
    (Y : Mat) : fderiv ℂ (fun B => unitLog V B y μ h) 0 (deltaB b Y) = 0 := by
  have hconst : ∀ t : ℂ, unitLog V (t • deltaB b Y) y μ h = unitLog V 0 y μ h := fun t =>
    unitLog_congr hn (fun _ _ _ => rfl) fun ν z hbx => by
      simp only [Pi.smul_apply, Pi.zero_apply, deltaB_apply]
      split_ifs with he
      · obtain ⟨h1, h2⟩ := he
        exact absurd (by subst h1; subst h2; exact hbx) hb
      · rw [smul_zero]
  have hline : HasDerivAt (fun t : ℂ => t • deltaB (N := N) b Y) (deltaB b Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (deltaB (N := N) b Y)
  have h1 : HasDerivAt (fun t : ℂ => unitLog V (t • deltaB b Y) y μ h)
      (fderiv ℂ (fun B => unitLog V B y μ h) 0 (deltaB b Y)) 0 := by
    have hd' : HasFDerivAt (fun B => unitLog V B y μ h) (fderiv ℂ (fun B => unitLog V B y μ h) 0)
        ((0 : ℂ) • deltaB (N := N) b Y) := by rw [zero_smul]; exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) hline
  have h2 : HasDerivAt (fun t : ℂ => unitLog V (t • deltaB b Y) y μ h) 0 0 := by
    have e : (fun t : ℂ => unitLog V (t • deltaB b Y) y μ h) = fun _ => unitLog V 0 y μ h := funext hconst
    rw [e]; exact hasDerivAt_const _ _
  exact h1.unique h2

end ConfigContinuity

/-! ### (J2c) Continuity of a uniquely determined fixed point -/

/-- **A fixed point which is unique in a compact set depends continuously on the parameter**, if the map is jointly
continuous: every cluster value of `z(p)` as `p → p₀` is a fixed point at `p₀` in `K`, hence `z(p₀)`. -/
theorem tendsto_fixed_of_unique {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X] {K : Set X}
    (hK : IsCompact K) (F : P → X → X) (z : P → X) (S : Set P) {p₀ : P}
    (hz : ∀ p ∈ S, z p ∈ K ∧ F p (z p) = z p) (huniq : ∀ x ∈ K, F p₀ x = x → x = z p₀)
    (hF : ∀ x ∈ K, ContinuousWithinAt (fun q : P × X => F q.1 q.2) (S ×ˢ univ) (p₀, x)) :
    ContinuousWithinAt z S p₀ := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt (eventually_nhdsWithin_of_forall fun p hp => (hz p hp).1)
    fun x hxK hx => huniq x hxK ?_
  by_contra hne
  have hG : ContinuousWithinAt (fun q : P × X => F q.1 q.2 - q.2) (S ×ˢ univ) (p₀, x) :=
    (hF x hxK).sub continuousWithinAt_snd
  have hev : ∀ᶠ q in 𝓝[S ×ˢ univ] (p₀, x), F q.1 q.2 - q.2 ≠ 0 :=
    hG.tendsto.eventually_ne (sub_ne_zero.2 hne)
  obtain ⟨V, hVo, hxV, hVsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 (hVo.mem_nhds hxV)
  have hfr : ∃ᶠ p in 𝓝[S] p₀, z p ∈ U₂ := mapClusterPt_iff_frequently.1 hx U₂ hU₂
  have hS : ∀ᶠ p in 𝓝[S] p₀, p ∈ U₁ ∧ p ∈ S :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hU₁) self_mem_nhdsWithin
  obtain ⟨p, hp2, hp1, hpS⟩ := (hfr.and_eventually hS).exists
  have hpV : (p, z p) ∈ V ∩ S ×ˢ univ := ⟨hU ⟨hp1, hp2⟩, hpS, mem_univ _⟩
  exact hVsub hpV (by simp only; rw [(hz p hpS).2, sub_self])

/-! ### (J2b) `unitLog` near a reference field, jointly in the field and the form -/

section MoveAnalytic

open LatticeKappa RegularAverages BlockPaths MeanTransports StraightExtension

variable {n : ℕ} [NeZero n] {h : ℕ} {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
  {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N n}

/-- `e^{iB}e^{iP}e^{iA'}`. -/
abbrev W3 (A' P B : Form1 N n) : Config N n := moveC (W2 A' P) B

/-- **The reduction of `unitLog(e^{ip}V; B)`** to the configuration `e^{iTB}e^{iTp}e^{iA₀}` of the trivial gauge, if
`V^u = e^{iA}` on `B¹(c)` and `u(c₋) = id`. -/
lemma unitLog_move_reduce (hn : 4 * h + 2 ≤ n) (hu0 : u y = 1)
    (hVA : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z)) (p B : Form1 N n) :
    unitLog (moveC V p) B y μ h = (1 / Complex.I : ℂ) • LogM (((avgM (W3 (restrictC y h μ A) (Tmap y μ h u p)
      (Tmap y μ h u B)) y μ h * (avgM (W2 (restrictC y h μ A) (Tmap y μ h u p)) y μ h)⁻¹ : GLN)) : Mat) := by
  have hbox : ∀ (X : Form1 N n) ν z, BondBc y h μ ν z → Tmap y μ h u X ν z = AdF u X ν z := fun X ν z hb => by
    rw [Tmap_apply, restrictC_of_bond hb]
  have hA0 : ∀ ν z, BondBc y h μ ν z → restrictC y h μ A ν z = A ν z := fun ν z hb => restrictC_of_bond hb A
  have h1 : avgM (moveC (moveC V p) B) y μ h =
      avgM (W3 (restrictC y h μ A) (Tmap y μ h u p) (Tmap y μ h u B)) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge (moveC (moveC V p) B) u y μ h
    rw [← moveC_gauge, ← moveC_gauge, hu0, one_mul] at e1
    have e2 : avgM (moveC (moveC (V.gauge u) (AdF u p)) (AdF u B)) y μ h =
        avgM (W3 (restrictC y h μ A) (Tmap y μ h u p) (Tmap y μ h u B)) y μ h :=
      avgM_congrC hn fun ν z hb => by
        simp only [W3, W2, moveC, oneC, hbox _ ν z hb, hA0 ν z hb, hVA ν z hb, mul_one]
    rw [e2] at e1
    rw [e1]; group
  have h2 : avgM (moveC V p) y μ h = avgM (W2 (restrictC y h μ A) (Tmap y μ h u p)) y μ h * u (cPlus y μ h) := by
    have e1 := avgM_gauge (moveC V p) u y μ h
    rw [← moveC_gauge, hu0, one_mul] at e1
    have e2 : avgM (moveC (V.gauge u) (AdF u p)) y μ h = avgM (W2 (restrictC y h μ A) (Tmap y μ h u p)) y μ h :=
      avgM_congrC hn fun ν z hb => by simp only [W2, moveC, oneC, hbox _ ν z hb, hA0 ν z hb, hVA ν z hb, mul_one]
    rw [e2] at e1
    rw [e1]; group
  unfold unitLog
  rw [h1, h2, _root_.mul_inv_rev, ← mul_assoc, mul_assoc _ (u (cPlus y μ h)), mul_inv_cancel, mul_one]

/-- **`(p, B) ↦ unitLog(e^{ip}V; B)` is holomorphic at `(0, B₀)`** for `‖B₀‖_c < r₀`, under the hypotheses of the
bond. -/
theorem analyticAt_unitLog_move (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) {B₀ : Form1 N n}
    (hB₀ : normC y h μ B₀ < r0 h rM) :
    AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => unitLog (moveC V q.1) q.2 y μ h) (0, B₀) := by
  set A₀ := restrictC y h μ A with hA₀
  set T := Tmap y μ h u with hT
  have hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A₀‖ + ‖T B₀‖) ≤ 1 / 128 :=
    pair_small (norm_A0_lt H hrM).le (by rw [hT, norm_Tmap H]; exact hB₀.le)
  have hs0 : ((2 * h + 1 : ℕ) : ℝ) * (‖A₀‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 128 := by
    rw [norm_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (T B₀)]) (by positivity)).trans hs
  have e : (fun q : Form1 N n × Form1 N n => unitLog (moveC V q.1) q.2 y μ h) = fun q =>
      (1 / Complex.I : ℂ) • LogM (((avgM (W3 A₀ (T q.1) (T q.2)) y μ h * (avgM (W2 A₀ (T q.1)) y μ h)⁻¹ : GLN)) :
        Mat) := funext fun q => unitLog_move_reduce H.hn H.u0 H.gauge q.1 q.2
  rw [e]
  -- the entries of `e^{iTq₂}e^{iTq₁}e^{iA₀}`
  have hev : ∀ (F : Form1 N n × Form1 N n →L[ℂ] Form1 N n) (ρ : Fin 4) (z : Site n),
      AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => Complex.I • F q ρ z) (0, B₀) := fun F ρ z =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) ρ).comp F)).analyticAt
        (0, B₀)).const_smul (c := Complex.I)
  have hV : ∀ ρ z, AnalyticAt ℂ (fun q : Form1 N n × Form1 N n =>
      (((W3 A₀ (T q.1) (T q.2)) ρ z : GLN) : Mat)) (0, B₀) := fun ρ z => by
    simp only [W3, W2, moveC, oneC, Units.val_mul, expU_val, Units.val_one, mul_one]
    exact ((NormedSpace.exp_analytic _).comp (hev (T.comp (ContinuousLinearMap.snd ℂ _ _)) ρ z)).mul
      (((NormedSpace.exp_analytic _).comp (hev (T.comp (ContinuousLinearMap.fst ℂ _ _)) ρ z)).mul analyticAt_const)
  have hbase : W3 A₀ (T (0, B₀).1) (T (0, B₀).2) = W2 A₀ (T B₀) := by
    simp only [W3, W2, map_zero, moveC_zero]
  have hloop := (avgM_W2_lin (h := h) y μ A₀ (T B₀) hs).1
  have h1 : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => ((avgM (W3 A₀ (T q.1) (T q.2)) y μ h : GLN) : Mat))
      (0, B₀) := by
    refine RelativeAverage.avgM_analyticAt (fun q : Form1 N n × Form1 N n => W3 A₀ (T q.1) (T q.2)) hV y μ h
      fun x Γ Γ' => ?_
    rw [hbase]
    refine (hloop x Γ Γ').trans_lt ?_
    linarith
  have h2 : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => ((avgM (W2 A₀ (T q.1)) y μ h : GLN) : Mat)) (0, B₀) := by
    have hl : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => (A₀, T q.1)) (0, B₀) :=
      analyticAt_const.prod ((T.analyticAt _).comp analyticAt_fst)
    have ha := analyticAt_avgM_W2 (h := h) y μ (A₀, T (0, B₀).1) (by simpa [map_zero] using hs0)
    exact ha.comp (f := fun q : Form1 N n × Form1 N n => (A₀, T q.1)) hl
  have h3 : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => (((avgM (W2 A₀ (T q.1)) y μ h)⁻¹ : GLN) : Mat))
      (0, B₀) := by
    have e3 : (fun q : Form1 N n × Form1 N n => (((avgM (W2 A₀ (T q.1)) y μ h)⁻¹ : GLN) : Mat)) =
        fun q => Ring.inverse ((avgM (W2 A₀ (T q.1)) y μ h : GLN) : Mat) := by
      funext q; rw [Ring.inverse_unit]
    rw [e3]
    exact AnalyticAt.comp (f := fun q : Form1 N n × Form1 N n => ((avgM (W2 A₀ (T q.1)) y μ h : GLN) : Mat))
      (analyticAt_inverse _) h2
  have hq : ‖(((avgM (W3 A₀ (T (0, B₀).1) (T (0, B₀).2)) y μ h * (avgM (W2 A₀ (T (0, B₀).1)) y μ h)⁻¹ : GLN)) :
      Mat) - 1‖ ≤ 1 / 4 := by
    rw [hbase]; simpa [map_zero] using avgM_W2_quot y μ A₀ (T B₀) hs
  have h4 : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n =>
      LogM (((avgM (W3 A₀ (T q.1) (T q.2)) y μ h * (avgM (W2 A₀ (T q.1)) y μ h)⁻¹ : GLN)) : Mat)) (0, B₀) := by
    have hm : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n =>
        (((avgM (W3 A₀ (T q.1) (T q.2)) y μ h * (avgM (W2 A₀ (T q.1)) y μ h)⁻¹ : GLN)) : Mat)) (0, B₀) := by
      simp only [Units.val_mul]; exact h1.mul h3
    exact (analyticOnNhd_LogM _ (by simp only [Set.mem_setOf_eq]; linarith)).comp hm
  exact h4.fun_const_smul

/-- **`(V, B) ↦ unitLog V B` is continuous at `(V₀, B₀)`** in the topology of the configurations, under the
hypotheses of the bond at `V₀`. -/
theorem continuousAt_unitLog (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) {B₀ : Form1 N n}
    (hB₀ : normC y h μ B₀ < r0 h rM) :
    ContinuousAt (fun q : Config N n × Form1 N n => unitLog q.1 q.2 y μ h) (V, B₀) := by
  have hΦ := (analyticAt_unitLog_move H hrM hB₀).continuousAt
  have hL : ContinuousAt (fun q : Config N n × Form1 N n => (logRel V q.1, q.2)) (V, B₀) :=
    ContinuousAt.prodMk (ContinuousAt.comp (g := logRel V) (f := Prod.fst) (x := (V, B₀))
      (continuousAt_logRel V) continuousAt_fst) continuousAt_snd
  have hL0 : (fun q : Config N n × Form1 N n => (logRel V q.1, q.2)) (V, B₀) = (0, B₀) := by
    simp only [logRel_self]
  have hc := ContinuousAt.comp (g := fun q : Form1 N n × Form1 N n => unitLog (moveC V q.1) q.2 y μ h)
    (f := fun q : Config N n × Form1 N n => (logRel V q.1, q.2)) (x := (V, B₀)) (by simp only [logRel_self]; exact hΦ) hL
  refine hc.congr ?_
  have hev : ∀ᶠ q : Config N n × Form1 N n in 𝓝 (V, B₀), ∀ ν z,
      ‖(((q.1 ν z * (V ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 :=
    (continuous_fst.tendsto (V, B₀)).eventually (eventually_near_one V)
  filter_upwards [hev] with q hq
  simp only [Function.comp_apply]
  rw [moveC_logRel hq]

/-- **`V ↦ ∂_B unitLog V(0)` is continuous at `V₀`**, under the hypotheses of the bond at `V₀`. -/
theorem continuousAt_fderiv_unitLog (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) :
    ContinuousAt (fun V' : Config N n => fderiv ℂ (fun B => unitLog V' B y μ h) 0) V := by
  have h0 : normC y h μ (0 : Form1 N n) < r0 h rM := by rw [normC_zero]; exact r0_pos hrM
  have hD := (WalkLocal.partial_fderiv_joint_analyticAt (analyticAt_unitLog_move H hrM h0)).continuousAt
  have hL : ContinuousAt (fun V' : Config N n => (logRel V V', (0 : Form1 N n))) V :=
    (continuousAt_logRel V).prodMk continuousAt_const
  have hL0 : (fun V' : Config N n => (logRel V V', (0 : Form1 N n))) V = (0, 0) := by simp only [logRel_self]
  have hc := ContinuousAt.comp (g := fun q : Form1 N n × Form1 N n =>
      fderiv ℂ (fun b => unitLog (moveC V (q.1, b).1) (q.1, b).2 y μ h) q.2)
    (f := fun V' : Config N n => (logRel V V', (0 : Form1 N n))) (x := V) (by simp only [logRel_self]; exact hD) hL
  refine hc.congr ?_
  filter_upwards [eventually_near_one V] with V' hV'
  simp only [Function.comp_apply]
  rw [moveC_logRel hV']

/-- `(V, X) ↦ C̃_V(X)(c)` is continuous at `(V₀, X₀)`. -/
theorem continuousAt_Ct (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) {X₀ : Form1 N n}
    (hX₀ : normC y h μ X₀ < r0 h rM) :
    ContinuousAt (fun q : Config N n × Form1 N n => Ct q.1 q.2 y μ h) (V, X₀) := by
  have e : (fun q : Config N n × Form1 N n => Ct q.1 q.2 y μ h) = fun q =>
      unitLog q.1 q.2 y μ h - fderiv ℂ (fun B => unitLog q.1 B y μ h) 0 q.2 := funext fun q => Ct_gen q.1 q.2
  rw [e]
  have h1 : ContinuousAt (fun q : Config N n × Form1 N n => fderiv ℂ (fun B => unitLog q.1 B y μ h) 0) (V, X₀) :=
    ContinuousAt.comp (g := fun V' : Config N n => fderiv ℂ (fun B => unitLog V' B y μ h) 0)
      (f := Prod.fst) (x := (V, X₀)) (continuousAt_fderiv_unitLog H hrM) continuousAt_fst
  exact (continuousAt_unitLog H hrM hX₀).sub (h1.clm_apply continuousAt_snd)

/-- `V ↦ (Lq_c(V))⁻¹` is continuous at `V₀`. -/
theorem continuousAt_qinv [NeZero N] (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) :
    ContinuousAt (fun V' : Config N n => Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V' y μ h)) V := by
  have hq : ContinuousAt (fun V' : Config N n => ((2 * h + 1 : ℕ) : ℂ) • qc V' y μ h) V := by
    have e : (fun V' : Config N n => ((2 * h + 1 : ℕ) : ℂ) • qc V' y μ h) = fun V' =>
        (fderiv ℂ (fun B => unitLog V' B y μ h) 0).comp (deltaB (bZero y μ h)) := funext fun V' => Lqc_gen V'
    rw [e]
    exact (continuousAt_fderiv_unitLog H hrM).clm_comp continuousAt_const
  obtain ⟨U, hU⟩ := (q_unit H hrM).1
  have hi := NormedRing.inverse_continuousAt (R := Mat →L[ℂ] Mat) U
  rw [hU] at hi
  exact ContinuousAt.comp (g := Ring.inverse) (f := fun V' : Config N n => ((2 * h + 1 : ℕ) : ℂ) • qc V' y μ h)
    (x := V) hi hq

/-- `(V, z) ↦ ι_V z = δ_{b₀}(Lq_c(V))⁻¹z` is continuous at `(V₀, z₀)`. -/
theorem continuousAt_iotaC [NeZero N] (H : BondHyp G h rM y μ V u A) (hrM : 0 < rM) (z₀ : Mat) :
    ContinuousAt (fun q : Config N n × Mat => iotaC q.1 y μ h q.2) (V, z₀) := by
  have h1 : ContinuousAt (fun q : Config N n × Mat => Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc q.1 y μ h)) (V, z₀) :=
    ContinuousAt.comp (g := fun V' : Config N n => Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V' y μ h))
      (f := Prod.fst) (x := (V, z₀)) (continuousAt_qinv H hrM) continuousAt_fst
  have h2 := h1.clm_apply continuousAt_snd
  have h3 := ((deltaB (N := N) (bZero y μ h)).continuous.continuousAt).comp h2
  exact h3

/-- **`(V, B) ↦ D̃_V(B)(c)` is continuous within a set of configurations satisfying the hypotheses of the bond**:
the fixed point is unique in the closed ball of radius `a₇`, and the map of the fixed-point equation is jointly
continuous. -/
theorem continuousWithinAt_Dt [NeZero N] (hrM : 0 < rM) (S : Set (Config N n × Form1 N n))
    (hS : ∀ q ∈ S, (∃ (u' : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A' : Form1 N n), BondHyp G h rM y μ q.1 u' A') ∧
      normC y h μ q.2 ≤ a7 h rM) {B₀ : Form1 N n} (hq₀ : (V, B₀) ∈ S) (H : BondHyp G h rM y μ V u A) :
    ContinuousWithinAt (fun q : Config N n × Form1 N n => Dt q.1 y μ h (a7 h rM) q.2) S (V, B₀) := by
  have hK : IsCompact (closedBall (0 : Mat) (a7 h rM)) := isCompact_closedBall _ _
  refine tendsto_fixed_of_unique (P := Config N n × Form1 N n) (X := Mat) (K := closedBall (0 : Mat) (a7 h rM)) hK
    (fun q z => Ct q.1 (q.2 - iotaC q.1 y μ h z) y μ h) (fun q => Dt q.1 y μ h (a7 h rM) q.2) S (p₀ := (V, B₀))
    ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨u', A', H'⟩, hB⟩ := hS q hq
    obtain ⟨h1, h2⟩ := Dt_spec H' hrM q.2 hB
    exact ⟨mem_closedBall_zero_iff.2 h1, h2⟩
  · intro x hx hfx
    have hB := (hS _ hq₀).2
    obtain ⟨⟨z, hz, huq⟩, -⟩ := fixed_exists H hrM B₀ hB
    have h1 := huq x ⟨mem_closedBall_zero_iff.1 hx, hfx⟩
    have h2 := huq _ ⟨(Dt_spec H hrM B₀ hB).1, (Dt_spec H hrM B₀ hB).2⟩
    exact h1.trans h2.symm
  · intro x hx
    have hB := (hS _ hq₀).2
    obtain ⟨hs1, hs2, hs3⟩ := arg_small H hrM hB (mem_closedBall_zero_iff.1 hx)
    have hr := r0_pos (h := h) hrM
    have hsm : normC y h μ (B₀ - iotaC V y μ h x) < r0 h rM := by linarith
    have hC := continuousAt_Ct H hrM hsm
    have hp : ContinuousAt (fun q : (Config N n × Form1 N n) × Mat => (q.1.1, q.2)) ((V, B₀), x) :=
      (continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd
    have hι : ContinuousAt (fun q : (Config N n × Form1 N n) × Mat => iotaC q.1.1 y μ h q.2) ((V, B₀), x) :=
      ContinuousAt.comp (g := fun q : Config N n × Mat => iotaC q.1 y μ h q.2)
        (f := fun q : (Config N n × Form1 N n) × Mat => (q.1.1, q.2)) (x := ((V, B₀), x))
        (continuousAt_iotaC H hrM x) hp
    have hin : ContinuousAt (fun q : (Config N n × Form1 N n) × Mat => (q.1.1, q.1.2 - iotaC q.1.1 y μ h q.2))
        ((V, B₀), x) :=
      (continuousAt_fst.comp continuousAt_fst).prodMk ((continuousAt_snd.comp continuousAt_fst).sub hι)
    exact (ContinuousAt.comp (g := fun q : Config N n × Form1 N n => Ct q.1 q.2 y μ h)
      (f := fun q : (Config N n × Form1 N n) × Mat => (q.1.1, q.1.2 - iotaC q.1.1 y μ h q.2))
      (x := ((V, B₀), x)) hC hin).continuousWithinAt

end MoveAnalytic

/-! ### (J3) `B'` and `Ψ` in a real setting -/

section RealSetting

variable {h m k j : ℕ} {rM : ℝ} {G : GaugeGroup N} (σ : CoordSetting G (r0 h rM) h m k j)
  (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

include hh hm hj in
/-- **`B'` has values in `𝔤`** for `B̃` with values in `𝔤` and `‖B̃‖ ≤ a₈` in a real setting. -/
lemma Bprime_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ ≤ a8) :
    ∀ ν z, Bprime σ B ν z ∈ G.lie := by
  have hRs : ∀ ν z, σ.restrictStar B ν z ∈ G.lie := fun ν z => by
    unfold CoordSetting.restrictStar; split_ifs
    · exact hBg ν z
    · exact G.zero_mem_lie
  have hC : ∀ ν z, σ.Cmap B ν z ∈ G.lie := fun ν z => by
    have h1 := hmap_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG (D := fun c =>
      ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) (fun c hc => by
        have H := coordBondHyp σ hh hm hj hc
        simp only [CoordSetting.Qt]
        exact LQt_mem_lie H hG hGc hLog hrM hrMG (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hRs) ν z
    simp only [CoordSetting.Cmap, Pi.sub_apply]
    simpa [sub_eq_add_neg] using hG.add_mem _ (hRs ν z) _ (G.neg_mem_lie h1)
  have hCn := (norm_Bprime_le σ hh hm hj hrM ha8 B hB).1
  have ha7 := a7_pos (h := h) hrM
  have hD : ∀ c ∈ σ.cset, Dset σ (a7 h rM) (σ.Cmap B) c ∈ G.lie := fun c _ =>
    coord_linearising_ii_real σ hh hm hj hG hGc hreal hLog hrM hrMG hC (by linarith) c
  intro ν z
  have h2 := hmap_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG hD ν z
  simp only [Bprime, Pi.sub_apply]
  simpa [sub_eq_add_neg] using hG.add_mem _ (hC ν z) _ (G.neg_mem_lie h2)

include hh hm hj in
/-- **`Ψ(B̃)` is a gauge field on `𝖻'`**: its values there lie in `G`. -/
lemma Psi_mem [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie) (hB : ‖B‖ ≤ a8) {b : Fin 4 × FineL h m k j}
    (hb : b ∈ σ.bset) : Psi σ B b.1 b.2 ∈ G.carrier :=
  G.carrier.mul_mem (exp_mem_of_lie G (Bprime_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG ha8 hBg hB b.1 b.2))
    (hreal b (Or.inl hb))

include hh hm hj in
/-- `C B̃` has values in `𝔤` for `B̃` with values in `𝔤`, in a real setting. -/
lemma Cmap_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {B : Form1 N (nn h m k j)} (hBg : ∀ ν z, B ν z ∈ G.lie) :
    ∀ ν z, σ.Cmap B ν z ∈ G.lie := by
  have hRs : ∀ ν z, σ.restrictStar B ν z ∈ G.lie := fun ν z => by
    unfold CoordSetting.restrictStar; split_ifs
    · exact hBg ν z
    · exact G.zero_mem_lie
  intro ν z
  have h1 := hmap_mem_lie σ hh hm hj hG hGc hreal hLog hrM hrMG (D := fun c =>
    ((2 * h + 1 : ℕ) : ℂ) • σ.Qt (σ.restrictStar B) c) (fun c hc => by
      have H := coordBondHyp σ hh hm hj hc
      simp only [CoordSetting.Qt]
      exact LQt_mem_lie H hG hGc hLog hrM hrMG (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) hRs) ν z
  simp only [CoordSetting.Cmap, Pi.sub_apply]
  simpa [sub_eq_add_neg] using hG.add_mem _ (hRs ν z) _ (G.neg_mem_lie h1)

include hh hm hj in
/-- **The derivative of `unitLog(V^ref; ·)(c)` along the central bond** at `B'`: `Lq_c + P_c`. -/
lemma fderiv_unitLog_central [NeZero N] (hrM : 0 < rM) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {B' : Form1 N (nn h m k j)} (hB' : normC (cm h m k j c) h c.1 B' < r0 h rM) (U : Mat) :
    fderiv ℂ (fun B => unitLog σ.Vref B (cm h m k j c) c.1 h) B' (deltaB (cb h m k j c) U) =
      Lq σ c U + Pc σ B' c U := by
  have H := coordBondHyp σ hh hm hj hc
  have e : (fun B => unitLog σ.Vref B (cm h m k j c) c.1 h) = fun B =>
      (((2 * h + 1 : ℕ) : ℂ) • Qt σ.Vref (cm h m k j c) c.1 h) B + Ct σ.Vref B (cm h m k j c) c.1 h := by
    funext B; simp only [Ct, ContinuousLinearMap.smul_apply]; abel
  have hCt : DifferentiableAt ℂ (fun B => Ct σ.Vref B (cm h m k j c) c.1 h) B' :=
    (Ct_analyticOn H hrM B' hB').differentiableAt
  have hL : HasFDerivAt (fun B => (((2 * h + 1 : ℕ) : ℂ) • Qt σ.Vref (cm h m k j c) c.1 h) B)
      (((2 * h + 1 : ℕ) : ℂ) • Qt σ.Vref (cm h m k j c) c.1 h) B' := ContinuousLinearMap.hasFDerivAt _
  have hsum : HasFDerivAt (fun B => (((2 * h + 1 : ℕ) : ℂ) • Qt σ.Vref (cm h m k j c) c.1 h) B +
      Ct σ.Vref B (cm h m k j c) c.1 h) (((2 * h + 1 : ℕ) : ℂ) • Qt σ.Vref (cm h m k j c) c.1 h +
        fderiv ℂ (fun B => Ct σ.Vref B (cm h m k j c) c.1 h) B') B' := hL.add hCt.hasFDerivAt
  rw [e, hsum.fderiv]
  have hP : Pc σ B' c = (fderiv ℂ (fun B => Ct σ.Vref B (cm h m k j c) c.1 h) B').comp (deltaB (cb h m k j c)) := by
    have hδ : HasFDerivAt (fun Z : Mat => B' + deltaB (N := N) (cb h m k j c) Z) (deltaB (cb h m k j c)) 0 :=
      (deltaB (N := N) (cb h m k j c)).hasFDerivAt.const_add B'
    have hCt' : HasFDerivAt (fun B => Ct σ.Vref B (cm h m k j c) c.1 h)
        (fderiv ℂ (fun B => Ct σ.Vref B (cm h m k j c) c.1 h) B') (B' + deltaB (N := N) (cb h m k j c) 0) := by
      rw [map_zero, add_zero]; exact hCt.hasFDerivAt
    exact (hCt'.comp (0 : Mat) hδ).fderiv
  rw [hP]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Lq, CoordSetting.q,
    ContinuousLinearMap.smul_apply, qc]

end RealSetting

/-! ### (J1) The family of settings -/

variable {h m k j : ℕ} {rM : ℝ}

/-- `𝖻'^*`: the bonds of `𝖻'` which are not central. -/
def bStarOf (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) :
    Finset (Fin 4 × FineL h m k j) :=
  bset.filter fun b => b ∉ cset.image (cb h m k j)

/-- **The family of settings** of `thm:fluctuation-coordinates`: a Borel set `𝒲` of gauge fields on `𝖼'` and for
`W ∈ 𝒲` a setting `σ_W` of the coordinates with the common sets `𝖼'`, `𝖻'`, and fixed field, whose reference field
depends continuously on `W` and has the averages `W` on `𝖼'`. -/
structure CoordFamily (G : GaugeGroup N) (rM : ℝ) (h m k j : ℕ) where
  /-- `𝖼'` -/
  cset : Finset (Fin 4 × CoarseL h m k j)
  /-- `𝖻'` -/
  bset : Finset (Fin 4 × FineL h m k j)
  /-- the fixed field on `𝖿'` -/
  fixed : Config N (nn h m k j)
  /-- `𝒲` -/
  W : Set (↥cset → G.carrier)
  W_meas : MeasurableSet W
  /-- the settings -/
  σ : (↥cset → G.carrier) → CoordSetting G (r0 h rM) h m k j
  cset_eq : ∀ w, (σ w).cset = cset
  bset_eq : ∀ w, (σ w).bset = bset
  fixed_eq : ∀ w, (σ w).fixed = fixed
  real : ∀ w ∈ W, (σ w).IsReal
  cont : ContinuousOn (fun w => (σ w).Vref) W
  avg : ∀ w ∈ W, ∀ c : ↥cset, avgM (σ w).Vref (cm h m k j c.1) c.1.1 h = (w c : GLN)

namespace CoordFamily

variable {G : GaugeGroup N} (F : CoordFamily G rM h m k j)

open Classical in
/-- A gauge field on `𝖻'`, completed by the fixed field on `𝖿'` and by `id` on the other bonds (which the averages
on `𝖼'` do not see). -/
def toConfig (V : ↥F.bset → GLN) : Config N (nn h m k j) :=
  fun ν z => if hb : (ν, z) ∈ F.bset then V ⟨(ν, z), hb⟩ else if (ν, z) ∈ fset F.cset F.bset then F.fixed ν z else 1

/-- The averages of a gauge field on `𝖻'` on the bonds of `𝖼'`. -/
def avgOf (V : ↥F.bset → GLN) : ↥F.cset → GLN := fun c => avgM (F.toConfig V) (cm h m k j c.1) c.1.1 h

open Classical in
/-- A function on `𝖻'^*` with values in `𝔤`, extended by zero to a form. -/
def formOf (hG : G.LieInput) (B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) : Form1 N (nn h m k j) :=
  fun ν z => if hb : (ν, z) ∈ bStarOf F.cset F.bset then ((B ⟨(ν, z), hb⟩ : ↥(lieSub hG)) : Mat) else 0

/-- `Ψ(W, B̃)` as a gauge field on `𝖻'`. -/
def PsiF (hG : G.LieInput) (w : ↥F.cset → G.carrier) (B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) :
    ↥F.bset → GLN :=
  fun b => Psi (F.σ w) (F.formOf hG B) b.1.1 b.1.2

lemma restrictStar_eq (w w' : ↥F.cset → G.carrier) : (F.σ w).restrictStar = (F.σ w').restrictStar := by
  have hm : ∀ w b, b ∈ (F.σ w).bStar ↔ b ∈ F.bset ∧ b ∉ cb h m k j '' (F.cset : Set (Fin 4 × CoarseL h m k j)) :=
    fun w b => by simp only [CoordSetting.bStar, CoordSetting.central, F.cset_eq, F.bset_eq, Set.mem_setOf_eq]
  funext B ν z
  unfold CoordSetting.restrictStar
  by_cases hb : (ν, z) ∈ (F.σ w).bStar
  · rw [if_pos hb, if_pos ((hm w' _).2 ((hm w _).1 hb))]
  · rw [if_neg hb, if_neg fun h' => hb ((hm w _).2 ((hm w' _).1 h'))]

section Continuity

variable [NeZero N] (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM)
include hh hm hj

lemma bondHyp (w : ↥F.cset → G.carrier) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ F.cset) :
    BondHyp G h rM (cm h m k j c) c.1 (F.σ w).Vref ((F.σ w).u c) ((F.σ w).A c) :=
  coordBondHyp (F.σ w) hh hm hj (by rw [F.cset_eq]; exact hc)

include hrM in
/-- **`(W, B) ↦ D̃_W(B)(c)` is continuous on `𝒲 × {‖B‖ ≤ a₇}`.** -/
theorem continuousWithinAt_Dset {c : Fin 4 × CoarseL h m k j} (hc : c ∈ F.cset) {w₀ : ↥F.cset → G.carrier}
    (hw₀ : w₀ ∈ F.W) {X₀ : Form1 N (nn h m k j)} (hX₀ : ‖X₀‖ ≤ a7 h rM) :
    ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => Dset (F.σ q.1) (a7 h rM) q.2 c)
      (F.W ×ˢ {X | ‖X‖ ≤ a7 h rM}) (w₀, X₀) := by
  set T : Set (Config N (nn h m k j) × Form1 N (nn h m k j)) := {q | (∃ (u' : Site (nn h m k j) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ) (A' : Form1 N (nn h m k j)), BondHyp G h rM (cm h m k j c) c.1 q.1 u' A') ∧
      normC (cm h m k j c) h c.1 q.2 ≤ a7 h rM} with hT
  have hmaps : MapsTo (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => ((F.σ q.1).Vref, q.2))
      (F.W ×ˢ {X | ‖X‖ ≤ a7 h rM}) T := fun q hq =>
    ⟨⟨_, _, F.bondHyp hh hm hj q.1 hc⟩, (normC_le_norm _ _ _).trans hq.2⟩
  have hf : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => ((F.σ q.1).Vref, q.2))
      (F.W ×ˢ {X | ‖X‖ ≤ a7 h rM}) (w₀, X₀) :=
    (ContinuousWithinAt.comp (g := fun w => (F.σ w).Vref) (f := Prod.fst) (t := F.W) (F.cont w₀ hw₀)
      continuousWithinAt_fst fun q (hq : q ∈ F.W ×ˢ {X | ‖X‖ ≤ a7 h rM}) => hq.1).prodMk continuousWithinAt_snd
  have hq₀ : ((F.σ w₀).Vref, X₀) ∈ T :=
    hmaps (show (w₀, X₀) ∈ F.W ×ˢ {X : Form1 N (nn h m k j) | ‖X‖ ≤ a7 h rM} from ⟨hw₀, hX₀⟩)
  have hg := continuousWithinAt_Dt (V := (F.σ w₀).Vref) (B₀ := X₀) (u := (F.σ w₀).u c) (A := (F.σ w₀).A c)
    hrM T (fun q hq => hq) hq₀ (F.bondHyp hh hm hj w₀ hc)
  refine (ContinuousWithinAt.comp (g := fun q : Config N (nn h m k j) × Form1 N (nn h m k j) =>
    Dt q.1 (cm h m k j c) c.1 h (a7 h rM) q.2)
    (f := fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => ((F.σ q.1).Vref, q.2)) (x := (w₀, X₀))
    hg hf hmaps).congr (fun q hq => ?_) ?_
  · exact Dset_of_mem (F.σ q.1) (by rw [F.cset_eq]; exact hc)
  · exact Dset_of_mem (F.σ w₀) (by rw [F.cset_eq]; exact hc)

include hrM in
/-- `W ↦ (Lq_c(V^ref_W))⁻¹` is continuous on `𝒲`. -/
lemma continuousWithinAt_qinv {c : Fin 4 × CoarseL h m k j} (hc : c ∈ F.cset) {w₀ : ↥F.cset → G.carrier}
    (hw₀ : w₀ ∈ F.W) : ContinuousWithinAt (fun w => (F.σ w).qinv c) F.W w₀ :=
  ContinuousAt.comp_continuousWithinAt (g := fun V : Config N (nn h m k j) =>
      Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V (cm h m k j c) c.1 h))
    (continuousAt_qinv (F.bondHyp hh hm hj w₀ hc) hrM) (F.cont w₀ hw₀)

include hrM in
/-- `W ↦ L Q̃_W(·)(c)` is continuous on `𝒲`. -/
lemma continuousWithinAt_LQt {c : Fin 4 × CoarseL h m k j} (hc : c ∈ F.cset) {w₀ : ↥F.cset → G.carrier}
    (hw₀ : w₀ ∈ F.W) :
    ContinuousWithinAt (fun w => ((2 * h + 1 : ℕ) : ℂ) • Qt (F.σ w).Vref (cm h m k j c) c.1 h) F.W w₀ := by
  have e : (fun w => ((2 * h + 1 : ℕ) : ℂ) • Qt (F.σ w).Vref (cm h m k j c) c.1 h) =
      fun w => fderiv ℂ (fun B => unitLog (F.σ w).Vref B (cm h m k j c) c.1 h) 0 := funext fun w => LQt_gen _
  rw [e]
  exact ContinuousAt.comp_continuousWithinAt (g := fun V : Config N (nn h m k j) =>
      fderiv ℂ (fun B => unitLog V B (cm h m k j c) c.1 h) 0)
    (continuousAt_fderiv_unitLog (F.bondHyp hh hm hj w₀ hc) hrM) (F.cont w₀ hw₀)

include hrM in
/-- `(W, D) ↦ h_W D` is continuous, for `D` depending continuously on the parameter. -/
lemma continuousWithinAt_hmap {S : Set ((↥F.cset → G.carrier) × Form1 N (nn h m k j))}
    {q₀ : (↥F.cset → G.carrier) × Form1 N (nn h m k j)} (hS : ∀ q ∈ S, q.1 ∈ F.W) (hq₀ : q₀ ∈ S)
    (D : (↥F.cset → G.carrier) × Form1 N (nn h m k j) → Fin 4 × CoarseL h m k j → Mat)
    (hD : ∀ c ∈ F.cset, ContinuousWithinAt (fun q => D q c) S q₀) :
    ContinuousWithinAt (fun q => (F.σ q.1).hmap (D q)) S q₀ := by
  have e : (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ q.1).hmap (D q)) = fun q =>
      ∑ c ∈ F.cset, deltaB (cb h m k j c) ((F.σ q.1).qinv c (D q c)) := funext fun q => by
    simp only [CoordSetting.hmap, F.cset_eq]
  rw [e]
  refine tendsto_finsetSum _ fun c hc => ?_
  have hq : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ q.1).qinv c) S q₀ :=
    ContinuousWithinAt.comp (g := fun w => (F.σ w).qinv c) (f := Prod.fst) (t := F.W)
      (F.continuousWithinAt_qinv hh hm hj hrM hc (hS q₀ hq₀)) continuousWithinAt_fst fun q hq => hS q hq
  exact ((deltaB (N := N) (cb h m k j c)).continuous.continuousAt).comp_continuousWithinAt
    (hq.clm_apply (hD c hc))

include hrM in
/-- `(W, B) ↦ C_W B` is continuous on `𝒲 × Form1`. -/
lemma continuousWithinAt_Cmap {S : Set ((↥F.cset → G.carrier) × Form1 N (nn h m k j))}
    {q₀ : (↥F.cset → G.carrier) × Form1 N (nn h m k j)} (hS : ∀ q ∈ S, q.1 ∈ F.W) (hq₀ : q₀ ∈ S) :
    ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ q.1).Cmap q.2) S q₀ := by
  set w₀ := q₀.1
  have hR : ∀ q : (↥F.cset → G.carrier) × Form1 N (nn h m k j),
      (F.σ q.1).restrictStar q.2 = (F.σ w₀).restrictStar q.2 := fun q => by rw [F.restrictStar_eq q.1 w₀]
  have hRc : Continuous fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ w₀).restrictStar q.2 := by
    refine continuous_pi fun ν => continuous_pi fun z => ?_
    simp only [CoordSetting.restrictStar]
    split_ifs
    · exact (continuous_apply z).comp ((continuous_apply ν).comp continuous_snd)
    · exact continuous_const
  have e : (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ q.1).Cmap q.2) = fun q =>
      (F.σ w₀).restrictStar q.2 - (F.σ q.1).hmap fun c =>
        (((2 * h + 1 : ℕ) : ℂ) • Qt (F.σ q.1).Vref (cm h m k j c) c.1 h) ((F.σ w₀).restrictStar q.2) :=
    funext fun q => by
      simp only [CoordSetting.Cmap, CoordSetting.Qt, hR q, ContinuousLinearMap.smul_apply]
  rw [e]
  refine hRc.continuousWithinAt.sub (F.continuousWithinAt_hmap hh hm hj hrM hS hq₀ _ fun c hc => ?_)
  have hL : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) =>
      ((2 * h + 1 : ℕ) : ℂ) • Qt (F.σ q.1).Vref (cm h m k j c) c.1 h) S q₀ :=
    ContinuousWithinAt.comp (g := fun w => ((2 * h + 1 : ℕ) : ℂ) • Qt (F.σ w).Vref (cm h m k j c) c.1 h)
      (f := Prod.fst) (t := F.W) (F.continuousWithinAt_LQt hh hm hj hrM hc (hS q₀ hq₀)) continuousWithinAt_fst
      fun q hq => hS q hq
  exact hL.clm_apply hRc.continuousWithinAt

include hrM in
/-- **`Ψ` is continuous on `𝒲 × {‖B̃‖ ≤ a₈}`** (the proof of `thm:fluctuation-coordinates`(iii): `W ↦ V^ref_W` is
continuous, and so are `h_W` and `C_W`, through `q_c`, and `D̃_W`). -/
theorem continuousWithinAt_Psi {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
    {q₀ : (↥F.cset → G.carrier) × Form1 N (nn h m k j)} (hq₀ : q₀ ∈ F.W ×ˢ {X | ‖X‖ ≤ a8}) :
    ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => Psi (F.σ q.1) q.2)
      (F.W ×ˢ {X | ‖X‖ ≤ a8}) q₀ := by
  set S := F.W ×ˢ {X : Form1 N (nn h m k j) | ‖X‖ ≤ a8} with hSdef
  have hS : ∀ q ∈ S, q.1 ∈ F.W := fun q hq => hq.1
  have hC := F.continuousWithinAt_Cmap hh hm hj hrM hS hq₀
  have ha7 := a7_pos (h := h) hrM
  have hmaps : MapsTo (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (q.1, (F.σ q.1).Cmap q.2)) S
      (F.W ×ˢ {X | ‖X‖ ≤ a7 h rM}) := fun q hq =>
    ⟨hq.1, by
      have := (norm_Bprime_le (F.σ q.1) hh hm hj hrM ha8 q.2 hq.2).1
      show ‖(F.σ q.1).Cmap q.2‖ ≤ a7 h rM
      linarith⟩
  have hD : ∀ c ∈ F.cset, ContinuousWithinAt
      (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => Dset (F.σ q.1) (a7 h rM) ((F.σ q.1).Cmap q.2) c)
      S q₀ := fun c hc => by
    have hm₀ := hmaps hq₀
    have hg := F.continuousWithinAt_Dset hh hm hj hrM hc hm₀.1 hm₀.2
    exact ContinuousWithinAt.comp (g := fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) =>
        Dset (F.σ q.1) (a7 h rM) q.2 c)
      (f := fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (q.1, (F.σ q.1).Cmap q.2)) (x := q₀)
      hg (continuousWithinAt_fst.prodMk hC) hmaps
  have hB' : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => Bprime (F.σ q.1) q.2)
      S q₀ := by
    unfold Bprime
    exact hC.sub (F.continuousWithinAt_hmap hh hm hj hrM hS hq₀ _ hD)
  have hV : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => (F.σ q.1).Vref) S q₀ :=
    ContinuousWithinAt.comp (g := fun w => (F.σ w).Vref) (f := Prod.fst) (t := F.W) (F.cont q₀.1 hq₀.1)
      continuousWithinAt_fst fun q hq => hS q hq
  show ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) =>
    moveC (F.σ q.1).Vref (Bprime (F.σ q.1) q.2)) S q₀
  exact ContinuousAt.comp_continuousWithinAt (g := fun p : Config N (nn h m k j) × Form1 N (nn h m k j) =>
      moveC p.1 p.2)
    (f := fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) => ((F.σ q.1).Vref, Bprime (F.σ q.1) q.2))
    continuous_moveC.continuousAt (hV.prodMk hB')

end Continuity

/-! ### (J3) The image of `Ψ` and the map `Φ` -/

section Image

open Classical

variable (hG : G.LieInput)

/-- The functions `B̃` on `𝖻'^*` with values in `𝔤` and `‖B̃‖ ≤ a₈`. -/
def ballB (a8 : ℝ) : Set (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) :=
  {B | ∀ b, ‖((B b : ↥(lieSub hG)) : Mat)‖ ≤ a8}

lemma formOf_mem_lie (B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) : ∀ ν z, F.formOf hG B ν z ∈ G.lie := by
  intro ν z
  unfold formOf
  split_ifs
  · exact (B _).2
  · exact G.zero_mem_lie

lemma norm_formOf_le {a8 : ℝ} (ha : 0 ≤ a8) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) : ‖F.formOf hG B‖ ≤ a8 := by
  refine (pi_norm_le_iff_of_nonneg ha).2 fun ν => (pi_norm_le_iff_of_nonneg ha).2 fun z => ?_
  unfold formOf
  split_ifs with hb
  · exact hB _
  · simpa using ha

/-- `Ψ(W, B̃)` as a gauge field on `𝖻'` with values in `G`. -/
def PsiG (w : ↥F.cset → G.carrier) (B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) : ↥F.bset → G.carrier :=
  fun b => if hmem : Psi (F.σ w) (F.formOf hG B) b.1.1 b.1.2 ∈ G.carrier then ⟨_, hmem⟩ else 1

/-- The averages of a gauge field on `𝖻'`, with values in `G` where they lie in `G`. -/
def avgG (V : ↥F.bset → G.carrier) (c : ↥F.cset) : G.carrier :=
  if hmem : avgM (F.toConfig fun b => ((V b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h ∈ G.carrier then
    ⟨_, hmem⟩ else 1

/-- **`Φ`**: the averages on the central bonds, the field itself on `𝖻'^*`. -/
def Phi (V : ↥F.bset → G.carrier) : ↥F.bset → G.carrier := fun b =>
  if hb : ∃ c ∈ F.cset, cb h m k j c = b.1 then F.avgG V ⟨hb.choose, hb.choose_spec.1⟩ else V b

variable [NeZero N] (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hGc : IsClosed G.mats) {r : ℝ}
  (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
    (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
  (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {a8 : ℝ} (ha8 : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 ≤ a7 h rM)
  (ha0 : 0 ≤ a8)
include hh hm hj hGc hLog hrM hrMG ha8 ha0

lemma PsiG_val {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (b : ↥F.bset) :
    ((F.PsiG hG w B b : G.carrier) : GLN) = Psi (F.σ w) (F.formOf hG B) b.1.1 b.1.2 := by
  have hmem := Psi_mem (F.σ w) hh hm hj hG hGc (F.real w hw) hLog hrM hrMG ha8 (F.formOf_mem_lie hG B)
    (F.norm_formOf_le hG ha0 hB) (b := b.1) (by rw [F.bset_eq]; exact b.2)
  simp only [PsiG, dif_pos hmem]

omit ha0 in
/-- `B'` vanishes off `𝖻'`. -/
lemma Bprime_off (w : ↥F.cset → G.carrier) (B : Form1 N (nn h m k j)) {ν : Fin 4} {z : FineL h m k j}
    (hb : (ν, z) ∉ F.bset) : Bprime (F.σ w) B ν z = 0 := by
  have hnc : (ν, z) ∉ (F.σ w).central := fun ⟨c, hc, he⟩ => hb (by
    rw [← he, ← F.bset_eq w]; exact (F.σ w).central_mem c hc)
  have hns : (ν, z) ∉ (F.σ w).bStar := fun h' => hb (by rw [← F.bset_eq w]; exact h'.1)
  simp only [Bprime, CoordSetting.Cmap, Pi.sub_apply, hmap_apply_not_central _ _ hnc, sub_zero,
    CoordSetting.restrictStar, if_neg hns]

/-- On the bonds of `B¹(c)`, the completed field of `Ψ(W, B̃)` is `Ψ(W, B̃)`. -/
lemma toConfig_PsiG_box {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) {ν : Fin 4} {z : FineL h m k j} (hbx : BondBc (cm h m k j c.1) h c.1.1 ν z) :
    F.toConfig (fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) ν z = Psi (F.σ w) (F.formOf hG B) ν z := by
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  simp only [toConfig]
  split_ifs with hb hf'
  · exact F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB ⟨(ν, z), hb⟩
  swap
  · exact absurd ⟨hb, c.1, c.2, hbx⟩ hf'
  · have hf : (ν, z) ∈ fset (F.σ w).cset (F.σ w).bset := ⟨by rw [F.bset_eq]; exact hb, c.1, hc, hbx⟩
    have h0 := F.Bprime_off hh hm hj hGc hLog hrM hrMG ha8 w (F.formOf hG B) hb
    simp only [Psi, moveC]
    rw [h0, smul_zero, (F.σ w).Vref_fixed _ hf, F.fixed_eq]
    apply Units.ext; simp

/-- **The loops of `Ψ(W, B̃)` are within `r₀/2` of `id`**: in the gauge of the bond, the field on `B¹(c)` is
`e^{iTB'}e^{iA₀}`. -/
lemma loops_PsiG {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) (x : Pts h) (Γ Γ' : Ords (offP h x)) :
    ‖(((F.toConfig (fun b => ((F.PsiG hG w B b : G.carrier) : GLN))).hol (lpath (ι := Pts h)
      (P := fun x => Ords (offP h x)) (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖
      ≤ r0 h rM / 2 := by
  have hn := LocalLevels.nn_ge h m k j hj
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  have H := coordBondHyp (F.σ w) hh hm hj hc
  set B' := Bprime (F.σ w) (F.formOf hG B) with hB'
  set T := Tmap (cm h m k j c.1) c.1.1 h ((F.σ w).u c.1) with hT
  set A₀ := restrictC (cm h m k j c.1) h c.1.1 ((F.σ w).A c.1) with hA₀
  have e1 := RetainedAdmissiblePair.hol_lpath_congr_on_box hn (y := cm h m k j c.1) (μ := c.1.1)
    (V := F.toConfig (fun b => ((F.PsiG hG w B b : G.carrier) : GLN))) (W := Psi (F.σ w) (F.formOf hG B))
    (fun ν z hbx => F.toConfig_PsiG_box hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw
    hB c hbx) x Γ Γ'
  have e2 := hol_lpath_gauge (Psi (F.σ w) (F.formOf hG B)) ((F.σ w).u c.1) (cm h m k j c.1) c.1.1 h x Γ Γ'
  rw [H.u0, one_mul, _root_.inv_one, mul_one] at e2
  have e3 := RetainedAdmissiblePair.hol_lpath_congr_on_box hn (y := cm h m k j c.1) (μ := c.1.1)
    (V := (Psi (F.σ w) (F.formOf hG B)).gauge ((F.σ w).u c.1))
    (W := W2 A₀ (T B')) (fun ν z hbx => by
      rw [Psi, ← moveC_gauge]
      simp only [W2, moveC, oneC, hT, Tmap_apply, restrictC_of_bond hbx, hA₀, H.gauge ν z hbx, mul_one]
      rfl) x Γ Γ'
  rw [e1, ← e2, e3]
  have hA : ‖A₀‖ ≤ r0 h rM ^ 2 / (32 * Lr h ^ 3) := by rw [hA₀, norm_A0 H]; exact H.A_small
  have hBn := (norm_Bprime_le (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)).2
  have hTB : ‖T B'‖ ≤ a7 h rM := by rw [hT, norm_Tmap H]; exact (normC_le_norm _ _ _).trans hBn
  have hr0 := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have hL := Lr_ge_one h
  have ha7r : a7 h rM ≤ r0 h rM := by
    unfold a7
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hL (n := 6), pow_le_one₀ hr0.le hr1 (n := 2)]
  have hAr : ‖A₀‖ ≤ r0 h rM := hA.trans (by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hL (n := 3), pow_le_one₀ hr0.le hr1 (n := 2)])
  have hs := pair_small (h := h) hAr (hTB.trans ha7r)
  refine ((avgM_W2_lin (h := h) (cm h m k j c.1) c.1.1 A₀ (T B') hs).1 x Γ Γ').trans ?_
  -- `7L(‖A₀‖ + ‖TB'‖) ≤ 7L(r₀²/(32L³) + r₀²/(192L⁶)) ≤ r₀/2`
  have hL3 : Lr h * (r0 h rM ^ 2 / (32 * Lr h ^ 3)) ≤ r0 h rM ^ 2 / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [one_le_pow₀ hL (n := 2), sq_nonneg (r0 h rM), mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 2))
      (sq_nonneg (r0 h rM))]
  have hL6 : Lr h * a7 h rM ≤ r0 h rM ^ 2 / 192 := by
    unfold a7
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [one_le_pow₀ hL (n := 5), mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 5)) (sq_nonneg (r0 h rM))]
  have hLr : ((2 * h + 1 : ℕ) : ℝ) = Lr h := rfl
  rw [hLr]
  have hsum : Lr h * (‖A₀‖ + ‖T B'‖) ≤ r0 h rM ^ 2 / 32 + r0 h rM ^ 2 / 192 := by
    have := Lr_pos h
    nlinarith [mul_le_mul_of_nonneg_left hA this.le, mul_le_mul_of_nonneg_left hTB this.le]
  nlinarith [pow_le_one₀ hr0.le hr1 (n := 2), sq_nonneg (r0 h rM)]

/-- **The averages of `Ψ(W, B̃)` are `W`.** -/
lemma avgG_PsiG {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) : F.avgG (F.PsiG hG w B) c = w c := by
  have hn := LocalLevels.nn_ge h m k j hj
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  have hcongr : avgM (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h =
      avgM (Psi (F.σ w) (F.formOf hG B)) (cm h m k j c.1) c.1.1 h := by
    refine avgM_congrC hn fun ν z hbx => ?_
    simp only [toConfig]
    split_ifs with hb hf'
    · exact F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB ⟨(ν, z), hb⟩
    swap
    · exact absurd ⟨hb, c.1, c.2, hbx⟩ hf'
    · have hf : (ν, z) ∈ fset (F.σ w).cset (F.σ w).bset := ⟨by rw [F.bset_eq]; exact hb, c.1, hc, hbx⟩
      have h0 := F.Bprime_off hh hm hj hGc hLog hrM hrMG ha8 w (F.formOf hG B) hb
      simp only [Psi, moveC]
      rw [h0, smul_zero, (F.σ w).Vref_fixed _ hf, F.fixed_eq]
      apply Units.ext; simp
  have havg := fluct_avg (F.σ w) hh hm hj hrM ha8 (F.formOf hG B) (F.norm_formOf_le hG ha0 hB) hc
  have hmem : avgM (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h ∈
      G.carrier := by rw [hcongr, havg, F.avg w hw c]; exact (w c).2
  simp only [avgG, dif_pos hmem]
  apply Subtype.ext
  show avgM _ _ _ _ = _
  rw [hcongr, havg, F.avg w hw c]

omit hh hm hj hGc hLog hrMG in
/-- `a₈ < log 2`: `2a₈ ≤ a₇ = r₀²/(192L⁶) ≤ 1/192`. -/
lemma a8_lt_log2 : a8 < Real.log 2 := by
  have hL := Lr_ge_one h
  have hL6 : 1 ≤ Lr h ^ 6 := one_le_pow₀ hL
  have hr1 := r0_le_one h rM
  have hr0 := r0_pos (h := h) hrM
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hx : 0 ≤ 4 * Lr h ^ 3 * Cul h rM * a8 := by have := Lr_pos h; positivity
  have h2 : 2 * a8 ≤ a7 h rM := by
    have e : (2 + 4 * Lr h ^ 3 * Cul h rM) * a8 = 2 * a8 + 4 * Lr h ^ 3 * Cul h rM * a8 := by ring
    linarith
  have h7 : a7 h rM ≤ 1 / 192 := by
    unfold a7
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_one₀ hr0.le hr1 (n := 2)]
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢; linarith
  linarith

/-- On `𝖻'^*`, `Ψ(W, B̃) = e^{iB̃}V^ref_W`. -/
lemma PsiG_star {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (b : ↥(bStarOf F.cset F.bset)) :
    ((F.PsiG hG w B ⟨b.1, (Finset.mem_filter.1 b.2).1⟩ : G.carrier) : GLN) =
      expU (Complex.I • ((B b : ↥(lieSub hG)) : Mat)) * (F.σ w).Vref b.1.1 b.1.2 := by
  rw [F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB]
  have hbs : b.1 ∈ (F.σ w).bStar := by
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 b.2
    refine ⟨by rw [F.bset_eq]; exact hb1, fun ⟨c, hc, he⟩ => hb2 ?_⟩
    rw [Finset.mem_image]; exact ⟨c, by rw [← F.cset_eq w]; exact hc, he⟩
  have h1 := congrFun (congrFun (restrictStar_Bprime (F.σ w) (F.formOf hG B)) b.1.1) b.1.2
  simp only [CoordSetting.restrictStar, if_pos hbs] at h1
  have h2 : F.formOf hG B b.1.1 b.1.2 = ((B b : ↥(lieSub hG)) : Mat) := by
    simp only [formOf, dif_pos b.2]
  simp only [Psi, moveC]
  rw [h1, h2]

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma cb_mem (c : ↥F.cset) : cb h m k j c.1 ∈ F.bset := by
  have := (F.σ fun _ => 1).central_mem c.1 (by rw [F.cset_eq]; exact c.2)
  rwa [F.bset_eq] at this

omit hGc hLog hrM hrMG ha8 ha0 hh hm in
lemma Phi_central (V : ↥F.bset → G.carrier) (c : ↥F.cset) :
    F.Phi V ⟨cb h m k j c.1, F.cb_mem c⟩ = F.avgG V c := by
  have hb : ∃ c' ∈ F.cset, cb h m k j c' = cb h m k j c.1 := ⟨c.1, c.2, rfl⟩
  simp only [Phi, dif_pos hb]
  congr 1
  exact Subtype.ext (cb_injective hj hb.choose_spec.2)

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma Phi_star (V : ↥F.bset → G.carrier) (b : ↥(bStarOf F.cset F.bset)) :
    F.Phi V ⟨b.1, (Finset.mem_filter.1 b.2).1⟩ = V ⟨b.1, (Finset.mem_filter.1 b.2).1⟩ := by
  have hb : ¬∃ c ∈ F.cset, cb h m k j c = b.1 := fun ⟨c, hc, he⟩ =>
    (Finset.mem_filter.1 b.2).2 (Finset.mem_image.2 ⟨c, hc, he⟩)
  simp only [Phi, dif_neg hb]

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma continuous_toConfig : Continuous fun V : ↥F.bset → G.carrier => F.toConfig fun b => ((V b : G.carrier) : GLN) := by
  refine continuous_pi fun ν => continuous_pi fun z => ?_
  simp only [toConfig]
  split_ifs with hb
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma isGField_toConfig (V : ↥F.bset → G.carrier) : LatticeKappa.IsGField G (F.toConfig fun b => ((V b : G.carrier) : GLN)) :=
  fun ν z => by
    simp only [toConfig]
    split_ifs with hb hf
    · exact (V _).2
    · have hf' : (ν, z) ∈ fset (F.σ fun _ => 1).cset (F.σ fun _ => 1).bset := by
        rw [F.cset_eq, F.bset_eq]; exact hf
      have := (F.σ fun _ => 1).fixed_G _ hf'
      rwa [F.fixed_eq] at this
    · exact G.carrier.one_mem

/-- **`Φ` is continuous at the points of `𝓘`**: the loops stay within `r₀` of `id` nearby, so that the averages lie
in `G` and depend continuously on the field. -/
theorem continuousAt_Phi {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) : ContinuousAt F.Phi (F.PsiG hG w B) := by
  set V₀ := F.PsiG hG w B with hV₀
  have hr0 := r0_pos (h := h) hrM
  have hr1 := r0_le_one h rM
  have hL := Lr_pos h
  have hr0r : r0 h rM ≤ r := by
    have h1 : r0 h rM ≤ rM / 4 := min_le_right _ _
    have h2 : rM / 4 ≤ r := by
      have hLr1 := Lr_ge_one h
      have : r / (16 * Lr h) ≤ r := by
        have hr : 0 ≤ r := by
          have := hrM.trans_le hrMG
          exact le_of_lt (by
            by_contra hn; push_neg at hn
            have : r / (16 * Lr h) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn (by positivity)
            linarith)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    linarith
  refine continuousAt_pi.2 fun b => ?_
  unfold Phi
  split_ifs with hb
  · set c : ↥F.cset := ⟨hb.choose, hb.choose_spec.1⟩
    have hloops : ∀ᶠ V in 𝓝 V₀, ∀ (x : Pts h) (Γ Γ' : Ords (offP h x)),
        ‖(((F.toConfig fun b => ((V b : G.carrier) : GLN)).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
          (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < r0 h rM := by
      refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun Γ => Filter.eventually_all.2 fun Γ' => ?_
      have hcont : Continuous fun V : ↥F.bset → G.carrier =>
          ‖(((F.toConfig fun b => ((V b : G.carrier) : GLN)).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
            (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ :=
        ((Units.continuous_val.comp ((continuous_hol _).comp F.continuous_toConfig)).sub continuous_const).norm
      refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
      have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
      linarith
    have hmem : ∀ᶠ V in 𝓝 V₀, avgM (F.toConfig fun b => ((V b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h ∈
        G.carrier := by
      filter_upwards [hloops] with V hV
      exact avgM_mem_of_log_radius G hGc hLog _ (F.isGField_toConfig V) _ _ h fun x Γ Γ' =>
        (hV x Γ Γ').le.trans hr0r
    have hval : ContinuousAt (fun V : ↥F.bset → G.carrier =>
        ((avgM (F.toConfig fun b => ((V b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h : GLN) : Mat)) V₀ := by
      have h1 := continuousAt_avgM_val (V₀ := F.toConfig fun b => ((V₀ b : G.carrier) : GLN))
        (y := cm h m k j c.1) (μ := c.1.1) (h := h) fun x Γ Γ' => by
          have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
          linarith
      exact ContinuousAt.comp (g := fun V' : Config N (nn h m k j) =>
          ((avgM V' (cm h m k j c.1) c.1.1 h : GLN) : Mat))
        (f := fun V : ↥F.bset → G.carrier => F.toConfig fun b => ((V b : G.carrier) : GLN)) (x := V₀) h1
        F.continuous_toConfig.continuousAt
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff, WilsonLoop.isInducing_units_val.continuousAt_iff]
    refine hval.congr ?_
    filter_upwards [hmem] with V hV
    simp only [Function.comp_apply, avgG, dif_pos hV]
  · exact continuous_apply b |>.continuousAt

/-- The image `𝓘` of `Ψ` on `𝒲 × {‖B̃‖ ≤ a₈}`. -/
def Img (a8 : ℝ) : Set (↥F.bset → G.carrier) :=
  (fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) => F.PsiG hG p.1 p.2) ''
    (F.W ×ˢ F.ballB hG a8)

/-- **`Φ` determines the parameters on `𝒲 × {‖B̃‖ ≤ a₈}`**: the averages give `W`, and on `𝖻'^*` the field
`e^{iB̃}V^ref_W` gives `B̃`. -/
theorem Phi_PsiG_inj {w₁ w₂ : ↥F.cset → G.carrier} (hw₁ : w₁ ∈ F.W) (hw₂ : w₂ ∈ F.W)
    {B₁ B₂ : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)} (hB₁ : B₁ ∈ F.ballB hG a8) (hB₂ : B₂ ∈ F.ballB hG a8)
    (he : F.Phi (F.PsiG hG w₁ B₁) = F.Phi (F.PsiG hG w₂ B₂)) : w₁ = w₂ ∧ B₁ = B₂ := by
  have hw : w₁ = w₂ := funext fun c => by
    have := congrFun he ⟨cb h m k j c.1, F.cb_mem c⟩
    rwa [F.Phi_central hj, F.Phi_central hj, F.avgG_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₁ hB₁,
      F.avgG_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₂ hB₂] at this
  subst hw
  have hlt := a8_lt_log2 hrM ha8 ha0
  refine ⟨rfl, funext fun b => ?_⟩
  have h1 := congrArg (fun V : ↥F.bset → G.carrier => ((V ⟨b.1, (Finset.mem_filter.1 b.2).1⟩ : G.carrier) : GLN)) he
  simp only [F.Phi_star, F.PsiG_star hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₁ hB₁,
    F.PsiG_star hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₁ hB₂] at h1
  have h2 := congrArg Units.val (mul_right_cancel h1)
  simp only [expU_val] at h2
  exact Subtype.ext (exp_I_inj ((hB₁ b).trans_lt hlt) ((hB₂ b).trans_lt hlt) h2)

/-- **`Φ` is injective on `𝓘`.** -/
theorem Phi_injOn : InjOn F.Phi (F.Img hG a8) := by
  rintro _ ⟨⟨w₁, B₁⟩, ⟨hw₁, hB₁⟩, rfl⟩ _ ⟨⟨w₂, B₂⟩, ⟨hw₂, hB₂⟩, rfl⟩ he
  obtain ⟨rfl, rfl⟩ := F.Phi_PsiG_inj hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₁ hw₂ hB₁ hB₂ he
  rfl

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma continuous_formOf : Continuous (F.formOf hG) := by
  refine continuous_pi fun ν => continuous_pi fun z => ?_
  simp only [formOf]
  split_ifs with hb
  · exact continuous_subtype_val.comp (continuous_apply _)
  · exact continuous_const

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma isClosed_ballB : IsClosed (F.ballB hG a8) := by
  have e : F.ballB hG a8 = ⋂ b, {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG) | ‖((B b : ↥(lieSub hG)) : Mat)‖ ≤ a8} := by
    ext B; simp only [ballB, Set.mem_setOf_eq, Set.mem_iInter]
  rw [e]
  exact isClosed_iInter fun b => isClosed_le
    (continuous_norm.comp (continuous_subtype_val.comp (continuous_apply b))) continuous_const

/-- `(W, B̃) ↦ Ψ(W, B̃)` is continuous on `𝒲 × {‖B̃‖ ≤ a₈}`. -/
theorem continuousOn_PsiG : ContinuousOn (fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) =>
    F.PsiG hG p.1 p.2) (F.W ×ˢ F.ballB hG a8) := by
  intro p hp
  refine continuousWithinAt_pi.2 fun b => ?_
  rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
  have hmaps : MapsTo (fun q : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) =>
      (q.1, F.formOf hG q.2)) (F.W ×ˢ F.ballB hG a8) (F.W ×ˢ {X | ‖X‖ ≤ a8}) := fun q hq =>
    ⟨hq.1, F.norm_formOf_le hG ha0 hq.2⟩
  have hΨ := F.continuousWithinAt_Psi hh hm hj hrM ha8 (hmaps hp)
  have hmap : ContinuousWithinAt (fun q : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) =>
      (q.1, F.formOf hG q.2)) (F.W ×ˢ F.ballB hG a8) p :=
    continuousWithinAt_fst.prodMk ((F.continuous_formOf hG).continuousAt.comp_continuousWithinAt continuousWithinAt_snd)
  have hcomp := ContinuousWithinAt.comp (g := fun q : (↥F.cset → G.carrier) × Form1 N (nn h m k j) =>
      Psi (F.σ q.1) q.2) (f := fun q : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) =>
      (q.1, F.formOf hG q.2)) (x := p) hΨ hmap hmaps
  have hco : Continuous fun V : Config N (nn h m k j) => V b.1.1 b.1.2 :=
    (continuous_apply b.1.2).comp (continuous_apply b.1.1)
  refine (hco.continuousAt.comp_continuousWithinAt hcomp).congr (fun q hq => ?_) ?_
  · exact F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hq.1 hq.2 b
  · exact F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hp.1 hp.2 b

/-- `(W, B̃) ↦ Ψ(W, B̃)` is injective on `𝒲 × {‖B̃‖ ≤ a₈}`. -/
theorem PsiG_injOn : InjOn (fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) =>
    F.PsiG hG p.1 p.2) (F.W ×ˢ F.ballB hG a8) := by
  rintro ⟨w₁, B₁⟩ ⟨hw₁, hB₁⟩ ⟨w₂, B₂⟩ ⟨hw₂, hB₂⟩ he
  obtain ⟨rfl, rfl⟩ := F.Phi_PsiG_inj hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw₁ hw₂ hB₁ hB₂
    (congrArg F.Phi he)
  rfl

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- A field on `𝖻'` with values in `𝔤`, extended by zero to a form. -/
def emb : (↥F.bset → ↥(lieSub hG)) →L[ℝ] Form1 N (nn h m k j) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ν z => if hb : (ν, z) ∈ F.bset then ((X ⟨(ν, z), hb⟩ : ↥(lieSub hG)) : Mat) else 0
      map_add' := fun X Y => funext fun ν => funext fun z => by
        simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun t X => funext fun ν => funext fun z => by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma emb_apply (X : ↥F.bset → ↥(lieSub hG)) (ν : Fin 4) (z : FineL h m k j) :
    F.emb hG X ν z = if hb : (ν, z) ∈ F.bset then ((X ⟨(ν, z), hb⟩ : ↥(lieSub hG)) : Mat) else 0 := rfl

omit hh hm hj hLog hrM hrMG ha8 ha0 in
/-- **The chart of `G^{𝖻'}` at `z` in configurations**: `T_z X` completed is `e^{iX̂}` times `z` completed. -/
lemma toConfig_T (z : ↥F.bset → G.carrier) (X : ↥F.bset → ↥(lieSub hG)) :
    (F.toConfig fun b => (((expChart hG hGc).T z X b : G.carrier) : GLN)) =
      moveC (F.toConfig fun b => ((z b : G.carrier) : GLN)) (F.emb hG X) := by
  funext ν w
  simp only [toConfig, moveC, emb_apply, HaarChartDensity.ExpChart.T]
  split_ifs with hb hf
  · apply Units.ext
    simp only [Subgroup.coe_mul, Units.val_mul, expU_val]
    rw [show (expChart hG hGc).φ = chartG hG from rfl, chartG_val]
  · simp
  · simp

/-- Near a point of `𝓘`, the averages of the fields lie in `G`. -/
lemma eventually_avgM_mem {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) :
    ∀ᶠ V in 𝓝 (F.PsiG hG w B), avgM (F.toConfig fun b => ((V b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h ∈
      G.carrier := by
  have hr0r : r0 h rM ≤ r := by
    have hL := Lr_pos h
    have hLr1 := Lr_ge_one h
    have h1 : r0 h rM ≤ rM / 4 := min_le_right _ _
    have hr : 0 ≤ r := by
      by_contra hn; push_neg at hn
      have : r / (16 * Lr h) < 0 := div_neg_of_neg_of_pos hn (by positivity)
      linarith
    have : r / (16 * Lr h) ≤ r := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hloops : ∀ᶠ V in 𝓝 (F.PsiG hG w B), ∀ (x : Pts h) (Γ Γ' : Ords (offP h x)),
      ‖(((F.toConfig fun b => ((V b : G.carrier) : GLN)).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
        (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < r0 h rM := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun Γ => Filter.eventually_all.2 fun Γ' => ?_
    have hcont : Continuous fun V : ↥F.bset → G.carrier =>
        ‖(((F.toConfig fun b => ((V b : G.carrier) : GLN)).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
          (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ :=
      ((Units.continuous_val.comp ((continuous_hol _).comp F.continuous_toConfig)).sub continuous_const).norm
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
    have := r0_pos (h := h) hrM
    linarith
  filter_upwards [hloops] with V hV
  exact avgM_mem_of_log_radius G hGc hLog _ (F.isGField_toConfig V) _ _ h fun x Γ Γ' => (hV x Γ Γ').le.trans hr0r

/-- The chart expression of `Φ` at `z` near `0`: the identity on `𝖻'^*`, and `X ↦ (1/i)log M` relative to `z` on the
central bonds, that is `X ↦ unitLog(z; X̂)(c)`. -/
def Ehat (z : ↥F.bset → G.carrier) (X : ↥F.bset → ↥(lieSub hG)) : ↥F.bset → ↥(lieSub hG) := fun b =>
  if hb : ∃ c ∈ F.cset, cb h m k j c = b.1 then
    projL hG (unitLog (F.toConfig fun b => ((z b : G.carrier) : GLN)) (F.emb hG X) (cm h m k j hb.choose)
      hb.choose.1 h)
  else X b

/-- **The chart expression of `Φ`** at a point of `𝓘` is `Ehat` near `0`. -/
theorem chart_Phi_eq [CompactSpace G.carrier] {w : ↥F.cset → G.carrier} (hw : w ∈ F.W)
    {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)} (hB : B ∈ F.ballB hG a8) :
    (fun X => (expChart hG hGc).Lg (F.Phi (F.PsiG hG w B)) (F.Phi ((expChart hG hGc).T (F.PsiG hG w B) X))) =ᶠ[𝓝 0]
      F.Ehat hG (F.PsiG hG w B) := by
  have hn := LocalLevels.nn_ge h m k j hj
  have hTc : ContinuousAt ((expChart hG hGc).T (F.PsiG hG w B)) 0 :=
    ((expChart hG hGc).continuous_T (F.PsiG hG w B)).continuousAt
  have hT0 : (expChart hG hGc).T (F.PsiG hG w B) 0 = F.PsiG hG w B := (expChart hG hGc).T_zero _
  have hmem : ∀ c : ↥F.cset, ∀ᶠ X in 𝓝 (0 : ↥F.bset → ↥(lieSub hG)),
      avgM (F.toConfig fun b => (((expChart hG hGc).T (F.PsiG hG w B) X b : G.carrier) : GLN)) (cm h m k j c.1)
        c.1.1 h ∈ G.carrier := fun c => by
    have h1 := F.eventually_avgM_mem hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c
    rw [← hT0] at h1
    exact hTc.eventually h1
  have hsmall : ∀ᶠ X in 𝓝 (0 : ↥F.bset → ↥(lieSub hG)), ∀ b, ‖((X b : ↥(lieSub hG)) : Mat)‖ < Real.log 2 := by
    refine Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun X : ↥F.bset → ↥(lieSub hG) => ‖((X b : ↥(lieSub hG)) : Mat)‖ :=
      continuous_norm.comp (continuous_subtype_val.comp (continuous_apply b))
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]; exact Real.log_pos one_lt_two
  filter_upwards [Filter.eventually_all.2 hmem, hsmall] with X hXm hXs
  funext b
  by_cases hb : ∃ c ∈ F.cset, cb h m k j c = b.1
  · have hc2 : hb.choose ∈ F.cset := hb.choose_spec.1
    have hwc : avgM (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (cm h m k j hb.choose) hb.choose.1 h =
        ((w ⟨hb.choose, hc2⟩ : G.carrier) : GLN) := by
      rw [avgM_congrC hn fun ν z hbx => F.toConfig_PsiG_box hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
        ⟨hb.choose, hc2⟩ hbx, fluct_avg (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)
        (by rw [F.cset_eq]; exact hc2), F.avg w hw ⟨hb.choose, hc2⟩]
    have hPz : F.Phi (F.PsiG hG w B) b = w ⟨hb.choose, hc2⟩ := by
      simp only [Phi, dif_pos hb]
      exact F.avgG_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB _
    have hPT : F.Phi ((expChart hG hGc).T (F.PsiG hG w B) X) b =
        ⟨_, hXm ⟨hb.choose, hc2⟩⟩ := by
      simp only [Phi, dif_pos hb, avgG, dif_pos (hXm ⟨hb.choose, hc2⟩)]
    simp only [HaarChartDensity.ExpChart.Lg, Ehat, dif_pos hb]
    rw [hPz, hPT]
    have hlog : (expChart hG hGc).log = fun V => projL hG (logG V) := rfl
    rw [hlog]
    simp only [logG, unitLog, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [F.toConfig_T hG hGc (F.PsiG hG w B) X, ← hwc]
  · have hPz : F.Phi (F.PsiG hG w B) b = F.PsiG hG w B b := by simp only [Phi, dif_neg hb]
    have hPT : F.Phi ((expChart hG hGc).T (F.PsiG hG w B) X) b = (expChart hG hGc).T (F.PsiG hG w B) X b := by
      simp only [Phi, dif_neg hb]
    simp only [HaarChartDensity.ExpChart.Lg, Ehat, dif_neg hb]
    rw [hPz, hPT]
    show (expChart hG hGc).log ((expChart hG hGc).φ (X b) * F.PsiG hG w B b * (F.PsiG hG w B b)⁻¹) = X b
    rw [mul_inv_cancel_right]
    exact (expChart hG hGc).log_φ _ (hXs b)

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- The derivative of the chart expression of `Φ` at `z`. -/
def Dz (z : ↥F.bset → G.carrier) : (↥F.bset → ↥(lieSub hG)) →L[ℝ] (↥F.bset → ↥(lieSub hG)) :=
  ContinuousLinearMap.pi fun b =>
    if hb : ∃ c ∈ F.cset, cb h m k j c = b.1 then
      (projL hG).comp (((fderiv ℂ (fun B => unitLog (F.toConfig fun b => ((z b : G.carrier) : GLN)) B
        (cm h m k j hb.choose) hb.choose.1 h) 0).restrictScalars ℝ).comp (F.emb hG))
    else ContinuousLinearMap.proj b

/-- **The derivative of the chart expression** at a point of `𝓘`. -/
theorem hasFDerivAt_Ehat {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) : HasFDerivAt (F.Ehat hG (F.PsiG hG w B)) (F.Dz hG (F.PsiG hG w B)) 0 := by
  rw [hasFDerivAt_pi']
  intro b
  by_cases hb : ∃ c ∈ F.cset, cb h m k j c = b.1
  · have e : (ContinuousLinearMap.proj b).comp (F.Dz hG (F.PsiG hG w B)) =
        (projL hG).comp (((fderiv ℂ (fun B' => unitLog (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) B'
          (cm h m k j hb.choose) hb.choose.1 h) 0).restrictScalars ℝ).comp (F.emb hG)) := by
      ext1 X
      simp only [Dz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
        dif_pos hb]
    rw [e]
    have hc2 : hb.choose ∈ F.cset := hb.choose_spec.1
    set V' := F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)
    have hloop : ∀ x Γ Γ', ‖((V'.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) (cm h m k j hb.choose)
        hb.choose.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 := fun x Γ Γ' => by
      have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB ⟨hb.choose, hc2⟩ x Γ Γ'
      have := r0_le_one h rM
      linarith
    have hA := analyticAt_unitLog_move0 hloop
    have hslice : AnalyticAt ℂ (fun X : Form1 N (nn h m k j) => unitLog V' X (cm h m k j hb.choose) hb.choose.1 h)
        0 := by
      have := hA.comp (f := fun X : Form1 N (nn h m k j) => ((0 : Form1 N (nn h m k j)), X))
        (analyticAt_const.prod analyticAt_id)
      simpa only [Function.comp_def, moveC_zero] using this
    have hd := hslice.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have he0 : F.emb hG 0 = 0 := map_zero _
    have hd2 : HasFDerivAt (fun X : Form1 N (nn h m k j) => unitLog V' X (cm h m k j hb.choose) hb.choose.1 h)
        ((fderiv ℂ (fun X : Form1 N (nn h m k j) => unitLog V' X (cm h m k j hb.choose) hb.choose.1 h) 0).restrictScalars
          ℝ) (F.emb hG 0) := by rw [he0]; exact hd
    have h2 := (projL hG).hasFDerivAt.comp (0 : ↥F.bset → ↥(lieSub hG)) (hd2.comp (0 : ↥F.bset → ↥(lieSub hG))
      (F.emb hG).hasFDerivAt)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun X => ?_)
    simp only [Ehat, dif_pos hb, Function.comp_apply]
    rfl
  · have e : (ContinuousLinearMap.proj b).comp (F.Dz hG (F.PsiG hG w B)) = ContinuousLinearMap.proj b := by
      ext1 X
      simp only [Dz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply,
        dif_neg hb]
    rw [e]
    have e2 : (fun X : ↥F.bset → ↥(lieSub hG) => F.Ehat hG (F.PsiG hG w B) X b) = fun X => X b :=
      funext fun X => by simp only [Ehat, dif_neg hb]
    rw [e2]
    exact hasFDerivAt_apply b 0

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- The central block of `D_z` at `c`: `Y ↦ projL(∂_B unitLog(z; 0)(c) δ_{b₀(c)}Y)` on `𝔤`. -/
def Ac (z : ↥F.bset → G.carrier) (c : ↥F.cset) : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG) :=
  ((projL hG : Mat →L[ℝ] ↥(lieSub hG)) : Mat →ₗ[ℝ] ↥(lieSub hG)) ∘ₗ
    (((fderiv ℂ (fun B => unitLog (F.toConfig fun b => ((z b : G.carrier) : GLN)) B (cm h m k j c.1) c.1.1 h)
      0).restrictScalars ℝ : Form1 N (nn h m k j) →L[ℝ] Mat) : Form1 N (nn h m k j) →ₗ[ℝ] Mat) ∘ₗ
    (((deltaB (N := N) (cb h m k j c.1)).restrictScalars ℝ : Mat →L[ℝ] Form1 N (nn h m k j)) :
      Mat →ₗ[ℝ] Form1 N (nn h m k j)) ∘ₗ (lieSub hG).subtype

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma emb_eq_sum (X : ↥F.bset → ↥(lieSub hG)) :
    F.emb hG X = ∑ b : ↥F.bset, deltaB (N := N) b.1 ((X b : ↥(lieSub hG)) : Mat) := by
  funext ν z
  rw [emb_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [deltaB_apply]
  split_ifs with hb
  · rw [Finset.sum_eq_single ⟨(ν, z), hb⟩]
    · simp
    · intro b' _ hb'
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hb' (Subtype.ext (Prod.ext h1.symm h2.symm))
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · symm
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hb (by rw [h1, h2]; exact b'.2)

/-- **The determinant of `D_z`** at a point of `𝓘` is the product of the determinants of its central blocks. -/
theorem det_Dz {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) :
    LinearMap.det ((F.Dz hG (F.PsiG hG w B) : (↥F.bset → ↥(lieSub hG)) →L[ℝ] (↥F.bset → ↥(lieSub hG))) :
      (↥F.bset → ↥(lieSub hG)) →ₗ[ℝ] (↥F.bset → ↥(lieSub hG))) =
      ∏ c : ↥F.cset, LinearMap.det (F.Ac hG (F.PsiG hG w B) c) := by
  classical
  have hn := LocalLevels.nn_ge h m k j hj
  set z := F.PsiG hG w B with hz
  set C : Set ↥F.bset := {b | ∃ c ∈ F.cset, cb h m k j c = b.1} with hC
  set A : ↥F.bset → ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG) := fun b =>
    if hb : ∃ c ∈ F.cset, cb h m k j c = b.1 then F.Ac hG z ⟨hb.choose, hb.choose_spec.1⟩ else LinearMap.id with hA
  -- differentiability of `unitLog(z; ·)(c)` at `0`
  have hdiff : ∀ c : ↥F.cset, DifferentiableAt ℂ (fun B' => unitLog (F.toConfig fun b => ((z b : G.carrier) : GLN))
      B' (cm h m k j c.1) c.1.1 h) 0 := fun c => by
    have hloop : ∀ x Γ Γ', ‖(((F.toConfig fun b => ((z b : G.carrier) : GLN)).hol (lpath (ι := Pts h)
        (P := fun x => Ords (offP h x)) (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) -
          1‖ < 1 := fun x Γ Γ' => by
      have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
      have := r0_le_one h rM
      linarith
    have := (analyticAt_unitLog_move0 hloop).comp (f := fun X : Form1 N (nn h m k j) => ((0 : Form1 N (nn h m k j)), X))
      (analyticAt_const.prod analyticAt_id)
    simpa only [Function.comp_def, moveC_zero] using this.differentiableAt
  have hdet := det_blockTriangular' C ((F.Dz hG z : (↥F.bset → ↥(lieSub hG)) →L[ℝ] (↥F.bset → ↥(lieSub hG))) :
      (↥F.bset → ↥(lieSub hG)) →ₗ[ℝ] (↥F.bset → ↥(lieSub hG))) A
    (fun b hb => by simp only [hA]; rw [dif_neg (show ¬∃ c ∈ F.cset, cb h m k j c = b.1 from hb)])
    (fun X b hb => by
      show (F.Dz hG z X) b = X b
      simp only [Dz, ContinuousLinearMap.pi_apply]
      rw [dif_neg (show ¬∃ c ∈ F.cset, cb h m k j c = b.1 from hb)]; rfl)
    (fun X hX b hb => by
      show (F.Dz hG z X) b = A b (X b)
      simp only [Dz, ContinuousLinearMap.pi_apply, hA]
      rw [dif_pos (show ∃ c ∈ F.cset, cb h m k j c = b.1 from hb),
        dif_pos (show ∃ c ∈ F.cset, cb h m k j c = b.1 from hb)]
      set c : ↥F.cset := ⟨hb.choose, hb.choose_spec.1⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', Ac, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
      congr 1
      rw [emb_eq_sum, map_sum, Finset.sum_eq_single b]
      · have hcb : cb h m k j c.1 = b.1 := hb.choose_spec.2
        rw [hcb]
      · intro b' _ hb'
        by_cases hb'C : b' ∈ C
        · obtain ⟨c', hc', he'⟩ := hb'C
          have hnb : ¬ BondBc (cm h m k j c.1) h c.1.1 b'.1.1 b'.1.2 := by
            intro hbx
            have := central_bond_unique hh hm hj (c := c.1) (c' := c') (by rw [he']; exact hbx)
            exact hb' (Subtype.ext (by rw [← he', this]; exact hb.choose_spec.2))
          exact fderiv_unitLog_deltaB hn hnb (hdiff c) _
        · rw [hX b' hb'C, ZeroMemClass.coe_zero, map_zero, map_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h')
  rw [hdet]
  -- reindex the product over the central bonds
  have hone : ∀ b ∉ Finset.univ.filter (fun b : ↥F.bset => b ∈ C), LinearMap.det (A b) = 1 := fun b hb => by
    have hbC : b ∉ C := fun h' => hb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    simp only [hA]; rw [dif_neg (show ¬∃ c ∈ F.cset, cb h m k j c = b.1 from hbC), LinearMap.det_id]
  rw [← Finset.prod_subset (Finset.filter_subset _ _) fun b _ hb => hone b hb]
  set cbι : ↥F.cset → ↥F.bset := fun c => ⟨cb h m k j c.1, F.cb_mem c⟩ with hcbι
  have hinj : Function.Injective cbι := fun c c' he =>
    Subtype.ext (cb_injective hj (congrArg Subtype.val he))
  have himg : Finset.univ.filter (fun b : ↥F.bset => b ∈ C) = Finset.univ.image cbι := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, he⟩; exact ⟨⟨c, hc⟩, Subtype.ext he⟩
    · rintro ⟨c, -, rfl⟩; exact ⟨c.1, c.2, rfl⟩
  rw [himg, Finset.prod_image fun c _ c' _ he => hinj he]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hbc : ∃ c' ∈ F.cset, cb h m k j c' = (cbι c).1 := ⟨c.1, c.2, rfl⟩
  have hc' : (⟨hbc.choose, hbc.choose_spec.1⟩ : ↥F.cset) = c := Subtype.ext (cb_injective hj hbc.choose_spec.2)
  have hAc : A (cbι c) = F.Ac hG z c := by
    show (if hb : ∃ c' ∈ F.cset, cb h m k j c' = (cbι c).1 then F.Ac hG z ⟨hb.choose, hb.choose_spec.1⟩
      else LinearMap.id) = F.Ac hG z c
    rw [dif_pos hbc, hc']
  rw [hAc]

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- `A_c` as a continuous linear map. -/
def AcL (z : ↥F.bset → G.carrier) (c : ↥F.cset) : ↥(lieSub hG) →L[ℝ] ↥(lieSub hG) :=
  (projL hG).comp (((fderiv ℂ (fun B => unitLog (F.toConfig fun b => ((z b : G.carrier) : GLN)) B (cm h m k j c.1)
    c.1.1 h) 0).restrictScalars ℝ).comp (((deltaB (N := N) (cb h m k j c.1)).restrictScalars ℝ).comp
      (lieSub hG).subtypeL))

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma AcL_coe (z : ↥F.bset → G.carrier) (c : ↥F.cset) :
    ((F.AcL hG z c : ↥(lieSub hG) →L[ℝ] ↥(lieSub hG)) : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) = F.Ac hG z c := rfl

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- `A_c` depends continuously on the field where the loops of `c` lie within `1` of `id`. -/
lemma continuousAt_AcL {z₀ : ↥F.bset → G.carrier} (c : ↥F.cset)
    (hloop : ∀ x Γ Γ', ‖(((F.toConfig fun b => ((z₀ b : G.carrier) : GLN)).hol (lpath (ι := Pts h)
      (P := fun x => Ords (offP h x)) (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖
        < 1) :
    ContinuousAt (fun z => F.AcL hG z c) z₀ := by
  have h1 : ContinuousAt (fun z : ↥F.bset → G.carrier => fderiv ℂ (fun B => unitLog (F.toConfig fun b =>
      ((z b : G.carrier) : GLN)) B (cm h m k j c.1) c.1.1 h) 0) z₀ :=
    ContinuousAt.comp (g := fun V : Config N (nn h m k j) => fderiv ℂ (fun B => unitLog V B (cm h m k j c.1) c.1.1 h) 0)
      (f := fun z : ↥F.bset → G.carrier => F.toConfig fun b => ((z b : G.carrier) : GLN)) (x := z₀)
      (continuousAt_fderiv_unitLog0 hloop) F.continuous_toConfig.continuousAt
  have h2 := ((ContinuousLinearMap.restrictScalarsIsometry ℂ (Form1 N (nn h m k j)) Mat ℝ ℝ).continuous.continuousAt).comp h1
  have h3 := (continuousAt_const (y := projL hG)).clm_comp (h2.clm_comp (continuousAt_const (y :=
    ((deltaB (N := N) (cb h m k j c.1)).restrictScalars ℝ).comp (lieSub hG).subtypeL)))
  exact h3

/-- **The Jacobian of `Φ`**: `∏_c |det A_c|` on `𝓘`, and `0` off `𝓘`. -/
def Jac (a8 : ℝ) (z : ↥F.bset → G.carrier) : ℝ≥0∞ :=
  (F.Img hG a8).indicator (fun z => ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG z c).det|)) z

/-- **`𝓘` is a Borel set** (Luzin–Suslin: the image of a Borel set of a Polish space under a continuous injective
map). -/
theorem measurableSet_Img [CompactSpace G.carrier] : MeasurableSet (F.Img hG a8) := by
  have : TopologicalSpace.MetrizableSpace G.carrier := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  letI := TopologicalSpace.metrizableSpaceMetric G.carrier
  have : CompleteSpace G.carrier := complete_of_compact
  have hPG : PolishSpace G.carrier := inferInstance
  have hPL : PolishSpace ↥(lieSub hG) := by
    have := FiniteDimensional.complete ℝ ↥(lieSub hG)
    infer_instance
  have hP1 : PolishSpace (↥F.cset → G.carrier) := inferInstance
  have hP2 : PolishSpace (↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) := inferInstance
  have : PolishSpace ((↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG))) := inferInstance
  exact (F.W_meas.prod (F.isClosed_ballB hG).measurableSet).image_of_continuousOn_injOn
    (F.continuousOn_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0)
    (F.PsiG_injOn hG hh hm hj hGc hLog hrM hrMG ha8 ha0)

theorem measurable_Jac [CompactSpace G.carrier] : Measurable (F.Jac hG a8) := by
  classical
  have hcont : ContinuousOn (fun z => ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG z c).det|)) (F.Img hG a8) := by
    rintro _ ⟨⟨w, B⟩, ⟨hw, hB⟩, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ENNReal.continuous_ofReal.continuousAt.comp ?_
    refine tendsto_finsetProd _ fun c _ => ?_
    have hloop : ∀ x Γ Γ', ‖(((F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)).hol (lpath (ι := Pts h)
        (P := fun x => Ords (offP h x)) (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) -
          1‖ < 1 := fun x Γ Γ' => by
      have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
      have := r0_le_one h rM
      linarith
    exact (continuous_abs.continuousAt.comp (ContinuousLinearMap.continuous_det.continuousAt.comp
      (F.continuousAt_AcL hG c hloop)))
  have e : F.Jac hG a8 = (F.Img hG a8).piecewise (fun z => ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG z c).det|))
      (fun _ => 0) := by
    funext z; simp only [Jac, Set.indicator, Set.piecewise]
  rw [e]
  exact hcont.measurable_piecewise continuousOn_const
    (F.measurableSet_Img hG hh hm hj hGc hLog hrM hrMG ha8 ha0)

/-- **The change of variables by `Φ`** on `𝓘`: `∫⁻_{Φ(𝓘)} g dV = ∫⁻_𝓘 J g∘Φ dV`, with the Jacobian
`J = ∏_c |det A_c|` of `Φ` in the exponential charts. -/
theorem lintegral_image_Phi [CompactSpace G.carrier] (g : (↥F.bset → G.carrier) → ℝ≥0∞) (hg : Measurable g) :
    MeasurableSet (F.Phi '' F.Img hG a8) ∧
      ∫⁻ Y in F.Phi '' F.Img hG a8, g Y ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
        ∫⁻ z in F.Img hG a8, F.Jac hG a8 z * g (F.Phi z) ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  refine (expChart hG hGc).lintegral_image_chart F.Phi (WilsonLoop.haar G)
    (F.measurableSet_Img hG hh hm hj hGc hLog hrM hrMG ha8 ha0) ?_ (F.Phi_injOn hG hh hm hj hGc hLog hrM hrMG ha8 ha0)
    (fun z => F.Dz hG z) ?_ (F.Jac hG a8) (F.measurable_Jac hG hh hm hj hGc hLog hrM hrMG ha8 ha0) ?_ g hg
  · rintro _ ⟨⟨w, B⟩, ⟨hw, hB⟩, rfl⟩
    exact F.continuousAt_Phi hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
  · rintro _ ⟨⟨w, B⟩, ⟨hw, hB⟩, rfl⟩
    exact (F.hasFDerivAt_Ehat hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB).congr_of_eventuallyEq
      (F.chart_Phi_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB)
  · rintro _ ⟨⟨w, B⟩, ⟨hw, hB⟩, rfl⟩
    have hmem : F.PsiG hG w B ∈ F.Img hG a8 := ⟨(w, B), ⟨hw, hB⟩, rfl⟩
    simp only [Jac, Set.indicator_of_mem hmem]
    congr 1
    have hd := F.det_Dz hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
    show ∏ c : ↥F.cset, |LinearMap.det ((F.AcL hG (F.PsiG hG w B) c : ↥(lieSub hG) →L[ℝ] ↥(lieSub hG)) :
      ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG))| = |LinearMap.det ((F.Dz hG (F.PsiG hG w B) :
        (↥F.bset → ↥(lieSub hG)) →L[ℝ] (↥F.bset → ↥(lieSub hG))) : (↥F.bset → ↥(lieSub hG)) →ₗ[ℝ] (↥F.bset → ↥(lieSub hG)))|
    rw [hd, Finset.abs_prod]
    rfl

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- The field on `𝖻'` with the values `w(c)` at the central bonds `b₀(c)` and `v` on `𝖻'^*`. -/
def Ycomb (w : ↥F.cset → G.carrier) (v : ↥(bStarOf F.cset F.bset) → G.carrier) : ↥F.bset → G.carrier := fun b =>
  if hb : ∃ c ∈ F.cset, cb h m k j c = b.1 then w ⟨hb.choose, hb.choose_spec.1⟩
  else v ⟨b.1, Finset.mem_filter.2 ⟨b.2, fun h' => hb (by
    obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h'; exact ⟨c, hc, he⟩)⟩⟩

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma measurable_Ycomb : Measurable fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → G.carrier) =>
    F.Ycomb p.1 p.2 := by
  refine measurable_pi_iff.2 fun b => ?_
  simp only [Ycomb]
  split_ifs with hb
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

omit hh hm hGc hLog hrM hrMG ha8 ha0 in
/-- **The product of the Haar measures splits** into the central bonds (labelled by `𝖼'`) and `𝖻'^*`. -/
theorem map_Ycomb (μ : Measure G.carrier) [IsProbabilityMeasure μ] :
    ((Measure.pi fun _ : ↥F.cset => μ).prod (Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => μ)).map
      (fun p => F.Ycomb p.1 p.2) = Measure.pi fun _ : ↥F.bset => μ := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply F.measurable_Ycomb (MeasurableSet.univ_pi hs)]
  set P : ↥F.bset → Prop := fun b => ∃ c ∈ F.cset, cb h m k j c = b.1 with hP
  have hpre : (fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → G.carrier) => F.Ycomb p.1 p.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi fun c : ↥F.cset => s ⟨cb h m k j c.1, F.cb_mem c⟩) ×ˢ
        (Set.univ.pi fun b : ↥(bStarOf F.cset F.bset) => s ⟨b.1, (Finset.mem_filter.1 b.2).1⟩) := by
    ext ⟨w, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro hY
      refine ⟨fun c => ?_, fun b => ?_⟩
      · have := hY ⟨cb h m k j c.1, F.cb_mem c⟩
        have hb : ∃ c' ∈ F.cset, cb h m k j c' = cb h m k j c.1 := ⟨c.1, c.2, rfl⟩
        simp only [Ycomb, dif_pos hb] at this
        have hc' : (⟨hb.choose, hb.choose_spec.1⟩ : ↥F.cset) = c := Subtype.ext (cb_injective hj hb.choose_spec.2)
        rwa [hc'] at this
      · have := hY ⟨b.1, (Finset.mem_filter.1 b.2).1⟩
        have hb : ¬∃ c ∈ F.cset, cb h m k j c = b.1 := fun ⟨c, hc, he⟩ =>
          (Finset.mem_filter.1 b.2).2 (Finset.mem_image.2 ⟨c, hc, he⟩)
        simp only [Ycomb, dif_neg hb] at this
        exact this
    · rintro ⟨hw, hv⟩ b
      simp only [Ycomb]
      split_ifs with hb
      · have := hw ⟨hb.choose, hb.choose_spec.1⟩
        have he : (⟨cb h m k j hb.choose, F.cb_mem ⟨hb.choose, hb.choose_spec.1⟩⟩ : ↥F.bset) = b :=
          Subtype.ext hb.choose_spec.2
        rwa [he] at this
      · exact hv ⟨b.1, Finset.mem_filter.2 ⟨b.2, fun h' => hb (by
          obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h'; exact ⟨c, hc, he⟩)⟩⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun b => μ (s b))]
  congr 1
  · refine Fintype.prod_equiv
      { toFun := fun c => ⟨⟨cb h m k j c.1, F.cb_mem c⟩, ⟨c.1, c.2, rfl⟩⟩
        invFun := fun b => ⟨b.2.choose, b.2.choose_spec.1⟩
        left_inv := fun c => Subtype.ext (cb_injective hj (Exists.choose_spec (⟨c.1, c.2, rfl⟩ :
          ∃ c' ∈ F.cset, cb h m k j c' = cb h m k j c.1)).2)
        right_inv := fun b => Subtype.ext (Subtype.ext b.2.choose_spec.2) } _ _ fun c => rfl
  · refine Fintype.prod_equiv
      { toFun := fun b => ⟨⟨b.1, (Finset.mem_filter.1 b.2).1⟩, fun ⟨c, hc, he⟩ =>
          (Finset.mem_filter.1 b.2).2 (Finset.mem_image.2 ⟨c, hc, he⟩)⟩
        invFun := fun b => ⟨b.1.1, Finset.mem_filter.2 ⟨b.1.2, fun h' => b.2 (by
          obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h'; exact ⟨c, hc, he⟩)⟩⟩
        left_inv := fun b => rfl
        right_inv := fun b => rfl } _ _ fun b => rfl

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- `V^ref_W` on `𝖻'^*`, with values in `G` (where they lie in `G`). -/
def aW (w : ↥F.cset → G.carrier) (b : ↥(bStarOf F.cset F.bset)) : G.carrier :=
  if hmem : (F.σ w).Vref b.1.1 b.1.2 ∈ G.carrier then ⟨_, hmem⟩ else 1

/-- **`Φ(Ψ(W, B̃)) = (W; e^{iB̃}V^ref_W)`.** -/
lemma Phi_PsiG_eq {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) :
    F.Phi (F.PsiG hG w B) = F.Ycomb w ((expChart hG hGc).T (F.aW w) B) := by
  funext b
  by_cases hb : ∃ c ∈ F.cset, cb h m k j c = b.1
  · have hc2 : hb.choose ∈ F.cset := hb.choose_spec.1
    simp only [Phi, Ycomb, dif_pos hb]
    exact F.avgG_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB _
  · simp only [Phi, Ycomb, dif_neg hb]
    set bs : ↥(bStarOf F.cset F.bset) := ⟨b.1, Finset.mem_filter.2 ⟨b.2, fun h' => hb (by
      obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h'; exact ⟨c, hc, he⟩)⟩⟩
    apply Subtype.ext
    apply Units.ext
    have h1 := F.PsiG_star hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB bs
    have hmem : (F.σ w).Vref bs.1.1 bs.1.2 ∈ G.carrier := F.real w hw bs.1 (Or.inl (by
      rw [F.bset_eq]; exact (Finset.mem_filter.1 bs.2).1))
    simp only [HaarChartDensity.ExpChart.T, aW, dif_pos hmem, Subgroup.coe_mul]
    rw [show (expChart hG hGc).φ = chartG hG from rfl]
    simp only [Units.val_mul, chartG_val]
    have h2 := congrArg Units.val h1
    simp only [Units.val_mul, expU_val] at h2
    exact h2

omit hh hm hGc hLog hrM hrMG ha8 ha0 in
lemma Ycomb_inj {w w' : ↥F.cset → G.carrier} {v v' : ↥(bStarOf F.cset F.bset) → G.carrier}
    (he : F.Ycomb w v = F.Ycomb w' v') : w = w' ∧ v = v' := by
  refine ⟨funext fun c => ?_, funext fun b => ?_⟩
  · have := congrFun he ⟨cb h m k j c.1, F.cb_mem c⟩
    have hb : ∃ c' ∈ F.cset, cb h m k j c' = cb h m k j c.1 := ⟨c.1, c.2, rfl⟩
    have hc' : (⟨hb.choose, hb.choose_spec.1⟩ : ↥F.cset) = c := Subtype.ext (cb_injective hj hb.choose_spec.2)
    simp only [Ycomb, dif_pos hb, hc'] at this
    exact this
  · have := congrFun he ⟨b.1, (Finset.mem_filter.1 b.2).1⟩
    have hb : ¬∃ c ∈ F.cset, cb h m k j c = b.1 := fun ⟨c, hc, he⟩ =>
      (Finset.mem_filter.1 b.2).2 (Finset.mem_image.2 ⟨c, hc, he⟩)
    simp only [Ycomb, dif_neg hb] at this
    exact this

/-- **The points of `Φ(𝓘)`**: `(W; v)` with `W ∈ 𝒲` and `v = e^{iB̃}V^ref_W` for some `B̃` with `‖B̃‖ ≤ a₈`. -/
lemma Ycomb_mem_iff {w : ↥F.cset → G.carrier} {v : ↥(bStarOf F.cset F.bset) → G.carrier} :
    F.Ycomb w v ∈ F.Phi '' F.Img hG a8 ↔
      w ∈ F.W ∧ ∃ B ∈ F.ballB hG a8, v = (expChart hG hGc).T (F.aW w) B := by
  constructor
  · rintro ⟨_, ⟨⟨w', B'⟩, ⟨hw', hB'⟩, rfl⟩, he⟩
    rw [F.Phi_PsiG_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw' hB'] at he
    obtain ⟨rfl, rfl⟩ := F.Ycomb_inj hj he
    exact ⟨hw', B', hB', rfl⟩
  · rintro ⟨hw, B, hB, rfl⟩
    exact ⟨F.PsiG hG w B, ⟨(w, B), ⟨hw, hB⟩, rfl⟩, F.Phi_PsiG_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB⟩

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
lemma isProbabilityMeasure_haar [CompactSpace G.carrier] : IsProbabilityMeasure (WilsonLoop.haar G) := by
  refine ⟨?_⟩
  unfold WilsonLoop.haar
  have := Measure.haarMeasure_self (G := G.carrier) (K₀ := ⊤)
  simpa using this

/-- **The integral over `Φ(𝓘)`** in the coordinates `(W, B̃)`: `W` over `𝒲`, and on `𝖻'^*` the chart
`v = e^{iB̃}V^ref_W`, in which the Haar measure is `∏ σ(B̃(b)) dB̃`. -/
theorem lintegral_PhiImg [CompactSpace G.carrier] (g : (↥F.bset → G.carrier) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ Y in F.Phi '' F.Img hG a8, g Y ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
      ∫⁻ w in F.W, ∫⁻ B in F.ballB hG a8,
        (∏ b, (expChart hG hGc).dens (WilsonLoop.haar G) (volG hG) (B b)) * g (F.Phi (F.PsiG hG w B))
          ∂(Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG) ∂(Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G) := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  haveI : IsProbabilityMeasure (WilsonLoop.haar G) := isProbabilityMeasure_haar (G := G)
  set S := F.Phi '' F.Img hG a8 with hS
  have hSm : MeasurableSet S := (F.lintegral_image_Phi hG hh hm hj hGc hLog hrM hrMG ha8 ha0 g hg).1
  have hgS : Measurable (S.indicator g) := hg.indicator hSm
  have hm2 : Measurable fun p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → G.carrier) =>
      S.indicator g (F.Ycomb p.1 p.2) := hgS.comp F.measurable_Ycomb
  rw [← lintegral_indicator hSm, ← F.map_Ycomb hj (WilsonLoop.haar G), lintegral_map hgS F.measurable_Ycomb,
    lintegral_prod _ hm2.aemeasurable, ← lintegral_indicator F.W_meas]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ F.W
  · rw [Set.indicator_of_mem hw]
    -- the chart `v = T_{aW}(B)` on `𝖻'^*`
    have hBι : F.ballB hG a8 ⊆ (expChart hG hGc).Bι := fun B hB b _ => by
      rw [mem_ball_zero_iff]
      exact (hB b).trans_lt (a8_lt_log2 hrM ha8 ha0)
    have hf : Measurable fun v : ↥(bStarOf F.cset F.bset) → G.carrier => S.indicator g (F.Ycomb w v) :=
      hgS.comp (F.measurable_Ycomb.comp (measurable_const.prodMk measurable_id))
    have hsupp : ∀ v, v ∉ Set.univ.pi (fun b => (fun X => (expChart hG hGc).φ X * F.aW w b) '' ball 0
        (expChart hG hGc).R) → S.indicator g (F.Ycomb w v) = 0 := fun v hv => by
      rw [Set.indicator_of_notMem]
      intro hmem
      obtain ⟨-, B, hB, rfl⟩ := (F.Ycomb_mem_iff hG hh hm hj hGc hLog hrM hrMG ha8 ha0).1 hmem
      exact hv ((expChart hG hGc).T_mem_Uι (hBι hB))
    have h1 : ∫⁻ v, S.indicator g (F.Ycomb w v) ∂(Measure.pi fun _ => WilsonLoop.haar G) =
        ∫⁻ v in Set.univ.pi (fun b => (fun X => (expChart hG hGc).φ X * F.aW w b) '' ball 0 (expChart hG hGc).R),
          S.indicator g (F.Ycomb w v) ∂(Measure.pi fun _ => WilsonLoop.haar G) :=
      (setLIntegral_eq_of_support_subset fun v hv => by
        by_contra hn; exact hv (hsupp v hn)).symm
    rw [h1, (expChart hG hGc).lintegral_chartPi (WilsonLoop.haar G) (volG hG) (F.aW w) _ hf]
    rw [← inter_eq_left.2 hBι, ← setLIntegral_indicator (F.isClosed_ballB hG).measurableSet]
    refine setLIntegral_congr_fun ((expChart hG hGc).measurableSet_Bι) fun X hX => ?_
    by_cases hXb : X ∈ F.ballB hG a8
    · rw [Set.indicator_of_mem hXb, Set.indicator_of_mem]
      · show _ * g (F.Ycomb w ((expChart hG hGc).T (F.aW w) X)) = _
        rw [← F.Phi_PsiG_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hXb]
      · exact (F.Ycomb_mem_iff hG hh hm hj hGc hLog hrM hrMG ha8 ha0).2 ⟨hw, X, hXb, rfl⟩
    · rw [Set.indicator_of_notMem hXb, Set.indicator_of_notMem, mul_zero]
      intro hmem
      obtain ⟨-, B, hB, he⟩ := (F.Ycomb_mem_iff hG hh hm hj hGc hLog hrM hrMG ha8 ha0).1 hmem
      exact hXb (by rw [(expChart hG hGc).T_injOn _ hX (hBι hB) he]; exact hB)
  · rw [Set.indicator_of_notMem hw]
    have e : (fun v : ↥(bStarOf F.cset F.bset) → G.carrier => S.indicator g (F.Ycomb w v)) = fun _ => 0 :=
      funext fun v => Set.indicator_of_notMem (fun hmem =>
        hw ((F.Ycomb_mem_iff hG hh hm hj hGc hLog hrM hrMG ha8 ha0).1 hmem).1) _
    simp only [e, lintegral_zero]

/-! ### (J6) The central blocks through the group law -/

/-- **`unitLog` at `Ψ(W, B̃)` along the central bond, read at `V^ref`**: since `e^{iY}e^{iB'(b₀)} = e^{iψ(Y, B'(b₀))}`
and `M(Ψ(W, B̃))(c) = M(V^ref_W)(c)`. -/
lemma unitLog_PsiG_delta {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) {Y : Mat}
    (hY : ‖Y‖ + ‖Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2‖ < Real.log 2) :
    unitLog (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (deltaB (cb h m k j c.1) Y) (cm h m k j c.1)
      c.1.1 h =
    unitLog (F.σ w).Vref (Bprime (F.σ w) (F.formOf hG B) + deltaB (cb h m k j c.1)
      (psi Y (Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2) -
        Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2)) (cm h m k j c.1) c.1.1 h := by
  have hn := LocalLevels.nn_ge h m k j hj
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  set B' := Bprime (F.σ w) (F.formOf hG B) with hB'
  set b₀ := cb h m k j c.1 with hb₀
  have hbox := fun ν z (hbx : BondBc (cm h m k j c.1) h c.1.1 ν z) =>
    F.toConfig_PsiG_box hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c hbx
  have h1 : avgM (moveC (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (deltaB b₀ Y)) (cm h m k j c.1)
      c.1.1 h = avgM (moveC (F.σ w).Vref (B' + deltaB b₀ (psi Y (B' b₀.1 b₀.2) - B' b₀.1 b₀.2))) (cm h m k j c.1) c.1.1 h := by
    refine avgM_congrC hn fun ν z hbx => ?_
    simp only [moveC, hbox ν z hbx, Psi, Pi.add_apply, deltaB_apply]
    split_ifs with he
    · obtain ⟨rfl, rfl⟩ := he
      apply Units.ext
      simp only [Units.val_mul, expU_val, add_sub_cancel]
      rw [← mul_assoc, ← exp_I_psi hY]
    · simp
      rfl
  have h2 : avgM (F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) (cm h m k j c.1) c.1.1 h =
      avgM (F.σ w).Vref (cm h m k j c.1) c.1.1 h := by
    rw [avgM_congrC hn hbox, fluct_avg (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB) hc]
  simp only [unitLog, h1, h2]

/-- **The central block of `Φ` through the group law**: `A_c = projL ∘ ∂_B unitLog(V^ref; B') ∘ δ_{b₀} ∘ D(-B'(b₀), 0)`,
by the uniqueness of the derivative of `Y ↦ unitLog(Ψ(W, B̃); δ_{b₀}Y)(c)`. -/
theorem AcL_eq [CompactSpace G.carrier] {w : ↥F.cset → G.carrier} (hw : w ∈ F.W)
    {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)} (hB : B ∈ F.ballB hG a8) (c : ↥F.cset)
    (hW' : Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2 ∈ G.lie) :
    F.AcL hG (F.PsiG hG w B) c = (projL hG).comp (((fderiv ℂ (fun X => unitLog (F.σ w).Vref X (cm h m k j c.1)
      c.1.1 h) (Bprime (F.σ w) (F.formOf hG B))).restrictScalars ℝ).comp (((deltaB (N := N)
        (cb h m k j c.1)).restrictScalars ℝ).comp ((lieSub hG).subtypeL.comp ((expChart hG hGc).D
          (-⟨_, hW'⟩) 0)))) := by
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  have H := coordBondHyp (F.σ w) hh hm hj hc
  set B' := Bprime (F.σ w) (F.formOf hG B) with hB'
  set b₀ := cb h m k j c.1 with hb₀
  set W' : ↥(lieSub hG) := ⟨_, hW'⟩ with hW'def
  have hBn := (norm_Bprime_le (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)).2
  have ha7 : a7 h rM < Real.log 2 := by
    have := a8_lt_log2 hrM ha8 ha0
    have hL := Lr_ge_one h
    have hr1 := r0_le_one h rM
    have hr0 := r0_pos (h := h) hrM
    have h7 : a7 h rM ≤ 1 / 192 := by
      unfold a7
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_one₀ hr0.le hr1 (n := 2), one_le_pow₀ hL (n := 6)]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      norm_num at this ⊢; linarith
    linarith
  have hW'n : ‖(W' : Mat)‖ < Real.log 2 :=
    lt_of_le_of_lt ((norm_le_pi_norm (B' b₀.1) b₀.2).trans ((norm_le_pi_norm B' b₀.1).trans hBn)) ha7
  have hB'n : normC (cm h m k j c.1) h c.1.1 B' < r0 h rM :=
    lt_of_le_of_lt ((normC_le_norm _ _ _).trans hBn) (lt_of_le_of_lt (a7_le_r0 H hrM) (by
      have := r0_pos (h := h) hrM; linarith))
  -- the derivative at `Ψ(W, B̃)`
  set V' := F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN) with hV'
  have hloop : ∀ x Γ Γ', ‖((V'.hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) (cm h m k j c.1)
      c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ < 1 := fun x Γ Γ' => by
    have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
    have := r0_le_one h rM
    linarith
  have hd1 : DifferentiableAt ℂ (fun X => unitLog V' X (cm h m k j c.1) c.1.1 h) 0 := by
    have := (analyticAt_unitLog_move0 hloop).comp (f := fun X : Form1 N (nn h m k j) => ((0 : Form1 N (nn h m k j)), X))
      (analyticAt_const.prod analyticAt_id)
    simpa only [Function.comp_def, moveC_zero] using this.differentiableAt
  set ι₀ : ↥(lieSub hG) →L[ℝ] Form1 N (nn h m k j) :=
    ((deltaB (N := N) b₀).restrictScalars ℝ).comp (lieSub hG).subtypeL with hι₀
  have h1 : HasFDerivAt (fun Y : ↥(lieSub hG) => projL hG (unitLog V' (ι₀ Y) (cm h m k j c.1) c.1.1 h))
      (F.AcL hG (F.PsiG hG w B) c) 0 := by
    have hd := hd1.hasFDerivAt.restrictScalars ℝ
    have hd' : HasFDerivAt (fun X => unitLog V' X (cm h m k j c.1) c.1.1 h)
        ((fderiv ℂ (fun X => unitLog V' X (cm h m k j c.1) c.1.1 h) 0).restrictScalars ℝ) (ι₀ 0) := by
      rw [map_zero]; exact hd
    exact (projL hG).hasFDerivAt.comp (0 : ↥(lieSub hG)) (hd'.comp (0 : ↥(lieSub hG)) ι₀.hasFDerivAt)
  -- the derivative through the group law at `V^ref`
  have hO := ((expChart hG hGc).Ψ_zero_left (Z := W') hW'n)
  have hΨ : HasFDerivAt (fun Y => (expChart hG hGc).Ψ Y W') ((expChart hG hGc).D (-W') 0) 0 := by
    have := (expChart hG hGc).hasFDerivAt_left hO.1
    rwa [neg_zero] at this
  set ζ : ↥(lieSub hG) → Form1 N (nn h m k j) := fun Y =>
    B' + deltaB b₀ ((((expChart hG hGc).Ψ Y W' : ↥(lieSub hG)) : Mat) - B' b₀.1 b₀.2) with hζ
  have hζd : HasFDerivAt ζ (((deltaB (N := N) b₀).restrictScalars ℝ).comp ((lieSub hG).subtypeL.comp
      ((expChart hG hGc).D (-W') 0))) 0 := by
    have h3 := (((lieSub hG).subtypeL.hasFDerivAt.comp (0 : ↥(lieSub hG)) hΨ).sub_const (B' b₀.1 b₀.2))
    have h4 := ((deltaB (N := N) b₀).restrictScalars ℝ).hasFDerivAt.comp (0 : ↥(lieSub hG)) h3
    exact h4.const_add B'
  have hζ0 : ζ 0 = B' := by
    show B' + deltaB b₀ ((((expChart hG hGc).Ψ 0 W' : ↥(lieSub hG)) : Mat) - B' b₀.1 b₀.2) = B'
    rw [hO.2]
    show B' + deltaB b₀ (B' b₀.1 b₀.2 - B' b₀.1 b₀.2) = B'
    rw [sub_self, map_zero, add_zero]
  have hU : HasFDerivAt (fun X => unitLog (F.σ w).Vref X (cm h m k j c.1) c.1.1 h)
      ((fderiv ℂ (fun X => unitLog (F.σ w).Vref X (cm h m k j c.1) c.1.1 h) B').restrictScalars ℝ) (ζ 0) := by
    rw [hζ0]
    exact ((unitLog_analyticOn H hrM B' hB'n).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have h2 := (projL hG).hasFDerivAt.comp (0 : ↥(lieSub hG)) (hU.comp (0 : ↥(lieSub hG)) hζd)
  -- the two functions agree near `0`
  have heq : (fun Y : ↥(lieSub hG) => projL hG (unitLog V' (ι₀ Y) (cm h m k j c.1) c.1.1 h)) =ᶠ[𝓝 0]
      (projL hG ∘ (fun X => unitLog (F.σ w).Vref X (cm h m k j c.1) c.1.1 h) ∘ ζ) := by
    have hsm : ∀ᶠ Y : ↥(lieSub hG) in 𝓝 0, ‖(Y : Mat)‖ + ‖(W' : Mat)‖ < Real.log 2 := by
      have hc' : Continuous fun Y : ↥(lieSub hG) => ‖(Y : Mat)‖ + ‖(W' : Mat)‖ :=
        (continuous_norm.comp continuous_subtype_val).add continuous_const
      refine hc'.continuousAt.eventually (gt_mem_nhds ?_)
      simp only [ZeroMemClass.coe_zero, norm_zero, zero_add]; exact hW'n
    filter_upwards [hsm] with Y hY
    simp only [Function.comp_apply, hζ, hι₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Submodule.subtypeL_apply]
    have hpsi : (((expChart hG hGc).Ψ Y W' : ↥(lieSub hG)) : Mat) = psi (Y : Mat) (B' b₀.1 b₀.2) := by
      show ((projL hG (logG (chartG hG Y * chartG hG W')) : ↥(lieSub hG)) : Mat) = _
      rw [log_chart_mul hG Y W', psiL_val hG hGc hY]
    rw [hpsi, F.unitLog_PsiG_delta hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c hY]
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- **`|det A_c| σ(B'(b₀(c))) det(I - q⁻¹K_c) = σ₀|det Lq_c|`** (`eq:central-change`): `A_c = (Lq_c + P_c)D(-B'(b₀), 0)`
on `𝔤`, `det(Lq_c + P_c)det(I - q⁻¹K_c) = det Lq_c` (`central_det`), and `σ(W)|det D(-W, 0)| = σ₀`. -/
theorem det_Ac_relation [CompactSpace G.carrier] {w : ↥F.cset → G.carrier} (hw : w ∈ F.W)
    {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)} (hB : B ∈ F.ballB hG a8) (c : ↥F.cset) :
    ∃ (hW' : Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2 ∈ G.lie)
      (hLq : ∀ Z ∈ G.lie, Lq (F.σ w) c.1 Z ∈ G.lie)
      (hK : ∀ Z ∈ G.lie, Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1 Z ∈ G.lie)
      (hqi : ∀ Z ∈ G.lie, (F.σ w).qinv c.1 Z ∈ G.lie),
      0 < LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) hqi ∘ₗ
        restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) hK) ∧
      LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq) ≠ 0 ∧
      0 < haarDensity hG hGc ⟨_, hW'⟩ ∧
      |LinearMap.det (F.Ac hG (F.PsiG hG w B) c)| * haarDensity hG hGc ⟨_, hW'⟩ *
        LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) hqi ∘ₗ
          restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) hK) =
        |LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq)| * haarDensity hG hGc 0 := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  have hreal := F.real w hw
  have hCg := Cmap_mem_lie (F.σ w) hh hm hj hG hGc hreal hLog hrM hrMG (F.formOf_mem_lie hG B)
  have hCn := (norm_Bprime_le (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)).1
  obtain ⟨hLq, hP, hK, hqi, hpos, hne, hprod⟩ := central_det (F.σ w) hh hm hj hG hGc hreal hLog hrM hrMG hc hCg hCn
  have hW' := Bprime_mem_lie (F.σ w) hh hm hj hG hGc hreal hLog hrM hrMG ha8 (F.formOf_mem_lie hG B)
    (F.norm_formOf_le hG ha0 hB) (cb h m k j c.1).1 (cb h m k j c.1).2
  set B' := Bprime (F.σ w) (F.formOf hG B) with hB'
  set W' : ↥(lieSub hG) := ⟨_, hW'⟩ with hW'def
  have hBn := (norm_Bprime_le (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)).2
  have hW'n : ‖W'‖ < Real.log 2 := by
    have h1 : ‖W'‖ ≤ a7 h rM :=
      (norm_le_pi_norm (B' (cb h m k j c.1).1) (cb h m k j c.1).2).trans ((norm_le_pi_norm B' _).trans hBn)
    have hL := Lr_ge_one h
    have hr1 := r0_le_one h rM
    have hr0 := r0_pos (h := h) hrM
    have h7 : a7 h rM ≤ 1 / 192 := by
      unfold a7
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_one₀ hr0.le hr1 (n := 2), one_le_pow₀ hL (n := 6)]
    have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      norm_num at this ⊢; linarith
    linarith
  have hB'n : normC (cm h m k j c.1) h c.1.1 B' < r0 h rM :=
    lt_of_le_of_lt ((normC_le_norm _ _ _).trans hBn) (lt_of_le_of_lt (a7_le_r0 (coordBondHyp (F.σ w) hh hm hj hc) hrM)
      (by have := r0_pos (h := h) hrM; linarith))
  -- `A_c = (Lq_c + P_c) D(-W', 0)` on `𝔤`
  have hAc := F.AcL_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c hW'
  have hLP : ((projL hG).comp (((fderiv ℂ (fun X => unitLog (F.σ w).Vref X (cm h m k j c.1) c.1.1 h) B').restrictScalars
      ℝ).comp (((deltaB (N := N) (cb h m k j c.1)).restrictScalars ℝ).comp (lieSub hG).subtypeL)) :
        ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) = restrictLie hG (Lq (F.σ w) c.1) hLq + restrictLie hG (Pc (F.σ w) B' c.1) hP := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Submodule.subtypeL_apply, LinearMap.add_apply, Submodule.coe_add, restrictLie_apply]
    rw [fderiv_unitLog_central (F.σ w) hh hm hj hrM hc hB'n]
    exact projL_val hG (hG.add_mem _ (hLq _ Y.2) _ (hP _ Y.2))
  have hdet : LinearMap.det (F.Ac hG (F.PsiG hG w B) c) =
      LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq + restrictLie hG (Pc (F.σ w) B' c.1) hP) *
        LinearMap.det ((expChart hG hGc).D (-W') 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG)) := by
    rw [← F.AcL_coe hG, hAc, ← hLP, ← LinearMap.det_comp]
    rfl
  have hσ := (expChart hG hGc).density_mul_det_neg (WilsonLoop.haar G) (volG hG) hW'n
  have hσ0 := (expChart hG hGc).density_zero_pos (WilsonLoop.haar G) (volG hG)
  have hσpos : 0 < haarDensity hG hGc W' := by
    rcases (expChart hG hGc).density_nonneg (WilsonLoop.haar G) (volG hG) W' |>.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have : (expChart hG hGc).density (WilsonLoop.haar G) (volG hG) W' * |((expChart hG hGc).D (-W') 0).det| = 0 := by
        rw [← h', zero_mul]
      rw [hσ] at this; linarith
  refine ⟨hW', hLq, hK, hqi, hpos, hne, hσpos, ?_⟩
  rw [hdet, abs_mul]
  have e1 : |LinearMap.det ((expChart hG hGc).D (-W') 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG))| *
      haarDensity hG hGc W' = haarDensity hG hGc 0 := by
    rw [mul_comm]; exact hσ
  calc |LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq + restrictLie hG (Pc (F.σ w) B' c.1) hP)| *
        |LinearMap.det ((expChart hG hGc).D (-W') 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG))| * haarDensity hG hGc W' *
        LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) hqi ∘ₗ
          restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) hK)
      = |LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq + restrictLie hG (Pc (F.σ w) B' c.1) hP) *
          LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) hqi ∘ₗ
            restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) hK)| *
          (|LinearMap.det ((expChart hG hGc).D (-W') 0 : ↥(lieSub hG) →ₗ[ℝ] ↥(lieSub hG))| * haarDensity hG hGc W') := by
        rw [abs_mul, abs_of_pos hpos]; ring
    _ = _ := by
        have hprod' : LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq + restrictLie hG (Pc (F.σ w) B' c.1) hP) *
            LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) hqi ∘ₗ
              restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) hK) =
            LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) hLq) := hprod
        rw [hprod', e1]

/-! ### The Jacobian of `eq:jacobian` -/

omit hh hm hj hGc hLog hrM hrMG ha8 ha0 in
/-- **`eq:jacobian`**: `𝒥(W, B̃) = ∏_c 1/(σ₀|det Lq_c|) ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h ∂D̃/∂B(C B̃))`, the
determinants being those of the real linear maps of `𝔤` and of the functions on `𝖻'` with values in `𝔤`. -/
def Jcore (hGc : IsClosed G.mats) [CompactSpace G.carrier] (w : ↥F.cset → G.carrier)
    (B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)) : ℝ :=
  (∏ c : ↥F.cset, (haarDensity hG hGc 0 * |LinearMap.det (((projL hG : Mat →L[ℝ] ↥(lieSub hG)) :
      Mat →ₗ[ℝ] ↥(lieSub hG)) ∘ₗ (((Lq (F.σ w) c.1).restrictScalars ℝ : Mat →L[ℝ] Mat) : Mat →ₗ[ℝ] Mat) ∘ₗ
        (lieSub hG).subtype)|)⁻¹) *
    (∏ b : ↥F.bset, haarDensity hG hGc (projL hG (Bprime (F.σ w) (F.formOf hG B) b.1.1 b.1.2))) *
    (if hT : ∀ X b, phiT (F.σ w) hG ((F.σ w).Cmap (F.formOf hG B)) b X ∈ G.lie then
      LinearMap.det (1 - Tmat (F.σ w) hG ((F.σ w).Cmap (F.formOf hG B)) hT) else 0)

omit hh hm hj hLog hrM hrMG ha8 ha0 in
lemma restrictLie_eq_projL {T : Mat →L[ℂ] Mat} (hT : ∀ Z ∈ G.lie, T Z ∈ G.lie) :
    restrictLie hG T hT = ((projL hG : Mat →L[ℝ] ↥(lieSub hG)) : Mat →ₗ[ℝ] ↥(lieSub hG)) ∘ₗ
      ((T.restrictScalars ℝ : Mat →L[ℝ] Mat) : Mat →ₗ[ℝ] Mat) ∘ₗ (lieSub hG).subtype :=
  LinearMap.ext fun Y => Subtype.ext (by
    simp only [restrictLie_apply, LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_restrictScalars']
    exact (projL_val hG (hT _ Y.2)).symm)

omit hh hm hGc hLog hrM hrMG ha8 ha0 in
/-- A product over `𝖻'` splits into the central bonds (labelled by `𝖼'`) and `𝖻'^*`. -/
lemma prod_bset_split {M : Type*} [CommMonoid M] (f : ↥F.bset → M) :
    ∏ b, f b = (∏ c : ↥F.cset, f ⟨cb h m k j c.1, F.cb_mem c⟩) *
      ∏ b : ↥(bStarOf F.cset F.bset), f ⟨b.1, (Finset.mem_filter.1 b.2).1⟩ := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun b : ↥F.bset => ∃ c ∈ F.cset, cb h m k j c = b.1) f]
  congr 1
  · refine Fintype.prod_equiv
      { toFun := fun b : {b : ↥F.bset // ∃ c ∈ F.cset, cb h m k j c = b.1} => (⟨b.2.choose, b.2.choose_spec.1⟩ : ↥F.cset)
        invFun := fun c => ⟨⟨cb h m k j c.1, F.cb_mem c⟩, ⟨c.1, c.2, rfl⟩⟩
        left_inv := fun b => Subtype.ext (Subtype.ext b.2.choose_spec.2)
        right_inv := fun c => Subtype.ext (cb_injective hj (Exists.choose_spec (⟨c.1, c.2, rfl⟩ :
          ∃ c' ∈ F.cset, cb h m k j c' = cb h m k j c.1)).2) } _ _ fun b => ?_
    exact congrArg f (Subtype.ext b.2.choose_spec.2.symm)
  · refine Fintype.prod_equiv
      { toFun := fun b : {b : ↥F.bset // ¬∃ c ∈ F.cset, cb h m k j c = b.1} =>
          (⟨b.1.1, Finset.mem_filter.2 ⟨b.1.2, fun h' => b.2 (by
            obtain ⟨c, hc, he⟩ := Finset.mem_image.1 h'; exact ⟨c, hc, he⟩)⟩⟩ : ↥(bStarOf F.cset F.bset))
        invFun := fun b => ⟨⟨b.1, (Finset.mem_filter.1 b.2).1⟩, fun ⟨c, hc, he⟩ =>
          (Finset.mem_filter.1 b.2).2 (Finset.mem_image.2 ⟨c, hc, he⟩)⟩
        left_inv := fun b => rfl
        right_inv := fun b => rfl } _ _ fun b => rfl

/-- **The Jacobian identity**: `∏_{b ∈ 𝖻'^*} σ(B̃(b)) / ∏_c |det A_c| = 𝒥(W, B̃)`, and `∏_c |det A_c| > 0`. -/
theorem Jac_identity [CompactSpace G.carrier] {w : ↥F.cset → G.carrier} (hw : w ∈ F.W)
    {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)} (hB : B ∈ F.ballB hG a8) :
    0 < ∏ c : ↥F.cset, |(F.AcL hG (F.PsiG hG w B) c).det| ∧
      (∏ b, haarDensity hG hGc (B b)) / ∏ c : ↥F.cset, |(F.AcL hG (F.PsiG hG w B) c).det| =
        F.Jcore hG hGc w B := by
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  have hrel := fun c => F.det_Ac_relation hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c
  choose hW' hLq hK hqi hd hL hs hr using hrel
  set σ₀ := haarDensity hG hGc 0 with hσ₀
  have hσ₀p : 0 < σ₀ := (expChart hG hGc).density_zero_pos (WilsonLoop.haar G) (volG hG)
  set Lc : ↥F.cset → ℝ := fun c => |LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) (hLq c))| with hLc
  set sc : ↥F.cset → ℝ := fun c => haarDensity hG hGc ⟨_, hW' c⟩ with hsc
  set dc : ↥F.cset → ℝ := fun c => LinearMap.det (1 - restrictLie hG ((F.σ w).qinv c.1) (hqi c) ∘ₗ
    restrictLie hG (Kc (F.σ w) ((F.σ w).Cmap (F.formOf hG B)) c.1) (hK c)) with hdc
  have hLp : ∀ c, 0 < Lc c := fun c => abs_pos.2 (hL c)
  have hac : ∀ c, |(F.AcL hG (F.PsiG hG w B) c).det| = Lc c * σ₀ / (sc c * dc c) := fun c => by
    have h1 := hr c
    have h2 : 0 < sc c * dc c := mul_pos (hs c) (hd c)
    rw [eq_div_iff h2.ne']
    show |LinearMap.det (F.Ac hG (F.PsiG hG w B) c)| * (sc c * dc c) = Lc c * σ₀
    rw [← mul_assoc]; exact h1
  have hapos : ∀ c, 0 < |(F.AcL hG (F.PsiG hG w B) c).det| := fun c => by
    rw [hac c]; exact div_pos (mul_pos (hLp c) hσ₀p) (mul_pos (hs c) (hd c))
  refine ⟨Finset.prod_pos fun c _ => hapos c, ?_⟩
  -- the three factors of `𝒥`
  have hL1 : ∀ c : ↥F.cset, |LinearMap.det (((projL hG : Mat →L[ℝ] ↥(lieSub hG)) : Mat →ₗ[ℝ] ↥(lieSub hG)) ∘ₗ
      (((Lq (F.σ w) c.1).restrictScalars ℝ : Mat →L[ℝ] Mat) : Mat →ₗ[ℝ] Mat) ∘ₗ (lieSub hG).subtype)| = Lc c :=
    fun c => by
      show _ = |LinearMap.det (restrictLie hG (Lq (F.σ w) c.1) (hLq c))|
      rw [restrictLie_eq_projL hG hGc (hLq c)]
  have hσprod : ∏ b : ↥F.bset, haarDensity hG hGc (projL hG (Bprime (F.σ w) (F.formOf hG B) b.1.1 b.1.2)) =
      (∏ c, sc c) * ∏ b, haarDensity hG hGc (B b) := by
    rw [F.prod_bset_split hj]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun c _ => ?_
      show haarDensity hG hGc (projL hG _) = haarDensity hG hGc ⟨_, hW' c⟩
      rw [show projL hG (Bprime (F.σ w) (F.formOf hG B) (cb h m k j c.1).1 (cb h m k j c.1).2) = ⟨_, hW' c⟩ from
        Subtype.ext (projL_val hG (hW' c))]
    · refine Finset.prod_congr rfl fun b _ => ?_
      show haarDensity hG hGc (projL hG _) = haarDensity hG hGc (B b)
      have hbs : b.1 ∈ (F.σ w).bStar := by
        obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 b.2
        refine ⟨by rw [F.bset_eq]; exact hb1, fun ⟨c, hc, he⟩ => hb2 ?_⟩
        rw [Finset.mem_image]; exact ⟨c, by rw [← F.cset_eq w]; exact hc, he⟩
      have h1 := congrFun (congrFun (restrictStar_Bprime (F.σ w) (F.formOf hG B)) b.1.1) b.1.2
      simp only [CoordSetting.restrictStar, if_pos hbs] at h1
      have h2 : F.formOf hG B b.1.1 b.1.2 = ((B b : ↥(lieSub hG)) : Mat) := by simp only [formOf, dif_pos b.2]
      rw [show projL hG (Bprime (F.σ w) (F.formOf hG B) b.1.1 b.1.2) = B b from by
        apply Subtype.ext; rw [h1, h2]; exact projL_val hG (B b).2]
  obtain ⟨hT, hqi', hK', hfac⟩ := det_linearising_factor (F.σ w) hh hm hj hG hGc (F.real w hw) hLog hrM hrMG
    (Cmap_mem_lie (F.σ w) hh hm hj hG hGc (F.real w hw) hLog hrM hrMG (F.formOf_mem_lie hG B))
    (norm_Bprime_le (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB)).1
  have hdprod : (if hT : ∀ X b, phiT (F.σ w) hG ((F.σ w).Cmap (F.formOf hG B)) b X ∈ G.lie then
      LinearMap.det (1 - Tmat (F.σ w) hG ((F.σ w).Cmap (F.formOf hG B)) hT) else 0) = ∏ c, dc c := by
    rw [dif_pos hT, hfac]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun x => by rw [F.cset_eq]) _ _ fun c => rfl
  simp only [Jcore, hL1, hσprod, hdprod]
  rw [Finset.prod_congr rfl fun c _ => hac c]
  have hsd : ∀ c, sc c * dc c ≠ 0 := fun c => (mul_pos (hs c) (hd c)).ne'
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]
  have hP1 : ∏ c : ↥F.cset, Lc c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (hLp c).ne'
  have hP2 : ∏ _c : ↥F.cset, σ₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => hσ₀p.ne'
  have hP3 : ∏ c : ↥F.cset, sc c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (hs c).ne'
  have hP4 : ∏ c : ↥F.cset, dc c ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => (hd c).ne'
  field_simp
  ring_nf
  have e0 : (∏ _x : ↥F.cset, haarDensity hG hGc 0) = ∏ _x : ↥F.cset, σ₀ := rfl
  rw [e0, mul_assoc, mul_inv_cancel₀ hP2, mul_one]

/-- **`thm:fluctuation-coordinates`(iii) for nonnegative integrands**: for `H ≥ 0` Borel and vanishing outside the
image `𝓘` of `Ψ`, `∫ H dV_j = ∫_𝒲 ∫_{‖B̃‖ ≤ a₈} H(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`. -/
theorem lintegral_fluctuation [CompactSpace G.carrier] (H : (↥F.bset → G.carrier) → ℝ≥0∞) (hH : Measurable H)
    (hHs : ∀ V, V ∉ F.Img hG a8 → H V = 0) :
    ∫⁻ V, H V ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
      ∫⁻ w in F.W, ∫⁻ B in F.ballB hG a8, H (F.PsiG hG w B) * ENNReal.ofReal (F.Jcore hG hGc w B)
        ∂(Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG) ∂(Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G) := by
  classical
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  set S := F.Img hG a8 with hS
  have hSm : MeasurableSet S := F.measurableSet_Img hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  -- `Φ` restricted to `𝓘` is a measurable embedding (Souslin)
  have : TopologicalSpace.MetrizableSpace G.carrier := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  letI := TopologicalSpace.metrizableSpaceMetric G.carrier
  have : CompleteSpace G.carrier := complete_of_compact
  have hPG : PolishSpace G.carrier := inferInstance
  have hP : PolishSpace (↥F.bset → G.carrier) := inferInstance
  have hstd : StandardBorelSpace S := hSm.standardBorel
  set e : S → (↥F.bset → G.carrier) := fun x => F.Phi x.1 with he
  have hecont : Continuous e := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨⟨w, B⟩, ⟨hw, hB⟩, hx⟩ := x.2
    have hc := F.continuousAt_Phi hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
    rw [show F.PsiG hG w B = x.1 from hx] at hc
    exact hc.comp continuous_subtype_val.continuousAt
  have hemb : MeasurableEmbedding e := hecont.measurable.measurableEmbedding fun x y hxy =>
    Subtype.ext (F.Phi_injOn hG hh hm hj hGc hLog hrM hrMG ha8 ha0 x.2 y.2 hxy)
  set g := Function.extend e (fun x : S => H x.1 / F.Jac hG a8 x.1) 0 with hg
  have hgm : Measurable g := hemb.measurable_extend
    ((hH.comp measurable_subtype_coe).div ((F.measurable_Jac hG hh hm hj hGc hLog hrM hrMG ha8 ha0).comp
      measurable_subtype_coe)) measurable_const
  have hgΦ : ∀ z ∈ S, g (F.Phi z) = H z / F.Jac hG a8 z := fun z hz =>
    hemb.injective.extend_apply (fun x : S => H x.1 / F.Jac hG a8 x.1) 0 ⟨z, hz⟩
  -- the Jacobian is positive and finite on `𝓘`
  have hJ : ∀ z ∈ S, F.Jac hG a8 z ≠ 0 ∧ F.Jac hG a8 z ≠ ⊤ := by
    intro z hz
    obtain ⟨⟨w, B⟩, ⟨hw, hB⟩, hzw⟩ := hz
    have hmem : F.PsiG hG w B ∈ S := ⟨(w, B), ⟨hw, hB⟩, rfl⟩
    rw [← hzw]
    show (F.Img hG a8).indicator (fun z => ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG z c).det|)) (F.PsiG hG w B) ≠ 0 ∧
      (F.Img hG a8).indicator (fun z => ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG z c).det|)) (F.PsiG hG w B) ≠ ⊤
    rw [Set.indicator_of_mem hmem]
    exact ⟨(ENNReal.ofReal_pos.2 (F.Jac_identity hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB).1).ne',
      ENNReal.ofReal_ne_top⟩
  have h1 : ∫⁻ V, H V ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
      ∫⁻ z in S, F.Jac hG a8 z * g (F.Phi z) ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) := by
    rw [← setLIntegral_eq_of_support_subset (s := S) fun V hV => by
      by_contra hn; exact hV (hHs V hn)]
    refine setLIntegral_congr_fun hSm fun z hz => ?_
    rw [hgΦ z hz, ENNReal.mul_div_cancel (hJ z hz).1 (hJ z hz).2]
  rw [h1, ← (F.lintegral_image_Phi hG hh hm hj hGc hLog hrM hrMG ha8 ha0 g hgm).2,
    F.lintegral_PhiImg hG hh hm hj hGc hLog hrM hrMG ha8 ha0 g hgm]
  refine setLIntegral_congr_fun F.W_meas fun w hw => ?_
  refine setLIntegral_congr_fun (F.isClosed_ballB hG).measurableSet fun B hB => ?_
  have hmem : F.PsiG hG w B ∈ S := ⟨(w, B), ⟨hw, hB⟩, rfl⟩
  obtain ⟨hpos, hid⟩ := F.Jac_identity hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
  rw [hgΦ _ hmem]
  have hJv : F.Jac hG a8 (F.PsiG hG w B) = ENNReal.ofReal (∏ c : ↥F.cset, |(F.AcL hG (F.PsiG hG w B) c).det|) :=
    Set.indicator_of_mem hmem _
  rw [hJv]
  have hd : ∏ b, (expChart hG hGc).dens (WilsonLoop.haar G) (volG hG) (B b) =
      ENNReal.ofReal (∏ b, haarDensity hG hGc (B b)) := by
    show _ = ENNReal.ofReal (∏ b, (expChart hG hGc).density (WilsonLoop.haar G) (volG hG) (B b))
    rw [ENNReal.ofReal_prod_of_nonneg fun b _ => (expChart hG hGc).density_nonneg _ _ _]
    rfl
  rw [hd, ← hid, ENNReal.ofReal_div_of_pos hpos]
  rw [mul_comm (H _), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-! ### The signed form -/

omit hh hm hj hLog hrM hrMG ha8 ha0 in
/-- `Ψ` on `𝒲 × {‖B̃‖ ≤ a₈}`, extended by the constant field `1` (a Borel map). -/
def Pm [CompactSpace G.carrier] (a8 : ℝ) (p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG))) : ↥F.bset → G.carrier :=
  (F.W ×ˢ F.ballB hG a8).piecewise (fun p => F.PsiG hG p.1 p.2) (fun _ _ => 1) p

lemma measurable_Pm [CompactSpace G.carrier] : Measurable (F.Pm hG a8) := by
  classical
  unfold Pm
  exact (F.continuousOn_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0).measurable_piecewise continuousOn_const
    (F.W_meas.prod (F.isClosed_ballB hG).measurableSet)

omit hh hm hj hLog hrM hrMG ha8 ha0 in
/-- `𝒥` on `𝒲 × {‖B̃‖ ≤ a₈}` through the identity `∏ σ(B̃(b)) / J(Ψ(W, B̃))`, extended by `0` (a Borel function). -/
def Jm [CompactSpace G.carrier] (a8 : ℝ) (p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG))) : ℝ :=
  (F.W ×ˢ F.ballB hG a8).indicator (fun p => (∏ b, haarDensity hG hGc (p.2 b)) /
    (F.Jac hG a8 (F.Pm hG a8 p)).toReal) p

lemma measurable_Jm [CompactSpace G.carrier] : Measurable (F.Jm hG hGc a8) := by
  classical
  unfold Jm
  refine Measurable.indicator ?_ (F.W_meas.prod (F.isClosed_ballB hG).measurableSet)
  refine Measurable.div ?_ (((F.measurable_Jac hG hh hm hj hGc hLog hrM hrMG ha8 ha0).comp
    (F.measurable_Pm hG hh hm hj hGc hLog hrM hrMG ha8 ha0)).ennreal_toReal)
  exact Finset.measurable_prod _ fun b _ =>
    ((expChart hG hGc).measurable_density (WilsonLoop.haar G) (volG hG)).comp ((measurable_pi_apply b).comp measurable_snd)

lemma Jm_eq [CompactSpace G.carrier] {p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG))}
    (hp : p ∈ F.W ×ˢ F.ballB hG a8) : F.Jm hG hGc a8 p = F.Jcore hG hGc p.1 p.2 := by
  classical
  have hPm : F.Pm hG a8 p = F.PsiG hG p.1 p.2 := by unfold Pm; rw [Set.piecewise_eq_of_mem _ _ _ hp]
  have hmem : F.PsiG hG p.1 p.2 ∈ F.Img hG a8 := ⟨p, hp, rfl⟩
  obtain ⟨hpos, hid⟩ := F.Jac_identity hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hp.1 hp.2
  unfold Jm
  rw [Set.indicator_of_mem hp]
  simp only [hPm, Jac, Set.indicator_of_mem hmem, ENNReal.toReal_ofReal hpos.le]
  exact hid

lemma Jm_nonneg [CompactSpace G.carrier] (p : (↥F.cset → G.carrier) × (↥(bStarOf F.cset F.bset) → ↥(lieSub hG))) : 0 ≤ F.Jm hG hGc a8 p := by
  unfold Jm
  refine Set.indicator_nonneg (fun p _ => div_nonneg (Finset.prod_nonneg fun b _ =>
    (expChart hG hGc).density_nonneg _ _ _) ENNReal.toReal_nonneg) p

/-- **The image of `𝒥 dB̃ dW` under `Ψ`** is the product Haar measure on `𝓘`. -/
theorem map_rho [CompactSpace G.carrier] :
    ((((Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G).prod
        (Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG)).restrict (F.W ×ˢ F.ballB hG a8)).withDensity
          fun p => ENNReal.ofReal (F.Jm hG hGc a8 p)).map (F.Pm hG a8) =
      (Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G).restrict (F.Img hG a8) := by
  have hJm := F.measurable_Jm hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have hPm := F.measurable_Pm hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have hSm := F.measurableSet_Img hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  ext A hA
  rw [Measure.map_apply hPm hA, withDensity_apply _ (hPm hA), Measure.restrict_apply hA]
  have h1 := F.lintegral_fluctuation hG hh hm hj hGc hLog hrM hrMG ha8 ha0 ((A ∩ F.Img hG a8).indicator 1)
    (measurable_one.indicator (hA.inter hSm)) fun V hV =>
      Set.indicator_of_notMem (fun h' : V ∈ A ∩ F.Img hG a8 => hV h'.2) _
  rw [lintegral_indicator_one (hA.inter hSm)] at h1
  rw [h1, ← lintegral_indicator (hPm hA), ← Measure.prod_restrict,
    lintegral_prod _ ((hJm.ennreal_ofReal).indicator (hPm hA)).aemeasurable]
  refine setLIntegral_congr_fun F.W_meas fun w hw => ?_
  refine setLIntegral_congr_fun (F.isClosed_ballB hG).measurableSet fun B hB => ?_
  have hp : (w, B) ∈ F.W ×ˢ F.ballB hG a8 := ⟨hw, hB⟩
  have hPmv : F.Pm hG a8 (w, B) = F.PsiG hG w B := by
    classical
    unfold Pm; rw [Set.piecewise_eq_of_mem _ _ _ hp]
  have hmem : F.PsiG hG w B ∈ F.Img hG a8 := ⟨(w, B), hp, rfl⟩
  by_cases hA' : F.PsiG hG w B ∈ A
  · rw [Set.indicator_of_mem (show (w, B) ∈ F.Pm hG a8 ⁻¹' A by rw [Set.mem_preimage, hPmv]; exact hA'),
      Set.indicator_of_mem (⟨hA', hmem⟩ : F.PsiG hG w B ∈ A ∩ F.Img hG a8), Pi.one_apply, one_mul,
      F.Jm_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hp]
  · rw [Set.indicator_of_notMem (show (w, B) ∉ F.Pm hG a8 ⁻¹' A by rw [Set.mem_preimage, hPmv]; exact hA'),
      Set.indicator_of_notMem (fun h' : F.PsiG hG w B ∈ A ∩ F.Img hG a8 => hA' h'.1), zero_mul]

/-- The averages of `Ψ(W, B̃)` on `𝖼'` are `W`. -/
lemma avgOf_PsiG {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) :
    F.avgOf (fun b => ((F.PsiG hG w B b : G.carrier) : GLN)) = fun c => ((w c : G.carrier) : GLN) := by
  funext c
  have hn := LocalLevels.nn_ge h m k j hj
  have hc : c.1 ∈ (F.σ w).cset := by rw [F.cset_eq]; exact c.2
  show avgM _ _ _ _ = _
  rw [avgM_congrC hn fun ν z hbx => F.toConfig_PsiG_box hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c hbx,
    fluct_avg (F.σ w) hh hm hj hrM ha8 _ (F.norm_formOf_le hG ha0 hB) hc, F.avg w hw c]

lemma PsiF_eq {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) : F.PsiF hG w B = fun b => ((F.PsiG hG w B b : G.carrier) : GLN) :=
  funext fun b => (F.PsiG_val hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB b).symm

/-- The averages depend continuously on the field at the points of `𝓘`. -/
lemma continuousAt_avgOf {w : ↥F.cset → G.carrier} (hw : w ∈ F.W) {B : ↥(bStarOf F.cset F.bset) → ↥(lieSub hG)}
    (hB : B ∈ F.ballB hG a8) :
    ContinuousAt (fun V : ↥F.bset → G.carrier => F.avgOf fun b => ((V b : G.carrier) : GLN)) (F.PsiG hG w B) := by
  refine continuousAt_pi.2 fun c => ?_
  rw [WilsonLoop.isInducing_units_val.continuousAt_iff]
  have hloop : ∀ x Γ Γ', ‖(((F.toConfig fun b => ((F.PsiG hG w B b : G.carrier) : GLN)).hol (lpath (ι := Pts h)
      (P := fun x => Ords (offP h x)) (cm h m k j c.1) c.1.1 (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖
        < 1 := fun x Γ Γ' => by
    have := F.loops_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB c x Γ Γ'
    have := r0_le_one h rM
    linarith
  exact ContinuousAt.comp (g := fun V' : Config N (nn h m k j) => ((avgM V' (cm h m k j c.1) c.1.1 h : GLN) : Mat))
    (f := fun V : ↥F.bset → G.carrier => F.toConfig fun b => ((V b : G.carrier) : GLN)) (x := F.PsiG hG w B)
    (continuousAt_avgM_val hloop) F.continuous_toConfig.continuousAt

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**: for every bounded Borel function `F` of the
gauge fields on `𝖻'` which vanishes outside the image of `Ψ`, and every bounded Borel function `f` of the gauge
fields on `𝖼'`, `∫ f(M(V_j))F(V_j) dV_j = ∫_𝒲 f(W) ∫ F(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`, the inner integral over
`‖B̃‖ ≤ a₈`. -/
theorem integral_fluctuation [CompactSpace G.carrier] (f : (↥F.cset → GLN) → ℝ) (hf : Measurable f) {Cf : ℝ}
    (hfb : ∀ x, |f x| ≤ Cf) (Fn : (↥F.bset → GLN) → ℝ) (hFm : Measurable Fn) {CF : ℝ} (hFb : ∀ x, |Fn x| ≤ CF)
    (hFs : ∀ V : ↥F.bset → G.carrier, V ∉ F.Img hG a8 → Fn (fun b => ((V b : G.carrier) : GLN)) = 0) :
    ∫ V, f (F.avgOf fun b => ((V b : G.carrier) : GLN)) * Fn (fun b => ((V b : G.carrier) : GLN))
        ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
      ∫ w in F.W, f (fun c => ((w c : G.carrier) : GLN)) *
        ∫ B in F.ballB hG a8, Fn (F.PsiF hG w B) * F.Jcore hG hGc w B
          ∂(Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG)
        ∂(Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G) := by
  classical
  set S := F.Img hG a8 with hS
  have hSm : MeasurableSet S := F.measurableSet_Img hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have hJm := F.measurable_Jm hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have hPm := F.measurable_Pm hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have hCf : 0 ≤ Cf := (abs_nonneg _).trans (hfb 1)
  have hCF : 0 ≤ CF := (abs_nonneg _).trans (hFb 1)
  -- the integrand, a Borel function vanishing off `𝓘`
  set Φ : (↥F.bset → G.carrier) → ℝ := fun V =>
    f (F.avgOf fun b => ((V b : G.carrier) : GLN)) * Fn (fun b => ((V b : G.carrier) : GLN)) with hΦ
  have hemb := MeasurableEmbedding.subtype_coe hSm
  have hΦS : Measurable fun x : S => Φ x.1 := by
    have hcont : Continuous fun x : S => F.avgOf fun b => ((x.1 b : G.carrier) : GLN) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      obtain ⟨⟨w, B⟩, ⟨hw, hB⟩, hx⟩ := x.2
      have hc := F.continuousAt_avgOf hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB
      rw [show F.PsiG hG w B = x.1 from hx] at hc
      exact hc.comp continuous_subtype_val.continuousAt
    have hval : Measurable fun x : S => fun b => ((x.1 b : G.carrier) : GLN) :=
      (measurable_pi_iff.2 fun b => (continuous_subtype_val.measurable).comp (measurable_pi_apply b)).comp
        measurable_subtype_coe
    exact (hf.comp hcont.measurable).mul (hFm.comp hval)
  have hΦext : Φ = Function.extend (Subtype.val : S → (↥F.bset → G.carrier)) (fun x => Φ x.1) 0 := by
    funext V
    by_cases hV : V ∈ S
    · exact (Subtype.val_injective.extend_apply (fun x : S => Φ x.1) 0 ⟨V, hV⟩).symm
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hV (hx ▸ x.2)]
      simp only [hΦ, hFs V hV, mul_zero, Pi.zero_apply]
  have hΦm : Measurable Φ := by rw [hΦext]; exact hemb.measurable_extend hΦS measurable_const
  have hΦ0 : ∀ V, V ∉ S → Φ V = 0 := fun V hV => by simp only [hΦ, hFs V hV, mul_zero]
  have hΦb : ∀ V, |Φ V| ≤ Cf * CF := fun V => by
    rw [hΦ, abs_mul]; exact mul_le_mul (hfb _) (hFb _) (abs_nonneg _) hCf
  -- transport to `𝒲 × {‖B̃‖ ≤ a₈}`
  set ν := (Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G).prod
    (Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG) with hν
  set D := F.W ×ˢ F.ballB hG a8 with hD
  have hmap := F.map_rho hG hh hm hj hGc hLog hrM hrMG ha8 ha0
  have h1 : ∫ V, Φ V ∂(Measure.pi fun _ : ↥F.bset => WilsonLoop.haar G) =
      ∫ p in D, F.Jm hG hGc a8 p * Φ (F.Pm hG a8 p) ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hΦ0, ← hmap,
      integral_map hPm.aemeasurable hΦm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hJm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (F.Jm_nonneg hG hh hm hj hGc hLog hrM hrMG ha8 ha0 p), smul_eq_mul]
  -- integrability
  have hfin : ∫⁻ p in D, ENNReal.ofReal (F.Jm hG hGc a8 p) ∂ν < ⊤ := by
    have h2 := congrArg (fun μ' : Measure (↥F.bset → G.carrier) => μ' Set.univ) hmap
    simp only [Measure.map_apply hPm MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h2
    rw [h2]
    exact measure_lt_top _ _
  have hJint : Integrable (F.Jm hG hGc a8) (ν.restrict D) := by
    refine ⟨hJm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => F.Jm_nonneg hG hh hm hj hGc hLog hrM hrMG ha8 ha0 p)]
    exact hfin
  have hint : Integrable (fun p => F.Jm hG hGc a8 p * Φ (F.Pm hG a8 p)) (ν.restrict D) := by
    refine (hJint.const_mul (Cf * CF)).mono' (hJm.mul (hΦm.comp hPm)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (F.Jm_nonneg hG hh hm hj hGc hLog hrM hrMG ha8 ha0 p), mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦb _) (F.Jm_nonneg hG hh hm hj hGc hLog hrM hrMG ha8 ha0 p)
  have hprod : ν.restrict D = ((Measure.pi fun _ : ↥F.cset => WilsonLoop.haar G).restrict F.W).prod
      ((Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG).restrict (F.ballB hG a8)) :=
    (Measure.prod_restrict _ _).symm
  rw [hprod] at hint
  rw [h1, hprod, integral_prod _ hint]
  refine setIntegral_congr_fun F.W_meas fun w hw => ?_
  show ∫ B in F.ballB hG a8, F.Jm hG hGc a8 (w, B) * Φ (F.Pm hG a8 (w, B))
      ∂(Measure.pi fun _ : ↥(bStarOf F.cset F.bset) => volG hG) = _
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (F.isClosed_ballB hG).measurableSet fun B hB => ?_
  have hp : (w, B) ∈ D := ⟨hw, hB⟩
  have hPmv : F.Pm hG a8 (w, B) = F.PsiG hG w B := by unfold Pm; rw [Set.piecewise_eq_of_mem _ _ _ hp]
  show F.Jm hG hGc a8 (w, B) * Φ (F.Pm hG a8 (w, B)) = f (fun c => ((w c : G.carrier) : GLN)) *
    (Fn (F.PsiF hG w B) * F.Jcore hG hGc w B)
  rw [F.Jm_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hp, hPmv, hΦ]
  simp only
  rw [F.avgOf_PsiG hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB, ← F.PsiF_eq hG hh hm hj hGc hLog hrM hrMG ha8 ha0 hw hB]
  ring

end Image

end CoordFamily

end RetainedUnit
end CoreLean

end
