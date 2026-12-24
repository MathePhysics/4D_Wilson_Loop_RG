module

public import CoreLean.RetainedCentralJacobian
public import CoreLean.RetainedGaugeFixing
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# `lem:haar-density`: the measure of `𝔤` and the exponential chart of `G`

BALABAN_CORE.tex (`5897e58756b5`), `lem:haar-density`. Plan: `SECTION10_PLAN.md`, A4, (F6). The measure-theoretic
argument is in the library `HaarChartDensity`; this file gives the matrix facts of its interface, which
`RetainedHaarChart` assembles into `expChart`.

* `volG`: the Lebesgue measure of `𝔤` which belongs to the scalar product `⟨X, Y⟩ = Re tr X*Y` of `def:group`
  (`tr = N⁻¹Tr`): the additive Haar measure of an orthonormal basis (`hsBasis`), through the inner-product type
  synonym `HS`.
* The chart `chartG X = e^{iX}`, `log_chartG`, `chartG_mul`, `chartG_neg`.
* `Ψ` on `𝔤`: `psi_mem_lie_ball` (identity theorem), `projL`, `psiL`, the domain `psiDom` of `Log`,
  `analyticOnNhd_psiDom`, the derivative `dPsi2` (`hasFDerivAt_psiL2_dom`, `continuousOn_dPsi2_dom`), and the uniform
  radius `exists_delta'`.
-/

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### (H1) The Lebesgue measure of `𝔤` -/

/-- The scalar product of `def:group`, `⟨X, Y⟩ = Re tr X*Y` with the normalised trace. -/
def hsInner (X Y : Mat) : ℝ := (Matrix.trace (Xᴴ * Y)).re / N

lemma hsInner_comm (X Y : Mat) : hsInner X Y = hsInner Y X := by
  unfold hsInner
  congr 1
  have e : (Yᴴ * X) = (Xᴴ * Y)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [e, trace_conjTranspose]
  simp

lemma hsInner_self_nonneg (X : Mat) : 0 ≤ hsInner X X := by
  unfold hsInner
  have h := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  have h' := (Complex.nonneg_iff.1 h).1
  exact div_nonneg h' (Nat.cast_nonneg _)

lemma hsInner_self_eq_zero [NeZero N] {X : Mat} (h : hsInner X X = 0) : X = 0 := by
  unfold hsInner at h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hre : (Matrix.trace (Xᴴ * X)).re = 0 := by
    rcases div_eq_zero_iff.1 h with h1 | h1
    · exact h1
    · exact absurd h1 hN
  have hnn := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  have him := (Complex.nonneg_iff.1 hnn).2
  have htr : Matrix.trace (Xᴴ * X) = 0 := Complex.ext (by simpa using hre) (by simpa using him.symm)
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 htr

lemma hsInner_add_left (X Y Z : Mat) : hsInner (X + Y) Z = hsInner X Z + hsInner Y Z := by
  unfold hsInner
  rw [conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re, add_div]

lemma hsInner_smul_left (r : ℝ) (X Y : Mat) : hsInner ((r : ℂ) • X) Y = r * hsInner X Y := by
  unfold hsInner
  rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- `𝔤` as a type with the scalar product of `def:group`. -/
def HS : Type := ↥(lieSub hG)

instance : AddCommGroup (HS hG) := inferInstanceAs (AddCommGroup ↥(lieSub hG))
instance : Module ℝ (HS hG) := inferInstanceAs (Module ℝ ↥(lieSub hG))
instance : FiniteDimensional ℝ (HS hG) := inferInstanceAs (FiniteDimensional ℝ ↥(lieSub hG))

/-- An element of `HS` as an element of `𝔤`. -/
def HS.toLie (X : HS hG) : ↥(lieSub hG) := X

/-- The underlying matrix of an element of `HS`. -/
def HS.val (X : HS hG) : Mat := ((HS.toLie hG X : ↥(lieSub hG)) : Mat)

lemma HS.val_add (X Y : HS hG) : HS.val hG (X + Y) = HS.val hG X + HS.val hG Y := rfl

lemma HS.val_smul (r : ℝ) (X : HS hG) : HS.val hG (r • X) = (r : ℂ) • HS.val hG X := by
  show ((r • HS.toLie hG X : ↥(lieSub hG)) : Mat) = _
  rw [Submodule.coe_smul, Complex.coe_smul]
  rfl

lemma HS.val_eq_zero {X : HS hG} (h : HS.val hG X = 0) : X = 0 := by
  have : HS.toLie hG X = 0 := Subtype.ext h
  exact this

instance hsCore [NeZero N] : InnerProductSpace.Core ℝ (HS hG) where
  inner X Y := hsInner (HS.val hG X) (HS.val hG Y)
  conj_inner_symm X Y := by rw [conj_trivial]; exact hsInner_comm _ _
  re_inner_nonneg X := hsInner_self_nonneg _
  add_left X Y Z := by rw [HS.val_add, hsInner_add_left]
  smul_left X Y r := by rw [conj_trivial, HS.val_smul, hsInner_smul_left]
  definite X h := HS.val_eq_zero hG (hsInner_self_eq_zero h)

instance [NeZero N] : NormedAddCommGroup (HS hG) := InnerProductSpace.Core.toNormedAddCommGroup (cd := hsCore hG)

instance [NeZero N] : InnerProductSpace ℝ (HS hG) := InnerProductSpace.ofCore (hsCore hG).toCore

/-- An orthonormal basis of `𝔤` for the scalar product of `def:group`. -/
def hsBasis [NeZero N] : Module.Basis (Fin (Module.finrank ℝ (HS hG))) ℝ ↥(lieSub hG) :=
  (stdOrthonormalBasis ℝ (HS hG)).toBasis

/-- The basis is orthonormal for `⟨X, Y⟩ = Re tr X*Y`. -/
lemma hsBasis_orthonormal [NeZero N] (i j : Fin (Module.finrank ℝ (HS hG))) :
    hsInner ((hsBasis hG i : ↥(lieSub hG)) : Mat) ((hsBasis hG j : ↥(lieSub hG)) : Mat) =
      if i = j then 1 else 0 := by
  have h := (stdOrthonormalBasis ℝ (HS hG)).orthonormal
  rw [orthonormal_iff_ite] at h
  exact h i j

/-- **`dX`**: the Lebesgue measure of `𝔤` which belongs to the scalar product of `def:group`. -/
def volG [NeZero N] : Measure ↥(lieSub hG) := (hsBasis hG).addHaar

instance [NeZero N] : (volG hG).IsAddHaarMeasure := by unfold volG; infer_instance

/-! ### (H2) The chart `X ↦ e^{iX}` -/

section Chart

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The ball `{X ∈ 𝔤 | ‖X‖ < log 2}`. -/
def ballL : Set ↥(lieSub hG) := {X | ‖((X : ↥(lieSub hG)) : Mat)‖ < Real.log 2}

/-- `φ(X) = e^{iX} ∈ G` for `X ∈ 𝔤`. -/
def chartG (X : ↥(lieSub hG)) : G.carrier :=
  ⟨expU ((Complex.I * ((1 : ℝ) : ℂ)) • ((X : ↥(lieSub hG)) : Mat)), X.2.2 1⟩

lemma chartG_val (X : ↥(lieSub hG)) :
    (((chartG hG X : G.carrier) : GLN) : Mat) = NormedSpace.exp (Complex.I • ((X : ↥(lieSub hG)) : Mat)) := by
  simp only [chartG, expU_val, Complex.ofReal_one, mul_one]

/-- On the ball, `(1/i) Log φ(X) = X`. -/
lemma log_chartG {X : ↥(lieSub hG)} (hX : X ∈ ballL hG) :
    (1 / Complex.I : ℂ) • LogM ((((chartG hG X : G.carrier) : GLN) : Mat)) = (X : Mat) := by
  have hX' : ‖Complex.I • ((X : ↥(lieSub hG)) : Mat)‖ < Real.log 2 := by
    rw [CoreLean.norm_I_smul]; exact hX
  rw [chartG_val, LogM_exp hX', smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- `φ` is injective on the ball (`lem:logarithm`(i)). -/
lemma chartG_injOn : Set.InjOn (chartG hG) (ballL hG) := fun X hX Y hY he => by
  have h1 := log_chartG hG hX
  have h2 := log_chartG hG hY
  rw [he] at h1
  exact Subtype.ext (h1.symm.trans h2)

lemma continuous_chartG : Continuous (chartG hG) := by
  have hA : Continuous fun X : ↥(lieSub hG) => (Complex.I * ((1 : ℝ) : ℂ)) • ((X : ↥(lieSub hG)) : Mat) :=
    by fun_prop
  have hA : Continuous fun X : ↥(lieSub hG) => (Complex.I * ((1 : ℝ) : ℂ)) • ((X : ↥(lieSub hG)) : Mat) :=
    by fun_prop
  have h : Continuous fun X : ↥(lieSub hG) => expU ((Complex.I * ((1 : ℝ) : ℂ)) • ((X : ↥(lieSub hG)) : Mat)) := by
    have hexp : Continuous (NormedSpace.exp : Mat → Mat) :=
      continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [Function.comp_def, expU_val]
      exact hexp.comp hA
    · simp only [expU_inv, expU_val]
      exact hexp.comp hA.neg
  exact h.subtype_mk _

end Chart

/-! ### (H3) `Ψ` on `𝔤` -/

section PsiLie

variable {G : GaugeGroup N}

/-- **`Ψ(X, Y) ∈ 𝔤`** for `X, Y ∈ 𝔤` with `‖X‖ + ‖Y‖ < log 2`: the components of `t ↦ Ψ(tX, tY)` along the
annihilator of `𝔤` are real analytic on `|t|(‖X‖ + ‖Y‖) < log 2` and vanish for small `t` (`psi_mem_lie`), hence at
`t = 1` (identity theorem). -/
theorem psi_mem_lie_ball (hGc : IsClosed G.mats) {X Y : Mat} (hX : X ∈ G.lie) (hY : Y ∈ G.lie)
    (h : ‖X‖ + ‖Y‖ < Real.log 2) : psi X Y ∈ G.lie := by
  have hG : G.LieInput := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨c, hc0, hpsi⟩ := GroupMean.psi_mem_lie G hGc
  set s := ‖X‖ + ‖Y‖ with hs
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the line `t ↦ Ψ(tX, tY)`
  set R : ℝ := Real.log 2 / (s + 1) + 1 with hR
  have hs0 : 0 ≤ s := by positivity
  set U : Set ℝ := {t | |t| * s < Real.log 2} with hU
  have hUo : IsOpen U := isOpen_lt (continuous_abs.mul continuous_const) continuous_const
  have hUc : IsPreconnected U := by
    refine (Convex.isPreconnected ?_)
    intro a ha b hb θ τ hθ hτ hθτ
    simp only [hU, Set.mem_setOf_eq] at ha hb ⊢
    calc |θ • a + τ • b| * s ≤ (θ * |a| + τ * |b|) * s := by
          gcongr
          calc |θ • a + τ • b| ≤ |θ • a| + |τ • b| := abs_add_le _ _
            _ = θ * |a| + τ * |b| := by rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hθ,
                abs_of_nonneg hτ]
      _ = θ * (|a| * s) + τ * (|b| * s) := by ring
      _ < θ * Real.log 2 + τ * Real.log 2 := by
          rcases eq_or_lt_of_le hθ with h0 | h0
          · rw [← h0] at hθτ ⊢; simp only [zero_add] at hθτ; rw [hθτ]; simp; linarith
          · have := mul_lt_mul_of_pos_left ha h0
            nlinarith [mul_le_mul_of_nonneg_left hb.le hτ]
      _ = Real.log 2 := by rw [← add_mul, hθτ, one_mul]
  have h0U : (0 : ℝ) ∈ U := by simp [hU, hl2]
  have h1U : (1 : ℝ) ∈ U := by simp only [hU, Set.mem_setOf_eq, abs_one, one_mul]; exact h
  set f : ℝ → Mat := fun t => psi (t • X) (t • Y) with hf
  have hfan : AnalyticOnNhd ℝ f U := fun t ht => by
    have hmem : ((t • X, t • Y) : Mat × Mat) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
      simp only [Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs]
      have : |t| * ‖X‖ + |t| * ‖Y‖ = |t| * s := by rw [hs]; ring
      rw [this]; exact ht
    have h1 := (analyticOnNhd_psi _ hmem).restrictScalars (𝕜 := ℝ)
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((t • X, t • Y) : Mat × Mat)) t :=
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((X, Y) : Mat × Mat))).analyticAt t
    exact AnalyticAt.comp (g := fun w : Mat × Mat => psi w.1 w.2) (f := fun t : ℝ => ((t • X, t • Y) : Mat × Mat))
      (x := t) h1 h2
  -- membership for small `t`
  have hsmall : ∀ᶠ t in nhds (0 : ℝ), f t ∈ G.lie := by
    have hcont : Continuous (fun t : ℝ => max ‖t • X‖ ‖t • Y‖) :=
      (continuous_id.smul continuous_const).norm.max (continuous_id.smul continuous_const).norm
    have h0 : max ‖(0 : ℝ) • X‖ ‖(0 : ℝ) • Y‖ < c := by simpa using hc0
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with t ht
    have htX : t • X ∈ G.lie := by rw [← Complex.coe_smul]; exact G.smul_mem_lie hX t
    have htY : -(t • Y) ∈ G.lie := by
      rw [← Complex.coe_smul]; exact G.neg_mem_lie (G.smul_mem_lie hY t)
    have := hpsi (t • X) (-(t • Y)) htX htY (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht))
      (by rw [norm_neg]; exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) ht))
    rwa [neg_neg] at this
  -- the annihilator
  have key : ∀ φ : Module.Dual ℝ Mat, φ ∈ (lieSub hG).dualAnnihilator → φ (psi X Y) = 0 := fun φ hφ => by
    have hφz : ∀ Z ∈ G.lie, φ Z = 0 := fun Z hZ => (Submodule.mem_dualAnnihilator φ).1 hφ Z hZ
    set φc : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ
    have han : AnalyticOnNhd ℝ (fun t => φc (f t)) U := fun t ht => (φc.analyticAt _).comp (hfan t ht)
    have hev : (fun t => φc (f t)) =ᶠ[nhds 0] 0 := hsmall.mono fun t ht => hφz _ ht
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0U hev h1U
    simpa [hf, φc] using this
  exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (lieSub hG) (psi X Y)).1 key

end PsiLie

/-! ### (H3) `Ψ` on `𝔤`: the inverse and the real derivative -/

section PsiDeriv

variable {G : GaugeGroup N} (hG : G.LieInput)

lemma exp_neg_mul_exp (A : Mat) : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl A).neg_left), neg_add_cancel, NormedSpace.exp_zero]

/-- `Ψ(-X, Ψ(X, Y)) = Y` for `‖X‖ + ‖Y‖ < log 2`. -/
lemma psi_neg_psi {X Y : Mat} (h1 : ‖X‖ + ‖Y‖ < Real.log 2) : psi (-X) (psi X Y) = Y := by
  have hY : ‖Y‖ < Real.log 2 := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg X)) h1
  have e0 : NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • psi X Y) =
      NormedSpace.exp (Complex.I • Y) := by
    rw [exp_I_psi h1, smul_neg, ← mul_assoc, exp_neg_mul_exp, one_mul]
  rw [psi_eq_Log, e0, LogM_exp (by rwa [CoreLean.norm_I_smul]), smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- A continuous real projection of the matrices onto `𝔤`. -/
def projL : Mat →L[ℝ] ↥(lieSub hG) :=
  LinearMap.toContinuousLinearMap
    (Classical.choose ((lieSub hG).subtype.exists_leftInverse_of_injective (lieSub hG).ker_subtype))

lemma projL_val {x : Mat} (hx : x ∈ G.lie) : ((projL hG x : ↥(lieSub hG)) : Mat) = x := by
  have h := Classical.choose_spec ((lieSub hG).subtype.exists_leftInverse_of_injective (lieSub hG).ker_subtype)
  have := congrArg (fun f => ((f ⟨x, hx⟩ : ↥(lieSub hG)) : Mat)) h
  simpa [projL] using this

/-- `Ψ` on `𝔤`, extended through the projection: `Ψ_𝔤(X, Z) = π(Ψ(X, Z))`. -/
def psiL (X Z : ↥(lieSub hG)) : ↥(lieSub hG) := projL hG (psi (X : Mat) (Z : Mat))

lemma psiL_val (hGc : IsClosed G.mats) {X Z : ↥(lieSub hG)} (h : ‖(X : Mat)‖ + ‖(Z : Mat)‖ < Real.log 2) :
    ((psiL hG X Z : ↥(lieSub hG)) : Mat) = psi (X : Mat) (Z : Mat) :=
  projL_val hG (psi_mem_lie_ball hGc X.2 Z.2 h)

/-- The uncurried `Ψ`. -/
def psiU (w : Mat × Mat) : Mat := psi w.1 w.2

/-- The real derivative of `Z ↦ Ψ_𝔤(X, Z)`. -/
def dPsi2 (X Z : ↥(lieSub hG)) : ↥(lieSub hG) →L[ℝ] ↥(lieSub hG) :=
  (projL hG).comp ((((fderiv ℂ psiU ((X : Mat), (Z : Mat))).comp (ContinuousLinearMap.inr ℂ Mat Mat)).restrictScalars
    ℝ).comp (lieSub hG).subtypeL)

lemma hasFDerivAt_psiL2 {X Z : ↥(lieSub hG)} (h : ‖(X : Mat)‖ + ‖(Z : Mat)‖ < Real.log 2) :
    HasFDerivAt (psiL hG X) (dPsi2 hG X Z) Z := by
  have hP : HasFDerivAt psiU (fderiv ℂ psiU ((X : Mat), (Z : Mat))) ((X : Mat), (Z : Mat)) :=
    (analyticOnNhd_psi _ (show ((X : Mat), (Z : Mat)) ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} from h))
      |>.differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun W : Mat => ((X : Mat), W)) (ContinuousLinearMap.inr ℂ Mat Mat) (Z : Mat) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h1 : HasFDerivAt (fun W : Mat => psi (X : Mat) W)
      ((fderiv ℂ psiU ((X : Mat), (Z : Mat))).comp (ContinuousLinearMap.inr ℂ Mat Mat)) (Z : Mat) :=
    hP.comp (Z : Mat) hin
  have h2 := (h1.restrictScalars ℝ).comp Z (lieSub hG).subtypeL.hasFDerivAt
  exact (projL hG).hasFDerivAt.comp Z h2

lemma continuousOn_dPsi2 :
    ContinuousOn (fun p : ↥(lieSub hG) × ↥(lieSub hG) => dPsi2 hG p.1 p.2)
      {p | ‖(p.1 : Mat)‖ + ‖(p.2 : Mat)‖ < Real.log 2} := by
  set Ω : Set (Mat × Mat) := {v | ‖v.1‖ + ‖v.2‖ < Real.log 2}
  have hΩ : IsOpen Ω := isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const
  have hcd : ContDiffOn ℂ 1 psiU Ω := (analyticOnNhd_psi.contDiffOn hΩ.uniqueDiffOn)
  have hf := hcd.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hemb : Continuous fun p : ↥(lieSub hG) × ↥(lieSub hG) => (((p.1 : Mat), (p.2 : Mat)) : Mat × Mat) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hF : ContinuousOn (fun p : ↥(lieSub hG) × ↥(lieSub hG) => fderiv ℂ psiU ((p.1 : Mat), (p.2 : Mat)))
      {p | ‖(p.1 : Mat)‖ + ‖(p.2 : Mat)‖ < Real.log 2} :=
    hf.comp hemb.continuousOn fun p hp => hp
  refine (continuousOn_clm_apply).2 fun v => ?_
  simp only [dPsi2, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Submodule.subtypeL_apply, ContinuousLinearMap.inr_apply]
  exact (projL hG).continuous.comp_continuousOn (hF.clm_apply continuousOn_const)

end PsiDeriv

/-! ### (H4) The image `ν` of the Haar measure under the chart -/

section ChartGroup

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- `φ(X)φ(Y) = φ(Ψ(X, Y))` for `‖X‖ + ‖Y‖ < log 2`. -/
lemma chartG_mul (hGc : IsClosed G.mats) {X Y : ↥(lieSub hG)} (h : ‖(X : Mat)‖ + ‖(Y : Mat)‖ < Real.log 2) :
    chartG hG X * chartG hG Y = chartG hG (psiL hG X Y) := by
  apply Subtype.ext; apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, chartG_val, chartG_val, chartG_val, psiL_val hG hGc h, exp_I_psi h]

lemma chartG_neg (X : ↥(lieSub hG)) : chartG hG (-X) = (chartG hG X)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv, eq_comm]
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, chartG_val, chartG_val, Units.val_one, Submodule.coe_neg, smul_neg,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl (Complex.I • ((X : ↥(lieSub hG)) : Mat))).neg_right),
    add_neg_cancel, NormedSpace.exp_zero]

/-- `Ψ(Ψ(Z, W), -W) = Z` for `‖Z‖ + ‖W‖ < log 2`. -/
lemma psi_psi_neg {Z W : Mat} (h : ‖Z‖ + ‖W‖ < Real.log 2) : psi (psi Z W) (-W) = Z := by
  have hZ : ‖Z‖ < Real.log 2 := lt_of_le_of_lt (le_add_of_nonneg_right (norm_nonneg W)) h
  have e0 : NormedSpace.exp (Complex.I • psi Z W) * NormedSpace.exp (Complex.I • -W) =
      NormedSpace.exp (Complex.I • Z) := by
    rw [exp_I_psi h, mul_assoc, smul_neg, ← Matrix.exp_add_of_commute _ _ ((Commute.refl (Complex.I • W)).neg_right),
      add_neg_cancel, NormedSpace.exp_zero, mul_one]
  rw [psi_eq_Log, e0, LogM_exp (by rwa [CoreLean.norm_I_smul]), smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

lemma psi_zero_right' {Z : Mat} (h : ‖Z‖ < Real.log 2) : psi Z 0 = Z := by
  rw [psi_eq_Log, smul_zero, NormedSpace.exp_zero, mul_one, LogM_exp (by rwa [CoreLean.norm_I_smul]), smul_smul,
    inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

/-- A uniform radius for the translations: for `0 < η < log 2` there is `δ ∈ (0, η/4]` with
`‖Ψ(Z, W) - Z‖ < η/2` for `‖Z‖ ≤ log 2 - η` and `‖W‖ ≤ δ`. -/
lemma exists_delta {η : ℝ} (hη : 0 < η) (hηl : η < Real.log 2) :
    ∃ δ > 0, δ ≤ η / 4 ∧ ∀ Z W : Mat, ‖Z‖ ≤ Real.log 2 - η → ‖W‖ ≤ δ → ‖psi Z W - Z‖ < η / 2 := by
  set K : Set (Mat × Mat) := Metric.closedBall 0 (Real.log 2 - η) ×ˢ Metric.closedBall 0 (η / 4)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKΩ : K ⊆ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := fun v hv => by
    simp only [K, Set.mem_prod, Metric.mem_closedBall, dist_zero_right] at hv
    show ‖v.1‖ + ‖v.2‖ < Real.log 2
    linarith [hv.1, hv.2]
  have hc : ContinuousOn psiU K := fun v hv => (analyticOnNhd_psi v (hKΩ hv)).continuousAt.continuousWithinAt
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hc) (η / 2)
    (by linarith)
  refine ⟨min (δ₀ / 2) (η / 4), lt_min (by linarith) (by linarith), min_le_right _ _, fun Z W hZ hW => ?_⟩
  have hW4 : ‖W‖ ≤ η / 4 := hW.trans (min_le_right _ _)
  have h1 : (Z, W) ∈ K := by simp [K, hZ, hW4]
  have h2 : (Z, (0 : Mat)) ∈ K := by simp [K, hZ]; linarith
  have hd : dist (Z, W) (Z, (0 : Mat)) < δ₀ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt (hW.trans (min_le_left _ _)) (by linarith)
  have := hδ _ h1 _ h2 hd
  have hZl : ‖Z‖ < Real.log 2 := by linarith
  simp only [psiU, psi_zero_right' hZl, dist_eq_norm] at this
  exact this

end ChartGroup


/-! ### (H5) `Ψ` on the domain of `Log` -/

section PsiExt

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The domain of `Ψ` through `Log`: `‖e^{iA}e^{iB} - 1‖ < 1`. -/
def psiDom : Set (Mat × Mat) :=
  {v | ‖NormedSpace.exp (Complex.I • v.1) * NormedSpace.exp (Complex.I • v.2) - 1‖ < 1}

lemma continuous_expI : Continuous fun A : Mat => NormedSpace.exp (Complex.I • A) :=
  (continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt).comp
    (continuous_const_smul _)

lemma isOpen_psiDom : IsOpen (psiDom (N := N)) :=
  isOpen_lt (((continuous_expI.comp continuous_fst).mul (continuous_expI.comp continuous_snd)).sub
    continuous_const).norm continuous_const

/-- `Ψ` is holomorphic on the domain of `Log`. -/
theorem analyticOnNhd_psiDom : AnalyticOnNhd ℂ psiU (psiDom (N := N)) := fun v hv => by
  have h1 : AnalyticAt ℂ (fun w : Mat × Mat => NormedSpace.exp (Complex.I • w.1) * NormedSpace.exp (Complex.I • w.2))
      v := by
    have hA : ∀ x : Mat, AnalyticAt ℂ (fun A : Mat => NormedSpace.exp (Complex.I • A)) x := fun x =>
      (NormedSpace.exp_analytic (𝕂 := ℂ) (Complex.I • x)).comp (analyticAt_id.const_smul (c := Complex.I))
    exact ((hA v.1).comp analyticAt_fst).mul ((hA v.2).comp analyticAt_snd)
  have h2 := AnalyticAt.comp (g := LogM (N := N))
    (f := fun w : Mat × Mat => NormedSpace.exp (Complex.I • w.1) * NormedSpace.exp (Complex.I • w.2)) (x := v)
    (analyticOnNhd_LogM (N := N) _ hv) h1
  have e : psiU = fun w : Mat × Mat => (Complex.I)⁻¹ •
      LogM (NormedSpace.exp (Complex.I • w.1) * NormedSpace.exp (Complex.I • w.2)) :=
    funext fun w => psi_eq_Log w.1 w.2
  rw [e]
  exact h2.const_smul (c := (Complex.I)⁻¹)

lemma subset_psiDom : {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} ⊆ psiDom (N := N) := fun v hv => by
  show ‖NormedSpace.exp (Complex.I • v.1) * NormedSpace.exp (Complex.I • v.2) - 1‖ < 1
  have h := BakerCampbellHausdorff.norm_exp_mul_exp_sub_one_le ℂ (Complex.I • v.1) (Complex.I • v.2)
  rw [CoreLean.norm_I_smul, CoreLean.norm_I_smul] at h
  have h2 : Real.exp (‖v.1‖ + ‖v.2‖) < 2 := by
    calc Real.exp (‖v.1‖ + ‖v.2‖) < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hv
      _ = 2 := Real.exp_log (by norm_num)
  linarith

end PsiExt

section PsiClose

/-- Close matrices of norm at most `log 2` give a point of the domain of `Ψ`. -/
lemma psiDom_of_close {X Z : Mat} (hX : ‖X‖ ≤ Real.log 2) (hZ : ‖Z‖ ≤ Real.log 2) (h : ‖Z - X‖ < 1 / 4) :
    ((-X, Z) : Mat × Mat) ∈ psiDom (N := N) := by
  show ‖NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z) - 1‖ < 1
  have hl2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have e : NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z) - 1 =
      NormedSpace.exp (Complex.I • -X) * (NormedSpace.exp (Complex.I • Z) - NormedSpace.exp (Complex.I • X)) := by
    rw [mul_sub, smul_neg, exp_neg_mul_exp]
  have h1 : ‖NormedSpace.exp (Complex.I • -X)‖ ≤ 2 := by
    have := norm_exp_le_of_one CoreLean.norm_one_mat_le (Complex.I • -X)
    rw [CoreLean.norm_I_smul, norm_neg] at this
    calc _ ≤ Real.exp ‖X‖ := this
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hX
      _ = 2 := hl2
  have h2 : ‖NormedSpace.exp (Complex.I • Z) - NormedSpace.exp (Complex.I • X)‖ ≤ 2 * ‖Z - X‖ := by
    have h2' : ‖NormedSpace.exp (Complex.I • Z) - NormedSpace.exp (Complex.I • X)‖ ≤
        Real.exp (Real.log 2) * ‖Complex.I • Z - Complex.I • X‖ :=
      norm_exp_sub_exp_le CoreLean.norm_one_mat_le ((CoreLean.norm_I_smul Z).trans_le hZ) ((CoreLean.norm_I_smul X).trans_le hX)
    rwa [← smul_sub, CoreLean.norm_I_smul, hl2] at h2'
  rw [e]
  calc _ ≤ ‖NormedSpace.exp (Complex.I • -X)‖ *
        ‖NormedSpace.exp (Complex.I • Z) - NormedSpace.exp (Complex.I • X)‖ := norm_mul_le _ _
    _ ≤ 2 * (2 * ‖Z - X‖) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ < 1 := by linarith

/-- `Ψ(X, Ψ(-X, Z)) = Z` on the domain of `Ψ`, for `‖Z‖ < log 2`. -/
lemma psi_psi_neg_left {X Z : Mat} (hZ : ‖Z‖ < Real.log 2) (hd : ((-X, Z) : Mat × Mat) ∈ psiDom (N := N)) :
    psi X (psi (-X) Z) = Z := by
  have hd' : ‖NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z) - 1‖ < 1 := hd
  have e1 : Complex.I • psi (-X) Z = LogM (NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z)) := by
    rw [psi_eq_Log, smul_smul, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
  rw [psi_eq_Log X, e1, exp_LogM hd', ← mul_assoc, smul_neg]
  have e2 : NormedSpace.exp (Complex.I • X) * NormedSpace.exp (-(Complex.I • X)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Complex.I • X)).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [e2, one_mul, LogM_exp ((CoreLean.norm_I_smul Z).trans_lt hZ), smul_smul,
    inv_mul_cancel₀ Complex.I_ne_zero, one_smul]

lemma psi_neg_self {X : Mat} : psi (-X) X = 0 := by
  rw [psi_eq_Log, smul_neg, exp_neg_mul_exp]
  have : LogM (1 : Mat) = 0 := by
    have := LogM_exp (N := N) (Z := 0) (by rw [norm_zero]; exact Real.log_pos one_lt_two)
    rwa [NormedSpace.exp_zero] at this
  rw [this, smul_zero]

/-- A uniform radius for the inverse translations: for `0 < η < log 2` and `ε > 0` there is `ρ ∈ (0, min{1/8, η}]`
with `‖Ψ(-X, Z)‖ < ε` for `‖X‖ ≤ log 2 - η` and `‖Z - X‖ ≤ ρ`. -/
lemma exists_rho {η ε : ℝ} (hη : 0 < η) (hηl : η < Real.log 2) (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ 1 / 8 ∧ ρ ≤ η ∧ ∀ X Z : Mat, ‖X‖ ≤ Real.log 2 - η → ‖Z - X‖ ≤ ρ → ‖psi (-X) Z‖ < ε := by
  set ρ₀ : ℝ := min (1 / 8) η with hρ₀
  have hρ₀p : 0 < ρ₀ := lt_min (by norm_num) hη
  set K : Set (Mat × Mat) := {v | ‖v.1‖ ≤ Real.log 2 - η ∧ ‖v.2 - v.1‖ ≤ ρ₀}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Mat × Mat)) (r := Real.log 2 + 1)).subset fun v hv => ?_
      simp only [K, Set.mem_setOf_eq] at hv
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      have h2 : ‖v.2‖ ≤ ‖v.1‖ + ‖v.2 - v.1‖ := by
        have := norm_add_le v.1 (v.2 - v.1); rwa [add_sub_cancel] at this
      have : ρ₀ ≤ 1 / 8 := min_le_left _ _
      constructor <;> linarith
  have hKd : ∀ v ∈ K, ((-v.1, v.2) : Mat × Mat) ∈ psiDom (N := N) := fun v hv => by
    have h2 : ‖v.2‖ ≤ ‖v.1‖ + ‖v.2 - v.1‖ := by
      have := norm_add_le v.1 (v.2 - v.1); rwa [add_sub_cancel] at this
    have : ρ₀ ≤ η := min_le_right _ _
    have : ρ₀ ≤ 1 / 8 := min_le_left _ _
    exact psiDom_of_close (by linarith [hv.1]) (by linarith [hv.1, hv.2]) (by linarith [hv.2])
  have hc : ContinuousOn (fun v : Mat × Mat => psi (-v.1) v.2) K := fun v hv => by
    have h1 := (analyticOnNhd_psiDom (N := N) _ (hKd v hv)).continuousAt
    have h2 : ContinuousAt (fun v : Mat × Mat => ((-v.1, v.2) : Mat × Mat)) v :=
      (continuous_fst.neg.prodMk continuous_snd).continuousAt
    exact (ContinuousAt.comp (g := psiU) (f := fun v : Mat × Mat => ((-v.1, v.2) : Mat × Mat)) h1 h2).continuousWithinAt
  obtain ⟨d, hd, hdK⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨min (d / 2) ρ₀, lt_min (by linarith) hρ₀p, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun X Z hX hZ => ?_⟩
  have h1 : (X, Z) ∈ K := ⟨hX, hZ.trans (min_le_right _ _)⟩
  have h2 : (X, X) ∈ K := ⟨hX, by rw [sub_self, norm_zero]; exact hρ₀p.le⟩
  have hdist : dist (X, Z) (X, X) < d := by
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
    exact lt_of_le_of_lt (hZ.trans (min_le_left _ _)) (by linarith)
  have := hdK _ h1 _ h2 hdist
  rwa [psi_neg_self, dist_zero_right] at this

/-- A uniform radius for the translations with an arbitrary bound: for `0 < η < log 2` and `ε > 0` there is
`δ > 0` with `‖Ψ(Z, W) - Z‖ < ε` for `‖Z‖ ≤ log 2 - η` and `‖W‖ ≤ δ`. -/
lemma exists_delta' {η ε : ℝ} (hη : 0 < η) (hηl : η < Real.log 2) (hε : 0 < ε) :
    ∃ δ > 0, ∀ Z W : Mat, ‖Z‖ ≤ Real.log 2 - η → ‖W‖ ≤ δ → ‖psi Z W - Z‖ < ε := by
  obtain ⟨δ, hδ, -, h⟩ := exists_delta (N := N) (η := min η (2 * ε)) (lt_min hη (by linarith))
    ((min_le_left _ _).trans_lt hηl)
  refine ⟨δ, hδ, fun Z W hZ hW => ?_⟩
  have := h Z W (by linarith [min_le_left η (2 * ε)]) hW
  linarith [min_le_right η (2 * ε)]

end PsiClose

section H5Prep

variable {G : GaugeGroup N} (hG : G.LieInput)

lemma hasFDerivAt_psiL2_dom {X Z : ↥(lieSub hG)} (h : (((X : Mat), (Z : Mat)) : Mat × Mat) ∈ psiDom (N := N)) :
    HasFDerivAt (psiL hG X) (dPsi2 hG X Z) Z := by
  have hP : HasFDerivAt psiU (fderiv ℂ psiU ((X : Mat), (Z : Mat))) ((X : Mat), (Z : Mat)) :=
    (analyticOnNhd_psiDom _ h).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun W : Mat => ((X : Mat), W)) (ContinuousLinearMap.inr ℂ Mat Mat) (Z : Mat) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h1 : HasFDerivAt (fun W : Mat => psi (X : Mat) W)
      ((fderiv ℂ psiU ((X : Mat), (Z : Mat))).comp (ContinuousLinearMap.inr ℂ Mat Mat)) (Z : Mat) :=
    hP.comp (Z : Mat) hin
  have h2 := (h1.restrictScalars ℝ).comp Z (lieSub hG).subtypeL.hasFDerivAt
  exact (projL hG).hasFDerivAt.comp Z h2

lemma continuousOn_dPsi2_dom :
    ContinuousOn (fun p : ↥(lieSub hG) × ↥(lieSub hG) => dPsi2 hG p.1 p.2)
      {p | (((p.1 : Mat), (p.2 : Mat)) : Mat × Mat) ∈ psiDom (N := N)} := by
  have hcd : ContDiffOn ℂ 1 psiU (psiDom (N := N)) :=
    analyticOnNhd_psiDom.contDiffOn (isOpen_psiDom).uniqueDiffOn
  have hf := hcd.continuousOn_fderiv_of_isOpen isOpen_psiDom le_rfl
  have hemb : Continuous fun p : ↥(lieSub hG) × ↥(lieSub hG) => (((p.1 : Mat), (p.2 : Mat)) : Mat × Mat) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hF : ContinuousOn (fun p : ↥(lieSub hG) × ↥(lieSub hG) => fderiv ℂ psiU ((p.1 : Mat), (p.2 : Mat)))
      {p | (((p.1 : Mat), (p.2 : Mat)) : Mat × Mat) ∈ psiDom (N := N)} :=
    hf.comp hemb.continuousOn fun p hp => hp
  refine (continuousOn_clm_apply).2 fun v => ?_
  simp only [dPsi2, ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Submodule.subtypeL_apply, ContinuousLinearMap.inr_apply]
  exact (projL hG).continuous.comp_continuousOn (hF.clm_apply continuousOn_const)

/-- `Ψ(-X, Z) ∈ 𝔤` on the domain of `Ψ` when it is small: `e^{iΨ(-X, Z)} = e^{-iX}e^{iZ} ∈ G` lies within `r` of
`id` (`log_mem_lie`). -/
lemma psi_mem_lie_dom (hGc : IsClosed G.mats) :
    ∃ r > 0, ∀ X Z : Mat, X ∈ G.lie → Z ∈ G.lie → ((-X, Z) : Mat × Mat) ∈ psiDom (N := N) →
      ‖psi (-X) Z‖ ≤ r → psi (-X) Z ∈ G.lie := by
  obtain ⟨r, hr, hr4, hlog⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨r / 2, by positivity, fun X Z hX hZ hd hs => ?_⟩
  have hG : G.LieInput := GaugeGroup.lieInput_of_isClosed hGc
  set W : G.carrier := chartG hG ⟨-X, G.neg_mem_lie hX⟩ * chartG hG ⟨Z, hZ⟩
  have hd' : ‖NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z) - 1‖ < 1 := hd
  have hWv : (((W : G.carrier) : GLN) : Mat) = NormedSpace.exp (Complex.I • -X) * NormedSpace.exp (Complex.I • Z) := by
    simp only [W, Subgroup.coe_mul, Units.val_mul, chartG_val]
  have hψ : Complex.I • psi (-X) Z = LogM (((W : G.carrier) : GLN) : Mat) := by
    rw [hWv, psi_eq_Log, smul_smul, mul_inv_cancel₀ Complex.I_ne_zero, one_smul]
  have hWe : (((W : G.carrier) : GLN) : Mat) = NormedSpace.exp (Complex.I • psi (-X) Z) := by
    rw [hψ, exp_LogM (by rw [hWv]; exact hd')]
  have hnorm : ‖(((W : G.carrier) : GLN) : Mat) - 1‖ ≤ r := by
    rw [hWe]
    have h1 := BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • psi (-X) Z)
    rw [CoreLean.norm_I_smul] at h1
    have hs1 : ‖psi (-X) Z‖ ≤ 1 := by linarith
    have h2 := Real.abs_exp_sub_one_le (x := ‖psi (-X) Z‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hs1)
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp ‖psi (-X) Z‖, norm_nonneg (psi (-X) Z)]),
      abs_of_nonneg (norm_nonneg _)] at h2
    linarith
  have hmem := (hlog _ W.2 r hnorm le_rfl).1
  have e : (1 / Complex.I : ℂ) • LogM (((W : G.carrier) : GLN) : Mat) = psi (-X) Z := by
    rw [← hψ, smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  rwa [e] at hmem

end H5Prep

end RetainedUnit
end CoreLean

end
