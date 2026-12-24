module

public import CoreLean.RelativeAverageCoreAnalytic

@[expose] public section

/-! The analytic normal coordinates of a moving background in one averaging box. -/

namespace CoreLean.RelativeAverage

open Lattices LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports
  AxialReference AxialStraightLattice BoxGeometry StraightExtension
open Filter Topology Metric NormedSpace Matrix
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The one-step relative average is jointly analytic at a small, possibly
nonzero perturbation of a holomorphically moving background. -/
theorem relLog_core_joint_analyticAt (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n →
      ∀ (y : Site n) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
      ∀ (A₀ B₀ : Fin 4 → Site n → Mat),
        (∀ ρ z, BoxBond y h μ ρ z → ‖A₀ ρ z‖ ≤ α₁) →
        ‖restrictF B₀ (InBoxB y h μ)‖ < c →
        AnalyticAt ℂ (fun p : PairSp N n => relLog (moveC U p.1) p.2 y μ h) (A₀, B₀) := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  let K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  let c := min (min (ci / (2 * K)) (1 / (8 * K))) ci
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ ci := min_le_right _ _
  refine ⟨c, lt_min (lt_min (by positivity) (by positivity)) hci, ?_⟩
  intro n _ U hU hn y α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A₀ B₀ hA hB
  obtain ⟨X₀, hX₀, -, hEq₀, hLog₀, hOutside₀⟩ :=
    reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc2 hplq A₀ hA
  let u := uG U y h
  let p₀ : PairSp N n := (A₀, B₀)
  let W (p : PairSp N n) (ρ : Fin 4) (z : Site n) : Mat :=
    ((moveC U p.1).gauge u ρ z : GLN)
  let X (p : PairSp N n) (ρ : Fin 4) (z : Site n) : Mat :=
    if BoxBond y h μ ρ z then (1 / Complex.I) • LogM (W p ρ z) else 0
  let P := (AdFL u).comp (restrictBoxL (N := N) y h μ)
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  have hXc : ‖X₀‖ < ci := by
    have hk := mul_le_mul_of_nonneg_left hc1 hKpos.le
    have heq : K * (ci / (2 * K)) = ci / 2 := by field_simp [hKpos.ne']
    rw [heq] at hk
    linarith only [hX₀, hk, hci]
  have hXsmall : ‖X₀‖ ≤ 1 / 8 := by
    have hk := mul_le_mul_of_nonneg_left hc2 hKpos.le
    have heq : K * (1 / (8 * K)) = 1 / 8 := by field_simp [hKpos.ne']
    exact hX₀.trans (hk.trans_eq heq)
  have hBase (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) : ‖W p₀ ρ z - 1‖ < 1 := by
    change ‖((((moveC U A₀).gauge u) ρ z : GLN) : Mat) - 1‖ < 1
    rw [hEq₀ ρ z hz]
    change ‖exp (Complex.I • X₀ ρ z) * (oneC (N := N) ρ z : Mat) - 1‖ < 1
    simp only [oneC, Units.val_one, mul_one]
    apply norm_exp_sub_one_lt_one
    rw [CoreLean.norm_I_smul]
    have hx := (norm_le_pi_norm (X₀ ρ) z).trans (norm_le_pi_norm X₀ ρ)
    exact (hx.trans hXsmall).trans_lt (by linarith only [Real.log_two_gt_d9])
  have hW (ρ : Fin 4) (z : Site n) : AnalyticAt ℂ (fun p => W p ρ z) p₀ := by
    have hV : AnalyticAt ℂ (fun p : PairSp N n => ((moveC U p.1 ρ z : GLN) : Mat)) p₀ :=
      (moveC_analyticAt U A₀ ρ z).comp_of_eq analyticAt_fst rfl
    change AnalyticAt ℂ (fun p : PairSp N n => (u z : Mat) * ((moveC U p.1 ρ z : GLN) : Mat) *
      ((u (z + unit n ρ))⁻¹ : GLN).val) p₀
    exact (analyticAt_const.mul hV).mul analyticAt_const
  have hX : AnalyticAt ℂ X p₀ := by
    apply analyticAt_pi_iff.2
    intro ρ
    apply analyticAt_pi_iff.2
    intro z
    by_cases hz : BoxBond y h μ ρ z
    · simpa only [X, if_pos hz, Function.comp_def] using (((analyticOnNhd_LogM (N := N) _ (hBase ρ z hz)).comp
        (f := fun p : PairSp N n => W p ρ z) (hW ρ z)).fun_const_smul (c := (1 / Complex.I : ℂ)))
    · simpa only [X, if_neg hz] using (analyticAt_const : AnalyticAt ℂ (fun _ : PairSp N n => (0 : Mat)) p₀)
  have hX₀eq : X p₀ = X₀ := by
    funext ρ z
    by_cases hz : BoxBond y h μ ρ z
    · exact (if_pos hz).trans (hLog₀ ρ z hz).symm
    · exact (if_neg hz).trans (hOutside₀ ρ z hz).symm
  have hP (B : Fin 4 → Site n → Mat) : ‖P B‖ = ‖restrictF B (InBoxB y h μ)‖ :=
    norm_AdF_unitary hu (restrictF B (InBoxB y h μ))
  have hPB : ‖P B₀‖ < ci := by rw [hP B₀]; exact hB.trans_le hc3
  have hXc' : ‖X p₀‖ < ci := by rw [hX₀eq]; exact hXc
  let g (p : PairSp N n) := relLog (UX (N := N) (X p)) (P p.2) y μ h
  have hg : AnalyticAt ℂ g p₀ := by
    have hc₀ : Cond (N := N) y μ h (X p₀, P p₀.2) := hpol y (X p₀) (P p₀.2) hXc' hPB
    have hg₀ := relLog_pair_analyticAt (p₀ := (X p₀, P p₀.2)) hc₀
    have hPar : AnalyticAt ℂ (fun p : PairSp N n => (X p, P p.2)) p₀ :=
      hX.prod ((P.analyticAt p₀.2).comp_of_eq analyticAt_snd rfl)
    exact hg₀.comp_of_eq (f := fun p : PairSp N n => (X p, P p.2)) hPar rfl
  have hNear : ∀ᶠ p in 𝓝 p₀, ∀ ρ z, BoxBond y h μ ρ z → ‖W p ρ z - 1‖ < 1 := by
    refine Filter.eventually_all.2 fun ρ => Filter.eventually_all.2 fun z => ?_
    by_cases hz : BoxBond y h μ ρ z
    · have hC := (((hW ρ z).continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const
        (hBase ρ z hz)
      exact hC.mono fun _ hp _ => hp
    · exact Filter.Eventually.of_forall fun _ h => (hz h).elim
  have hXNear : ∀ᶠ p in 𝓝 p₀, ‖X p‖ < ci := hX.continuousAt.norm.eventually_lt continuousAt_const hXc'
  have hBNear : ∀ᶠ p in 𝓝 p₀, ‖P p.2‖ < ci :=
    (P.continuous.continuousAt.comp continuous_snd.continuousAt).norm.eventually_lt continuousAt_const hPB
  apply hg.congr
  filter_upwards [hNear, hXNear, hBNear] with p hp hXp hBp
  have hGauge (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) :
      ((moveC U p.1).gauge u) ρ z = UX (N := N) (X p) ρ z := by
    apply Units.ext
    change W p ρ z = exp (Complex.I • X p ρ z) * (oneC (N := N) ρ z : Mat)
    simp only [X, if_pos hz, oneC, Units.val_one, mul_one, smul_smul]
    rw [show Complex.I * (1 / Complex.I) = 1 by field_simp [Complex.I_ne_zero], one_smul, exp_LogM (hp ρ z hz)]
  rw [relLog_box (by omega : 4 * h + 2 ≤ n) (moveC U p.1) y μ p.2]
  exact (relLog_reduce hU hn hGauge (restrictF p.2 (InBoxB y h μ))
    (hpol y (X p) (P p.2) hXp hBp)).symm

/-- Read the logarithmic coordinate of an analytic configuration near the
reference box and apply the same two-variable relative-average chart. -/
theorem relLog_core_analyticAt_family (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n →
      ∀ (y : Site n) (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
      ∀ (A₀ B₀ : Fin 4 → Site n → Mat),
        (∀ ρ z, BoxBond y h μ ρ z → ‖A₀ ρ z‖ ≤ α₁) →
        ‖restrictF B₀ (InBoxB y h μ)‖ < c →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → Config N n) {p₀ : E},
        (∀ ρ z, BoxBond y h μ ρ z → AnalyticAt ℂ (fun p => (V p ρ z : Mat)) p₀) →
        (∀ ρ z, BoxBond y h μ ρ z → V p₀ ρ z = moveC U A₀ ρ z) →
        AnalyticAt ℂ (fun p : E × (Fin 4 → Site n → Mat) => relLog (V p.1) p.2 y μ h) (p₀, B₀) := by
  obtain ⟨ε, hε, hJoint⟩ := relLog_core_joint_analyticAt (N := N) h μ
  let c := min ε (1 / 4)
  have hc : 0 < c := lt_min hε (by norm_num)
  have hcε : c ≤ ε := min_le_left _ _
  have hclog : c < Real.log 2 := (min_le_right _ _).trans_lt (by linarith only [Real.log_two_gt_d9])
  refine ⟨c, hc, ?_⟩
  intro n _ U hU hn y α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplaq A₀ B₀ hA₀ hB₀ E _ _ V p₀ hV hV₀
  let W (p : E) (ρ : Fin 4) (z : Site n) : Mat := ((V p ρ z) * (U ρ z)⁻¹ : GLN)
  let A (p : E) (ρ : Fin 4) (z : Site n) : Mat :=
    if BoxBond y h μ ρ z then (1 / Complex.I) • LogM (W p ρ z) else A₀ ρ z
  have hW (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) :
      AnalyticAt ℂ (fun p => W p ρ z) p₀ := (hV ρ z hz).mul analyticAt_const
  have hExp (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) : W p₀ ρ z = exp (Complex.I • A₀ ρ z) := by
    change (((V p₀ ρ z) * (U ρ z)⁻¹ : GLN) : Mat) = _
    rw [hV₀ ρ z hz]
    change (((expU (Complex.I • A₀ ρ z) * U ρ z) * (U ρ z)⁻¹ : GLN) : Mat) = _
    rw [mul_assoc, mul_inv_cancel, mul_one, expU_val]
  have hS (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) : ‖Complex.I • A₀ ρ z‖ < Real.log 2 := by
    rw [CoreLean.norm_I_smul]
    exact (hA₀ ρ z hz).trans_lt (hα₁c.trans_lt hclog)
  have hD (ρ : Fin 4) (z : Site n) (hz : BoxBond y h μ ρ z) : ‖W p₀ ρ z - 1‖ < 1 := by
    rw [hExp ρ z hz]
    exact norm_exp_sub_one_lt_one (hS ρ z hz)
  have hAA : AnalyticAt ℂ A p₀ := by
    refine analyticAt_pi_iff.2 fun ρ => analyticAt_pi_iff.2 fun z => ?_
    by_cases hz : BoxBond y h μ ρ z
    · simpa only [A, if_pos hz, Function.comp_def] using (((analyticOnNhd_LogM (N := N) _ (hD ρ z hz)).comp
        (f := fun p : E => W p ρ z) (hW ρ z hz)).fun_const_smul (c := (1 / Complex.I : ℂ)))
    · simpa only [A, if_neg hz] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => A₀ ρ z) p₀)
  have hAA₀ : A p₀ = A₀ := by
    funext ρ z
    change (if BoxBond y h μ ρ z then (1 / Complex.I) • LogM (W p₀ ρ z) else A₀ ρ z) = _
    split_ifs with hz
    · rw [hExp ρ z hz, LogM_exp (hS ρ z hz), smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
    · rfl
  have hNear : ∀ᶠ p in 𝓝 p₀, ∀ ρ z, BoxBond y h μ ρ z → ‖W p ρ z - 1‖ < 1 := by
    refine Filter.eventually_all.2 fun ρ => Filter.eventually_all.2 fun z => ?_
    by_cases hz : BoxBond y h μ ρ z
    · have hC := (((hW ρ z hz).continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const
        (hD ρ z hz)
      exact hC.mono fun _ hp _ => hp
    · exact Filter.Eventually.of_forall fun _ h => (hz h).elim
  have hEq : ∀ᶠ p in 𝓝 p₀, ∀ ρ z, BoxBond y h μ ρ z → V p ρ z = moveC U (A p) ρ z := by
    filter_upwards [hNear] with p hp ρ z hz
    apply Units.ext
    change (V p ρ z : Mat) = exp (Complex.I • A p ρ z) * (U ρ z : Mat)
    simp only [A, if_pos hz, smul_smul]
    rw [show Complex.I * (1 / Complex.I) = 1 by field_simp [Complex.I_ne_zero], one_smul, exp_LogM (hp ρ z hz)]
    change (V p ρ z : Mat) = (((V p ρ z) * (U ρ z)⁻¹) * U ρ z : GLN).val
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hJ := hJoint U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans hcε) (hα₁c.trans hcε)
    hplaq A₀ B₀ hA₀ (hB₀.trans_le hcε)
  have hFam : AnalyticAt ℂ (fun p : E × (Fin 4 → Site n → Mat) => (A p.1, p.2)) (p₀, B₀) :=
    (hAA.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  apply (hJ.comp_of_eq hFam (Prod.ext hAA₀ rfl)).congr
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually hEq] with p hp
  exact (congrFun (relLog_fun_local (by omega : 4 * h + 2 ≤ n) (fun ρ z hz hz' => hp ρ z ⟨hz, hz'⟩)) p.2).symm

end

end CoreLean.RelativeAverage
