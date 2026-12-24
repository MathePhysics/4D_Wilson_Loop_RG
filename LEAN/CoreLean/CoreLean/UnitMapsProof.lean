module

public import CoreLean.UnitLatticeStatements
public import CoreLean.RetainedMeanTransportCovariance

@[expose] public section

/-! # The proof of `lem:unit-maps`

BALABAN_CORE.tex (`2c432bb53cdf`), l. 10568. The statement is `RetainedUnit.UnitMapsStatement`.

The hypothesis of `lem:unit-average-bond` (`BondHyp`) at `𝐕 = e^{iX}V` is produced first: the axial gauge of `V`
on `B¹(c)` (`unit_axial_gauge`, from the plaquettes of `V`), and the perturbation by `X`
(`unit_perturbed_bondHyp`). The sites of `B¹(c)` lie in the box `Δ'_c` of the statement. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- **The sites of `B¹(c)` lie in `Δ'_c`**: their offsets from `c₋` are in `[-h, 3h + 1]`. -/
lemma inBc_deltaP {h : ℕ} {y z : Site n} {μ : Fin 4} (hz : InBc y h μ z) : z ∈ DeltaP y h := by
  have hrep : ∀ σ, -(h : ℤ) ≤ rep y h z σ ∧ rep y h z σ ≤ 3 * h + 1 := fun σ => by
    rcases hz with hz | hz
    · obtain ⟨h1, h2⟩ := hz σ; constructor <;> omega
    · by_cases hσ : σ = μ
      · obtain ⟨h1, h2⟩ := (hz σ).2 hσ; constructor <;> omega
      · obtain ⟨h1, h2⟩ := (hz σ).1 hσ; constructor <;> omega
  show Blocks.dinf z y ≤ 3 * h + 1
  refine Finset.sup_le fun σ _ => ?_
  have hc : (((z σ - y σ).valMinAbs : ℤ) : ZMod n) = ((rep y h z σ : ℤ) : ZMod n) := by
    rw [ZMod.coe_valMinAbs, rep_cast]
  have hle := ZMod.natAbs_min_of_le_div_two n _ _ hc (ZMod.natAbs_valMinAbs_le _)
  show (z σ - y σ).valMinAbs.natAbs ≤ 3 * h + 1
  have := hrep σ
  omega

open Classical in
/-- **The exponent of `(e^{iX'}V)^u` on the bonds of `B¹(c)`**: `Ψ(Ad_uX', A)` there (`eq:product`), `0` elsewhere. -/
def psiForm (y : Site n) (h : ℕ) (μ : Fin 4) (u : Site n → GLN) (A X' : Form1 N n) : Form1 N n :=
  fun ν z => if BondBc y h μ ν z then psi (Ad (u z) (X' ν z)) (A ν z) else 0

omit [NeZero n] in
lemma psiForm_of_bond {y : Site n} {h : ℕ} {μ : Fin 4} {u : Site n → GLN} {A X' : Form1 N n} {ν : Fin 4}
    {z : Site n} (hz : BondBc y h μ ν z) : psiForm y h μ u A X' ν z = psi (Ad (u z) (X' ν z)) (A ν z) := by
  simp [psiForm, hz]

/-- **The hypothesis of `lem:unit-average-bond` at `𝐕 = e^{iX}V`** from the hypotheses of `lem:unit-maps`: the axial
gauge `u = axialU V c₋` of `V` on `B¹(c)` gives `V^u = e^{iA}` with `A ∈ 𝔤`, `‖A‖ ≤ (π/2)√N·3L·α`
(`unit_axial_gauge`), and `𝐕` is a perturbation of `V` on the bonds of `B¹(c)` (`unit_perturbed_bondHyp`). -/
theorem um_bondHyp (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) {rM : ℝ} (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4) (V : Config N n)
      (X : Form1 N n) (α ξ : ℝ), IsGField G V →
      (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
        z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V μ' ν' z : GLN) : Mat) - 1) ≤ α) →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X ν z ∈ G.lieC ∧ ‖X ν z‖ ≤ ξ) →
      0 ≤ α → 0 ≤ ξ → α + ξ ≤ c →
      ∃ A : Form1 N n,
        (∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ r0 h rM ^ 2 / (64 * Lr h ^ 3) ∧
          (V.gauge (axialU V y h)) ν z = expU (Complex.I • A ν z)) ∧
        (∀ z, InBc y h μ z → axialU V y h z ∈ G.carrier) ∧ axialU V y h y = 1 ∧
        (∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ ≤ 1 / 10) ∧
        BondHyp G h rM y μ (moveC V X) (axialU V y h) (psiForm y h μ (axialU V y h) A X) := by
  have hLI := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨rA, hrA, hax⟩ := unit_axial_gauge G hGc
  have hr := r0_pos (h := h) hrM
  have hL := Lr_pos h
  set K : ℝ := Real.sqrt N * (3 * Lr h) with hK
  have hK0 : 0 ≤ K := by positivity
  set a : ℝ := r0 h rM ^ 2 / (64 * Lr h ^ 3) with ha
  set b : ℝ := r0 h rM ^ 2 / (128 * Lr h ^ 3) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  refine ⟨min (rA / (K + 1)) (min (a / (2 * (K + 1))) b),
    lt_min (by positivity) (lt_min (by positivity) hb0), ?_⟩
  intro n _ hn y μ V X α ξ hV hP hX hα hξ hsmall
  have s1 : α ≤ rA / (K + 1) := by
    have := hsmall.trans (min_le_left _ _); linarith
  have s2 : α ≤ a / (2 * (K + 1)) := by
    have := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have s3 : ξ ≤ b := by
    have := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hKα : K * α ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).1 s1
    nlinarith
  have hKα' : Real.pi / 2 * (K * α) ≤ a := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).1 s2
    have hπ := Real.pi_lt_four
    nlinarith [mul_nonneg hK0 hα]
  obtain ⟨A, hA, hu, hu0, -⟩ := hax V hV y μ α hn hα
    (fun μ' ν' x hx => hP μ' ν' x (inBc_deltaP hx.1) (inBc_deltaP hx.2.1) (inBc_deltaP hx.2.2.1)
      (inBc_deltaP hx.2.2.2)) hKα
  have hA' : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ a ∧
      (V.gauge (axialU V y h)) ν z = expU (Complex.I • A ν z) := fun ν z hz =>
    ⟨(hA ν z hz).1, (hA ν z hz).2.1.trans hKα', (hA ν z hz).2.2⟩
  have hs1 : a ≤ 1 / 2 ^ 14 := s_small hrM
  have hab : b = a / 2 := by rw [ha, hb]; field_simp; ring
  have hXb : ∀ ν z, BondBc y h μ ν z → X ν z ∈ G.lieC ∧ ‖X ν z‖ ≤ a / 2 := fun ν z hz =>
    ⟨(hX ν z (inBc_deltaP hz.1) (inBc_deltaP hz.2)).1,
      ((hX ν z (inBc_deltaP hz.1) (inBc_deltaP hz.2)).2.trans s3).trans (le_of_eq hab)⟩
  have hsum : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ ≤ 1 / 10 := fun ν z hz => by
    have := (hXb ν z hz).2; have := (hA' ν z hz).2.1; linarith
  have hAdX : ∀ ν z, BondBc y h μ ν z → ‖Ad (axialU V y h z) (X ν z)‖ = ‖X ν z‖ := fun ν z hz =>
    GaugeGroup.opNorm_Ad (hu z hz.1) _
  refine ⟨A, hA', hu, hu0, hsum, by omega, hu, hu0, fun ν z hz => ?_, ?_, fun ν z hz => ?_⟩
  · rw [psiForm_of_bond hz]
    exact psi_mem hLI (CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hu z hz.1) (hXb ν z hz).1)
      (GaugeGroup.lie_subset_lieC (hA' ν z hz).1) (by
        rw [hAdX ν z hz]; have := (hXb ν z hz).2; have := (hA' ν z hz).2.1; linarith)
  · have htwo : 2 * a = r0 h rM ^ 2 / (32 * Lr h ^ 3) := by rw [ha]; field_simp; ring
    rw [← htwo]
    refine normC_le_of_bonds (by positivity) fun ν z hz => ?_
    rw [psiForm_of_bond hz]
    exact psi_small_bound ha0.le hs1 (by rw [hAdX ν z hz]; exact (hXb ν z hz).2) (hA' ν z hz).2.1
  · rw [psiForm_of_bond hz]
    exact gauge_perturb rfl (hA' ν z hz).2.2
      (by rw [hAdX ν z hz]; linarith [hsum ν z hz, log_two_gt_eighth])

/-- **`X' ↦ Ψ(Ad_uX', A)` is holomorphic** at `X` when the exponents at `X` are within the domain of `Ψ` on the
bonds of `B¹(c)` (`analyticOnNhd_psi`). -/
lemma psiForm_analyticAt {G : GaugeGroup N} {y : Site n} {h : ℕ} {μ : Fin 4} {u : Site n → GLN} {A X : Form1 N n}
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier)
    (hs : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ < Real.log 2) :
    AnalyticAt ℂ (psiForm y h μ u A) X := by
  classical
  refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
  by_cases hz : BondBc y h μ ν z
  · have e : (fun X' => psiForm y h μ u A X' ν z) = fun X' : Form1 N n => psi (Ad (u z) (X' ν z)) (A ν z) :=
      funext fun X' => psiForm_of_bond hz
    rw [e]
    let g (X' : Form1 N n) : Mat × Mat := (AdL (u z) (X' ν z), A ν z)
    have hin : AnalyticAt ℂ g X :=
      (((AdL (u z)).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) ν))).analyticAt X).prod
        analyticAt_const
    have hmem : g X ∈ {v : Mat × Mat | ‖v.1‖ + ‖v.2‖ < Real.log 2} := by
      change ‖AdL (u z) (X ν z)‖ + ‖A ν z‖ < Real.log 2
      rw [AdL_apply, GaugeGroup.opNorm_Ad (hu z hz.1)]
      exact hs ν z hz
    have hP : AnalyticAt ℂ (fun w : Mat × Mat => psi w.1 w.2) (g X) := analyticOnNhd_psi (N := N) (g X) hmem
    have e2 : (fun X' : Form1 N n => psi (Ad (u z) (X' ν z)) (A ν z)) = fun X' => psi (g X').1 (g X').2 := by
      funext X'; simp only [g, AdL_apply]
    rw [e2]
    exact hP.comp hin
  · have e : (fun X' => psiForm y h μ u A X' ν z) = fun _ : Form1 N n => (0 : Mat) :=
      funext fun X' => by simp [psiForm, hz]
    rw [e]
    exact analyticAt_const

/-- **Near `X`, `F(e^{iX'}V; ·) = F(V_{Ψ(X')}; ·)`**: on the bonds of `B¹(c)`, `(e^{iX'}V)^u = e^{iΨ(Ad_uX', A)}`
(`gauge_perturb`) for `‖X' - X‖ < 1/10`, and `F` depends on the configuration through these bonds only
(`unitLog_reduce`). -/
lemma unitLog_moved_eventually {G : GaugeGroup N} {y : Site n} {h : ℕ} {μ : Fin 4} {u : Site n → GLN}
    {V : Config N n} {A X : Form1 N n} (hn : 4 * h + 2 ≤ n) (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier)
    (hu0 : u y = 1)
    (hV : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z))
    (hs : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ ≤ 1 / 10) :
    ∀ᶠ X' in nhds X, ∀ B' : Form1 N n,
      unitLog (moveC V X') B' y μ h = unitLog (VA u (psiForm y h μ u A X')) B' y μ h := by
  filter_upwards [Metric.ball_mem_nhds X (by norm_num : (0 : ℝ) < 1 / 10)] with X' hX' B'
  rw [Metric.mem_ball, dist_eq_norm] at hX'
  have hg : ∀ ν z, BondBc y h μ ν z →
      ((moveC V X').gauge u) ν z = expU (Complex.I • psiForm y h μ u A X' ν z) := fun ν z hz => by
    have hd : ‖X' ν z - X ν z‖ ≤ ‖X' - X‖ :=
      (norm_le_pi_norm ((X' - X) ν) z).trans (norm_le_pi_norm (X' - X) ν)
    have hXn : ‖X' ν z‖ ≤ ‖X ν z‖ + 1 / 10 := by
      have := norm_le_insert' (X' ν z) (X ν z); linarith
    rw [psiForm_of_bond hz]
    refine gauge_perturb rfl (hV ν z hz) ?_
    rw [GaugeGroup.opNorm_Ad (hu z hz.1)]
    linarith [hs ν z hz, Real.log_two_gt_d9]
  rw [unitLog_reduce hn hu0 hg B', unitLog_reduce hn hu0 (fun ν z _ => VA_gauge u _ ν z) B']

/-- `Q̃_V B = L⁻¹ D_BF(V; 0)B`. -/
lemma Qt_eq_fderiv {h : ℕ} (V : Config N n) (y : Site n) (μ : Fin 4) (B : Form1 N n) :
    Qt V y μ h B = (((2 * h + 1 : ℕ) : ℂ))⁻¹ • fderiv ℂ (fun B' => unitLog V B' y μ h) 0 B := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← LQt_gen, smul_apply, inv_smul_smul₀ hL]

/-- **Holomorphy in `(X, B)`** of `F(e^{iX}V; B)`, `Q̃`, `C̃`, and `D̃` at the moved configurations: near `X` they are
the objects at `V_{Ψ(X')} = (e^{iΨ(X')})^{u⁻¹}` (`unitLog_moved_eventually`), which are holomorphic in the exponent
(`unitLog_VA_analyticAt`, `Dt_VA_analyticAt`), and `X' ↦ Ψ(X')` is holomorphic (`psiForm_analyticAt`). -/
theorem um_joint_analytic [NeZero N] {G : GaugeGroup N} {h : ℕ} {rM : ℝ} (hrM : 0 < rM) {y : Site n} {μ : Fin 4}
    {V : Config N n} {u : Site n → GLN} {A X : Form1 N n} (hn : 4 * h + 2 ≤ n)
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier) (hu0 : u y = 1)
    (hV : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z))
    (hs : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ ≤ 1 / 10)
    (H : BondHyp G h rM y μ (moveC V X) u (psiForm y h μ u A X)) :
    (∀ B : Form1 N n, normC y h μ B < r0 h rM →
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => unitLog (moveC V p.1) p.2 y μ h) (X, B)) ∧
    (∀ B : Form1 N n, AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Qt (moveC V p.1) y μ h p.2) (X, B)) ∧
    (∀ B : Form1 N n, normC y h μ B < r0 h rM →
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Ct (moveC V p.1) p.2 y μ h) (X, B)) ∧
    (∀ B : Form1 N n, normC y h μ B < a7 h rM →
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (moveC V p.1) y μ h (a7 h rM) p.2) (X, B)) := by
  obtain ⟨Ψ, hΨd⟩ : ∃ Ψ : Form1 N n → Form1 N n, Ψ = psiForm y h μ u A := ⟨_, rfl⟩
  have hΨ : AnalyticAt ℂ Ψ X := hΨd ▸
    psiForm_analyticAt hu fun ν z hz => by linarith [hs ν z hz, Real.log_two_gt_d9]
  have hev : ∀ᶠ X' in nhds X, ∀ B' : Form1 N n,
      unitLog (moveC V X') B' y μ h = unitLog (VA u (Ψ X')) B' y μ h := by
    rw [hΨd]; exact unitLog_moved_eventually hn hu hu0 hV hs
  rw [← hΨd] at H
  have hA0 : normC y h μ (Ψ X) < r0 h rM := norm_A0_lt H hrM
  have hg : ∀ B : Form1 N n, AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => (Ψ p.1, p.2)) (X, B) := fun B => by
    have h1 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Ψ p.1) (X, B) := hΨ.comp_of_eq analyticAt_fst rfl
    exact h1.prod analyticAt_snd
  have hFg : ∀ B : Form1 N n, normC y h μ B < r0 h rM →
      AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => unitLog (VA u (Ψ p.1)) p.2 y μ h) (X, B) := fun B hB => by
    have h1 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => unitLog (VA u p.1) p.2 y μ h) (Ψ X, B) :=
      unitLog_VA_analyticAt H.hn H.u0 H.u_G hrM hA0 hB
    have e : (fun p : Form1 N n × Form1 N n => unitLog (VA u (Ψ p.1)) p.2 y μ h) =
        (fun q : Form1 N n × Form1 N n => unitLog (VA u q.1) q.2 y μ h) ∘
          (fun p : Form1 N n × Form1 N n => (Ψ p.1, p.2)) := by
      funext p; simp only [Function.comp_apply]
    rw [e]
    exact AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => (Ψ p.1, p.2)) (x := (X, B)) h1 (hg B)
  have hev2 : ∀ B : Form1 N n, ∀ᶠ p in nhds ((X, B) : Form1 N n × Form1 N n), ∀ B' : Form1 N n,
      unitLog (moveC V p.1) B' y μ h = unitLog (VA u (Ψ p.1)) B' y μ h := fun B =>
    (continuousAt_fst (p := ((X, B) : Form1 N n × Form1 N n))).eventually hev
  -- the derivative in `B` at `0`, as a family in `X'`
  have hDB : ∀ B : Form1 N n, AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
      fderiv ℂ (fun b => unitLog (VA u (Ψ p.1)) b y μ h) 0 p.2) (X, B) := fun B => by
    have h1 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Ψ p.1) (X, B) := hΨ.comp_of_eq analyticAt_fst rfl
    have hd : AnalyticAt ℂ (fun A' : Form1 N n => fderiv ℂ (fun b => unitLog (VA u A') b y μ h) 0) (Ψ X) :=
      dF_VA_analyticAt H.hn H.u0 H.u_G hrM hA0
    have hL : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n =>
        fderiv ℂ (fun b => unitLog (VA u (Ψ p.1)) b y μ h) 0) (X, B) :=
      AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => Ψ p.1) (x := (X, B)) hd h1
    exact SFAnalytic.clm_apply_analyticAt (v := fun p : Form1 N n × Form1 N n => p.2) hL analyticAt_snd
  have hfd : ∀ B : Form1 N n, ∀ᶠ p in nhds ((X, B) : Form1 N n × Form1 N n),
      fderiv ℂ (fun b => unitLog (VA u (Ψ p.1)) b y μ h) 0 p.2 =
        fderiv ℂ (fun b => unitLog (moveC V p.1) b y μ h) 0 p.2 := fun B =>
    (hev2 B).mono fun p hp => by
      have e : (fun b => unitLog (moveC V p.1) b y μ h) = fun b => unitLog (VA u (Ψ p.1)) b y μ h :=
        funext hp
      rw [e]
  refine ⟨fun B hB => (hFg B hB).congr ((hev2 B).mono fun p hp => (hp p.2).symm),
    fun B => ?_, fun B hB => ?_, fun B hB => ?_⟩
  · refine ((hDB B).fun_const_smul (c := (((2 * h + 1 : ℕ) : ℂ))⁻¹)).congr ((hfd B).mono fun p hp => ?_)
    simp only
    rw [hp, Qt_eq_fderiv]
  · refine ((hFg B hB).sub (hDB B)).congr ((hev2 B).and (hfd B) |>.mono fun p hp => ?_)
    show unitLog (VA u (Ψ p.1)) p.2 y μ h - fderiv ℂ (fun b => unitLog (VA u (Ψ p.1)) b y μ h) 0 p.2 =
      Ct (moveC V p.1) p.2 y μ h
    rw [Ct_gen, hp.1 p.2, ← hp.2]
  · have h1 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (VA u p.1) y μ h (a7 h rM) p.2) (Ψ X, B) :=
      Dt_VA_analyticAt hrM H.toVA hB
    have hDt : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (VA u (Ψ p.1)) y μ h (a7 h rM) p.2) (X, B) :=
      AnalyticAt.comp (f := fun p : Form1 N n × Form1 N n => (Ψ p.1, p.2)) (x := (X, B)) h1 (hg B)
    refine hDt.congr ((hev2 B).mono fun p hp => ?_)
    exact (Dt_congr hp _ p.2).symm

open Classical in
/-- The gauge transformation `u` on `B¹(c)`, extended by `id` to the other sites. -/
def gaugeExt (y : Site n) (h : ℕ) (μ : Fin 4) (u : Site n → GLN) : Site n → GLN :=
  fun z => if InBc y h μ z then u z else 1

/-- The block `B¹(c')` of either end `c' ∈ {c₋, c₊}` lies in `B¹(c)`. -/
lemma bm_inBc {h : ℕ} (hn : 4 * h + 2 ≤ n) {y w z : Site n} {μ : Fin 4} (hw : w = y ∨ w = cPlus y μ h)
    (hz : Bm w h z) : InBc y h μ z := by
  rcases hw with rfl | rfl
  · exact Or.inl hz
  · exact Or.inr (bp_of_bm_plus hn hz)

/-- `‖B‖` on the bonds of `B¹(c')` is at most `‖B‖_c`. -/
lemma norm_restP_bm_le {h : ℕ} (hn : 4 * h + 2 ≤ n) {y w : Site n} {μ : Fin 4} (hw : w = y ∨ w = cPlus y μ h)
    (B : Form1 N n) : ‖restP (Bm w h) B‖ ≤ normC y h μ B := by
  refine norm_restP_le _ _ (norm_nonneg _) fun ρ z h1 h2 => ?_
  have hb : BondBc y h μ ρ z := ⟨bm_inBc hn hw h1, bm_inBc hn hw h2⟩
  rw [normC, ← restrictC_of_bond (Y := B) hb]
  exact (norm_le_pi_norm (restrictC y h μ B ρ) z).trans (norm_le_pi_norm (restrictC y h μ B) ρ)

/-- **`B̃(c', x)` at the moved configurations** (`lem:unit-maps`(ii)): `X' ↦ B̃_{e^{iX'}V}(c', x)B` is holomorphic at
`X`, and `‖B̃_{e^{iX}V}(c', x)B‖ ≤ (4h + 2¹⁶h)‖B‖_c`, for `c' ∈ {c₋, c₊}`. With the gauge `u` extended by `id`
(unitary everywhere), `(e^{iX'}V)^u = e^{iΨ(Ad_uX', A)}` on the bonds of `B¹(c')`, so `B̃` is
`Ad_{u(c')}⁻¹ D_B tFun(Ψ; 0)(Ad_uB)` (`Btil_gauge`), holomorphic in `Ψ` (`tFun_analyticAt`), and bounded by
`norm_Btil_gauged_le`. -/
theorem um_btil [NeZero N] {G : GaugeGroup N} {h : ℕ} (hh : 1 ≤ h) {y : Site n} {μ : Fin 4} {V : Config N n}
    {u : Site n → GLN} {A X : Form1 N n} (hn : 4 * h + 2 ≤ n) (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier)
    (hV : ∀ ν z, BondBc y h μ ν z → (V.gauge u) ν z = expU (Complex.I • A ν z)) {t : ℝ}
    (ht : t ≤ 1 / (2 ^ 20 * ((h : ℝ) + 1))) (hX : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ ≤ t)
    (hA : ∀ ν z, BondBc y h μ ν z → ‖A ν z‖ ≤ t) {w : Site n} (hw : w = y ∨ w = cPlus y μ h) (x : Pts h)
    (B : Form1 N n) :
    AnalyticAt ℂ (fun X' => Btil (moveC V X') w h x B) X ∧
      ‖Btil (moveC V X) w h x B‖ ≤ (4 * h + 2 ^ 16 * h) * normC y h μ B := by
  classical
  set u' := gaugeExt y h μ u with hu'd
  have hu'u : ∀ z, InBc y h μ z → u' z = u z := fun z hz => by simp [hu'd, gaugeExt, hz]
  have hu'U : ∀ z, ((u' z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => by
    by_cases hz : InBc y h μ z
    · rw [hu'u z hz]; exact G.unitary _ (hu z hz)
    · simp only [hu'd, gaugeExt, hz, ite_false, Units.val_one]; exact one_mem _
  set Aw : Form1 N n → Form1 N n := fun X' => restP (Bm w h) (psiForm y h μ u A X') with hAwd
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set r : ℝ := 1 / (2 ^ 20 * ((h : ℝ) + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 2 ^ 20 := by
    rw [hr]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have hrh : (h : ℝ) * r ≤ 1 / 2 ^ 20 := by
    rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hbond : ∀ ρ z, Bm w h z → Bm w h (z + unit n ρ) → BondBc y h μ ρ z := fun ρ z h1 h2 =>
    ⟨bm_inBc hn hw h1, bm_inBc hn hw h2⟩
  -- the gauge relation on `B¹(c')` and the size of the exponent, for `X'` near `X`
  have hpsi : ∀ X' : Form1 N n, (∀ ν z, BondBc y h μ ν z → ‖X' ν z‖ ≤ 2 * r) →
      (∀ ρ z, Bm w h z → Bm w h (z + unit n ρ) →
        (moveC V X').gauge u' ρ z = moveC (oneC (N := N)) (Aw X') ρ z) ∧ ‖Aw X'‖ ≤ 8 * r := by
    intro X' hX'
    have hs1 : 4 * r ≤ 1 / 2 ^ 14 := by linarith
    refine ⟨fun ρ z h1 h2 => ?_, norm_restP_le _ _ (by positivity) fun ρ z h1 h2 => ?_⟩
    · have hz := hbond ρ z h1 h2
      have e1 : (moveC V X').gauge u' ρ z = (moveC V X').gauge u ρ z := by
        simp only [Config.gauge, hu'u z hz.1, hu'u _ hz.2]
      have hlog : ‖Ad (u z) (X' ρ z)‖ + ‖A ρ z‖ < Real.log 2 := by
        rw [GaugeGroup.opNorm_Ad (hu z hz.1)]
        linarith [hX' ρ z hz, hA ρ z hz, Real.log_two_gt_d9]
      rw [e1, gauge_perturb rfl (hV ρ z hz) hlog]
      simp only [moveC, oneC, mul_one, hAwd, restP_apply_of _ _ h1 h2, psiForm_of_bond hz]
    · have hz := hbond ρ z h1 h2
      rw [psiForm_of_bond hz]
      have hb := psi_small_bound (X := Ad (u z) (X' ρ z)) (A := A ρ z) (s := 4 * r) (by positivity) hs1
        (by rw [GaugeGroup.opNorm_Ad (hu z hz.1)]; linarith [hX' ρ z hz]) (by linarith [hA ρ z hz])
      linarith
  have hX0 : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ ≤ 2 * r := fun ν z hz => by linarith [hX ν z hz]
  have hev : ∀ᶠ X' in nhds X, ∀ ν z, BondBc y h μ ν z → ‖X' ν z‖ ≤ 2 * r := by
    filter_upwards [Metric.ball_mem_nhds X hr0] with X' hX' ν z hz
    rw [Metric.mem_ball, dist_eq_norm] at hX'
    have hd : ‖X' ν z - X ν z‖ ≤ ‖X' - X‖ :=
      (norm_le_pi_norm ((X' - X) ν) z).trans (norm_le_pi_norm (X' - X) ν)
    have := norm_le_insert' (X' ν z) (X ν z)
    linarith [hX ν z hz]
  have hsmall : ∀ X' : Form1 N n, ‖Aw X'‖ ≤ 8 * r → 4 * h * ‖Aw X'‖ < 1 / 8192 := fun X' hA' => by
    have : 4 * (h : ℝ) * ‖Aw X'‖ ≤ 32 * ((h : ℝ) * r) := by nlinarith [norm_nonneg (Aw X')]
    linarith
  -- the formula for `B̃` near `X`
  have hform : ∀ᶠ X' in nhds X, Btil (moveC V X') w h x B =
      AdL (u' w)⁻¹ (fderiv ℂ (fun B' => tFun w h x (Aw X') B') 0 (AdF u' B)) := by
    filter_upwards [hev] with X' hX'
    rw [AdL_apply]
    exact Btil_gauge hn (moveC V X') u' hu'U w x (Aw X') (hpsi X' hX').1 (hsmall X' (hpsi X' hX').2) B
  -- holomorphy of the formula
  have hlogX : ∀ ν z, BondBc y h μ ν z → ‖X ν z‖ + ‖A ν z‖ < Real.log 2 := fun ν z hz => by
    linarith [hX0 ν z hz, hA ν z hz, Real.log_two_gt_d9]
  have hAw : AnalyticAt ℂ Aw X :=
    AnalyticAt.comp (g := ⇑(restP (N := N) (Bm w h))) (f := psiForm y h μ u A) (x := X)
      ((restP (Bm w h)).analyticAt _) (psiForm_analyticAt hu hlogX)
  have hT : AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => tFun w h x q.1 q.2) (Aw X, 0) := by
    refine tFun_analyticAt w h x (Aw X, 0) ?_
    simp only [norm_zero, add_zero]
    have := (hpsi X hX0).2
    nlinarith [norm_nonneg (Aw X)]
  have hD : AnalyticAt ℂ (fun A' : Form1 N n => fderiv ℂ (fun b => tFun w h x A' b) 0) (Aw X) :=
    SFAnalytic.analyticAt_partial_fderiv (fun q : Form1 N n × Form1 N n => tFun w h x q.1 q.2) hT
  have hD' : AnalyticAt ℂ (fun X' : Form1 N n => fderiv ℂ (fun b => tFun w h x (Aw X') b) 0) X :=
    AnalyticAt.comp (f := Aw) (x := X) hD hAw
  have hE : AnalyticAt ℂ (fun X' : Form1 N n => fderiv ℂ (fun b => tFun w h x (Aw X') b) 0 (AdF u' B)) X :=
    SFAnalytic.clm_apply_analyticAt (v := fun _ : Form1 N n => AdF u' B) hD' analyticAt_const
  have hG : AnalyticAt ℂ (fun X' : Form1 N n =>
      AdL (u' w)⁻¹ (fderiv ℂ (fun b => tFun w h x (Aw X') b) 0 (AdF u' B))) X :=
    AnalyticAt.comp (g := ⇑(AdL (u' w)⁻¹)) (f := fun X' : Form1 N n =>
      fderiv ℂ (fun b => tFun w h x (Aw X') b) 0 (AdF u' B)) (x := X) ((AdL (u' w)⁻¹).analyticAt _) hE
  refine ⟨hG.congr (hform.mono fun X' hX' => hX'.symm), ?_⟩
  -- the bound at `X`
  have hA17 : ‖Aw X‖ ≤ 1 / (2 ^ 17 * h) := by
    have h8 := (hpsi X hX0).2
    have : 8 * r ≤ 1 / (2 ^ 17 * h) := by
      rw [hr, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  exact (norm_Btil_gauged_le hh hn (moveC V X) u' hu'U w x (Aw X) (hpsi X hX0).1 hA17 B).trans
    (mul_le_mul_of_nonneg_left (norm_restP_bm_le hn hw B) (by positivity))

/-- **The box of the bond lies in `Δ'_c`**: the sites `c₋ + m`, `-h ≤ m ≤ h`, `m_μ ≤ 3h + 1`. -/
lemma boxR_deltaP {h : ℕ} {y z : Site n} {μ : Fin 4} (hz : z ∈ boxR y (loD h) (hiD h μ μ)) :
    z ∈ DeltaP y h := by
  obtain ⟨m, hm, rfl⟩ := hz
  show Blocks.dinf (ofs y m) y ≤ 3 * h + 1
  refine Finset.sup_le fun σ _ => ?_
  have hc : ((((ofs y m) σ - y σ).valMinAbs : ℤ) : ZMod n) = ((m σ : ℤ) : ZMod n) := by
    rw [ZMod.coe_valMinAbs]; simp [ofs]
  have hle := ZMod.natAbs_min_of_le_div_two n _ _ hc (ZMod.natAbs_valMinAbs_le _)
  show ((ofs y m) σ - y σ).valMinAbs.natAbs ≤ 3 * h + 1
  obtain ⟨h1, h2⟩ := hm σ
  simp only [loD, hiD, or_self] at h1 h2
  split_ifs at h2 <;> omega

/-- **The real case of `lem:unit-maps`(iv)**: at `X = 0`, for `B` with values in `𝔤`, `Q̃B`, `C̃(B)` and `B̃(c', x)B`
have values in `𝔤`. The axial gauge of `V` gives the hypothesis of `lem:unit-average-bond` with `A ∈ 𝔤` at the
number `r_M' = r_G/(16L)` (`unit_bondHyp_of_plaquettes`), where `LQt_mem_lie` and `Ct_mem_lie` apply (the objects do
not depend on `r_M`); `B̃ ∈ 𝔤` by `Btil_mem_lie` with the quotients of `quotG_small`. -/
theorem um_real (G : GaugeGroup N) (hGc : IsClosed G.mats) [NeZero N] (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4) (V : Config N n) (α : ℝ),
      IsGField G V →
      (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
        z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V μ' ν' z : GLN) : Mat) - 1) ≤ α) →
      0 ≤ α → α ≤ c → ∀ B : Form1 N n, normC y h μ B < c → (∀ ν z, B ν z ∈ G.lie) →
        Qt V y μ h B ∈ G.lie ∧ Ct V B y μ h ∈ G.lie ∧
        ∀ (y' : Site n), (y' = y ∨ y' = LatticePaths.ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) →
          ∀ x : BlockPaths.Pts h, Btil V y' h x B ∈ G.lie := by
  have hLI := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨r, hr, -, hW⟩ := log_mem_lie G hGc
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hWG hWr => (hW W hWG r hWr le_rfl).1
  obtain ⟨rA, hrA, hax⟩ := unit_axial_gauge G hGc
  obtain ⟨rB, hrB, hBt⟩ := Btil_mem_lie G hGc
  choose cqf hcqf hQf using fun μ : Fin 4 => quotG_small (N := N) (half_pos hrB) h μ
  set cq := min (min (cqf 0) (cqf 1)) (min (cqf 2) (cqf 3)) with hcq
  have hcq0 : 0 < cq := lt_min (lt_min (hcqf 0) (hcqf 1)) (lt_min (hcqf 2) (hcqf 3))
  have hcqle : ∀ μ, cq ≤ cqf μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hL := Lr_pos h
  set rM' : ℝ := r / (16 * Lr h) with hrM'
  have hrM'0 : 0 < rM' := by positivity
  have hr0 := r0_pos (h := h) hrM'0
  set K : ℝ := Real.sqrt N * (3 * Lr h) with hK
  set K' : ℝ := 224 * Real.sqrt N * Lr h ^ 4 with hK'
  refine ⟨min (min (rA / (K + 1)) (r0 h rM' ^ 2 / (K' + 1))) (min (r0 h rM') cq),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min hr0 hcq0), ?_⟩
  intro n _ hn y μ V α hV hP hα hαc B hBn hB
  have s1 : α ≤ rA / (K + 1) := hαc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : α ≤ r0 h rM' ^ 2 / (K' + 1) := hαc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : normC y h μ B < r0 h rM' := hBn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : α ≤ cq := hαc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKα : K * α ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).1 s1; nlinarith
  have hK'α : K' * α ≤ r0 h rM' ^ 2 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < K' + 1)).1 s2; nlinarith
  have hPin : ∀ μ' ν' x, PlaqIn {z | InBc y h μ z} μ' ν' x → hs (((plaq V μ' ν' x : GLN) : Mat) - 1) ≤ α :=
    fun μ' ν' x hx => hP μ' ν' x (inBc_deltaP hx.1) (inBc_deltaP hx.2.1) (inBc_deltaP hx.2.2.1)
      (inBc_deltaP hx.2.2.2)
  obtain ⟨A, hA, hu, hu0, -⟩ := hax V hV y μ α hn hα hPin hKα
  have H := unit_bondHyp_of_plaquettes (rM := rM') (by omega) hα hK'α hA hu hu0
  have hAl : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie := fun ν z hz => (hA ν z hz).1
  refine ⟨?_, Ct_mem_lie H hLI hGc hLog hrM'0 le_rfl hAl hB s3, fun y' hy' x => ?_⟩
  · have hLQ := LQt_mem_lie H hLI hGc hLog hrM'0 le_rfl hAl hB
    have hL0 : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : Qt V y μ h B = (((((2 * h + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) • (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B) := by
      rw [← inv_natCast_eq, smul_smul, inv_mul_cancel₀ hL0, one_smul]
    rw [e]
    exact G.smul_mem_lie hLQ _
  · have hq : ∀ (b : Bool) (x : Pts h) (i : Fin (nG h x)),
        ‖((quotG V (ofs y (endW h μ b)) h x i : GLN) : Mat) - 1‖ ≤ rB / 2 :=
      hQf μ V hV.gauge hn y α hα (s4.trans (hcqle μ)) fun μ' ν' z hz =>
        hP μ' ν' z (boxR_deltaP hz.1) (boxR_deltaP hz.2.1) (boxR_deltaP hz.2.2.1) (boxR_deltaP hz.2.2.2)
    rcases hy' with rfl | rfl
    · refine hBt V hV y' x B hB fun i => ?_
      have := hq false x i
      simp only [endW, Bool.false_eq_true, ite_false, ofs_zero] at this
      linarith
    · refine hBt V hV _ x B hB fun i => ?_
      have := hq true x i
      simp only [endW, ite_true] at this
      linarith

/-! ### Covariance under complex gauge transformations (`lem:unit-maps`(iv)) -/

/-- **`F` is covariant**: if `V''` agrees with `V^w` on the bonds of `B¹(c)`, then
`F(V''; Ad_wB) = Ad_{w(c₋)}F(V; B)`, for every invertible `w` (`avgM_gauge`, `LogM_conj`). -/
lemma unitLog_cov {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V'' : Config N n}
    {w : Site n → GLN} (hVV : ∀ ν z, BondBc y h μ ν z → (V.gauge w) ν z = V'' ν z) (B : Form1 N n) :
    unitLog V'' (AdF w B) y μ h = Ad (w y) (unitLog V B y μ h) := by
  rw [← unitLog_local hn hVV (AdF w B)]
  unfold unitLog
  rw [moveC_gauge, avgM_gauge, avgM_gauge]
  have eU : (w y * avgM (moveC V B) y μ h * (w (cPlus y μ h))⁻¹ *
      (w y * avgM V y μ h * (w (cPlus y μ h))⁻¹)⁻¹ : GLN) =
      w y * (avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹) * (w y)⁻¹ := by group
  rw [eU, show ((w y * (avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹) * (w y)⁻¹ : GLN) : Mat) =
      Ad (w y) (((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN)) : Mat) by simp only [Ad, Units.val_mul],
    CoreLean.LogM_Ad, Ad_smul]

/-- **`L·Q̃` and `C̃` are covariant** (from `unitLog_cov` by differentiation at `0`). -/
lemma LQt_Ct_cov {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V'' : Config N n}
    {w : Site n → GLN} (hVV : ∀ ν z, BondBc y h μ ν z → (V.gauge w) ν z = V'' ν z)
    (hd : DifferentiableAt ℂ (fun B => unitLog V B y μ h) 0)
    (hd'' : DifferentiableAt ℂ (fun B => unitLog V'' B y μ h) 0) (B : Form1 N n) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V'' y μ h (AdF w B) = Ad (w y) (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B) ∧
      Ct V'' (AdF w B) y μ h = Ad (w y) (Ct V B y μ h) := by
  have hfun : (fun B => unitLog V'' B y μ h) ∘ (AdFL w) = (AdL (w y)) ∘ (fun B => unitLog V B y μ h) := by
    funext B; simp only [Function.comp_apply, AdFL_apply, AdL_apply, unitLog_cov hn hVV B]
  have h0 : AdFL w (0 : Form1 N n) = 0 := map_zero _
  have hl : fderiv ℂ ((fun B => unitLog V'' B y μ h) ∘ (AdFL w)) 0 =
      (fderiv ℂ (fun B => unitLog V'' B y μ h) 0).comp (AdFL w) := by
    have hd0 : HasFDerivAt (fun B => unitLog V'' B y μ h) (fderiv ℂ (fun B => unitLog V'' B y μ h) 0)
        (AdFL w 0) := by rw [h0]; exact hd''.hasFDerivAt
    exact (hd0.comp (0 : Form1 N n) (AdFL w).hasFDerivAt).fderiv
  have hr : fderiv ℂ ((AdL (w y)) ∘ (fun B => unitLog V B y μ h)) 0 =
      (AdL (w y)).comp (fderiv ℂ (fun B => unitLog V B y μ h) 0) :=
    ((AdL (w y)).hasFDerivAt.comp (0 : Form1 N n) hd.hasFDerivAt).fderiv
  have hQ : ((2 * h + 1 : ℕ) : ℂ) • Qt V'' y μ h (AdF w B) = Ad (w y) (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B) := by
    have e := congrArg (fun T => T B) (hl.symm.trans ((congrArg (fderiv ℂ · 0) hfun).trans hr))
    simp only [ContinuousLinearMap.comp_apply, AdFL_apply, AdL_apply] at e
    rw [← smul_apply, LQt_gen, e, ← LQt_gen, smul_apply]
  refine ⟨hQ, ?_⟩
  rw [Ct, Ct, unitLog_cov hn hVV B, hQ, Ad_sub]

/-- `B ↦ (1/i)Log(𝐔_B(c', x)𝐔(c', x)⁻¹)` is differentiable at `0` where the transports from `c'` are good. -/
lemma bFun_differentiableAt {h : ℕ} {V : Config N n} {w : Site n} (hg : GoodAt V w h) (x : Pts h) :
    DifferentiableAt ℂ (bFun V w h x) 0 := by
  have hT : AnalyticAt ℂ (fun B => ((RelativeAverage.trans (moveC V B) w h x : GLN) : Mat)) 0 :=
    trans_moveC_analyticAt (B₀ := 0) (by rw [moveC_zero]; exact hg) x
  have hF : AnalyticAt ℂ (fun B : Form1 N n => ((RelativeAverage.trans (moveC V B) w h x : GLN) : Mat) *
      (((RelativeAverage.trans V w h x)⁻¹ : GLN) : Mat)) 0 := hT.mul analyticAt_const
  have hone : ((RelativeAverage.trans (moveC V 0) w h x : GLN) : Mat) *
      (((RelativeAverage.trans V w h x)⁻¹ : GLN) : Mat) = 1 := by
    rw [moveC_zero, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hlog : AnalyticAt ℂ (LogM (N := N)) (((RelativeAverage.trans (moveC V 0) w h x : GLN) : Mat) *
      (((RelativeAverage.trans V w h x)⁻¹ : GLN) : Mat)) := by
    refine analyticOnNhd_LogM _ ?_
    rw [Set.mem_ofPred_eq, hone, sub_self, norm_zero]; exact one_pos
  have e : bFun V w h x = fun B : Form1 N n => (1 / Complex.I : ℂ) • LogM
      (((RelativeAverage.trans (moveC V B) w h x : GLN) : Mat) * (((RelativeAverage.trans V w h x)⁻¹ : GLN) : Mat)) := by
    funext B; simp only [bFun, Units.val_mul]
  rw [e]
  exact ((hlog.comp_of_eq hF rfl).fun_const_smul (c := (1 / Complex.I : ℂ))).differentiableAt

/-- The good conditions give the chart of the mean transports. -/
lemma chart_of_goodAt {h : ℕ} {V : Config N n} {w : Site n} (hg : GoodAt V w h) :
    RelativeAverage.MeanTransportChartAt V w h := fun x i =>
  ⟨hg.1 x i, (hg.expsG_le x i).trans (by norm_num)⟩

/-- **`B̃` is covariant**: if `V''` agrees with `V^w` on the bonds of `B¹(c')` and the transports from `c'` are good
at `V` and at `V''`, then `B̃_{V''}(c', x)(Ad_wB) = Ad_{w(c')}B̃_V(c', x)B`. Near `B = 0` the transports of `𝐔_B` and
of `(𝐔_B)^w` are in their charts (`eventually_goodAt`), where the mean transport is covariant
(`trans_gauge_on_chart`); the derivatives at `0` agree. -/
lemma btil_cov {h : ℕ} (hn : 4 * h + 2 ≤ n) {w' : Site n} {V V'' : Config N n} {w : Site n → GLN}
    (hVV : ∀ ν z, Bm w' h z → Bm w' h (z + unit n ν) → (V.gauge w) ν z = V'' ν z)
    (hg : GoodAt V w' h) (hg'' : GoodAt V'' w' h) (x : Pts h) (B : Form1 N n) :
    Btil V'' w' h x (AdF w B) = Ad (w w') (Btil V w' h x B) := by
  have h0 : AdFL w (0 : Form1 N n) = 0 := map_zero _
  -- the configurations agree on the block after the move
  have hmove : ∀ B' : Form1 N n, ∀ ν z, Bm w' h z → Bm w' h (z + unit n ν) →
      ((moveC V B').gauge w) ν z = moveC V'' (AdF w B') ν z := fun B' ν z h1 h2 => by
    rw [← moveC_gauge]; simp only [moveC, hVV ν z h1 h2]
  have hev2 : ∀ᶠ B' in nhds (0 : Form1 N n), GoodAt (moveC V'' (AdFL w B')) w' h := by
    have ht : Filter.Tendsto (AdFL w) (nhds 0) (nhds 0) := by
      have := (AdFL w).continuous.tendsto (0 : Form1 N n); rwa [h0] at this
    exact ht.eventually (eventually_goodAt hg'')
  have heq : ∀ᶠ B' in nhds (0 : Form1 N n),
      bFun V'' w' h x (AdFL w B') = AdL (w w') (bFun V w' h x B') := by
    filter_upwards [eventually_goodAt hg, hev2] with B' h1 h2
    have hc1 : RelativeAverage.MeanTransportChartAt (moveC V B') w' h := chart_of_goodAt h1
    have hc2 : RelativeAverage.MeanTransportChartAt ((moveC V B').gauge w) w' h :=
      chart_of_goodAt ((goodAt_local (by omega) (hmove B')).2 h2)
    have hc3 : RelativeAverage.MeanTransportChartAt V w' h := chart_of_goodAt hg
    have hc4 : RelativeAverage.MeanTransportChartAt (V.gauge w) w' h :=
      chart_of_goodAt ((goodAt_local (by omega) hVV).2 hg'')
    have t1 : RelativeAverage.trans (moveC V'' (AdF w B')) w' h x =
        w w' * RelativeAverage.trans (moveC V B') w' h x * (w (ofs w' (offP h x)))⁻¹ := by
      rw [← RelativeAverage.trans_gauge_on_chart _ w w' h hc1 hc2 x]
      exact (trans_local (by omega) (hmove B') x).symm
    have t0 : RelativeAverage.trans V'' w' h x =
        w w' * RelativeAverage.trans V w' h x * (w (ofs w' (offP h x)))⁻¹ := by
      rw [← RelativeAverage.trans_gauge_on_chart _ w w' h hc3 hc4 x]
      exact (trans_local (by omega) hVV x).symm
    simp only [bFun, AdFL_apply, AdL_apply, t1, t0]
    have eU : (w w' * RelativeAverage.trans (moveC V B') w' h x * (w (ofs w' (offP h x)))⁻¹ *
        (w w' * RelativeAverage.trans V w' h x * (w (ofs w' (offP h x)))⁻¹)⁻¹ : GLN) =
        w w' * (RelativeAverage.trans (moveC V B') w' h x * (RelativeAverage.trans V w' h x)⁻¹) * (w w')⁻¹ := by
      group
    rw [eU, show ((w w' * (RelativeAverage.trans (moveC V B') w' h x * (RelativeAverage.trans V w' h x)⁻¹) *
        (w w')⁻¹ : GLN) : Mat) = Ad (w w') (((RelativeAverage.trans (moveC V B') w' h x *
          (RelativeAverage.trans V w' h x)⁻¹ : GLN)) : Mat) by simp only [Ad, Units.val_mul],
      CoreLean.LogM_Ad, Ad_smul]
  have hl : fderiv ℂ ((bFun V'' w' h x) ∘ (AdFL w)) 0 = (fderiv ℂ (bFun V'' w' h x) 0).comp (AdFL w) := by
    have hd0 : HasFDerivAt (bFun V'' w' h x) (fderiv ℂ (bFun V'' w' h x) 0) (AdFL w 0) := by
      rw [h0]; exact (bFun_differentiableAt hg'' x).hasFDerivAt
    exact (hd0.comp (0 : Form1 N n) (AdFL w).hasFDerivAt).fderiv
  have hr : fderiv ℂ ((AdL (w w')) ∘ (bFun V w' h x)) 0 = (AdL (w w')).comp (fderiv ℂ (bFun V w' h x) 0) :=
    ((AdL (w w')).hasFDerivAt.comp (0 : Form1 N n) (bFun_differentiableAt hg x).hasFDerivAt).fderiv
  have hm : fderiv ℂ ((bFun V'' w' h x) ∘ (AdFL w)) 0 = fderiv ℂ ((AdL (w w')) ∘ (bFun V w' h x)) 0 :=
    Filter.EventuallyEq.fderiv_eq heq
  have e := congrArg (fun T => T B) (hl.symm.trans (hm.trans hr))
  simp only [ContinuousLinearMap.comp_apply, AdFL_apply, AdL_apply] at e
  rw [Btil_eq_fderiv_bFun, Btil_eq_fderiv_bFun, e]

omit [NeZero n] in
/-- The size `r₀²/(64L³)` of the axial exponent is at most `2⁻²⁰/(h + 1)`. -/
lemma a_le_t0 (h : ℕ) {rM : ℝ} (hrM : 0 < rM) :
    r0 h rM ^ 2 / (64 * Lr h ^ 3) ≤ 1 / (2 ^ 20 * ((h : ℝ) + 1)) := by
  have hL1 := Lr_ge_one h
  have hr := r0_pos (h := h) hrM
  have hLh : (h : ℝ) + 1 ≤ Lr h := by simp only [Lr]; push_cast; linarith
  have hA : (h : ℝ) + 1 ≤ Lr h ^ 2 := hLh.trans (le_self_pow₀ hL1 two_ne_zero)
  have hrL := Lr_mul_r0 h rM
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL1
  calc r0 h rM ^ 2 * (2 ^ 20 * ((h : ℝ) + 1)) ≤ r0 h rM ^ 2 * (2 ^ 20 * Lr h ^ 2) := by gcongr
    _ = 2 ^ 20 * (Lr h * r0 h rM) ^ 2 := by ring
    _ ≤ 2 ^ 20 * (1 / 256) ^ 2 := by gcongr
    _ ≤ 1 * (64 * Lr h ^ 3) := by nlinarith

/-- **`lem:unit-maps`** (core l. 10568), for a closed gauge group `G ⊆ U(N)`. From the hypothesis of
`lem:unit-average-bond` at `𝐕 = e^{iX}V` (`um_bondHyp`, in the axial gauge of `V`): (i) and (iii) by the bond
analysis (`q_unit`, `LQt_bound`, `Ct2_bound`, `Ct_bound`, `Ct_lipschitz`, `fixed_exists`, `Dt_spec`, `Dt_bound`,
`Dt_secondPart`) and the holomorphy in `(X, B)` (`um_joint_analytic`); (ii) by `Btil_restP` and `um_btil`; (iv) by
`LQt_Ct_cov` and `btil_cov`, the transports from `c₋` and `c₊` being good at `𝐕` and at `e^{iX'}V'`
(`core_good`), and by `um_real` at `X = 0`. The constants: `C_um = 1/r₀ + 8/r₀² + 4h + 2¹⁶h`. -/
theorem unitMaps [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) : UnitMapsStatement G := by
  intro h rM hL28 hrM
  have hh : 1 ≤ h := by omega
  obtain ⟨cb, hcb, hBH⟩ := um_bondHyp G hGc h hrM
  obtain ⟨cr, hcr, hR⟩ := um_real G hGc h
  choose cgf hcgf hcg using fun μ : Fin 4 => core_good (N := N) h μ
  set cg := min (min (cgf 0) (cgf 1)) (min (cgf 2) (cgf 3)) with hcgd
  have hcg0 : 0 < cg := lt_min (lt_min (hcgf 0) (hcgf 1)) (lt_min (hcgf 2) (hcgf 3))
  have hcgle : ∀ μ, cg ≤ cgf μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hr := r0_pos (h := h) hrM
  set t0 : ℝ := 1 / (2 ^ 20 * ((h : ℝ) + 1)) with ht0d
  have ht0 : 0 < t0 := by positivity
  set Cum : ℝ := 1 / r0 h rM + 8 / r0 h rM ^ 2 + (4 * h + 2 ^ 16 * h) with hCum
  have hp1 : (0 : ℝ) ≤ 1 / r0 h rM := by positivity
  have hp2 : (0 : ℝ) ≤ 8 / r0 h rM ^ 2 := by positivity
  have hp3 : (0 : ℝ) ≤ 4 * h + 2 ^ 16 * h := by positivity
  have hC1 : 1 / r0 h rM ≤ Cum := by linarith
  have hC2 : 8 / r0 h rM ^ 2 ≤ Cum := by linarith
  have hC3 : (4 * h + 2 ^ 16 * h : ℝ) ≤ Cum := by linarith
  refine ⟨min (min cb cr) (min cg (min t0 (r0 h rM))), Cum,
    lt_min (lt_min hcb hcr) (lt_min hcg0 (lt_min ht0 hr)), by positivity, ?_⟩
  intro n _ hn y μ V X α ξ hV hP hX hα hξ hsmall Vb
  have sb : α + ξ ≤ cb := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have sr : α + ξ ≤ cr := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have sg : α + ξ ≤ cg := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have st : α + ξ ≤ t0 := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have s0 : α + ξ ≤ r0 h rM :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcum_b : min (min cb cr) (min cg (min t0 (r0 h rM))) ≤ cb := (min_le_left _ _).trans (min_le_left _ _)
  have hcum_r : min (min cb cr) (min cg (min t0 (r0 h rM))) ≤ cr := (min_le_left _ _).trans (min_le_right _ _)
  have hcum_0 : min (min cb cr) (min cg (min t0 (r0 h rM))) ≤ r0 h rM :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hn4 : 4 * h + 4 ≤ n := by omega
  have hn2 : 4 * h + 2 ≤ n := by omega
  obtain ⟨A, hA, hu, hu0, hsum, H⟩ := hBH hn4 y μ V X α ξ hV hP hX hα hξ sb
  have hJ := um_joint_analytic hrM hn2 hu hu0 (fun ν z hz => (hA ν z hz).2.2) hsum H
  have h0 : normC y h μ (0 : Form1 N n) < r0 h rM := by rw [normC_zero]; exact hr
  -- the transports from both ends are good at the moved configurations
  have hgood : ∀ (V₁ : Config N n) (X₁ : Form1 N n) (α₁ ξ₁ : ℝ), IsGField G V₁ →
      (∀ μ' ν' z, z ∈ DeltaP y h → z + unit n μ' ∈ DeltaP y h → z + unit n ν' ∈ DeltaP y h →
        z + unit n μ' + unit n ν' ∈ DeltaP y h → hs (((plaq V₁ μ' ν' z : GLN) : Mat) - 1) ≤ α₁) →
      (∀ ν z, z ∈ DeltaP y h → z + unit n ν ∈ DeltaP y h → X₁ ν z ∈ G.lieC ∧ ‖X₁ ν z‖ ≤ ξ₁) →
      0 ≤ α₁ → 0 ≤ ξ₁ → α₁ + ξ₁ ≤ cg →
      GoodAt (moveC V₁ X₁) y h ∧ GoodAt (moveC V₁ X₁) (cPlus y μ h) h := by
    intro V₁ X₁ α₁ ξ₁ hV₁ hP₁ hX₁ hα₁ hξ₁ hs₁
    have hc := hcg μ V₁ hV₁.gauge hn4 y α₁ ξ₁ hα₁ hξ₁ (by linarith [hcgle μ]) (by linarith [hcgle μ])
      (fun μ' ν' z hz => hP₁ μ' ν' z (boxR_deltaP hz.1) (boxR_deltaP hz.2.1) (boxR_deltaP hz.2.2.1)
        (boxR_deltaP hz.2.2.2)) X₁ (fun ρ z hz => (hX₁ ρ z (inBc_deltaP hz.1) (inBc_deltaP hz.2)).2)
    exact ⟨hc.1, hc.2.1⟩
  have hd : DifferentiableAt ℂ (fun B => unitLog Vb B y μ h) 0 :=
    (unitLog_analyticOn H hrM 0 h0).differentiableAt
  refine ⟨q_unit H hrM, fun B hBc => ⟨?_, ?_, hJ.2.1 B, hJ.2.2.1 B (hBc.trans_le hcum_0)⟩, ?_, ?_, ?_, ?_,
    ?_, fun B hB => hJ.2.2.2 B hB, ?_, ?_⟩
  -- (i)
  · refine (LQt_bound H hrM B).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)
  · refine (Ct2_bound H hrM B).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
  · rw [Ct, unitLog_zero, map_zero, smul_zero, sub_zero]
  · have e : (fun B => Ct Vb B y μ h) =
        fun B => unitLog Vb B y μ h - fderiv ℂ (fun B => unitLog Vb B y μ h) 0 B := funext (Ct_gen Vb)
    rw [e, fderiv_fun_sub hd (fderiv ℂ (fun B => unitLog Vb B y μ h) 0).differentiableAt,
      ContinuousLinearMap.fderiv, sub_self]
  -- (ii)
  · intro y' hy' x B hBc
    have hb := um_btil hh hn2 hu (fun ν z hz => (hA ν z hz).2.2) (t := t0) le_rfl
      (fun ν z hz => (hX ν z (inBc_deltaP hz.1) (inBc_deltaP hz.2)).2.trans (by linarith))
      (fun ν z hz => (hA ν z hz).2.1.trans (a_le_t0 h hrM)) hy' x B
    exact ⟨Btil_restP hn2 Vb y' x B, hb.1, hb.2.trans (mul_le_mul_of_nonneg_right hC3 (norm_nonneg _))⟩
  -- (iii)
  · intro B B' hB hB'
    exact ⟨Ct_bound H hrM B (by linarith), Ct_lipschitz H hrM B B' hB hB'⟩
  · intro B hB
    obtain ⟨hD1, hD2⟩ := Dt_spec H hrM B hB
    exact ⟨hD1, hD2, fun z hz hzeq => (fixed_exists H hrM B hB).1.unique ⟨hz, hzeq⟩ ⟨hD1, hD2⟩,
      Dt_bound H hrM B hB, Dt_secondPart H hrM B⟩
  -- (iv)
  · intro w V' X' α' ξ' hV' hP' hX' hα' hξ' hs' hgw B hBc
    obtain ⟨A', -, -, -, -, H'⟩ := hBH hn4 y μ V' X' α' ξ' hV' hP' hX' hα' hξ' (hs'.trans hcum_b)
    have hd'' : DifferentiableAt ℂ (fun B => unitLog (moveC V' X') B y μ h) 0 :=
      (unitLog_analyticOn H' hrM 0 h0).differentiableAt
    have hVV : ∀ ν z, BondBc y h μ ν z → (Vb.gauge w) ν z = moveC V' X' ν z := fun ν z hz =>
      hgw ν z (inBc_deltaP hz.1) (inBc_deltaP hz.2)
    have hc := LQt_Ct_cov hn2 hVV hd hd'' B
    have hL0 : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hg1 := hgood V X α ξ hV hP hX hα hξ sg
    have hg2 := hgood V' X' α' ξ' hV' hP' hX' hα' hξ' (hs'.trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    refine ⟨?_, hc.2, fun y' hy' x => ?_⟩
    · refine smul_right_injective _ hL0 ?_
      simp only
      rw [hc.1, Ad_smul]
    · have hVV' : ∀ ν z, Bm y' h z → Bm y' h (z + unit n ν) → (Vb.gauge w) ν z = moveC V' X' ν z :=
        fun ν z h1 h2 => hgw ν z (inBc_deltaP (bm_inBc hn2 hy' h1)) (inBc_deltaP (bm_inBc hn2 hy' h2))
      rcases hy' with rfl | rfl
      · exact btil_cov hn2 hVV' hg1.1 hg2.1 x B
      · exact btil_cov hn2 hVV' hg1.2 hg2.2 x B
  -- the real case
  · intro B hBc hBl _
    exact hR hn4 y μ V α hV hP hα (by linarith) B (hBc.trans_le hcum_r) hBl

end RetainedUnit
end CoreLean
