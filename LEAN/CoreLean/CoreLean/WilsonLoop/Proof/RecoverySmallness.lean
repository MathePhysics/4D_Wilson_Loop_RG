module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.RecoveryLogBounds
public import CoreLean.WilsonLoop.Proof.WeightedAmplitudes

/-!
# The logarithms of the recovery are principal at small coupling

The recovery of the step factor ([WL], the paragraphs before `eq:recover-step`) takes two principal
logarithms: that of the limit of the square ratios, whose exponent is `d (S_v + S_w)` with
`d = L⁴ M R_{j-1}`, and that of `D_{m+1} / D_m^L` on the winding circuits, whose exponent is
`E_{m+1} - L E_m`.  They are principal when two explicit numbers, linear in the amplitudes `𝔞_j` and
`𝔢̄(g_j)` with coefficients growing as powers of `R_j`, are below `π` and `π / (L + 1)`.  This file
proves both inequalities at the steps of every history whose reference coupling is small.

The constants in these numbers depend on the representation constant `c_𝒞`, and [WL] meets such
conditions by the choice of `γ_q`, not of `γ` (`app:constants`).  So the threshold is one on the
reference coupling `ĝ_j` of the step.

## Main statements

* `PreCouplingConstants.eventually_ref_recovery_log_bounds`: both inequalities, at the steps
  `1 ≤ j ≤ k` with `ĝ_j` small, for every history of every tube setting and every admissible `γ`.
* `PreCouplingConstants.exists_stoppingCouplingBound_recovery_log_bounds`: one bound `γ_♯(c_𝒞)` on
  `ĝ_j` for constants nondecreasing in `c_𝒞`.
* `PreCouplingConstants.eventually_recovery_log_bounds`: both inequalities at all the steps for
  small `γ`, for constants independent of the representation.
* `PreCouplingConstants.eventually_ref_R_pow_mul_amplitudes_lt`: `R_j^n 𝔞_j < ε` and
  `R_j^n 𝔢̄(g_j) < ε` at the steps with `ĝ_j` small.

## Implementation notes

The two inequalities have the form of the hypotheses `hπ` of
`LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled` and
`LoopFunctional.norm_circuitValue_lt_of_flatRemainder`.  Nothing is proved here on the root bounds
of the gases or on the remainders of the flat part, which those theorems assume.

The cube size in `d` is that of the step `j - 1`, and the amplitudes are those of the step `j`.  The
two scales are compared by `M R_{j-1} ≤ L M R_j`.

## References

* [WL] `lem:root-bound`, `lem:coefficients`, `prop:r-flat-part`, `eq:operation-root`,
  `eq:recover-step`, `eq:step-remainder`, `def:dressed-loop`, `app:constants`.
-/

public section

open Filter
open scoped NNReal Topology

namespace CoreLean.WilsonLoop

/-- The unit `d = L⁴ M R_j` of the squares of the step `j + 1` is at most `L⁵ M R_{j+1}`
([WL], the paragraph before `eq:recover-step`; Core `def:parameters`). -/
theorem ParameterConstants.TubeSetting.squareUnit_succ_le {L : ℕ} {PC : ParameterConstants L}
    (S : PC.TubeSetting) {j : ℕ} (hj : j + 1 ≤ S.k) :
    PC.squareUnit S.tube S.K (j + 1) ≤ L ^ 5 * L ^ PC.m * S.cubeSystem.R (j + 1) := by
  have h := S.cubeSystem.M_mul_R_le_L_mul_M_mul_R_succ_nat hj
  rw [S.cubeSystem_L, CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM] at h
  rw [ParameterConstants.squareUnit_succ rfl rfl, CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM]
  calc _ = L ^ 4 * (L ^ PC.m * S.cubeSystem.R j) := by ring
    _ ≤ L ^ 4 * (L * L ^ PC.m * S.cubeSystem.R (j + 1)) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- The number of the square test, from bounds of `R 𝔞` and `R 𝔢̄`. -/
private theorem square_number_le {d D R a e U V ε : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hdR : d ≤ D * R) (ha : 0 ≤ a) (he : 0 ≤ e) (hRa : R * a ≤ ε) (hRe : R * e ≤ ε) :
    d * (4 * (U * a + V * e)) ≤ 4 * D * (|U| + |V|) * ε := by
  calc d * (4 * (U * a + V * e)) ≤ d * (4 * (|U| * a + |V| * e)) := by
        gcongr <;> exact le_abs_self _
    _ ≤ D * R * (4 * (|U| * a + |V| * e)) := by gcongr
    _ = 4 * D * (|U| * (R * a) + |V| * (R * e)) := by ring
    _ ≤ 4 * D * (|U| * ε + |V| * ε) := by gcongr
    _ = _ := by ring

/-- The number of the circuit test, from bounds of `𝔞` and `R² 𝔢̄`. -/
private theorem circuit_number_le (c : StepRemainderConstants) (L : ℕ) {M R a e ε : ℝ}
    (ha : a ≤ ε) (he : R ^ 2 * e ≤ ε) :
    4 * c.CEK * a / c.cET + 12 * L * c.CZ * a / c.cZ + 12 * c.CER * (M * R) ^ 2 * e / c.cER ≤
      (4 * c.CEK / c.cET + 12 * L * c.CZ / c.cZ + 12 * c.CER * M ^ 2 / c.cER) * ε := by
  have := c.CEK_nonneg
  have := c.CZ_nonneg
  have := c.CER_nonneg
  have := c.cET_pos
  have := c.cZ_pos
  have := c.cER_pos
  calc _ = 4 * c.CEK / c.cET * a + 12 * L * c.CZ / c.cZ * a +
        12 * c.CER * M ^ 2 / c.cER * (R ^ 2 * e) := by ring
    _ ≤ 4 * c.CEK / c.cET * ε + 12 * L * c.CZ / c.cZ * ε + 12 * c.CER * M ^ 2 / c.cER * ε := by
        gcongr
    _ = _ := by ring

/-- The two numbers grow with the constants, at fixed rates. -/
private theorem recovery_numbers_mono {c c' : StepRemainderConstants} (hc : c ≤ c') {L : ℕ}
    {d a a' e B U U' V V' : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (haa' : a ≤ a') (he : 0 ≤ e)
    (hU : U ≤ U') (hU' : 0 ≤ U') (hV : V ≤ V') :
    d * (4 * (U * a + V * e)) ≤ d * (4 * (U' * a' + V' * e)) ∧
    4 * c.CEK * a / c.cET + 12 * L * c.CZ * a / c.cZ + 12 * c.CER * B ^ 2 * e / c.cER ≤
      4 * c'.CEK * a' / c'.cET + 12 * L * c'.CZ * a' / c'.cZ +
        12 * c'.CER * B ^ 2 * e / c'.cER := by
  have h := StepRemainderConstants.le_def.1 hc
  rw [h.cET_eq, h.cZ_eq, h.cER_eq]
  have := c'.CEK_nonneg
  have := c'.CZ_nonneg
  have := c'.cET_pos
  have := c'.cZ_pos
  have := c'.cER_pos
  have := h.CEK_le
  have := h.CZ_le
  have := h.CER_le
  exact ⟨by gcongr, by gcongr⟩

/-- **The amplitude `𝔞_j` grows with the constants** ([WL] `def:amplitude`), at a coupling
`g_{j-1} ≥ 0` with `1 + r(g_{j-1}) ≥ 0`. -/
theorem ClassParameterConstants.amplitude_le_amplitude {A₁ p₀ : ℝ}
    {P P' : ClassParameterConstants A₁ p₀} (h : P ≤ P') {g : ℕ → ℝ} {j : ℕ} (hg : 0 ≤ g (j - 1))
    (hr : 0 ≤ 1 + cutoffRadius A₁ p₀ (g (j - 1))) : P.amplitude g j ≤ P'.amplitude g j :=
  max_le_max (pow_le_pow_left₀ (P.tau_nonneg hg hr) (tau_le_tau h hg hr) 2)
    (mul_le_mul_of_nonneg_left (rho_le_rho h _) zero_le_two)

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-! ### Smallness at the steps with small reference coupling -/

/-- **`ĝ_j²` beats every power of `R_j` and of `log ĝ_j⁻²` where `ĝ_j` is small**: for constants
`C`, `A`, `q ≥ 0`, `n` and `ε > 0` there is a threshold `g` such that
`R_j^n A ĝ_j² (1 + log ĝ_j⁻²)^q < ε` at every `j` with `ĝ_j ≤ g`, for all admissible `γ` and all
tube settings ([WL] `lem:tube-cubes`).  The threshold does not restrict `γ`, unlike in
`eventually_R_pow_mul_sq_mul_log_lt`. -/
theorem eventually_ref_R_pow_mul_sq_mul_log_lt (A : ℝ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    (n : ℕ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (j : ℕ), S.ref j ≤ g →
        (S.cubeSystem.R j : ℝ) ^ n *
          (A * (S.ref j ^ 2 * (1 + Real.log (S.ref j ^ (-2 : ℤ))) ^ q)) < ε := by
  have hlim := (Real.tendsto_pow_mul_one_add_log_rpow two_ne_zero
    (p := q + (C.r : ℝ) * n) (by positivity)).const_mul ((L : ℝ) ^ n * |A|)
  rw [mul_zero] at hlim
  filter_upwards [eventually_nhdsGT_forall_le.2 (hlim.eventually (gt_mem_nhds hε))]
    with g h γ hγ S j hj
  refine (h _ (S.ref_pos j) hj).trans_le' ?_
  have hl := Real.log_zpow_neg_two_nonneg (S.ref_pos j) (S.ref_lt_one j).le
  have hR := S.R_pow_le_mul_log_rpow j n
  set l := Real.log (S.ref j ^ (-2 : ℤ))
  calc _ ≤ ((L : ℝ) ^ n * (1 + l) ^ ((C.r : ℝ) * n)) *
        (|A| * (S.ref j ^ 2 * (1 + l) ^ q)) := by
        refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
          (mul_le_mul_of_nonneg_right hR (by positivity))
        gcongr
        exact le_abs_self A
    _ = _ := by
        rw [Real.rpow_add (by linarith)]
        ring

/-- **The amplitudes beat every fixed power of the cube size where `ĝ_j` is small** ([WL]
`eq:amplitude-bound` and, before `eq:recover-step`, the smallness of `𝔞_j + (M R_j)² 𝔢̄(g_j)`):
`R_j^n 𝔞_j < ε` and `R_j^n 𝔢̄(g_j) < ε` at the steps `j ≤ k` with `ĝ_j ≤ g` of every history of
every tube setting.  The threshold `g` depends on `C`, `P`, `c`, `p`, `n` and `ε`, and does not
restrict `γ`, unlike in `eventually_R_pow_mul_amplitudes_lt`. -/
theorem eventually_ref_R_pow_mul_amplitudes_lt (hp : 1 / 2 < C.p₀)
    (P : ClassParameterConstants C.A₁ C.p₀) {c p ε : ℝ}
    (hc : 0 < c) (hp' : 1 < p) (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      ∀ j ≤ S.k, S.ref j ≤ g →
        (S.cubeSystem.R j : ℝ) ^ n * P.amplitude (S.parameterSystem x).coupling j < ε ∧
        (S.cubeSystem.R j : ℝ) ^ n * rAmplitude c p ((S.parameterSystem x).coupling j) < ε := by
  obtain ⟨A, -, hA⟩ := exists_amplitudes_le_sq_mul_log C.A₁_pos hp P.cτ_pos 2
  obtain ⟨E, hE0, hE⟩ := exists_rAmplitude_le hc hp' 1
  filter_upwards [C.eventually_ref_R_pow_mul_sq_mul_log_lt ((P.Cτ ^ 2 + P.Cρ) * A)
    (q := 6 * C.p₀) (by linarith) hε n,
    C.eventually_ref_R_pow_mul_sq_mul_log_lt (E * 2 ^ 2) le_rfl hε n] with g h₁ h₂
  refine fun γ hγ S x hx j hj hjg ↦
    ⟨(h₁ γ hγ S j hjg).trans_le' ?_, (h₂ γ hγ S j hjg).trans_le' ?_⟩
  · rw [mul_assoc (P.Cτ ^ 2 + P.Cρ)]
    gcongr
    refine (hA _ j (S.ref_pos j) (S.ref_lt_one j).le (fun i hi ↦ ?_) P rfl).2.2
    obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx (hi.trans hj)
    exact ⟨h0, h1, h2.trans (by gcongr; exact S.ref_le_ref hi)⟩
  · obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx hj
    gcongr
    calc _ ≤ E * (2 * S.ref j) ^ 2 := by
          refine (hE _ h0 h1).trans ?_
          rw [pow_one]
          gcongr
      _ = _ := by
          rw [Real.rpow_zero]
          ring

/-! ### The two conditions of the recovery -/

/-- **The logarithms of the recovery are principal where the reference coupling is small** ([WL],
the paragraphs before `eq:recover-step`): for constants `C`, `P` of the class, `c` of the
remainders, `p > 1` and real `U`, `V` there is a threshold `g` such that, for all admissible `γ`,
the following hold at the steps `j + 1 ≤ k` with `ĝ_{j+1} ≤ g` of every history of every tube
setting, with `d = L⁴ M R_j` the unit of the squares of the step `j + 1`:

* `4 d (U 𝔞_{j+1} + V 𝔢̄(g_{j+1})) < π`, the condition of
  `LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled` when the root bounds of the line gases
  and of the `𝐑`-line gases are `U 𝔞_{j+1}` and `V 𝔢̄(g_{j+1})` (with `V ≥ 0` at a step without
  the operation);
* the bound of the remainders on the winding circuits is below `π / (L + 1)`, the condition of
  `LoopFunctional.norm_circuitValue_lt_of_flatRemainder` at `B = M R_{j+1}`.

The constants of `lem:coefficients` depend on `c_𝒞`, and [WL] asks that `γ_q` be small depending on
`c_𝒞` (`lem:root-bound`).  Accordingly the threshold depends on the constants and bounds `ĝ_{j+1}`,
not `γ`.  `exists_stoppingCouplingBound_recovery_log_bounds` chooses it for all `c_𝒞` at once.

The bounds of the gases (`lem:coefficients`, `eq:operation-root`) and of the remainders
(`eq:flat-remainder`, `eq:r-flat-remainder`) by these numbers are not proved here. -/
theorem eventually_ref_recovery_log_bounds (hp : 1 / 2 < C.p₀)
    (P : ClassParameterConstants C.A₁ C.p₀) (c : StepRemainderConstants)
    {p : ℝ} (hp' : 1 < p) (U V : ℝ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      ∀ j : ℕ, j + 1 ≤ S.k → S.ref (j + 1) ≤ g →
        ((C.toParameterConstants γ hγ).squareUnit S.tube S.K (j + 1) : ℝ) *
          (4 * (U * P.amplitude (S.parameterSystem x).coupling (j + 1) +
            V * rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)))) < Real.pi ∧
        4 * c.CEK * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cET +
          12 * L * c.CZ * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cZ +
          12 * c.CER * ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1)) ^ 2 *
            rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)) / c.cER <
              Real.pi / (L + 1) := by
  -- `ε` is chosen before `g`: both numbers are at most fixed multiples of it
  have hsmall (A : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A * ε < b :=
    (((continuous_const_mul A).tendsto' 0 0 (mul_zero A)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hb
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ := ((hsmall (4 * (L ^ 5 * L ^ C.m : ℝ) * (|U| + |V|))
    Real.pi_pos).and (hsmall (4 * c.CEK / c.cET + 12 * L * c.CZ / c.cZ +
      12 * c.CER * (L ^ C.m : ℝ) ^ 2 / c.cER) (b := Real.pi / (L + 1))
      (by positivity))).and self_mem_nhdsWithin |>.exists
  filter_upwards [C.eventually_ref_R_pow_mul_amplitudes_lt hp P c.cstar_pos hp' hε 2]
    with g h γ hγ S x hx j hj hjg
  obtain ⟨ha, he⟩ := h γ hγ S x hx (j + 1) hj hjg
  have ha0 := P.amplitude_nonneg (S.parameterSystem x).coupling (j + 1)
  have he0 := rAmplitude_nonneg c.cstar p ((S.parameterSystem x).coupling (j + 1))
  have hR : (1 : ℝ) ≤ S.cubeSystem.R (j + 1) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ S.cubeSystem.L_pos)
  -- the powers `0` and `1` of `R ≥ 1` are at most `R²`
  have hR₁ {y : ℝ} (hy : 0 ≤ y) :
      S.cubeSystem.R (j + 1) * y ≤ (S.cubeSystem.R (j + 1) : ℝ) ^ 2 * y :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hR two_ne_zero) hy
  refine ⟨(square_number_le (Nat.cast_nonneg _) (by positivity) ?_ ha0 he0
    ((hR₁ ha0).trans ha.le) ((hR₁ he0).trans he.le)).trans_lt hε₁, ?_⟩
  · exact_mod_cast S.squareUnit_succ_le hj
  · rw [CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM, Nat.cast_pow]
    exact (circuit_number_le c L ((le_mul_of_one_le_left ha0 (one_le_pow₀ hR)).trans ha.le)
      he.le).trans_lt hε₂

/-- **The logarithms of the recovery are principal at small `γ`**, for constants independent of the
representation: the two bounds of `eventually_ref_recovery_log_bounds` hold at all the steps
`j + 1 ≤ k` of every history of every tube setting, for all small `γ`.  Here `C`, `P`, `c`, `p`, `U`
and `V` are fixed before `γ`, and the threshold on `γ` depends on them.  The constants of
`lem:coefficients` depend on `c_𝒞`, and [WL] asks only that `γ_q` be small depending on `c_𝒞`: for
these use `exists_stoppingCouplingBound_recovery_log_bounds`. -/
theorem eventually_recovery_log_bounds (hp : 1 / 2 < C.p₀)
    (P : ClassParameterConstants C.A₁ C.p₀) (c : StepRemainderConstants)
    {p : ℝ} (hp' : 1 < p) (U V : ℝ) :
    C.EventuallyForallTubeSettings fun PC S ↦
      ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x → ∀ j : ℕ, j + 1 ≤ S.k →
        (PC.squareUnit S.tube S.K (j + 1) : ℝ) *
          (4 * (U * P.amplitude (S.parameterSystem x).coupling (j + 1) +
            V * rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)))) < Real.pi ∧
        4 * c.CEK * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cET +
          12 * L * c.CZ * P.amplitude (S.parameterSystem x).coupling (j + 1) / c.cZ +
          12 * c.CER * ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1)) ^ 2 *
            rAmplitude c.cstar p ((S.parameterSystem x).coupling (j + 1)) / c.cER <
              Real.pi / (L + 1) :=
  (C.eventually_ref_recovery_log_bounds hp P c hp' U V).mono
    fun γ h hγ S x hx j hj ↦ h γ hγ S x hx j hj (S.tube.ref_le_gamma _)

/-- **One bound `γ_♯(c_𝒞)` under which the logarithms of the recovery are principal** ([WL], before
`eq:recover-step`, with the smallness of `γ_q` depending on `c_𝒞` of `lem:root-bound` and
`app:constants`): let the constants `P z`, `c z`, `U z`, `V z` be nondecreasing in the
representation constant `z ≥ 0`, at fixed rates (`ClassParameterConstants.AmplitudeLE`,
`StepRemainderConstants.AmplitudeLE`), with `U 0 ≥ 0`.  There is a bound `γ_♯`, chosen before
`γ` and `z`, such that the two bounds of `eventually_ref_recovery_log_bounds` at the constants of
`z` hold at the steps `j + 1 ≤ k` with `ĝ_{j+1} ≤ γ_♯(z)`.  The monotonicity of the constants is
assumed here (expected from `def:dressed-loop` and `app:constants`). -/
theorem exists_stoppingCouplingBound_recovery_log_bounds (hp : 1 / 2 < C.p₀)
    (P : ℝ → ClassParameterConstants C.A₁ C.p₀) (c : ℝ → StepRemainderConstants)
    {p : ℝ} (hp' : 1 < p) (U V : ℝ → ℝ) (hP : MonotoneOn P (Set.Ici 0))
    (hc : MonotoneOn c (Set.Ici 0)) (hU : MonotoneOn U (Set.Ici 0))
    (hV : MonotoneOn V (Set.Ici 0)) (hU0 : 0 ≤ U 0) :
    ∃ s : StoppingCouplingBound, ∀ z : ℝ, 0 ≤ z → ∀ γ (hγ : C.IsSmallCoupling γ)
      (S : (C.toParameterConstants γ hγ).TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
      ∀ j : ℕ, j + 1 ≤ S.k → S.ref (j + 1) ≤ s z →
        ((C.toParameterConstants γ hγ).squareUnit S.tube S.K (j + 1) : ℝ) *
          (4 * (U z * (P z).amplitude (S.parameterSystem x).coupling (j + 1) +
            V z * rAmplitude (c z).cstar p ((S.parameterSystem x).coupling (j + 1)))) < Real.pi ∧
        4 * (c z).CEK * (P z).amplitude (S.parameterSystem x).coupling (j + 1) / (c z).cET +
          12 * L * (c z).CZ * (P z).amplitude (S.parameterSystem x).coupling (j + 1) / (c z).cZ +
          12 * (c z).CER * ((S.cubeSystem.M : ℝ) * S.cubeSystem.R (j + 1)) ^ 2 *
            rAmplitude (c z).cstar p ((S.parameterSystem x).coupling (j + 1)) / (c z).cER <
              Real.pi / (L + 1) := by
  refine (StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (hev := fun z _ ↦ C.eventually_ref_recovery_log_bounds hp (P z) (c z) hp' (U z) (V z))
    fun z z' hz hzz' g _ h γ hγ S x hx j hj hjg ↦ ?_).imp
      fun s hs z hz ↦ hs z hz _ (s.pos hz) le_rfl
  -- both numbers grow from `z` to `z'`
  have hz' : z' ∈ Set.Ici (0 : ℝ) := hz.trans hzz'
  obtain ⟨h0, h1, -⟩ := S.coupling_bounds_of_isHistory hx ((Nat.sub_le (j + 1) 1).trans hj)
  have hr := cutoffRadius_nonneg C.p₀ C.A₁_pos.le (abs_le.2 ⟨by linarith, h1⟩)
  have hcc' := hc hz hz' hzz'
  rw [(StepRemainderConstants.le_def.1 hcc').cstar_eq]
  obtain ⟨hsq, hci⟩ := recovery_numbers_mono hcc' (L := L) (Nat.cast_nonneg _)
    ((P z).amplitude_nonneg _ (j + 1))
    (ClassParameterConstants.amplitude_le_amplitude (hP hz hz' hzz') h0.le (by linarith))
    (rAmplitude_nonneg _ _ _) (hU hz hz' hzz') (hU0.trans (hU Set.self_mem_Ici hz' hz'))
    (hV hz hz' hzz')
  exact ⟨hsq.trans_lt (h γ hγ S x hx j hj hjg).1, hci.trans_lt (h γ hγ S x hx j hj hjg).2⟩

end PreCouplingConstants

end CoreLean.WilsonLoop
