module

public import CoreLean.PairOperators
public import CoreLean.WilsonLoop.Core.CurrentTwoForms
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The form of a product with a small factor

Core, `lem:product`: let `e^{ia₀𝔷} = e^{ia₀X}e^{ia₀Y}`.  The difference `𝔷 - Y` is at most a multiple
of `X`, in the norm `N` and for the increments of the first differences, if `X` and `Y` are smaller
than an absolute number.  So a configuration which is changed by many small factors has a form
which is at most a multiple of the sum of the forms of the factors.

## Main statements

* `CoreLean.norm_sub_le_of_scaling`: Schwarz's lemma for the two values `f(1)` and `f(0)`.
* `CoreLean.WilsonLoop.unitNorm_movedForm_sub_right_le`.
* `CoreLean.WilsonLoop.sq_mul_gradIncrement_movedForm_sub_right_le`.

## References

* Core `lem:product`, `eq:unit-norms`, and the proof of `lem:collar-flow`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

/-- **Schwarz's lemma with a scale**: if `f` is holomorphic and at most `M` where `‖z‖q ≤ c`, then
`f(1)` and `f(0)` differ by at most `2Mq/c`. -/
theorem norm_sub_le_of_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    {q c M : ℝ} (hq : 0 ≤ q) (hqc : q ≤ c) (hc : 0 < c)
    (hf : ∀ z : ℂ, ‖z‖ * q ≤ c → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ 2 * M * (q / c) := by
  have h₀ : ‖f 0‖ ≤ M := (hf 0 (by rw [norm_zero, zero_mul]; exact hc.le)).2
  have h₁ : ‖f 1‖ ≤ M := (hf 1 (by rw [norm_one, one_mul]; exact hqc)).2
  rcases hqc.eq_or_lt with h | hlt
  · rw [h, div_self hc.ne', mul_one, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₀)
  have ht : Filter.Tendsto (fun q' : ℝ ↦ 2 * M * (q' / c)) (𝓝[>] q) (𝓝 (2 * M * (q / c))) :=
    ((continuous_const.mul (continuous_id.div_const c)).tendsto q).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with q' hq'
  have hq'₀ : 0 < q' := hq.trans_lt hq'.1
  have hball (z : ℂ) (hz : z ∈ ball (0 : ℂ) (c / q')) : ‖z‖ * q ≤ c := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hq'₀] at hz
    exact (mul_le_mul_of_nonneg_left hq'.1.le (norm_nonneg z)).trans hz.le
  have h := PairOperators.schwarz_difference (f := f) (R := c / q') (B := M)
    ((one_lt_div hq'₀).2 hq'.2) (fun z hz ↦ (hf z (hball z hz)).1.differentiableWithinAt)
    fun z hz ↦ (hf z (hball z hz)).2
  refine h.trans_eq ?_
  have := hc.ne'
  have := hq'₀.ne'
  field_simp

end CoreLean

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {S : Scales} {G : GaugeGroup N} {U : Config N S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The first differences of a holomorphic family of forms are holomorphic. -/
theorem analyticAt_gradU_of_bonds {A : ℂ → Form1 N S.size} {z₀ : ℂ} (a : ℂ) {i : Fin 4 × Fin 4}
    {x : Site S.size} (h : AnalyticAt ℂ (fun z ↦ A z i.2 x) z₀)
    (h' : AnalyticAt ℂ (fun z ↦ A z i.2 (x + unit _ i.1)) z₀) :
    AnalyticAt ℂ (fun z ↦ gradU a U (A z) i x) z₀ := by
  simp only [gradU, Dfw, Ad]
  exact (((analyticAt_const.mul h').mul analyticAt_const).sub h).fun_const_smul

omit [NeZero N] in
/-- The norm `N` of a multiple. -/
theorem unitNorm_smul_le {c : Form1 N S.size} {a : ℝ} {x : Site S.size} (ha : 0 ≤ a) (z : ℂ) :
    unitNorm U (z • c) a x ≤ ‖z‖ * unitNorm U c a x := by
  have h := unitNorm_add_smul_le (U := U) (c := (0 : Form1 N S.size)) (x := x) ha c z
  rwa [zero_add, unitNorm_zero, zero_add] at h

omit [NeZero N] in
/-- The increments of the first differences of a multiple. -/
theorem gradIncrement_smul_eq {c : Form1 N S.size} {x x' : Site S.size} {γ : List (Bond S.size)}
    (z : ℂ) : gradIncrement U (z • c) x x' γ = ‖z‖ * gradIncrement U c x x' γ := by
  have h : (fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (z • c) i x') -
      gradU (S.spacing 0 : ℂ) U (z • c) i x) =
      z • fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U c i x') -
        gradU (S.spacing 0 : ℂ) U c i x := by
    funext i
    have e (y : Site S.size) : gradU (S.spacing 0 : ℂ) U (z • c) i y =
        z • gradU (S.spacing 0 : ℂ) U c i y := by
      simp only [gradU, Dfw, Pi.smul_apply, Ad_smul, ← smul_sub]
      rw [smul_comm]
    rw [Pi.smul_apply, e, e, Ad_smul, smul_sub]
  rw [gradIncrement, h, norm_smul, gradIncrement]

omit [NeZero N] in
/-- At the zero form the form of the product is the second form. -/
theorem movedForm_zero_left_apply {Y : Form1 N S.size} {μ : Fin 4} {y : Site S.size}
    (hY : S.spacing 0 * ‖Y μ y‖ < 1 / 4) :
    movedForm (S.spacing 0) 0 Y μ y = Y μ y := by
  have ha : 0 < S.spacing 0 := S.spacing_pos 0
  have hac : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h : ‖(S.spacing 0 : ℂ) • Y μ y‖ < 1 / 4 := by
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  rw [movedForm_apply, Pi.zero_apply, Pi.zero_apply, smul_zero, psi_zero_left h,
    inv_smul_smul₀ hac]

section Family

variable {X Y : Form1 N S.size} {a q : ℝ}

omit [NeZero N] in
/-- The family `𝔷(z)` with `e^{ia₀𝔷(z)} = e^{iza₀X}e^{ia₀Y}` is holomorphic where the two forms are
small. -/
private theorem analyticAt_family {z : ℂ} {μ : Fin 4} {y : Site S.size}
    (hX : S.spacing 0 * (‖z‖ * ‖X μ y‖) ≤ 1 / 128) (hY : S.spacing 0 * ‖Y μ y‖ ≤ 1 / 128) :
    AnalyticAt ℂ (fun z : ℂ ↦ movedForm (S.spacing 0) (z • X) Y μ y) z := by
  refine analyticAt_movedForm (S.spacing_pos 0) (A := fun z : ℂ ↦ z • X) (𝔄 := fun _ ↦ Y)
    (analyticAt_id.smul analyticAt_const) analyticAt_const ?_
  have h : S.spacing 0 * ‖(z • X) μ y‖ ≤ 1 / 128 := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul]; exact hX
  linarith only [h, hY, Real.log_two_gt_d9]

omit [NeZero N] in
/-- **The form of a product with a small factor** (Core, `lem:product`): if `N(X; x) ≤ q ≤ 1/128` and
`N(Y; x) ≤ 1/128`, then the form `𝔷` of the product `e^{ia₀X}e^{ia₀Y}` satisfies
`N(𝔷 - Y; x) ≤ 12q`. -/
theorem unitNorm_movedForm_sub_right_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    {x : Site S.size} (hq : q ≤ 1 / 128) (hX : unitNorm U X a x ≤ q)
    (hY : unitNorm U Y a x ≤ 1 / 128) :
    unitNorm U (movedForm (S.spacing 0) X Y - Y) a x ≤ 12 * q := by
  have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha' : 0 < a := h₀.trans_le ha
  have hq₀ : 0 ≤ q := (unitNorm_nonneg ha'.le).trans hX
  have small {M : Mat} {p : ℝ} (hM : a * ‖M‖ ≤ p) : S.spacing 0 * ‖M‖ ≤ p :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hM
  have hlog : (1 / 128 : ℝ) < 1 / 4 := by norm_num
  -- the values at `x` and at its neighbours
  have hYx (μ : Fin 4) : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 128 :=
    small ((mul_norm_le_unitNorm ha'.le μ).trans hY)
  have hYx' (μ ν : Fin 4) : S.spacing 0 * ‖Y ν (x + unit _ μ)‖ ≤ 1 / 128 :=
    small ((mul_norm_add_unit_le hU ha μ ν).trans hY)
  have hXx (μ : Fin 4) : S.spacing 0 * ‖X μ x‖ ≤ q :=
    small ((mul_norm_le_unitNorm ha'.le μ).trans hX)
  have hXx' (μ ν : Fin 4) : S.spacing 0 * ‖X ν (x + unit _ μ)‖ ≤ q :=
    small ((mul_norm_add_unit_le hU ha μ ν).trans hX)
  have hscale {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) {M : Mat} (hM : S.spacing 0 * ‖M‖ ≤ q) :
      S.spacing 0 * (‖z‖ * ‖M‖) ≤ 1 / 128 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hM (norm_nonneg z)).trans hz
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → Form1 N S.size, Φ = fun z ↦ movedForm (S.spacing 0) (z • X) Y :=
    ⟨_, rfl⟩
  have hΦb {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) : unitNorm U (Φ z) a x ≤ 3 / 128 := by
    have h₁ : unitNorm U (z • X) a x ≤ 1 / 128 :=
      (unitNorm_smul_le ha'.le z).trans ((mul_le_mul_of_nonneg_left hX (norm_nonneg z)).trans hz)
    have h₂ := unitNorm_movedForm_le_one_add_mul (A := z • X) (A' := Y) (x := x) hU ha
      (s := 1 / 128) (by norm_num) h₁ hY
    rw [hΦ]
    linarith only [h₁, h₂, hY]
  have hΦa {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) (μ : Fin 4) :
      AnalyticAt ℂ (fun z ↦ Φ z μ x) z := by
    rw [hΦ]; exact analyticAt_family (hscale hz (hXx μ)) (hYx μ)
  have hΦa' {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) (μ ν : Fin 4) :
      AnalyticAt ℂ (fun z ↦ Φ z ν (x + unit _ μ)) z := by
    rw [hΦ]; exact analyticAt_family (hscale hz (hXx' μ ν)) (hYx' μ ν)
  have hΦ₁ : Φ 1 = movedForm (S.spacing 0) X Y := by
    rw [hΦ]; exact congrArg (fun A ↦ movedForm _ A Y) (one_smul ℂ X)
  have hΦ₀ (μ : Fin 4) : Φ 0 μ x = Y μ x := by
    have e : Φ 0 = movedForm (S.spacing 0) 0 Y := by
      rw [hΦ]; exact congrArg (fun A ↦ movedForm _ A Y) (zero_smul ℂ X)
    rw [e]; exact movedForm_zero_left_apply ((hYx μ).trans_lt hlog)
  have hΦ₀' (μ ν : Fin 4) : Φ 0 ν (x + unit _ μ) = Y ν (x + unit _ μ) := by
    have e : Φ 0 = movedForm (S.spacing 0) 0 Y := by
      rw [hΦ]; exact congrArg (fun A ↦ movedForm _ A Y) (zero_smul ℂ X)
    rw [e]; exact movedForm_zero_left_apply ((hYx' μ ν).trans_lt hlog)
  -- the values
  have h₁ := norm_sub_le_of_scaling (f := fun z ↦ fun μ : Fin 4 ↦ Φ z μ x) (q := q) (c := 1 / 128)
    (M := 3 / 128 / a) hq₀ hq (by norm_num) fun z hz ↦
      ⟨differentiableAt_pi.2 fun μ ↦ (hΦa hz μ).differentiableAt, by
        rw [le_div_iff₀' ha']
        exact (le_add_of_nonneg_right (by positivity)).trans (hΦb hz)⟩
  -- the first differences
  have h₂ := norm_sub_le_of_scaling
    (f := fun z ↦ fun i : Fin 4 × Fin 4 ↦ gradU (S.spacing 0 : ℂ) U (Φ z) i x) (q := q)
    (c := 1 / 128) (M := 3 / 128 / a ^ 2) hq₀ hq (by norm_num) fun z hz ↦
      ⟨differentiableAt_pi.2 fun i ↦ (analyticAt_gradU_of_bonds (U := U) (S.spacing 0 : ℂ)
        (hΦa hz i.2) (hΦa' hz i.1 i.2)).differentiableAt, by
        rw [le_div_iff₀' (by positivity)]
        exact (le_add_of_nonneg_left (by positivity)).trans (hΦb hz)⟩
  have e₁ : (fun μ : Fin 4 ↦ (movedForm (S.spacing 0) X Y - Y) μ x) =
      (fun μ : Fin 4 ↦ Φ 1 μ x) - fun μ : Fin 4 ↦ Φ 0 μ x := by
    funext μ
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hΦ₁, hΦ₀]
  have e₂ : (fun i : Fin 4 × Fin 4 ↦
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) X Y - Y) i x) =
      (fun i : Fin 4 × Fin 4 ↦ gradU (S.spacing 0 : ℂ) U (Φ 1) i x) -
        fun i : Fin 4 × Fin 4 ↦ gradU (S.spacing 0 : ℂ) U (Φ 0) i x := by
    funext i
    rw [Pi.sub_apply, hΦ₁]
    simp only [gradU, Dfw, Pi.sub_apply, hΦ₀, hΦ₀', Ad_sub, ← smul_sub]
    congr 1
    abel
  rw [unitNorm, e₁, e₂]
  have h₃ := mul_le_mul_of_nonneg_left h₁ ha'.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)
  refine (add_le_add h₃ h₄).trans_eq ?_
  have := ha'.ne'
  field_simp
  ring

omit [NeZero N] in
/-- **The increments of the first differences of the form of a product with a small factor** (Core,
`lem:product`): let `N(X; p) ≤ q ≤ 1/128` and `N(Y; p) ≤ 1/128` at the sites `p` no farther from `x`
than `x'`, and let the increments along a shortest path from `x` to `x'`, in the unit `a`, be at most
`qω` for `X` and `ω` for `Y`, with `a₀|x' - x|₁ ≤ aω`.  Then those of `𝔷 - Y` are at most
`11000qω`. -/
theorem sq_mul_gradIncrement_movedForm_sub_right_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    {x x' : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x x' γ) (hq₀ : 0 ≤ q)
    (hq : q ≤ 1 / 128) (hX : ∀ p, d1 x p ≤ d1 x x' → unitNorm U X a p ≤ q)
    (hY : ∀ p, d1 x p ≤ d1 x x' → unitNorm U Y a p ≤ 1 / 128) {ω : ℝ}
    (hω : S.spacing 0 * d1 x x' / a ≤ ω) (hXi : a ^ 2 * gradIncrement U X x x' γ ≤ q * ω)
    (hYi : a ^ 2 * gradIncrement U Y x x' γ ≤ ω) :
    a ^ 2 * gradIncrement U (movedForm (S.spacing 0) X Y - Y) x x' γ ≤ 11000 * (q * ω) := by
  have h₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have ha' : 0 < a := h₀.trans_le ha
  have hω₀ : 0 ≤ ω := le_trans (by positivity) hω
  have small {M : Mat} {p : ℝ} (hM : a * ‖M‖ ≤ p) : S.spacing 0 * ‖M‖ ≤ p :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hM
  have hlog : (1 / 128 : ℝ) < 1 / 4 := by norm_num
  have hx : d1 x x ≤ d1 x x' := by simp [d1, cd_zero]
  -- the values at the two sites and at their neighbours
  have hYv (p : Site S.size) (hp : d1 x p ≤ d1 x x') (μ : Fin 4) : S.spacing 0 * ‖Y μ p‖ ≤ 1 / 128 :=
    small ((mul_norm_le_unitNorm ha'.le μ).trans (hY p hp))
  have hYv' (p : Site S.size) (hp : d1 x p ≤ d1 x x') (μ ν : Fin 4) :
      S.spacing 0 * ‖Y ν (p + unit _ μ)‖ ≤ 1 / 128 :=
    small ((mul_norm_add_unit_le hU ha μ ν).trans (hY p hp))
  have hXv (p : Site S.size) (hp : d1 x p ≤ d1 x x') (μ : Fin 4) : S.spacing 0 * ‖X μ p‖ ≤ q :=
    small ((mul_norm_le_unitNorm ha'.le μ).trans (hX p hp))
  have hXv' (p : Site S.size) (hp : d1 x p ≤ d1 x x') (μ ν : Fin 4) :
      S.spacing 0 * ‖X ν (p + unit _ μ)‖ ≤ q :=
    small ((mul_norm_add_unit_le hU ha μ ν).trans (hX p hp))
  have hscale {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) {M : Mat} (hM : S.spacing 0 * ‖M‖ ≤ q) :
      S.spacing 0 * (‖z‖ * ‖M‖) ≤ 1 / 128 := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hM (norm_nonneg z)).trans hz
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → Form1 N S.size, Φ = fun z ↦ movedForm (S.spacing 0) (z • X) Y :=
    ⟨_, rfl⟩
  have hΦg {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) (p : Site S.size) (hp : d1 x p ≤ d1 x x')
      (i : Fin 4 × Fin 4) : AnalyticAt ℂ (fun z ↦ gradU (S.spacing 0 : ℂ) U (Φ z) i p) z := by
    rw [hΦ]
    exact analyticAt_gradU_of_bonds (U := U) (S.spacing 0 : ℂ)
      (analyticAt_family (hscale hz (hXv p hp i.2)) (hYv p hp i.2))
      (analyticAt_family (hscale hz (hXv' p hp i.1 i.2)) (hYv' p hp i.1 i.2))
  have hΦ₁ : Φ 1 = movedForm (S.spacing 0) X Y := by
    rw [hΦ]; exact congrArg (fun A ↦ movedForm _ A Y) (one_smul ℂ X)
  have hΦ₀ : Φ 0 = movedForm (S.spacing 0) 0 Y := by
    rw [hΦ]; exact congrArg (fun A ↦ movedForm _ A Y) (zero_smul ℂ X)
  have hg₀ (p : Site S.size) (hp : d1 x p ≤ d1 x x') (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U (Φ 0) i p = gradU (S.spacing 0 : ℂ) U Y i p := by
    simp only [gradU, Dfw, hΦ₀, movedForm_zero_left_apply ((hYv p hp i.2).trans_lt hlog),
      movedForm_zero_left_apply ((hYv' p hp i.1 i.2).trans_lt hlog)]
  have hΦb {z : ℂ} (hz : ‖z‖ * q ≤ 1 / 128) :
      a ^ 2 * gradIncrement U (Φ z) x x' γ ≤ 42 * ω := by
    have h₁ (p : Site S.size) (hp : d1 x p ≤ d1 x x') : unitNorm U (z • X) a p ≤ 1 / 128 :=
      (unitNorm_smul_le ha'.le z).trans
        ((mul_le_mul_of_nonneg_left (hX p hp) (norm_nonneg z)).trans hz)
    have h₂ := sq_mul_gradIncrement_movedForm_le (A := z • X) (A' := Y) (m := 1 / 128) hU ha
      (by norm_num) hγ h₁ hY
    have h₃ : a ^ 2 * gradIncrement U (z • X) x x' γ ≤ 1 / 128 * ω := by
      rw [gradIncrement_smul_eq, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hXi (norm_nonneg z)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz hω₀
    rw [hΦ]
    linarith only [h₂, h₃, hYi, hω, hω₀]
  have h₁ := norm_sub_le_of_scaling
    (f := fun z ↦ fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (Φ z) i x') -
      gradU (S.spacing 0 : ℂ) U (Φ z) i x) (q := q) (c := 1 / 128) (M := 42 * ω / a ^ 2) hq₀ hq
    (by norm_num) fun z hz ↦ ⟨differentiableAt_pi.2 fun i ↦ by
        have h₂ := hΦg hz x' le_rfl i
        have h₃ := hΦg hz x hx i
        simp only [Ad]
        exact (((analyticAt_const.mul h₂).mul analyticAt_const).sub h₃).differentiableAt, by
        rw [le_div_iff₀' (by positivity)]
        exact hΦb hz⟩
  have e₁ : (fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ)
        (gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) X Y - Y) i x') -
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) X Y - Y) i x) =
      (fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (Φ 1) i x') -
        gradU (S.spacing 0 : ℂ) U (Φ 1) i x) -
      fun i : Fin 4 × Fin 4 ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (Φ 0) i x') -
        gradU (S.spacing 0 : ℂ) U (Φ 0) i x := by
    funext i
    have h₂ (p : Site S.size) : gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) X Y - Y) i p =
        gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) X Y) i p -
          gradU (S.spacing 0 : ℂ) U Y i p := by
      simp only [gradU, Dfw, Pi.sub_apply, Ad_sub, ← smul_sub]
      congr 1
      abel
    rw [Pi.sub_apply, hg₀ x' le_rfl i, hg₀ x hx i, hΦ₁, h₂, h₂, Ad_sub]
    abel
  rw [gradIncrement, e₁]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)).trans ?_
  have h₂ : a ^ 2 * (2 * (42 * ω / a ^ 2) * (q / (1 / 128))) = 10752 * (q * ω) := by
    have := ha'.ne'
    field_simp
    ring
  rw [h₂]
  exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hq₀ hω₀)

end Family

end CoreLean.WilsonLoop
