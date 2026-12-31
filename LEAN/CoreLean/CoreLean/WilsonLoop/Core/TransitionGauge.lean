module

public import CoreLean.CloseTransports
public import CoreLean.HolomorphicEstimates
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.InterpolatedGauge

/-!
# The transformation between two frames

Core, `prop:third-pair`(iii), "The transformation between the two gauges": two configurations `e^{ia₀A₁}U` and `e^{ia₀A₂}U` over the same gauge field `U` are transforms of each other by `e^{iλ}`, and `A₁`, `A₂` are small with their first differences.  Then `Ad_{U(b)}λ(b₊) = Ψ(-a₀A₂(b), Ψ(λ(b₋), a₀A₁(b)))` on every bond.  So the first and the second differences
of `λ` have the bounds of the two forms, and `λ` is small on a block if it is at one of its points.

## Main statements

* `transitionStep`, `norm_transitionStep_sub_le`, `norm_transitionStep_add_sub_le`: the increment of `λ` on a bond as a function.
* `hasTwistBoundsOn_of_gauge_eq`: **the bounds of `λ` with its differences**.
-/

@[expose] public section

open Metric Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports

variable {N : ℕ} [NeZero N]

/-- **The increment of the transformation on a bond**, `Ψ(-Y, Ψ(X, Z)) - X`. -/
def transitionStep (X : Matrix (Fin N) (Fin N) ℂ) (p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := psi (-p.1) (psi X p.2) - X

theorem Ad_transitionStep (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (X : Matrix (Fin N) (Fin N) ℂ) (p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) : Ad W (transitionStep X p) = transitionStep (Ad W X) (Ad W p.1, Ad W p.2) := by
  rw [transitionStep, Ad_sub, Ad_psi, Ad_psi, Ad_neg, transitionStep]

theorem transitionStep_zero {X : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 16) : transitionStep X 0 = 0 := by
  have h := Real.log_two_gt_d9
  rw [transitionStep, Prod.fst_zero, Prod.snd_zero, neg_zero, psi_zero_right (hX.trans_lt (by linarith only [h])), psi_zero_left (hX.trans_lt (by linarith only [h])), sub_self]

/-- `‖Ψ(X, Z)‖ ≤ 2(‖X‖ + ‖Z‖)` for small `X`, `Z`. -/
theorem norm_psi_le_two_mul {X Z : Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 256) (hZ : ‖Z‖ ≤ 1 / 256) : ‖psi X Z‖ ≤ 2 * (‖X‖ + ‖Z‖) := by
  have h := CoreLean.LatticeKappa.norm_psi_le' (hX.trans (by norm_num)) (hZ.trans (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_right hX (norm_nonneg Z)
  linarith only [h, h₁, norm_nonneg X, norm_nonneg Z]

/-- **The increment is Lipschitz continuous in the two forms** with the constant `4`. -/
theorem norm_transitionStep_sub_le {X : Matrix (Fin N) (Fin N) ℂ} {p p' : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 1024) (hp : ‖p‖ ≤ 1 / 1024) (hp' : ‖p'‖ ≤ 1 / 1024) : ‖transitionStep X p' - transitionStep X p‖ ≤ 4 * ‖p' - p‖ := by
  have h₁ := (norm_fst_le p).trans hp
  have h₂ := (norm_snd_le p).trans hp
  have h₁' := (norm_fst_le p').trans hp'
  have h₂' := (norm_snd_le p').trans hp'
  have d₁ : ‖p'.1 - p.1‖ ≤ ‖p' - p‖ := norm_fst_le (p' - p)
  have d₂ : ‖p'.2 - p.2‖ ≤ ‖p' - p‖ := norm_snd_le (p' - p)
  have w := (norm_psi_le_two_mul (hX.trans (by norm_num)) (h₂.trans (by norm_num))).trans (by linarith only [hX, h₂] : _ ≤ (1 : ℝ) / 256)
  have w' := (norm_psi_le_two_mul (hX.trans (by norm_num)) (h₂'.trans (by norm_num))).trans (by linarith only [hX, h₂'] : _ ≤ (1 : ℝ) / 256)
  have k₁ := psi_lipschitz (hX.trans (by norm_num)) (h₂.trans (by norm_num)) (hX.trans (by norm_num)) (h₂'.trans (by norm_num))
  rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero] at k₁
  have k₂ := psi_lipschitz (X := -p.1) (Y := psi X p.2) (X' := -p'.1) (Y' := psi X p'.2) (by rw [norm_neg]; linarith only [h₁]) (by linarith only [w]) (by rw [norm_neg]; linarith only [h₁']) (by linarith only [w'])
  rw [neg_sub_neg, norm_sub_rev p.1, norm_neg] at k₂
  have t₁ : ‖psi X p'.2 - psi X p.2‖ ≤ 5 / 4 * ‖p' - p‖ := by
    have := norm_le_insert' (psi X p'.2 - psi X p.2) (p'.2 - p.2)
    have e := mul_le_mul hX d₂ (norm_nonneg _) (by norm_num)
    linarith only [this, k₁, d₂, e]
  have e₁ := mul_le_mul w' d₁ (norm_nonneg _) (by norm_num)
  have e₂ := mul_le_mul h₁ t₁ (norm_nonneg _) (by norm_num)
  have e₃ : transitionStep X p' - transitionStep X p = (psi (-p'.1) (psi X p'.2) - psi (-p.1) (psi X p.2) - (p.1 - p'.1) - (psi X p'.2 - psi X p.2)) + (p.1 - p'.1) + (psi X p'.2 - psi X p.2) := by
    simp only [transitionStep]
    abel
  rw [e₃]
  refine (norm_add₃_le).trans ?_
  rw [norm_sub_rev p.1]
  linarith only [k₂, t₁, e₁, e₂, d₁, norm_nonneg (p' - p)]

theorem norm_transitionStep_le {X : Matrix (Fin N) (Fin N) ℂ} {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 1024) (hp : ‖p‖ ≤ 1 / 1024) : ‖transitionStep X p‖ ≤ 4 * ‖p‖ := by
  have h := norm_transitionStep_sub_le hX (p := 0) (by rw [norm_zero]; norm_num) hp
  rwa [transitionStep_zero (hX.trans (by norm_num)), sub_zero, sub_zero] at h

/-- **The increment at two values of the transformation**: `2¹⁴‖w‖‖p‖`, by the lemma of Schwarz in both arguments. -/
theorem norm_transitionStep_add_sub_le {X w : Matrix (Fin N) (Fin N) ℂ} {p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} (hX : ‖X‖ ≤ 1 / 1024) (hw : ‖w‖ < 1 / 128) (hp : ‖p‖ < 1 / 128) : ‖transitionStep (X + w) p - transitionStep X p‖ ≤ 2 ^ 14 * ‖w‖ * ‖p‖ := by
  have b (Y : Matrix (Fin N) (Fin N) ℂ) (q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) (hY : ‖Y‖ ≤ 1 / 64) (hq : ‖q‖ < 1 / 128) : ‖Y‖ ≤ 1 / 16 ∧ ‖q.2‖ ≤ 1 / 16 ∧ ‖-q.1‖ ≤ 1 / 16 ∧ ‖psi Y q.2‖ ≤ 1 / 16 := by
    have h₁ := (norm_fst_le q).trans hq.le
    have h₂ := (norm_snd_le q).trans hq.le
    have h₃ := CoreLean.LatticeKappa.norm_psi_le' (hY.trans (by norm_num)) (h₂.trans (by norm_num))
    have h₄ := mul_le_mul hY h₂ (norm_nonneg _) (by norm_num)
    exact ⟨hY.trans (by norm_num), h₂.trans (by norm_num), by rw [norm_neg]; linarith only [h₁], by linarith only [h₃, h₄, hY, h₂]⟩
  have hd {f : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ} {q : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ)} (hf : DifferentiableAt ℂ f q) (h₁ : ‖f q‖ ≤ 1 / 64) (h₂ : ‖q.2‖ < 1 / 128) :
      DifferentiableAt ℂ (fun q ↦ transitionStep (f q) q.2) q := by
    obtain ⟨a₁, a₂, a₃, a₄⟩ := b _ _ h₁ h₂
    exact (differentiableAt_psi differentiableAt_snd.fst.neg (differentiableAt_psi hf differentiableAt_snd.snd ((add_le_add a₁ a₂).trans (by norm_num))) ((add_le_add a₃ a₄).trans (by norm_num))).sub hf
  have hs {Y : Matrix (Fin N) (Fin N) ℂ} (hY : ‖Y‖ < 1 / 128) : ‖X + Y‖ ≤ 1 / 64 := (norm_add_le _ _).trans (by linarith only [hX, hY])
  have hv {Y : Matrix (Fin N) (Fin N) ℂ} {q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ} (hY : ‖Y‖ ≤ 1 / 64) (hq : ‖q‖ < 1 / 128) : ‖transitionStep Y q‖ ≤ 1 / 4 + 1 / 64 := by
    obtain ⟨a₁, a₂, a₃, a₄⟩ := b _ _ hY hq
    exact norm_sub_le_of_le (norm_psi_le a₃ a₄) hY
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) → Matrix (Fin N) (Fin N) ℂ, ∀ q, f q = if ‖q.1‖ < 1 / 128 then transitionStep (X + q.1) q.2 - transitionStep X q.2 else 0 := ⟨_, fun _ ↦ rfl⟩
  have hf₁ {Y : Matrix (Fin N) (Fin N) ℂ} (hY : ‖Y‖ < 1 / 128) (q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) : f (Y, q) = transitionStep (X + Y) q - transitionStep X q := (hf _).trans (ite_eq_left hY)
  obtain ⟨h₁, -, -⟩ := CoreLean.RelativeAverage.holomorphic_estimates (X := Matrix (Fin N) (Fin N) ℂ) (Y := Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) (f := f) (r₁ := 1 / 128) (r₂ := 1 / 128) (M := 3 / 4) (by norm_num) (by norm_num)
    (DifferentiableOn.congr (fun q hq ↦ ((hd ((differentiableAt_const X).add differentiableAt_fst) (hs (mem_ball_zero_iff.1 hq.1)) (mem_ball_zero_iff.1 hq.2)).sub (hd (differentiableAt_const X) (hX.trans (by norm_num)) (mem_ball_zero_iff.1 hq.2))).differentiableWithinAt) fun q hq ↦ hf₁ (mem_ball_zero_iff.1 hq.1) q.2)
    fun Y hY q hq ↦ by
      rw [hf₁ (mem_ball_zero_iff.1 hY)]
      exact (norm_sub_le_of_le (hv (hs (mem_ball_zero_iff.1 hY)) (mem_ball_zero_iff.1 hq)) (hv (hX.trans (by norm_num)) (mem_ball_zero_iff.1 hq))).trans (by norm_num)
  have h := h₁ (fun Y ↦ ?_) (fun q ↦ by rw [hf₁ (by rw [norm_zero]; norm_num), add_zero, sub_self]) w (mem_ball_zero_iff.2 hw) p (mem_ball_zero_iff.2 hp)
  · rw [hf₁ hw] at h
    refine h.trans (le_of_eq_of_le (by ring : _ = 12288 * (‖w‖ * ‖p‖)) ?_)
    have := mul_nonneg (norm_nonneg w) (norm_nonneg p)
    linarith only [this]
  · by_cases hY : ‖Y‖ < 1 / 128
    · rw [hf₁ hY, transitionStep_zero ((hs hY).trans (by norm_num)), transitionStep_zero (hX.trans (by norm_num)), sub_self]
    · exact (hf _).trans (ite_eq_right hY)

variable {n : ℕ} [NeZero n] {G : GaugeGroup N} {a s m m₀ : ℝ} {U V₁ V₂ : Config N n} {A₁ A₂ : Form1 N n} {lam : Form0 N n} {X : Finset (Site n)}

/-- **The transformation at the second end of a bond** (Core, `eq:third-gauge-relation`): `Ad_{U(b)}λ(b₊) = λ(b₋) + Ψ(-aA₂(b), Ψ(λ(b₋), aA₁(b))) - λ(b₋)`, if `(e^{iaA₁}U)^{e^{iλ}} = e^{iaA₂}U` on the bond and the fields are small there. -/
theorem Ad_eq_add_transitionStep (hU : LatticeKappa.IsGField G U) {μ : Fin 4} {x : Site n} (h₁ : V₁ μ x = expMul (a : ℂ) A₁ U μ x) (h₂ : V₂ μ x = expMul (a : ℂ) A₂ U μ x) (h : V₂ μ x = V₁.gauge (fun x ↦ expU (Complex.I • lam x)) μ x)
    (hx : ‖lam x‖ ≤ 1 / 1024) (hx' : ‖lam (x + unit n μ)‖ ≤ 1 / 1024) (hA : ‖((a : ℂ) • A₂ μ x, (a : ℂ) • A₁ μ x)‖ ≤ 1 / 1024) : Ad (U μ x) (lam (x + unit n μ)) = lam x + transitionStep (lam x) ((a : ℂ) • A₂ μ x, (a : ℂ) • A₁ μ x) := by
  have k₂ : ‖(a : ℂ) • A₂ μ x‖ ≤ 1 / 1024 := (norm_fst_le _).trans hA
  have k₁ : ‖(a : ℂ) • A₁ μ x‖ ≤ 1 / 1024 := (norm_snd_le _).trans hA
  have hw := norm_psi_le_two_mul (hx.trans (by norm_num)) (k₁.trans (by norm_num))
  rw [transitionStep, add_sub_cancel]
  refine eq_of_expU_I_smul_eq_of_small (by rw [GaugeGroup.opNorm_Ad (hU μ x)]; linarith only [hx']) ((norm_psi_le_two_mul (by rw [norm_neg]; linarith only [k₂]) (by linarith only [hw, hx, k₁])).trans_lt (by rw [norm_neg]; linarith only [hw, hx, k₁, k₂])) ?_
  rw [expU_I_smul_psi (by rw [norm_neg]; linarith only [k₂]) (by linarith only [hw, hx, k₁]), expU_I_smul_psi (hx.trans (by norm_num)) (k₁.trans (by norm_num)), expU_I_smul_neg, ← Ad_smul, ← expU_conj]
  rw [h₂, Config.gauge, h₁, expMul, expMul, mul_smul, mul_smul] at h
  have e := congrArg (fun W ↦ (expU (Complex.I • (a : ℂ) • A₂ μ x))⁻¹ * W * expU (Complex.I • lam (x + unit n μ)) * (U μ x)⁻¹) h
  simp only [inv_mul_cancel_left] at e
  rw [e]
  group

/-- **The bounds of the transformation between two frames** (Core, `prop:third-pair`(iii)): let `(e^{iaA₁}U)^{e^{iλ}} = e^{iaA₂}U` on the bonds of `X`, and let `A₁` and `A₂` have on `X`, with their first differences at `U`, the bound `m` in the unit `s ≥ a`.  If `‖λ‖ ≤ 2⁻¹⁰` on `X`, then `s‖D_Uλ‖` and `s²‖∇_UD_Uλ‖` are at most `2⁸m`. -/
theorem hasTwistBoundsOn_of_gauge_eq (ha : 0 < a) (has : a ≤ s) (hU : LatticeKappa.IsGField G U) (hm : m ≤ 1 / 1024) (h₁ : EqOnBondsIn X V₁ (expMul (a : ℂ) A₁ U)) (h₂ : EqOnBondsIn X V₂ (expMul (a : ℂ) A₂ U)) (h : EqOnBondsIn X V₂ (V₁.gauge fun x ↦ expU (Complex.I • lam x)))
    (hlam : ∀ x ∈ X, ‖lam x‖ ≤ m₀) (hm₀ : m₀ ≤ 1 / 1024) (hA₁ : ∀ b ∈ bondsIn X, s * ‖A₁ b.1 b.2‖ ≤ m) (hA₂ : ∀ b ∈ bondsIn X, s * ‖A₂ b.1 b.2‖ ≤ m) (hd₁ : ∀ x μ ν, plaqCorners x μ ν ⊆ X → s ^ 2 * ‖Dfw (a : ℂ) U μ (A₁ ν) x‖ ≤ m) (hd₂ : ∀ x μ ν, plaqCorners x μ ν ⊆ X → s ^ 2 * ‖Dfw (a : ℂ) U μ (A₂ ν) x‖ ≤ m) :
    HasTwistBoundsOn a s U X X m₀ (2 ^ 8 * m) lam := by
  have hs : 0 < s := ha.trans_le has
  have hq : a / s ≤ 1 := (div_le_one hs).2 has
  have hq₀ : 0 < a / s := div_pos ha hs
  have hna (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(a : ℂ) • Z‖ = a * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  -- the forms on a bond
  have hform {A : Form1 N n} (hA : ∀ b ∈ bondsIn X, s * ‖A b.1 b.2‖ ≤ m) {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : ‖(a : ℂ) • A ν x‖ ≤ a / s * m := by
    rw [hna, div_mul_eq_mul_div, le_div_iff₀ hs]
    have := mul_le_mul_of_nonneg_left (hA (ν, x) hb) ha.le
    linarith only [this]
  have hpair {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : ‖((a : ℂ) • A₂ ν x, (a : ℂ) • A₁ ν x)‖ ≤ a / s * m := (Prod.norm_def _).trans_le (max_le (hform hA₂ hb) (hform hA₁ hb))
  have hm' {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : 0 ≤ m := (by positivity : 0 ≤ s * ‖A₁ ν x‖).trans (hA₁ (ν, x) hb)
  have hqm {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : a / s * m ≤ 1 / 1024 := (mul_le_of_le_one_left (hm' hb) hq).trans hm
  have hstep {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : Ad (U ν x) (lam (x + unit n ν)) = lam x + transitionStep (lam x) ((a : ℂ) • A₂ ν x, (a : ℂ) • A₁ ν x) :=
    Ad_eq_add_transitionStep hU (h₁ (ν, x) hb) (h₂ (ν, x) hb) (h (ν, x) hb) ((hlam _ (mem_bondsIn.1 hb).1).trans hm₀) ((hlam _ (mem_bondsIn.1 hb).2).trans hm₀) ((hpair hb).trans (hqm hb))
  have hD {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : (a : ℂ) • D0 (a : ℂ) U lam ν x = transitionStep (lam x) ((a : ℂ) • A₂ ν x, (a : ℂ) • A₁ ν x) := by
    rw [D0, ← Ad_sub_eq_smul_Dfw ha.ne', hstep hb, add_sub_cancel_left]
  have hD₁ {ν : Fin 4} {x : Site n} (hb : (ν, x) ∈ bondsIn X) : ‖(a : ℂ) • D0 (a : ℂ) U lam ν x‖ ≤ 4 * (a / s * m) := by
    rw [hD hb]
    exact (norm_transitionStep_le ((hlam _ (mem_bondsIn.1 hb).1).trans hm₀) ((hpair hb).trans (hqm hb))).trans (mul_le_mul_of_nonneg_left (hpair hb) (by norm_num))
  refine ⟨fun x hx ↦ hlam x hx, fun b hb _ ↦ ?_, fun x _ μ ν hp ↦ ?_⟩
  · have k := hD₁ hb
    rw [hna, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hs] at k
    have k' : s * ‖D0 (a : ℂ) U lam b.1 b.2‖ ≤ 4 * m := le_of_mul_le_mul_left (by linarith only [k]) ha
    exact k'.trans (by linarith only [hm' hb])
  · obtain ⟨p₁, p₂, p₃, p₄⟩ := plaqCorners_subset_iff.1 hp
    have hbμ : (μ, x) ∈ bondsIn X := mem_bondsIn.2 ⟨p₁, p₂⟩
    have hbν : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨p₁, p₃⟩
    have hbν' : (ν, x + unit n μ) ∈ bondsIn X := mem_bondsIn.2 ⟨p₂, p₄⟩
    have hm₁ := hm' hbν
    -- the forms, transported along the bond
    have hdiff {A : Form1 N n} (hd : ∀ x μ ν, plaqCorners x μ ν ⊆ X → s ^ 2 * ‖Dfw (a : ℂ) U μ (A ν) x‖ ≤ m) : ‖Ad (U μ x) ((a : ℂ) • A ν (x + unit n μ)) - (a : ℂ) • A ν x‖ ≤ (a / s) ^ 2 * m := by
      rw [Ad_smul, ← smul_sub, Ad_sub_eq_smul_Dfw ha.ne', hna, hna, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hd x μ ν hp) (sq_nonneg a)
      linarith only [this]
    have hAd (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (U μ x) Z‖ = ‖Z‖ := GaugeGroup.opNorm_Ad (hU μ x) Z
    obtain ⟨p, hp₀⟩ : ∃ p, p = ((a : ℂ) • A₂ ν x, (a : ℂ) • A₁ ν x) := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = (Ad (U μ x) ((a : ℂ) • A₂ ν (x + unit n μ)), Ad (U μ x) ((a : ℂ) • A₁ ν (x + unit n μ))) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = Ad (U μ x) (lam (x + unit n μ)) - lam x := ⟨_, rfl⟩
    have hpn : ‖p‖ ≤ a / s * m := by
      rw [hp₀, Prod.norm_def]
      exact max_le (hform hA₂ hbν) (hform hA₁ hbν)
    have hpn' : ‖p'‖ ≤ a / s * m := by
      rw [hp', Prod.norm_def]
      exact max_le ((hAd _).trans_le (hform hA₂ hbν')) ((hAd _).trans_le (hform hA₁ hbν'))
    have hpd : ‖p' - p‖ ≤ (a / s) ^ 2 * m := by
      rw [hp₀, hp', Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (hdiff hd₂) (hdiff hd₁)
    have hwn : ‖w‖ ≤ 4 * (a / s * m) := by
      rw [hw, Ad_sub_eq_smul_Dfw ha.ne']
      exact hD₁ hbμ
    have hq₁ := hqm hbν
    have hXw : lam x + w = Ad (U μ x) (lam (x + unit n μ)) := by rw [hw, add_sub_cancel]
    have key : (a : ℂ) • (a : ℂ) • Dfw (a : ℂ) U μ (D0 (a : ℂ) U lam ν) x = (transitionStep (lam x + w) p' - transitionStep (lam x + w) p) + (transitionStep (lam x + w) p - transitionStep (lam x) p) := by
      have e₁ := hD hbν'
      have e₂ := hD hbν
      have e₃ := Ad_sub_eq_smul_Dfw ha.ne' U (D0 (a : ℂ) U lam ν) μ x
      rw [← e₃, smul_sub, ← Ad_smul]
      rw [e₁, e₂, Ad_transitionStep, sub_add_sub_cancel, hXw, hp₀, hp']
    have k₁ := norm_transitionStep_sub_le (X := lam x + w) (p := p) (p' := p') (by rw [hXw, hAd]; exact (hlam _ p₂).trans hm₀) (hpn.trans hq₁) (hpn'.trans hq₁)
    have k₂ := norm_transitionStep_add_sub_le (X := lam x) (w := w) (p := p) ((hlam _ p₁).trans hm₀) (by linarith only [hwn, hq₁]) (by linarith only [hpn, hq₁])
    have k₃ := mul_le_mul hwn hpn (norm_nonneg _) (by positivity)
    have k₄ : (a / s * m) * (a / s * m) ≤ (a / s) ^ 2 * m * (1 / 1024) := by
      have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (a / s) ^ 2 * m)
      linarith only [this]
    have k₅ := (congrArg norm key).trans_le (norm_add_le _ _)
    rw [hna, hna] at k₅
    have k₆ : a * (a * ‖Dfw (a : ℂ) U μ (D0 (a : ℂ) U lam ν) x‖) ≤ 2 ^ 8 * ((a / s) ^ 2 * m) := by linarith only [k₁, k₂, k₃, k₄, k₅, hpd, (by positivity : 0 ≤ (a / s) ^ 2 * m)]
    rw [div_pow, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)] at k₆
    exact le_of_mul_le_mul_left (by linarith only [k₆]) (by positivity : 0 < a ^ 2)

end CoreLean.WilsonLoop

end
