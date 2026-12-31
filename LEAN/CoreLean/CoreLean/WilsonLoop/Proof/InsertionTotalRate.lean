module

public import CoreLean.WilsonLoop.Proof.RegularInsertionTotal
public import CoreLean.WilsonLoop.Proof.StoppingRates

/-!
# The total of the insertions tends to zero with the coupling — [WL] `eq:nonvanishing-quantities`

[WL] `eq:nonvanishing-quantities` bounds the total `I_*(𝒞)` of the insertions (`eq:insertion-total`)
by `F_I(c_𝒞) h_I(ḡ) Σ_i P_q(C_i)`, with `F_I` nondecreasing and `h_I(ḡ) → 0`, and
`lem:stopping-sizes`(iv) uses the rate `I_*(C) ≤ C ḡ² (log ḡ⁻²)^{m'}`.  Here

`I_*(𝒞) ≤ F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`

at the stopping step, with an explicit factor `F(c)` of the constants of the class, which is
nondecreasing in them (`DressedRunConstants.insertionFactor`), a number `B` which depends on the
constants of the construction and on the rates of the class only, and the exponent
`m' = r + 7p₀ + r_F + 1` (`PreCouplingConstants.insertionExponent`), `r_F` the exponent of the
cascade, which does not depend on `γ`.

The amplitudes `ρ̄`, `𝔞̄` and `S^𝐑` are at most a constant times `ĝ_{K'}² (1 + log ĝ_{K'}⁻²)^{6p₀}`
(`Proof/StoppingRates.lean`).  The scale `a_{K'} = L³ M R_{K'-1}` and the quotient
`ε̄_{K'}/min(α_{0,K'}, α_{1,K'})` are at most powers of `log ĝ_{K'}⁻²`, and `ĝ_{K'} ≤ ḡ`.

## Main definitions

* `DressedRunConstants.insertionFactor`: the factor `F(c)`.
* `PreCouplingConstants.insertionExponent`: the exponent `m'`.

## Main statements

* `ParameterConstants.TubeSetting.pow_stoppingIndex_sub_le`: `a_{K'} ≤ 2^r L⁴ M (log ĝ_{K'}⁻²)^r`.
* `ParameterConstants.TubeSetting.exists_insertionTotal_le`:
  `I_*(𝒞) ≤ F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` at every step `n` whose scale `a_n` is at most a
  power of `log ĝ_n⁻²`.
* `ParameterConstants.TubeSetting.exists_insertionTotal_stoppingIndex_le`:
  **[WL] `eq:nonvanishing-quantities` for `I_*(𝒞)`**, at the stopping step, with the rate of
  `lem:stopping-sizes`(iv).
* `ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le` bounds
  the ordinary insertions and the cross species on every term, including those with large fields.
* `ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le`: the sum over the
  families on `ℓ₀` is at most `e^{F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)} - 1`.

## Implementation notes

* **The bound of the plaquettes of the background.**  `insertionTotal` takes a number `e` which
  bounds them in the units of the step.  The statements are for `e = K_b ε̄_n`, with any `K_b ≥ 0`
  and the threshold `ε̄_n` of the backgrounds of the cascade.  On a chain run the regular sum of
  every term uses `K_b = L² max(K_b', 1)`, with the constant `K_b'` of the layer bounds of the
  history and one layer crossing at the inner boundary of `Ω_n`
  (`ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le`); [WL] has
  `2 c_σ (1 + 2κ_s) B₃ ε_n`.  Both are `ĝ_n` times a power of `log ĝ_n⁻²`.
* **The exponent.**  [WL] does not give a value of `m'`.  Its proof leads to
  `r + 5p₀ - min(q₀, q₁)` for the first term of `eq:insertion-total`, to `r + 4p₀` for the second
  and to at most `r + 6p₀` for the cross total.  Here all terms are bounded with the power `6p₀` of
  `𝔞̄`, the gain of the radii `α_{0,n}`, `α_{1,n}` is not used, and the threshold `ε̄_n` has the
  additional power `r_F + 1`.
* **The cross total** is bounded without its exponentials, and without a condition on `γ_q`.

## References

* [WL] `eq:nonvanishing-quantities`, `eq:insertion-total`, `eq:cross-total`, `eq:sup-amplitudes`,
  `eq:stopping-identity-index`, `lem:tube-cubes`, `lem:stopping-sizes`(iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-- `S_wr(b)` decreases in `b > 0`. -/
theorem wrapSum_le_wrapSum {L b b' : ℝ} (hb : 0 < b) (hL : 2 ≤ L) (h : b ≤ b') :
    wrapSum L b' ≤ wrapSum L b := by
  refine (summable_wrapSum (hb.trans_le h) hL).tsum_le_tsum (fun i ↦ ?_) (summable_wrapSum hb hL)
  gcongr

/-- The four terms of `eq:insertion-total` and `eq:cross-total` over the perimeter, against one
number: `v` is the size of the amplitudes, `Q` and `w` the quotient of the thresholds and the
wrapping sum with their bounds `H μ` and `W`, and `μ ≥ 1` the power of the logarithm. -/
private theorem insertionTerms_le {Cχ Cρ CS Ccr X CR Sw H W Q w v μ : ℝ} (hCχ : 0 ≤ Cχ)
    (hCρ : 0 ≤ Cρ) (hCS : 0 ≤ CS) (hCcr : 0 ≤ Ccr) (hX : 0 ≤ X) (hCR : 0 ≤ CR) (hSw : 0 ≤ Sw)
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hv : 0 ≤ v) (hμ : 1 ≤ μ) (hQ : Q ≤ H * μ) (hw : w ≤ W) :
    Cχ * Sw * (Cρ * v) * Q + 2 * CS * (Cρ * v) * w + (10 * Ccr * (X * v) + 10 * CR * v) ≤
      (Cρ * (Cχ + CS) + Ccr * X + CR) * ((Sw * H + 2 * W + 10) * (v * μ)) := by
  have hvμ : v ≤ v * μ := le_mul_of_one_le_right hv hμ
  have hSH : 0 ≤ Sw * H := mul_nonneg hSw hH
  have hvμ0 : 0 ≤ v * μ := hv.trans hvμ
  have t₁ : Cχ * Sw * (Cρ * v) * Q ≤ Cρ * Cχ * ((Sw * H + 2 * W + 10) * (v * μ)) :=
    calc _ ≤ Cχ * Sw * (Cρ * v) * (H * μ) := by gcongr
      _ = Cρ * Cχ * (Sw * H * (v * μ)) := by ring
      _ ≤ _ := by gcongr; linarith
  have t₂ : 2 * CS * (Cρ * v) * w ≤ Cρ * CS * ((Sw * H + 2 * W + 10) * (v * μ)) :=
    calc _ ≤ 2 * CS * (Cρ * v) * W := by gcongr
      _ = Cρ * CS * (2 * W * v) := by ring
      _ ≤ _ := by gcongr; linarith
  have h10 : 10 * v ≤ (Sw * H + 2 * W + 10) * (v * μ) := by gcongr; linarith
  have t₃ : 10 * Ccr * (X * v) ≤ Ccr * X * ((Sw * H + 2 * W + 10) * (v * μ)) :=
    calc _ = Ccr * X * (10 * v) := by ring
      _ ≤ _ := by gcongr
  have t₄ : 10 * CR * v ≤ CR * ((Sw * H + 2 * W + 10) * (v * μ)) :=
    calc _ = CR * (10 * v) := by ring
      _ ≤ _ := by gcongr
  linear_combination t₁ + t₂ + t₃ + t₄

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- **The factor `F(c)` of the constants of the class in the bound of `I_*(𝒞)`** ([WL]
`eq:nonvanishing-quantities`: "nondecreasing functions `F_E` and `F_I`"):
`C_ρ (C_χ + C_{S'}) + C_cr (C_τ² + C_ρ) + C^𝐑_cr`. -/
def insertionFactor (c : DressedRunConstants Λ A₁ p₀) : ℝ :=
  c.params.Cρ * (c.Cχ + c.CS') + c.remainder.Ccr * (c.params.Cτ ^ 2 + c.params.Cρ) + c.CRcr

theorem insertionFactor_nonneg (c : DressedRunConstants Λ A₁ p₀) : 0 ≤ c.insertionFactor := by
  have := c.params.Cρ_nonneg
  have := c.Cχ_nonneg
  have := c.CS'_nonneg
  have := c.remainder.Ccr_nonneg
  have := c.CRcr_nonneg
  unfold insertionFactor
  positivity

theorem monotone_insertionFactor :
    Monotone (insertionFactor : DressedRunConstants Λ A₁ p₀ → ℝ) := fun c c' h ↦ by
  have := c'.params.Cρ_nonneg
  have := c.params.Cρ_nonneg
  have := c.params.Cτ_nonneg
  have := c.Cχ_nonneg
  have := c.CS'_nonneg
  have := c'.remainder.Ccr_nonneg
  unfold insertionFactor
  gcongr
  exacts [h.params_le.Cρ_le, h.Cχ_le, h.CS'_le, h.remainder_le.Ccr_le, h.params_le.Cτ_le,
    h.params_le.Cρ_le, h.CRcr_le]

end DressedRunConstants

namespace PreCouplingConstants

variable {L : ℕ} (C : PreCouplingConstants L)

/-- The exponent `p₀ + r_F + 1` of the logarithm in the thresholds `ε̄_n` of the backgrounds of the
cascade (`AdmissibleConstants.cascadeBackgroundThreshold`), `r_F` the exponent of the cascade. -/
def backgroundExponent : ℝ := C.p₀ + C.cascadeExponent + 1

/-- **The exponent `m' = r + (p₀ + r_F + 1) + 6p₀`** of the logarithm in the bound of `I_*(𝒞)`
([WL] `lem:stopping-sizes`(iv)): `r` from the scale `a_{K'}`, `p₀ + r_F + 1` from the thresholds of
the backgrounds, `6p₀` from the amplitudes. -/
def insertionExponent : ℝ := C.r + C.backgroundExponent + 6 * C.p₀

theorem backgroundExponent_nonneg : 0 ≤ C.backgroundExponent :=
  add_nonneg (add_nonneg C.p₀_nonneg C.cascadeExponent_pos.le) zero_le_one

theorem insertionExponent_nonneg : 0 ≤ C.insertionExponent := by
  have := C.backgroundExponent_nonneg
  have := C.p₀_nonneg
  unfold insertionExponent
  positivity

end PreCouplingConstants

variable {N : ℕ} {G : GaugeGroup N}

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The cross total without its exponentials** ([WL], the proof of `prop:nonvanishing`: "The cross
total is at most `Σ_i P_{K'}(C_i)` times `10 C_cr 𝔞̄ + 10 C^𝐑_cr S^𝐑(ḡ)`"). -/
theorem crossTotal_le (S : PC.TubeSetting) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ} (E : Ensemble (S.cubeSystem.cellNum j₀) G)
    (K' : ℕ) {abar SR : ℝ} (habar : 0 ≤ abar) (hSR : 0 ≤ SR) :
    S.crossTotal c E K' abar SR ≤ E.perimeterSum * (L : ℝ) ^ (j₀ - K') *
      (10 * c.remainder.Ccr * abar + 10 * c.CRcr * SR) := by
  have hCcr := c.remainder.Ccr_nonneg
  have hCR := c.CRcr_nonneg
  have hνx := c.remainder.νx_pos.le
  have hν := c.ν_pos.le
  have hU : 0 ≤ unitConstant Λ := by unfold unitConstant; positivity
  refine (S.crossTotal_le_of_one_le hΛ K' habar hSR).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right (by positivity) ?_)
    (mul_le_of_le_one_right (by positivity) ?_)) (by positivity)
  all_goals exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- **The scale of the stopping step is at most a power of the logarithm** ([WL]
`eq:stopping-identity-index`, `lem:tube-cubes`: "the numbers `P_{K'}(C) = P_q(C) L³ M R_{K'-1}` are
at most a constant times `P_q(C) (log ĝ_{K'}⁻²)^r`"): for a stopping index `j_q < K` and
`K' = K - j_q ≤ k`, `a_{K'} = L^{j_q - q} ≤ 2^r L⁴ M (log ĝ_{K'}⁻²)^r`. -/
theorem pow_stoppingIndex_sub_le (S : PC.TubeSetting) {q : ℕ}
    (hq : (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K)
    (hk : S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.k) :
    (L : ℝ) ^ ((PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - q) ≤
      2 ^ PC.r * L ^ 4 * L ^ PC.m * Real.log (S.ref
        (S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) ^ (-2 : ℤ)) ^ PC.r := by
  have h := S.pow_stoppingIndex_sub_eq q hq
  set jq := (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q
  have h2 := S.two_le_log_ref (S.K - jq - 1)
  have hlog := S.log_ref_le_two_mul_log_ref_succ (n := S.K - jq - 1) (by omega)
  rw [show S.K - jq - 1 + 1 = S.K - jq by omega] at hlog
  have hR := S.R_le_mul_log_rpow (S.K - jq - 1)
  rw [Real.rpow_natCast] at hR
  calc (L : ℝ) ^ (jq - q) = L ^ 3 * L ^ PC.m * S.cubeSystem.R (S.K - jq - 1) := by
        rw [← Nat.cast_pow, h]
        simp [CubeSystem.M]
    _ ≤ L ^ 3 * L ^ PC.m * (L * (2 * Real.log (S.ref (S.K - jq) ^ (-2 : ℤ))) ^ PC.r) := by
        gcongr
        exact hR.trans (by gcongr)
    _ = _ := by rw [mul_pow]; ring

/-- The number `M` of the bonds of a cube of `π_n` is at most the number of the sites of the lattice
of the order `n` per side. -/
theorem M_le_cellNum (S : PC.TubeSetting) {n : ℕ} (hn : n ≤ S.k) :
    S.cubeSystem.M ≤ S.cubeSystem.cellNum n := by
  have := S.cubeSystem.fits n hn
  exact (Nat.pow_le_pow_right S.cubeSystem.L_pos
    (by omega : S.cubeSystem.eM ≤ S.cubeSystem.mT + S.cubeSystem.k - n)).trans
    (Nat.le_mul_of_pos_left _ two_pos)

/-- **The background thresholds against the radii** ([WL], the proof of `prop:nonvanishing`:
"`ε_{K'}/min(α_{0,K'}, α_{1,K'})` is a power of `log ĝ_{K'}⁻²`"), for the thresholds `ε̄_n` of the
cascade: there is `D ≥ 0` with `ε̄_n / min(α_{0,n}, α_{1,n}) ≤ D (log ĝ_n⁻²)^{p₀ + r_F + 1}` on
every tube setting. -/
theorem exists_cascadeBackgroundThreshold_div_le
    (hPC : PC.toConstructionExponents.IsStageZero) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) (n : ℕ),
      PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n /
          min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) ≤
        D * Real.log (S.ref n ^ (-2 : ℤ)) ^ PC.backgroundExponent := by
  have hL : 1 ≤ L := le_trans (by norm_num) PC.three_le_L
  have hq₀ := hPC.q₀_pos.le
  have hq₁ := PC.q₁_nonneg
  have hC : 0 ≤ PC.admissibleConstants.cascadeCoeff L * PC.A₀ :=
    mul_nonneg (zero_le_one.trans (PC.admissibleConstants.one_le_cascadeCoeff hL)) PC.A₀_pos.le
  have hα : 0 < min PC.Cα₀ PC.Cα₁ := lt_min PC.Cα₀_pos PC.Cα₁_pos
  refine ⟨PC.admissibleConstants.cascadeCoeff L * PC.A₀ / min PC.Cα₀ PC.Cα₁, by positivity,
    fun S x n ↦ ?_⟩
  have hu := S.ref_pos n
  have hl := S.two_le_log_ref n
  rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold hu (S.ref_lt_one n)]
  change couplingThreshold (_ * PC.A₀) (PC.p₀ + _ + 1) _ /
    min (couplingThreshold PC.Cα₀ PC.q₀ _) (couplingThreshold PC.Cα₁ PC.q₁ _) ≤ _
  unfold couplingThreshold
  set l := Real.log (S.ref n ^ (-2 : ℤ))
  have hmin : min PC.Cα₀ PC.Cα₁ * S.ref n ≤
      min (PC.Cα₀ * S.ref n * l ^ PC.q₀) (PC.Cα₁ * S.ref n * l ^ PC.q₁) := by
    have h : ∀ {C q : ℝ}, 0 < C → 0 ≤ q → min PC.Cα₀ PC.Cα₁ ≤ C →
        min PC.Cα₀ PC.Cα₁ * S.ref n ≤ C * S.ref n * l ^ q := fun hC hq hle ↦
      (mul_le_mul_of_nonneg_right hle hu.le).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) hq))
    exact le_min (h PC.Cα₀_pos hq₀ (min_le_left _ _)) (h PC.Cα₁_pos hq₁ (min_le_right _ _))
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hmin).trans (le_of_eq ?_)
  field_simp
  rfl

/-- **`I_*(𝒞) ≤ F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`** ([WL] `eq:nonvanishing-quantities`,
`lem:stopping-sizes`(iv)) at a step `n` whose scale `a_n = L^{j₀ - n}` on the lattice of the
ensemble is at most `D (log ĝ_n⁻²)^p`.  For the constants of the construction with the conditions of
stage 0, the rates of the class `c₁` and `K_b ≥ 0` there is `B ≥ 0` such that for all constants
`c ≥ c₁` of the class (the same rates, larger amplitudes), on every tube setting and history, there
are bounds `ρ̄`, `𝔞̄`, `S^𝐑` of the amplitudes of the steps `j ≤ n` with which the total of the
insertions (`insertionTotal`), at the bound `e = K_b ε̄_n` of the plaquettes of the background, is
at most `F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` for every ensemble `𝒞`, with
`m' = p + (p₀ + r_F + 1) + 6p₀`.  The factor `F(c)` is `DressedRunConstants.insertionFactor`. -/
theorem exists_insertionTotal_le (hPC : PC.toConstructionExponents.IsStageZero) {Λ : ℝ}
    (hΛ : 0 < Λ) (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) {D p Kb : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p)
    (hKb : 0 ≤ Kb) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {j₀ n : ℕ}, n ≤ S.k →
      (L : ℝ) ^ (j₀ - n) ≤ D * Real.log (S.ref n ^ (-2 : ℤ)) ^ p →
      ∃ rhobar abar SR : ℝ, 0 ≤ abar ∧ 0 ≤ SR ∧
        (∀ j ≤ n, c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar) ∧
        (∀ j ∈ Icc 1 n, c.params.amplitude (S.parameterSystem x).coupling j ≤ abar) ∧
        (∀ j ∈ Icc 1 n, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
          ((S.parameterSystem x).coupling j) ≤ SR) ∧
        ∀ E : Ensemble (S.cubeSystem.cellNum j₀) G,
          S.insertionTotal c x E n
              (Kb * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n) rhobar abar SR ≤
            c.insertionFactor * (B * (S.tube.gbar ^ 2 *
              (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^
                (p + PC.backgroundExponent + 6 * PC.p₀))) * E.perimeterSum := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) PC.three_le_L
  obtain ⟨A, hA0, hA⟩ := exists_run_amplitudes_le_sq_mul_log hPC c₁.params.cτ_pos
    c₁.remainder.cstar_pos
  obtain ⟨D₂, hD₂, hquot⟩ := exists_cascadeBackgroundThreshold_div_le hPC
  have hp₂ := PC.backgroundExponent_nonneg
  set p₂ := PC.backgroundExponent
  have hp₀ : 0 ≤ PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  have hm' : 0 ≤ p + p₂ + 6 * PC.p₀ := by positivity
  obtain ⟨A₃, hA₃0, hA₃⟩ := Real.exists_sq_mul_one_add_log_rpow_le hm' 1
  have hw := wrapSum_nonneg (Nat.cast_nonneg L) c₁.catt
  have ht := tailSum_nonneg c₁.tailRate 1
  -- the number which collects the constants of the four terms
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = tailSum c₁.tailRate 1 * (Kb * D₂) + 2 * wrapSum L c₁.catt + 10 :=
    ⟨_, rfl⟩
  have hT₁ : 0 ≤ tailSum c₁.tailRate 1 * (Kb * D₂) := by positivity
  refine ⟨T * A * D * A₃, by rw [hT]; positivity,
    fun c hc S x hx j₀ n hn ha ↦ ?_⟩
  have hu := S.ref_pos n
  have hCρ := c.params.Cρ_nonneg
  have hCcr := c.remainder.Ccr_nonneg
  have hCR := c.CRcr_nonneg
  have hCχ := c.Cχ_nonneg
  have hCS := c.CS'_nonneg
  have hcstar := hc.remainder_le.cstar_eq
  have hl := S.two_le_log_ref n
  have hrun : ∀ j ≤ n, _ := fun j hj ↦ hA S hx hn le_rfl (S.ref_lt_one n).le j hj
  have hquot := hquot S x n
  have hA₃ := hA₃ _ _ hu (S.ref_lt_one n).le S.tube.gbar_pos S.gbar_lt_one.le
    (by rw [one_mul]; exact S.tube.ref_le_gbar _)
  set l := Real.log (S.ref n ^ (-2 : ℤ)) with hl_def
  -- the common size of the amplitudes
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = A * (S.ref n ^ 2 * (1 + l) ^ (6 * PC.p₀)) := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv₄ : A * (S.ref n ^ 2 * (1 + l) ^ (4 * PC.p₀)) ≤ v := by
    rw [hv]
    gcongr <;> linarith
  have hv₀ : A * S.ref n ^ 2 ≤ v := by
    rw [hv]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by positivity))
  refine ⟨c.params.Cρ * v, (c.params.Cτ ^ 2 + c.params.Cρ) * v, v, by positivity, hv0,
    fun j hj ↦ ((hrun j hj).1 _ hc.params_le.cτ_eq.symm).1.trans (by gcongr),
    fun j hj ↦ hv ▸ ((hrun j (mem_Icc.1 hj).2).1 _ hc.params_le.cτ_eq.symm).2.2, fun j hj ↦ ?_,
    fun E ↦ ?_⟩
  · have h := (hrun j (mem_Icc.1 hj).2).2
    rw [hcstar] at h
    refine le_trans (le_mul_of_one_le_left (rAmplitude_nonneg _ _ _) (one_le_pow₀ ?_))
      (h.trans hv₀)
    exact Nat.one_le_cast.2 (pow_pos S.cubeSystem.L_pos _)
  have htail : c.tailRate = c₁.tailRate := by
    rw [DressedLoopConstants.tailRate, ← hc.toDressedLoopConstants_eq]
    rfl
  have hcatt : c.catt = c₁.catt := by rw [← hc.toDressedLoopConstants_eq]
  have hl₂ : 1 ≤ l ^ p₂ := Real.one_le_rpow (by linarith) hp₂
  have hP : (0 : ℝ) ≤ E.perimeterSum := Nat.cast_nonneg _
  -- the wrapping term
  have hwrap : wrapSum L (c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M) ≤
      wrapSum L c₁.catt := by
    have hM : (0 : ℝ) < S.cubeSystem.M := by exact_mod_cast pow_pos S.cubeSystem.L_pos _
    have hMN : (S.cubeSystem.M : ℝ) ≤ S.cubeSystem.cellNum n :=
      Nat.cast_le.2 (S.M_le_cellNum hn)
    refine wrapSum_le_wrapSum c₁.catt_pos hL ?_
    rw [hcatt, mul_div_assoc]
    exact le_mul_of_one_le_right c₁.catt_pos.le ((one_le_div hM).2 hMN)
  have hbr := insertionTerms_le (X := c.params.Cτ ^ 2 + c.params.Cρ) (v := v) hCχ hCρ hCS
    hCcr (by positivity) hCR ht (mul_nonneg hKb hD₂) hw hv0 hl₂
    (Q := Kb * (PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n /
      min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)))
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hquot hKb) hwrap
  rw [← hT] at hbr
  -- the powers of the logarithm, at `ĝ_n` and at `ḡ`
  have hlog : l ^ p * l ^ p₂ * v ≤ A * (A₃ * (S.tube.gbar ^ 2 *
      (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^ (p + p₂ + 6 * PC.p₀))) := by
    calc l ^ p * l ^ p₂ * v
        ≤ (1 + l) ^ p * (1 + l) ^ p₂ * (A * (S.ref n ^ 2 * (1 + l) ^ (6 * PC.p₀))) := by
          rw [hv]
          gcongr <;> linarith
      _ = A * (S.ref n ^ 2 * (1 + l) ^ (p + p₂ + 6 * PC.p₀)) := by
          rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
          ring
      _ ≤ _ := by gcongr
  have hF := c.insertionFactor_nonneg
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  calc S.insertionTotal c x E n _ _ _ _
      ≤ E.perimeterSum * (L : ℝ) ^ (j₀ - n) *
          (c.insertionFactor * (T * (v * l ^ p₂))) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hbr (by positivity))
        rw [mul_add, insertionTotal, htail, mul_div_assoc, mul_div_assoc Kb]
        exact add_le_add le_rfl
          (S.crossTotal_le hΛ.le c E n (by positivity) (by positivity))
    _ ≤ E.perimeterSum * (D * l ^ p) * (c.insertionFactor * (T * (v * l ^ p₂))) := by
        gcongr
    _ = c.insertionFactor * (T * D * (l ^ p * l ^ p₂ * v)) * E.perimeterSum := by ring
    _ ≤ c.insertionFactor * (T * D * (A * (A₃ * (S.tube.gbar ^ 2 * (1 + Real.log
          (S.tube.gbar ^ (-2 : ℤ))) ^ (p + p₂ + 6 * PC.p₀))))) * E.perimeterSum := by gcongr
    _ = _ := by ring

/-- **[WL] `eq:nonvanishing-quantities` for `I_*(𝒞)`**, with the rate of `lem:stopping-sizes`(iv):
`I_*(𝒞) ≤ F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` at the stopping step `K' = K - j_q`.  For the
constants of the construction with the conditions of stage 0, the rates of the class `c₁` and
`K_b ≥ 0` there is `B ≥ 0` such that for all constants `c ≥ c₁` of the class (the same rates, larger
amplitudes), on every tube setting and history, at every level `q` with `j_q < K` and `K' ≤ k`,
there are bounds `ρ̄`, `𝔞̄`, `S^𝐑` of the amplitudes of the steps `j ≤ K'` with which the total of
the insertions, at the bound `e = K_b ε̄_{K'}` of the plaquettes of the background, is at most
`F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` for every ensemble `𝒞` on `𝕋_q`,
with the exponent `m'` of `PreCouplingConstants.insertionExponent`. -/
theorem exists_insertionTotal_stoppingIndex_le (hPC : PC.toConstructionExponents.IsStageZero)
    {Λ : ℝ} (hΛ : 0 < Λ) (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) {Kb : ℝ} (hKb : 0 ≤ Kb) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {q K' : ℕ}, (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q < S.K →
      K' = S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q → K' ≤ S.k →
      ∃ rhobar abar SR : ℝ, 0 ≤ abar ∧ 0 ≤ SR ∧
        (∀ j ≤ K', c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar) ∧
        (∀ j ∈ Icc 1 K', c.params.amplitude (S.parameterSystem x).coupling j ≤ abar) ∧
        (∀ j ∈ Icc 1 K', rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
          ((S.parameterSystem x).coupling j) ≤ SR) ∧
        ∀ E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G,
          S.insertionTotal c x E K'
              (Kb * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref K') rhobar abar SR ≤
            c.insertionFactor * (B * (S.tube.gbar ^ 2 *
              (1 + Real.log (S.tube.gbar ^ (-2 : ℤ))) ^ PC.insertionExponent)) *
                E.perimeterSum := by
  obtain ⟨B, hB0, hB⟩ := exists_insertionTotal_le (G := G) hPC hΛ c₁
    (D := 2 ^ PC.r * L ^ 4 * L ^ PC.m) (by positivity) (Nat.cast_nonneg PC.r) hKb
  refine ⟨B, hB0, fun c hc S x hx q K' hq hK' hk ↦ hB c hc S hx hk ?_⟩
  subst hK'
  rw [Real.rpow_natCast]
  convert S.pow_stoppingIndex_sub_le hq hk using 2
  omega

end ParameterConstants.TubeSetting

/-- **The regular groups on every term at the stopping step, against `ḡ`** ([WL] `lem:term-bound`,
"The other terms": "the regular sum is bounded as on `ℓ₀` by `prop:old-regions`(ii)", with
`eq:nonvanishing-quantities`).  For the constants of the construction with the conditions of
stage 0, the rates of the class `c₁` and the numbers `P`, `O`, `Hc` of the runs there is `B ≥ 0`
such that for all constants `c ≥ c₁` of the class, on every chain run, at a field of the support of
a term of the stopping step `K' = K - j_q`, for the loops of an ensemble `𝒞` on `𝕋_q`, the sum over
the traversals of the step of the right sides of `eq:insertion-bound` with the constants of `ℓ₀`
(`ordinaryInsertionBound`) plus `Σ_{1 ≤ j ≤ K'} 2^{K'-j+1} A^×_j` is at most
`F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`.

We apply `ParameterConstants.TubeSetting.regularInsertionTotal_le_insertionTotal` to the
layer bounds of the supported field. The cascade thresholds increase along the history, so
`max K_b 1` times the final threshold bounds all layers. The additional factor `L²` at a
plaquette crossing layers is absorbed in the uniform constant `B`. -/
theorem ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le
    [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
    (hPC : PC.toConstructionExponents.IsStageZero) {Λ : ℝ} (hΛ : 0 < Λ)
    (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ},
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q < Z.setting.K →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q) →
      1 ≤ c.ν / (2 * unitConstant Λ) / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q) →
      ∀ z : Z.TermField, z.n = Z.setting.K -
        (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q →
      ∀ {x : ℕ → ℝ}, Z.setting.tube.IsHistory Z.setting.K Z.setting.k x →
      ∀ {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
        (hj : Z.setting.K - q ≤ Z.setting.mT + Z.setting.k),
      ∑ 𝔫 ∈ loopTraversals (Z.setting.loopPath hj E) (Z.setting.cubeSystem.L ^ z.n),
          ordinaryInsertionBound c.toDressedLoopConstants (Z.setting.runBounds c x E z.n)
            z.term.label (Z.setting.loopPath hj E) (z.term.backgroundField z.y) 𝔫 +
        ∑ j ∈ Icc 1 z.n, (Z.setting.runBounds c x E z.n).crossGrowth j *
          (Z.setting.runBounds c x E z.n).crossBound j ≤
      c.insertionFactor * (B * (Z.setting.tube.gbar ^ 2 *
        (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^ PC.insertionExponent)) *
          E.perimeterSum := by
  set A := max (Hc.Kb P.K.B₃) 1
  have hA : 0 < A := one_pos.trans_le (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ :=
    ParameterConstants.TubeSetting.exists_insertionTotal_stoppingIndex_le (G := G) hPC hΛ c₁
      (Kb := (L : ℝ) ^ 2 * A) (by positivity)
  refine ⟨B, hB0, fun c hc Z q hq h₁ h₂ z hz x hx E hj ↦ ?_⟩
  obtain ⟨rhobar, abar, SR, habar, hSR, hρ, hα, hα', hI⟩ := hB c hc Z.setting hx hq hz z.n_le
  have hjq : q ≤ (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q :=
    StoppingData.level_le_stoppingIndex Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le q
  have hsub : Z.setting.K - q - z.n =
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q := by omega
  rw [← hsub] at h₁ h₂
  have hε (j : ℕ) : 0 < PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref j :=
    AdmissibleConstants.cascadeBackgroundThreshold_pos PC.odd_L.pos
      (Z.setting.ref_pos j) (Z.setting.ref_lt_one j)
  refine le_trans ?_ (hI E)
  rw [mul_assoc ((L : ℝ) ^ 2)]
  refine ParameterConstants.TubeSetting.regularInsertionTotal_le_insertionTotal hj z.n_le
    z.one_le (by omega) hΛ z.layerPlaquettesLE (mul_pos hA (hε z.n)) ?_
    hρ habar hSR hα hα' h₁ h₂
  intro j hjn
  have hKb := (congrArg Hc.Kb Z.hasPreCouplingNumbers.B₃_eq).le.trans (le_max_left _ 1)
  exact mul_le_mul hKb (Z.hasPlaquetteHistories.2.cascadeBackgroundThreshold_le hjn)
    (hε j).le hA.le

/-- **The sum over the families on `ℓ₀` at the stopping step, against `ḡ`** ([WL] `lem:term-bound`
with `eq:nonvanishing-quantities`).  For the constants of the construction with the conditions of
stage 0, the rates of the class `c₁` and the numbers `P`, `O`, `Hc` of the runs there is
`B ≥ 0` such that for all constants `c ≥ c₁` of the class, on every chain run, at a field of the
support of a term of the stopping step `K' = K - j_q` without large-field regions, for a dressed
loop of the class with the bounds of the run and the loops of an ensemble `𝒞` on `𝕋_q`,

`|Σ_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)| ≤ e^{F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)} - 1`.

The conditions `ν_× a_{K'}/M ≥ 1` and `ν a_{K'}/(2 u_⋆ M) ≥ 1` of `lem:cross-total` hold for `γ_q`
at most a number which depends on the rates and on `Λ_*` only
(`ParameterConstants.TubeSetting.exists_one_le_div_M_mul_pow_stoppingIndex_sub`), so that they can
be part of the bound `γ_♯` of the stopping couplings, which is chosen before `γ`.  The number `B`
depends on the constants at `γ`, the exponent `m'` (`PreCouplingConstants.insertionExponent`) does
not. -/
theorem ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le
    [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
    (hPC : PC.toConstructionExponents.IsStageZero) {Λ : ℝ} (hΛ : 0 < Λ)
    (c₁ : DressedRunConstants Λ PC.A₁ PC.p₀) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₁ ≤ c →
      ∀ (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ},
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q < Z.setting.K →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q) →
      1 ≤ c.ν / (2 * unitConstant Λ) / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q - q) →
      ∀ z : Z.TermField, z.n = Z.setting.K -
        (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q →
      z.term.label.NoLargeFields →
      ∀ {x : ℕ → ℝ}, Z.setting.tube.IsHistory Z.setting.K Z.setting.k x →
      ∀ {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
        {hj : Z.setting.K - q ≤ Z.setting.mT + Z.setting.k} {d : Fin E.loops.length → ℕ}
        {π : ∀ i, UnitaryRep G (d i)}
        {F : DressedLoopForm z.term (Z.setting.loopPath hj E) (d := d)} {a : ℂ} {hG : G.LieInput},
      F.IsDressed π c.toDressedLoopConstants (Z.setting.runBounds c x E z.n) a hG →
      ‖F.familySum π a hG z.y‖ ≤
        Real.exp (c.insertionFactor * (B * (Z.setting.tube.gbar ^ 2 *
          (1 + Real.log (Z.setting.tube.gbar ^ (-2 : ℤ))) ^ PC.insertionExponent)) *
            E.perimeterSum) - 1 := by
  obtain ⟨B, hB0, hB⟩ :=
    ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le
      hPC hΛ c₁ P eMc O Hc
  refine ⟨B, hB0, fun c hc Z q hq h₁ h₂ z hz hZ x hx E hj d π F a hG h ↦ ?_⟩
  refine (h.norm_familySum_le_of_noLargeFields hZ z.integrand_ne_zero).trans
    (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  refine le_trans (add_le_add ?_ ?_) (hB c hc Z hq h₁ h₂ z hz hx (E := E) hj)
  · exact sum_le_sum fun 𝔫 _ ↦ (insertionBound_of_Z_eq_empty _ _
      (Label.noLargeFields_iff_Z_eq_empty.1 hZ) _ _ 𝔫).le
  · refine sum_le_sum fun j _ ↦ le_mul_of_one_le_left
      ((Z.setting.runBounds_nonneg c x E z.n_le).crossBound j) ?_
    exact one_le_pow₀ one_le_two

end CoreLean.WilsonLoop
