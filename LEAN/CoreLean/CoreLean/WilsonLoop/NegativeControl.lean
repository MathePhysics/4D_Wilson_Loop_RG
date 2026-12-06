import CoreLean.WilsonLoop.Statement

/-!
# Negative control: the existential bound without nonvanishing

`CoreLean.WilsonLoop.BoundOnly G` is `CoreLean.WilsonLoop.ExistentialBoundAndLimit G`
with the nonvanishing clause and the data `ḡ₁`, `ℓ` which only that clause uses, removed.

## Main statements

* `CoreLean.WilsonLoop.ExistentialBoundAndLimit.boundOnly` gives the implication to `BoundOnly G`.
* `CoreLean.WilsonLoop.boundOnly_trivial`: `BoundOnly G` holds for every gauge group `G` with
  `G.carrier` compact and simple Lie algebra, with no other hypothesis.  The proof uses nothing of
  the lattice theory but `|𝔼_K[W_𝒞]| ≤ 1`: the step coefficients are chosen so that the
  normalisation of a loop of `P` bonds at a cutoff `K > q` is `e^{P L^{K-q} K}`, which gives
  `|W_K(𝒞)| ≤ e^{-K}`.  The
  simplicity is used only for `c > 0`, so that the bare couplings with
  `g₀(K, ḡ)⁻² = ḡ⁻² + 2 c K ln L` lie in a window of the rate of [WL] `thm:coupling-flow`.

The lower bound in the existential statement rules out this example.

## Auxiliary statements

* `CoreLean.WilsonLoop.Irrep.norm_character_le_one`,
  `CoreLean.WilsonLoop.Ensemble.norm_observable_le_one`, `CoreLean.WilsonLoop.norm_expect_le_one`:
  a normalised character, the observable of an ensemble, and the expectation of a function
  bounded by `1` are bounded by `1`.
* `CoreLean.WilsonLoop.growingCoefficients`, `CoreLean.WilsonLoop.logKappa_growingCoefficients`,
  `CoreLean.WilsonLoop.norm_renormExpect_growing_le`: the growing normalisation and the bound
  `|W_K(𝒞)| ≤ e^{-K}`.
* `CoreLean.WilsonLoop.trivialConstants`, `CoreLean.WilsonLoop.trivialCoupling`: the constants
  and the bare couplings used in the proof.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MeasureTheory

variable {N : ℕ}

/-- `ExistentialBoundAndLimit` without the Nonvanishing clause. -/
def BoundOnly (G : GaugeGroup N) [CompactSpace G.carrier] : Prop :=
  ∀ (Λstar : ℝ) (L : ℕ) [NeZero L], 2 ≤ Λstar → Odd L → blockingThreshold Λstar ≤ L →
  ∃ c : Constants, c.HasOneLoopRate G.oneLoopCoefficient L ∧
  ∃ (g₀ : ℝ → ℕ → ℝ) (j : ℝ → ℕ → ℕ)
    (μ : ℝ → ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (ζ : ℝ → ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
    (∀ gbar : ℝ, 0 < gbar → gbar ≤ c.γ₀ → c.InWindow gbar (g₀ gbar) ∧ ∀ q, q ≤ j gbar q) ∧
  ∀ mT : ℕ,
  ∀ gbar : ℝ, 0 < gbar → gbar ≤ c.γ₀ →
  ∀ q : ℕ, 1 ≤ mT + q →
  ∃ (K₀ : EnsembleData G → ℕ) (B : EnsembleData G → ℝ),
  ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
    c.qsharp E.repConst gbar ≤ q →
      j gbar q < K₀ E.data ∧
        MainBound (renormExpect L mT q (g₀ gbar) (.ofSteps L (j gbar) (μ gbar) (ζ gbar)) E)
          (K₀ E.data) (B E.data)

/-- `BoundOnly` is a consequence of `ExistentialBoundAndLimit`: it is the same statement with the
Nonvanishing clause dropped. -/
theorem ExistentialBoundAndLimit.boundOnly {G : GaugeGroup N} [CompactSpace G.carrier]
    (h : ExistentialBoundAndLimit G) : BoundOnly G := by
  intro Λstar L _ hΛ hL hL₀
  obtain ⟨c, hrate, g₀, j, μ, ζ, hw, h⟩ := h Λstar L hΛ hL hL₀
  refine ⟨c, hrate, g₀, j, μ, ζ, hw, fun mT gbar hg hg' q hq ↦ ?_⟩
  obtain ⟨_, h⟩ := h mT
  obtain ⟨K₀, B, h⟩ := h gbar hg hg' q hq
  exact ⟨K₀, B, fun E hE ↦ (h E hE).1⟩

/-! ### The expectation of a bounded observable is bounded -/

/-- A normalised character is bounded by `1`. -/
theorem Irrep.norm_character_le_one {G : GaugeGroup N} (π : Irrep G) (g : G.carrier) :
    ‖π.character g‖ ≤ 1 := by
  have hd : (0 : ℝ) < π.dim := by exact_mod_cast π.dim_pos
  have htr : ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace‖ ≤ π.dim := by
    calc ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace‖
        ≤ ∑ i : Fin π.dim, ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i i‖ := by
          rw [Matrix.trace]; exact norm_sum_le _ _
      _ ≤ ∑ _i : Fin π.dim, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary (π.toHom g).2 i i
      _ = π.dim := by simp
  rw [Irrep.character, ntr, norm_mul, norm_inv, Complex.norm_natCast]
  exact (inv_mul_le_one₀ hd).2 htr

/-- A product of complex numbers bounded by `1` is bounded by `1`. -/
theorem norm_list_prod_le_one : ∀ l : List ℂ, (∀ z ∈ l, ‖z‖ ≤ 1) → ‖l.prod‖ ≤ 1
  | [], _ => by simp
  | z :: l, h => by
      rw [List.prod_cons, norm_mul]
      calc ‖z‖ * ‖l.prod‖ ≤ 1 * 1 :=
            mul_le_mul (h z (by simp)) (norm_list_prod_le_one l fun w hw ↦ h w (by simp [hw]))
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- The observable of an ensemble is bounded by `1`. -/
theorem Ensemble.norm_observable_le_one {G : GaugeGroup N} {n : ℕ} (E : Ensemble n G) (r : ℕ)
    (V : GField G (r * n)) : ‖E.observable r V‖ ≤ 1 := by
  refine norm_list_prod_le_one _ fun z hz ↦ ?_
  rw [List.mem_map] at hz
  obtain ⟨p, -, rfl⟩ := hz
  exact p.2.norm_character_le_one _

/-- The expectation of a function bounded by `1` is bounded by `1`. -/
theorem norm_expect_le_one (G : GaugeGroup N) [CompactSpace G.carrier] {n : ℕ} [NeZero n]
    (β : ℝ) (f : GField G n → ℂ) (hf : ∀ V, ‖f V‖ ≤ 1) : ‖expect G n β f‖ ≤ 1 := by
  unfold expect
  by_cases hI0 : (∫ V, Real.exp (-β * (action V.toConfig).re) ∂(haarField G n)) = 0
  · rw [hI0]; simp
  · have hint : Integrable (fun V : GField G n ↦ Real.exp (-β * (action V.toConfig).re))
        (haarField G n) := by
      by_contra h
      exact hI0 (integral_undef h)
    have hIpos : 0 < ∫ V, Real.exp (-β * (action V.toConfig).re) ∂(haarField G n) :=
      lt_of_le_of_ne (integral_nonneg fun V ↦ (Real.exp_pos _).le) (Ne.symm hI0)
    have hnum :
        ‖∫ V, (Real.exp (-β * (action V.toConfig).re) : ℂ) * f V ∂(haarField G n)‖ ≤
          ∫ V, Real.exp (-β * (action V.toConfig).re) ∂(haarField G n) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun V ↦ norm_nonneg _) hint
        (Filter.Eventually.of_forall fun V ↦ ?_)
      beta_reduce
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (hf V)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hIpos.le]
    exact (div_le_one hIpos).2 hnum

/-! ### A normalisation which grows -/

/-- Coefficients for which the normalisation of a loop of `P` bonds at a cutoff `K > q` is
`e^{P L^{K-q} K}`: the stopping index is `j_q = q`, the first step contributes `K` for each bond
of the lattice `𝕋_K`, the other steps and the corners nothing. -/
def growingCoefficients (G : GaugeGroup N) (L : ℕ) : Coefficients G :=
  .ofSteps L id (fun K k _ _ ↦ if k = 1 then (K : ℂ) else 0) fun _ _ _ _ _ ↦ 0

/-- With the growing coefficients, `log κ_K^{(q)}(C, χ) = P(C) L^{K-q} K` for `K > q`. -/
theorem logKappa_growingCoefficients {G : GaugeGroup N} (L : ℕ) {K q : ℕ} (hq : q < K) {n : ℕ}
    (C : Loop n) (χ : G.carrier → ℂ) :
    (growingCoefficients G L).logKappa L K q C χ = (C.perimeter : ℂ) * ((L : ℂ) ^ (K - q) * K) := by
  simp only [Coefficients.logKappa, growingCoefficients, Coefficients.ofSteps]
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (by simp; omega)).elim)]
  simp [Loop.orients, Loop.perimeter, Function.comp_def]

/-- A product of a nonempty list of real numbers which are at least `a ≥ 1` is at least `a`. -/
theorem le_list_prod {a : ℝ} (ha : 1 ≤ a) :
    ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, a ≤ x) → a ≤ l.prod
  | [], h, _ => absurd rfl h
  | [x], _, h => by simpa using h x (by simp)
  | x :: y :: l, _, h => by
      rw [List.prod_cons]
      have h1 : a ≤ x := h x (by simp)
      have h2 : a ≤ (y :: l).prod :=
        le_list_prod ha (y :: l) (by simp) fun w hw ↦ h w (by simp [hw])
      nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]

/-- With the growing normalisation, `|W_K(𝒞)| ≤ e^{-K}` for every ensemble and `K > q`. -/
theorem norm_renormExpect_growing_le (G : GaugeGroup N) [CompactSpace G.carrier] (L mT q : ℕ)
    [NeZero L] (g₀ : ℕ → ℝ) (E : Ensemble (2 * L ^ (mT + q)) G) {K : ℕ} (hq : q < K) :
    ‖renormExpect L mT q g₀ (growingCoefficients G L) E K‖ ≤ Real.exp (-(K : ℝ)) := by
  have hK : (1 : ℝ) ≤ Real.exp K := Real.one_le_exp (Nat.cast_nonneg K)
  have hden : Real.exp K ≤
      ‖(E.loops.map fun p ↦ (growingCoefficients G L).kappa L K q p.1 p.2.character).prod‖ := by
    rw [List.norm_prod, List.map_map]
    refine le_list_prod hK _ (by simpa using E.ne_nil) fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    simp only [Function.comp_apply, Coefficients.kappa, Complex.norm_exp,
      logKappa_growingCoefficients L hq]
    have hre : ((p.1.perimeter : ℂ) * ((L : ℂ) ^ (K - q) * K)).re =
        (p.1.perimeter : ℝ) * ((L : ℝ) ^ (K - q) * K) := by
      norm_cast
    have h3 : (3 : ℝ) ≤ p.1.perimeter := by exact_mod_cast p.1.three_le
    have hL : (1 : ℝ) ≤ (L : ℝ) ^ (K - q) :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    have hPL : 1 ≤ (p.1.perimeter : ℝ) * (L : ℝ) ^ (K - q) := by nlinarith
    rw [hre, ← mul_assoc]
    exact Real.exp_le_exp.2 (le_mul_of_one_le_left (Nat.cast_nonneg K) hPL)
  have hnum := norm_expect_le_one G (n := L ^ (K - q) * (2 * L ^ (mT + q)))
    ((g₀ K) ^ (-2 : ℤ)) (E.observable (L ^ (K - q))) fun V ↦ E.norm_observable_le_one _ V
  unfold renormExpect
  rw [norm_div]
  calc _ ≤ 1 / Real.exp K := div_le_div₀ zero_le_one hnum (Real.exp_pos _) hden
    _ = Real.exp (-(K : ℝ)) := by rw [Real.exp_neg, one_div]

/-- Constants for which every condition on the constants holds trivially: `γ₀ = 1`,
`b = b' = A`, `C_W = 0`, and `q_♯ = 0`. -/
def trivialConstants (A : ℝ) (hA : 0 < A) : Constants where
  γ₀ := 1
  b := A
  b' := A
  CW := 0
  qsharp _ _ := 0
  γ₀_pos := one_pos
  b_pos := hA
  b_le := le_rfl
  CW_nonneg := le_rfl
  qsharp_mono_left _ _ _ _ _ _ _ := le_rfl
  qsharp_mono_right _ _ _ _ _ _ _ := le_rfl
  qsharp_eq_zero _ _ := ⟨1, one_pos, fun _ _ _ ↦ rfl⟩

/-- The bare couplings with `g₀(K, ḡ)⁻² = ḡ⁻² + A K`. -/
def trivialCoupling (A gbar : ℝ) (K : ℕ) : ℝ :=
  (Real.sqrt (gbar ^ (-2 : ℤ) + A * K))⁻¹

/-- `g₀(K, ḡ)⁻² = ḡ⁻² + A K` for the bare couplings `trivialCoupling`. -/
theorem trivialCoupling_zpow {A gbar : ℝ} (hA : 0 ≤ A) (hg : 0 < gbar) (K : ℕ) :
    trivialCoupling A gbar K ^ (-2 : ℤ) = gbar ^ (-2 : ℤ) + A * K := by
  have hx : 0 < gbar ^ (-2 : ℤ) + A * K := by positivity
  rw [trivialCoupling, inv_zpow', neg_neg]
  exact_mod_cast Real.sq_sqrt hx.le

/-- **The statement without the Nonvanishing clause holds trivially** for a group whose Lie
algebra is simple. -/
theorem boundOnly_trivial (G : GaugeGroup N) [CompactSpace G.carrier] (hsimple : G.IsSimple) :
    BoundOnly G := by
  intro Λstar L _ _ _ hL
  have hL1 : (1 : ℝ) < L := lt_of_lt_of_le (by norm_num) ((two_pow_le_blockingThreshold _).trans hL)
  have hA : 0 < 2 * G.oneLoopCoefficient * Real.log L :=
    mul_pos (mul_pos two_pos hsimple.oneLoopCoefficient_pos) (Real.log_pos hL1)
  refine ⟨trivialConstants _ hA, ⟨0, le_rfl, by linarith, by simp [trivialConstants],
    by simp [trivialConstants]⟩, trivialCoupling (2 * G.oneLoopCoefficient * Real.log L),
    fun _ ↦ id, fun _ K k _ _ ↦ if k = 1 then (K : ℂ) else 0, fun _ _ _ _ _ _ ↦ 0,
    fun gbar hg _ ↦ ⟨fun K ↦ ?_, fun _ ↦ le_rfl⟩, fun mT gbar hg _ q _ ↦ ?_⟩
  · have e := trivialCoupling_zpow hA.le hg K
    refine ⟨by unfold trivialCoupling; positivity, ?_, ?_⟩ <;> rw [e] <;> simp [trivialConstants]
  · set g₀ := trivialCoupling (2 * G.oneLoopCoefficient * Real.log L) gbar
    refine ⟨fun _ ↦ q + 1, fun _ ↦ 1, fun E _ _ ↦ ⟨Nat.lt_succ_self q, fun K hK ↦ ?_, ?_⟩⟩
    · exact (norm_renormExpect_growing_le G L mT q _ E hK).trans
        (Real.exp_le_one_iff.2 (by simp))
    · refine Summable.of_nonneg_of_le (fun K ↦ norm_nonneg _) (fun K ↦ ?_)
        (Real.summable_exp_neg_nat.mul_left 2)
      have h1 := norm_renormExpect_growing_le G L mT q g₀ E (K := q + 1 + K + 1) (by omega)
      have h2 := norm_renormExpect_growing_le G L mT q g₀ E (K := q + 1 + K) (by omega)
      have e1 : Real.exp (-((q + 1 + K + 1 : ℕ) : ℝ)) ≤ Real.exp (-(K : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      have e2 : Real.exp (-((q + 1 + K : ℕ) : ℝ)) ≤ Real.exp (-(K : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])
      change ‖renormExpect L mT q g₀ (growingCoefficients G L) E (q + 1 + K + 1) -
        renormExpect L mT q g₀ (growingCoefficients G L) E (q + 1 + K)‖ ≤ _
      calc _ ≤ _ + _ := norm_sub_le _ _
        _ ≤ 2 * Real.exp (-(K : ℝ)) := by linarith

end WilsonLoop

end CoreLean
