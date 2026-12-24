module

public import CoreLean.DA4

@[expose] public section

/-! # `lem:remainder-local`, RL4a: the action of a plaquette is Lipschitz in the moving field

The proof of `lem:remainder-local`, "The action as a sum over the cubes": "On a fixed small ball the change of holonomy is
at most `C(a₀/a_j)²` by `lem:small-plaquettes` and `eq:moved-plaquette`. Thus by `eq:action-difference` and Cauchy's
estimate on a smaller ball the summand is Lipschitz in these norms with constant `C(a₀/a_j)⁴`."

For a plaquette `p = p_{μν}(x)` with `‖Ad_{𝐔(b)}‖ ≤ 2` at its first two bonds and `|𝐔(∂p) − id|_{HS} ≤ α(a₀/a)²`,
`√Nα ≤ 1/512`, and forms `𝐀₀`, `Δ` with `a‖𝐀₀‖ ≤ ρ/2`, `a²‖D_𝐔𝐀₀‖ ≤ ρ`, `a‖Δ‖ ≤ d`, `a²‖D_𝐔Δ‖ ≤ 2d` at the bonds and
differences of `p`, `0 < ρ ≤ 1/512`, `4d ≤ ρ`:
`|a((e^{ia₀(𝐀₀+Δ)}𝐔)(∂p)) − a((e^{ia₀𝐀₀}𝐔)(∂p))| ≤ 42d(√Nα + 10ρ)(a₀/a)⁴` (`plaquette_lipschitz`).
Proof: `g(z) = a((e^{ia₀(𝐀₀+zΔ)}𝐔)(∂p))` is holomorphic (`analyticAt_actionTerm_family`); for `|z| < ρ/(2d)` the form
`𝐀₀ + zΔ` has the norms `ρ` and `2ρ` (the difference is linear, `Dcov_add`), so that its plaquette lies within
`10ρ(a₀/a)²` of `𝐔(∂p)` (`moved_plaquette_cfg`) and `|g(z) − g(0)| ≤ 21ρ(√Nα + 10ρ)(a₀/a)⁴` (`norm_aW_sub_le`); the
lemma of Schwarz at `z = 1` gives the bound.
* `Dcov_add`, `Dcov_smul`, `plaquette_osc`, `plaquette_lipschitz`. -/

open scoped Matrix.Norms.L2Operator
open Complex Metric

noncomputable section

namespace CoreLean
namespace DirectAction

open MovedPlaquette LatticePaths RegularAverages

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] [NeZero n] in
lemma Dcov_add (U : Config N n) (A B : Fin 4 → Site n → Mat) (η : ℝ) (μ ν : Fin 4) (x : Site n) :
    Dcov U (A + B) η μ ν x = Dcov U A η μ ν x + Dcov U B η μ ν x := by
  simp only [Dcov, Pi.add_apply, Ad_add, ← smul_add]
  congr 1
  abel

omit [NeZero N] [NeZero n] in
lemma Dcov_smul (U : Config N n) (z : ℂ) (A : Fin 4 → Site n → Mat) (η : ℝ) (μ ν : Fin 4) (x : Site n) :
    Dcov U (z • A) η μ ν x = z • Dcov U A η μ ν x := by
  simp only [Dcov, Pi.smul_apply, Ad_smul, ← smul_sub, smul_comm z]

/-- **The oscillation of the action of a moved plaquette** on the ball of the norms `ρ`, `2ρ`. -/
lemma plaquette_osc (hN : 1 ≤ N) (U : Config N n) (A A' : Form1 N n) (μ ν : Fin 4) (x : Site n)
    {η a ρ α : ℝ} (hη : 0 < η) (ha : η ≤ a) (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (hAd1 : ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (hAd4 : ∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hρs : ρ ≤ 1 / 512)
    (hA : a * ‖A μ x‖ ≤ ρ ∧ a * ‖A ν (x + unit n μ)‖ ≤ ρ ∧ a * ‖A μ (x + unit n ν)‖ ≤ ρ ∧ a * ‖A ν x‖ ≤ ρ ∧
      a ^ 2 * ‖Dcov U A η μ ν x‖ ≤ 2 * ρ ∧ a ^ 2 * ‖Dcov U A η ν μ x‖ ≤ 2 * ρ)
    (hA' : a * ‖A' μ x‖ ≤ ρ ∧ a * ‖A' ν (x + unit n μ)‖ ≤ ρ ∧ a * ‖A' μ (x + unit n ν)‖ ≤ ρ ∧ a * ‖A' ν x‖ ≤ ρ ∧
      a ^ 2 * ‖Dcov U A' η μ ν x‖ ≤ 2 * ρ ∧ a ^ 2 * ‖Dcov U A' η ν μ x‖ ≤ 2 * ρ) :
    ‖actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm (expMul (η : ℂ) A' U) μ ν x‖ ≤
      21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  have hW : ∀ B : Form1 N n, (a * ‖B μ x‖ ≤ ρ ∧ a * ‖B ν (x + unit n μ)‖ ≤ ρ ∧ a * ‖B μ (x + unit n ν)‖ ≤ ρ ∧
      a * ‖B ν x‖ ≤ ρ ∧ a ^ 2 * ‖Dcov U B η μ ν x‖ ≤ 2 * ρ ∧ a ^ 2 * ‖Dcov U B η ν μ x‖ ≤ 2 * ρ) →
      ‖((plaq (expMul (η : ℂ) B U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤ 10 * ρ * (η / a) ^ 2 := by
    intro B ⟨h1, h2, h3, h4, h5, h6⟩
    have h := (moved_plaquette_cfg hN U B μ ν x hη ha hα hρ hAd1 hAd4 hP h1 h2 h3 h4 h5 h6 hsm hρs).2
    rwa [move_eq_expMul] at h
  have ht2 : (η / a) ^ 2 ≤ 1 := pow_le_one₀ (div_pos hη ha0).le ((div_le_one ha0).2 ha)
  have hP1 : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * α * (η / a) ^ 2 := by
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    calc Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ Real.sqrt N * (α * (η / a) ^ 2) :=
          mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
      _ = _ := by ring
  set δ := (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 2 with hδdef
  have hnear : ∀ B : Form1 N n, ‖((plaq (expMul (η : ℂ) B U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤
      10 * ρ * (η / a) ^ 2 → ‖((plaq (expMul (η : ℂ) B U) μ ν x : GLN) : Mat) - 1‖ ≤ δ := by
    intro B hB
    have e : ((plaq (expMul (η : ℂ) B U) μ ν x : GLN) : Mat) - 1 =
        (((plaq (expMul (η : ℂ) B U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) +
          (((plaq U μ ν x : GLN) : Mat) - 1) := by abel
    rw [e, hδdef]
    exact (norm_add_le _ _).trans (by nlinarith only [hB, hP1])
  have hδ : δ ≤ 1 / 32 := by
    rw [hδdef]
    have h1 : Real.sqrt N * α + 10 * ρ ≤ 1 / 32 := by linarith only [hsm, hρs]
    have h0 : 0 ≤ Real.sqrt N * α + 10 * ρ := by positivity
    nlinarith only [h1, h0, ht2, sq_nonneg (η / a)]
  have hWA := hW A hA
  have hWA' := hW A' hA'
  have hX : ‖((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - ((plaq (expMul (η : ℂ) A' U) μ ν x : GLN) : Mat)‖ ≤
      20 * ρ * (η / a) ^ 2 := by
    have e : ((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - ((plaq (expMul (η : ℂ) A' U) μ ν x : GLN) : Mat) =
        (((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) -
          (((plaq (expMul (η : ℂ) A' U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith only [hWA, hWA'])
  have hb := norm_aW_sub_le (plaq (expMul (η : ℂ) A U) μ ν x) (plaq (expMul (η : ℂ) A' U) μ ν x) hδ
    (hnear A hWA) (hnear A' hWA')
  have hδ0 : 0 ≤ δ := by positivity
  calc ‖actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm (expMul (η : ℂ) A' U) μ ν x‖
      ≤ 21 / 20 * δ * (20 * ρ * (η / a) ^ 2) := hb.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    _ = 21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 := by rw [hδdef]; ring

/-- **The action of a plaquette is Lipschitz in the moving field** (see the module documentation). -/
theorem plaquette_lipschitz (hN : 1 ≤ N) (U : Config N n) (A₀ Δ : Form1 N n) (μ ν : Fin 4) (x : Site n)
    {η a ρ α d : ℝ} (hη : 0 < η) (ha : η ≤ a) (hα : 0 ≤ α) (hρ : 0 < ρ) (hd : 0 < d) (h4d : 4 * d ≤ ρ)
    (hAd1 : ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (hAd4 : ∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hρs : ρ ≤ 1 / 512)
    (hA : a * ‖A₀ μ x‖ ≤ ρ / 2 ∧ a * ‖A₀ ν (x + unit n μ)‖ ≤ ρ / 2 ∧ a * ‖A₀ μ (x + unit n ν)‖ ≤ ρ / 2 ∧
      a * ‖A₀ ν x‖ ≤ ρ / 2 ∧ a ^ 2 * ‖Dcov U A₀ η μ ν x‖ ≤ ρ ∧ a ^ 2 * ‖Dcov U A₀ η ν μ x‖ ≤ ρ)
    (hΔ : a * ‖Δ μ x‖ ≤ d ∧ a * ‖Δ ν (x + unit n μ)‖ ≤ d ∧ a * ‖Δ μ (x + unit n ν)‖ ≤ d ∧ a * ‖Δ ν x‖ ≤ d ∧
      a ^ 2 * ‖Dcov U Δ η μ ν x‖ ≤ 2 * d ∧ a ^ 2 * ‖Dcov U Δ η ν μ x‖ ≤ 2 * d) :
    ‖actionTerm (expMul (η : ℂ) (A₀ + Δ) U) μ ν x - actionTerm (expMul (η : ℂ) A₀ U) μ ν x‖ ≤
      42 * d * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  set R := ρ / (2 * d) with hR
  have hR2 : 2 ≤ R := by rw [hR, le_div_iff₀ (by positivity)]; linarith
  set g : ℂ → ℂ := fun z => actionTerm (expMul (η : ℂ) (A₀ + z • Δ) U) μ ν x with hg
  set B := 21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 with hB
  -- holomorphy
  have hdiff : DifferentiableOn ℂ g (ball 0 R) := fun z _ =>
    (analyticAt_actionTerm_family (η : ℂ) (fun _ => U) (fun z : ℂ => A₀ + z • Δ) z
      (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const)
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) μ ν x).differentiableAt.differentiableWithinAt
  -- the norms of `𝐀₀ + zΔ` on the disc
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ R → ∀ (μ' : Fin 4) (y : Site n), a * ‖A₀ μ' y‖ ≤ ρ / 2 → a * ‖Δ μ' y‖ ≤ d →
      a * ‖(A₀ + z • Δ) μ' y‖ ≤ ρ := by
    intro z hz μ' y h1 h2
    have hzd : ‖z‖ * (a * ‖Δ μ' y‖) ≤ R * d :=
      mul_le_mul hz h2 (by positivity) (by positivity)
    have hRd : R * d = ρ / 2 := by rw [hR]; field_simp
    calc a * ‖(A₀ + z • Δ) μ' y‖ ≤ a * ‖A₀ μ' y‖ + ‖z‖ * (a * ‖Δ μ' y‖) := by
          rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
          calc a * ‖A₀ μ' y + z • Δ μ' y‖ ≤ a * (‖A₀ μ' y‖ + ‖z‖ * ‖Δ μ' y‖) := by
                gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul])
            _ = _ := by ring
      _ ≤ ρ / 2 + ρ / 2 := add_le_add h1 (hzd.trans_eq hRd)
      _ = ρ := by ring
  have hdcov : ∀ z : ℂ, ‖z‖ ≤ R → ∀ μ' ν' : Fin 4, a ^ 2 * ‖Dcov U A₀ η μ' ν' x‖ ≤ ρ →
      a ^ 2 * ‖Dcov U Δ η μ' ν' x‖ ≤ 2 * d → a ^ 2 * ‖Dcov U (A₀ + z • Δ) η μ' ν' x‖ ≤ 2 * ρ := by
    intro z hz μ' ν' h1 h2
    have hzd : ‖z‖ * (a ^ 2 * ‖Dcov U Δ η μ' ν' x‖) ≤ R * (2 * d) :=
      mul_le_mul hz h2 (by positivity) (by positivity)
    have hRd : R * (2 * d) = ρ := by rw [hR]; field_simp
    rw [Dcov_add, Dcov_smul]
    calc a ^ 2 * ‖Dcov U A₀ η μ' ν' x + z • Dcov U Δ η μ' ν' x‖ ≤
          a ^ 2 * ‖Dcov U A₀ η μ' ν' x‖ + ‖z‖ * (a ^ 2 * ‖Dcov U Δ η μ' ν' x‖) := by
          calc a ^ 2 * ‖Dcov U A₀ η μ' ν' x + z • Dcov U Δ η μ' ν' x‖ ≤
                a ^ 2 * (‖Dcov U A₀ η μ' ν' x‖ + ‖z‖ * ‖Dcov U Δ η μ' ν' x‖) := by
                gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul])
            _ = _ := by ring
      _ ≤ ρ + ρ := add_le_add h1 (hzd.trans_eq hRd)
      _ = 2 * ρ := by ring
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6⟩ := hA
  obtain ⟨hΔ1, hΔ2, hΔ3, hΔ4, hΔ5, hΔ6⟩ := hΔ
  have hmaps : Set.MapsTo g (ball 0 R) (closedBall (g 0) B) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hz' := hz.le
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (A₀ + (0 : ℂ) • Δ) = A₀ := by rw [zero_smul, add_zero]
    simp only [hg, h0]
    exact plaquette_osc hN U _ _ μ ν x hη ha hα hρ.le hAd1 hAd4 hP hsm hρs
      ⟨hnorm z hz' μ x hA1 hΔ1, hnorm z hz' ν _ hA2 hΔ2, hnorm z hz' μ _ hA3 hΔ3, hnorm z hz' ν x hA4 hΔ4,
        hdcov z hz' μ ν hA5 hΔ5, hdcov z hz' ν μ hA6 hΔ6⟩
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; linarith
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1
  rw [dist_zero_right, norm_one, mul_one, dist_eq_norm] at hS
  have e1 : g 1 = actionTerm (expMul (η : ℂ) (A₀ + Δ) U) μ ν x := by simp only [hg, one_smul]
  have e0 : g 0 = actionTerm (expMul (η : ℂ) A₀ U) μ ν x := by simp only [hg, zero_smul, add_zero]
  rw [e1, e0] at hS
  refine hS.trans (le_of_eq ?_)
  rw [hB, hR]
  field_simp
  ring

end DirectAction
end CoreLean
