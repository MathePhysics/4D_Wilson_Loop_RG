module

public import CoreLean.WilsonLoop.Core.TwoMoves
public import CoreLean.PairOperators
public import CoreLean.SS6c
public import CoreLean.WilsonLoop.Core.FinerSecondOrder

/-!
# The currents of two moves by the difference of their forms

Let `W = e^{ia₀A}U`, and let `𝔶`, `𝔶'` be two small `1`-forms with values in `𝔤^c`.  By `eq:current-expansion`

`J(e^{ia₀𝔶}W) - J(e^{ia₀𝔶'}W) = D^*_W D_W(𝔶 - 𝔶') + 𝐅(W, 𝔶) - 𝐅(W, 𝔶')`.

`Core/TwoMoves.lean` bounds the difference of the two remainders by the size of the forms.  Here it is bounded by the size of the difference `𝔶 - 𝔶'` with its first
differences: the remainder is holomorphic on the complex line through the two forms, and the lemma of Schwarz applies.  So the difference of the currents is as small as
`𝔶 - 𝔶'` in the norms of `eq:comparison`, which contain `D^*_W D_W`.

## Main statements

* `pow_mul_norm_currentRemainder_sub_le`: the difference of the remainders.
* `pow_mul_norm_current_expMul_sub_le`: the difference of the currents.

## References

* Core `eq:current-expansion`, `eq:current-remainder`, `prop:chain-excess`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa SpaceStability

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] {S : Scales} {U : Config N S.size} {A c c' : Form1 N S.size} {a τ m t κ : ℝ} {x : Site S.size} {μ : Fin 4} {D : Finset (Site S.size)}

omit [NeZero N] in
/-- The norm `N(·; x)` of `c + z d`. -/
theorem unitNorm_add_smul_le (ha : 0 ≤ a) (d : Form1 N S.size) (z : ℂ) : unitNorm U (c + z • d) a x ≤ unitNorm U c a x + ‖z‖ * unitNorm U d a x := by
  have h₁ : (fun μ ↦ (c + z • d) μ x) = (fun μ ↦ c μ x) + z • fun μ ↦ d μ x := rfl
  have h₂ : (fun i ↦ gradU (S.spacing 0 : ℂ) U (c + z • d) i x) = (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) + z • fun i ↦ gradU (S.spacing 0 : ℂ) U d i x :=
    funext fun i ↦ RetainedSmallField.gradU_add_smul _ U c d z i x
  rw [unitNorm, h₁, h₂, unitNorm, unitNorm]
  have h₃ := mul_le_mul_of_nonneg_left (norm_add_le (fun μ ↦ c μ x) (z • fun μ ↦ d μ x)) ha
  have h₄ := mul_le_mul_of_nonneg_left (norm_add_le (fun i ↦ gradU (S.spacing 0 : ℂ) U c i x) (z • fun i ↦ gradU (S.spacing 0 : ℂ) U d i x)) (sq_nonneg a)
  rw [norm_smul] at h₃ h₄
  linarith only [h₃, h₄]

/-- The remainder of the current is holomorphic on a complex line of forms. -/
theorem analyticAt_currentRemainder_line (hG : G.LieInput) (W : Config N S.size) (c d : Form1 N S.size) (μ : Fin 4) (x : Site S.size) (z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ currentRemainder (S.spacing 0 : ℂ) hG W (c + z • d) μ x) z := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (c + z • d) W) μ x) z :=
    RetainedSmallField.current_family_analyticAt _ hG _ (fun ν y ↦ analyticAt_expMul (A := fun z : ℂ ↦ c + z • d) (U := fun _ ↦ W) (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) analyticAt_const) μ x
  have h₂ (z : ℂ) : Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W (c + z • d)) μ x =
      Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W c) μ x + z • Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W d) μ x :=
    congrFun (congrFun ((((Ds2LinearMap (S.spacing 0 : ℂ) W).comp (D1LinearMap (S.spacing 0 : ℂ) W)).map_add c (z • d)).trans
      (congrArg _ (((Ds2LinearMap (S.spacing 0 : ℂ) W).comp (D1LinearMap (S.spacing 0 : ℂ) W)).map_smul z d))) μ) x
  have h₃ : AnalyticAt ℂ (fun z : ℂ ↦ Ds2 (S.spacing 0 : ℂ) W (D1 (S.spacing 0 : ℂ) W (c + z • d)) μ x) z := by
    simp only [h₂]
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (h₁.sub analyticAt_const).sub h₃

/-- **The remainders of the current at two forms** (Core `eq:current-remainder`), over the move `W = e^{ia₀A}U`, in a unit `a`: `a³‖𝐅(W, c)(x) - 𝐅(W, c')(x)‖ ≤ 2048N κ` for
`N(c - c'; ·) ≤ κ` at the sites `x` and `x - e_ν`, if the two forms and `A` are small there. -/
theorem pow_mul_norm_currentRemainder_sub_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hAc : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC) (hcc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC) (hcc' : ∀ b ∈ bondsIn D, c' b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hc : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ m)
    (hc' : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c' a y ≤ m)
    (hd : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U (c - c') a y ≤ κ)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512) (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hm : 2 * m ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) c μ x - currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) c' μ x‖ ≤ 2048 * N * κ := by
  have ha' := (S.spacing_pos 0).trans_le ha
  obtain ⟨ν₀, hν₀⟩ := exists_ne μ
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans (hc ν₀ hν₀ x (by simp))
  have hκ₀ : 0 ≤ κ := (unitNorm_nonneg ha'.le).trans (hd ν₀ hν₀ x (by simp))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine le_of_forall_gt_imp_ge_of_dense fun s hs ↦ ?_
  -- a number `κ' > κ` in the place of `κ`, so that the radius below is finite
  obtain ⟨κ', hκκ', hs'⟩ : ∃ κ', κ < κ' ∧ 2048 * N * κ' ≤ s := by
    have hN₁ : (0 : ℝ) < 2048 * N := by have := Nat.pos_of_ne_zero (NeZero.ne N); positivity
    exact ⟨s / (2048 * N), (lt_div_iff₀' hN₁).2 hs, (mul_div_cancel₀ _ hN₁.ne').le⟩
  refine le_trans ?_ hs'
  have hκ' := hκ₀.trans_lt hκκ'
  -- the remainder as a function `F` of the form: its bound, and its holomorphy on the line through the two forms
  obtain ⟨F, hF⟩ : ∃ F : Form1 N S.size → Matrix (Fin N) (Fin N) ℂ, ∀ d, F d = currentRemainder (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) A U) d μ x := ⟨_, fun _ ↦ rfl⟩
  have hbound {d : Form1 N S.size} {m' : ℝ} (hdc : ∀ b ∈ bondsIn D, d b.1 b.2 ∈ G.lieC) (hdm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U d a y ≤ m')
      (hm' : m' ≤ 2 * m) : a ^ 3 * ‖F d‖ ≤ 512 * N * m' :=
    (hF d).symm ▸ pow_mul_norm_currentRemainder_expMul_le hG hGc hU ha hAc hdc hb hA hdm hP htN hτ htτ (hm'.trans hm)
  have hana (z : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ F (c' + z • (c - c'))) z :=
    (analyticAt_currentRemainder_line hG _ c' (c - c') μ x z).congr (.of_forall fun _ ↦ (hF _).symm)
  rw [← hF, ← hF]
  clear hF hP hb hAc hA
  rcases le_or_gt m κ' with hmκ | hmκ
  · have h₁ := hbound hcc hc (by linarith only [hm₀])
    have h₂ := hbound hcc' hc' (by linarith only [hm₀])
    have h₃ := mul_le_mul_of_nonneg_left (norm_sub_le (F c) (F c')) (pow_pos ha' 3).le
    have h₄ := mul_le_mul_of_nonneg_left hmκ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 512) hN)
    have h₅ := mul_nonneg hN hκ'.le
    linarith only [h₁, h₂, h₃, h₄, h₅]
  -- on the disc of the radius `m/κ'` the forms `c' + z(c - c')` are at most `2m`
  have hdisc {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (m / κ')) : ‖F (c' + z • (c - c'))‖ ≤ 512 * N * (2 * m) / a ^ 3 := by
    rw [mem_ball_zero_iff, lt_div_iff₀ hκ'] at hz
    refine (le_div_iff₀' (pow_pos ha' 3)).2 (hbound (fun b hbD ↦ ?_) (fun ν hν y hy ↦ ?_) le_rfl)
    · exact (G.lieCSubmodule hG).add_mem (hcc' b hbD) ((G.lieCSubmodule hG).smul_mem z ((G.lieCSubmodule hG).sub_mem (hcc b hbD) (hcc' b hbD)))
    · have h₁ := mul_le_mul_of_nonneg_left ((hd ν hν y hy).trans hκκ'.le) (norm_nonneg z)
      linarith only [unitNorm_add_smul_le (U := U) (c := c') (x := y) ha'.le (c - c') z, hc' ν hν y hy, h₁, hz]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ F (c' + z • (c - c'))) (Metric.ball 0 (m / κ')) := fun z _ ↦ (hana z).differentiableAt.differentiableWithinAt
  have h := PairOperators.schwarz_difference ((one_lt_div hκ').2 hmκ) hdiff fun z hz ↦ hdisc hz
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  refine (mul_le_mul_of_nonneg_left h (pow_pos ha' 3).le).trans_eq ?_
  have h₁ := (pow_pos ha' 3).ne'
  have h₂ := (hκ'.trans hmκ).ne'
  field_simp
  ring

/-- **The currents of two moves of `W = e^{ia₀A}U`** (Core `eq:current-expansion`), in a unit `a`: `a³‖J(e^{ia₀c}W)(x) - J(e^{ia₀c'}W)(x)‖` is at most `a³‖D^*_W D_W(c - c')(x)‖` and
`2048N κ`, for `N(c - c'; ·) ≤ κ` at the sites `x` and `x - e_ν`. -/
theorem pow_mul_norm_current_expMul_sub_le (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hAc : ∀ b ∈ bondsIn D, A b.1 b.2 ∈ G.lieC) (hcc : ∀ b ∈ bondsIn D, c b.1 b.2 ∈ G.lieC) (hcc' : ∀ b ∈ bondsIn D, c' b.1 b.2 ∈ G.lieC) (hb : (μ, x) ∈ innerBondsIn D)
    (hA : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U A a y ≤ τ)
    (hc : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c a y ≤ m)
    (hc' : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U c' a y ≤ m)
    (hd : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), unitNorm U (c - c') a y ≤ κ)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (S.spacing 0 / a) ^ 2)
    (htN : Real.sqrt N * t ≤ 1 / 512) (hτ : τ ≤ 1 / 512) (htτ : t + 10 * τ ≤ 1 / (48 * Real.sqrt N)) (hm : 2 * m ≤ 1 / (48 * Real.sqrt N)) :
    a ^ 3 * ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c (expMul (S.spacing 0 : ℂ) A U)) μ x -
        current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) c' (expMul (S.spacing 0 : ℂ) A U)) μ x‖ ≤
      a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (D1 (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A U) (c - c')) μ x‖ + 2048 * N * κ := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have h := pow_mul_norm_currentRemainder_sub_le hG hGc hU ha hAc hcc hcc' hb hA hc hc' hd hP htN hτ htτ hm
  rw [current_expMul, current_expMul (U := expMul (S.spacing 0 : ℂ) A U) (A := c'), D1_sub, Ds2_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le _ _)) (pow_pos ha' 3).le
  abel

end CoreLean.WilsonLoop
