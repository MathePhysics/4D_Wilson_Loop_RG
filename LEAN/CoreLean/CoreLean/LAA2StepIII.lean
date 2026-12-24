module

public import CoreLean.SF5

@[expose] public section

/-! # `lem:step-field`(iii) with the covariant differences of `A'` at the plaquettes of the set

BALABAN_CORE.tex, `lem:step-field`(iii): if `𝐔 = e^{ia₀A'}U` on the bonds of `S` with
`a‖A'‖_{∞,S}, a²‖∇_UA'‖_{∞,S} ⩽ α ⩽ 1/88`, the bounds `eq:step-field-set` hold with the differences and the transports of
`U` and with `2η`. In the core the norm `‖∇_UA'‖_{∞,S}` is over the differences "formed where their bonds lie in `S`",
that is over the components `(∇_UA')_{κμ}(y)` whose plaquette lies in `S`; this is also the norm of the pair space
(`PairSpaceRep.form_grad`, `supGradOn`). `Transports.step_field_iii` asks for the bound at every bond `(y, κ)` of `S`,
whatever the bond `(y, μ)`, which a form `A'` given on the bonds of `S` does not satisfy in general.

`step_field_iii_plaq` is `step_field_iii` with the bounds of `A'` and of `∇_UA'` asked at the bonds and at the plaquettes
of `S` only. Its proof is the
core's (and that of `step_field_iii`); the only step which reads `∇_UA'` is the sum of the covariant differences of
`A'_μ` along the shortest path `γ` from `x` to `x'` (`‖Ad_{U(γ)}A'_μ(x') − A'_μ(x)‖ ⩽ d·a₀α/a²`), which reads the
plaquettes `(κ, μ)` at the bonds `(y, κ)` of `γ`; so the paths of the Hölder quotients are asked to run in `S` together
with their translates by `e_μ` (which holds for the paths of the pairs whose box `pairBox(squareOffsets μ ν)` lies in
`S`, `shortest_pairBox_off`).
* `step_field_iii_plaq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Transports

open LatticePaths

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`lem:step-field`(iii) with the differences of `A'` at the plaquettes of `X`** (see the module documentation). -/
theorem step_field_iii_plaq {X : Set (Site n)} {η a α β η' : ℝ} (hη : 0 < η) (ha : η ≤ a) (hβ1 : β ≤ 1)
    (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88) (hη' : 0 ≤ η') (U Ub : Config N n) (hU : U.IsGaugeField) (A' H : Form1 N n)
    (hmove : ∀ μ y, y ∈ X → y + unit n μ ∈ X → Ub μ y = expU (Complex.I • ((η : ℂ) • A' μ y)) * U μ y)
    (hA1 : ∀ μ y, y ∈ X → y + unit n μ ∈ X → a * ‖A' μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit n κ ∈ X → y + unit n μ ∈ X → y + unit n κ + unit n μ ∈ X →
      a ^ 2 * ‖Dfw (η : ℂ) U κ (A' μ) y‖ ≤ α)
    (hB1 : ∀ μ y, y ∈ X → a * ‖H μ y‖ ≤ η' / 5)
    (hB2 : ∀ μ ν y, y ∈ X → y + unit n μ ∈ X → a ^ 2 * ‖Dfw (η : ℂ) Ub μ (H ν) y‖ ≤ η' / 5)
    (hB3 : ∀ μ ν x x' (γ : List (Bond n)), x ∈ X → x' ∈ X → x + unit n μ ∈ X → x' + unit n μ ∈ X → x ≠ x' →
      η * Blocks.d1 x x' ≤ a → IsShortest x x' γ →
      (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit n μ ∈ X ∧ b.plus + unit n μ ∈ X) →
      a ^ 2 * ‖Ad (Ub.hol γ) (Dfw (η : ℂ) Ub μ (H ν) x') - Dfw (η : ℂ) Ub μ (H ν) x‖ ≤
        η' * (η * Blocks.d1 x x' / a) ^ β)
    (hAd : ∀ γ' : List (Bond n), (∀ b ∈ γ', b.site ∈ X ∧ b.plus ∈ X) → η * γ'.length ≤ a →
      ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖) :
    (∀ μ y, y ∈ X → a * ‖H μ y‖ ≤ 2 * η' / 5) ∧
    (∀ μ ν y, y ∈ X → y + unit n μ ∈ X → a ^ 2 * ‖Dfw (η : ℂ) U μ (H ν) y‖ ≤ 2 * η' / 5) ∧
    (∀ μ ν x x' (γ : List (Bond n)), x ∈ X → x' ∈ X → x + unit n μ ∈ X → x' + unit n μ ∈ X → x ≠ x' →
      η * Blocks.d1 x x' ≤ a → IsShortest x x' γ →
      (∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit n μ ∈ X ∧ b.plus + unit n μ ∈ X) →
      a ^ 2 * ‖Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x') - Dfw (η : ℂ) U μ (H ν) x‖ ≤
        2 * η' * (η * Blocks.d1 x x' / a) ^ β) := by
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  have hηA : ∀ μ y, y ∈ X → y + unit n μ ∈ X → η * ‖A' μ y‖ ≤ 1 / 32 := fun μ y hy hy' => by
    have h1 := hA1 μ y hy hy'
    have h2 : η * ‖A' μ y‖ ≤ a * ‖A' μ y‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    linarith only [h1, h2, hα]
  -- the bound of the difference of the two gradients
  have hE : ∀ μ ν y, y ∈ X → y + unit n μ ∈ X →
      a ^ 2 * ‖Dfw (η : ℂ) Ub μ (H ν) y - Dfw (η : ℂ) U μ (H ν) y‖ ≤ 6 * α * (η' / 5) := by
    intro μ ν y hy hy'
    rw [dfw_diff U Ub A' H η μ ν y (hmove μ y hy hy')]
    have h := norm_E_le hη (A' μ y) (Ad (U μ y) (H ν (y + unit n μ))) (hηA μ y hy hy')
    rw [SupportCont.opNorm_Ad_unitary (hU μ y)] at h
    have h1 := hA1 μ y hy hy'
    have h2 := hB1 ν _ hy'
    calc a ^ 2 * ‖_‖ ≤ a ^ 2 * (6 * ‖A' μ y‖ * ‖H ν (y + unit n μ)‖) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 6 * (a * ‖A' μ y‖) * (a * ‖H ν (y + unit n μ)‖) := by ring
      _ ≤ 6 * α * (η' / 5) := by
          have := norm_nonneg (A' μ y); have := norm_nonneg (H ν (y + unit n μ))
          gcongr
  have hgrad : ∀ μ ν y, y ∈ X → y + unit n μ ∈ X → a ^ 2 * ‖Dfw (η : ℂ) U μ (H ν) y‖ ≤ 2 * η' / 5 := by
    intro μ ν y hy hy'
    have e : Dfw (η : ℂ) U μ (H ν) y = Dfw (η : ℂ) Ub μ (H ν) y -
        (Dfw (η : ℂ) Ub μ (H ν) y - Dfw (η : ℂ) U μ (H ν) y) := by abel
    rw [e]
    have hs := norm_sub_le (Dfw (η : ℂ) Ub μ (H ν) y) (Dfw (η : ℂ) Ub μ (H ν) y - Dfw (η : ℂ) U μ (H ν) y)
    have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
    have h1 := hB2 μ ν y hy hy'
    have h2 := hE μ ν y hy hy'
    have h3 : 6 * α ≤ 1 := by linarith only [hα]
    have h4 : 6 * α * (η' / 5) ≤ 1 * (η' / 5) := mul_le_mul_of_nonneg_right h3 (by linarith only [hη'])
    linarith only [hs', h1, h2, h4]
  refine ⟨fun μ y hy => by linarith only [hB1 μ y hy, hη'], hgrad, ?_⟩
  intro μ ν x x' γ hx hx' hxe hx'e hne hd hγ hγXμ
  have hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X := fun b hb => ⟨(hγXμ b hb).1, (hγXμ b hb).2.1⟩
  set d := Blocks.d1 x x' with hddef
  have hγlen : γ.length = d := hγ.2.2
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd (eq_of_d1_eq_zero h) hne
    · exact h
  have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set t := η * d / a with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [htdef, div_le_one ha0]; exact hd
  have htβ : t ≤ t ^ β := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ β := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1
  have hunit : ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ = ‖Z‖ := fun Z => SupportCont.opNorm_Ad_unitary (hol_isU hU γ) Z
  set g := Dfw (η : ℂ) Ub μ (H ν) with hg
  set g' := Dfw (η : ℂ) U μ (H ν) with hg'
  -- the decomposition
  have hdec : Ad (U.hol γ) (g' x') - g' x = (Ad (Ub.hol γ) (g x') - g x) +
      (Ad (U.hol γ) (g x') - Ad (Ub.hol γ) (g x')) - (Ad (U.hol γ) (g x' - g' x') - (g x - g' x)) := by
    rw [Ad_sub]; abel
  -- the first term
  have T1 := hB3 μ ν x x' γ hx hx' hxe hx'e hne hd hγ hγXμ
  -- the second term
  have hc0 : 0 ≤ η * α / a := by positivity
  have hc : η * α / a ≤ 1 / 32 := by
    have h1 : η * α / a ≤ α := by
      rw [div_le_iff₀ ha0]
      have := mul_le_mul_of_nonneg_right ha hα0
      linarith only [this]
    linarith only [h1, hα]
  have hA' : ∀ κ y, y ∈ X → y + unit n κ ∈ X → η * ‖A' κ y‖ ≤ η * α / a := fun κ y hy hy' => by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left (hA1 κ y hy hy') hη.le
    linarith only [this]
  have T2 := path_transport_diff hU A' hη.le hc0 hc hmove hA' γ hγ.1 hγX (fun γ' h1 h2 => hAd γ' h1 (by
    rw [hγlen] at h2
    have : η * (γ'.length : ℝ) ≤ η * d := mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hη.le
    linarith only [this, hd])) (g x')
  rw [hγlen] at T2
  have hgx' := hB2 μ ν x' hx' hx'e
  have T2' : a ^ 2 * ‖Ad (U.hol γ) (g x') - Ad (Ub.hol γ) (g x')‖ ≤ 12 * α * t * (η' / 5) := by
    rw [norm_sub_rev]
    calc a ^ 2 * ‖Ad (Ub.hol γ) (g x') - Ad (U.hol γ) (g x')‖ ≤ a ^ 2 * (d * (12 * (η * α / a)) * ‖g x'‖) :=
          mul_le_mul_of_nonneg_left T2 (by positivity)
      _ = 12 * α * t * (a ^ 2 * ‖g x'‖) := by rw [htdef]; field_simp
      _ ≤ 12 * α * t * (η' / 5) := by gcongr
  -- the third term: `𝖾(Z₁, W₁) − 𝖾(Z₂, W₂)`
  set Z1 := Ad (U.hol γ) (A' μ x') with hZ1
  set Z2 := A' μ x with hZ2
  set W1 := Ad (U.hol γ) (Ad (U μ x') (H ν (x' + unit n μ))) with hW1
  set W2 := Ad (U μ x) (H ν (x + unit n μ)) with hW2
  have hE' : Ad (U.hol γ) (g x' - g' x') = ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W1 - W1) := by
    rw [hg, hg', dfw_diff U Ub A' H η μ ν x' (hmove μ x' hx' hx'e), Ad_E]
  have hE2 : g x - g' x = ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2 - W2) := by
    rw [hg, hg', dfw_diff U Ub A' H η μ ν x (hmove μ x hx hxe)]
  have hsplit : Ad (U.hol γ) (g x' - g' x') - (g x - g' x) =
      ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) (W1 - W2) - (W1 - W2)) +
      ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W2 - Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2) := by
    rw [hE', hE2, Ad_sub, ← smul_add, ← smul_sub]; congr 1; abel
  have hZ1n : ‖Z1‖ = ‖A' μ x'‖ := hunit _
  have hηZ1 : η * ‖Z1‖ ≤ 1 / 32 := by rw [hZ1n]; exact hηA μ x' hx' hx'e
  have hηZ2 : η * ‖Z2‖ ≤ 1 / 32 := hηA μ x hx hxe
  have hb1 := norm_E_le hη Z1 (W1 - W2) hηZ1
  have hb2 : ‖((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W2 -
      Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2)‖ ≤ 8 * ‖Z1 - Z2‖ * ‖W2‖ := by
    have hn : ∀ Z : Mat, ‖(η : ℂ) • Z‖ = η * ‖Z‖ := fun Z => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have h := norm_Ad_exp_sub_Ad_exp_le (X := (η : ℂ) • Z2) (X' := (η : ℂ) • Z1)
      (by rw [hn]; exact hηZ2) (by rw [hn]; exact hηZ1) W2
    rw [← smul_sub, hn] at h
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    calc η⁻¹ * ‖_‖ ≤ η⁻¹ * (8 * (η * ‖Z1 - Z2‖) * ‖W2‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hη.le)
      _ = 8 * ‖Z1 - Z2‖ * ‖W2‖ := by field_simp
  -- `‖Z₁ − Z₂‖ ⩽ dηα/a²` by the covariant differences of `A'_μ` at the plaquettes `(κ, μ)` along `γ`
  have hZ12 : ‖Z1 - Z2‖ ≤ d * (η * α / a ^ 2) := by
    have h := path_cov_sum hU (A' μ) (X := {y | y ∈ X ∧ y + unit n μ ∈ X}) (c := η * α / a ^ 2)
      (fun κ y hy hy' => by
        have e : Ad (U κ y) (A' μ (y + unit n κ)) - A' μ y = (η : ℂ) • Dfw (η : ℂ) U κ (A' μ) y := by
          simp only [Dfw, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη.ne'), one_smul]
        rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, le_div_iff₀ (by positivity)]
        have h4 : y + unit n κ + unit n μ ∈ X := hy'.2
        have := mul_le_mul_of_nonneg_left (hA2 μ κ y hy.1 hy'.1 hy.2 h4) hη.le
        linarith only [this]) hγ.1
      (fun b hb => ⟨⟨(hγXμ b hb).1, (hγXμ b hb).2.2.1⟩, ⟨(hγXμ b hb).2.1, (hγXμ b hb).2.2.2⟩⟩)
    rw [hγ.2.1, hγlen] at h
    exact h
  -- `‖W₁ − W₂‖ ⩽ (d + 2)η(2η'/5)/a²` along the path from `x + e_μ` through `x` and `x'` to `x' + e_μ`
  have hW12 : ‖W1 - W2‖ ≤ (d + 2) * (η * (2 * η' / 5) / a ^ 2) := by
    set b1 : Bond n := ⟨x + unit n μ, μ, false⟩
    set b2 : Bond n := ⟨x', μ, true⟩
    have hb1p : b1.plus = x := by simp [b1, Bond.plus]
    have hb2p : b2.plus = x' + unit n μ := by simp [b2, Bond.plus]
    have hP : IsPath (x + unit n μ) (b1 :: (γ ++ [b2])) := by
      refine ⟨rfl, ?_⟩
      rw [hb1p, isPath_append]
      exact ⟨hγ.1, by rw [hγ.2.1]; exact ⟨rfl, trivial⟩⟩
    have hX'' : ∀ b ∈ b1 :: (γ ++ [b2]), b.site ∈ X ∧ b.plus ∈ X := by
      intro b hb
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | hb | rfl
      · exact ⟨hxe, by rw [hb1p]; exact hx⟩
      · exact hγX b hb
      · exact ⟨hx', by rw [hb2p]; exact hx'e⟩
    have h := path_cov_sum hU (H ν) (X := X) (c := η * (2 * η' / 5) / a ^ 2) (fun κ y hy hy' => by
      have e : Ad (U κ y) (H ν (y + unit n κ)) - H ν y = (η : ℂ) • Dfw (η : ℂ) U κ (H ν) y := by
        simp only [Dfw, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη.ne'), one_smul]
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (hgrad κ ν y hy hy') hη.le
      linarith only [this]) hP hX''
    have hpend : pend (x + unit n μ) (b1 :: (γ ++ [b2])) = x' + unit n μ := by
      simp only [pend]; rw [hb1p, pend_append, hγ.2.1]; simp [pend, hb2p]
    have hhol : U.hol (b1 :: (γ ++ [b2])) = (U μ x)⁻¹ * (U.hol γ * U μ x') := by
      rw [LatticePaths.hol_cons, LatticePaths.hol_append]
      simp [Config.hol, Config.val, b1, b2]
    have e : W1 - W2 = Ad (U μ x) (Ad (U.hol (b1 :: (γ ++ [b2]))) (H ν (pend (x + unit n μ) (b1 :: (γ ++ [b2])))) -
        H ν (x + unit n μ)) := by
      rw [hpend, hhol, Ad_sub, ← Ad_mul, mul_inv_cancel_left, Ad_mul]
    rw [e, SupportCont.opNorm_Ad_unitary (hU μ x)]
    refine h.trans (le_of_eq ?_)
    simp only [List.length_cons, List.length_append, List.length_nil, hγlen]
    push_cast; ring
  have hW2 : ‖W2‖ = ‖H ν (x + unit n μ)‖ := SupportCont.opNorm_Ad_unitary (hU μ x) _
  have hHx := hB1 ν _ hxe
  have hAx' := hA1 μ x' hx' hx'e
  have T3 : a ^ 2 * ‖Ad (U.hol γ) (g x' - g' x') - (g x - g' x)‖ ≤ 36 / 5 * α * t * η' + 8 / 5 * α * t * η' := by
    rw [hsplit]
    have h1 : a ^ 2 * (6 * ‖Z1‖ * ‖W1 - W2‖) ≤ 36 / 5 * α * t * η' := by
      rw [hZ1n]
      have h3 : ((d : ℝ) + 2) * η / a ≤ 3 * t := by
        rw [htdef, div_le_iff₀ ha0]
        have h5 : η * 1 ≤ η * (d : ℝ) := mul_le_mul_of_nonneg_left hd1r hη.le
        have : ((d : ℝ) + 2) * η ≤ 3 * (η * d) := by linarith only [h5]
        calc ((d : ℝ) + 2) * η ≤ 3 * (η * d) := this
          _ = 3 * (η * ↑d / a) * a := by field_simp
      calc a ^ 2 * (6 * ‖A' μ x'‖ * ‖W1 - W2‖) ≤ a ^ 2 * (6 * ‖A' μ x'‖ * ((d + 2) * (η * (2 * η' / 5) / a ^ 2))) := by
            gcongr
        _ = 6 * (a * ‖A' μ x'‖) * ((d + 2) * η / a) * (2 * η' / 5) := by field_simp
        _ ≤ 6 * α * (3 * t) * (2 * η' / 5) := by
            have := norm_nonneg (A' μ x')
            gcongr
        _ = 36 / 5 * α * t * η' := by ring
    have h2 : a ^ 2 * (8 * ‖Z1 - Z2‖ * ‖W2‖) ≤ 8 / 5 * α * t * η' := by
      rw [hW2]
      calc a ^ 2 * (8 * ‖Z1 - Z2‖ * ‖H ν (x + unit n μ)‖) ≤ a ^ 2 * (8 * (d * (η * α / a ^ 2)) *
            ‖H ν (x + unit n μ)‖) := by gcongr
        _ = 8 * α * t * (a * ‖H ν (x + unit n μ)‖) := by rw [htdef]; field_simp
        _ ≤ 8 * α * t * (η' / 5) := by gcongr
        _ = 8 / 5 * α * t * η' := by ring
    calc a ^ 2 * ‖_‖ ≤ a ^ 2 * (6 * ‖Z1‖ * ‖W1 - W2‖ + 8 * ‖Z1 - Z2‖ * ‖W2‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2)) (by positivity)
      _ = a ^ 2 * (6 * ‖Z1‖ * ‖W1 - W2‖) + a ^ 2 * (8 * ‖Z1 - Z2‖ * ‖W2‖) := by ring
      _ ≤ _ := add_le_add h1 h2
  -- the sum
  rw [hdec]
  set P1 := Ad (Ub.hol γ) (g x') - g x with hP1
  set P2 := Ad (U.hol γ) (g x') - Ad (Ub.hol γ) (g x') with hP2
  set P3 := Ad (U.hol γ) (g x' - g' x') - (g x - g' x) with hP3
  have hn : ‖P1 + P2 - P3‖ ≤ ‖P1‖ + ‖P2‖ + ‖P3‖ := by
    have h1 := norm_sub_le (P1 + P2) P3
    have h2 := norm_add_le P1 P2
    linarith only [h1, h2]
  have hα56 : 56 / 5 * α ≤ 1 := by linarith only [hα]
  calc a ^ 2 * ‖P1 + P2 - P3‖ ≤ a ^ 2 * ‖P1‖ + a ^ 2 * ‖P2‖ + a ^ 2 * ‖P3‖ := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left hn (sq_nonneg a)
    _ ≤ η' * t ^ β + 12 * α * t * (η' / 5) + (36 / 5 * α * t * η' + 8 / 5 * α * t * η') := by
        exact add_le_add (add_le_add T1 T2') T3
    _ = η' * t ^ β + 56 / 5 * α * (t * η') := by ring
    _ ≤ η' * t ^ β + 1 * (t ^ β * η') := by
        have h1 : t * η' ≤ t ^ β * η' := mul_le_mul_of_nonneg_right htβ hη'
        have h0 : 0 ≤ t * η' := by positivity
        have h2 := mul_le_mul_of_nonneg_right hα56 h0
        linarith only [h1, h2]
    _ = 2 * η' * t ^ β := by ring

end Transports
end CoreLean
