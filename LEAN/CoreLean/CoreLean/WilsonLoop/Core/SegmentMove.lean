module

public import CoreLean.WilsonLoop.Core.SegmentForm
public import CoreLean.WilsonLoop.Core.SmoothMoveExcess

/-!
# The last move of a chain along the segment to its real pairs

Core, `def:evaluation-pairs`(ii), `prop:chain-membership`(iii), `prop:chain-excess`: the third configuration is a move with a bound of the currents over a transform of `e^{ia₀A}U`, `U` a gauge field.  Its form, transformed back, is continued linearly by
`segmentForm`, and the arguments `e^{ia₀A'}U` are the values of a holomorphic family.  Over each of them the continued form is again a move with a bound of the currents, with a bound larger by a constant which depends on `L`, `N` and the size of the transformation.

## Main statements

* `DomainSeq.IsCurrentMove.segment`.

## References

* Core `def:evaluation-pairs`, `prop:chain-membership`, `prop:chain-excess`, `eq:current-expansion`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {T X : Finset (Site S.size)}

variable {V₂ c₁ U : Config N S.size} {t : Site S.size → ℝ} {H A A' : Form1 N S.size} {k u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {M t₁ τ θ : ℝ} {hG : G.LieInput}

/-- **The last move along the segment** (Core, `prop:chain-membership`(iii)): let `c₁ = (e^{ia₀H}V₂)^k` be a move with a bound `t` of the form and of the current, over `V₂ = (e^{ia₀A}U)^u`.  Then for `z` on the segment from `-i` to `i` the form `(Ad_u⁻¹H)_z` is
such a move over `e^{ia₀A'}U`, with the bound `12302 N L² M t`. -/
theorem DomainSeq.IsCurrentMove.segment (h : D.IsCurrentMove hG T V₂ t H k c₁) (hGc : G.carrier ≤ G.complexified) (hU : IsGField G U) (hRM : S.L ≤ R * S.L ^ e) (hXT : ∀ x ∈ X, ∀ μ, (μ, x) ∈ bondsIn T)
    (hV₂ : EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) A U).gauge u)) (hu : ∀ x, u x ∈ G.lieCStabilizer) (hM : 1 ≤ M) (hAd : ∀ x ∈ X, ∀ Z, ‖Ad (u x)⁻¹ Z‖ ≤ M * ‖Z‖)
    (hAc : ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC) (hAc' : ∀ b ∈ bondsIn X, A' b.1 b.2 ∈ G.lieC) (hA : ∀ x ∈ X, unitNorm U A (D.spacingAt x) x ≤ τ) (hA' : ∀ x ∈ X, unitNorm U A' (D.spacingAt x) x ≤ τ)
    (hP : ∀ μ x, (μ, x) ∈ innerBondsIn X → ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site S.size)), hs (((plaq U ν μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ θ * (S.spacing 0 / D.spacingAt x) ^ 2)
    (hθ : Real.sqrt N * θ ≤ 1 / 512) (hτ : (S.L : ℝ) ^ 2 * τ ≤ 1 / 512) (hθτ : θ + 10 * ((S.L : ℝ) ^ 2 * τ) ≤ 1 / (48 * Real.sqrt N)) (ht : ∀ x ∈ X, t x ≤ t₁) (ht₁ : 2 * ((S.L : ℝ) ^ 2 * (3 * (M * t₁))) ≤ 1 / (48 * Real.sqrt N))
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    D.IsCurrentMove hG X (expMul (S.spacing 0 : ℂ) A' U) (fun x ↦ 12302 * N * (S.L : ℝ) ^ 2 * M * t x) (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) 1
      (expMul (S.spacing 0 : ℂ) (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (expMul (S.spacing 0 : ℂ) A' U)) := by
  have hXT' : X ⊆ T := fun x hx ↦ (mem_bondsIn.1 (hXT x hx 0)).1
  have ha (x : Site S.size) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ hL
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hNs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 hN
  have hNL : (1 : ℝ) ≤ N * (S.L : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hN hL₂
  have hM₀ : (0 : ℝ) ≤ M := zero_le_one.trans hM
  have ht₀ {x : Site S.size} (hx : x ∈ X) : 0 ≤ t x := h.bound_nonneg (hXT' hx)
  have hτ' {x : Site S.size} (hx : x ∈ X) : 0 ≤ τ := (unitNorm_nonneg (D.spacingAt_pos x).le).trans (hA x hx)
  have hτ₁ {x : Site S.size} (hx : x ∈ X) : τ ≤ 1 / 512 := (le_mul_of_one_le_left (hτ' hx) hL₂).trans hτ
  have hHc (μ : Fin 4) (x : Site S.size) : AdF1 (fun x ↦ (u x)⁻¹) H μ x ∈ G.lieC := (G.lieCStabilizer.inv_mem (hu x)) _ |>.2 (h.mem_lieC μ x)
  -- the form over the gauge field
  have hH {x : Site S.size} (hx : x ∈ X) : unitNorm U (AdF1 (fun x ↦ (u x)⁻¹) H) (D.spacingAt x) x ≤ 3 * (M * t x) := by
    have h₁ := h.unitNorm_AdF1_inv_le (W₂ := expMul (S.spacing 0 : ℂ) A U) (hXT x hx) (fun ν ↦ hV₂ _ (hXT x hx ν)) hM₀ (hAd x hx)
    have h₂ := unitNorm_le_expMul (c := AdF1 (fun x ↦ (u x)⁻¹) H) (A := A) (τ := 1 / 512) hU (ha x) (by norm_num) fun ν ↦ (mul_norm_le_unitNorm (U := U) (D.spacingAt_pos x).le ν).trans ((hA x hx).trans (hτ₁ hx))
    have h₃ := mul_nonneg hM₀ (ht₀ hx)
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (by linarith only [h₃]))
  have hHz {x : Site S.size} (hx : x ∈ X) : unitNorm U (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (D.spacingAt x) x ≤ 3 * (M * t x) := (unitNorm_segmentForm_le hU (D.spacingAt_pos x).le hy).trans (hH hx)
  have hK {q : ℝ} (hq : 0 ≤ q) : 4 * (M * q) ≤ 12302 * N * (S.L : ℝ) ^ 2 * M * q := by
    have h₁ := le_mul_of_one_le_left (mul_nonneg hM₀ hq) hNL
    have h₂ := mul_nonneg hM₀ hq
    linarith only [h₁, h₂]
  have hexp : moveC (expMul (S.spacing 0 : ℂ) A' U) ((S.spacing 0 : ℂ) • segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) = expMul (S.spacing 0 : ℂ) (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (expMul (S.spacing 0 : ℂ) A' U) := by
    funext ν z
    simp only [expMul, moveC, Pi.smul_apply, mul_smul]
  refine { eq_gauge_moveC := fun b _ ↦ ?_, mem_lieC := fun μ x ↦ segmentForm_mem_lieC hG (hHc μ x) _, gauge_mem_complexified := fun x ↦ one_mem _, size_le := fun x hx ↦ ?_, gradient_le := fun ν μ x hb ↦ ?_, current_le := fun μ x hb s hxs hs ↦ ?_ }
  · rw [hexp]
    simp [Config.gauge]
  · have h₁ : D.spacingAt x * ‖fun μ ↦ segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I) μ x‖ ≤ unitNorm U (segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (D.spacingAt x) x := le_add_of_nonneg_right (by positivity)
    have h₂ := mul_nonneg hM₀ (ht₀ hx)
    rw [Pi.one_apply, Units.val_one, sub_self, norm_zero, add_zero]
    exact h₁.trans ((hHz hx).trans ((by linarith only [h₂] : 3 * (M * t x) ≤ 4 * (M * t x)).trans (hK (ht₀ hx))))
  · have hx := (mem_bondsIn.1 hb).1
    have h₁ := sq_mul_norm_gradU_le_unitNorm (U := expMul (S.spacing 0 : ℂ) A' U) (c := segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (x := x) (D.spacingAt_pos x).le (ν, μ)
    have h₂ := unitNorm_expMul_le (c := segmentForm (AdF1 (fun x ↦ (u x)⁻¹) H) (y * Complex.I)) (A := A') (τ := 1 / 512) hU (ha x) (by norm_num) fun ν ↦ (mul_norm_le_unitNorm (U := U) (D.spacingAt_pos x).le ν).trans ((hA' x hx).trans (hτ₁ hx))
    have h₃ := mul_le_mul_of_nonneg_left (hHz hx) (by norm_num : (0 : ℝ) ≤ 1 + 8 * (1 / 512))
    have h₄ := mul_nonneg hM₀ (ht₀ hx)
    exact h₁.trans (h₂.trans (h₃.trans ((by linarith only [h₄] : (1 + 8 * (1 / 512)) * (3 * (M * t x)) ≤ 4 * (M * t x)).trans (hK (ht₀ hx)))))
  · have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
    have hKp : 0 < 12302 * N * (S.L : ℝ) ^ 2 * M := by positivity
    -- a common bound of `t` at the sites which are read
    obtain ⟨q, hq⟩ : ∃ q, q = min (s / (12302 * N * (S.L : ℝ) ^ 2 * M)) t₁ := ⟨_, rfl⟩
    have hqs : 12302 * N * (S.L : ℝ) ^ 2 * M * q ≤ s := by
      rw [hq, mul_comm]
      exact (le_div_iff₀ hKp).1 (min_le_left _ _)
    have hq₁ : q ≤ t₁ := hq.trans_le (min_le_right _ _)
    have hstar {ν : Fin 4} (hν : ν ≠ μ) {z : Site S.size} (hz : z ∈ ({x, x - unit _ ν} : Finset (Site S.size))) : z ∈ X ∧ t z ≤ q ∧ D.spacingAt x ≤ S.L * D.spacingAt z := by
      have hqz {z : Site S.size} (hz : z ∈ X) (h' : 12302 * N * (S.L : ℝ) ^ 2 * M * t z ≤ s) : t z ≤ q := by
        rw [hq]
        exact le_min ((le_div_iff₀' hKp).2 h') (ht z hz)
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨hx, hqz hx hxs, le_mul_of_one_le_left (D.spacingAt_pos _).le hL⟩
      · rw [Finset.mem_singleton.1 hz]
        have hzX := (plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2).1
        refine ⟨hzX, hqz hzX (hs ν hν), D.spacingAt_le_mul_spacingAt hRM ?_⟩
        exact ((dinf_le_d1 _ _).trans ((d1_comm _ _).trans_le (WalkLocal.d1_sub_unit_le x ν))).trans (Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne')
    obtain ⟨ν₀, hν₀⟩ := exists_ne μ
    have hxq : t x ≤ q := (hstar hν₀ (mem_insert_self _ _)).2.1
    have hq₀ : 0 ≤ q := (ht₀ hx).trans hxq
    have hunit {c : Form1 N S.size} {p : ℝ} {ν : Fin 4} (hν : ν ≠ μ) {z : Site S.size} (hz : z ∈ ({x, x - unit _ ν} : Finset (Site S.size))) (hc : unitNorm U c (D.spacingAt z) z ≤ p) : unitNorm U c (D.spacingAt x) z ≤ (S.L : ℝ) ^ 2 * p :=
      (unitNorm_le_sq_mul (D.spacingAt_pos x).le (D.spacingAt_pos z).le hL (hstar hν hz).2.2).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    -- the current of the given move, transformed back
    have hcur : current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) (AdF1 (fun x ↦ (u x)⁻¹) H) (expMul (S.spacing 0 : ℂ) A U)) μ x = Ad (k x * u x)⁻¹ (current (S.spacing 0 : ℂ) hG c₁ μ x) := by
      have heq : EqOnBondsIn T c₁ ((expMul (S.spacing 0 : ℂ) (AdF1 (fun x ↦ (u x)⁻¹) H) (expMul (S.spacing 0 : ℂ) A U)).gauge fun x ↦ k x * u x) := fun b hb ↦ by
        have e₁ := h.eq_gauge_moveC b hb
        have e₃ : expU ((Complex.I * (S.spacing 0 : ℂ)) • Ad (u b.2)⁻¹ (H b.1 b.2)) = (u b.2)⁻¹ * expU ((Complex.I * (S.spacing 0 : ℂ)) • H b.1 b.2) * u b.2 := by rw [← Ad_smul, ← expU_conj, inv_inv]
        have e₄ : moveC V₂ ((S.spacing 0 : ℂ) • H) b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • H b.1 b.2) * V₂ b.1 b.2 := by rw [moveC, Pi.smul_apply, Pi.smul_apply, mul_smul]
        have e₅ : expMul (S.spacing 0 : ℂ) (AdF1 (fun x ↦ (u x)⁻¹) H) (expMul (S.spacing 0 : ℂ) A U) b.1 b.2 = (u b.2)⁻¹ * expU ((Complex.I * (S.spacing 0 : ℂ)) • H b.1 b.2) * u b.2 * expMul (S.spacing 0 : ℂ) A U b.1 b.2 := by
          rw [← e₃]
          rfl
        rw [e₁]
        simp only [Config.gauge, e₄, e₅, hV₂ b hb, mul_inv_rev]
        group
      rw [current_congr_of_eqOnBondsIn _ hG heq (innerBondsIn_mono hXT' hb), current_gauge_of_mem_lieCStabilizer _ hG _ fun x ↦ G.lieCStabilizer.mul_mem (G.complexified_le_lieCStabilizer hG (h.gauge_mem_complexified x)) (hu x), AdF1, ← Ad_mul,
        inv_mul_cancel, Ad_one]
    have hq₄ : t x ≤ 1 / 4 := by
      have h₁ : (1 : ℝ) / (48 * Real.sqrt N) ≤ 1 / 48 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hNs])
      have h₂ := le_mul_of_one_le_left (ht₀ hx) (one_le_mul_of_one_le_of_one_le hL₂ hM)
      have h₃ : (S.L : ℝ) ^ 2 * M * t x ≤ (S.L : ℝ) ^ 2 * M * t₁ := mul_le_mul_of_nonneg_left (ht x hx) (by positivity)
      linarith only [h₁, h₂, h₃, ht₁]
    have h₁ := h.norm_current_sub_le hV₂ (fun x _ ↦ hu x) hM₀ (hAd x hx) (innerBondsIn_mono hXT' hb) hxq (fun ν hν ↦ (hstar hν (mem_insert_of_mem (mem_singleton_self _))).2.1) hq₄
    rw [← hcur] at h₁
    have h₂ := pow_mul_norm_current_segmentForm_sub_le (A := A) (A' := A') (W := X) (k := (S.L : ℝ) ^ 2 * (3 * (M * q))) (τ := (S.L : ℝ) ^ 2 * τ) (t := θ) hG hGc hU (ha x) hy hAc hAc' (fun b _ ↦ hHc b.1 b.2) hb
      (fun ν hν z hz ↦ hunit hν hz (hA z (hstar hν hz).1)) (fun ν hν z hz ↦ hunit hν hz (hA' z (hstar hν hz).1))
      (fun ν hν z hz ↦ hunit hν hz ((hH (hstar hν hz).1).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstar hν hz).2.1 hM₀) (by norm_num)))) (hP μ x hb) hθ hτ hθτ
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₁ hM₀) (by norm_num)) (sq_nonneg _)) (by norm_num)).trans ht₁) h₁
    rw [Pi.one_apply, Ad_one]
    refine h₂.trans (le_trans ?_ hqs)
    have h₃ := le_mul_of_one_le_left (mul_nonneg hM₀ hq₀) hNL
    linarith only [h₃]

end CoreLean.WilsonLoop
