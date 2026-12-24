/-
`prop:sf-bounds`, the second differences `eq:propagator-second` on the fine lattice (`a₀ = 1`): for a source `g`
with the modulus `|g(a) - g(b)| ≤ Λ_m(|a - b|₁/a_{j'})^β` at the distances `|a - b|₁ ≤ a_{j'}` and `|g| ≤ G`, the
first differences of `u` satisfy

  `|u(z + e_ν) - u(z)| ≤ (3L⁴ + K_sf(β)C_Θ)a_{j(z)}^{-2}e^{-φ(z)}M₀ + K_sf(β)mLe^L(Λ_m + 2G)e^{-φ(z)}`

(`lem:sf-local`(iii) with the modulus `Γ` of the rescaled source on `Q₃`, which vanishes unless the source meets the
box, and then `φ(z) ≤ L`).

* `d1_castS_le`: `|castS n - castS n'|₁ ≤ |n - n'|₁`;
* `SFBHyp.diff_bound_g`, `SFBHyp.cov_bound_g` (with the covariant difference).
-/
module

public import CoreLean.SFL2Torus

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian InteriorSchauder

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

omit S in
lemma d1_castS_le {n : ℕ} [NeZero n] (a b : Fin 4 → ℤ) : (d1 (castS (n := n) a) (castS b) : ℝ) ≤ l1 (a - b) := by
  unfold d1 l1
  push_cast
  refine Finset.sum_le_sum fun ν _ => ?_
  have e : castS (n := n) a ν - castS b ν = (((a ν - b ν) : ℤ) : ZMod n) := by simp [castS]
  rw [e]
  have := cd_intCast_le (N := n) (a ν - b ν)
  calc (cd (((a ν - b ν) : ℤ) : ZMod n) : ℝ) ≤ ((a ν - b ν).natAbs : ℝ) := by exact_mod_cast this
    _ = |(((a - b) ν : ℤ) : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]

namespace SFBHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}
  (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
include H

/-- **The first differences with a Hölder source** (`eq:propagator-second`, the step on `∂u`). -/
theorem diff_bound_g [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    (z : Site NF) (ν : Fin 4) :
    Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z) ≤
      (3 * (S.L : ℝ) ^ 4 + Ksfb CN β * CTh S δ₁ Cs) * ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' z) *
        M0 S Cs y' F G + Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' z) := by
  have hL := H.L3
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hM0 := H.M0_nonneg
  have hG := H.hG
  set c : ℝ := (S.L : ℝ) ^ jj z with hc_def
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' z)
  have hE : 0 < E := Real.exp_pos _
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β (by linarith); have := KD_ge β hβ0 (by linarith)
    have := H.hCN; positivity
  have hΓt : 0 ≤ Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * E := by positivity
  rcases Nat.lt_or_ge (jj z) 2 with hj | hj
  · -- the layers `0`, `1`: the values
    have h1 := value_le_wN S (phiY S δ₁ y') u z
    have h2 := value_le_wN S (phiY S δ₁ y') u (z + unit _ ν)
    have hM := H.wN_le_M0
    have hsc := (S.sc_sub_le H.hRM1' z ν).2
    have he := H.exp_phi_unit z ν
    have hW := Real.sqrt_nonneg (wN S (eF S (phiY S δ₁ y') u))
    have hcz : c ≤ S.L := by
      have := pow_le_pow_right₀ hL1 (show jj z ≤ 1 by omega)
      simpa [c] using this
    have hcz' : (S.L : ℝ) ^ jj (z + unit _ ν) ≤ S.L ^ 2 := pow_le_pow_right₀ hL1 (by omega)
    have hinv : 1 ≤ (S.L : ℝ) ^ 2 * c⁻¹ ^ 2 := by
      rw [← mul_pow, one_le_sq_iff_one_le_abs, abs_of_pos (by positivity), le_mul_inv_iff₀ hc, one_mul]
      exact hcz
    have hmain : Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z) ≤ 3 * (S.L : ℝ) ^ 4 * c⁻¹ ^ 2 * E *
        M0 S Cs y' F G := by
      calc Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z)
          ≤ Real.sqrt (nsq fun k => u k (z + unit _ ν)) + Real.sqrt (nsq fun k => u k z) := sqrt_nsq_sub_le _ _
        _ ≤ (S.L : ℝ) ^ 2 * (2 * E) * M0 S Cs y' F G + S.L * E * M0 S Cs y' F G := by
            exact add_le_add (h2.trans (by gcongr)) (h1.trans (by gcongr))
        _ ≤ 3 * (S.L : ℝ) ^ 2 * E * M0 S Cs y' F G := by
            have h0 : 0 ≤ E * M0 S Cs y' F G := mul_nonneg hE.le hM0
            have : (S.L : ℝ) * (E * M0 S Cs y' F G) ≤ (S.L : ℝ) ^ 2 * (E * M0 S Cs y' F G) :=
              mul_le_mul_of_nonneg_right (by nlinarith) h0
            nlinarith
        _ ≤ 3 * (S.L : ℝ) ^ 2 * E * M0 S Cs y' F G * ((S.L : ℝ) ^ 2 * c⁻¹ ^ 2) :=
            le_mul_of_one_le_right (by positivity) hinv
        _ = 3 * (S.L : ℝ) ^ 4 * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by ring
    have : 0 ≤ Ksfb CN β * CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by positivity
    nlinarith
  · obtain ⟨Fb, Gb, Hs, hTh⟩ := H.theta_at hj
    have hc2 : c⁻¹ ≤ 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ hL1)).trans (by norm_num)
    have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    -- the modulus of the rescaled source on `Q₃`
    obtain ⟨Γ, hΓ0, hΓmod, hΓb⟩ : ∃ Γ : ℝ, 0 ≤ Γ ∧
        (∀ μ n n', InQr c⁻¹ (xbar z) 3 n → InQr c⁻¹ (xbar z) 3 n' → c⁻¹ * l1 (n - n') ≤ 1 →
          ‖(sfData S (jj z) u f g Nu Fu Zc).g μ n - (sfData S (jj z) u f g Nu Fu Zc).g μ n'‖ ≤
            Γ * (c⁻¹ * l1 (n - n')) ^ β) ∧
        Γ ≤ Real.sqrt N * c * (m * S.L * Real.exp S.L * (Λm + 2 * G) * E) := by
      by_cases hmeet : ∃ w, InQr c⁻¹ (xbar z) (8 + 2 * S.L) w ∧ (dinf (castS (n := NF) w) y' : ℝ) < (S.L : ℝ) ^ jj y'
      · obtain ⟨w, hw, hsrc⟩ := hmeet
        obtain ⟨hjj, hphi⟩ := H.source_near hj hw hsrc
        refine ⟨Real.sqrt N * c * (m * S.L * (Λm + 2 * G)), by positivity, ?_, ?_⟩
        · intro μ n n' hn hn' hl
          simp only [sfData, SFBox.liftM]
          rw [← vecOf_subM, norm_vecOf_eq]
          have hcomp : ∀ k, hs ((c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n')) ≤
              c * (S.L * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β) := by
            intro k
            rw [← smul_sub, RegularAverages.hs_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            have hd1 := d1_castS_le (n := NF) n n'
            have hpos : 0 ≤ c⁻¹ * l1 (n - n') := mul_nonneg (inv_nonneg.2 hc.le) (l1_nonneg _)
            have hcj : c ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y' := by
              rw [hc_def, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
            by_cases hnear : (d1 (castS (n := NF) n) (castS n') : ℝ) ≤ (S.L : ℝ) ^ jj y'
            · refine (hgm k μ _ _ hnear).trans ?_
              have hq : (d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y' ≤
                  (S.L : ℝ) ^ 2 * (c⁻¹ * l1 (n - n')) := by
                rw [div_le_iff₀ (by positivity)]
                calc (d1 (castS (n := NF) n) (castS n') : ℝ) ≤ l1 (n - n') := hd1
                  _ = c⁻¹ * l1 (n - n') * c := by field_simp
                  _ ≤ c⁻¹ * l1 (n - n') * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y') :=
                      mul_le_mul_of_nonneg_left hcj hpos
                  _ = _ := by ring
              have hq0 : 0 ≤ (d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y' := by positivity
              have h1 : ((d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y') ^ β ≤
                  ((S.L : ℝ) ^ 2) ^ β * (c⁻¹ * l1 (n - n')) ^ β := by
                rw [← Real.mul_rpow (by positivity) hpos]
                exact Real.rpow_le_rpow hq0 hq hβ0.le
              have h2 : ((S.L : ℝ) ^ 2) ^ β ≤ S.L := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
                calc (S.L : ℝ) ^ ((2 : ℕ) * β : ℝ) ≤ (S.L : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
                  _ = S.L := Real.rpow_one _
              have hr0 : 0 ≤ (c⁻¹ * l1 (n - n')) ^ β := Real.rpow_nonneg hpos _
              calc Λm * ((d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y') ^ β
                  ≤ Λm * (((S.L : ℝ) ^ 2) ^ β * (c⁻¹ * l1 (n - n')) ^ β) := mul_le_mul_of_nonneg_left h1 hΛm
                _ ≤ Λm * (S.L * (c⁻¹ * l1 (n - n')) ^ β) := by gcongr
                _ ≤ S.L * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β := by
                    have := mul_nonneg (mul_nonneg hL0.le hG) hr0
                    nlinarith
            · push Not at hnear
              have hgk : ∀ a, hs (g k μ a) ≤ G := fun a => by
                have := H.hgb μ a
                rw [hs]; refine Real.sqrt_le_iff.2 ⟨hG, ?_⟩
                exact (Finset.single_le_sum (f := fun k => hs2 (g k μ a)) (fun _ _ => hs2_nonneg _)
                  (Finset.mem_univ k)).trans this
              have hdiff : hs (g k μ (castS n) - g k μ (castS n')) ≤ 2 * G := by
                rw [sub_eq_add_neg]; refine (hs_add_le _ _).trans ?_
                rw [SupportCont.hs_neg]; linarith [hgk (castS n), hgk (castS n')]
              -- `(c⁻¹|n - n'|₁)^β ≥ L^{-1}`
              have hlow : (S.L : ℝ)⁻¹ ≤ (c⁻¹ * l1 (n - n')) ^ β := by
                have h1 : (S.L : ℝ)⁻¹ ^ 2 ≤ c⁻¹ * l1 (n - n') := by
                  have : (S.L : ℝ) ^ jj y' ≤ l1 (n - n') := (le_of_lt hnear).trans hd1
                  calc (S.L : ℝ)⁻¹ ^ 2 = c⁻¹ * ((S.L : ℝ) ^ jj z * ((S.L : ℝ) ^ 2)⁻¹) := by
                        simp only [c]; field_simp
                    _ ≤ c⁻¹ * (S.L : ℝ) ^ jj y' := by
                        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
                        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
                        exact pow_le_pow_right₀ hL1 (by omega)
                    _ ≤ c⁻¹ * l1 (n - n') := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
                have h2 : ((S.L : ℝ)⁻¹ ^ 2) ^ β ≤ (c⁻¹ * l1 (n - n')) ^ β :=
                  Real.rpow_le_rpow (by positivity) h1 hβ0.le
                have h3 : (S.L : ℝ)⁻¹ ≤ ((S.L : ℝ)⁻¹ ^ 2) ^ β := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                  calc (S.L : ℝ)⁻¹ = (S.L : ℝ)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
                    _ ≤ (S.L : ℝ)⁻¹ ^ ((2 : ℕ) * β : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_ge (by positivity)
                          (inv_le_one_of_one_le₀ hL1) (by push_cast; linarith)
                exact h3.trans h2
              have : 2 * G ≤ S.L * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β := by
                have hLi : S.L * (S.L : ℝ)⁻¹ = 1 := by field_simp
                calc 2 * G = S.L * (S.L : ℝ)⁻¹ * (2 * G) := by rw [hLi, one_mul]
                  _ ≤ S.L * (c⁻¹ * l1 (n - n')) ^ β * (Λm + 2 * G) := by
                      have := mul_le_mul_of_nonneg_left hlow hL0.le
                      nlinarith
                  _ = _ := by ring
              linarith
          have hsum := sqrt_nsq_le_sum (fun k => (c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n'))
          have hs4 : ∑ k, hs ((c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n')) ≤
              m * (c * (S.L * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β)) := by
            refine (Finset.sum_le_sum fun k _ => hcomp k).trans ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc Real.sqrt N * √(nsq fun k => (c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n'))
              ≤ Real.sqrt N * (m * (c * (S.L * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β))) :=
                mul_le_mul_of_nonneg_left (hsum.trans hs4) hN.le
            _ = _ := by ring
        · have hEL : 1 ≤ Real.exp S.L * E := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by unfold phiY at hphi ⊢; linarith)
          have h0 : 0 ≤ Real.sqrt N * c * (m * S.L * (Λm + 2 * G)) := by positivity
          calc Real.sqrt N * c * (m * S.L * (Λm + 2 * G)) = Real.sqrt N * c * (m * S.L * (Λm + 2 * G)) * 1 := by ring
            _ ≤ Real.sqrt N * c * (m * S.L * (Λm + 2 * G)) * (Real.exp S.L * E) :=
                mul_le_mul_of_nonneg_left hEL h0
            _ = _ := by ring
      · push Not at hmeet
        refine ⟨0, le_rfl, ?_, by positivity⟩
        intro μ n n' hn hn' _
        have hz : ∀ w, InQr c⁻¹ (xbar z) 3 w → (sfData S (jj z) u f g Nu Fu Zc).g μ w = 0 := by
          intro w hw
          have hw' : InQr c⁻¹ (xbar z) (8 + 2 * S.L) w := inQr_mono (by linarith) hw
          simp only [sfData, SFBox.liftM]
          have : ∀ k, g k μ (castS w) = 0 := fun k => H.hgs k μ _ (hmeet w hw')
          ext p; simp [vecOf, this]
        rw [hz n hn, hz n' hn', sub_zero, norm_zero, zero_mul]
    -- `lem:sf-local`(iii)
    have h3 := Hs.sf_local_iii (β := β) (Γ := Γ) hβ0 (by linarith) hΓ0 hΓmod ν
      (z := xbar z) (z' := xbar z) (fun μ => by simp [tc])
      (fun μ => (tc_e4 (inv_pos.2 hc).le _ ν μ).trans hc2)
      (fun μ => by simp [tc])
      (fun μ => (tc_e4 (inv_pos.2 hc).le _ ν μ).trans hc2)
    have h3' := h3.1
    have hdfw : ‖dfw c⁻¹ ν (sfData S (jj z) u f g Nu Fu Zc).u (xbar z)‖ =
        c * (Real.sqrt N * Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z)) := by
      simp only [dfw, sfData, inv_inv]
      rw [show (SFBox.liftM u (xbar z + e4 ν) - SFBox.liftM u (xbar z) : VS N m) =
          SFBox.liftM (fun k x => u k (x + unit _ ν) - u k x) (xbar z) by
        simp only [SFBox.liftM, castS_add_e4]; rw [← vecOf_subM]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_liftM, castS_xbar]
    rw [hdfw] at h3'
    have h4 : c * (Real.sqrt N * Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z)) ≤
        Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G) +
          Real.sqrt N * c * (m * S.L * Real.exp S.L * (Λm + 2 * G) * E)) :=
      h3'.trans (mul_le_mul_of_nonneg_left (add_le_add hTh hΓb) hKb)
    have h5 : Real.sqrt (nsq fun k => u k (z + unit _ ν) - u k z) ≤
        Ksfb CN β * CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G +
          Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * E := by
      have e : Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G) +
          Real.sqrt N * c * (m * S.L * Real.exp S.L * (Λm + 2 * G) * E)) =
          c * (Real.sqrt N * (Ksfb CN β * CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G +
            Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * E)) := by
        field_simp
      rw [e] at h4
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h4 hc) hN
    refine h5.trans ?_
    have : 0 ≤ 3 * (S.L : ℝ) ^ 4 * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by positivity
    nlinarith

end SFBHyp

namespace SFBHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}
  (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
include H

/-- **The covariant first differences with a Hölder source.** -/
theorem cov_bound_g [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    (z : Site NF) (ν : Fin 4) :
    Real.sqrt (nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤
      (3 * (S.L : ℝ) ^ 4 + Ksfb CN β * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
        ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' z) * M0 S Cs y' F G +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' z) := by
  have hL := H.L3
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hM0 := H.M0_nonneg
  set c : ℝ := (S.L : ℝ) ^ jj z with hc_def
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' z)
  have hE : 0 < E := Real.exp_pos _
  have hα0 := H.hα0
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  have hsplit : (fun k => Dfw 1 (cfgX X) ν (u k) z) =
      fun k => (u k (z + unit _ ν) - u k z) + (Ad (cfgX X ν z) (u k (z + unit _ ν)) - u k (z + unit _ ν)) := by
    funext k; simp only [Dfw, inv_one, one_smul]; abel
  rw [hsplit]
  refine (nsq_add_le _ _).trans ?_
  have h1 := H.diff_bound_g hβ0 hβ1 hΛm hgm z ν
  set i := min (jj z) (jj (z + unit _ ν))
  have hsc := S.sc_sub_le H.hRM1' z ν
  have hz1 : S.ef z ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_left _ _) (S.ef_mem_sc z)
  have hz2 : S.ef (z + unit _ ν) ∈ S.Ω i := (S.toDomSeq).Ω_anti (min_le_right _ _) (S.ef_mem_sc _)
  have hX := H.hX.hA i z ν hz1 hz2
  have hLi : ((S.L : ℝ) ^ i)⁻¹ ≤ S.L * c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), hc_def, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hα32 : α₁ ≤ 1 / 32 := by have := H.hα; nlinarith
  have hXs : ‖X ν z‖ ≤ 1 / 32 := by
    have : ((S.L : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    calc ‖X ν z‖ ≤ α₁ * ((S.L : ℝ) ^ i)⁻¹ := hX
      _ ≤ α₁ * 1 := by gcongr
      _ ≤ 1 / 32 := by linarith
  have h2 := sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν z) Z - Z) (by positivity)
    (fun Z => hs_Ad_exp_sub_le hXs Z) (fun k => u k (z + unit _ ν))
  have hp := H.pointwise (z + unit _ ν)
  have he := H.exp_phi_unit z ν
  have hLj : ((S.L : ℝ) ^ jj (z + unit _ ν))⁻¹ ≤ S.L * c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), hc_def, ← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : Real.sqrt (nsq fun k => u k (z + unit _ ν)) ≤ C2 S δ₁ Cs CN * (S.L * c⁻¹) * (2 * E) * M0 S Cs y' F G :=
    hp.trans (by gcongr)
  have h4 : Real.sqrt (nsq fun k => Ad (cfgX X ν z) (u k (z + unit _ ν)) - u k (z + unit _ ν)) ≤
      24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by
    refine h2.trans ?_
    calc 6 * ‖X ν z‖ * Real.sqrt (nsq fun k => u k (z + unit _ ν))
        ≤ 6 * (α₁ * (S.L * c⁻¹)) * (C2 S δ₁ Cs CN * (S.L * c⁻¹) * (2 * E) * M0 S Cs y' F G) := by
          gcongr
          exact hX.trans (mul_le_mul_of_nonneg_left hLi hα0)
      _ = 12 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by ring
      _ ≤ _ := by
          have : 0 ≤ α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN * c⁻¹ ^ 2 * E * M0 S Cs y' F G := by positivity
          nlinarith
  calc _ ≤ ((3 * (S.L : ℝ) ^ 4 + Ksfb CN β * CTh S δ₁ Cs) * c⁻¹ ^ 2 * E * M0 S Cs y' F G +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * E) +
        24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN * c⁻¹ ^ 2 * E * M0 S Cs y' F G := add_le_add h1 h4
    _ = _ := by ring

/-- The number of `eq:propagator-second` in the fine model. -/
def C2nd (S : SeqDom) (N m : ℕ) (δ₁ Cs CN α₁ β : ℝ) : ℝ :=
  Real.exp (2 * δ₁) * ((3 * (S.L : ℝ) ^ 4 + Ksfb CN β * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
    (16 * (S.L : ℝ) ^ 3 * Cs) + 2 * Ksfb CN β * m * S.L * Real.exp S.L)

/-- **`eq:propagator-second` in the fine model**: for `f = 0`, a source `g` with the modulus `Λ_m` at the scale
`j'` and `|g| ≤ G`, and `z ∈ Δ(y)`, `|D_{𝐔,ν}u(z)| ≤ C e^{-(7/8)δ₁d(y, y')}(Λ_m + G)`. -/
theorem second [NeZero N] (hF0 : F = 0) {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y z : Site NF} (hy : y ∈ detB S.toDomSeq) (hz : z ∈ Blk S.toDomSeq (jj y) y) (ν : Fin 4) :
    Real.sqrt (nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤
      C2nd S N m δ₁ Cs CN α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + G) := by
  have hL := H.L3
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hδ := H.hδ0
  have hG := H.hG
  have hCs := H.hCs
  have hsc := sc_of_mem_blk S hy hz
  have h := H.cov_bound_g hβ0 hβ1 hΛm hgm z ν
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; positivity
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β (by linarith); have := KD_ge β hβ0 (by linarith)
    have := H.hCN; positivity
  set A := 3 * (S.L : ℝ) ^ 4 + Ksfb CN β * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN
  have hA : 0 ≤ A := by have := H.hα0; positivity
  set d := S.dF y y'
  have hd0 : 0 ≤ d := S.dF_nonneg _ _
  -- the weight at `z`
  have hE : Real.exp (-phiY S δ₁ y' z) ≤ Real.exp (2 * δ₁) * Real.exp (-(δ₁ * d)) := by
    have := phi_ge_blk S hδ.le hy hz (y' := y')
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  -- the scales: `a_j^{-2}a_{j'}² ≤ L²e^{(2 log L/RM)d}`
  have hP := pow_sc_le S y' y
  rw [S.dF_comm y' y] at hP
  have hlog : Real.log S.L / RMS * d ≤ δ₁ / 32 * d := by
    have h1 : Real.log S.L / RMS ≤ δ₁ / 32 := by
      have := H.hRMs
      have hRM : (0 : ℝ) < RMS := by
        have : 0 < S.R * S.L ^ S.mM := Nat.mul_pos (by have := S.one_le_R; omega) (pow_pos S.Lpos _)
        exact_mod_cast this
      rw [div_le_iff₀ hRM]
      rw [div_le_iff₀ hδ] at this
      linarith only [this]
    exact mul_le_mul_of_nonneg_right h1 hd0
  have hsc2 : ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') ≤
      (S.L : ℝ) ^ 2 * Real.exp (2 * (δ₁ / 32 * d)) := by
    rw [hsc]
    have hpy : (0 : ℝ) < (S.L : ℝ) ^ jj y := by positivity
    have h1 : (S.L : ℝ) ^ jj y' ≤ (S.L : ℝ) ^ jj y * S.L * Real.exp (δ₁ / 32 * d) :=
      hP.trans (by gcongr)
    have h2 : (S.L : ℝ) ^ (2 * jj y') ≤ ((S.L : ℝ) ^ jj y * S.L * Real.exp (δ₁ / 32 * d)) ^ 2 := by
      rw [pow_mul', sq]; nlinarith only [h1, pow_pos hL0 (jj y')]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y')
        ≤ ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * ((S.L : ℝ) ^ jj y * S.L * Real.exp (δ₁ / 32 * d)) ^ 2 := by gcongr
      _ = (S.L : ℝ) ^ 2 * Real.exp (2 * (δ₁ / 32 * d)) := by
          rw [show (2 : ℝ) * (δ₁ / 32 * d) = (δ₁ / 32 * d) + (δ₁ / 32 * d) by ring, Real.exp_add]
          field_simp
  -- `M₀ = 16LC_*a_{j'}²G`
  have hM0 : M0 S Cs y' F G = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * G) := by
    unfold M0; rw [hF0]; ring
  have hexp1 : Real.exp (-(δ₁ * d)) * Real.exp (2 * (δ₁ / 32 * d)) ≤ Real.exp (-(7 / 8 * δ₁ * d)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [mul_nonneg hδ.le hd0])
  have hexp2 : Real.exp (-(δ₁ * d)) ≤ Real.exp (-(7 / 8 * δ₁ * d)) :=
    Real.exp_le_exp.2 (by linarith only [mul_nonneg hδ.le hd0])
  refine h.trans ?_
  rw [hM0]
  have hEe := Real.exp_pos (2 * δ₁)
  have hEL := Real.exp_pos (S.L : ℝ)
  have hpos1 : 0 ≤ ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') := by positivity
  calc A * ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' z) * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * G)) +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' z)
      = A * 16 * S.L * Cs * G * (((S.L : ℝ) ^ jj z)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y')) *
          Real.exp (-phiY S δ₁ y' z) +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' z) := by ring
    _ ≤ A * 16 * S.L * Cs * G * ((S.L : ℝ) ^ 2 * Real.exp (2 * (δ₁ / 32 * d))) *
          (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * d))) +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * d))) := by
        gcongr
    _ = Real.exp (2 * δ₁) * (A * (16 * (S.L : ℝ) ^ 3 * Cs) * G *
          (Real.exp (-(δ₁ * d)) * Real.exp (2 * (δ₁ / 32 * d))) +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-(δ₁ * d))) := by ring
    _ ≤ Real.exp (2 * δ₁) * (A * (16 * (S.L : ℝ) ^ 3 * Cs) * G * Real.exp (-(7 / 8 * δ₁ * d)) +
        Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) * Real.exp (-(7 / 8 * δ₁ * d))) := by gcongr
    _ ≤ C2nd S N m δ₁ Cs CN α₁ β * Real.exp (-(7 / 8 * δ₁ * d)) * (Λm + G) := by
        unfold C2nd
        have hE7 := Real.exp_pos (-(7 / 8 * δ₁ * d))
        have h1 : 0 ≤ A * (16 * (S.L : ℝ) ^ 3 * Cs) := by positivity
        have h2 : 0 ≤ Ksfb CN β * m * S.L * Real.exp S.L := by positivity
        have key : A * (16 * (S.L : ℝ) ^ 3 * Cs) * G + Ksfb CN β * m * S.L * Real.exp S.L * (Λm + 2 * G) ≤
            (A * (16 * (S.L : ℝ) ^ 3 * Cs) + 2 * Ksfb CN β * m * S.L * Real.exp S.L) * (Λm + G) := by
          linarith only [mul_nonneg h1 hΛm, mul_nonneg h2 hΛm, mul_nonneg h2 hG]
        have := mul_le_mul_of_nonneg_left key (mul_nonneg hEe.le hE7.le)
        linarith only [this]

end SFBHyp

section SecondTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing

/-- **`thm:small-field`(v), `eq:propagator-second` for `G'`, on the torus**: at `𝐔 = e^{iX}`, `𝖺 = 1`, for
`λ = (λ_μ)` supported in `Δ̃(y')` with `|λ| ≤ G` and the modulus `|λ(a) - λ(b)| ≤ Λ_m(|a - b|₁/a_{j'})^β` at the
distances `|a - b|₁ ≤ a_{j'}` (`0 < β ≤ 1/2`), and `x ∈ Δ(y)`, with the differences at the spacing `a₀`,
`|(D_{𝐔,ν}G'D^*_𝐔λ)(x)| ≤ C e^{-(7/8)δd(y, y')}(Λ_m + G)`. -/
theorem Gp_second_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      (hx : x ∈ Blk S.toDomSeq (jj y) y) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {Gb Λm β : ℝ}
      (hGb : 0 ≤ Gb) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Gb)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) (ν : Fin 4),
      hs (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        SFBHyp.C2nd S N 1 δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) *
          (Λm + Gb) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' x hy hy' hx lam Gb Λm β hGb hΛm hβ0 hβ1
    hsupp hbd hmod ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      piProj hG (Dfw 1 (cfgX X) ν u2 x) := by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Gb) le_rfl hGb (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have h2 := Hb.second rfl hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) hy hx ν
  simp only [nsq_one, zero_add] at h2
  rw [e4]
  refine (hs_proj_le hG _).trans ?_
  rw [hs]; exact h2

end SecondTorus

end SFBounds
end CoreLean

end
