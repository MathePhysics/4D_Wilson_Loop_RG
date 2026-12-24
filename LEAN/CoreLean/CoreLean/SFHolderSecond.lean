/-
`prop:sf-bounds`(v), `eq:propagator-second-holder` in the fine model: the modulus `Γ` of the rescaled source on the box
`Q₃` about a site `x` of a scale `≥ 2` (`SFBHyp.src_mod`, for `0 < β < 1`), and the modulus of the first differences
of `u` on the cube about `y` with a Hölder source (`SFBHyp.mod_du_g`, `lem:sf-local`(iii) with `Γ`).
-/
module

public import CoreLean.SFHolderTorus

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

/-- **The modulus of the rescaled source on `Q₃` about `x`** (`j(x) ≥ 2`, `0 < β < 1`): for a source with the
modulus `Λ_m` at the scale `j'` and `|g| ≤ G`, `Γ ≤ √Na_{j(x)}mL²e^L(Λ_m + 2G)e^{-φ(x)}`. -/
theorem src_mod [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {x : Site NF} (hj : 2 ≤ jj x) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧
      (∀ μ n n', InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 3 n → InQr ((S.L : ℝ) ^ jj x)⁻¹ (xbar x) 3 n' →
        ((S.L : ℝ) ^ jj x)⁻¹ * l1 (n - n') ≤ 1 →
        ‖(sfData S (jj x) u f g Nu Fu Zc).g μ n - (sfData S (jj x) u f g Nu Fu Zc).g μ n'‖ ≤
          Γ * (((S.L : ℝ) ^ jj x)⁻¹ * l1 (n - n')) ^ β) ∧
      Γ ≤ Real.sqrt N * (S.L : ℝ) ^ jj x * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) *
        Real.exp (-phiY S δ₁ y' x)) := by
  have hL := H.L3
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hG := H.hG
  set c : ℝ := (S.L : ℝ) ^ jj x with hc_def
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' x)
  have hE : 0 < E := Real.exp_pos _
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  by_cases hmeet : ∃ w, InQr c⁻¹ (xbar x) (8 + 2 * S.L) w ∧ (dinf (castS (n := NF) w) y' : ℝ) < (S.L : ℝ) ^ jj y'
  · obtain ⟨w, hw, hsrc⟩ := hmeet
    obtain ⟨hjj, hphi⟩ := H.source_near hj hw hsrc
    refine ⟨Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * (Λm + 2 * G)), by positivity, ?_, ?_⟩
    · intro μ n n' hn hn' hl
      simp only [sfData, SFBox.liftM]
      rw [← vecOf_subM, norm_vecOf_eq]
      have hcomp : ∀ k, hs ((c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n')) ≤
          c * ((S.L : ℝ) ^ 2 * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β) := by
        intro k
        rw [← smul_sub, RegularAverages.hs_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        have hd1 := d1_castS_le (n := NF) n n'
        have hpos : 0 ≤ c⁻¹ * l1 (n - n') := mul_nonneg (inv_nonneg.2 hc.le) (l1_nonneg _)
        have hr0 : 0 ≤ (c⁻¹ * l1 (n - n')) ^ β := Real.rpow_nonneg hpos _
        have hcj : c ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y' := by
          rw [hc_def, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
        by_cases hnear : (d1 (castS (n := NF) n) (castS n') : ℝ) ≤ (S.L : ℝ) ^ jj y'
        · refine (hgm k μ _ _ hnear).trans ?_
          have hq : (d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y' ≤
              (S.L : ℝ) ^ 2 * (c⁻¹ * l1 (n - n')) := by
            rw [div_le_iff₀ (by positivity)]
            calc (d1 (castS (n := NF) n) (castS n') : ℝ) ≤ l1 (n - n') := hd1
              _ = c⁻¹ * l1 (n - n') * c := by field_simp
              _ ≤ c⁻¹ * l1 (n - n') * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y') := mul_le_mul_of_nonneg_left hcj hpos
              _ = _ := by ring
          have hq0 : 0 ≤ (d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y' := by positivity
          have h1 : ((d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y') ^ β ≤
              ((S.L : ℝ) ^ 2) ^ β * (c⁻¹ * l1 (n - n')) ^ β := by
            rw [← Real.mul_rpow (by positivity) hpos]
            exact Real.rpow_le_rpow hq0 hq hβ0.le
          have h2 : ((S.L : ℝ) ^ 2) ^ β ≤ (S.L : ℝ) ^ 2 := by
            calc ((S.L : ℝ) ^ 2) ^ β ≤ ((S.L : ℝ) ^ 2) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hL1) hβ1.le
              _ = (S.L : ℝ) ^ 2 := Real.rpow_one _
          calc Λm * ((d1 (castS (n := NF) n) (castS n') : ℝ) / (S.L : ℝ) ^ jj y') ^ β
              ≤ Λm * (((S.L : ℝ) ^ 2) ^ β * (c⁻¹ * l1 (n - n')) ^ β) := mul_le_mul_of_nonneg_left h1 hΛm
            _ ≤ Λm * ((S.L : ℝ) ^ 2 * (c⁻¹ * l1 (n - n')) ^ β) := by gcongr
            _ ≤ (S.L : ℝ) ^ 2 * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β := by
                have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2) hG) hr0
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
          have hlow : ((S.L : ℝ) ^ 2)⁻¹ ≤ (c⁻¹ * l1 (n - n')) ^ β := by
            have h1 : ((S.L : ℝ) ^ 2)⁻¹ ≤ c⁻¹ * l1 (n - n') := by
              have : (S.L : ℝ) ^ jj y' ≤ l1 (n - n') := (le_of_lt hnear).trans hd1
              calc ((S.L : ℝ) ^ 2)⁻¹ = c⁻¹ * ((S.L : ℝ) ^ jj x * ((S.L : ℝ) ^ 2)⁻¹) := by
                    simp only [c]; field_simp
                _ ≤ c⁻¹ * (S.L : ℝ) ^ jj y' := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
                    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
                    exact pow_le_pow_right₀ hL1 (by omega)
                _ ≤ c⁻¹ * l1 (n - n') := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
            have hh : c⁻¹ * l1 (n - n') ≤ 1 := hl
            calc ((S.L : ℝ) ^ 2)⁻¹ ≤ c⁻¹ * l1 (n - n') := h1
              _ = (c⁻¹ * l1 (n - n')) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (c⁻¹ * l1 (n - n')) ^ β :=
                  Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by positivity) h1) hh hβ1.le
          have hLi : (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2)⁻¹ = 1 := by field_simp
          calc hs (g k μ (castS n) - g k μ (castS n')) ≤ 2 * G := hdiff
            _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2)⁻¹ * (2 * G) := by rw [hLi, one_mul]
            _ ≤ (S.L : ℝ) ^ 2 * (c⁻¹ * l1 (n - n')) ^ β * (Λm + 2 * G) := by
                have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)
                nlinarith
            _ = _ := by ring
      have hsum := sqrt_nsq_le_sum (fun k => (c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n'))
      have hs4 : ∑ k, hs ((c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n')) ≤
          m * (c * ((S.L : ℝ) ^ 2 * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β)) := by
        refine (Finset.sum_le_sum fun k _ => hcomp k).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc Real.sqrt N * √(nsq fun k => (c : ℂ) • g k μ (castS n) - (c : ℂ) • g k μ (castS n'))
          ≤ Real.sqrt N * (m * (c * ((S.L : ℝ) ^ 2 * (Λm + 2 * G) * (c⁻¹ * l1 (n - n')) ^ β))) :=
            mul_le_mul_of_nonneg_left (hsum.trans hs4) hN.le
        _ = _ := by ring
    · have hEL : 1 ≤ Real.exp S.L * E := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by unfold phiY at hphi ⊢; linarith)
      have h0 : 0 ≤ Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * (Λm + 2 * G)) := by positivity
      calc Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * (Λm + 2 * G))
          = Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * (Λm + 2 * G)) * 1 := by ring
        _ ≤ Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * (Λm + 2 * G)) * (Real.exp S.L * E) :=
            mul_le_mul_of_nonneg_left hEL h0
        _ = _ := by ring
  · push Not at hmeet
    refine ⟨0, le_rfl, ?_, by positivity⟩
    intro μ n n' hn hn' _
    have hz : ∀ w, InQr c⁻¹ (xbar x) 3 w → (sfData S (jj x) u f g Nu Fu Zc).g μ w = 0 := by
      intro w hw
      have hw' : InQr c⁻¹ (xbar x) (8 + 2 * S.L) w := inQr_mono (by linarith) hw
      simp only [sfData, SFBox.liftM]
      have : ∀ k, g k μ (castS w) = 0 := fun k => H.hgs k μ _ (hmeet w hw')
      ext p; simp [vecOf, this]
    rw [hz n hn, hz n' hn', sub_zero, norm_zero, zero_mul]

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

/-- **The modulus of the first differences with a Hölder source** (`lem:sf-local`(iii) with `Γ` about `y`). -/
theorem mod_du_g [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) {y z z' : Site NF}
    (hj : 2 ≤ jj y) (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z')) ≤
      Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G +
        m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' y)) *
        ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨Fb, Gb, Hs, hTh⟩ := H.theta_at hj
  obtain ⟨n, n', hn, hn', hQn, hQn', hQe, hQe', hl⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz' hzz
  obtain ⟨Γ, hΓ0, hΓmod, hΓb⟩ := H.src_mod hβ0 hβ1 hΛm hgm hj
  have h := (Hs.sf_local_iii (β := β) (Γ := Γ) hβ0 hβ1 hΓ0 hΓmod ν (hQn) (hQe ν) (hQn') (hQe' ν)).2
  have hdfw : dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u n - dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u n' =
      c • SFBox.liftM (fun k x => (u k (x + unit _ ν) - u k x) - (u k (z' + unit _ ν) - u k z')) n := by
    simp only [dfw, sfData, inv_inv, SFBox.liftM, castS_add_e4, hn, hn']
    rw [← smul_sub, ← vecOf_subM, ← vecOf_subM, ← vecOf_subM]
  rw [hdfw, norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_liftM, hn, hl] at h
  have hε : c⁻¹ * (d1 z z' : ℝ) = (d1 z z' : ℝ) / c := by ring
  rw [hε] at h
  have h2 : c * (Real.sqrt N * √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z'))) ≤
      c * (Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G +
        m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' y)) *
        ((d1 z z' : ℝ) / c) ^ β)) := by
    refine h.trans ?_
    have hr0 : 0 ≤ ((d1 z z' : ℝ) / c) ^ β := by positivity
    calc Ksfb CN β * (Th c⁻¹ (xbar y) S.L (sfData S (jj y) u f g Nu Fu Zc)
          (Real.sqrt N * c ^ 2 * Fb) (Real.sqrt N * c * Gb) + Γ) * ((d1 z z' : ℝ) / c) ^ β
        ≤ Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * c⁻¹ * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) +
          Real.sqrt N * c * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' y))) *
          ((d1 z z' : ℝ) / c) ^ β := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 hc) hN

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

/-- **The modulus of `D_νu` on the cube about `y` with a Hölder source** (`j(y) ≥ 2`). -/
theorem mod_Du_g [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) {y z z' : Site NF}
    (hj : 2 ≤ jj y) (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z') ≤
      ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
        Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G +
        Ksfb CN β * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) * Real.exp (-phiY S δ₁ y' y))) *
        ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hL := H.L3
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hα0 := H.hα0
  have hδ := H.hδ0
  have hM0 := H.M0_nonneg
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : 0 < E := Real.exp_pos _
  set q := (d1 z z' : ℝ) / c
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one hc]; exact hzz.le
  set r := q ^ β
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 _
  have hqr : q ≤ r := by
    by_cases hq : q = 0
    · simp only [r, hq, Real.zero_rpow hβ0.ne', le_refl]
    · calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ q ^ β := Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hq0 (Ne.symm hq)) hq1 hβ1.le
  -- the box about `y`
  obtain ⟨Fb, Gb, Hs, hTh⟩ := H.theta_at hj
  obtain ⟨n, n', hn, hn', hQn, hQn', hQe, hQe', hl⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz' hzz
  have hFH := Hs.field
  -- (A) the plain differences
  have hA := H.mod_du_g hβ0 hβ1 hΛm hgm hj hz hz' hzz ν
  -- the field at `z`, `z'`
  have hXz : ‖X ν z'‖ ≤ α₁ * S.L * c⁻¹ := by
    have h := hFH.hA ν n' (inQr_mono (by linarith) hQn')
    simp only [Atil, hn', norm_smul, Real.norm_eq_abs] at h
    rw [abs_of_pos (show (0 : ℝ) < (S.L : ℝ) ^ jj y from hc)] at h
    have h' : c * ‖X ν z'‖ ≤ α₁ * S.L := h
    rw [show α₁ * S.L * c⁻¹ = (α₁ * S.L) / c by ring, le_div_iff₀ hc, mul_comm]; exact h'
  have hlip : ‖X ν z - X ν z'‖ ≤ α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * r := by
    have h := lip_box hFH.hε (g := Atil c X ν) (fun k κ hk hk' => hFH.hdA ν κ k hk hk')
      (inQr_mono (by linarith) hQn') (inQr_mono (by linarith) hQn)
    have hl' : l1 (n - n') = d1 z z' := hl
    simp only [Atil, hn, hn', ← smul_sub, norm_smul, Real.norm_eq_abs] at h
    rw [abs_of_pos (show (0 : ℝ) < (S.L : ℝ) ^ jj y from hc)] at h
    have h' : c * ‖X ν z - X ν z'‖ ≤ c⁻¹ * (α₁ * (S.L : ℝ) ^ 2) * d1 z z' := by
      refine h.trans (le_of_eq ?_); rw [hl']
    have h2 : ‖X ν z - X ν z'‖ ≤ α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * q := by
      rw [show α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * q = (c⁻¹ * (α₁ * (S.L : ℝ) ^ 2) * d1 z z') / c by simp only [q]; ring,
        le_div_iff₀ hc]
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hqr (by positivity))
  have hX32 : ∀ x, ‖X ν x‖ ≤ 1 / 32 := fun x => by
    have := X_le_one S H.hX hα0 ν x; have := H.hα; nlinarith
  -- (B) the change of the transport
  have hw : √(nsq fun k => u k (z + unit _ ν)) ≤ C2 S δ₁ Cs CN * ((S.L : ℝ) ^ 2 * c⁻¹) *
      (2 * (Real.exp (8 * S.L * δ₁) * E)) * M0 S Cs y' F G := by
    have hp := H.pointwise (z + unit _ ν)
    have hsc1 := sc_cube_ge S H.hRM8 hz
    have hsc2 := (S.sc_sub_le H.hRM1' z ν).1
    have he1 := H.exp_phi_unit z ν
    have he2 := H.exp_phi_cube hz
    have hpow : ((S.L : ℝ) ^ jj (z + unit _ ν))⁻¹ ≤ (S.L : ℝ) ^ 2 * c⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hc, inv_mul_le_iff₀ (by positivity), hc_def, ← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    refine hp.trans ?_
    gcongr
    linarith
  have hB : √(nsq fun k => Ad (cfgX X ν z) (u k (z + unit _ ν)) - Ad (cfgX X ν z') (u k (z + unit _ ν))) ≤
      16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁) * c⁻¹ ^ 2 * E * M0 S Cs y' F G * r := by
    have h := sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν z) Z - Ad (cfgX X ν z') Z) (by positivity : (0 : ℝ) ≤ 8 * ‖X ν z - X ν z'‖)
      (fun Z => hs_Ad_exp_sub_Ad_exp_le (hX32 z') (hX32 z) Z) (fun k => u k (z + unit _ ν))
    refine h.trans ?_
    calc 8 * ‖X ν z - X ν z'‖ * √(nsq fun k => u k (z + unit _ ν))
        ≤ 8 * (α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * r) * (C2 S δ₁ Cs CN * ((S.L : ℝ) ^ 2 * c⁻¹) *
          (2 * (Real.exp (8 * S.L * δ₁) * E)) * M0 S Cs y' F G) := by gcongr
      _ = _ := by ring
  -- (C) the transport of the difference
  have hwd : √(nsq fun k => u k (z + unit _ ν) - u k (z' + unit _ ν)) ≤
      Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G) * r := by
    have h := Hs.sf_local_ii hβ0 hβ1 (inQr_mono (by norm_num) (hQe ν)) (inQr_mono (by norm_num) (hQe' ν))
    have hu : ∀ w, (sfData S (jj y) u f g Nu Fu Zc).u w = SFBox.liftM u w := fun w => rfl
    have hce : castS (n := NF) (n + e4 ν) = z + unit _ ν := by rw [castS_add_e4, hn]
    have hce' : castS (n := NF) (n' + e4 ν) = z' + unit _ ν := by rw [castS_add_e4, hn']
    rw [hu, hu, show SFBox.liftM (N := N) u (n + e4 ν) - SFBox.liftM u (n' + e4 ν) =
        SFBox.liftM (fun k x => u k x - u k (z' + unit _ ν)) (n + e4 ν) by
      simp only [SFBox.liftM, hce']; rw [← vecOf_subM], norm_liftM, hce,
      show n + e4 ν - (n' + e4 ν) = n - n' by abel, hl] at h
    have hε : c⁻¹ * (d1 z z' : ℝ) = q := by simp only [q]; ring
    rw [hε] at h
    have h2 : Real.sqrt N * √(nsq fun k => u k (z + unit _ ν) - u k (z' + unit _ ν)) ≤
        Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G) * r) := by
      refine h.trans ?_
      calc Ksfb CN β * Th c⁻¹ (xbar y) S.L (sfData S (jj y) u f g Nu Fu Zc)
            (Real.sqrt N * c ^ 2 * Fb) (Real.sqrt N * c * Gb) * q ^ β
          ≤ Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G)) * r := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hN
  have hC : √(nsq fun k => Ad (cfgX X ν z') (u k (z + unit _ ν) - u k (z' + unit _ ν)) -
      (u k (z + unit _ ν) - u k (z' + unit _ ν))) ≤
      6 * α₁ * S.L * Ksfb CN β * CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G * r := by
    have h := sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν z') Z - Z) (by positivity : (0 : ℝ) ≤ 6 * ‖X ν z'‖)
      (fun Z => hs_Ad_exp_sub_le (hX32 z') Z) (fun k => u k (z + unit _ ν) - u k (z' + unit _ ν))
    refine h.trans ?_
    calc 6 * ‖X ν z'‖ * √(nsq fun k => u k (z + unit _ ν) - u k (z' + unit _ ν))
        ≤ 6 * (α₁ * S.L * c⁻¹) * (Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ * E * M0 S Cs y' F G) * r) := by gcongr
      _ = _ := by ring
  -- the decomposition
  have hdec : (fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z') = fun k =>
      ((u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z')) +
        (Ad (cfgX X ν z) (u k (z + unit _ ν)) - Ad (cfgX X ν z') (u k (z + unit _ ν))) +
        (Ad (cfgX X ν z') (u k (z + unit _ ν) - u k (z' + unit _ ν)) - (u k (z + unit _ ν) - u k (z' + unit _ ν))) := by
    funext k
    simp only [Dfw, inv_one, one_smul, Ad_sub]
    abel
  rw [hdec]
  refine (CoreLean.SFBounds.nsq_add_le _ _).trans ?_
  refine (add_le_add (CoreLean.SFBounds.nsq_add_le _ _) le_rfl).trans ?_
  calc √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z')) +
        √(nsq fun k => Ad (cfgX X ν z) (u k (z + unit _ ν)) - Ad (cfgX X ν z') (u k (z + unit _ ν))) +
        √(nsq fun k => Ad (cfgX X ν z') (u k (z + unit _ ν) - u k (z' + unit _ ν)) -
          (u k (z + unit _ ν) - u k (z' + unit _ ν)))
      ≤ Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G +
          m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) * E) * r +
        16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁) * c⁻¹ ^ 2 * E * M0 S Cs y' F G * r +
        6 * α₁ * S.L * Ksfb CN β * CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G * r := by
        gcongr
    _ = _ := by ring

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

/-- A modulus at the exponent `β` is one at every smaller exponent. -/
lemma mod_mono {β β' Λm : ℝ} (hβ' : 0 ≤ β') (hββ : β' ≤ β) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) :
    ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β' := by
  intro k μ a b hab
  refine (hgm k μ a b hab).trans (mul_le_mul_of_nonneg_left ?_ hΛm)
  have hq0 : 0 ≤ (d1 a b : ℝ) / (S.L : ℝ) ^ jj y' := by positivity
  have hq1 : (d1 a b : ℝ) / (S.L : ℝ) ^ jj y' ≤ 1 := by
    rw [div_le_one (by have := S.Lpos; positivity)]; exact hab
  by_cases hq : (d1 a b : ℝ) / (S.L : ℝ) ^ jj y' = 0
  · rw [hq]
    rcases eq_or_lt_of_le hβ' with h | h
    · rw [← h, Real.rpow_zero]; exact Real.rpow_le_one (le_refl _) zero_le_one (hβ'.trans hββ)
    · rw [Real.zero_rpow (h.trans_le hββ).ne', Real.zero_rpow h.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hq0 (Ne.symm hq)) hq1 hββ

/-- The supremum of `D_νu` on the cube about `y` with a Hölder source (the exponent `β' ≤ 1/2`). -/
theorem sup_Du_g [NeZero N] {β' Λm : ℝ} (hβ0 : 0 < β') (hβ1 : β' ≤ 1 / 2) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β')
    {y z : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤
      (3 * (S.L : ℝ) ^ 4 + Ksfb CN β' * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
        ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
          M0 S Cs y' F G +
        Ksfb CN β' * m * S.L * Real.exp S.L * (Λm + 2 * G) *
          (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) := by
  have hL1 : (1 : ℝ) ≤ S.L := by have := H.L3; linarith
  have h := H.cov_bound_g hβ0 hβ1 hΛm hgm z ν
  have hsc := sc_cube_ge S H.hRM8 hz
  have hE := H.exp_phi_cube hz
  have hM0 := H.M0_nonneg
  have hG := H.hG
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hKb : 0 ≤ Ksfb CN β' := by
    unfold Ksfb; have := KH_ge β' (by linarith); have := KD_ge β' hβ0 (by linarith); have := H.hCN; positivity
  have hA : 0 ≤ 3 * (S.L : ℝ) ^ 4 + Ksfb CN β' * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
    have := H.hα0; positivity
  have hpow : ((S.L : ℝ) ^ jj z)⁻¹ ^ 2 ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 := by
    rw [← mul_pow, ← div_eq_mul_inv]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  refine h.trans ?_
  gcongr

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

/-- **`eq:propagator-second-holder` in the fine model**: for a source with the modulus `Λ_m` at the exponent `β`
and the scale `j'`, `‖ζD_νu_k‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)(2S + Υ)`, with `S` the supremum `sup_Du_g` (at the
exponent `min β (1/2)`) times `√N` and `Υ = √N·(mod_Du_g) + 2LS`. -/
theorem holder_second [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin m) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (2 * (Real.sqrt N * ((3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs +
            24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
          ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
            M0 S Cs y' F G + Ksfb CN (min β (1 / 2)) * m * S.L * Real.exp S.L * (Λm + 2 * G) *
              (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)))) +
         (Real.sqrt N * ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
            C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) *
              M0 S Cs y' F G + Ksfb CN β * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) *
                Real.exp (-phiY S δ₁ y' y))) +
          2 * S.L * (Real.sqrt N * ((3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs +
              24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
            ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
              M0 S Cs y' F G + Ksfb CN (min β (1 / 2)) * m * S.L * Real.exp S.L * (Λm + 2 * G) *
                (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y))))))) := by
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hα0 := H.hα0
  have hM0 := H.M0_nonneg
  have hG := H.hG
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hgm' := H.mod_mono hβ'.le (min_le_left _ _) hΛm hgm
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); have := H.hCN; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  set Sv := Real.sqrt N * ((3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs +
      24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
    ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
      M0 S Cs y' F G + Ksfb CN (min β (1 / 2)) * m * S.L * Real.exp S.L * (Λm + 2 * G) *
        (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y))) with hSv
  set UD := Real.sqrt N * ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
      C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) *
        M0 S Cs y' F G + Ksfb CN β * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) *
          Real.exp (-phiY S δ₁ y' y))) with hUD
  have hSv0 : 0 ≤ Sv := by positivity
  have hUD0 : 0 ≤ UD := by positivity
  have hop : ∀ (w : Fin m → Mat), ‖w k0‖ ≤ Real.sqrt N * √(nsq w) := fun w => by
    refine (opNorm_le_sqrt_mul_hs (w k0)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => hs2 (w k)) (fun _ _ => hs2_nonneg _)
      (Finset.mem_univ k0))
  have hsup : ∀ z, (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y → ‖Dfw 1 (cfgX X) ν (u k0) z‖ ≤ Sv := fun z hz =>
    (hop (fun k => Dfw 1 (cfgX X) ν (u k) z)).trans
      (mul_le_mul_of_nonneg_left (H.sup_Du_g hβ' (min_le_right _ _) hΛm hgm' hz ν) hN0)
  refine holder_product (by exact_mod_cast S.Lpos) hjk hβ0.le ζ (fun x => Dfw 1 (cfgX X) ν (u k0) x) hZβ hZi hSv0
    (by positivity) hζs hζb hζm (fun z hz => hsup z hz) (fun z z' hz hz' hzz => ?_)
  show ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤
    (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β
  have hr0 : 0 ≤ ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
  rcases Nat.lt_or_ge (jj y) 2 with hj | hj
  · by_cases hzz' : z = z'
    · subst hzz'; simp only [sub_self, norm_zero]; positivity
    · have hd1 : (1 : ℝ) ≤ d1 z z' := by exact_mod_cast Transports.d1_pos hzz'
      have hc : (S.L : ℝ) ^ jj y ≤ S.L := by
        have := pow_le_pow_right₀ hL1 (show jj y ≤ 1 by omega); simpa using this
      have hlow : (S.L : ℝ)⁻¹ ≤ ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
        have h1 : (S.L : ℝ)⁻¹ ≤ (d1 z z' : ℝ) / (S.L : ℝ) ^ jj y := by
          rw [le_div_iff₀ (by positivity)]
          calc (S.L : ℝ)⁻¹ * (S.L : ℝ) ^ jj y ≤ (S.L : ℝ)⁻¹ * S.L := by gcongr
            _ = 1 := by field_simp
            _ ≤ d1 z z' := hd1
        by_cases hq1 : (d1 z z' : ℝ) / (S.L : ℝ) ^ jj y ≤ 1
        · calc (S.L : ℝ)⁻¹ ≤ (d1 z z' : ℝ) / (S.L : ℝ) ^ jj y := h1
            _ = ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β :=
                Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by positivity) h1) hq1 hβ1.le
        · push Not at hq1
          calc (S.L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
            _ ≤ _ := Real.one_le_rpow hq1.le hβ0.le
      have h2 : ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * Sv :=
        (norm_sub_le _ _).trans (by linarith [hsup z hz, hsup z' hz'])
      calc ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * Sv := h2
        _ = 2 * S.L * Sv * (S.L : ℝ)⁻¹ := by field_simp
        _ ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by gcongr
        _ ≤ (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
            have k := mul_nonneg hUD0 hr0
            linarith only [k]
  · have h := H.mod_Du_g hβ0 hβ1 hΛm hgm hj hz hz' hzz ν
    have h1 : ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤
        UD * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
      refine (hop (fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z')).trans ?_
      calc Real.sqrt N * √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z')
          ≤ Real.sqrt N * (((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
            C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) *
              M0 S Cs y' F G + Ksfb CN β * (m * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * G) *
                Real.exp (-phiY S δ₁ y' y))) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) :=
            mul_le_mul_of_nonneg_left h hN0
        _ = _ := by rw [hUD]; ring
    have : 0 ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
    linarith only [h1, this]

end SFBHyp

section SecondHolderTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing

/-- **The scale shift for `a_j^{-2}a_{j'}²`**: `a_j^{-2}a_{j'}²e^{-δd(y, y')} ≤ L²e^{-(7/8)δd(y, y')}`. -/
lemma scale_shift_exp0 {δ : ℝ} (hδ : 0 < δ) (hRMs : 32 * Real.log S.L / δ ≤ RMS) (y y' : Site NF) :
    ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ * S.dF y y')) ≤
      (S.L : ℝ) ^ 2 * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h := scale_shift_exp2 S hδ hRMs y y'
  have hpy : (0 : ℝ) < (S.L : ℝ) ^ jj y := by positivity
  calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ * S.dF y y'))
      = ((S.L : ℝ) ^ jj y)⁻¹ * (((S.L : ℝ) ^ jj y)⁻¹ * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ * S.dF y y'))) := by
        ring
    _ ≤ ((S.L : ℝ) ^ jj y)⁻¹ * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y'))) := by
        gcongr
    _ = _ := by field_simp

/-- The number `K₂` of `eq:propagator-second-holder` for `G'`. -/
def K2h (S : SeqDom) (N : ℕ) (δ α₁ β : ℝ) : ℝ :=
  (2 + 2 * S.L) * ((3 * (S.L : ℝ) ^ 4 + Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) * CTh S δ (Csc S N) +
      24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) * (S.L : ℝ) ^ 2 *
      Real.exp (8 * S.L * δ) * (16 * (S.L : ℝ) ^ 3 * Csc S N) +
    2 * Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) * S.L * Real.exp S.L * Real.exp (8 * S.L * δ)) +
  (Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh S δ (Csc S N) * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
      C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (8 * S.L * δ)) * (16 * (S.L : ℝ) ^ 3 * Csc S N) +
  2 * Ksfb (4 * N * (S.L : ℝ) ^ 4) β * (S.L : ℝ) ^ 2 * Real.exp S.L

/-- **`thm:small-field`(v), `eq:propagator-second-holder` for `G'`, on the torus**: for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'`, with the differences at the
spacing `a₀`, `‖ζD_{𝐔,ν}G'D^*_𝐔λ‖_β ≤ N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{-(7/8)δd(y, y')}(Λ_m + Γ)`. -/
theorem Gp_holder_second_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      {Γ Λm β : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hβ0 : 0 < β) (hβ1 : β < 1)
      (hsupp : ∀ μ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam μ x' = 0) (hbd : ∀ μ x', hs (lam μ x') ≤ Γ)
      (hmod : ∀ μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
        hs (lam μ a - lam μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
      (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) * (Λm + Γ)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : ∀ x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      (1 : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u2 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  simp only [e4]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dfw 1 (cfgX X) ν u2 x)).trans ?_
  rw [norm_one, one_mul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Γ) le_rfl hΓ (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have hsec := Hb.holder_second hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) (k0 := 0) ν ζ hZβ hZi hζs hζb hζm
    (kk := S.k) ((S.toDomSeq).sc_le y)
  simp only [zero_add] at hsec
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp0 S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' 0 Γ = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hE7 : E ≤ Real.exp (-(7 / 8 * δ * S.dF y y')) := by
    rw [hE]; exact Real.exp_le_exp.2 (by have hd := S.dF_nonneg y y'; nlinarith only [hd, hδ])
  set E7 := Real.exp (-(7 / 8 * δ * S.dF y y'))
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ (Csc S N) := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  have hα0 := H.hα0
  -- `a_j^{-2}e^{-φ(y)}M₀ ≤ 16L³C_*e^{-(7/8)δd}Γ`
  have hkey : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) ≤
      16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
        = 16 * S.L * Csc S N * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = _ := by ring
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    have : (Λm + 2 * Γ) ≤ 2 * (Λm + Γ) := by linarith
    have hE0 : 0 ≤ E := Real.exp_pos _ |>.le
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul this hE7 hE0 (by positivity)
      _ = _ := by ring
  have hΓ7 : Γ * E7 ≤ (Λm + Γ) * E7 := by
    have := Real.exp_pos (-(7 / 8 * δ * S.dF y y'))
    have k := mul_nonneg hΛm this.le
    linarith only [k]
  refine le_trans (mul_le_mul_of_nonneg_left hsec hN0) ?_
  rw [hM0]
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  -- reorganise and bound
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2)) * CTh S δ (Csc S N) +
    24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  set A2 := Ksfb (4 * N * (S.L : ℝ) ^ 4) β * CTh S δ (Csc S N) * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
    C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (8 * S.L * δ)
  set Kb' := Ksfb (4 * N * (S.L : ℝ) ^ 4) (min β (1 / 2))
  set Kb := Ksfb (4 * N * (S.L : ℝ) ^ 4) β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have e8 := Real.exp_pos (8 * S.L * δ)
  have eL := Real.exp_pos (S.L : ℝ)
  have hexpr : (2 * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
        (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
          (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))) +
      (Real.sqrt N * (A2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) +
        Kb * (((1 : ℕ) : ℝ) * (S.L : ℝ) ^ 2 * Real.exp S.L * (Λm + 2 * Γ) * E)) +
        2 * S.L * (Real.sqrt N * (A1 * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ) * E) *
          (16 * S.L * Csc S N * ((S.L : ℝ) ^ (2 * jj y') * Γ)) + Kb' * ((1 : ℕ) : ℝ) * S.L * Real.exp S.L *
            (Λm + 2 * Γ) * (Real.exp (8 * S.L * δ) * E))))) =
      Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
        Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) +
        A2 * Mt + Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
    simp only [Mt]; push_cast; ring
  rw [hexpr]
  have hbound : (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
      Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
      Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E) ≤ K2h S N δ α₁ β * E7 * (Λm + Γ) := by
    have hMt : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by
      calc Mt ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * E7 * Γ := hkey
        _ = 16 * (S.L : ℝ) ^ 3 * Csc S N * (Γ * E7) := by ring
        _ ≤ 16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7) := by gcongr
    have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) := by positivity
    have hc2 : 0 ≤ Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) := by positivity
    have hc3 : 0 ≤ Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
    have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
    calc (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)
        ≤ (2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) *
            (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Csc S N * ((Λm + Γ) * E7)) +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7)) := by gcongr
      _ = K2h S N δ α₁ β * E7 * (Λm + Γ) := by
          simp only [K2h, A1, A2, Kb, Kb']; ring
  calc Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) * Mt +
          Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)))))
      ≤ Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2h S N δ α₁ β * E7 * (Λm + Γ))))) := by gcongr
    _ = N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) * (K2h S N δ α₁ β * E7 * (Λm + Γ)))) := by
        linear_combination (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * E7 * (Λm + Γ)))) * hNN

end SecondHolderTorus

end SFBounds
end CoreLean

end
