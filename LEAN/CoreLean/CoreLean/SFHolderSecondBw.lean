/-
`thm:small-field`(v), `eq:propagator-second-holder` with `∇^*` in the place of the left `∇`: `‖ζ∇^*G'∇^*λ‖_β` and
`‖ζ∇^*G(D^*_𝐔K)‖_β`, in the fine model and on the torus.

* `SFBHyp.holder_Dbw_of`: the Hölder bound of `ζD^*_νu` from a supremum `S_d` and a modulus `Υ_d` of `D_νu` on the cube
  of the radius `2a_j` about `y` (the argument of `holder_Dbw` with the bounds of `D_νu` as hypotheses): it is
  `(2 + 8α₁L²)` times the bound `(a_k/a_j)^β(Z_β + Z_∞)(2√NS_d + √NΥ_d + 2L√NS_d)` of `holder_product`;
* `SFBHyp.holder_second_bw` (with `sup_Du_g`, `mod_Du_g`), `Gp_holder_second_bw_torus`,
  `VecHyp.holder_second_bw_K`, `Gs_holder_second_bw_torus`.
-/
import CoreLean.SFSecondBw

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

set_option maxHeartbeats 3200000 in
/-- **The Hölder bound of `ζD^*_νu` from the bounds of `D_νu` on the cube about `y`**: if `|D_νu| ≤ S_d` on the
cube of the radius `2a_j` about `y` and, for `j ≥ 2`, `|D_νu(z) - D_νu(z')| ≤ Υ_d(|z - z'|₁/a_j)^β` at its pairs with
`|z - z'|₁ < a_j`, then `‖ζD^*_νu_{k₀}‖^{(k)}_β ≤ (2 + 8α₁L²)(a_k/a_j)^β(Z_β + Z_∞)(2√NS_d + √NΥ_d + 2L√NS_d)`. -/
theorem holder_Dbw_of [NeZero N] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF}
    (k0 : Fin m) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) {Sd UDh : ℝ} (hSd0 : 0 ≤ Sd) (hUDh0 : 0 ≤ UDh)
    (hsupD : ∀ z, (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y → √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤ Sd)
    (hmodD : 2 ≤ jj y → ∀ z z', (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y → (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y →
      (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y →
      √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z') ≤
        UDh * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (u k0) x) ≤
      (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (2 * (Real.sqrt N * Sd) + (Real.sqrt N * UDh + 2 * S.L * (Real.sqrt N * Sd))))) := by
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hα0 := H.hα0
  have hX32 : ∀ x, ‖X ν x‖ ≤ 1 / 32 := fun x => by
    have := X_le_one S H.hX hα0 ν x; have := H.hα; nlinarith
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  have hc1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set E := Real.exp (-phiY S δ₁ y' y)
  have hop : ∀ (w : Fin m → Mat), ‖w k0‖ ≤ Real.sqrt N * √(nsq w) := fun w => by
    refine (opNorm_le_sqrt_mul_hs (w k0)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => hs2 (w k)) (fun _ _ => hs2_nonneg _)
      (Finset.mem_univ k0))
  -- the values at the shifted site
  have hsup : ∀ z, (dinf z y : ℝ) < 2 * c → (dinf (z - unit _ ν) y : ℝ) < 2 * c →
      √(nsq fun k => Dbw 1 (cfgX X) ν (u k) z) ≤ 2 * Sd := fun z _ hzm => by
    have e : (fun k => Dbw 1 (cfgX X) ν (u k) z) =
        fun k => (fun Z => -Ad (cfgX X ν (z - unit _ ν))⁻¹ Z) (Dfw 1 (cfgX X) ν (u k) (z - unit _ ν)) := by
      funext k; exact Dbw_eq_Dfw S (cfgX X) ν (u k) z
    rw [e]
    refine (sqrt_nsq_map_le (T := fun Z => -Ad (cfgX X ν (z - unit _ ν))⁻¹ Z) (by norm_num : (0 : ℝ) ≤ 2)
      (fun Z => by rw [SupportCont.hs_neg]; exact hs_Ad_inv_le (hX32 _) Z) _).trans ?_
    exact mul_le_mul_of_nonneg_left (hsupD _ hzm) (by norm_num)
  refine (holder_product_in (by exact_mod_cast S.Lpos) hjk hβ0.le ζ (fun x => Dbw 1 (cfgX X) ν (u k0) x)
    (Sv := Real.sqrt N * (2 * Sd))
    (Υv := Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) + 2 * S.L * (Real.sqrt N * (2 * Sd)))
    hZβ hZi (by positivity) (by positivity) hζs hζb hζm (fun z hz => ?_) (fun z z' hz hzz => ?_)).trans
      ?_
  · -- the supremum
    have hsc := shift_cube S ν hz (show (d1 z z : ℝ) < c by simp [d1, cd_zero]; positivity)
    exact (hop (fun k => Dbw 1 (cfgX X) ν (u k) z)).trans (mul_le_mul_of_nonneg_left (hsup z (by linarith) hsc.1) hN0)
  · -- the modulus
    obtain ⟨hzm, hzm'⟩ := shift_cube S ν hz hzz
    have hz2 : (dinf z y : ℝ) < 2 * c := by linarith
    have hr0 : 0 ≤ ((d1 z z' : ℝ) / c) ^ β := by positivity
    rcases Nat.lt_or_ge (jj y) 2 with hj | hj
    · by_cases hzz' : z = z'
      · subst hzz'; simp only [sub_self, norm_zero]; positivity
      · have hd1 : (1 : ℝ) ≤ d1 z z' := by exact_mod_cast Transports.d1_pos hzz'
        have hcL : c ≤ S.L := by
          have := pow_le_pow_right₀ hL1 (show jj y ≤ 1 by omega); simpa using this
        have hlow : (S.L : ℝ)⁻¹ ≤ ((d1 z z' : ℝ) / c) ^ β := by
          have h1 : (S.L : ℝ)⁻¹ ≤ (d1 z z' : ℝ) / c := by
            rw [le_div_iff₀ hc]
            calc (S.L : ℝ)⁻¹ * c ≤ (S.L : ℝ)⁻¹ * S.L := by gcongr
              _ = 1 := by field_simp
              _ ≤ d1 z z' := hd1
          have hq1 : (d1 z z' : ℝ) / c ≤ 1 := by rw [div_le_one hc]; exact hzz.le
          calc (S.L : ℝ)⁻¹ ≤ (d1 z z' : ℝ) / c := h1
            _ = ((d1 z z' : ℝ) / c) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((d1 z z' : ℝ) / c) ^ β :=
                Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by positivity) h1) hq1 hβ1.le
        have hz'2 : (dinf z' y : ℝ) < 2 * c := by
          have t := dinf_triangle z' z y
          have : (dinf z' z : ℝ) ≤ d1 z z' := by rw [dinf_comm]; exact_mod_cast dinf_le_d1 z z'
          have t' : (dinf z' y : ℝ) ≤ dinf z' z + dinf z y := by exact_mod_cast t
          linarith
        have a1 := (hop (fun k => Dbw 1 (cfgX X) ν (u k) z)).trans (mul_le_mul_of_nonneg_left (hsup z hz2 hzm) hN0)
        have a2 := (hop (fun k => Dbw 1 (cfgX X) ν (u k) z')).trans
          (mul_le_mul_of_nonneg_left (hsup z' hz'2 hzm') hN0)
        have h2 : ‖Dbw 1 (cfgX X) ν (u k0) z - Dbw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * (Real.sqrt N * (2 * Sd)) :=
          (norm_sub_le _ _).trans (by linarith)
        have hS0 : 0 ≤ Real.sqrt N * (2 * Sd) := by positivity
        have : 0 ≤ Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) * ((d1 z z' : ℝ) / c) ^ β := by
          positivity
        calc ‖Dbw 1 (cfgX X) ν (u k0) z - Dbw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * (Real.sqrt N * (2 * Sd)) := h2
          _ = 2 * S.L * (Real.sqrt N * (2 * Sd)) * (S.L : ℝ)⁻¹ := by field_simp
          _ ≤ 2 * S.L * (Real.sqrt N * (2 * Sd)) * ((d1 z z' : ℝ) / c) ^ β := by gcongr
          _ ≤ _ := by nlinarith
    · -- `j ≥ 2`: the transport and the difference
      set zm := z - unit _ ν
      set zm' := z' - unit _ ν
      have hdzm : d1 zm' zm = d1 z z' := by rw [d1_sub_sub, Transports.d1_comm]
      have hdzm' : d1 zm zm' = d1 z z' := d1_sub_sub S z z' _
      have hlip := H.lip_X hj hzm hzm' (by rw [hdzm']; exact hzz) ν
      rw [hdzm'] at hlip
      have hq1 : (d1 z z' : ℝ) / c ≤ 1 := by rw [div_le_one hc]; exact hzz.le
      have hqr : (d1 z z' : ℝ) / c ≤ ((d1 z z' : ℝ) / c) ^ β := by
        by_cases hq : (d1 z z' : ℝ) / c = 0
        · rw [hq, Real.zero_rpow hβ0.ne']
        · calc (d1 z z' : ℝ) / c = ((d1 z z' : ℝ) / c) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((d1 z z' : ℝ) / c) ^ β :=
                Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (by positivity) (Ne.symm hq)) hq1 hβ1.le
      have hlip' : ‖X ν zm - X ν zm'‖ ≤ α₁ * (S.L : ℝ) ^ 2 * ((d1 z z' : ℝ) / c) ^ β := by
        refine hlip.trans ?_
        calc α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * ((d1 z z' : ℝ) / c) ≤ α₁ * (S.L : ℝ) ^ 2 * 1 * ((d1 z z' : ℝ) / c) ^ β := by
              gcongr
          _ = _ := by ring
      have hdec : (fun k => Dbw 1 (cfgX X) ν (u k) z - Dbw 1 (cfgX X) ν (u k) z') = fun k =>
          (Ad (cfgX X ν zm')⁻¹ (Dfw 1 (cfgX X) ν (u k) zm) - Ad (cfgX X ν zm)⁻¹ (Dfw 1 (cfgX X) ν (u k) zm)) +
            Ad (cfgX X ν zm')⁻¹ (Dfw 1 (cfgX X) ν (u k) zm' - Dfw 1 (cfgX X) ν (u k) zm) := by
        funext k
        rw [Dbw_eq_Dfw S (cfgX X) ν (u k) z, Dbw_eq_Dfw S (cfgX X) ν (u k) z', Ad_sub]
        abel
      have hP : √(nsq fun k => Ad (cfgX X ν zm')⁻¹ (Dfw 1 (cfgX X) ν (u k) zm) -
          Ad (cfgX X ν zm)⁻¹ (Dfw 1 (cfgX X) ν (u k) zm)) ≤ 8 * (α₁ * (S.L : ℝ) ^ 2 * ((d1 z z' : ℝ) / c) ^ β) * Sd := by
        have h := sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν zm')⁻¹ Z - Ad (cfgX X ν zm)⁻¹ Z)
          (by positivity : (0 : ℝ) ≤ 8 * ‖X ν zm - X ν zm'‖) (fun Z => by
            show hs (Ad (expU (Complex.I • X ν zm'))⁻¹ Z - Ad (expU (Complex.I • X ν zm))⁻¹ Z) ≤ _
            rw [Ad_expU_inv, Ad_expU_inv]
            have h := hs_Ad_exp_sub_Ad_exp_le (X := -X ν zm) (X' := -X ν zm') (by rw [norm_neg]; exact hX32 _)
              (by rw [norm_neg]; exact hX32 _) Z
            rwa [show -X ν zm' - -X ν zm = -(X ν zm' - X ν zm) by abel, norm_neg, norm_sub_rev] at h)
          (fun k => Dfw 1 (cfgX X) ν (u k) zm)
        refine h.trans ?_
        exact mul_le_mul (by gcongr) (hsupD _ hzm) (Real.sqrt_nonneg _) (by positivity)
      have hQ : √(nsq fun k => Ad (cfgX X ν zm')⁻¹ (Dfw 1 (cfgX X) ν (u k) zm' - Dfw 1 (cfgX X) ν (u k) zm)) ≤
          2 * (UDh * ((d1 z z' : ℝ) / c) ^ β) := by
        refine (sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν zm')⁻¹ Z) (by norm_num : (0 : ℝ) ≤ 2)
          (fun Z => hs_Ad_inv_le (hX32 _) Z) _).trans ?_
        have h := hmodD hj zm' zm hzm' hzm (by rw [hdzm]; exact hzz)
        rw [hdzm] at h
        exact mul_le_mul_of_nonneg_left h (by norm_num)
      have hv : √(nsq fun k => Dbw 1 (cfgX X) ν (u k) z - Dbw 1 (cfgX X) ν (u k) z') ≤
          (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) * ((d1 z z' : ℝ) / c) ^ β := by
        rw [hdec]
        refine (sqrt_nsq_add_le _ _).trans ?_
        have := add_le_add hP hQ
        refine this.trans (le_of_eq ?_); ring
      have h1 := (hop (fun k => Dbw 1 (cfgX X) ν (u k) z - Dbw 1 (cfgX X) ν (u k) z')).trans
        (mul_le_mul_of_nonneg_left hv hN0)
      have : 0 ≤ 2 * S.L * (Real.sqrt N * (2 * Sd)) * ((d1 z z' : ℝ) / c) ^ β := by positivity
      calc ‖Dbw 1 (cfgX X) ν (u k0) z - Dbw 1 (cfgX X) ν (u k0) z'‖
          ≤ Real.sqrt N * ((8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) * ((d1 z z' : ℝ) / c) ^ β) := h1
        _ ≤ _ := by nlinarith
  · have hfac : 0 ≤ ((S.L : ℝ) ^ kk / c) ^ β * (Zβ + Zi) := by positivity
    have key : 2 * (Real.sqrt N * (2 * Sd)) + (Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) +
        2 * S.L * (Real.sqrt N * (2 * Sd))) ≤
        (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (2 * (Real.sqrt N * Sd) + (Real.sqrt N * UDh + 2 * S.L * (Real.sqrt N * Sd))) := by
      have e : (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (2 * (Real.sqrt N * Sd) + (Real.sqrt N * UDh +
          2 * S.L * (Real.sqrt N * Sd))) - (2 * (Real.sqrt N * (2 * Sd)) + (Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd +
            2 * UDh) + 2 * S.L * (Real.sqrt N * (2 * Sd)))) =
          Real.sqrt N * ((8 * α₁ * (S.L : ℝ) ^ 2 + 16 * α₁ * (S.L : ℝ) ^ 3) * Sd + 8 * α₁ * (S.L : ℝ) ^ 2 * UDh) := by
        ring
      have : 0 ≤ Real.sqrt N * ((8 * α₁ * (S.L : ℝ) ^ 2 + 16 * α₁ * (S.L : ℝ) ^ 3) * Sd +
          8 * α₁ * (S.L : ℝ) ^ 2 * UDh) := by positivity
      linarith
    calc ((S.L : ℝ) ^ kk / c) ^ β * ((Zβ + Zi) * (2 * (Real.sqrt N * (2 * Sd)) +
          (Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) + 2 * S.L * (Real.sqrt N * (2 * Sd)))))
        = (((S.L : ℝ) ^ kk / c) ^ β * (Zβ + Zi)) * (2 * (Real.sqrt N * (2 * Sd)) +
          (Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) + 2 * S.L * (Real.sqrt N * (2 * Sd)))) := by ring
      _ ≤ (((S.L : ℝ) ^ kk / c) ^ β * (Zβ + Zi)) * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) *
          (2 * (Real.sqrt N * Sd) + (Real.sqrt N * UDh + 2 * S.L * (Real.sqrt N * Sd)))) :=
          mul_le_mul_of_nonneg_left key hfac
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **`eq:propagator-second-holder` with `∇^*` in the place of the left `∇`, in the fine model**:
`(2 + 8α₁L²)` times the bound of `holder_second` (`holder_Dbw_of` with `sup_Du_g`, `mod_Du_g`). -/
theorem holder_second_bw [NeZero N] {β Λm : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hΛm : 0 ≤ Λm)
    (hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (g k μ a - g k μ b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin m) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (u k0) x) ≤
      (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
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
                (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)))))))) := by
  have hL := H.L3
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
  exact H.holder_Dbw_of hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm hjk (by positivity) (by positivity)
    (fun z hz => H.sup_Du_g hβ' (min_le_right _ _) hΛm hgm' hz ν)
    (fun hj z z' hz hz' hzz => H.mod_Du_g hβ0 hβ1 hΛm hgm hj hz hz' hzz ν)

end SFBHyp

section SecondHolderBwTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(v), `eq:propagator-second-holder` for `G'` with `∇^*` in the place of the left `∇`, on
the torus** (`(2 + 8α₁L²)` times the bound of `Gp_holder_second_torus`; `SFBHyp.holder_second_bw`): for `λ = (λ_μ)` supported in
`Δ̃(y')` with `|λ| ≤ Γ` and the modulus `Λ_m` at the exponent `β` and the scale `j'`, with the differences at the
spacing `a₀`, `‖ζD_{𝐔,ν}G'D^*_𝐔λ‖_β ≤ N(a_k/a_j)^β(Z_β + Z_∞)K₂e^{-(7/8)δd(y, y')}(Λ_m + Γ)`. -/
theorem Gp_holder_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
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
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x) ≤
        (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (K2h S N δ α₁ β * Real.exp (-(7 / 8 * δ * S.dF y y')) * (Λm + Γ))))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam Γ Λm β hΓ hΛm hβ0 hβ1 hsupp hbd
    hmod ζ Zβ Zi hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam)
  have e4 : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam)) x =
      (1 : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u2 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam) =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  simp only [e4]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dbw 1 (cfgX X) ν u2 x)).trans ?_
  rw [norm_one, one_mul]
  have Hb := H.sfbHyp hy' (f := 0) (g := lam) (F := 0) (G := Γ) le_rfl hΓ (fun x _ => rfl) hsupp
    (fun x => by simp [hs, hs2, ntr]) hbd
  have hsec := Hb.holder_second_bw hβ0 hβ1 hΛm (fun k μ a b hab => hmod μ a b hab) (k0 := 0) ν ζ hZβ hZi hζs hζb hζm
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
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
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
    have := Real.exp_pos (-(7 / 8 * δ * S.dF y y')); nlinarith
  refine le_trans (mul_le_mul_of_nonneg_left hsec hN0) ?_
  refine le_trans (le_of_eq (mul_left_comm _ _ _)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := H.hα0; positivity)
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

end SecondHolderBwTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators
  CompressedInverse

namespace VecHyp

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X W QOp α₁ η δ0 δ₁ c CN)
include V

set_option maxHeartbeats 3200000 in
/-- **`eq:propagator-second-holder` for `∇^*GD^*_𝐔`** in the fine model, componentwise: for `K` supported in
`Δ̃(y')` with `|K_μ| ≤ Γ` and the modulus `Λ_m` of its components at the exponent `β` and the scale `j'`,
`‖ζD_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)√NK₂e^{-(7/8)δ₁d(y, y')}(Λ_m + Γ)`. -/
theorem holder_second_bw_K {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {K : Fin 4 → Fin 4 → Site NF → Mat}
    {Γ Λm : ℝ} (hΓ : 0 ≤ Γ) (hΛm : 0 ≤ Λm) (hKs : ∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0)
    (hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (0 + DsU S X K))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmod : ∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β)
    {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤
      (2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ c) CN α₁ β * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
          (Λm + Γ))))) := by
  have Hb := V.sfbHyp hy' le_rfl hΓ (fun k x _ => rfl) hKs (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
  have hgm : ∀ k μ (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
      hs (piProj hG (K μ k a) - piProj hG (K μ k b)) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β := by
    intro k μ a b hab
    have e : piProj hG (K μ k a) - piProj hG (K μ k b) = piProj hG (K μ k a - K μ k b) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, proj_add, ← neg_one_smul ℂ (K μ k b), proj_smul, neg_one_smul]
    rw [e]; exact (hs_proj_le hG _).trans (hmod μ k a b hab)
  have hsec := Hb.holder_second_bw hβ0 hβ1 hΛm hgm k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hsec.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by have := V.H.hα0; positivity)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp0 S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' 0 Γ = 16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ) := by unfold M0; ring
  obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
  have hβ' : 0 < min β (1 / 2) := lt_min hβ0 (by norm_num)
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hKb' : 0 ≤ Ksfb CN (min β (1 / 2)) := by
    unfold Ksfb; have := KH_ge (min β (1 / 2)) (by have := min_le_right β (1 / 2); linarith)
    have := KD_ge (min β (1 / 2)) hβ' (by have := min_le_right β (1 / 2); linarith); positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by
    unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
    positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  have hE7 : E ≤ E7 := by
    rw [hE]; exact Real.exp_le_exp.2 (by have := S.dF_nonneg y y'; nlinarith)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE70 : 0 ≤ E7 := (Real.exp_pos _).le
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  set A1 := 3 * (S.L : ℝ) ^ 4 + Ksfb CN (min β (1 / 2)) * CTh S δ₁ Cs + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN
  set A2 := Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
    Real.exp (8 * S.L * δ₁)
  set Kb' := Ksfb CN (min β (1 / 2))
  set Kb := Ksfb CN β
  set Mt := ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (2 * jj y') * Γ))
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hkey : Mt ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by
    have h1 : Mt = 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') *
        Real.exp (-(δ₁ * S.dF y y'))) := by simp only [Mt, hE]; ring
    rw [h1]
    calc 16 * S.L * Cs * Γ * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (2 * jj y') * Real.exp (-(δ₁ * S.dF y y')))
        ≤ 16 * S.L * Cs * Γ * ((S.L : ℝ) ^ 2 * E7) := by gcongr
      _ = 16 * (S.L : ℝ) ^ 3 * Cs * (Γ * E7) := by ring
      _ ≤ 16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7) := by gcongr; linarith
  have hΓE : (Λm + 2 * Γ) * E ≤ 2 * ((Λm + Γ) * E7) := by
    calc (Λm + 2 * Γ) * E ≤ 2 * (Λm + Γ) * E7 := mul_le_mul (by linarith) hE7 hE0 (by positivity)
      _ = _ := by ring
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hc1 : 0 ≤ A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) := by positivity
  have hc2 : 0 ≤ 4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) := by positivity
  have hc3 : 0 ≤ 4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L := by positivity
  have hL2 : (0 : ℝ) ≤ 2 + 2 * S.L := by positivity
  calc _ = Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) * Mt +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * ((Λm + 2 * Γ) * E)) + A2 * Mt +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * ((Λm + 2 * Γ) * E)) := by
        simp only [Mt]; push_cast; ring
    _ ≤ Real.sqrt N * ((2 + 2 * S.L) * (A1 * (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ₁) *
            (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb' * S.L * Real.exp S.L * Real.exp (8 * S.L * δ₁) * (2 * ((Λm + Γ) * E7))) +
          A2 * (16 * (S.L : ℝ) ^ 3 * Cs * ((Λm + Γ) * E7)) +
          4 * Kb * (S.L : ℝ) ^ 2 * Real.exp S.L * (2 * ((Λm + Γ) * E7))) := by gcongr
    _ = _ := by simp only [K2g, A1, A2, Kb, Kb']; ring

end VecHyp

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(viii) with (v), `eq:propagator-second-holder` for `G` with `∇^*` in the place of the left
`∇`, on the torus** (`VecHyp.holder_second_bw_K`, `Gs_holder_transfer_bw`). -/
theorem Gs_holder_second_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y' ∈ detB S.toDomSeq →
        ∀ {K : Fin 4 → Fin 4 → Site NF → Mat} {Γ Λm : ℝ}, 0 ≤ Γ → 0 ≤ Λm →
        (∀ μ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → K μ k x = 0) → (∀ μ x, nsq (fun k => K μ k x) ≤ Γ ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 →
        (∀ μ k (a b : Site NF), (d1 a b : ℝ) ≤ (S.L : ℝ) ^ jj y' →
          hs (K μ k a - K μ k b) ≤ Λm * ((d1 a b : ℝ) / (S.L : ℝ) ^ jj y') ^ β) →
        ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True)
              (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (0 + DsU S X K) k0) x) ≤
          SequenceAverages.a0 S * ((2 + 8 * α₁ * (S.L : ℝ) ^ 2) * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Real.sqrt N * (K2g S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β *
              Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * (Λm + Γ)))))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  intro y y' hy' K Γ Λm hΓ hΛm hKs hKb β hβ0 hβ1 hmod k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact Gs_holder_transfer_bw S hU ha hGs 0 K k0 ν ζ (fun v hv hT =>
    V.holder_second_bw_K hy' hΓ hΛm hKs hKb hv hT hβ0 hβ1 hmod k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))

end SFBounds
end CoreLean

end
