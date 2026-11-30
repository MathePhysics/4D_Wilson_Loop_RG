/-
`prop:sf-bounds`(v) for the first differences `∇u` in the fine model (`g = 0`): the supremum `S_v` and the modulus
`Υ_v` of `v = D_{𝐔,ν}u` on the cube of the radius `2a_j` about `y` (`j = j(y)`), and the Hölder bound
`‖ζ∇u‖_β ≤ (a_k/a_j)^β(‖ζ‖^{(j)}_β + ‖ζ‖_∞)(2S_v + Υ_v)` from `eq:sf-holder-product`.

* `sc_cube_ge`, `dF_cube_le`: the sites of the cube have the scales `≥ j - 1` and the weighted distance `≤ 8L` to `y`;
* `SFBHyp.sup_Du`: `|D_νu(z)| ≤ (C_d + 24α₁L²C₂)L²a_j^{-2}e^{8Lδ₁}e^{-φ(y)}M₀` on the cube;
* `SFBHyp.mod_Du` (`j ≥ 2`): `|D_νu(z) - D_νu(z')| ≤ Υ_D(|z - z'|₁/a_j)^β`,
  `Υ_D = (K_sf(β)C_Θ(1 + 6α₁L) + 16α₁L⁴C₂e^{8Lδ₁})a_j^{-2}e^{-φ(y)}M₀` (the plain differences by `mod_du`, the
  transports by the Lipschitz bound of the field and `lem:sf-local`(ii) at the shifted points).
-/
import CoreLean.SFModuli

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian InteriorSchauder

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- The sites of the cube of the radius `2a_j` about `y` have the scales `≥ j(y) - 1`. -/
lemma sc_cube_ge (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RMS) {y z : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) :
    jj y ≤ jj z + 1 := by
  obtain ⟨n, -, hn, -, hQn, -, -, -, -⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz (by
    rw [show d1 z z = 0 by simp [d1, cd_zero]]; push_cast; exact pow_pos (by exact_mod_cast S.Lpos) _)
  have hL := L3 S
  have h := box_mem_Ω S hRM8 y (show (2 : ℝ) ≤ 9 + 2 * S.L by linarith) hQn
  rw [hn] at h
  have := ((S.toDomSeq).mem_iff z _).1 (S.mem_toDomSeq_Ω.2 h)
  omega

/-- The sites of the cube of the radius `2a_j` about `y` are at the weighted distance `≤ 8L` from `y`. -/
lemma dF_cube_le (hRM : 2 * (S.L : ℝ) ≤ RMS) {y z : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) :
    S.dF y z ≤ 8 * S.L := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [dinf_comm] at hz
  have h := S.dF_le_near (c := 2) hRM y z hz
  have hd1 : (d1 y z : ℝ) ≤ 4 * dinf y z := by
    unfold d1
    push_cast
    calc ∑ ν, (cd (y ν - z ν) : ℝ) ≤ ∑ _ν : Fin 4, (dinf y z : ℝ) :=
          Finset.sum_le_sum fun ν _ => by exact_mod_cast cd_le_dinf y z ν
      _ = 4 * dinf y z := by simp
  have hp : (S.L : ℝ) ^ jj y ≤ S.L * (S.L : ℝ) ^ (jj y - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL1 (by omega)
  have hp0 : (0 : ℝ) < (S.L : ℝ) ^ (jj y - 1) := by positivity
  refine h.trans ?_
  rw [div_le_iff₀ hp0]
  calc (d1 y z : ℝ) ≤ 4 * dinf y z := hd1
    _ ≤ 4 * (2 * (S.L : ℝ) ^ jj y) := by linarith
    _ ≤ 4 * (2 * (S.L * (S.L : ℝ) ^ (jj y - 1))) := by gcongr
    _ = 8 * S.L * (S.L : ℝ) ^ (jj y - 1) := by ring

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

/-- `e^{-φ(z)} ≤ e^{8Lδ₁}e^{-φ(y)}` on the cube about `y`. -/
lemma exp_phi_cube {y z : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) :
    Real.exp (-phiY S δ₁ y' z) ≤ Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y) := by
  have hRM : 2 * (S.L : ℝ) ≤ RMS := by have := H.hRM8; have := H.L3; nlinarith
  have hd := dF_cube_le S hRM hz
  have hl := (abs_le.1 (H.phi_lip' y z)).2
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := H.hδ0
  nlinarith

/-- **The supremum of `D_νu` on the cube about `y`** (`g = 0`). -/
theorem sup_Du [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {y z : Site NF}
    (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z) ≤
      (Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) * ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) *
        (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) * M0 S Cs y' F G := by
  have hL1 : (1 : ℝ) ≤ S.L := by have := H.L3; linarith
  have h := H.cov_bound hg0 z ν
  have hsc := sc_cube_ge S H.hRM8 hz
  have hE := H.exp_phi_cube hz
  have hM0 := H.M0_nonneg
  have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
    have := H.hα0; have := H.hCs; have := H.hCN; have := H.c1_nonneg
    have hKb : 0 ≤ Ksfb CN (1 / 2) := by
      unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
      positivity
    unfold Cd C2 CTh CF Ksf; positivity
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

set_option maxHeartbeats 1600000 in
/-- **The modulus of `D_νu` on the cube about `y`** (`j(y) ≥ 2`, `g = 0`). -/
theorem mod_Du [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y z z' : Site NF}
    (hj : 2 ≤ jj y) (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z') ≤
      (Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
        Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G *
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
  have hA := H.mod_du hg0 hβ0 hβ1 hj hz hz' hzz ν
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
  refine (sqrt_nsq_add_le _ _).trans ?_
  refine (add_le_add (sqrt_nsq_add_le _ _) le_rfl).trans ?_
  calc √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z')) +
        √(nsq fun k => Ad (cfgX X ν z) (u k (z + unit _ ν)) - Ad (cfgX X ν z') (u k (z + unit _ ν))) +
        √(nsq fun k => Ad (cfgX X ν z') (u k (z + unit _ ν) - u k (z' + unit _ ν)) -
          (u k (z + unit _ ν) - u k (z' + unit _ ν)))
      ≤ Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ ^ 2 * E * M0 S Cs y' F G) * r +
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

set_option maxHeartbeats 1600000 in
/-- **`prop:sf-bounds`(v) for `∇u`** (`g = 0`): `‖ζD_νu_k‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)(2S_v + Υ_v)` with
`S_v = √N(C_d + 24α₁L²C₂)L²a_j^{-2}e^{8Lδ₁}e^{-φ(y)}M₀` and
`Υ_v = √N(K_sf(β)C_Θ(1 + 6α₁L) + 16α₁L⁴C₂e^{8Lδ₁})a_j^{-2}e^{-φ(y)}M₀ + 2LS_v`, for `ζ` supported in `Δ̃(y)`. -/
theorem holder_grad [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF}
    (k0 : Fin m) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (2 * (Real.sqrt N * ((Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
          ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
            M0 S Cs y' F G)) +
         (Real.sqrt N * ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
           Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) +
          2 * S.L * (Real.sqrt N * ((Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
            ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
              M0 S Cs y' F G))))) := by
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hα0 := H.hα0
  have hM0 := H.M0_nonneg
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
    have hKb2 : 0 ≤ Ksfb CN (1 / 2) := by
      unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
      have := H.hCN; positivity
    unfold Cd; positivity
  set Sv := Real.sqrt N * ((Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) *
    ((S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2) * (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) *
      M0 S Cs y' F G) with hSv
  set UD := Real.sqrt N * ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
    C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) *
      M0 S Cs y' F G) with hUD
  have hSv0 : 0 ≤ Sv := by positivity
  have hUD0 : 0 ≤ UD := by positivity
  -- the operator norm of a member
  have hop : ∀ (w : Fin m → Mat), ‖w k0‖ ≤ Real.sqrt N * √(nsq w) := fun w => by
    refine (opNorm_le_sqrt_mul_hs (w k0)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => hs2 (w k)) (fun _ _ => hs2_nonneg _)
      (Finset.mem_univ k0))
  refine holder_product (by exact_mod_cast S.Lpos) hjk hβ0.le ζ (fun x => Dfw 1 (cfgX X) ν (u k0) x) hZβ hZi hSv0
    (by positivity) hζs hζb hζm (fun z hz => ?_) (fun z z' hz hz' hzz => ?_)
  · show ‖Dfw 1 (cfgX X) ν (u k0) z‖ ≤ Sv
    exact (hop (fun k => Dfw 1 (cfgX X) ν (u k) z)).trans (mul_le_mul_of_nonneg_left (H.sup_Du hg0 hz ν) hN0)
  · show ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤
      (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β
    have hr0 : 0 ≤ ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
    rcases Nat.lt_or_ge (jj y) 2 with hj | hj
    · -- the layers `0`, `1`
      by_cases hzz' : z = z'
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
        have h2 : ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * Sv := by
          refine (norm_sub_le _ _).trans ?_
          have a1 : ‖Dfw 1 (cfgX X) ν (u k0) z‖ ≤ Sv :=
            (hop (fun k => Dfw 1 (cfgX X) ν (u k) z)).trans (mul_le_mul_of_nonneg_left (H.sup_Du hg0 hz ν) hN0)
          have a2 : ‖Dfw 1 (cfgX X) ν (u k0) z'‖ ≤ Sv :=
            (hop (fun k => Dfw 1 (cfgX X) ν (u k) z')).trans (mul_le_mul_of_nonneg_left (H.sup_Du hg0 hz' ν) hN0)
          linarith
        calc ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤ 2 * Sv := h2
          _ = 2 * S.L * Sv * (S.L : ℝ)⁻¹ := by field_simp
          _ ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by gcongr
          _ ≤ (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by nlinarith
    · have h := H.mod_Du hg0 hβ0 hβ1 hj hz hz' hzz ν
      have h1 : ‖Dfw 1 (cfgX X) ν (u k0) z - Dfw 1 (cfgX X) ν (u k0) z'‖ ≤
          UD * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
        refine (hop (fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z')).trans ?_
        calc Real.sqrt N * √(nsq fun k => Dfw 1 (cfgX X) ν (u k) z - Dfw 1 (cfgX X) ν (u k) z')
            ≤ Real.sqrt N * ((Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 *
              C2 S δ₁ Cs CN * Real.exp (8 * S.L * δ₁)) * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) *
                M0 S Cs y' F G * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) := mul_le_mul_of_nonneg_left h hN0
          _ = _ := by rw [hUD]; ring
      have : 0 ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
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

/-- The supremum of `u` on the cube about `y`: `|u(z)| ≤ C₂La_j^{-1}e^{8Lδ₁}e^{-φ(y)}M₀`. -/
theorem sup_u [NeZero N] {y z : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) :
    √(nsq fun k => u k z) ≤ C2 S δ₁ Cs CN * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
      (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) * M0 S Cs y' F G := by
  have hL1 : (1 : ℝ) ≤ S.L := by have := H.L3; linarith
  have h := H.pointwise z
  have hsc := sc_cube_ge S H.hRM8 hz
  have hE := H.exp_phi_cube hz
  have hM0 := H.M0_nonneg
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  have hpow : ((S.L : ℝ) ^ jj z)⁻¹ ≤ S.L * ((S.L : ℝ) ^ jj y)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  refine h.trans ?_
  gcongr

set_option maxHeartbeats 1600000 in
/-- **`prop:sf-bounds`(v) for `u`**: `‖ζu_k‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)(2S_v + Υ_v)` with
`S_v = √NC₂La_j^{-1}e^{8Lδ₁}e^{-φ(y)}M₀` and `Υ_v = √NK_sf(β)C_Θa_j^{-1}e^{-φ(y)}M₀ + 2LS_v`, for `ζ` supported in
`Δ̃(y)` (`lem:sf-local`(ii) about `y`; the form `G'∇^*λ` of `eq:propagator-holder`). -/
theorem holder_val [NeZero N] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF}
    (k0 : Fin m) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • u k0 x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (2 * (Real.sqrt N * (C2 S δ₁ Cs CN * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
          (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) * M0 S Cs y' F G)) +
         (Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
           M0 S Cs y' F G)) +
          2 * S.L * (Real.sqrt N * (C2 S δ₁ Cs CN * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
            (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) * M0 S Cs y' F G))))) := by
  have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hL := H.L3
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hM0 := H.M0_nonneg
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hCTh : 0 ≤ CTh S δ₁ Cs := by unfold CTh CF; have := H.c1_nonneg; have := H.hCs; positivity
  have hC2 : 0 ≤ C2 S δ₁ Cs CN := by
    unfold C2 CTh CF Ksf; have := H.hCN; have := H.c1_nonneg; have := H.hCs; positivity
  set Sv := Real.sqrt N * (C2 S δ₁ Cs CN * (S.L * ((S.L : ℝ) ^ jj y)⁻¹) *
    (Real.exp (8 * S.L * δ₁) * Real.exp (-phiY S δ₁ y' y)) * M0 S Cs y' F G) with hSv
  set UD := Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
    M0 S Cs y' F G)) with hUD
  have hSv0 : 0 ≤ Sv := by positivity
  have hUD0 : 0 ≤ UD := by positivity
  have hop : ∀ (w : Fin m → Mat), ‖w k0‖ ≤ Real.sqrt N * √(nsq w) := fun w => by
    refine (opNorm_le_sqrt_mul_hs (w k0)).trans (mul_le_mul_of_nonneg_left ?_ hN0)
    rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => hs2 (w k)) (fun _ _ => hs2_nonneg _)
      (Finset.mem_univ k0))
  refine holder_product (by exact_mod_cast S.Lpos) hjk hβ0.le ζ (fun x => u k0 x) hZβ hZi hSv0
    (by positivity) hζs hζb hζm (fun z hz => ?_) (fun z z' hz hz' hzz => ?_)
  · show ‖u k0 z‖ ≤ Sv
    exact (hop (fun k => u k z)).trans (mul_le_mul_of_nonneg_left (H.sup_u hz) hN0)
  · show ‖u k0 z - u k0 z'‖ ≤ (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β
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
        have a1 : ‖u k0 z‖ ≤ Sv := (hop (fun k => u k z)).trans (mul_le_mul_of_nonneg_left (H.sup_u hz) hN0)
        have a2 : ‖u k0 z'‖ ≤ Sv := (hop (fun k => u k z')).trans (mul_le_mul_of_nonneg_left (H.sup_u hz') hN0)
        have h2 : ‖u k0 z - u k0 z'‖ ≤ 2 * Sv := (norm_sub_le _ _).trans (by linarith)
        calc ‖u k0 z - u k0 z'‖ ≤ 2 * Sv := h2
          _ = 2 * S.L * Sv * (S.L : ℝ)⁻¹ := by field_simp
          _ ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by gcongr
          _ ≤ (UD + 2 * S.L * Sv) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by nlinarith
    · have h := H.mod_u hβ0 hβ1 hj hz hz' hzz
      have h1 : ‖u k0 z - u k0 z'‖ ≤ UD * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
        refine (hop (fun k => u k z - u k z')).trans ?_
        calc Real.sqrt N * √(nsq fun k => u k z - u k z')
            ≤ Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
              M0 S Cs y' F G) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) := mul_le_mul_of_nonneg_left h hN0
          _ = _ := by rw [hUD]; ring
      have : 0 ≤ 2 * S.L * Sv * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
      nlinarith

end SFBHyp

end SFBounds
end CoreLean

end
