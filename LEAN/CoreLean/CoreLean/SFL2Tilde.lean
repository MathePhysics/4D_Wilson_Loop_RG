/-
`thm:small-field`(vi) for sources supported in `Δ̃(y')`: the weighted norms of the sources (`fN_le_l2t`, `gN_le_l2t`,
`eF_src_le_l2t`) and the first group in the fine model (`SFBHyp.l2_bounds_t`). These are the bounds which the
interchanges of `∇` and `∇^*` use, the interchanged sources being supported in `Δ̃(y')`.
-/
import CoreLean.SFCovariance

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- **`‖e^φf‖_{w⁻¹} ≤ 2a_{j'+1}‖f‖₂`** for `f` supported in `Δ̃(y')`. -/
lemma fN_le_l2t (hRM : (S.L : ℝ) ≤ RMS) {δ₁ : ℝ} (hδ0 : 0 ≤ δ₁) (hδ : δ₁ ≤ 1 / (128 * S.L)) {y' : Site NF}
    {f : Fin m → Site NF → Mat} (hfs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → f k x = 0) :
    √(fN S (phiY S δ₁ y') f) ≤ 2 * ((S.L : ℝ) ^ jj y' * S.L) * √(∑ x, nsq fun k => f k x) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hle : fN S (phiY S δ₁ y') f ≤ (2 * ((S.L : ℝ) ^ jj y' * S.L)) ^ 2 * ∑ x, nsq fun k => f k x := by
    unfold fN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : (dinf x y' : ℝ) < (S.L : ℝ) ^ jj y'
    · have hsc := (S.tilde_scale hRM hx).2
      have he := exp_phi_tilde S hRM hδ0 hδ hx
      have hn := nsq_nonneg (fun k => f k x)
      have hp : (S.L : ℝ) ^ (2 * jj x) ≤ ((S.L : ℝ) ^ jj y' * S.L) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hL (by omega)
      have he' : Real.exp (2 * phiY S δ₁ y' x) ≤ 4 := he
      calc (S.L : ℝ) ^ (2 * jj x) * Real.exp (2 * phiY S δ₁ y' x) * nsq (fun k => f k x)
          ≤ ((S.L : ℝ) ^ jj y' * S.L) ^ 2 * 4 * nsq (fun k => f k x) := by gcongr
        _ = _ := by ring
    · have h0 : (nsq fun k => f k x) = 0 := by simp [nsq, hfs _ x (not_lt.1 hx), hs2, ntr]
      rw [h0]; simp
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **`‖e^φg‖₂ ≤ 2‖g‖₂`** for `g` supported in `Δ̃(y')`. -/
lemma gN_le_l2t (hRM : (S.L : ℝ) ≤ RMS) {δ₁ : ℝ} (hδ0 : 0 ≤ δ₁) (hδ : δ₁ ≤ 1 / (128 * S.L)) {y' : Site NF}
    {g : Fin m → Fin 4 → Site NF → Mat} (hgs : ∀ k μ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → g k μ x = 0) :
    √(gN S (phiY S δ₁ y') g) ≤ 2 * √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x) := by
  have hle : gN S (phiY S δ₁ y') g ≤ 2 ^ 2 * ∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x := by
    unfold gN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    by_cases hx : (dinf x y' : ℝ) < (S.L : ℝ) ^ jj y'
    · have he : Real.exp (2 * phiY S δ₁ y' x) ≤ 2 ^ 2 := by
        have := exp_phi_tilde S hRM hδ0 hδ hx; norm_num; exact this
      exact mul_le_mul_of_nonneg_right he (nsq_nonneg _)
    · have h0 : (nsq fun k => g k μ x) = 0 := by simp [nsq, hgs _ μ x (not_lt.1 hx), hs2, ntr]
      rw [h0]; simp
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **`‖e^φf‖₂ ≤ 2‖f‖₂`** for `f` supported in `Δ̃(y')`. -/
lemma eF_src_le_l2t (hRM : (S.L : ℝ) ≤ RMS) {δ₁ : ℝ} (hδ0 : 0 ≤ δ₁) (hδ : δ₁ ≤ 1 / (128 * S.L)) {y' : Site NF}
    {f : Fin m → Site NF → Mat} (hfs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → f k x = 0) :
    √(∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq fun k => f k z) ≤ 2 * √(∑ x, nsq fun k => f k x) := by
  have hle : ∑ z, Real.exp (2 * phiY S δ₁ y' z) * nsq (fun k => f k z) ≤ 2 ^ 2 * ∑ x, nsq fun k => f k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : (dinf z y' : ℝ) < (S.L : ℝ) ^ jj y'
    · have he : Real.exp (2 * phiY S δ₁ y' z) ≤ 2 ^ 2 := by
        have := exp_phi_tilde S hRM hδ0 hδ hz; norm_num; exact this
      exact mul_le_mul_of_nonneg_right he (nsq_nonneg _)
    · have h0 : (nsq fun k => f k z) = 0 := by simp [nsq, hfs _ z (not_lt.1 hz), hs2, ntr]
      rw [h0]; simp
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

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

/-- **The weighted norms of `u` for sources in `Δ̃(y')`**:
`‖e^φu‖_w + ‖∂(e^φu)‖₂ ≤ 2C_*(a_{j'}L‖f‖₂ + ‖g‖₂)`. -/
theorem wnorm_t : √(wN S (eF S (phiY S δ₁ y') u)) + √(dN S (eF S (phiY S δ₁ y') u)) ≤
    2 * Cs * ((S.L : ℝ) ^ jj y' * S.L * √(∑ x, nsq fun k => f k x) + √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by
  have h1 := H.H1 _ H.phi_lip'
  have hf := fN_le_l2t S H.hRML H.hδ0.le H.hδ H.hfs
  have hg := gN_le_l2t S H.hRML H.hδ0.le H.hδ H.hgs
  have hCs := H.hCs
  refine h1.trans ?_
  calc Cs * (√(fN S (phiY S δ₁ y') f) + √(gN S (phiY S δ₁ y') g))
      ≤ Cs * (2 * ((S.L : ℝ) ^ jj y' * S.L) * √(∑ x, nsq fun k => f k x) +
          2 * √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by gcongr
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
/-- **The interchanged gradient `‖h∇^*u‖₂`**, by `D^*_νu(x) = -Ad_{𝐔(x,x-e_ν)}D_νu(x - e_ν)`:
`‖h∇^*u‖₂ ≤ 12Le^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞(‖∂(e^φu)‖₂ + ‖e^φu‖_w)` for `h` supported in `Δ(y)`. -/
theorem l2_grad_bw [NeZero N] {y : Site NF} (hy : y ∈ detB S.toDomSeq) {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (u k) x) ≤
      12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have hδ := H.hδ0.le
  have hL3 := H.L3
  have hα0 := H.hα0
  have hα32 : α₁ ≤ 1 / 32 := by have := H.hα; nlinarith
  set ph := phiY S δ₁ y'
  set c := Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh
  have hc : 0 ≤ c := by positivity
  set v := eF S ph u
  set A : Site NF → Fin 4 → ℝ := fun z ν => nsq fun k => v k (z + unit NF ν) - v k z
  set B : Site NF → ℝ := fun z => ((S.L : ℝ) ^ (2 * jj z))⁻¹ * nsq fun k => v k z
  have hA0 : ∀ z ν, 0 ≤ A z ν := fun _ _ => nsq_nonneg _
  have hB0 : ∀ z, 0 ≤ B z := fun _ => mul_nonneg (by positivity) (nsq_nonneg _)
  have hX32 : ∀ ν z, ‖X ν z‖ ≤ 1 / 32 := fun ν z => (X_le_one S H.hX hα0 ν z).trans hα32
  -- the pointwise bound
  have hpt : ∀ x ν, h x ^ 2 * (nsq fun k => Dbw 1 (cfgX X) ν (u k) x) ≤
      c ^ 2 * (32 * A (x - unit NF ν) ν + 32 * (S.L : ℝ) ^ 2 * B x) := by
    intro x ν
    by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
    · have hφ := phi_ge_blk S hδ hy hx (y' := y')
      have hh2 : h x ^ 2 ≤ Hh ^ 2 := by
        have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      -- the transport of the backward difference
      have hbw : (nsq fun k => Dbw 1 (cfgX X) ν (u k) x) ≤ 4 * nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν) := by
        unfold nsq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        show hs2 (Dbw 1 (cfgX X) ν (u k) x) ≤ 4 * hs2 (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))
        rw [Dbw_eq_Dfw, ← hs_sq, ← hs_sq]
        have h1 : hs (-Ad (cfgX X ν (x - unit NF ν))⁻¹ (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))) ≤
            2 * hs (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) := by
          rw [show -Ad (cfgX X ν (x - unit NF ν))⁻¹ (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) =
            (-1 : ℂ) • Ad (cfgX X ν (x - unit NF ν))⁻¹ (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) by simp,
            RegularAverages.hs_smul, norm_neg, norm_one, one_mul]
          exact hs_Ad_inv_le (hX32 ν (x - unit NF ν)) _
        have h0 := hs_nonneg (-Ad (cfgX X ν (x - unit NF ν))⁻¹ (Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)))
        nlinarith [pow_le_pow_left₀ h0 h1 2]
      -- the forward difference at `x - e_ν` by the weighted quantities
      have hle := H.eF_Dfw_le ν (x - unit NF ν)
      rw [sub_add_cancel] at hle
      have hsm : √(nsq fun k => ((Real.exp (ph (x - unit NF ν)) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) =
          Real.exp (ph (x - unit NF ν)) * √(nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) := by
        have hsq : (nsq fun k => ((Real.exp (ph (x - unit NF ν)) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) =
            Real.exp (ph (x - unit NF ν)) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν) := by
          unfold nsq; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
      rw [hsm] at hle
      set q := S.L * ((S.L : ℝ) ^ jj x)⁻¹
      have hqB : q * √(nsq fun k => v k x) = S.L * √(B x) := by
        simp only [q, B]
        rw [Real.sqrt_mul (by positivity), show ((S.L : ℝ) ^ (2 * jj x))⁻¹ = (((S.L : ℝ) ^ jj x)⁻¹) ^ 2 by
          rw [inv_pow, ← pow_mul, mul_comm], Real.sqrt_sq (by positivity)]
        ring
      rw [hqB] at hle
      -- `e^{-φ(x-e_ν)} ≤ 2e^{2δ₁}e^{-δ₁d(y, y')}`
      have hph1 : |ph (x - unit NF ν) - ph (x - unit NF ν + unit NF ν)| ≤
          δ₁ * (S.L * ((S.L : ℝ) ^ jj (x - unit NF ν + unit NF ν))⁻¹) := phi_bond_inc S hδ y' (x - unit NF ν) ν
      rw [sub_add_cancel] at hph1
      have hqL : δ₁ * (S.L * ((S.L : ℝ) ^ jj x)⁻¹) ≤ 1 / 128 := by
        have hi : ((S.L : ℝ) ^ jj x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        have := H.hδ
        calc δ₁ * (S.L * ((S.L : ℝ) ^ jj x)⁻¹) ≤ (1 / (128 * S.L)) * (S.L * 1) := by gcongr
          _ = 1 / 128 := by field_simp
      have he1 : Real.exp (-ph (x - unit NF ν)) ≤ 2 * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) := by
        have h1 : -ph (x - unit NF ν) ≤ 1 / 128 + (2 * δ₁ + -(δ₁ * S.dF y y')) := by
          have := (abs_le.1 hph1).1
          have h2 : ph x ≥ δ₁ * S.dF y y' - 2 * δ₁ := hφ
          linarith
        calc Real.exp (-ph (x - unit NF ν)) ≤ Real.exp (1 / 128 + (2 * δ₁ + -(δ₁ * S.dF y y'))) :=
              Real.exp_le_exp.2 h1
          _ = Real.exp (1 / 128) * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) := by
              rw [Real.exp_add, Real.exp_add]
          _ ≤ 2 * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) := by
              gcongr
              have h3 := Real.abs_exp_sub_one_le (x := (1 / 128 : ℝ)) (by norm_num)
              have h4 := (abs_le.1 h3).2
              norm_num at h4 ⊢
              linarith
      set E' := Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))
      have hE'0 : 0 ≤ E' := by positivity
      have hAeq : A (x - unit NF ν) ν = nsq fun k => v k x - v k (x - unit NF ν) := by
        simp only [A, sub_add_cancel]
      set a1 := √(nsq fun k => v k x - v k (x - unit NF ν))
      set b1 := √(B x)
      have ha1 : 0 ≤ a1 := Real.sqrt_nonneg _
      have hb1 : 0 ≤ b1 := Real.sqrt_nonneg _
      have hD : √(nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) ≤
          Real.exp (-ph (x - unit NF ν)) * (a1 + S.L * b1) := by
        have hE : Real.exp (-ph (x - unit NF ν)) * Real.exp (ph (x - unit NF ν)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc √(nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))
            = Real.exp (-ph (x - unit NF ν)) * (Real.exp (ph (x - unit NF ν)) *
              √(nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))) := by rw [← mul_assoc, hE, one_mul]
          _ ≤ Real.exp (-ph (x - unit NF ν)) * (a1 + S.L * b1) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      have hD2 : (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) ≤ (2 * E') ^ 2 * (2 * (a1 ^ 2 + (S.L : ℝ) ^ 2 * b1 ^ 2)) := by
        have h0 := Real.sqrt_nonneg (nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))
        have hsq := Real.sq_sqrt (nsq_nonneg fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν))
        have h5 : √(nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) ≤ 2 * E' * (a1 + S.L * b1) :=
          hD.trans (mul_le_mul_of_nonneg_right he1 (by positivity))
        have h6 := pow_le_pow_left₀ h0 h5 2
        rw [hsq] at h6
        refine h6.trans ?_
        nlinarith [sq_nonneg (a1 - S.L * b1), sq_nonneg (2 * E')]
      have ha2 : a1 ^ 2 = A (x - unit NF ν) ν := by rw [hAeq]; exact Real.sq_sqrt (nsq_nonneg _)
      have hb2 : b1 ^ 2 = B x := Real.sq_sqrt (hB0 x)
      have hn0 := nsq_nonneg fun k => Dbw 1 (cfgX X) ν (u k) x
      calc h x ^ 2 * (nsq fun k => Dbw 1 (cfgX X) ν (u k) x)
          ≤ Hh ^ 2 * (4 * nsq fun k => Dfw 1 (cfgX X) ν (u k) (x - unit NF ν)) := by
            gcongr
      _ ≤ Hh ^ 2 * (4 * ((2 * E') ^ 2 * (2 * (a1 ^ 2 + (S.L : ℝ) ^ 2 * b1 ^ 2)))) := by gcongr
      _ = c ^ 2 * (32 * A (x - unit NF ν) ν + 32 * (S.L : ℝ) ^ 2 * B x) := by
            rw [ha2, hb2]; simp only [c, E']; ring
    · rw [hhs x hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      have := hA0 (x - unit NF ν) ν; have := hB0 x; positivity
  -- the sums
  have hshiftA : ∀ ν : Fin 4, ∑ x, A (x - unit NF ν) ν = ∑ x, A x ν := fun ν => by
    simp only [sub_eq_add_neg]
    exact sum_shift_site S (fun z => A z ν) (-unit NF ν)
  have hsum : ∑ x, h x ^ 2 * ∑ ν : Fin 4, (nsq fun k => Dbw 1 (cfgX X) ν (u k) x) ≤
      c ^ 2 * (32 * dN S v + 128 * ((S.L : ℝ) ^ 2 * wN S v)) := by
    calc ∑ x, h x ^ 2 * ∑ ν : Fin 4, (nsq fun k => Dbw 1 (cfgX X) ν (u k) x)
        = ∑ x, ∑ ν : Fin 4, h x ^ 2 * (nsq fun k => Dbw 1 (cfgX X) ν (u k) x) := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      _ ≤ ∑ x, ∑ ν : Fin 4, c ^ 2 * (32 * A (x - unit NF ν) ν + 32 * (S.L : ℝ) ^ 2 * B x) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ν _ => hpt x ν
      _ = c ^ 2 * (32 * ∑ x, ∑ ν : Fin 4, A (x - unit NF ν) ν + 128 * ((S.L : ℝ) ^ 2 * ∑ x, B x)) := by
          have hsA : ∑ x, ∑ ν : Fin 4, c ^ 2 * (32 * A (x - unit NF ν) ν) =
              c ^ 2 * (32 * ∑ x, ∑ ν : Fin 4, A (x - unit NF ν) ν) := by
            simp only [Finset.mul_sum]
          have hsB : ∑ x, ∑ ν : Fin 4, c ^ 2 * (32 * (S.L : ℝ) ^ 2 * B x) =
              c ^ 2 * (128 * ((S.L : ℝ) ^ 2 * ∑ x, B x)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            push_cast; ring
          simp only [mul_add, Finset.sum_add_distrib]
          rw [hsA, hsB]
      _ = c ^ 2 * (32 * dN S v + 128 * ((S.L : ℝ) ^ 2 * wN S v)) := by
          have hdA : ∑ ν : Fin 4, ∑ x, A x ν = dN S v := by simp only [A, dN]; rw [Finset.sum_comm]
          rw [Finset.sum_comm (f := fun x ν => A (x - unit NF ν) ν)]
          simp only [hshiftA]
          rw [hdA]; rfl
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have key : √(32 * dN S v + 128 * ((S.L : ℝ) ^ 2 * wN S v)) ≤ 12 * S.L * (√(dN S v) + √(wN S v)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hd0
    have e2 := Real.sq_sqrt hw0
    have hL2 : (9 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_nonneg hsd hsw, mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 - 9),
      mul_nonneg (mul_nonneg hsd hsw) (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)]
  calc c * √(32 * dN S v + 128 * ((S.L : ℝ) ^ 2 * wN S v)) ≤ c * (12 * S.L * (√(dN S v) + √(wN S v))) :=
        mul_le_mul_of_nonneg_left key hc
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

/-- The weighted norms of `u` for sources in `Δ(y')`: `‖e^φu‖_w + ‖∂(e^φu)‖₂ ≤ C_*e^{2δ₁}(a_{j'}‖f‖₂ + ‖g‖₂)`. -/
theorem wnorm_blk (hfs' : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → f k x = 0)
    (hgs' : ∀ k μ x, x ∉ Blk S.toDomSeq (jj y') y' → g k μ x = 0) :
    √(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u)) ≤
      Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
        √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by
  have hδ := H.hδ0.le
  have hCs := H.hCs
  have h1 := H.H1 _ H.phi_lip'
  have hf := fN_le_l2 S hδ H.hy' hfs'
  have hg := gN_le_l2 S hδ H.hy' hgs'
  rw [add_comm]
  refine h1.trans ?_
  calc Cs * (√(fN S (phiY S δ₁ y') f) + √(gN S (phiY S δ₁ y') g))
      ≤ Cs * ((S.L : ℝ) ^ jj y' * Real.exp (2 * δ₁) * √(∑ x, nsq fun k => f k x) +
          Real.exp (2 * δ₁) * √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by gcongr
    _ = _ := by ring

end SFBHyp

section BwTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators CompressedInverse

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged first group `‖h∇^*G'λ‖₂`, `‖h∇^*G'∇^*λ'‖₂`, on the torus**, the
differences at the spacing `a₀`. -/
theorem Gp_l2_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0)
      {lam' : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls' : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam' μ x = 0),
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam) x)) ≤
        SequenceAverages.a0 S * (12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤
        12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls lam'
    hls' => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have Hb2 := H.sfbHyp hy' (f := 0) (g := lam') (F := 0) (G := √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) le_rfl
    (Real.sqrt_nonneg _) (fun x _ => rfl) (fun μ x hx => hls' μ x (hsuppΔ x hx))
    (fun x => by simp [hs, hs2, ntr])
    (fun μ x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (lam' μ x) ≤ ∑ μ' : Fin 4, hs2 (lam' μ' x) :=
            Finset.single_le_sum (f := fun μ' => hs2 (lam' μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ)
        _ ≤ ∑ x', ∑ μ' : Fin 4, hs2 (lam' μ' x') :=
            Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, hs2 (lam' μ' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have b1 := Hb1.l2_grad_bw hy hHh hhs hhb
  have m1 := Hb1.wnorm_blk (fun k x hx => hls x hx) (fun k μ x _ => rfl)
  have b2 := Hb2.l2_grad_bw hy hHh hhs hhb
  have m2 := Hb2.wnorm_blk (fun k x _ => rfl) (fun k μ x hx => hls' μ x hx)
  simp only [nsq_one, Pi.zero_apply, map_zero, add_zero, zero_add] at b1 b2 m1 m2
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, add_zero, zero_add] at m1 m2
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam')
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have e2 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u1 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  have e4 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x =
      piProj hG (Dbw 1 (cfgX X) ν u2 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have hK1 : 0 ≤ 12 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) := by
    have : (0 : ℝ) ≤ S.L := by positivity
    positivity
  refine ⟨?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S)
      (b := fun x => h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw 1 (cfgX X) ν u1 x)) ha0.le (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left m1 hK1)) ha0.le)
    simp only [e2, hsmul2, hn1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    have := hproj2 (Dbw 1 (cfgX X) ν u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (Dbw 1 (cfgX X) ν u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (Dbw 1 (cfgX X) ν u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (Dbw 1 (cfgX X) ν u1 x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) (b2.trans (mul_le_mul_of_nonneg_left m2 hK1))
    simp only [e4]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

end BwTorus


section BwG

open SequenceOperators CompressedInverse

set_option maxHeartbeats 1600000 in
/-- **The interchanged first group for `G`**: `‖h∇^*G(J + D^*K)‖₂ ≤ a₀²·12Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` with
`M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)`, the differences at the spacing `1`. -/
theorem Gs_l2_bw_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    (hKs : ∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (Gs S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X K) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  set MJ := √(∑ x, nsq fun k => J k x)
  set MK := √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hJb : ∀ x, nsq (fun k => J k x) ≤ MJ ^ 2 := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ MK ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hprop : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (TU S hG X (Wf S (cfgX X)) (QOpc S X) v) =
      piF1 hG Set.univ (J + DsU S X K) →
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (v k) x) ≤
        12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
          (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp hy' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun k x hx => hJs k x (hsuppΔ x hx))
      (fun μ k x hx => hKs μ k x (hsuppΔ x hx)) hJb hKb hv hT
    have b := Hb.l2_grad_bw hy hHh hhs hhb
    have m := Hb.wnorm_blk (fun k x hx => by simp only [hJs k x hx]; exact V.proj_zero')
      (fun k μ x hx => by simp only [hKs μ k x hx]; exact V.proj_zero')
    have hJ' : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ MJ := Real.sqrt_le_sqrt (sum_nsq_proj_le S hG J)
    have hK' : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x)) ≤ MK :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun k _ => by
          rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2)
    have hmono : CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' *
          √(∑ x, nsq fun k => piProj hG (J k x)) + √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x))) ≤
        CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK) := by
      have : (S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => piProj hG (J k x)) ≤ (S.L : ℝ) ^ jj y' * MJ :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
      have hp : 0 ≤ CsV S N δ0 α₁ c * Real.exp (2 * δ₁) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    have hK1 : 0 ≤ 12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) := by
      have : (0 : ℝ) ≤ S.L := by positivity
      positivity
    exact b.trans (mul_le_mul_of_nonneg_left (m.trans hmono) hK1)
  have key := Gs_decay S hG X _ ha hGs J K _ ⟨hU, hprop⟩
  simp only [Pi.smul_apply] at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) ν x, Dbw 1 (cfgX X) ν (a • f) x = a • Dbw 1 (cfgX X) ν f x :=
    fun a f ν x => by simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [hD] at key
  have hns : ∀ (w : Fin 4 → Mat), (nsq fun k => ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • w k) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq w := fun w => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularAverages.hs2_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  simp only [hns] at key
  have hpos : 0 < (SequenceAverages.a0 S ^ 2)⁻¹ := by positivity
  have hsc : ∀ (b : Site NF → ℝ), (∀ x, 0 ≤ b x) →
      √(∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) = (SequenceAverages.a0 S ^ 2)⁻¹ *
        √(∑ x, h x ^ 2 * b x) := fun b hb => by
    rw [show (∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * ∑ x, h x ^ 2 * b x by rw [Finset.mul_sum]; congr 1; funext x; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have k2' : √(∑ x, h x ^ 2 * ∑ ν : Fin 4, (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq fun k =>
      Dbw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X K) k) x)) = (SequenceAverages.a0 S ^ 2)⁻¹ * √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k =>
      Dbw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X K) k) x) := by
    rw [← hsc _ (fun _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
  rw [k2', inv_mul_le_iff₀ (by positivity)] at key
  exact key

end BwG


section BwGT

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators CompressedInverse

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged first group `‖h∇^*G(J + D^*K)‖₂` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_torus`, for `J`, `K` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem Gs_l2_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat},
        (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dbw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X K) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (12 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_ _} hJs hKs {_ _} hHh hhs hhb => Gs_l2_bw_of S V hU ha hGs hy hy' hJs hKs hHh hhs hhb

end BwGT


/-- **The reference block of a shifted source** (`F502`): the sites `z` with `z + e_ν` in the block of `y'` lie in
`Δ̃(y'')` for a point `y''` of `𝐁` with `d(y'', y') ≤ L + 2` and `j(y'') ≤ j(y') + 1` (`y'' = y'` if `j(y') ≥ 1`,
and the centre of the block of `y' - e_ν` if `j(y') = 0`). -/
lemma shift_ref {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) (ν : Fin 4) :
    ∃ y'' ∈ detB S.toDomSeq, (∀ z, z + unit NF ν ∈ Blk S.toDomSeq (jj y') y' → (dinf z y'' : ℝ) < (S.L : ℝ) ^ jj y'') ∧
      S.dF y'' y' ≤ S.L + 2 ∧ jj y'' ≤ jj y' + 1 := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have hhalf : ∀ x, x ∈ Blk S.toDomSeq (jj y') y' → dinf x y' ≤ half S.L (jj y') := fun x hx =>
    Finset.sup_le fun ν _ => by
      have := cd_le_of_mem (S := S.toDomSeq) hx ν; simpa only [toDomSeq_L] using this
  have hh := two_half_add_one S.L_odd (jj y')
  by_cases hj : 1 ≤ jj y'
  · refine ⟨y', hy', fun z hz => ?_, by rw [S.dF_self]; have := S.Lpos; positivity, by omega⟩
    have h1 := hhalf _ hz
    have h2 : dinf z (z + unit NF ν) ≤ 1 := by
      have := dinf_add_unit' S z ν; rw [dinf_comm] at this; exact this
    have h3 := dinf_triangle z (z + unit NF ν) y'
    have hL3 : 3 ≤ S.L := S.three_le_L
    have h4 : S.L ≤ S.L ^ jj y' := Nat.le_self_pow (by omega) _
    have : dinf z y' < S.L ^ jj y' := by omega
    exact_mod_cast this
  · have hj0 : jj y' = 0 := by omega
    have hz0 : ∀ z, z + unit NF ν ∈ Blk S.toDomSeq (jj y') y' → z = y' - unit NF ν := fun z hz => by
      have h1 := hhalf _ hz
      rw [hj0] at h1
      have h0 : half S.L 0 = 0 := by unfold half; simp
      rw [h0] at h1
      have := eq_of_dinf_zero S (le_antisymm h1 (Nat.zero_le _))
      rw [← this]; abel
    refine ⟨bc S.toDomSeq (y' - unit NF ν), bc_mem_detB S _, fun z hz => ?_, ?_, ?_⟩
    · rw [hz0 z hz]
      exact dinf_lt_of_blk S (mem_blk_bc S _)
    · have h1 := dF_bc_le S (y' - unit NF ν)
      rw [S.dF_comm] at h1
      have h2 : S.dF (y' - unit NF ν) y' ≤ S.L := by
        have := (S.wdist_unit_le_sc hRM1 (y' - unit NF ν) ν).1
        rw [sub_add_cancel] at this
        have hi : ((S.L : ℝ) ^ jj (y' - unit NF ν))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
        rw [dF_eq]
        calc _ ≤ S.L * ((S.L : ℝ) ^ jj (y' - unit NF ν))⁻¹ := this
          _ ≤ S.L * 1 := by gcongr
          _ = S.L := mul_one _
      have h3 := S.dF_triangle (bc S.toDomSeq (y' - unit NF ν)) (y' - unit NF ν) y'
      linarith
    · rw [sc_bc]
      have := (S.sc_sub_le hRM1 (y' - unit NF ν) ν).1
      rw [sub_add_cancel] at this
      exact this


namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

set_option maxHeartbeats 3200000 in
/-- **The interchanged source `G'D_μf`, one direction**: for `f` supported in `Δ(y')` and `h` supported in `Δ(y)`,
`‖hG'D_{𝐔,μ}f‖₂ ≤ a_je^{2δ}e^{δ(L+2)}e^{-δd(y, y')}‖h‖_∞·4C_*‖f‖₂` and
`‖h∇G'D_{𝐔,μ}f‖₂ ≤ 3Le^{2δ}e^{δ(L+2)}e^{-δd(y, y')}‖h‖_∞·4C_*‖f‖₂`, by `D_μf = D^*_μf'` (`Dfw_eq_Dbw`) with `f'`
supported in `Δ̃(y'')` (`shift_ref`). -/
theorem l2_fw_one [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (μ : Fin 4)
    {f1 : Site NF → Mat} (hf1 : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → f1 x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1) x)) ≤
        (S.L : ℝ) ^ jj y * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh *
          (4 * Csc S N * √(∑ x, hs2 (f1 x))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1)) x)) ≤
        3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, hs2 (f1 x))) := by
  obtain ⟨y'', hy'', hsupp, hdist, -⟩ := shift_ref S hy' μ
  set f' : Site NF → Mat := fun z => -Ad (cfgX X μ z) (f1 (z + unit NF μ))
  set g : Fin 4 → Site NF → Mat := Pi.single μ f'
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hgs : ∀ ν x, (S.L : ℝ) ^ jj y'' ≤ (dinf x y'' : ℝ) → g ν x = 0 := fun ν x hx => by
    simp only [g]
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same, f']
      have : x + unit NF ν ∉ Blk S.toDomSeq (jj y') y' := fun hm => absurd (hsupp x hm) (not_lt.2 hx)
      rw [hf1 _ this, hAd0, neg_zero]
    · simp [Pi.single_apply, hν]
  have hDs : SequenceOperators.Ds1L a1 (cfgX X) g = Dfw 1 (cfgX X) μ f1 := by
    funext x
    rw [SequenceOperators.Ds1L_apply, Dfw_eq_Dbw]
    simp only [Ds1, g]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_apply, hν]; simp [Dbw, hAd0])
      (fun h => absurd (Finset.mem_univ μ) h)]
    simp only [Pi.single_eq_same, f', a1]
    norm_num
  set Mg := √(∑ x, ∑ ν : Fin 4, hs2 (g ν x))
  have hMg : Mg ≤ 2 * √(∑ x, hs2 (f1 x)) := by
    have e1 : ∑ x, ∑ ν : Fin 4, hs2 (g ν x) = ∑ x, hs2 (f' x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [g, Pi.single_apply, hν, hs2, ntr])
        (fun h => absurd (Finset.mem_univ μ) h)]
      simp [g]
    have e2 : ∑ x, hs2 (f' x) ≤ 2 ^ 2 * ∑ x, hs2 (f1 x) := by
      calc ∑ x, hs2 (f' x) ≤ ∑ x, 2 ^ 2 * hs2 (f1 (x + unit NF μ)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [f']
            rw [show -Ad (cfgX X μ x) (f1 (x + unit NF μ)) = (-1 : ℂ) • Ad (cfgX X μ x) (f1 (x + unit NF μ)) by simp,
              RegularAverages.hs2_smul, norm_neg, norm_one, one_pow, one_mul, ← hs_sq, ← hs_sq, ← mul_pow]
            exact pow_le_pow_left₀ (hs_nonneg _) (H.hs_Ad_fw μ x _) 2
        _ = 2 ^ 2 * ∑ x, hs2 (f1 (x + unit NF μ)) := by rw [Finset.mul_sum]
        _ = 2 ^ 2 * ∑ x, hs2 (f1 x) := by rw [sum_shift_site S (fun x => hs2 (f1 x)) (unit NF μ)]
    simp only [Mg]
    rw [e1]
    refine (Real.sqrt_le_sqrt e2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have Hb := H.sfbHyp hy'' (f := 0) (g := g) (F := 0) (G := Mg) le_rfl (Real.sqrt_nonneg _)
    (fun x _ => rfl) hgs (fun x => by simp [hs, hs2, ntr])
    (fun ν x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (g ν x) ≤ ∑ ν' : Fin 4, hs2 (g ν' x) :=
            Finset.single_le_sum (f := fun ν' => hs2 (g ν' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ ν)
        _ ≤ ∑ x', ∑ ν' : Fin 4, hs2 (g ν' x') :=
            Finset.single_le_sum (f := fun x' => ∑ ν' : Fin 4, hs2 (g ν' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have b1 := Hb.l2_values hy hHh hhs hhb
  have b2 := Hb.l2_grad hy hHh hhs hhb
  have m := Hb.wnorm_t
  simp only [nsq_one, zero_add, Pi.zero_apply] at b1 b2 m
  rw [hDs] at b1 b2
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at m
  -- the distance
  have hE : Real.exp (-(δ * S.dF y y'')) ≤ Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ht := S.dF_triangle y y'' y'
    have hδ0 := H.hδ0.le
    nlinarith [mul_le_mul_of_nonneg_left hdist hδ0, mul_le_mul_of_nonneg_left ht hδ0]
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hW0 : √(wN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1))) ≤
      4 * Csc S N * √(∑ x, hs2 (f1 x)) := by
    have hd := Real.sqrt_nonneg (dN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1)))
    rw [hDs] at m
    calc _ ≤ 2 * Csc S N * Mg := by linarith
      _ ≤ 2 * Csc S N * (2 * √(∑ x, hs2 (f1 x))) := by gcongr
      _ = _ := by ring
  have hWD : √(dN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1))) +
      √(wN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1))) ≤
      4 * Csc S N * √(∑ x, hs2 (f1 x)) := by
    rw [hDs] at m
    calc _ ≤ 2 * Csc S N * Mg := by linarith
      _ ≤ 2 * Csc S N * (2 * √(∑ x, hs2 (f1 x))) := by gcongr
      _ = _ := by ring
  have hpos1 : 0 ≤ (S.L : ℝ) ^ jj y * Real.exp (2 * δ) := by positivity
  refine ⟨b1.trans ?_, b2.trans ?_⟩ <;> gcongr

end ScalarHyp


/-- `√(Σ_iX_i) ≤ Σ_i√X_i` for four nonnegative numbers. -/
lemma sqrt_sum4_le (X : Fin 4 → ℝ) (hX : ∀ μ, 0 ≤ X μ) : √(∑ μ, X μ) ≤ ∑ μ, √(X μ) := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun μ _ => Real.sqrt_nonneg _)]
  have e : ∀ μ, X μ = √(X μ) ^ 2 := fun μ => (Real.sq_sqrt (hX μ)).symm
  calc ∑ μ, X μ = ∑ μ, √(X μ) ^ 2 := Finset.sum_congr rfl fun μ _ => e μ
    _ ≤ (∑ μ, √(X μ)) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun μ _ => Real.sqrt_nonneg _)

/-- **A crude Minkowski inequality** for the weighted `L²`-norms of a sum of four terms. -/
lemma l2_sum4_le (w : Site NF → ℝ) (hw : ∀ x, 0 ≤ w x) (a : Fin 4 → Site NF → Mat) :
    √(∑ x, w x * hs2 (∑ μ, a μ x)) ≤ 2 * ∑ μ, √(∑ x, w x * hs2 (a μ x)) := by
  have h1 : ∑ x, w x * hs2 (∑ μ, a μ x) ≤ 4 * ∑ μ, ∑ x, w x * hs2 (a μ x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ x, w x * hs2 (∑ μ, a μ x) ≤ ∑ x, w x * (4 * ∑ μ, hs2 (a μ x)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hs2_sum4_le _) (hw x)
      _ = _ := by simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring_nf
  have hX : ∀ μ, 0 ≤ ∑ x, w x * hs2 (a μ x) := fun μ => Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hs2_nonneg _)
  calc √(∑ x, w x * hs2 (∑ μ, a μ x)) ≤ √(4 * ∑ μ, ∑ x, w x * hs2 (a μ x)) := Real.sqrt_le_sqrt h1
    _ = 2 * √(∑ μ, ∑ x, w x * hs2 (a μ x)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ μ, √(∑ x, w x * hs2 (a μ x)) := by gcongr; exact sqrt_sum4_le _ hX


namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged source `G'∇f = G'Σ_μD_μf_μ`**, in the fine model: for `f` supported in `Δ(y')` and `h`
supported in `Δ(y)`, `‖hG'∇f‖₂ ≤ 8a_je^{2δ}e^{δ(L+2)}e^{-δd}‖h‖_∞·4C_*‖f‖₂` and
`‖h∇G'∇f‖₂ ≤ 8·3Le^{2δ}e^{δ(L+2)}e^{-δd}‖h‖_∞·4C_*‖f‖₂`. -/
theorem l2_fw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {f : Fin 4 → Site NF → Mat} (hf : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → f μ x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD (∑ μ, Dfw 1 (cfgX X) μ (f μ)) x)) ≤
        8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (f μ x)))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 (cfgX X) ν
          (Gp' S.toDomSeq (cfgX X) W ΩD (∑ μ, Dfw 1 (cfgX X) μ (f μ))) x)) ≤
        8 * (3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (f μ x)))) := by
  set Mf := √(∑ x, ∑ μ : Fin 4, hs2 (f μ x))
  have hMμ : ∀ μ, √(∑ x, hs2 (f μ x)) ≤ Mf := fun μ => Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun μ' => hs2 (f μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ))
  have hsplit : Gp' S.toDomSeq (cfgX X) W ΩD (∑ μ, Dfw 1 (cfgX X) μ (f μ)) =
      ∑ μ, Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ)) := map_sum _ _ _
  have hone := fun μ => H.l2_fw_one hy hy' μ (f1 := f μ) (fun x hx => hf μ x hx) hHh hhs hhb
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hL : (0 : ℝ) ≤ S.L := by positivity
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    simp only [Finset.sum_apply]
    refine (l2_sum4_le S (fun x => h x ^ 2) hw _).trans ?_
    have hB : ∀ μ, √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ)) x)) ≤
        (S.L : ℝ) ^ jj y * Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh *
          (4 * Csc S N * Mf) := fun μ =>
      (hone μ).1.trans (by gcongr; exact hMμ μ)
    calc 2 * ∑ μ, √(∑ x, h x ^ 2 * hs2 (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ)) x))
        ≤ 2 * ∑ _μ : Fin 4, (S.L : ℝ) ^ jj y * Real.exp (2 * δ) *
          (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh * (4 * Csc S N * Mf) := by
          gcongr with μ; exact hB μ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · rw [hsplit]
    have hD : ∀ ν (g : Fin 4 → Site NF → Mat) x, Dfw 1 (cfgX X) ν (∑ μ, g μ) x = ∑ μ, Dfw 1 (cfgX X) ν (g μ) x :=
      fun ν g x => by
        simp only [Dfw, Finset.sum_apply, inv_one, one_smul, Ad_sum, Finset.sum_sub_distrib]
    simp only [hD]
    set b : Fin 4 → Fin 4 → Site NF → Mat := fun μ ν x =>
      Dfw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ))) x
    have h1 : ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x) ≤
        4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := by
      calc ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x)
          ≤ ∑ x, h x ^ 2 * ∑ ν : Fin 4, (4 * ∑ μ, hs2 (b μ ν x)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ν _ => hs2_sum4_le _) (hw x)
        _ = ∑ x, 4 * ∑ μ, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            ring
        _ = 4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    have hX : ∀ μ, 0 ≤ ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := fun μ =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
    have hB : ∀ μ, √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) ≤
        3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * Mf) := fun μ => (hone μ).2.trans (by gcongr; exact hMμ μ)
    calc √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x)) ≤ √(4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) :=
          Real.sqrt_le_sqrt h1
      _ = 2 * √(∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ 2 * ∑ μ, √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) := by gcongr; exact sqrt_sum4_le _ hX
      _ ≤ 2 * ∑ _μ : Fin 4, 3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) *
          Hh) * (4 * Csc S N * Mf) := by gcongr with μ; exact hB μ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end ScalarHyp


section FwTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators CompressedInverse

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the interchanged source `‖hG'∇λ‖₂`, `‖h∇G'∇λ‖₂`, on the torus**: for `λ = (λ_μ)`
supported in `Δ(y')`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` at the spacing `a₀`, and `h` supported in `Δ(y)`. -/
theorem Gp_l2_fw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam μ x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x)) ≤
        SequenceAverages.a0 S * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) *
          (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh *
            (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤
        8 * (3 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  obtain ⟨b1, b2⟩ := H.l2_fw hy hy' hls hHh hhs hhb
  set F := ∑ μ, Dfw 1 (cfgX X) μ (lam μ)
  set u := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ F
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have eF : ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • F := by
    simp only [F, Finset.smul_sum, Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ))]
  have eG : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
      (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u := by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1; field_simp
  have e1 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
      Set.univ (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (u x) := fun x => by
    rw [eG, Pi.smul_apply, hπx]
  have e2 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x =
      piProj hG (Dfw 1 (cfgX X) ν u x) := fun ν x => by
    rw [eG, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S) (b := fun x => h x ^ 2 * hs2 (u x)) ha0.le
      (fun x _ => ?_) (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left b1 ha0.le)
    beta_reduce
    rw [e1, hsmul2, hn1]
    have := hproj2 (u x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (u x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (u x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (u x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b2
    simp only [e2]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

end FwTorus


namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

set_option maxHeartbeats 3200000 in
/-- **`‖h∇^*G'D_μf‖₂`, one direction** (`l2_grad_bw` with the shifted source of `l2_fw_one`). -/
theorem l2_fw_one_bw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (μ : Fin 4)
    {f1 : Site NF → Mat} (hf1 : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → f1 x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1)) x)) ≤
      12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
        (4 * Csc S N * √(∑ x, hs2 (f1 x))) := by
  obtain ⟨y'', hy'', hsupp, hdist, -⟩ := shift_ref S hy' μ
  set f' : Site NF → Mat := fun z => -Ad (cfgX X μ z) (f1 (z + unit NF μ))
  set g : Fin 4 → Site NF → Mat := Pi.single μ f'
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  have hgs : ∀ ν x, (S.L : ℝ) ^ jj y'' ≤ (dinf x y'' : ℝ) → g ν x = 0 := fun ν x hx => by
    simp only [g]
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same, f']
      have : x + unit NF ν ∉ Blk S.toDomSeq (jj y') y' := fun hm => absurd (hsupp x hm) (not_lt.2 hx)
      rw [hf1 _ this, hAd0, neg_zero]
    · simp [Pi.single_apply, hν]
  have hDs : SequenceOperators.Ds1L a1 (cfgX X) g = Dfw 1 (cfgX X) μ f1 := by
    funext x
    rw [SequenceOperators.Ds1L_apply, Dfw_eq_Dbw]
    simp only [Ds1, g]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_apply, hν]; simp [Dbw, hAd0])
      (fun h => absurd (Finset.mem_univ μ) h)]
    simp only [Pi.single_eq_same, f', a1]
    norm_num
  set Mg := √(∑ x, ∑ ν : Fin 4, hs2 (g ν x))
  have hMg : Mg ≤ 2 * √(∑ x, hs2 (f1 x)) := by
    have e1 : ∑ x, ∑ ν : Fin 4, hs2 (g ν x) = ∑ x, hs2 (f' x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [g, Pi.single_apply, hν, hs2, ntr])
        (fun h => absurd (Finset.mem_univ μ) h)]
      simp [g]
    have e2 : ∑ x, hs2 (f' x) ≤ 2 ^ 2 * ∑ x, hs2 (f1 x) := by
      calc ∑ x, hs2 (f' x) ≤ ∑ x, 2 ^ 2 * hs2 (f1 (x + unit NF μ)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            simp only [f']
            rw [show -Ad (cfgX X μ x) (f1 (x + unit NF μ)) = (-1 : ℂ) • Ad (cfgX X μ x) (f1 (x + unit NF μ)) by simp,
              RegularAverages.hs2_smul, norm_neg, norm_one, one_pow, one_mul, ← hs_sq, ← hs_sq, ← mul_pow]
            exact pow_le_pow_left₀ (hs_nonneg _) (H.hs_Ad_fw μ x _) 2
        _ = 2 ^ 2 * ∑ x, hs2 (f1 (x + unit NF μ)) := by rw [Finset.mul_sum]
        _ = 2 ^ 2 * ∑ x, hs2 (f1 x) := by rw [sum_shift_site S (fun x => hs2 (f1 x)) (unit NF μ)]
    simp only [Mg]
    rw [e1]
    refine (Real.sqrt_le_sqrt e2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have Hb := H.sfbHyp hy'' (f := 0) (g := g) (F := 0) (G := Mg) le_rfl (Real.sqrt_nonneg _)
    (fun x _ => rfl) hgs (fun x => by simp [hs, hs2, ntr])
    (fun ν x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (g ν x) ≤ ∑ ν' : Fin 4, hs2 (g ν' x) :=
            Finset.single_le_sum (f := fun ν' => hs2 (g ν' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ ν)
        _ ≤ ∑ x', ∑ ν' : Fin 4, hs2 (g ν' x') :=
            Finset.single_le_sum (f := fun x' => ∑ ν' : Fin 4, hs2 (g ν' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  have b := Hb.l2_grad_bw hy hHh hhs hhb
  have m := Hb.wnorm_t
  simp only [nsq_one, zero_add, Pi.zero_apply] at b m
  rw [hDs] at b
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at m
  have hE : Real.exp (-(δ * S.dF y y'')) ≤ Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ht := S.dF_triangle y y'' y'
    have hδ0 := H.hδ0.le
    nlinarith [mul_le_mul_of_nonneg_left hdist hδ0, mul_le_mul_of_nonneg_left ht hδ0]
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hWD : √(dN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1))) +
      √(wN S (eF S (phiY S δ y'') fun (_ : Fin 1) => Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ f1))) ≤
      4 * Csc S N * √(∑ x, hs2 (f1 x)) := by
    rw [hDs] at m
    calc _ ≤ 2 * Csc S N * Mg := by linarith
      _ ≤ 2 * Csc S N * (2 * √(∑ x, hs2 (f1 x))) := by gcongr
      _ = _ := by ring
  refine b.trans ?_
  gcongr

end ScalarHyp


namespace ScalarHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ : ℝ}
  (H : ScalarHyp S X α₁ W η ΩD δ)
include H

set_option maxHeartbeats 3200000 in
/-- **(vi), `‖h∇^*G'∇f‖₂`** with `∇f = Σ_μD_μf_μ`, in the fine model, for `f` supported in `Δ(y')` and `h` supported
in `Δ(y)`. -/
theorem l2_fw_bw [NeZero N] {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {f : Fin 4 → Site NF → Mat} (hf : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → f μ x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw 1 (cfgX X) ν
        (Gp' S.toDomSeq (cfgX X) W ΩD (∑ μ, Dfw 1 (cfgX X) μ (f μ))) x)) ≤
      8 * (12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
        (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (f μ x)))) := by
  set Mf := √(∑ x, ∑ μ : Fin 4, hs2 (f μ x))
  have hMμ : ∀ μ, √(∑ x, hs2 (f μ x)) ≤ Mf := fun μ => Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun μ' => hs2 (f μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ))
  have hsplit : Gp' S.toDomSeq (cfgX X) W ΩD (∑ μ, Dfw 1 (cfgX X) μ (f μ)) =
      ∑ μ, Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ)) := map_sum _ _ _
  have hone := fun μ => H.l2_fw_one_bw hy hy' μ (f1 := f μ) (fun x hx => hf μ x hx) hHh hhs hhb
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hL : (0 : ℝ) ≤ S.L := by positivity
  rw [hsplit]
  have hD : ∀ ν (g : Fin 4 → Site NF → Mat) x, Dbw 1 (cfgX X) ν (∑ μ, g μ) x = ∑ μ, Dbw 1 (cfgX X) ν (g μ) x :=
    fun ν g x => by
      simp only [Dbw, Finset.sum_apply, inv_one, one_smul, Ad_sum, Finset.sum_sub_distrib]
  simp only [hD]
  set b : Fin 4 → Fin 4 → Site NF → Mat := fun μ ν x =>
    Dbw 1 (cfgX X) ν (Gp' S.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) μ (f μ))) x
  have h1 : ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x) ≤
      4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := by
    calc ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x)
        ≤ ∑ x, h x ^ 2 * ∑ ν : Fin 4, (4 * ∑ μ, hs2 (b μ ν x)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ν _ => hs2_sum4_le _) (hw x)
      _ = 4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := by
          have e : ∀ x, h x ^ 2 * ∑ ν : Fin 4, (4 * ∑ μ, hs2 (b μ ν x)) =
              ∑ μ, 4 * (h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) := fun x => by
            simp only [Finset.mul_sum]
            exact Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring)
          rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm, Finset.mul_sum]
          simp only [Finset.mul_sum]
  have hX : ∀ μ, 0 ≤ ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x) := fun μ =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
  have hB : ∀ μ, √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) ≤
      12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
        (4 * Csc S N * Mf) := fun μ => (hone μ).trans (by gcongr; exact hMμ μ)
  calc √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (∑ μ, b μ ν x)) ≤ √(4 * ∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) :=
        Real.sqrt_le_sqrt h1
    _ = 2 * √(∑ μ, ∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ μ, √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (b μ ν x)) := by gcongr; exact sqrt_sum4_le _ hX
    _ ≤ 2 * ∑ _μ : Fin 4, 12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) *
        Hh) * (4 * Csc S N * Mf) := by gcongr with μ; exact hB μ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end ScalarHyp

section FwBwTorus

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators CompressedInverse

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(vi), the interchanged form `‖h∇^*G'∇λ‖₂` on the torus**: for `λ = (λ_μ)` supported in
`Δ(y')`, `∇λ = Σ_μD_{𝐔,μ}λ_μ` and `∇^*u = (D^*_{𝐔,ν}u)_ν` at the spacing `a₀`, and `h` supported in `Δ(y)`. -/
theorem Gp_l2_fw_bw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam μ x = 0),
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x)) ≤
        8 * (12 * S.L * (Real.exp (2 * δ) * (Real.exp (δ * (S.L + 2)) * Real.exp (-(δ * S.dF y y'))) * Hh) *
          (4 * Csc S N * √(∑ x, ∑ μ : Fin 4, hs2 (lam μ x)))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have b2 := H.l2_fw_bw hy hy' hls hHh hhs hhb
  set F := ∑ μ, Dfw 1 (cfgX X) μ (lam μ)
  set u := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ F
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have eF : ∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ) = (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • F := by
    simp only [F, Finset.smul_sum, Dfw_scale (((SequenceAverages.a0 S : ℝ) : ℂ))]
  have eG : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
      (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ)) =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u := by
    rw [eF, hGp]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
    congr 1; field_simp
  have e2 : ∀ ν x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (∑ μ, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) μ (lam μ))) x =
      piProj hG (Dbw 1 (cfgX X) ν u x) := fun ν x => by
    rw [eG, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b2
  simp only [e2]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

end FwBwTorus


section FwG

open SequenceOperators CompressedInverse

/-- The source `D_νK₁ = D^*_ν K₁'` of one direction, as a family `K` of `DsU`: `K₁'(z) = -Ad_{𝐔(z,z+e_ν)}K₁(z + e_ν)`
in the direction `ν`, `0` in the others. -/
def srcFw (X : Fin 4 → Site NF → Mat) (ν : Fin 4) (K1 : Fin 4 → Site NF → Mat) : Fin 4 → Fin 4 → Site NF → Mat :=
  Pi.single (M := fun _ : Fin 4 => Fin 4 → Site NF → Mat) ν (fun k x => -Ad (cfgX X ν x) (K1 k (x + unit NF ν)))

lemma DsU_srcFw (X : Fin 4 → Site NF → Mat) (ν : Fin 4) (K1 : Fin 4 → Site NF → Mat) :
    DsU S X (srcFw S X ν K1) = fun k x => Dfw 1 (cfgX X) ν (K1 k) x := by
  funext k x
  simp only [DsU, srcFw]
  rw [Finset.sum_eq_single ν]
  · simp only [Pi.single_eq_same]
    exact (congrFun (Dfw_eq_Dbw S (cfgX X) ν (K1 k)) x).symm
  · intro ν' _ hne
    simp only [Pi.single_eq_of_ne hne, Pi.zero_apply]
    simp [Dbw, Ad]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- `l2_sum4_le` with a general pointwise bound `P ≤ 4Σ_νQ_ν`. -/
lemma l2_sum4_gen (w : Site NF → ℝ) (hw : ∀ x, 0 ≤ w x) (P : Site NF → ℝ) (Q : Fin 4 → Site NF → ℝ)
    (hQ : ∀ ν x, 0 ≤ Q ν x) (hP : ∀ x, P x ≤ 4 * ∑ ν, Q ν x) :
    √(∑ x, w x * P x) ≤ 2 * ∑ ν, √(∑ x, w x * Q ν x) := by
  have h1 : ∑ x, w x * P x ≤ 4 * ∑ ν, ∑ x, w x * Q ν x := by
    calc ∑ x, w x * P x ≤ ∑ x, w x * (4 * ∑ ν, Q ν x) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hP x) (hw x)
      _ = ∑ x, ∑ ν, 4 * (w x * Q ν x) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = 4 * ∑ ν, ∑ x, w x * Q ν x := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have hX : ∀ ν, 0 ≤ ∑ x, w x * Q ν x := fun ν => Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hQ ν x)
  calc √(∑ x, w x * P x) ≤ √(4 * ∑ ν, ∑ x, w x * Q ν x) := Real.sqrt_le_sqrt h1
    _ = 2 * √(∑ ν, ∑ x, w x * Q ν x) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ 2 * ∑ ν, √(∑ x, w x * Q ν x) := by gcongr; exact sqrt_sum4_le _ hX

lemma nsq_sum4_le (a : Fin 4 → Fin 4 → Mat) : (nsq fun k => ∑ ν, a ν k) ≤ 4 * ∑ ν, nsq fun k => a ν k := by
  unfold nsq
  calc ∑ k, hs2 (∑ ν, a ν k) ≤ ∑ k, 4 * ∑ ν, hs2 (a ν k) := Finset.sum_le_sum fun k _ => hs2_sum4_le _
    _ = 4 * ∑ ν, ∑ k, hs2 (a ν k) := by rw [← Finset.mul_sum, Finset.sum_comm]

set_option maxHeartbeats 3200000 in
/-- **The interchanged source `G D_νK₁` for `G`, one direction, in the fine model**: for `K₁` supported in `Δ(y')`
and `h` supported in `Δ(y)`, the values, `∇`, and `∇^*` of `v = a₀^{-2}G(D_νK₁)` (by `DsU_srcFw`, `shift_ref`, and the
bounds of `prop:sf-bounds` for sources in `Δ̃(y'')`). -/
theorem Gs_fw_one_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq) (ν : Fin 4)
    {K1 : Fin 4 → Site NF → Mat} (hKs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → K1 k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * nsq fun k => (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gs S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k x) ≤
      (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
        Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k) x) ≤
      3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ •
        Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν K1))) k) x) ≤
      12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
        (4 * CsV S N δ0 α₁ c * √(∑ x, nsq fun k => K1 k x))) := by
  obtain ⟨y'', hy'', hsupp, hdist, -⟩ := shift_ref S hy' ν
  have hCs := V.CsV_ge_one
  have hδ := V.hδ₁0
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set K' := srcFw S X ν K1 with hK'
  set MK := √(∑ x, nsq fun k => K1 k x)
  set Mg := √(∑ x, ∑ μ : Fin 4, nsq fun k => K' μ k x)
  have hKs'' : ∀ μ k x, (S.L : ℝ) ^ jj y'' ≤ (dinf x y'' : ℝ) → K' μ k x = 0 := fun μ k x hx => by
    simp only [hK', srcFw]
    rcases eq_or_ne μ ν with rfl | hne
    · simp only [Pi.single_eq_same]
      have : x + unit NF μ ∉ Blk S.toDomSeq (jj y') y' := fun hm => absurd (hsupp x hm) (not_lt.2 hx)
      rw [hKs _ _ this, hAd0, neg_zero]
    · rw [Pi.single_eq_of_ne hne]; rfl
  have hMg : Mg ≤ 2 * MK := by
    have e1 : ∑ x, ∑ μ : Fin 4, (nsq fun k => K' μ k x) =
        ∑ x, nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [hK', srcFw, Pi.single_apply, hμ, nsq, hs2, ntr])
        (fun h => absurd (Finset.mem_univ ν) h)]
      simp [hK', srcFw]
    have e2 : ∑ x, (nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν))) ≤ 2 ^ 2 * ∑ x, nsq fun k => K1 k x := by
      calc ∑ x, (nsq fun k => -Ad (cfgX X ν x) (K1 k (x + unit NF ν)))
          ≤ ∑ x, 2 ^ 2 * nsq fun k => K1 k (x + unit NF ν) := by
            refine Finset.sum_le_sum fun x _ => ?_
            unfold nsq
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [← hs_sq, ← hs_sq, SupportCont.hs_neg, ← mul_pow]
            exact pow_le_pow_left₀ (hs_nonneg _) (V.H.hs_Ad_fw ν x _) 2
        _ = 2 ^ 2 * ∑ x, nsq fun k => K1 k (x + unit NF ν) := by rw [Finset.mul_sum]
        _ = 2 ^ 2 * ∑ x, nsq fun k => K1 k x := by
            rw [sum_shift_site S (fun x => nsq fun k => K1 k x) (unit NF ν)]
    simp only [Mg, MK]
    rw [e1]
    refine (Real.sqrt_le_sqrt e2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hKb : ∀ μ x, nsq (fun k => K' μ k x) ≤ Mg ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K' μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K' μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K' μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K' μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K' μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hE : Real.exp (-(δ₁ * S.dF y y'')) ≤ Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have ht := S.dF_triangle y y'' y'
    nlinarith [mul_le_mul_of_nonneg_left hdist hδ.le, mul_le_mul_of_nonneg_left ht hδ.le]
  have hprop : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (TU S hG X (Wf S (cfgX X)) (QOpc S X) v) =
      piF1 hG Set.univ ((0 : Fin 4 → Site NF → Mat) + DsU S X K') →
      (√(∑ x, h x ^ 2 * nsq fun k => v k x) ≤
        (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
          (4 * CsV S N δ0 α₁ c * MK)) ∧
      (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (v k) x) ≤
        3 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * MK)) ∧
      (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (v k) x) ≤
        12 * S.L * (Real.exp (2 * δ₁) * (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp hy'' le_rfl (Real.sqrt_nonneg _) (fun k x _ => rfl) hKs''
      (fun x => by simp [nsq, hs2, ntr]) hKb hv hT
    have b1 := Hb.l2_values hy hHh hhs hhb
    have b2 := Hb.l2_grad hy hHh hhs hhb
    have b3 := Hb.l2_grad_bw hy hHh hhs hhb
    have m := Hb.wnorm_t
    have hz : (fun x => nsq fun k => piProj hG ((0 : Fin 4 → Site NF → Mat) k x)) = fun _ => 0 := by
      funext x; simp [V.proj_zero', nsq, hs2, ntr]
    have hg : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K' μ k x)) ≤ Mg :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => V.nsq_proj_le _)
    have hz' : (nsq fun _ : Fin 4 => (0 : Mat)) = 0 := by simp [nsq, hs2, ntr]
    simp only [Pi.zero_apply, V.proj_zero', hz', Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_add] at m
    have hW : √(dN S (eF S (phiY S δ₁ y'') v)) + √(wN S (eF S (phiY S δ₁ y'') v)) ≤ 4 * CsV S N δ0 α₁ c * MK := by
      calc _ ≤ 2 * CsV S N δ0 α₁ c * Mg := by
            have := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * CsV S N δ0 α₁ c); linarith
        _ ≤ 2 * CsV S N δ0 α₁ c * (2 * MK) := by gcongr
        _ = _ := by ring
    have hd := Real.sqrt_nonneg (dN S (eF S (phiY S δ₁ y'') v))
    have hW0 : √(wN S (eF S (phiY S δ₁ y'') v)) ≤ 4 * CsV S N δ0 α₁ c * MK := by linarith
    have hL : (0 : ℝ) ≤ S.L := by positivity
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · gcongr
    · gcongr
    · gcongr
  exact Gs_decay S hG X _ ha hGs 0 K' _ ⟨hU, hprop⟩

end FwG


section FwGsum

open SequenceOperators CompressedInverse

lemma sqrt_wsum_scale (w P : Site NF → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    √(∑ x, w x * (a ^ 2 * P x)) = a * √(∑ x, w x * P x) := by
  rw [show (∑ x, w x * (a ^ 2 * P x)) = a ^ 2 * ∑ x, w x * P x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

set_option maxHeartbeats 3200000 in
/-- **(viii) with (vi), the interchanged source `G∇K = G(Σ_νD_νK_ν)` for `G`, in the fine model**: for `K = (K_ν)`
supported in `Δ(y')` and `h` supported in `Δ(y)`, the `L²`-bounds of the values, of `∇`, and of `∇^*` of `G∇K`, with
the differences at the spacing `1`. -/
theorem Gs_fw_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {K : Fin 4 → Fin 4 → Site NF → Mat} (hKs : ∀ ν k x, x ∉ Blk S.toDomSeq (jj y') y' → K ν k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    (√(∑ x, h x ^ 2 * nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ ha (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (Gs S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * (3 * S.L * (Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) ∧
    (√(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (Gs S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
          (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (8 * (12 * S.L * (Real.exp (2 * δ₁) *
        (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) *
          (4 * CsV S N δ0 α₁ c * √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x))))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  have hδ := V.hδ₁0
  have hL : (0 : ℝ) ≤ S.L := by positivity
  set Gop := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
  set c2 : ℂ := (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2
  have hc2 : c2 ≠ 0 := pow_ne_zero 2 ha
  have hnc : ‖c2‖ = SequenceAverages.a0 S ^ 2 := by
    simp only [c2, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  set w : Fin 4 → Fin 4 → Site NF → Mat := fun ν => c2⁻¹ • Gop ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν (K ν)))
  have hsrc : (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) =
      ∑ ν, ((0 : Fin 4 → Site NF → Mat) + DsU S X (srcFw S X ν (K ν))) := by
    funext μ z
    simp only [Finset.sum_apply, zero_add, DsU_srcFw]
  have hGw : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) = c2 • ∑ ν, w ν := by
    rw [hsrc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [w, smul_smul, mul_inv_cancel₀ hc2, one_smul]
  have hpt : ∀ k x, Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k x = c2 • ∑ ν, w ν k x := fun k x => by
    rw [hGw]; simp only [Pi.smul_apply, Finset.sum_apply]
  have hDf : ∀ μ k x, Dfw 1 (cfgX X) μ (Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x =
      c2 • ∑ ν, Dfw 1 (cfgX X) μ (w ν k) x := fun μ k x => by
    have : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k = c2 • ∑ ν, w ν k := by
      rw [hGw]; funext z; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [this]
    simp only [Dfw, Pi.smul_apply, Finset.sum_apply, inv_one, one_smul, Ad_smul, Ad_sum, ← smul_sub,
      Finset.sum_sub_distrib]
  have hDb : ∀ μ k x, Dbw 1 (cfgX X) μ (Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k) x =
      c2 • ∑ ν, Dbw 1 (cfgX X) μ (w ν k) x := fun μ k x => by
    have : Gop (fun μ z => ∑ ν, Dfw 1 (cfgX X) ν (K ν μ) z) k = c2 • ∑ ν, w ν k := by
      rw [hGw]; funext z; simp only [Pi.smul_apply, Finset.sum_apply]
    rw [this]
    simp only [Dbw, Pi.smul_apply, Finset.sum_apply, inv_one, one_smul, Ad_smul, Ad_sum, ← smul_sub,
      Finset.sum_sub_distrib]
  have hns : ∀ (z : Fin 4 → Mat), (nsq fun k => c2 • z k) = (SequenceAverages.a0 S ^ 2) ^ 2 * nsq z := fun z => by
    unfold nsq; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [RegularAverages.hs2_smul, hnc]
  have hns4 : ∀ (z : Fin 4 → Fin 4 → Mat), (∑ μ : Fin 4, nsq fun k => c2 • z μ k) =
      (SequenceAverages.a0 S ^ 2) ^ 2 * ∑ μ : Fin 4, nsq fun k => z μ k := fun z => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => hns _
  set MK := √(∑ x, ∑ ν : Fin 4, nsq fun k => K ν k x)
  have hMν : ∀ ν, √(∑ x, nsq fun k => K ν k x) ≤ MK := fun ν => Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (f := fun ν' => nsq fun k => K ν' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ ν))
  have hone := fun ν => Gs_fw_one_of S V hU ha hGs hy hy' ν (K1 := K ν) (hKs ν) hHh hhs hhb
  have hw : ∀ x, 0 ≤ h x ^ 2 := fun x => sq_nonneg _
  have ha2 : 0 ≤ SequenceAverages.a0 S ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [hpt, hns]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => nsq fun k => w ν k x) (fun _ _ => nsq_nonneg _)
      (fun x => nsq_sum4_le (fun ν k => w ν k x))).trans ?_
    calc 2 * ∑ ν, √(∑ x, h x ^ 2 * nsq fun k => w ν k x)
        ≤ 2 * ∑ _ν : Fin 4, (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) *
          (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh * (4 * CsV S N δ0 α₁ c * MK) := by
          gcongr with ν; exact (hone ν).1.trans (by gcongr; exact hMν ν)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp only [hDf, hns4]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (fun x => ?_)).trans ?_
    · calc (∑ μ : Fin 4, nsq fun k => ∑ ν, Dfw 1 (cfgX X) μ (w ν k) x)
          ≤ ∑ μ : Fin 4, 4 * ∑ ν, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x :=
            Finset.sum_le_sum fun μ _ => nsq_sum4_le (fun ν k => Dfw 1 (cfgX X) μ (w ν k) x)
        _ = 4 * ∑ ν, ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    · calc 2 * ∑ ν, √(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dfw 1 (cfgX X) μ (w ν k) x)
          ≤ 2 * ∑ _ν : Fin 4, 3 * S.L * (Real.exp (2 * δ₁) *
            (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ c * MK) := by
            gcongr with ν; exact (hone ν).2.1.trans (by gcongr; exact hMν ν)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · simp only [hDb, hns4]
    rw [sqrt_wsum_scale S _ _ ha2]
    refine mul_le_mul_of_nonneg_left ?_ ha2
    refine (l2_sum4_gen S _ hw _ (fun ν x => ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (fun x => ?_)).trans ?_
    · calc (∑ μ : Fin 4, nsq fun k => ∑ ν, Dbw 1 (cfgX X) μ (w ν k) x)
          ≤ ∑ μ : Fin 4, 4 * ∑ ν, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x :=
            Finset.sum_le_sum fun μ _ => nsq_sum4_le (fun ν k => Dbw 1 (cfgX X) μ (w ν k) x)
        _ = 4 * ∑ ν, ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    · calc 2 * ∑ ν, √(∑ x, h x ^ 2 * ∑ μ : Fin 4, nsq fun k => Dbw 1 (cfgX X) μ (w ν k) x)
          ≤ 2 * ∑ _ν : Fin 4, 12 * S.L * (Real.exp (2 * δ₁) *
            (Real.exp (δ₁ * (S.L + 2)) * Real.exp (-(δ₁ * S.dF y y'))) * Hh) * (4 * CsV S N δ0 α₁ c * MK) := by
            gcongr with ν; exact (hone ν).2.2.trans (by gcongr; exact hMν ν)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FwGsum

end SFBounds
end CoreLean

end
