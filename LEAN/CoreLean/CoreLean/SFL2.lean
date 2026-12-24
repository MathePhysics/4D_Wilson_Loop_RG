/-
`prop:sf-bounds`, the bounds (vi) in `L²`, first group, on the fine lattice (`a₀ = 1`), from (H1) with the weight
`φ = δ₁d(·, y')`:

* `phi_ge_blk`: `φ ≥ δ₁d(y, y') - 2δ₁` on `Δ(y)`; `phi_le_blk`: `φ ≤ 2δ₁` on `Δ(y')`;
* `SFBHyp.l2_values`: `‖hu‖₂ ≤ a_je^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞‖e^φu‖_w` for `h` supported in `Δ(y)`;
* `fN_le_l2`, `gN_le_l2`: `‖e^φf‖_{w⁻¹} ≤ a_{j'}e^{2δ₁}‖f‖₂`, `‖e^φg‖₂ ≤ e^{2δ₁}‖g‖₂` for sources in `Δ(y')`.
-/
module

public import CoreLean.SFVectorInterchange

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- `φ = δ₁d(·, y') ≥ δ₁d(y, y') - 2δ₁` on `Δ(y)`. -/
lemma phi_ge_blk {δ₁ : ℝ} (hδ : 0 ≤ δ₁) {y y' x : Site NF} (hy : y ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (jj y) y) : δ₁ * S.dF y y' - 2 * δ₁ ≤ phiY S δ₁ y' x := by
  have h1 : S.dF y x ≤ 2 := by
    rw [S.dF_comm, ← (sc_mem_blk (S := S.toDomSeq) hy hx).2]; exact dF_bc_le S x
  have t := S.dF_triangle y x y'
  unfold phiY
  nlinarith

/-- `φ = δ₁d(·, y') ≤ 2δ₁` on `Δ(y')`. -/
lemma phi_le_blk {δ₁ : ℝ} (hδ : 0 ≤ δ₁) {y' x : Site NF} (hy' : y' ∈ detB S.toDomSeq)
    (hx : x ∈ Blk S.toDomSeq (jj y') y') : phiY S δ₁ y' x ≤ 2 * δ₁ := by
  have h1 : S.dF x y' ≤ 2 := by rw [← (sc_mem_blk (S := S.toDomSeq) hy' hx).2]; exact dF_bc_le S x
  unfold phiY
  nlinarith

/-- **`‖e^φf‖_{w⁻¹} ≤ a_{j'}e^{2δ₁}‖f‖₂`** for `f` supported in `Δ(y')`. -/
lemma fN_le_l2 {δ₁ : ℝ} (hδ : 0 ≤ δ₁) {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {f : Fin m → Site NF → Mat}
    (hfs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → f k x = 0) :
    √(fN S (phiY S δ₁ y') f) ≤ (S.L : ℝ) ^ jj y' * Real.exp (2 * δ₁) * √(∑ x, nsq fun k => f k x) := by
  have hle : fN S (phiY S δ₁ y') f ≤ ((S.L : ℝ) ^ jj y' * Real.exp (2 * δ₁)) ^ 2 * ∑ x, nsq fun k => f k x := by
    unfold fN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · have hsc := sc_of_mem_blk S hy' hx
      have hφ := phi_le_blk S hδ hy' hx
      have hn := nsq_nonneg (fun k => f k x)
      rw [hsc]
      have he : Real.exp (2 * phiY S δ₁ y' x) ≤ Real.exp (2 * δ₁) ^ 2 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      calc (S.L : ℝ) ^ (2 * jj y') * Real.exp (2 * phiY S δ₁ y' x) * nsq (fun k => f k x)
          ≤ (S.L : ℝ) ^ (2 * jj y') * Real.exp (2 * δ₁) ^ 2 * nsq (fun k => f k x) := by gcongr
        _ = _ := by ring
    · have h0 : (nsq fun k => f k x) = 0 := by simp [nsq, hfs _ x hx, hs2, ntr]
      rw [h0]; simp
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **`‖e^φg‖₂ ≤ e^{2δ₁}‖g‖₂`** for `g` supported in `Δ(y')`. -/
lemma gN_le_l2 {δ₁ : ℝ} (hδ : 0 ≤ δ₁) {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq)
    {g : Fin m → Fin 4 → Site NF → Mat} (hgs : ∀ k μ x, x ∉ Blk S.toDomSeq (jj y') y' → g k μ x = 0) :
    √(gN S (phiY S δ₁ y') g) ≤ Real.exp (2 * δ₁) * √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x) := by
  have hle : gN S (phiY S δ₁ y') g ≤ Real.exp (2 * δ₁) ^ 2 * ∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x := by
    unfold gN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · have hφ := phi_le_blk S hδ hy' hx
      have he : Real.exp (2 * phiY S δ₁ y' x) ≤ Real.exp (2 * δ₁) ^ 2 := by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
      exact mul_le_mul_of_nonneg_right he (nsq_nonneg _)
    · have h0 : (nsq fun k => g k μ x) = 0 := by simp [nsq, hgs _ μ x hx, hs2, ntr]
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

/-- **`‖hu‖₂ ≤ a_je^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞‖e^φu‖_w`** for `h` supported in `Δ(y)`. -/
theorem l2_values {y : Site NF} (hy : y ∈ detB S.toDomSeq) {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * nsq fun k => u k x) ≤
      (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
        √(wN S (eF S (phiY S δ₁ y') u)) := by
  have hδ := H.hδ0.le
  set c := (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh
  have hc : 0 ≤ c := by positivity
  have hle : ∑ x, h x ^ 2 * nsq (fun k => u k x) ≤ c ^ 2 * wN S (eF S (phiY S δ₁ y') u) := by
    unfold wN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [nsq_eF]
    by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
    · have hsc := sc_of_mem_blk S hy hx
      have hφ := phi_ge_blk S hδ hy hx (y' := y')
      have hn := nsq_nonneg (fun k => u k x)
      have hh2 : h x ^ 2 ≤ Hh ^ 2 := by
        have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [hsc]
      have hL : (0 : ℝ) < (S.L : ℝ) ^ jj y := by have := S.Lpos; positivity
      have key : 1 ≤ ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) ^ 2 *
          ((S.L : ℝ) ^ (2 * jj y))⁻¹ * Real.exp (2 * phiY S δ₁ y' x) := by
        rw [mul_pow, mul_pow, show (S.L : ℝ) ^ (2 * jj y) = ((S.L : ℝ) ^ jj y) ^ 2 by ring]
        rw [show ((S.L : ℝ) ^ jj y) ^ 2 * Real.exp (2 * δ₁) ^ 2 * Real.exp (-(δ₁ * S.dF y y')) ^ 2 *
            (((S.L : ℝ) ^ jj y) ^ 2)⁻¹ * Real.exp (2 * phiY S δ₁ y' x) =
            Real.exp (2 * δ₁) ^ 2 * Real.exp (-(δ₁ * S.dF y y')) ^ 2 * Real.exp (2 * phiY S δ₁ y' x) by
          field_simp]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        exact Real.one_le_exp (by push_cast; linarith)
      calc h x ^ 2 * nsq (fun k => u k x) ≤ Hh ^ 2 * nsq (fun k => u k x) := by gcongr
        _ = Hh ^ 2 * 1 * nsq (fun k => u k x) := by ring
        _ ≤ Hh ^ 2 * (((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) ^ 2 *
            ((S.L : ℝ) ^ (2 * jj y))⁻¹ * Real.exp (2 * phiY S δ₁ y' x)) * nsq (fun k => u k x) := by gcongr
        _ = c ^ 2 * (((S.L : ℝ) ^ (2 * jj y))⁻¹ * (Real.exp (2 * phiY S δ₁ y' x) * nsq fun k => u k x)) := by
            simp only [c]; ring
    · rw [hhs x hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (nsq_nonneg _)))
  refine (Real.sqrt_le_sqrt hle).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

end SFBHyp

/-- The increment of `φ` along a bond: `|φ(x) - φ(x + e_ν)| ≤ δ₁La_{j(x+e_ν)}^{-1}`. -/
lemma phi_bond_inc {δ₁ : ℝ} (hδ : 0 ≤ δ₁) (y' x : Site NF) (ν : Fin 4) :
    |phiY S δ₁ y' x - phiY S δ₁ y' (x + unit NF ν)| ≤ δ₁ * (S.L * ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹) := by
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := by have := Nat.one_le_pow S.mM S.L S.Lpos; nlinarith [S.one_le_R]
  have h1 := phi_lip S hδ y' x (x + unit NF ν)
  have h2 : S.dF x (x + unit NF ν) ≤ S.L * ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹ := by
    rw [dF_eq]; exact (S.wdist_unit_le_sc hRM1 x ν).2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hδ)

/-- The decomposition `e^{φ(x)}D_{𝐔,ν}w(x) = ∂_ν(e^φw)(x) + (r - 1)(e^φw)(x + e_ν) + r(Ad - 1)(e^φw)(x + e_ν)`,
`r = e^{φ(x) - φ(x+e_ν)}`. -/
lemma eF_Dfw_decomp (U : Config N NF) (ph : Site NF → ℝ) (w : Site NF → Mat) (ν : Fin 4) (x : Site NF) :
    ((Real.exp (ph x) : ℝ) : ℂ) • Dfw 1 U ν w x =
      (((Real.exp (ph (x + unit NF ν)) : ℝ) : ℂ) • w (x + unit NF ν) - ((Real.exp (ph x) : ℝ) : ℂ) • w x) +
      (((Real.exp (ph x - ph (x + unit NF ν)) - 1 : ℝ) : ℂ)) •
        (((Real.exp (ph (x + unit NF ν)) : ℝ) : ℂ) • w (x + unit NF ν)) +
      ((Real.exp (ph x - ph (x + unit NF ν)) : ℝ) : ℂ) •
        (Ad (U ν x) (((Real.exp (ph (x + unit NF ν)) : ℝ) : ℂ) • w (x + unit NF ν)) -
          ((Real.exp (ph (x + unit NF ν)) : ℝ) : ℂ) • w (x + unit NF ν)) := by
  have he : Real.exp (ph x) = Real.exp (ph x - ph (x + unit NF ν)) * Real.exp (ph (x + unit NF ν)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [Dfw, inv_one, one_smul, Ad_smul]
  rw [he]
  push_cast
  module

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

/-- **The pointwise form**: `|e^{φ(x)}D_{𝐔,ν}u(x)| ≤ |∂_ν(e^φu)(x)| + La_{j(x+e_ν)}^{-1}|(e^φu)(x + e_ν)|`. -/
theorem eF_Dfw_le [NeZero N] (ν : Fin 4) (x : Site NF) :
    √(nsq fun k => ((Real.exp (phiY S δ₁ y' x) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) x) ≤
      √(nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF ν) - eF S (phiY S δ₁ y') u k x) +
        S.L * ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹ * √(nsq fun k => eF S (phiY S δ₁ y') u k (x + unit NF ν)) := by
  have hδ := H.hδ0.le
  have hα0 := H.hα0
  have hL3 := H.L3
  have hα32 : α₁ ≤ 1 / 32 := by have := H.hα; nlinarith
  set ph := phiY S δ₁ y'
  set s := ph x - ph (x + unit NF ν)
  set q := S.L * ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ S.L := by
    have : ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    simp only [q]; nlinarith
  have hsb := phi_bond_inc S hδ y' x ν
  have hs1 : |s| ≤ 1 := by
    have h1 : δ₁ * q ≤ 1 / 128 := by
      have := H.hδ
      calc δ₁ * q ≤ (1 / (128 * S.L)) * S.L := mul_le_mul this hq hq0 (by positivity)
        _ = 1 / 128 := by field_simp
    linarith
  have hr1 : |Real.exp s - 1| ≤ 2 * (δ₁ * q) := (Real.abs_exp_sub_one_le hs1).trans (by linarith)
  have hr : Real.exp s ≤ 3 := by
    calc Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.2 (le_of_abs_le hs1)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- the coefficient
  have hcoef : 2 * (δ₁ * q) + 3 * (6 * α₁ * q) ≤ q := by
    have h1 := H.hδ
    have hδq : δ₁ * q ≤ q / (128 * S.L) := by
      calc δ₁ * q ≤ (1 / (128 * S.L)) * q := mul_le_mul_of_nonneg_right h1 hq0
        _ = q / (128 * S.L) := by ring
    have hαq : α₁ * q ≤ q / (64 * S.L ^ 2) := by
      have h2 : α₁ ≤ 1 / (64 * S.L ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; have := H.hα; linarith
      calc α₁ * q ≤ (1 / (64 * S.L ^ 2)) * q := mul_le_mul_of_nonneg_right h2 hq0
        _ = q / (64 * S.L ^ 2) := by ring
    have h3 : q / (128 * S.L) ≤ q / 128 := div_le_div_of_nonneg_left hq0 (by norm_num) (by nlinarith)
    have h4 : q / (64 * S.L ^ 2) ≤ q / 64 := div_le_div_of_nonneg_left hq0 (by norm_num) (by nlinarith)
    linarith
  -- componentwise
  set a : Fin m → Mat := fun k => eF S ph u k (x + unit NF ν) - eF S ph u k x
  set b : Fin m → Mat := fun k => (((Real.exp s - 1 : ℝ) : ℂ)) • eF S ph u k (x + unit NF ν) +
    ((Real.exp s : ℝ) : ℂ) • (Ad (cfgX X ν x) (eF S ph u k (x + unit NF ν)) - eF S ph u k (x + unit NF ν))
  have hdec : (fun k => ((Real.exp (ph x) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) x) = fun k => a k + b k := by
    funext k
    rw [eF_Dfw_decomp S (cfgX X) ph (u k) ν x]
    simp only [a, b, eF]
    abel
  have hb : √(nsq b) ≤ q * √(nsq fun k => eF S ph u k (x + unit NF ν)) := by
    have hbk : ∀ k, hs (b k) ≤ q * hs (eF S ph u k (x + unit NF ν)) := by
      intro k
      refine (hs_add_le _ _).trans ?_
      rw [RegularAverages.hs_smul, RegularAverages.hs_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have hE := hE_of_reg S H.hX hα0 hα32 x ν (eF S ph u k (x + unit NF ν))
      simp only [toDomSeq_L] at hE
      have hz := hs_nonneg (eF S ph u k (x + unit NF ν))
      have hE' : hs (Ad (cfgX X ν x) (eF S ph u k (x + unit NF ν)) - eF S ph u k (x + unit NF ν)) ≤
          6 * α₁ * q * hs (eF S ph u k (x + unit NF ν)) := by
        refine hE.trans (le_of_eq ?_); simp only [q]; ring
      calc |Real.exp s - 1| * hs (eF S ph u k (x + unit NF ν)) +
            Real.exp s * hs (Ad (cfgX X ν x) (eF S ph u k (x + unit NF ν)) - eF S ph u k (x + unit NF ν))
          ≤ (2 * (δ₁ * q)) * hs (eF S ph u k (x + unit NF ν)) +
            3 * (6 * α₁ * q * hs (eF S ph u k (x + unit NF ν))) :=
            add_le_add (mul_le_mul_of_nonneg_right hr1 hz) (mul_le_mul hr hE' (hs_nonneg _) (by norm_num))
        _ = (2 * (δ₁ * q) + 3 * (6 * α₁ * q)) * hs (eF S ph u k (x + unit NF ν)) := by ring
        _ ≤ q * hs (eF S ph u k (x + unit NF ν)) := mul_le_mul_of_nonneg_right hcoef hz
    have hsq : nsq b ≤ q ^ 2 * nsq fun k => eF S ph u k (x + unit NF ν) := by
      show ∑ k, hs2 (b k) ≤ q ^ 2 * ∑ k, hs2 (eF S ph u k (x + unit NF ν))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← hs_sq, ← hs_sq, ← mul_pow]
      exact pow_le_pow_left₀ (hs_nonneg _) (hbk k) 2
    refine (Real.sqrt_le_sqrt hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0]
  rw [hdec]
  exact (CoreLean.SFBounds.nsq_add_le a b).trans (by linarith)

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

/-- **`‖h∇u‖₂ ≤ 3Le^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞(‖∂(e^φu)‖₂ + ‖e^φu‖_w)`** for `h` supported in `Δ(y)`. -/
theorem l2_grad [NeZero N] {y : Site NF} (hy : y ∈ detB S.toDomSeq) {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (u k) x) ≤
      3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (√(dN S (eF S (phiY S δ₁ y') u)) + √(wN S (eF S (phiY S δ₁ y') u))) := by
  have hδ := H.hδ0.le
  have hL3 := H.L3
  set ph := phiY S δ₁ y'
  set c := Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh
  have hc : 0 ≤ c := by positivity
  set v := eF S ph u
  set A : Site NF → Fin 4 → ℝ := fun x ν => nsq fun k => v k (x + unit NF ν) - v k x
  set B : Site NF → ℝ := fun x => (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ (2 * jj x))⁻¹ * nsq fun k => v k x
  have hA0 : ∀ x ν, 0 ≤ A x ν := fun _ _ => nsq_nonneg _
  have hB0 : ∀ x, 0 ≤ B x := fun _ => mul_nonneg (by positivity) (nsq_nonneg _)
  -- the bound at a site and a direction
  have hpt : ∀ x ν, h x ^ 2 * (nsq fun k => Dfw 1 (cfgX X) ν (u k) x) ≤ c ^ 2 * (2 * A x ν + 2 * B (x + unit NF ν)) := by
    intro x ν
    by_cases hx : x ∈ Blk S.toDomSeq (jj y) y
    · have hφ := phi_ge_blk S hδ hy hx (y' := y')
      have hh2 : h x ^ 2 ≤ Hh ^ 2 := by
        have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have hsm : (nsq fun k => ((Real.exp (ph x) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) x) =
          Real.exp (ph x) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (u k) x := by
        unfold nsq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle := H.eF_Dfw_le ν x
      set q := S.L * ((S.L : ℝ) ^ jj (x + unit NF ν))⁻¹
      have hq0 : 0 ≤ q := by positivity
      have hq2 : q ^ 2 * nsq (fun k => v k (x + unit NF ν)) = B (x + unit NF ν) := by
        simp only [B, q]; rw [mul_pow, inv_pow, ← pow_mul, mul_comm (jj (x + unit NF ν)) 2]
      have hsq : (nsq fun k => ((Real.exp (ph x) : ℝ) : ℂ) • Dfw 1 (cfgX X) ν (u k) x) ≤
          2 * A x ν + 2 * B (x + unit NF ν) := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        rw [Real.sq_sqrt (nsq_nonneg _)] at h1
        refine h1.trans ?_
        have ha := Real.sq_sqrt (hA0 x ν)
        have hb := Real.sq_sqrt (nsq_nonneg fun k => v k (x + unit NF ν))
        have : (√(A x ν) + q * √(nsq fun k => v k (x + unit NF ν))) ^ 2 ≤
            2 * (√(A x ν)) ^ 2 + 2 * (q ^ 2 * (√(nsq fun k => v k (x + unit NF ν))) ^ 2) := by
          nlinarith [sq_nonneg (√(A x ν) - q * √(nsq fun k => v k (x + unit NF ν)))]
        rw [ha, hb, hq2] at this
        exact this
      have hexp : Real.exp (ph x) ^ 2 * (c ^ 2) ≥ Hh ^ 2 := by
        have hE : 1 ≤ Real.exp (ph x) * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y'))) := by
          rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
        have h1 : 1 ≤ (Real.exp (ph x) * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')))) ^ 2 := one_le_pow₀ hE
        have e : Real.exp (ph x) ^ 2 * c ^ 2 =
            (Real.exp (ph x) * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')))) ^ 2 * Hh ^ 2 := by
          simp only [c]; ring
        rw [e]
        nlinarith [sq_nonneg Hh]
      have hn0 := nsq_nonneg fun k => Dfw 1 (cfgX X) ν (u k) x
      rw [hsm] at hsq
      calc h x ^ 2 * (nsq fun k => Dfw 1 (cfgX X) ν (u k) x)
          ≤ Hh ^ 2 * (nsq fun k => Dfw 1 (cfgX X) ν (u k) x) := by gcongr
        _ ≤ (Real.exp (ph x) ^ 2 * c ^ 2) * (nsq fun k => Dfw 1 (cfgX X) ν (u k) x) := by gcongr
        _ = c ^ 2 * (Real.exp (ph x) ^ 2 * nsq fun k => Dfw 1 (cfgX X) ν (u k) x) := by ring
        _ ≤ c ^ 2 * (2 * A x ν + 2 * B (x + unit NF ν)) := by gcongr
    · rw [hhs x hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      have := hA0 x ν; have := hB0 (x + unit NF ν); positivity
  -- summing
  have hsum : ∑ x, h x ^ 2 * ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) x) ≤
      c ^ 2 * (2 * dN S v + 8 * ((S.L : ℝ) ^ 2 * wN S v)) := by
    have hshift : ∑ x, ∑ ν : Fin 4, B (x + unit NF ν) = 4 * ((S.L : ℝ) ^ 2 * wN S v) := by
      rw [Finset.sum_comm]
      have : ∀ ν : Fin 4, ∑ x, B (x + unit NF ν) = ∑ x, B x := fun ν => sum_shift_site S B (unit NF ν)
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [B, wN, Finset.mul_sum]
      push_cast; ring_nf
    calc ∑ x, h x ^ 2 * ∑ ν : Fin 4, (nsq fun k => Dfw 1 (cfgX X) ν (u k) x)
        = ∑ x, ∑ ν : Fin 4, h x ^ 2 * (nsq fun k => Dfw 1 (cfgX X) ν (u k) x) := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]
      _ ≤ ∑ x, ∑ ν : Fin 4, c ^ 2 * (2 * A x ν + 2 * B (x + unit NF ν)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ν _ => hpt x ν
      _ = c ^ 2 * (2 * ∑ x, ∑ ν : Fin 4, A x ν + 2 * ∑ x, ∑ ν : Fin 4, B (x + unit NF ν)) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ = c ^ 2 * (2 * dN S v + 8 * ((S.L : ℝ) ^ 2 * wN S v)) := by
          rw [hshift]; simp only [A, dN]; ring
  have hd0 : 0 ≤ dN S v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have hw0 : 0 ≤ wN S v := wN_nonneg S v
  refine (Real.sqrt_le_sqrt hsum).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have hsd := Real.sqrt_nonneg (dN S v)
  have hsw := Real.sqrt_nonneg (wN S v)
  have key : √(2 * dN S v + 8 * ((S.L : ℝ) ^ 2 * wN S v)) ≤ 3 * S.L * (√(dN S v) + √(wN S v)) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hd0
    have e2 := Real.sq_sqrt hw0
    have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    have e : (3 * S.L * (√(dN S v) + √(wN S v))) ^ 2 =
        9 * (S.L : ℝ) ^ 2 * (√(dN S v) ^ 2 + 2 * (√(dN S v) * √(wN S v)) + √(wN S v) ^ 2) := by ring
    rw [e, e1, e2]
    nlinarith [mul_nonneg hsd hsw, mul_nonneg hd0 (sub_nonneg.2 hL2), mul_nonneg hw0 (sub_nonneg.2 hL2),
      mul_nonneg (mul_nonneg hsd hsw) (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ 2)]
  calc c * √(2 * dN S v + 8 * ((S.L : ℝ) ^ 2 * wN S v)) ≤ c * (3 * S.L * (√(dN S v) + √(wN S v))) :=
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

/-- **(vi), first group**: for sources `f`, `g` supported in `Δ(y')` and `h` supported in `Δ(y)` with `|h| ≤ ‖h‖_∞`,
`‖hu‖₂ ≤ a_je^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞M₂` and `‖h∇u‖₂ ≤ 3Le^{2δ₁}e^{-δ₁d(y, y')}‖h‖_∞M₂` with
`M₂ = C_*e^{2δ₁}(a_{j'}‖f‖₂ + ‖g‖₂)`. -/
theorem l2_bounds [NeZero N] {y : Site NF} (hy : y ∈ detB S.toDomSeq)
    (hfs' : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → f k x = 0)
    (hgs' : ∀ k μ x, x ∉ Blk S.toDomSeq (jj y') y' → g k μ x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * nsq fun k => u k x) ≤
        (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
          (Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
            √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (u k) x) ≤
        3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
          (Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
            √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x))) := by
  have hδ := H.hδ0.le
  have hCs := H.hCs
  have h1 := H.H1 _ H.phi_lip'
  have hf := fN_le_l2 S hδ H.hy' hfs'
  have hg := gN_le_l2 S hδ H.hy' hgs'
  have hM : √(wN S (eF S (phiY S δ₁ y') u)) + √(dN S (eF S (phiY S δ₁ y') u)) ≤
      Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
        √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by
    refine h1.trans ?_
    have : √(fN S (phiY S δ₁ y') f) + √(gN S (phiY S δ₁ y') g) ≤
        Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by nlinarith
    calc Cs * (√(fN S (phiY S δ₁ y') f) + √(gN S (phiY S δ₁ y') g))
        ≤ Cs * (Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => f k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x))) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have hw := Real.sqrt_nonneg (wN S (eF S (phiY S δ₁ y') u))
  have hd := Real.sqrt_nonneg (dN S (eF S (phiY S δ₁ y') u))
  constructor
  · refine (H.l2_values hy hHh hhs hhb).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · refine (H.l2_grad hy hHh hhs hhb).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end SFBHyp

end SFBounds
end CoreLean

end
