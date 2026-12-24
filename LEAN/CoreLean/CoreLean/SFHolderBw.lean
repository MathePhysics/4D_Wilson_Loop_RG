/-
`thm:small-field`(v), the interchanged form `‖ζ∇^*G'λ‖_β` of `eq:propagator-holder` (the left difference `∇^*` in
the place of `∇`), in the fine model.

By `eq:sf-interchange`, `(D^*_{𝐔,ν}u)(x) = -Ad_{𝐔(x, x - e_ν)}(D_{𝐔,ν}u)(x - e_ν)`. The cut function `ζ` is
supported in `Δ̃(y)`, so the values of `D_{𝐔,ν}u` enter at the sites `x - e_ν` within `a_j + 1` of `y`, and the pairs
at distances below `a_j` with one end in `Δ̃(y)` stay in the cube of the radius `2a_j` about `y`, where `sup_Du` and
`mod_Du` hold. The transport `Ad_{𝐔(x, x - e_ν)}` contributes its Lipschitz modulus, from that of the field.

* `holder_product_in`: `eq:sf-holder-product` with the bounds of `v` required only at the sites of `Δ̃(y)` and at the
  pairs with one end there;
* `SFBHyp.lip_X`: `|X_ν(z) - X_ν(z')| ≤ α₁L²a_j^{-1}(|z - z'|₁/a_j)` on the cube (`j ≥ 2`);
* `Khb`, `SFBHyp.holder_Dbw`.
-/
module

public import CoreLean.SFHolderFw

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

section ProductIn

open Transports Blocks

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`eq:sf-holder-product` with the bounds of `v` near the support of `ζ` only**: `|v| ≤ S_v` on `Δ̃(y)` and the
modulus `Υ_v` at the pairs `z, z'` with `z ∈ Δ̃(y)` and `|z - z'|₁ < a_j`. -/
theorem holder_product_in {L : ℕ} (hL : 1 ≤ L) {j k : ℕ} (hjk : j ≤ k) {β : ℝ} (hβ0 : 0 ≤ β)
    (ζ : Site n → ℝ) (v : Site n → Mat) {y : Site n} {Zβ Zi Sv Υv : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hSv : 0 ≤ Sv) (hΥv : 0 ≤ Υv)
    (hζs : ∀ x, (L : ℝ) ^ j ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (L : ℝ) ^ j → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β)
    (hS : ∀ z, (dinf z y : ℝ) < (L : ℝ) ^ j → ‖v z‖ ≤ Sv)
    (hΥ : ∀ z z', (dinf z y : ℝ) < (L : ℝ) ^ j → (d1 z z' : ℝ) < (L : ℝ) ^ j →
      ‖v z - v z'‖ ≤ Υv * ((d1 z z' : ℝ) / (L : ℝ) ^ j) ^ β) :
    holderNorm L k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • v x) ≤
      ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hC : 0 ≤ ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by positivity
  rw [holderNorm_le_iff hC]
  intro _ x x' γ hne hd hγ
  rw [term_le_iff hne (by omega), hol_triv, Ad_one]
  have hd1 : (0 : ℝ) < d1 x x' := by exact_mod_cast d1_pos hne
  have hsplit : ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β =
      ((d1 x x' : ℝ) / (L : ℝ) ^ k) ^ β * ((L : ℝ) ^ k / (L : ℝ) ^ j) ^ β := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
  suffices h : ‖((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x‖ ≤
      ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) by
    rw [hsplit] at h; linarith
  have hr0 : 0 ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β := by positivity
  have hnorm : ∀ (r : ℝ) (Z : Mat), ‖((r : ℝ) : ℂ) • Z‖ = |r| * ‖Z‖ := fun r Z => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hnear : ∀ z, ζ z ≠ 0 → (dinf z y : ℝ) < (L : ℝ) ^ j := fun z hz => by
    by_contra h; exact hz (hζs z (not_lt.1 h))
  -- the final comparison of the constants
  have hfin : ∀ t : ℝ, t ≤ Zi * (Υv * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β) +
      Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * Sv →
      t ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := fun t ht => by
    nlinarith [mul_nonneg hr0 (mul_nonneg hZβ hSv), mul_nonneg hr0 (mul_nonneg hZi hSv),
      mul_nonneg hr0 (mul_nonneg hZβ hΥv), mul_nonneg hr0 (mul_nonneg hZi hΥv)]
  by_cases hclose : (d1 x x' : ℝ) < (L : ℝ) ^ j
  · have hζ' : |ζ x' - ζ x| ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β := by
      have := hζm x' x (by rw [d1_comm]; exact hclose.le)
      rwa [d1_comm] at this
    by_cases hx : (dinf x y : ℝ) < (L : ℝ) ^ j
    · have e : ((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x =
          ((ζ x' : ℝ) : ℂ) • (v x' - v x) + (((ζ x' - ζ x : ℝ)) : ℂ) • v x := by
        push_cast; module
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [hnorm, hnorm]
      have h1 : |ζ x'| * ‖v x' - v x‖ ≤ Zi * (Υv * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β) := by
        refine mul_le_mul (hζb x') ?_ (norm_nonneg _) hZi
        rw [norm_sub_rev]; exact hΥ x x' hx hclose
      have h2 : |ζ x' - ζ x| * ‖v x‖ ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * Sv :=
        mul_le_mul hζ' (hS x hx) (norm_nonneg _) (by positivity)
      exact hfin _ (by linarith)
    · have hζx : ζ x = 0 := hζs x (not_lt.1 hx)
      by_cases hx' : ζ x' = 0
      · rw [hζx, hx']; simp; positivity
      · have e : ((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x = (((ζ x' - ζ x : ℝ)) : ℂ) • v x' := by
          rw [hζx]; push_cast; simp
        rw [e, hnorm]
        have h2 : |ζ x' - ζ x| * ‖v x'‖ ≤ Zβ * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * Sv :=
          mul_le_mul hζ' (hS x' (hnear x' hx')) (norm_nonneg _) (by positivity)
        have : 0 ≤ Zi * (Υv * ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β) := by positivity
        exact hfin _ (by linarith)
  · push Not at hclose
    have hr1 : 1 ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β :=
      Real.one_le_rpow (by rw [le_div_iff₀ hLj, one_mul]; exact hclose) hβ0
    have hterm : ∀ z, |ζ z| * ‖v z‖ ≤ Zi * Sv := fun z => by
      by_cases hz : ζ z = 0
      · rw [hz, abs_zero, zero_mul]; positivity
      · exact mul_le_mul (hζb z) (hS z (hnear z hz)) (norm_nonneg _) hZi
    have h1 : ‖((ζ x' : ℝ) : ℂ) • v x' - ((ζ x : ℝ) : ℂ) • v x‖ ≤ 2 * (Zi * Sv) := by
      refine (norm_sub_le _ _).trans ?_
      rw [hnorm, hnorm]; linarith [hterm x, hterm x']
    have : 2 * (Zi * Sv) ≤ ((d1 x x' : ℝ) / (L : ℝ) ^ j) ^ β * ((Zβ + Zi) * (2 * Sv + Υv)) := by
      have h0 : 2 * (Zi * Sv) ≤ (Zβ + Zi) * (2 * Sv + Υv) := by
        nlinarith [mul_nonneg hZβ hSv, mul_nonneg hZi hΥv, mul_nonneg hZβ hΥv]
      nlinarith [mul_nonneg hZi hSv]
    linarith

end ProductIn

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

/-- The number of `eq:propagator-holder` for `∇^*G'`. -/
def Khb (S : SeqDom) (N : ℕ) (δ Cs CN α₁ β : ℝ) : ℝ :=
  Real.sqrt N * ((4 + 4 * S.L + 8 * α₁ * (S.L : ℝ) ^ 2) * (Cd S δ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ Cs CN) *
      (S.L : ℝ) ^ 2 * Real.exp (8 * S.L * δ) +
    2 * (Ksfb CN β * CTh S δ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ Cs CN *
      Real.exp (8 * S.L * δ)))

/-- The translation invariance of `|·|_∞` and `|·|₁`. -/
lemma dinf_sub_sub (x x' e : Site NF) : dinf (x - e) (x' - e) = dinf x x' := by
  unfold dinf; simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

lemma d1_sub_sub (x x' e : Site NF) : d1 (x - e) (x' - e) = d1 x x' := by
  unfold d1; simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

/-- The shifted pair: for `z ∈ Δ̃(y)` and `|z - z'|₁ < a_j`, the sites `z - e_ν` and `z' - e_ν` lie in the cube of
the radius `2a_j` about `y`. -/
lemma shift_cube {y z z' : Site NF} (ν : Fin 4) (hz : (dinf z y : ℝ) < (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) :
    (dinf (z - unit _ ν) y : ℝ) < 2 * (S.L : ℝ) ^ jj y ∧ (dinf (z' - unit _ ν) y : ℝ) < 2 * (S.L : ℝ) ^ jj y := by
  have hz' : dinf z y < S.L ^ jj y := by exact_mod_cast hz
  have hzz' : d1 z z' < S.L ^ jj y := by exact_mod_cast hzz
  have h1 : dinf (z - unit _ ν) z ≤ 1 := by
    have := dinf_add_unit' S (z - unit _ ν) ν
    rw [sub_add_cancel] at this; rw [dinf_comm]; exact this
  have t1 := dinf_triangle (z - unit _ ν) z y
  have t2 := dinf_triangle (z' - unit _ ν) (z - unit _ ν) y
  have h2 : dinf (z' - unit _ ν) (z - unit _ ν) ≤ d1 z z' := by
    rw [dinf_sub_sub, dinf_comm]; exact dinf_le_d1 z z'
  have hp : 1 ≤ S.L ^ jj y := Nat.one_le_pow _ _ S.Lpos
  constructor
  · have : dinf (z - unit _ ν) y < 2 * S.L ^ jj y := by omega
    exact_mod_cast this
  · have : dinf (z' - unit _ ν) y < 2 * S.L ^ jj y := by omega
    exact_mod_cast this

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

/-- **The Lipschitz bound of the field on the cube about `y`** (`j(y) ≥ 2`):
`|X_ν(z) - X_ν(z')| ≤ α₁L²a_j^{-1}(|z - z'|₁/a_j)`. -/
theorem lip_X [NeZero N] {y z z' : Site NF} (hj : 2 ≤ jj y) (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    ‖X ν z - X ν z'‖ ≤ α₁ * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ jj y)⁻¹ * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) := by
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by have := H.L3; positivity
  obtain ⟨Fb, Gb, Hs, -⟩ := H.theta_at hj
  obtain ⟨n, n', hn, hn', hQn, hQn', -, -, hl⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz' hzz
  have hFH := Hs.field
  have h := lip_box hFH.hε (g := Atil c X ν) (fun k κ hk hk' => hFH.hdA ν κ k hk hk')
    (inQr_mono (by linarith) hQn') (inQr_mono (by linarith) hQn)
  have hl' : l1 (n - n') = d1 z z' := hl
  simp only [Atil, hn, hn', ← smul_sub, norm_smul, Real.norm_eq_abs] at h
  rw [abs_of_pos (show (0 : ℝ) < (S.L : ℝ) ^ jj y from hc)] at h
  have h' : c * ‖X ν z - X ν z'‖ ≤ c⁻¹ * (α₁ * (S.L : ℝ) ^ 2) * d1 z z' := by
    refine h.trans (le_of_eq ?_); rw [hl']
  rw [show α₁ * (S.L : ℝ) ^ 2 * c⁻¹ * ((d1 z z' : ℝ) / c) = (c⁻¹ * (α₁ * (S.L : ℝ) ^ 2) * d1 z z') / c by ring,
    le_div_iff₀ hc]
  linarith

/-- **`prop:sf-bounds`(v) for `∇^*u`** (`g = 0`): `‖ζD^*_νu_k‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_{hb}a_j^{-2}
e^{-φ(y)}M₀`, for `ζ` supported in `Δ̃(y)` (`Dbw_eq_Dfw`, `holder_product_in`, `sup_Du` and `mod_Du` at the shifted
sites, and `lip_X` for the transport). -/
theorem holder_Dbw [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF}
    (k0 : Fin m) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (u k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Khb S N δ₁ Cs CN α₁ β * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G))) := by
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
  have hX32 : ∀ x, ‖X ν x‖ ≤ 1 / 32 := fun x => by
    have h1 := X_le_one S H.hX hα0 ν x
    have h2 := H.hα
    have hL2 : (9 : ℝ) * α₁ ≤ (S.L : ℝ) ^ 2 * α₁ := mul_le_mul_of_nonneg_right (by nlinarith only [hL]) hα0
    linarith only [h1, h2, hL2]
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  have hc1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  set E := Real.exp (-phiY S δ₁ y' y)
  set Sd := (Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN) * ((S.L : ℝ) ^ 2 * c⁻¹ ^ 2) *
    (Real.exp (8 * S.L * δ₁) * E) * M0 S Cs y' F G with hSd
  set UDh := (Ksfb CN β * CTh S δ₁ Cs * (1 + 6 * α₁ * S.L) + 16 * α₁ * (S.L : ℝ) ^ 4 * C2 S δ₁ Cs CN *
    Real.exp (8 * S.L * δ₁)) * c⁻¹ ^ 2 * E * M0 S Cs y' F G with hUDh
  have hSd0 : 0 ≤ Sd := by positivity
  have hUDh0 : 0 ≤ UDh := by positivity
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
    exact mul_le_mul_of_nonneg_left (H.sup_Du hg0 hzm ν) (by norm_num)
  refine (holder_product_in (by exact_mod_cast S.Lpos) hjk hβ0.le ζ (fun x => Dbw 1 (cfgX X) ν (u k0) x)
    (Sv := Real.sqrt N * (2 * Sd))
    (Υv := Real.sqrt N * (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) + 2 * S.L * (Real.sqrt N * (2 * Sd)))
    hZβ hZi (by positivity) (by positivity) hζs hζb hζm (fun z hz => ?_) (fun z z' hz hzz => ?_)).trans
      (le_of_eq ?_)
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
          _ ≤ _ := by linarith only [this]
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
        exact mul_le_mul (by gcongr) (H.sup_Du hg0 hzm ν) (Real.sqrt_nonneg _) (by positivity)
      have hQ : √(nsq fun k => Ad (cfgX X ν zm')⁻¹ (Dfw 1 (cfgX X) ν (u k) zm' - Dfw 1 (cfgX X) ν (u k) zm)) ≤
          2 * (UDh * ((d1 z z' : ℝ) / c) ^ β) := by
        refine (sqrt_nsq_map_le (T := fun Z => Ad (cfgX X ν zm')⁻¹ Z) (by norm_num : (0 : ℝ) ≤ 2)
          (fun Z => hs_Ad_inv_le (hX32 _) Z) _).trans ?_
        have h := H.mod_Du hg0 hβ0 hβ1 hj hzm' hzm (by rw [hdzm]; exact hzz) ν
        rw [hdzm] at h
        refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by norm_num)
        rw [hUDh]
      have hv : √(nsq fun k => Dbw 1 (cfgX X) ν (u k) z - Dbw 1 (cfgX X) ν (u k) z') ≤
          (8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) * ((d1 z z' : ℝ) / c) ^ β := by
        rw [hdec]
        refine (CoreLean.SFBounds.nsq_add_le _ _).trans ?_
        have := add_le_add hP hQ
        refine this.trans (le_of_eq ?_); ring
      have h1 := (hop (fun k => Dbw 1 (cfgX X) ν (u k) z - Dbw 1 (cfgX X) ν (u k) z')).trans
        (mul_le_mul_of_nonneg_left hv hN0)
      have : 0 ≤ 2 * S.L * (Real.sqrt N * (2 * Sd)) * ((d1 z z' : ℝ) / c) ^ β := by positivity
      calc ‖Dbw 1 (cfgX X) ν (u k0) z - Dbw 1 (cfgX X) ν (u k0) z'‖
          ≤ Real.sqrt N * ((8 * α₁ * (S.L : ℝ) ^ 2 * Sd + 2 * UDh) * ((d1 z z' : ℝ) / c) ^ β) := h1
        _ ≤ _ := by linarith only [this]
  · simp only [hSd, hUDh, Khb]; ring

end SFBHyp

/-- **`thm:small-field`(v), `eq:propagator-holder` with `∇^*` in the place of `∇` (`‖ζ∇^*G'λ‖_β`), on the
torus** (`SFBHyp.holder_Dbw`, `Dbw_scale`, `Dbw_comm_pi`). -/
theorem Gp_holder_Dbw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} {F : ℝ}
      (hF : 0 ≤ F) (hsupp : ∀ x', (S.L : ℝ) ^ jj y' ≤ (dinf x' y' : ℝ) → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ F)
      {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site NF → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
      (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
      (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
      (ν : Fin 4),
      Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
          Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam) x) ≤
        SequenceAverages.a0 S * Real.sqrt N * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
          (Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β * (16 * (S.L : ℝ) ^ 4 * Csc S N) * (S.L : ℝ) ^ jj y *
            Real.exp (-(7 / 8 * δ * S.dF y y')) * F))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy' lam F hF hsupp hbd β hβ0 hβ1 ζ Zβ Zi
    hZβ hZi hζs hζb hζm ν => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  have e2 : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dbw 1 (cfgX X) ν u1 x) := fun x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dbw_scale, ← Dbw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  simp only [e2]
  refine (holderNorm_smul_proj S hG _ ζ (fun x => Dbw 1 (cfgX X) ν u1 x)).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  -- the fine model
  have Hb := H.sfbHyp hy' (f := lam) (g := 0) (F := F) (G := 0) hF le_rfl hsupp (fun μ x _ => rfl) hbd
    (fun μ x => by simp [hs, hs2, ntr])
  have hgrad := Hb.holder_Dbw (fun k μ x => rfl) hβ0 hβ1 (k0 := 0) ν ζ hZβ hZi hζs hζb hζm (kk := S.k)
    ((S.toDomSeq).sc_le y)
  simp only [map_zero, add_zero] at hgrad
  refine mul_le_mul_of_nonneg_left (hgrad.trans ?_) (by positivity)
  -- the constants
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := H.hδ0
  have hss := scale_shift_exp S hδ H.hRMs y y'
  have hM0 : M0 S (Csc S N) y' F 0 = 16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β := by
    have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs (by positivity : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4) H.hα0
    have hKb : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ (Csc S N) := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
        24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      have hKb2 : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      have := H.hα0
      unfold Cd; positivity
    have := H.hα0
    unfold Khb; positivity
  have hcs : 0 ≤ Csc S N := by unfold Csc; positivity
  set E := Real.exp (-phiY S δ y' y)
  have hE : E = Real.exp (-(δ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ * S.dF y y')) * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Csc S N * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Csc S N * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  calc Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Csc S N * ((S.L : ℝ) ^ (3 * jj y') * F)))
      ≤ Khb S N δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ β *
        (16 * (S.L : ℝ) ^ 4 * Csc S N * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ * S.dF y y')) * F) :=
        mul_le_mul_of_nonneg_left key hKh
    _ = _ := by ring



open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SequenceOperators
  CompressedInverse

namespace VecHyp

variable {S} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {W : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {QOp : Module.End ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)}
  {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X W QOp α₁ η δ0 δ₁ c CN)
include V

/-- **`eq:propagator-holder` for `∇^*G`** in the fine model, componentwise: for `J` supported in `Δ̃(y')` with
`|J| ≤ F`, `‖ζD^*_{𝐔,ν}v_{k₀}‖^{(k)}_β ≤ (a_k/a_j)^β(Z_β + Z_∞)K_{hb}·16L⁴C_*a_je^{-(7/8)δ₁d(y, y')}F`. -/
theorem holder_Dbw_K {y' : Site NF} (hy' : y' ∈ detB S.toDomSeq) {J : Fin 4 → Site NF → Mat} {F : ℝ}
    (hF : 0 ≤ F) (hJs : ∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0)
    (hJb : ∀ x, nsq (fun k => J k x) ≤ F ^ 2)
    {v : Fin 4 → Site NF → Mat} (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X 0))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y : Site NF} (k0 : Fin 4) (ν : Fin 4) (ζ : Site NF → ℝ) {Zβ Zi : ℝ}
    (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β)
    {kk : ℕ} (hjk : jj y ≤ kk) :
    Transports.holderNorm S.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤
      ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
        (Khb S N δ₁ (CsV S N δ0 α₁ c) CN α₁ β * (16 * (S.L : ℝ) ^ 4 * CsV S N δ0 α₁ c * (S.L : ℝ) ^ jj y *
          Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F))) := by
  have Hb := V.sfbHyp hy' hF le_rfl hJs (fun μ k x _ => rfl) hJb (fun μ x => by simp [nsq, hs2, ntr]) hv hT
  have hgrad := Hb.holder_Dbw (fun k μ x => V.proj_zero') hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm hjk
  refine hgrad.trans ?_
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hδ := V.hδ₁0
  have hss := scale_shift_exp S hδ V.hRMs₁ y y'
  set Cs := CsV S N δ0 α₁ c
  have hcs : 0 ≤ Cs := le_trans zero_le_one V.CsV_ge_one
  have hCN := V.hCN
  have hα0 := V.H.hα0
  have hM0 : M0 S Cs y' F 0 = 16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F) := by unfold M0; ring
  have hKh : 0 ≤ Khb S N δ₁ Cs CN α₁ β := by
    obtain ⟨hC2, -, -⟩ := consts_nonneg S hδ.le hcs hCN hα0
    have hKb : 0 ≤ Ksfb CN β := by
      unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
    have hCTh : 0 ≤ CTh S δ₁ Cs := by
      unfold CTh CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    have hcg : 0 ≤ Cd S δ₁ Cs CN + 24 * α₁ * (S.L : ℝ) ^ 2 * C2 S δ₁ Cs CN := by
      have hKb2 : 0 ≤ Ksfb CN (1 / 2) := by
        unfold Ksfb; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      unfold Cd; positivity
    unfold Khb; positivity
  set E := Real.exp (-phiY S δ₁ y' y)
  have hE : E = Real.exp (-(δ₁ * S.dF y y')) := rfl
  have hr : 0 ≤ ((S.L : ℝ) ^ kk / (S.L : ℝ) ^ jj y) ^ β := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hM0]
  have key : ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * E * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F)) ≤
      16 * (S.L : ℝ) ^ 4 * Cs * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F := by
    rw [hE]
    calc ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-(δ₁ * S.dF y y')) * (16 * S.L * Cs * ((S.L : ℝ) ^ (3 * jj y') * F))
        = 16 * S.L * Cs * F * (((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * (S.L : ℝ) ^ (3 * jj y') *
          Real.exp (-(δ₁ * S.dF y y'))) := by ring
      _ ≤ 16 * S.L * Cs * F * ((S.L : ℝ) ^ 3 * (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y'))) := by
          gcongr
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_left key hKh

end VecHyp

/-- **The transfer of a Hölder bound of `∇^*v` to the concrete `G`**: if every solution `v` of the projected
equation `π₁T(𝐔)v = π₁(J + D^*_𝐔K)` satisfies `‖ζD^*_{𝐔,ν}v_{k₀}‖_β ≤ B` (differences at the spacing `1`), then
`‖ζD^*_{𝐔,ν}(G(J + D^*_𝐔K))_{k₀}‖_β ≤ a₀B` with the backward difference at the spacing `a₀`. -/
theorem Gs_holder_transfer_bw [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {T : Module.End ℂ (Fin 4 → Site NF → Mat)} (hU : IsUnit (ckern (piF1 hG Set.univ) T))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) T)
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) {L kk : ℕ} {β B : ℝ} (k0 ν : Fin 4)
    (ζ : Site NF → ℝ)
    (hB : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (T v) = piF1 hG Set.univ (J + DsU S X K) →
      Transports.holderNorm L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤ B) :
    Transports.holderNorm L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
        Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
            (J + DsU S X K) k0) x) ≤ SequenceAverages.a0 S * B := by
  have ha0 := SequenceAverages.a0_pos S
  have key := Gs_decay S hG X T ha hGs J K
    (fun v => Transports.holderNorm L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dbw 1 (cfgX X) ν (v k0) x) ≤ B) ⟨hU, hB⟩
  beta_reduce at key
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) z, Dbw 1 (cfgX X) ν (a • f) z = a • Dbw 1 (cfgX X) ν f z := fun a f z => by
    simp only [Dbw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  set Gv := Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
    (J + DsU S X K)
  have e : ∀ x, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • Dbw 1 (cfgX X) ν ((((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • Gv) k0) x :=
    fun x => by
    have e1 : Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gv k0) x =
        (((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • Dbw 1 (cfgX X) ν (Gv k0) x := by rw [Dbw_scale]; rfl
    rw [e1, Pi.smul_apply, hD, smul_smul]
    congr 1; field_simp
  simp only [e]
  refine (holderNorm_smul_c S _ ζ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  exact mul_le_mul_of_nonneg_left key ha0.le


/-- **`thm:small-field`(viii) with (v), the interchanged form `‖ζ∇^*(GJ)_{k₀}‖_β` for `G`, on the torus**: with the
hypotheses of `Gs_bounds_torus`, for `J` supported in `Δ̃(y')` with `|J| ≤ F` and `ζ` supported in `Δ̃(y)`, the
backward difference at the spacing `a₀` (`VecHyp.holder_Dbw_K`, `Gs_holder_transfer_bw`). -/
theorem Gs_holder_Dbw_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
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
        ∀ {J : Fin 4 → Site NF → Mat} {F : ℝ}, 0 ≤ F →
        (∀ k x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → J k x = 0) → (∀ x, nsq (fun k => J k x) ≤ F ^ 2) →
        ∀ {β : ℝ}, 0 < β → β < 1 → ∀ (k0 ν : Fin 4), ∀ (ζ : Site NF → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
        (∀ x, (S.L : ℝ) ^ jj y ≤ (dinf x y : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
        (∀ x x', (d1 x x' : ℝ) ≤ (S.L : ℝ) ^ jj y → |ζ x - ζ x'| ≤ Zβ * ((d1 x x' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) →
        Transports.holderNorm S.L S.k SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (Gs S hG (fun _ => True)
              (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X 0) k0) x) ≤
          SequenceAverages.a0 S * (((S.L : ℝ) ^ S.k / (S.L : ℝ) ^ jj y) ^ β * ((Zβ + Zi) *
            (Khb S N δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α₁ β * (16 * (S.L : ℝ) ^ 4 * (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) *
              (S.L : ℝ) ^ jj y * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) * F)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  intro y y' hy' J F hF hJs hJb β hβ0 hβ1 k0 ν ζ Zβ Zi hZβ hZi hζs hζb hζm
  exact Gs_holder_transfer_bw S hU ha hGs J 0 k0 ν ζ (fun v hv hT =>
    V.holder_Dbw_K hy' hF hJs hJb hv hT hβ0 hβ1 k0 ν ζ hZβ hZi hζs hζb hζm ((S.toDomSeq).sc_le y))

end SFBounds
end CoreLean

end
