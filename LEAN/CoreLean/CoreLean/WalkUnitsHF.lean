/-
`lem:walk-units`(ii) for `ζF𝒟λ` in the frame (BALABAN_CORE.tex), with the trivial transports, at the scale `j(y)`.

* `QV`: the coefficient of `e^{-δd(y, y')}M₀` in `SFBHyp.holder_val` at `kk = j(y)`;
* `holder_src`: `‖ζG'(f + D^*g)‖^{(j(y))}_β ≤ QV·e^{δ(L+2)}L³e^{-δd(y, y')}M₀(y', F, G)` for sources supported in
  `Δ(y') - v`, `|v|_∞ ≤ 1`: for `j(y') ≥ 1` they lie in `Δ̃(y')`; for `j(y') = 0` they live at `y' - v`, a site of the block
  of `y'' = y(y' - v)` with `j(y'') ≤ 1` and `d(y'', y') ≤ L + 2`;
* `holder_FD`: by `eq:unit-leibniz`, `h𝒟λ = 𝒟(hλ) - (∂_𝒟h)T_𝒟λ`, where `𝒟(hλ) = D^*_𝐔g` with `g` the form `e_κhλ`
  (backward) or `-e_κAd_{𝐔}(hλ)(· + e_κ)` (forward), and `ζF𝒟λ = (ζh)G'(D^*_𝐔g) - (ζh)G'((∂_𝒟h)T_𝒟λ)`.
-/
import CoreLean.WalkUnitsHS2

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coefficient of `e^{-δd(y, y')}M₀` in `SFBHyp.holder_val` at the scale `kk = j`. -/
def QV (T : SeqDom) (N : ℕ) (δ β Zβ Zi : ℝ) (j : ℕ) : ℝ :=
  (Zβ + Zi) * (2 * (Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ j)⁻¹) *
      Real.exp (8 * T.L * δ))) +
    (Real.sqrt N * (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * (CTh T δ (Csc T N) * ((T.L : ℝ) ^ j)⁻¹)) +
      2 * T.L * (Real.sqrt N * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ j)⁻¹) *
        Real.exp (8 * T.L * δ)))))

lemma QV_nonneg (T : SeqDom) (N : ℕ) {δ β Zβ Zi : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (j : ℕ) : 0 ≤ QV T N δ β Zβ Zi j := by
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
  have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
  unfold QV
  positivity

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **The Hölder bound of `ζG'(f + D^*g)` for sources supported in a block shifted by at most one bond.** -/
theorem holder_src {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {v : Site (SequenceAverages.N0 T)} (hv1 : ∀ z, dinf z (z + v) ≤ 1) (hv2 : T.dF (y' - v) y' ≤ T.L)
    {f : Site (SequenceAverages.N0 T) → Mat} {g : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hfs : ∀ x, x + v ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0)
    (hgs : ∀ μ x, x + v ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → g μ x = 0)
    (hfb : ∀ x, hs (f x) ≤ F) (hgb : ∀ μ x, hs (g μ x) ≤ G)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) g) x) ≤
      QV T N δ β Zβ Zi ((T.toDomSeq).sc y) *
        (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' F G)) := by
  have hL3 : (3 : ℝ) ≤ T.L := by exact_mod_cast T.three_le_L
  have hL1 : (1 : ℝ) ≤ T.L := by linarith
  have hL0 : (0 : ℝ) < T.L := by linarith
  have hδ := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQ := QV_nonneg T N (δ := δ) hβ0 hβ1 hZβ hZi ((T.toDomSeq).sc y)
  have hE1 : 1 ≤ Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hL1)
  -- the bound for sources supported in `Δ̃(y'')`
  have hval : ∀ y'', y'' ∈ detB T.toDomSeq →
      (∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0) →
      (∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → g μ x = 0) →
      Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) g) x) ≤
        QV T N δ β Zβ Zi ((T.toDomSeq).sc y) * (Real.exp (-phiY T δ y'' y) * M0 T (Csc T N) y'' F G) := by
    intro y'' hy'' hf'' hg''
    have Hb := H.sfbHyp hy'' hF hG hf'' hg'' hfb hgb
    have h := Hb.holder_val hβ0 hβ1 (k0 := 0) ζ hZβ hZi hζs hζb hζm (kk := (T.toDomSeq).sc y) le_rfl
    rw [div_self (pow_ne_zero _ hL0.ne'), Real.one_rpow, one_mul] at h
    refine h.trans (le_of_eq ?_)
    unfold QV
    ring
  have hnzf : ∀ x, f x ≠ 0 → x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun x hne => by
    by_contra hm; exact hne (hfs x hm)
  have hnzg : ∀ μ x, g μ x ≠ 0 → x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun μ x hne => by
    by_contra hm; exact hne (hgs μ x hm)
  rcases Nat.eq_zero_or_pos ((T.toDomSeq).sc y') with h0 | hpos
  · -- `j(y') = 0`: the sources live at `y' - v`
    set y'' := bc T.toDomSeq (y' - v)
    have hat : ∀ x, x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → (dinf x y'' : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y'' :=
      fun x hm => by
        have hd0 : dinf (x + v) y' = 0 := by
          have := SFBounds.dinf_le_half T hm; rw [h0] at this; simpa [half] using this
        have hxe : x = y' - v := by rw [← SFBounds.eq_of_dinf_zero T hd0, add_sub_cancel_right]
        rw [hxe]
        exact dinf_lt_of_blk T (SFBounds.mem_blk_bc T (y' - v))
    have hf'' : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0 := fun x hx => by
      by_contra hne; exact absurd (hat x (hnzf x hne)) (not_lt.2 hx)
    have hg'' : ∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → g μ x = 0 := fun μ x hx => by
      by_contra hne; exact absurd (hat x (hnzg μ x hne)) (not_lt.2 hx)
    refine (hval y'' (SFBounds.bc_mem_detB T _) hf'' hg'').trans ?_
    -- the distance and the scale of `y''`
    have hd : T.dF y y' ≤ T.dF y y'' + (T.L + 2) := by
      have e1 : T.dF y'' (y' - v) ≤ 2 := by rw [T.dF_comm]; exact SFBounds.dF_bc_le T _
      have t1 := T.dF_triangle y y'' y'
      have t2 := T.dF_triangle y'' (y' - v) y'
      linarith
    have hE : Real.exp (-phiY T δ y'' y) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-phiY T δ y' y) := by
      show Real.exp (-(δ * T.dF y y'')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have hsc : (T.toDomSeq).sc y'' ≤ 1 := by
      have e : (T.toDomSeq).sc y'' = (T.toDomSeq).sc (y' - v) := SmallFieldBlocks.sc_bc T.toDomSeq (y' - v)
      rw [e]
      have hdd : (dinf y' (y' - v) : ℝ) ≤ 2 * (T.L : ℝ) ^ ((T.toDomSeq).sc (y' - v) + 1) := by
        have h1 := hv1 (y' - v)
        rw [sub_add_cancel, dinf_comm] at h1
        have : (dinf y' (y' - v) : ℝ) ≤ 1 := by exact_mod_cast h1
        have : (1 : ℝ) ≤ (T.L : ℝ) ^ ((T.toDomSeq).sc (y' - v) + 1) := one_le_pow₀ hL1
        linarith
      have := SFBounds.near_scale' T H.hRM8 hdd
      omega
    have hM : M0 T (Csc T N) y'' F G ≤ (T.L : ℝ) ^ 3 * M0 T (Csc T N) y' F G := by
      unfold M0
      rw [h0]
      have h3 : (T.L : ℝ) ^ (3 * (T.toDomSeq).sc y'') ≤ (T.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by omega)
      have h2 : (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'') ≤ (T.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by omega)
      have h16 : (0 : ℝ) ≤ 16 * T.L * Csc T N := by positivity
      calc 16 * (T.L : ℝ) * Csc T N * ((T.L : ℝ) ^ (3 * (T.toDomSeq).sc y'') * F +
            (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'') * G)
          ≤ 16 * (T.L : ℝ) * Csc T N * ((T.L : ℝ) ^ 3 * F + (T.L : ℝ) ^ 3 * G) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h3 hF)
              (mul_le_mul_of_nonneg_right h2 hG)) h16
        _ = _ := by simp only [mul_zero, pow_zero, one_mul]; ring
    have hM0 : 0 ≤ M0 T (Csc T N) y'' F G := by unfold M0; positivity
    calc QV T N δ β Zβ Zi ((T.toDomSeq).sc y) * (Real.exp (-phiY T δ y'' y) * M0 T (Csc T N) y'' F G)
        ≤ QV T N δ β Zβ Zi ((T.toDomSeq).sc y) * ((Real.exp (δ * (T.L + 2)) * Real.exp (-phiY T δ y' y)) *
          ((T.L : ℝ) ^ 3 * M0 T (Csc T N) y' F G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE hM hM0 (by positivity)) hQ
      _ = _ := by ring
  · -- `j(y') ≥ 1`: the sources are supported in `Δ̃(y')`
    have hat : ∀ x, x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → (dinf x y' : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y' :=
      fun x hm => by
        have h1 := SFBounds.dinf_le_half T hm
        have h2 := hv1 x
        have h3 := dinf_triangle x (x + v) y'
        have hh := two_half_add_one T.L_odd ((T.toDomSeq).sc y')
        have hL3' : 3 ≤ T.L ^ (T.toDomSeq).sc y' :=
          (T.three_le_L).trans (by simpa using Nat.pow_le_pow_right T.Lpos hpos)
        have hlt : dinf x y' < T.L ^ (T.toDomSeq).sc y' := by omega
        exact_mod_cast hlt
    have hf' : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → f x = 0 := fun x hx => by
      by_contra hne; exact absurd (hat x (hnzf x hne)) (not_lt.2 hx)
    have hg' : ∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → g μ x = 0 := fun μ x hx => by
      by_contra hne; exact absurd (hat x (hnzg μ x hne)) (not_lt.2 hx)
    refine (hval y' hy' hf' hg').trans ?_
    have hP : 0 ≤ Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' F G := by
      have : 0 ≤ M0 T (Csc T N) y' F G := by unfold M0; positivity
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hQ
    calc Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' F G
        = 1 * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' F G) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hE1 hP

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(ii), `‖ζF𝒟λ‖^{(j)}_β`** in the frame, at the scale `j = j(y)`, with the trivial transports. -/
theorem holder_FD {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x') (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • FL T (cfgX X) W ΩD h (Dd b (cfgX X) κ lam) x) ≤
      QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' 0 (2 * Λ))) +
        QV T N δ β (Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) Zi ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 *
            (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' (m1 * (2 * Λ)) 0)) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have haj : 0 < aj := by positivity
  -- the function `ζh`
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h x
  have hζ1s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by
    simp only [ζ1, hζs x hx, zero_mul]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith [hζb x, hh1 x, abs_nonneg (ζ x), abs_nonneg (h x)]
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    simp only [ζ1]
    have e : ζ x * h x - ζ x' * h x' = (ζ x - ζ x') * h x + ζ x' * (h x - h x') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ζ x - ζ x'| * |h x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
    have hdβ : (Blocks.d1 x x' : ℝ) ≤ aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      le_mul_rpow_div (Nat.cast_nonneg _) haj hd hβ0 hβ1.le
    have h2 : |ζ x'| * |h x - h x'| ≤ Zi * (m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) :=
      mul_le_mul (hζb x') ((hhl x x').trans (mul_le_mul_of_nonneg_left hdβ hm10)) (abs_nonneg _) hZi
    nlinarith
  have hZ1 : 0 ≤ Zβ + Zi * m1 * aj := by positivity
  -- the sources
  set f : Site (SequenceAverages.N0 T) → Mat :=
    -(hmul (fun x => h (x + sh b κ) - h x) (Tsh b (cfgX X) κ lam)) with hfdef
  have hfs : ∀ x, x + sh b κ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0 := fun x hx => by
    have hl : lam (x + sh b κ) = 0 := hsupp _ hx
    cases b
    · have e : x + sh (n := SequenceAverages.N0 T) false κ = x - unit _ κ := by simp only [sh]; simp [sub_eq_add_neg]
      rw [e] at hl
      simp [hfdef, hmul, Tsh, hl, Ad]
    · have e : x + sh (n := SequenceAverages.N0 T) true κ = x + unit _ κ := by simp only [sh]; simp
      rw [e] at hl
      simp [hfdef, hmul, Tsh, hl, Ad]
  have hfb : ∀ x, hs (f x) ≤ m1 * (2 * Λ) := fun x => by
    have hT : hs (Tsh b (cfgX X) κ lam x) ≤ 2 * Λ := by
      cases b
      · have hinv : (cfgX X).val ⟨x, κ, false⟩ = (cfgX X κ (x - unit _ κ))⁻¹ := rfl
        simp only [Tsh, Bool.false_eq_true, if_false, hinv]
        exact (H.hs_Ad_bw κ (x - unit _ κ) _).trans (by linarith [hbd (x - unit _ κ)])
      · simp only [Tsh, if_true]
        exact (H.hs_Ad_fw κ x _).trans (by linarith [hbd (x + unit _ κ)])
    simp only [hfdef, Pi.neg_apply, hmul]
    rw [SupportCont.hs_neg]
    exact hs_real_smul_le _ m1 (hm1_sh h hm1 b κ x) _ hT
  -- the divergence form of `𝒟(hλ)`
  set gv : Site (SequenceAverages.N0 T) → Mat :=
    if b then (fun z => -Ad (cfgX X κ z) (hmul h lam (z + unit _ κ))) else hmul h lam with hgvdef
  set g : Fin 4 → Site (SequenceAverages.N0 T) → Mat :=
    Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) κ gv with hgdef
  have hDg : Dd b (cfgX X) κ (hmul h lam) = Ds1L a1 (cfgX X) g := by
    rw [hgdef, Ds1L_single]
    cases b
    · rw [Dd_false]; simp only [hgvdef, Bool.false_eq_true, if_false]
    · rw [Dd_true, Dfw_eq_Dbw T]; simp only [hgvdef, if_true]
  set vg : Site (SequenceAverages.N0 T) := if b then unit _ κ else 0 with hvgdef
  have hgs : ∀ μ x, x + vg ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → g μ x = 0 := fun μ x hx => by
    rcases eq_or_ne μ κ with rfl | hne
    · rw [hgdef, Pi.single_eq_same]
      cases b
      · simp only [hvgdef, Bool.false_eq_true, if_false, add_zero] at hx
        simp [hgvdef, hmul, hsupp x hx]
      · simp only [hvgdef, if_true] at hx
        simp [hgvdef, hmul, hsupp _ hx, Ad]
    · rw [hgdef, Pi.single_eq_of_ne hne]; rfl
  have hgb : ∀ μ x, hs (g μ x) ≤ 2 * Λ := fun μ x => by
    rcases eq_or_ne μ κ with rfl | hne
    · rw [hgdef, Pi.single_eq_same]
      have hb1 : ∀ z, hs (hmul h lam z) ≤ Λ := fun z => (hs_hmul_le h hh1 lam z).trans (hbd z)
      cases b
      · simp only [hgvdef, Bool.false_eq_true, if_false]
        linarith [hb1 x]
      · simp only [hgvdef, if_true, Pi.neg_apply]
        rw [SupportCont.hs_neg]
        exact (H.hs_Ad_fw μ x _).trans (by linarith [hb1 (x + unit _ μ)])
    · rw [hgdef, Pi.single_eq_of_ne hne]
      simp only [Pi.zero_apply, RegularAverages.hs_zero']; linarith
  -- the split
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • FL T (cfgX X) W ΩD h (Dd b (cfgX X) κ lam) x) =
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (0 + Ds1L a1 (cfgX X) g) x +
        ((ζ1 x : ℝ) : ℂ) • Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) 0) x) := by
    funext _ x
    rw [FL_apply, hmul_Dd, hDg, map_zero, add_zero, zero_add]
    have e : Ds1L a1 (cfgX X) g - hmul (fun x => h (x + sh b κ) - h x) (Tsh b (cfgX X) κ lam) =
        Ds1L a1 (cfgX X) g + f := by rw [hfdef]; abel
    rw [e, map_add]
    simp only [hmul, Pi.add_apply, ζ1]
    push_cast
    simp only [smul_add, mul_smul]
  rw [hsplit]
  refine (holderNorm_add_le' _ _).trans (add_le_add ?_ ?_)
  · -- the divergence part
    refine holder_src H hy' (v := vg) (fun z => ?_) ?_ le_rfl (by positivity) (fun x _ => rfl) hgs
      (fun x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl) hgb hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
    · cases b
      · simp only [hvgdef, Bool.false_eq_true, if_false, add_zero]; rw [dinf_self'' T z]; omega
      · simp only [hvgdef, if_true]; rw [dinf_comm]; exact SFBounds.dinf_add_unit' T z κ
    · cases b
      · simp only [hvgdef, Bool.false_eq_true, if_false, sub_zero, T.dF_self]; positivity
      · simp only [hvgdef, if_true]
        have := (SFBounds.dF_unit_le T hRM1 y' κ).2
        rw [T.dF_comm]; exact this
  · -- the part of the shifted source
    refine holder_src H hy' (v := sh b κ) (fun z => ?_) ?_ (by positivity) le_rfl hfs (fun μ x _ => rfl) hfb
      (fun μ x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl) hβ0 hβ1 ζ1 hZ1 hZi hζ1s hζ1b hζ1m
    · rw [dinf_comm]; exact dinf_sh_le b κ z
    · cases b
      · have e : y' - sh (n := SequenceAverages.N0 T) false κ = y' + unit _ κ := by simp only [sh]; simp
        rw [e, T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' κ).1
      · have e : y' - sh (n := SequenceAverages.N0 T) true κ = y' - unit _ κ := by simp only [sh]; simp
        rw [e, T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' κ).2

end Frame

end WalkLocal
end CoreLean

end
