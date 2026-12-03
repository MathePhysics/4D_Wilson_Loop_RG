/-
The values of `E'u` near `y` in the frame (BALABAN_CORE.tex, `lem:walk-units`(ii), the supremum entering
`eq:unit-conversion`).

* `QS`: the coefficient `C₂La_j^{-1}e^{8Lδ}` of `e^{-δd(y, y')}M₀` in `SFBHyp.sup_u`;
* `sup_src`: `|G'(f + D^*g)(x)| ≤ QS·e^{δ(L+2)}L³e^{-δd(y, y')}M₀(y', F, G)` at the sites `x` within `2a_{j(y)}` of `y`,
  for sources supported in `Δ(y') - v`, `|v|_∞ ≤ 1` (the two cases of `holder_src`);
* `sup_Ep`: `|(E'u)(x)|` by the nine pieces of `commE_split`.
-/
import CoreLean.WalkUnitsHE

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coefficient of `e^{-δd(y, y')}M₀` in `SFBHyp.sup_u`, at the scale `j`. -/
def QS (T : SeqDom) (N : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ j)⁻¹) * Real.exp (8 * T.L * δ)

lemma QS_nonneg (T : SeqDom) (N : ℕ) (δ : ℝ) (j : ℕ) : 0 ≤ QS T N δ j := by
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  unfold QS
  positivity

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- **The values of `G'(f + D^*g)` near `y` for sources supported in a block shifted by at most one bond.** -/
theorem sup_src {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' x : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hx : (dinf x y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y)
    {v : Site (SequenceAverages.N0 T)} (hv1 : ∀ z, dinf z (z + v) ≤ 1) (hv2 : T.dF (y' - v) y' ≤ T.L)
    {f : Site (SequenceAverages.N0 T) → Mat} {g : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hfs : ∀ x, x + v ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0)
    (hgs : ∀ μ x, x + v ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → g μ x = 0)
    (hfb : ∀ x, hs (f x) ≤ F) (hgb : ∀ μ x, hs (g μ x) ≤ G) :
    hs (Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) g) x) ≤
      QS T N δ ((T.toDomSeq).sc y) *
        (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' F G)) := by
  have hL3 : (3 : ℝ) ≤ T.L := by exact_mod_cast T.three_le_L
  have hL1 : (1 : ℝ) ≤ T.L := by linarith
  have hδ := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQ := QS_nonneg T N δ ((T.toDomSeq).sc y)
  have hE1 : 1 ≤ Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (one_le_pow₀ hL1)
  have hval : ∀ y'', y'' ∈ detB T.toDomSeq →
      (∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0) →
      (∀ μ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → g μ x = 0) →
      hs (Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) g) x) ≤
        QS T N δ ((T.toDomSeq).sc y) * (Real.exp (-phiY T δ y'' y) * M0 T (Csc T N) y'' F G) := by
    intro y'' hy'' hf'' hg''
    have Hb := H.sfbHyp hy'' hF hG hf'' hg'' hfb hgb
    have h := Hb.sup_u hx
    simp only [nsq_one] at h
    refine h.trans (le_of_eq ?_)
    unfold QS
    ring
  have hnzf : ∀ x, f x ≠ 0 → x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun x hne => by
    by_contra hm; exact hne (hfs x hm)
  have hnzg : ∀ μ x, g μ x ≠ 0 → x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun μ x hne => by
    by_contra hm; exact hne (hgs μ x hm)
  rcases Nat.eq_zero_or_pos ((T.toDomSeq).sc y') with h0 | hpos
  · set y'' := bc T.toDomSeq (y' - v)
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
    calc QS T N δ ((T.toDomSeq).sc y) * (Real.exp (-phiY T δ y'' y) * M0 T (Csc T N) y'' F G)
        ≤ QS T N δ ((T.toDomSeq).sc y) * ((Real.exp (δ * (T.L + 2)) * Real.exp (-phiY T δ y' y)) *
          ((T.L : ℝ) ^ 3 * M0 T (Csc T N) y' F G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hE hM hM0 (by positivity)) hQ
      _ = _ := by ring
  · have hat : ∀ x, x + v ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → (dinf x y' : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y' :=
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

set_option maxHeartbeats 25600000 in
/-- **The values of `E'u` near `y`** in the frame. -/
theorem sup_Ep_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (C : Set (Site (SequenceAverages.N0 T))) (hm20 : 0 ≤ m2)
    (hm2 : ∀ μ, ∀ z ∈ C, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' x : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hx : (dinf x y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hDom : ∀ x ∉ C, lam x = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (fun x => commE T.toDomSeq (cfgX X) W h x lam)) x) ≤
      QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'))⁻¹ * (m3 * Λ)) (m1 * Λ))) +
        ((∑ _μ : Fin 4, QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' 0 (2 * (m1 * Λ))))) +
        (∑ _μ : Fin 4, QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (m2 * (2 * Λ)) 0)))) := by
  have hRM1 : 1 ≤ T.R * T.L ^ T.mM := by have := Nat.one_le_pow T.mM T.L T.Lpos; nlinarith [T.one_le_R]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  set U := cfgX X
  set hC : Site (SequenceAverages.N0 T) → ℂ := fun z => ((h z : ℝ) : ℂ)
  set fN : Site (SequenceAverages.N0 T) → Mat :=
    fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W lam x - Ncon T.toDomSeq W (hmul h lam) x with hfN
  set g1 : Fin 4 → Site (SequenceAverages.N0 T) → Mat :=
    fun μ => WalkCommutators.mulF (WalkCommutators.dbw 1 μ hC) lam with hg1
  set gμ : Fin 4 → Fin 4 → Site (SequenceAverages.N0 T) → Mat := fun μ =>
    Pi.single (M := fun _ : Fin 4 => Site (SequenceAverages.N0 T) → Mat) μ
      (fun z => -Ad (U μ z) (WalkCommutators.mulF (WalkCommutators.shF (fun z' => z' - unit _ μ)
        (WalkCommutators.dfw 1 μ hC)) lam (z + unit _ μ))) with hgμ
  set fμ : Fin 4 → Site (SequenceAverages.N0 T) → Mat := fun μ =>
    fun z => -(WalkCommutators.dbw 1 μ (WalkCommutators.dbw 1 μ hC) z • (WalkCommutators.sBw U μ).T lam z) with hfμ
  have hsplit := commE_split U W h lam
  have hdb : ∀ μ z, ‖WalkCommutators.dbw 1 μ hC z‖ ≤ m1 := fun μ z => by
    simp only [WalkCommutators.dbw, WalkCommutators.dF, inv_one, one_mul, hC]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hm1 μ z).2
  have hdf : ∀ μ z, ‖WalkCommutators.shF (fun z' => z' - unit _ μ) (WalkCommutators.dfw 1 μ hC) (z + unit _ μ)‖ ≤ m1 :=
    fun μ z => by
      simp only [WalkCommutators.shF, WalkCommutators.dfw, WalkCommutators.dF, inv_one, one_mul, hC,
        add_sub_cancel_right, sub_add_cancel]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (hm1 μ z).1
  have hdd : ∀ μ z, z - unit _ μ ∈ C →
      ‖WalkCommutators.dbw 1 μ (WalkCommutators.dbw 1 μ hC) z‖ ≤ m2 := fun μ z hz => by
    simp only [WalkCommutators.dbw, WalkCommutators.dF, inv_one, one_mul, hC]
    have e : ((h (z - unit _ μ - unit _ μ) : ℝ) : ℂ) - ((h (z - unit _ μ) : ℝ) : ℂ) -
        (((h (z - unit _ μ) : ℝ) : ℂ) - ((h z : ℝ) : ℂ)) =
        (((h (z - unit _ μ + unit _ μ) + h (z - unit _ μ - unit _ μ) - 2 * h (z - unit _ μ) : ℝ)) : ℂ) := by
      rw [sub_add_cancel]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact hm2 μ (z - unit _ μ) hz
  refine (hs_hmul_le h hh1 _ x).trans ?_
  rw [hsplit, map_add, map_add, map_sum, map_sum, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  refine (hs_add_le _ _).trans (le_trans (add_le_add ((hs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    (le_of_eq (add_assoc _ _ _)))
  · obtain ⟨hNs, hNb⟩ := Ncomm_supp_bd H.hW h hm3 hy' hh3 hΛ hsupp hbd
    refine sup_src H hy' hx (v := 0) (fun z => by rw [add_zero, dinf_self'' T z]; omega)
      (by simp only [sub_zero, T.dF_self]; positivity) (by positivity) (by positivity)
      (fun x hx => by rw [add_zero] at hx; exact hNs x hx) (fun μ x hx => ?_) hNb (fun μ x => ?_)
    · rw [add_zero] at hx
      simp only [hg1, WalkCommutators.mulF, hsupp x hx, smul_zero]
    · simp only [hg1, WalkCommutators.mulF]
      rw [RegularAverages.hs_smul]
      exact mul_le_mul (hdb μ x) (hbd x) (hs_nonneg _) hm10
  · refine (RegularAverages.hs_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    refine sup_src H hy' hx (v := unit _ μ) (fun z => by rw [dinf_comm]; exact SFBounds.dinf_add_unit' T z μ)
      (by rw [T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' μ).2) le_rfl (by positivity)
      (fun x _ => rfl) (fun ν x hx => ?_) (fun x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl)
      (fun ν x => ?_)
    · rcases eq_or_ne ν μ with rfl | hne
      · simp only [hgμ, Pi.single_eq_same, WalkCommutators.mulF, hsupp _ hx, smul_zero]
        simp [Ad]
      · simp only [hgμ, Pi.single_eq_of_ne hne, Pi.zero_apply]
    · rcases eq_or_ne ν μ with rfl | hne
      · simp only [hgμ, Pi.single_eq_same, WalkCommutators.mulF]
        rw [SupportCont.hs_neg]
        refine (H.hs_Ad_fw ν x _).trans ?_
        rw [RegularAverages.hs_smul]
        have := mul_le_mul (hdf ν x) (hbd (x + unit _ ν)) (hs_nonneg _) hm10
        linarith
      · simp only [hgμ, Pi.single_eq_of_ne hne, Pi.zero_apply, RegularAverages.hs_zero']
        positivity
  · refine (RegularAverages.hs_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    refine sup_src H hy' hx (v := -unit _ μ) (fun z => ?_) ?_ (by positivity) le_rfl
      (fun x hx => ?_) (fun ν x _ => rfl) (fun x => ?_)
      (fun ν x => by simp only [Pi.zero_apply, RegularAverages.hs_zero']; rfl)
    · rw [← sub_eq_add_neg, dinf_comm]; exact dinf_sub_unit z μ
    · rw [sub_neg_eq_add, T.dF_comm]; exact (SFBounds.dF_unit_le T hRM1 y' μ).1
    · rw [← sub_eq_add_neg] at hx
      simp only [hfμ, WalkCommutators.Shift.T, WalkCommutators.sBw, hsupp _ hx]
      simp [Ad]
    · simp only [hfμ, WalkCommutators.Shift.T, WalkCommutators.sBw]
      rw [SupportCont.hs_neg, RegularAverages.hs_smul]
      have hinv : U.val ⟨x, μ, false⟩ = (U μ (x - unit _ μ))⁻¹ := rfl
      rw [hinv]
      have hT : hs (Ad (U μ (x - unit _ μ))⁻¹ (lam (x - unit _ μ))) ≤ 2 * Λ :=
        (H.hs_Ad_bw μ (x - unit _ μ) _).trans (by linarith [hbd (x - unit _ μ)])
      by_cases hx : x - unit _ μ ∈ C
      · exact mul_le_mul (hdd μ x hx) hT (hs_nonneg _) hm20
      · rw [hDom _ hx]
        simp only [Ad, mul_zero, zero_mul, RegularAverages.hs_zero']
        positivity

/-- The transposed commutator factor with a global second cutoff bound. -/
theorem sup_Ep {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' x : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    (hx : (dinf x y : ℝ) < 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) :
    hs (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD (fun x => commE T.toDomSeq (cfgX X) W h x lam)) x) ≤
      QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y'))⁻¹ * (m3 * Λ)) (m1 * Λ))) +
        ((∑ _μ : Fin 4, QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' 0 (2 * (m1 * Λ))))) +
        (∑ _μ : Fin 4, QS T N δ ((T.toDomSeq).sc y) *
          (Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3 * (Real.exp (-phiY T δ y' y) *
            M0 T (Csc T N) y' (m2 * (2 * Λ)) 0)))) :=
  sup_Ep_on H h hh1 hm1 Set.univ ((abs_nonneg _).trans (hm2 0 y))
    (fun μ z _ => hm2 μ z) hm3 hy' hx hh3 hΛ hsupp (fun x hx => (hx (Set.mem_univ x)).elim) hbd

end Frame

end WalkLocal
end CoreLean

end
