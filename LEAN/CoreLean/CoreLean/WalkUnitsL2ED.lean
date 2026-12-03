/-
`lem:walk-units`(iv), `‖gE𝒟'λ‖₂`, in the frame of `ScalarHyp` (BALABAN_CORE.tex): the argument of `‖gEλ‖₂`
(`hmul_commE_eq`, `L2_Ncomm`) applied to `v = G'(h𝒟'λ) = G'𝒟'(hλ) - G'μ'` with the frame bounds `fr_GD`, `fr_Gsh`.

* `L2_commE_abs`: `‖gK'(h)v‖₂ ≤ (4(24Lm₁ + m₂a_j) + 4Nm₃a_j^{-1})G_gQ` for any `v` with
  `‖wv‖₂ ≤ a_j‖w‖_∞Q` and `‖w𝒟v‖₂ ≤ 12L‖w‖_∞Q` for the weights `w` supported in `Δ(y)`;
* `L2_ED`: `‖gE𝒟'λ‖₂ ≤ (4(24Lm₁ + m₂a_j) + 4Nm₃a_j^{-1})G_ge^{2δ}e^{δ(L+2)}e^{-δd(y, y')}4C_*(1 + m₁L²a_{j'})‖λ‖₂`.
-/
import CoreLean.WalkUnitsL2DFD

open Set
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 6400000 in
/-- The weighted commutator bound uses second differences of the
cutoff at sites where the output weight is nonzero. -/
theorem L2_commE_abs_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm20 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    {y : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    (hm2 : ∀ μ z, g z ≠ 0 → |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2)
    (v : Site (SequenceAverages.N0 T) → Mat) {Q : ℝ} (hQ : 0 ≤ Q)
    (hvals : ∀ (w : Site (SequenceAverages.N0 T) → ℝ) (Hw : ℝ), 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w v x)) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Hw * Q)
    (hgrad : ∀ (b : Bool) (μ : Fin 4) (w : Site (SequenceAverages.N0 T) → ℝ) (Hw : ℝ), 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) μ v) x)) ≤ 12 * T.L * Hw * Q) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => commE T.toDomSeq (cfgX X) W h x v) x)) ≤
      (4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ * m3) * Gg * Q := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set j := (T.toDomSeq).sc y
  set V := cfgX X
  rw [hmul_commE_eq]
  refine (SFBounds.l2_tri T _ _).trans ?_
  have hsupp_w : ∀ (c : Site (SequenceAverages.N0 T) → ℝ), ∀ x, x ∉ Blk T.toDomSeq j y → g x * c x = 0 :=
    fun c x hx => by rw [hgs x hx, zero_mul]
  have hLap : Real.sqrt (∑ x, hs2 ((∑ μ : Fin 4, (hmul (fun x => g x * (h (x + unit _ μ) - h x)) (Dfw 1 V μ v) +
        hmul (fun x => g x * (h (x - unit _ μ) - h x)) (Dbw 1 V μ v) +
        hmul (fun x => g x * (h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x)) v)) x)) ≤
      4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * Gg * Q := by
    refine (l2_sum_le _ _).trans ?_
    rw [show (4 : ℝ) * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * Gg * Q =
      ∑ _μ : Fin 4, (24 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * Gg * Q by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring]
    refine Finset.sum_le_sum fun μ _ => ?_
    refine (SFBounds.l2_tri T _ _).trans ?_
    refine (add_le_add (SFBounds.l2_tri T _ _) le_rfl).trans ?_
    have b1 := hgrad true μ (fun x => g x * (h (x + unit _ μ) - h x)) (Gg * m1) (mul_nonneg hGg hm10)
      (hsupp_w _) (fun x => by rw [abs_mul]; exact mul_le_mul (hgb x) (hm1 μ x).1 (abs_nonneg _) hGg)
    have b2 := hgrad false μ (fun x => g x * (h (x - unit _ μ) - h x)) (Gg * m1) (mul_nonneg hGg hm10)
      (hsupp_w _) (fun x => by rw [abs_mul]; exact mul_le_mul (hgb x) (hm1 μ x).2 (abs_nonneg _) hGg)
    have b3 := hvals (fun x => g x * (h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x)) (Gg * m2)
      (mul_nonneg hGg hm20) (hsupp_w _)
      (fun x => by
        by_cases hx : g x = 0
        · simpa only [hx, zero_mul, abs_zero] using mul_nonneg hGg hm20
        · rw [abs_mul]
          exact mul_le_mul (hgb x) (hm2 μ x hx) (abs_nonneg _) hGg)
    rw [Dd_true] at b1
    rw [Dd_false] at b2
    have : 12 * T.L * (Gg * m1) * Q + 12 * T.L * (Gg * m1) * Q + (T.L : ℝ) ^ j * (Gg * m2) * Q =
        (24 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * Gg * Q := by ring
    linarith
  have hN : Real.sqrt (∑ x, hs2 (hmul g (fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W v x -
        Ncon T.toDomSeq W (hmul h v) x) x)) ≤ 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3 * Gg * Q := by
    refine (L2_Ncomm H.hW h v hy g hGg hm3 hgs hgb hh3).trans ?_
    have hind := hvals (fun x => if x ∈ Blk T.toDomSeq j y then 1 else 0) 1 zero_le_one
      (fun x hx => by simp [hx]) (fun x => by split_ifs <;> simp)
    have e1 : ∑ x, hs2 (hmul (fun x => if x ∈ Blk T.toDomSeq j y then (1 : ℝ) else 0) v x) =
        ∑ x ∈ Blk T.toDomSeq j y, hs2 (v x) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Blk T.toDomSeq j y)) (fun x _ hx => by
        simp only [hmul, if_neg hx, Complex.ofReal_zero, zero_smul, hs2_zero0])]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hmul, if_pos hx, Complex.ofReal_one, one_smul]
    rw [e1] at hind
    have hp : (0 : ℝ) ≤ Gg * (4 * N * ((T.L : ℝ) ^ (2 * j))⁻¹ * m3) := by positivity
    refine (mul_le_mul_of_nonneg_left hind hp).trans (le_of_eq ?_)
    have hLj : (T.L : ℝ) ^ (2 * j) = (T.L : ℝ) ^ j * (T.L : ℝ) ^ j := by rw [two_mul, pow_add]
    rw [hLj]
    have : (T.L : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  calc _ ≤ 4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * Gg * Q + 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3 * Gg * Q :=
        add_le_add hLap hN
    _ = _ := by ring

/-- The commutator estimate when the second differences are bounded on the entire lattice. -/
theorem L2_commE_abs {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    (v : Site (SequenceAverages.N0 T) → Mat) {Q : ℝ} (hQ : 0 ≤ Q)
    (hvals : ∀ (w : Site (SequenceAverages.N0 T) → ℝ) (Hw : ℝ), 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w v x)) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Hw * Q)
    (hgrad : ∀ (b : Bool) (μ : Fin 4) (w : Site (SequenceAverages.N0 T) → ℝ) (Hw : ℝ), 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) μ v) x)) ≤ 12 * T.L * Hw * Q) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => commE T.toDomSeq (cfgX X) W h x v) x)) ≤
      (4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ * m3) * Gg * Q :=
  L2_commE_abs_on H h hm1 ((abs_nonneg _).trans (hm2 0 y)) hm3 hy hh3 g hGg hgs hgb
    (fun μ z _ => hm2 μ z) v hQ hvals hgrad

set_option maxHeartbeats 12800000 in
/-- The source-derivative bound with second cutoff differences
required on the support of the output weight. -/
theorem L2_ED_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm20 : 0 ≤ m2) (hm3 : 0 ≤ m3)
    (b' : Bool) (ν : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    (hm2 : ∀ μ z, g z ≠ 0 → |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => commE T.toDomSeq (cfgX X) W h x
        (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h (Dd b' (cfgX X) ν lam)))) x)) ≤
      (4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ * m3) * Gg *
        (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
          (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y')) *
          Real.sqrt (∑ x, hs2 (lam x))) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hδ0 := H.hδ0
  have hAd0 : ∀ (W' : (Matrix (Fin N) (Fin N) ℂ)ˣ), Ad W' (0 : Mat) = 0 := fun W' => by
    simpa using Ad_smul W' (0 : ℂ) (0 : Mat)
  set U := cfgX X
  set f1 := hmul h lam with hf1
  set mu := hmul (fun x => h (x + sh b' ν) - h x) (Tsh b' U ν lam) with hmu
  have e1 : hmul h (Dd b' U ν lam) = Dd b' U ν f1 - mu := hmul_Dd b' U ν h lam
  set V1 := Gp' T.toDomSeq U W ΩD (Dd b' U ν f1)
  set V2 := Gp' T.toDomSeq U W ΩD mu
  have hv : Gp' T.toDomSeq U W ΩD (hmul h (Dd b' U ν lam)) = V1 - V2 := by rw [e1, map_sub]
  rw [hv]
  have hf1s : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f1 x = 0 := fun x hx => by
    simp only [f1, hmul, hsupp x hx, smul_zero]
  have hmus : ∀ x, x + sh b' ν ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → mu x = 0 := fun x hx => by
    simp only [mu, hmul]
    cases b'
    · have e : x + sh (n := SequenceAverages.N0 T) false ν = x - unit _ ν := by
        simp only [sh]; simp [sub_eq_add_neg]
      rw [e] at hx
      simp only [Tsh, Bool.false_eq_true, ite_false, hsupp _ hx, hAd0, smul_zero]
    · have e : x + sh (n := SequenceAverages.N0 T) true ν = x + unit _ ν := by simp only [sh]; simp
      rw [e] at hx
      simp only [Tsh, ite_true, hsupp _ hx, hAd0, smul_zero]
  have hsrc : Real.sqrt (∑ x, hs2 (f1 x)) ≤ Real.sqrt (∑ x, hs2 (lam x)) := l2_hmul_le h hh1 lam
  have hmun : Real.sqrt (∑ x, hs2 (mu x)) ≤ 2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := l2_Tsh H h hm1 b' ν lam
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  set nf := Real.sqrt (∑ x, hs2 (f1 x))
  set nm := Real.sqrt (∑ x, hs2 (mu x))
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hnl : 0 ≤ nl := Real.sqrt_nonneg _
  have haj' : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  set A := Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')))
  have hA : 0 ≤ A := by positivity
  set Q := A * (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y')) * nl
  have hQ : 0 ≤ Q := by positivity
  -- the sum of the two source bounds
  have hsum : 4 * Csc T N * nf + 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * nm) ≤
      4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') * nl := by
    have c1 : 4 * Csc T N * nf ≤ 4 * Csc T N * nl := mul_le_mul_of_nonneg_left hsrc (by positivity)
    have c2 : 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * nm) ≤
        2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmun (by positivity)) (by positivity)
    nlinarith
  refine L2_commE_abs_on H h hm1 hm20 hm3 hy hh3 g hGg hgs hgb hm2 (V1 - V2) hQ (fun w Hw hHw hws hwb => ?_)
    (fun b μ w Hw hHw hws hwb => ?_)
  · have hsub : hmul w (V1 - V2) = hmul w V1 - hmul w V2 := by
      funext x; simp only [hmul, Pi.sub_apply, smul_sub]
    rw [hsub]
    refine (l2_sub_le T _ _).trans ?_
    have b1 := (fr_GD H hy hy' hf1s w hHw hws hwb b' ν).1
    have b2 := (fr_Gsh H hy hy' b' ν hmus w hHw hws hwb).1
    have hP : 0 ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * A * Hw := by positivity
    calc _ ≤ _ := add_le_add b1 b2
      _ = (T.L : ℝ) ^ (T.toDomSeq).sc y * A * Hw *
          (4 * Csc T N * nf + 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * nm)) := by
        simp only [A]; ring
      _ ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * A * Hw *
          (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') * nl) :=
        mul_le_mul_of_nonneg_left hsum hP
      _ = _ := by simp only [Q]; ring
  · have hsub : hmul w (Dd b U μ (V1 - V2)) = hmul w (Dd b U μ V1) - hmul w (Dd b U μ V2) := by
      rw [Dd_sub]; funext x; simp only [hmul, Pi.sub_apply, smul_sub]
    rw [hsub]
    refine (l2_sub_le T _ _).trans ?_
    have b1 := (fr_GD H hy hy' hf1s w hHw hws hwb b' ν).2 b μ
    have b2 := (fr_Gsh H hy hy' b' ν hmus w hHw hws hwb).2 b μ
    have hP : 0 ≤ 12 * T.L * (A * Hw) := by positivity
    calc _ ≤ _ := add_le_add b1 b2
      _ = 12 * T.L * (A * Hw) *
          (4 * Csc T N * nf + 2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * nm)) := by
        simp only [A]; ring
      _ ≤ 12 * T.L * (A * Hw) *
          (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') * nl) :=
        mul_le_mul_of_nonneg_left hsum hP
      _ = _ := by simp only [Q]; ring

/-- The source-derivative bound when the second cutoff differences
are bounded on the entire lattice. -/
theorem L2_ED {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    (b' : Bool) (ν : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => commE T.toDomSeq (cfgX X) W h x
        (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h (Dd b' (cfgX X) ν lam)))) x)) ≤
      (4 * (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ * m3) * Gg *
        (Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
          (4 * Csc T N * (1 + m1 * (T.L : ℝ) ^ 2 * (T.L : ℝ) ^ (T.toDomSeq).sc y')) *
          Real.sqrt (∑ x, hs2 (lam x))) :=
  L2_ED_on H h hh1 hm1 ((abs_nonneg _).trans (hm2 0 y)) hm3 b' ν hy hy' hh3 g hGg hgs hgb
    (fun μ z _ => hm2 μ z) hsupp

/-- **`K'(h)` is antisymmetric for `P₀`** (`Δ'` and the multiplications are symmetric). -/
lemma P0_commE (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : Site (SequenceAverages.N0 T) → ℝ) (φ v : Site (SequenceAverages.N0 T) → Mat) :
    P0 φ (fun x => commE T.toDomSeq U W h x v) = -P0 (fun x => commE T.toDomSeq U W h x φ) v := by
  have e : ∀ u : Site (SequenceAverages.N0 T) → Mat, (fun x => commE T.toDomSeq U W h x u) =
      hmul h (DeltaS T.toDomSeq U W u) - DeltaS T.toDomSeq U W (hmul h u) := fun u => by
    funext x; rfl
  rw [e v, e φ, map_sub, map_sub, LinearMap.sub_apply]
  rw [← P0_hmul T h φ, ← DeltaS_symm T.toDomSeq U W (hmul h φ) v, ← DeltaS_symm T.toDomSeq U W φ (hmul h v),
    P0_hmul T h (DeltaS T.toDomSeq U W φ) v]
  ring

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `‖gE'λ‖₂`**, `E' = hG'K'(h)`, in the frame, by transposition from `L2_E`. -/
theorem L2_Ep {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y', ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y',
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD
        (fun x => commE T.toDomSeq (cfgX X) W h x lam))) x)) ≤
      (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y')⁻¹ * m3) *
        (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))) *
        (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y) * Gg * Real.sqrt (∑ x, hs2 (lam x)) := by
  have hδ0 := H.hδ0
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0 y)
  set U := cfgX X
  set v := hmul h (Gp' T.toDomSeq U W ΩD (fun x => commE T.toDomSeq U W h x lam)) with hv
  set w := hmul g v
  set fs : Site (SequenceAverages.N0 T) → Mat := fun x => ((g x : ℝ) : ℂ) • (w x)ᴴ
  set W2 := ∑ x, hs2 (w x)
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hW2 : W2 = (P0 fs v).re := by
    rw [P0_apply', Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hmul, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul]
  set Z := fun x => commE T.toDomSeq U W h x (Gp' T.toDomSeq U W ΩD (hmul h fs))
  have hsym : P0 fs v = -P0 Z lam := by
    calc P0 fs v = P0 (hmul h fs) (Gp' T.toDomSeq U W ΩD (fun x => commE T.toDomSeq U W h x lam)) :=
          (P0_hmul T h fs _).symm
      _ = P0 (Gp' T.toDomSeq U W ΩD (hmul h fs)) (fun x => commE T.toDomSeq U W h x lam) :=
          (Gp'_symm T.toDomSeq U W ΩD H.hK _ _).symm
      _ = -P0 Z lam := P0_commE T U W h _ lam
  have hpair : ∀ (A B : Site (SequenceAverages.N0 T) → Mat), ‖P0 A B‖ ≤ ∑ x, hs (A x) * hs (B x) := fun A B => by
    rw [P0_apply']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_ntr_mul_le _ _)
  set χ : Site (SequenceAverages.N0 T) → ℝ := fun x => if x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hs0 : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
  have e1 : ∑ x, hs (Z x) * hs (lam x) = ∑ x, (χ x * hs (Z x)) * hs (lam x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y'
    · simp [χ, hx]
    · simp [hsupp x hx, hs0]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => χ x * hs (Z x)) (fun x => hs (lam x))
  have e2 : ∑ x, (χ x * hs (Z x)) ^ 2 = ∑ x, hs2 (hmul χ Z x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul, mul_pow, hs_sq]
  have e3 : ∑ x, hs (lam x) ^ 2 = ∑ x, hs2 (lam x) := Finset.sum_congr rfl fun x _ => hs_sq _
  rw [e2, e3] at hcs
  have hfs0 : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → fs x = 0 := fun x hx => by
    simp only [fs, hgs x hx]; simp
  have hfsW : Real.sqrt (∑ x, hs2 (fs x)) ≤ Gg * Real.sqrt W2 := by
    rw [← Real.sqrt_sq hGg, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hs2_rsmul, hs2_conjTranspose]
    have h2 : g x ^ 2 ≤ Gg ^ 2 := by
      have := hgb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (hs2_nonneg _)
  have bE := L2_E H h hh1 hm1 hm2 hm3 hy' hy hh3 χ zero_le_one hχs hχ1 hfs0
  rw [T.dF_comm y' y] at bE
  set K := (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y')⁻¹ * m3) *
        (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))) * (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hK : 0 ≤ K := by simp only [K]; positivity
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  have hnl : 0 ≤ nl := Real.sqrt_nonneg _
  have hb' : Real.sqrt (∑ x, hs2 (hmul χ Z x)) ≤ K * (Gg * Real.sqrt W2) := by
    refine bE.trans ?_
    have := mul_le_mul_of_nonneg_left hfsW (by positivity : (0 : ℝ) ≤
      (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y')⁻¹ * m3) *
        (1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))) * (Csc T N * Real.exp (2 * δ) *
          (T.L : ℝ) ^ (T.toDomSeq).sc y))
    calc _ = (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y') +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y')⁻¹ * m3) *
        (1 * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))) * (Csc T N * Real.exp (2 * δ) *
          (T.L : ℝ) ^ (T.toDomSeq).sc y) * Real.sqrt (∑ x, hs2 (fs x)) := by ring
      _ ≤ _ := this
      _ = _ := by simp only [K]; ring
  have hmain : W2 ≤ K * Gg * nl * Real.sqrt W2 := by
    refine hW2.le.trans ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym, norm_neg]
    refine (hpair _ _).trans ?_
    rw [e1]
    refine hcs.trans ?_
    calc Real.sqrt (∑ x, hs2 (hmul χ Z x)) * nl ≤ K * (Gg * Real.sqrt W2) * nl :=
          mul_le_mul_of_nonneg_right hb' hnl
      _ = _ := by ring
  have hsq := Real.sq_sqrt hW0
  have hs0' := Real.sqrt_nonneg W2
  have hR : 0 ≤ K * Gg * nl := by positivity
  have : Real.sqrt W2 ≤ K * Gg * nl := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  exact this

end Frame

end WalkLocal
end CoreLean

end
