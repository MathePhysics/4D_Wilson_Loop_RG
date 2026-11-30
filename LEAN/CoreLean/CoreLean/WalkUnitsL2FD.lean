/-
`lem:walk-units`(iv) for `gFD_{𝐔,ρ}λ` in the frame of `ScalarHyp` (BALABAN_CORE.tex): by the second identity
`eq:unit-leibniz`, `hD_{𝐔,ρ}λ = D_{𝐔,ρ}(hλ) - (∂_ρh)T_ρλ`; the first source by `l2_fw_one`, the second, supported in
`Δ(y') - e_ρ`, by `l2_shift` (`shift_ref`: in `Δ̃(y'')` with `d(y'', y') ≤ L + 2`, `j(y'') ≤ j(y') + 1`).

* `l2_shift`: `‖wG'f‖₂ ≤ a_je^{2δ}e^{δ(L+2)}e^{-δd(y, y')}‖w‖_∞·2C_*a_{j'}L²‖f‖₂` for `f` supported in `Δ(y') - e_ρ`;
* `l2_shift_src`: `‖(∂_ρh)T_ρλ‖₂ ≤ 2m₁‖λ‖₂`;
* `L2_FD_fw`: `‖gFD_{𝐔,ρ}λ‖₂ ≤ a_je^{2δ}e^{δ(L+2)}e^{-δd(y, y')}G_g·4C_*(1 + L²m₁a_{j'})‖λ‖₂`.
-/
import CoreLean.WalkUnitsL2D

open Set
open scoped Matrix.Norms.L2Operator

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
/-- **The `L²` bound of `G'` for sources supported in `Δ(y') - e_ρ`.** -/
theorem l2_shift {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) (ρ : Fin 4)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x, x + unit _ ρ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x = 0) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
        Hw * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x)))) := by
  obtain ⟨y'', hy'', hsupp, hdist, hsc⟩ := shift_ref T hy' ρ
  have hδ := H.hδ0
  have hfs'' : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (dinf x y'' : ℝ) → f x = 0 := fun x hx => by
    by_contra hne
    have hm : x + unit _ ρ ∈ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := by
      by_contra hm; exact hne (hfs x hm)
    exact absurd (hsupp x hm) (not_lt.2 hx)
  have Hb := H.sfbHyp hy'' (g := 0) (Finset.sum_nonneg fun x _ => hs_nonneg (f x)) le_rfl hfs''
    (fun μ x' _ => rfl)
    (fun x => Finset.single_le_sum (f := fun x => hs (f x)) (fun x _ => hs_nonneg _) (Finset.mem_univ x))
    (fun μ x => by simp [hs, hs2, ntr])
  have hv := Hb.l2_values hy hHw hws hwb
  have hwn := Hb.wnorm_t
  simp only [nsq_one, map_zero, add_zero, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero] at hv hwn
  have hd0 := Real.sqrt_nonneg (dN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f)))
  have e1 : ∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x) =
      ∑ x, w x ^ 2 * hs2 (Gp' T.toDomSeq (cfgX X) W ΩD f x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  rw [e1]
  refine hv.trans ?_
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  have hE : Real.exp (-(δ * T.dF y y'')) ≤ Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y')) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := T.dF_triangle y y'' y'
    nlinarith
  have hpow : (T.L : ℝ) ^ (T.toDomSeq).sc y'' * T.L ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 := by
    have : (T.L : ℝ) ^ (T.toDomSeq).sc y'' ≤ (T.L : ℝ) ^ ((T.toDomSeq).sc y' + 1) := pow_le_pow_right₀ hL1 hsc
    rw [pow_succ] at this
    nlinarith
  have hW : Real.sqrt (SFBounds.wN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f))) ≤
      2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x))) := by
    have hs0 := Real.sqrt_nonneg (∑ x, hs2 (f x))
    have hCs := Hb.hCs
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hs0)
      (by linarith : (0 : ℝ) ≤ 2 * Csc T N)
    nlinarith
  have hA : 0 ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) := by positivity
  calc (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'')) * Hw *
        Real.sqrt (SFBounds.wN T (eF T (phiY T δ y'') (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f)))
      ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
          (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Hw *
          (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (f x)))) := by
        gcongr
    _ = _ := rfl

/-- **`‖(∂_ρh)T_ρλ‖₂ ≤ 2m₁‖λ‖₂`** (the translation is injective). -/
lemma l2_shift_src {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) {m1 : ℝ} (ρ : Fin 4)
    (hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1) (lam : Site (SequenceAverages.N0 T) → Mat) :
    Real.sqrt (∑ x, hs2 ((((h (x + unit _ ρ) - h x : ℝ)) : ℂ) • Ad (cfgX X ρ x) (lam (x + unit _ ρ)))) ≤
      2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0)
  have hle : ∑ x, hs2 ((((h (x + unit _ ρ) - h x : ℝ)) : ℂ) • Ad (cfgX X ρ x) (lam (x + unit _ ρ))) ≤
      (2 * m1) ^ 2 * ∑ x, hs2 (lam x) := by
    have hre : ∑ x, hs2 (lam (x + unit _ ρ)) = ∑ x, hs2 (lam x) :=
      Fintype.sum_equiv (Equiv.addRight (unit _ ρ)) _ _ (fun x => rfl)
    rw [← hre, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hs2_rsmul, ← hs_sq, ← hs_sq]
    have h1 : (h (x + unit _ ρ) - h x) ^ 2 ≤ m1 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm1 x) 2
    have h2 : hs (Ad (cfgX X ρ x) (lam (x + unit _ ρ))) ^ 2 ≤ (2 * hs (lam (x + unit _ ρ))) ^ 2 :=
      pow_le_pow_left₀ (hs_nonneg _) (H.hs_Ad_fw ρ x _) 2
    calc (h (x + unit _ ρ) - h x) ^ 2 * hs (Ad (cfgX X ρ x) (lam (x + unit _ ρ))) ^ 2
        ≤ m1 ^ 2 * (2 * hs (lam (x + unit _ ρ))) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = (2 * m1) ^ 2 * hs (lam (x + unit _ ρ)) ^ 2 := by ring
  calc Real.sqrt _ ≤ Real.sqrt ((2 * m1) ^ 2 * ∑ x, hs2 (lam x)) := Real.sqrt_le_sqrt hle
    _ = 2 * m1 * Real.sqrt (∑ x, hs2 (lam x)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Minkowski's inequality for a difference.** -/
lemma l2_sub_le (T : SeqDom) (f g : Site (SequenceAverages.N0 T) → Mat) :
    Real.sqrt (∑ x, hs2 ((f - g) x)) ≤ Real.sqrt (∑ x, hs2 (f x)) + Real.sqrt (∑ x, hs2 (g x)) := by
  have h := SFBounds.l2_tri T f (-g)
  have e : f + -g = f - g := by abel
  rw [e] at h
  have e2 : ∀ x, hs2 ((-g) x) = hs2 (g x) := fun x => by
    rw [Pi.neg_apply, ← hs_sq, ← hs_sq, SupportCont.hs_neg]
  simp only [e2] at h
  exact h

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-units`(iv), `‖gFD_{𝐔,ρ}λ‖₂`**, in the frame, with `|∂_ρh| ≤ m₁` everywhere. -/
theorem L2_FD_fw {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (ρ : Fin 4) (hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (FL T (cfgX X) W ΩD h (Dfw 1 (cfgX X) ρ lam)) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) *
        Gg * (4 * Csc T N * ((1 + (T.L : ℝ) ^ 2 * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y') *
          Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 y)
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  set μs : Site (SequenceAverages.N0 T) → Mat := fun z =>
    (((h (z + unit _ ρ) - h z : ℝ)) : ℂ) • Ad (cfgX X ρ z) (lam (z + unit _ ρ)) with hμs
  have hsplit : hmul h (Dfw 1 (cfgX X) ρ lam) = Dfw 1 (cfgX X) ρ (hmul h lam) - μs := by
    rw [hmul_Dfw]; rfl
  -- the weight `gh`
  have hw : ∀ x, |g x * h x| ≤ Gg := fun x => by
    rw [abs_mul]; nlinarith [hgb x, hh1 x, abs_nonneg (g x), abs_nonneg (h x)]
  have hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x * h x = 0 := fun x hx => by
    rw [hgs x hx, zero_mul]
  have e : hmul g (FL T (cfgX X) W ΩD h (Dfw 1 (cfgX X) ρ lam)) =
      hmul (fun x => g x * h x) (Gp' T.toDomSeq (cfgX X) W ΩD (Dfw 1 (cfgX X) ρ (hmul h lam))) -
        hmul (fun x => g x * h x) (Gp' T.toDomSeq (cfgX X) W ΩD μs) := by
    funext x
    rw [FL_apply, hsplit, map_sub]
    simp only [hmul, Pi.sub_apply, smul_sub, smul_smul]
    push_cast; ring_nf
  rw [e]
  refine (l2_sub_le T _ _).trans ?_
  have hconv : ∀ v : Site (SequenceAverages.N0 T) → Mat,
      ∑ x, hs2 (hmul (fun x => g x * h x) v x) = ∑ x, (g x * h x) ^ 2 * hs2 (v x) := fun v =>
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  have b1 := (H.l2_fw_one hy hy' ρ (f1 := hmul h lam) hs' hGg hws hw).1
  rw [← hconv] at b1
  have hμs : ∀ x, x + unit _ ρ ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → μs x = 0 := fun x hx => by
    simp only [hμs, hsupp _ hx, Ad, mul_zero, zero_mul, smul_zero]
  have b2 := l2_shift H hy hy' ρ (fun x => g x * h x) hGg hws hw hμs
  have b3 := l2_shift_src H h ρ hm1 lam
  have hsrc := l2_hmul_le h hh1 lam
  have hCs0 : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  set A := (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * (Real.exp (δ * (T.L + 2)) * Real.exp (-(δ * T.dF y y'))) * Gg
  have hA : 0 ≤ A := by positivity
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  have hP : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 := by positivity
  have c1 : A * (4 * Csc T N * Real.sqrt (∑ x, hs2 (hmul h lam x))) ≤ A * (4 * Csc T N * nl) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc (by positivity)) hA
  have c2 : A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (μs x)))) ≤
      A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl))) := by
    gcongr
  calc _ ≤ A * (4 * Csc T N * Real.sqrt (∑ x, hs2 (hmul h lam x))) +
        A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * Real.sqrt (∑ x, hs2 (μs x)))) :=
        add_le_add b1 b2
    _ ≤ A * (4 * Csc T N * nl) +
        A * (2 * Csc T N * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * (T.L : ℝ) ^ 2 * (2 * m1 * nl))) := add_le_add c1 c2
    _ = _ := by simp only [A]; ring

end Frame

end WalkLocal
end CoreLean

end
