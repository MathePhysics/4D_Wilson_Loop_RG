import CoreLean.RetainedLandauDivergenceCutoff
import CoreLean.RetainedLandauDivergenceLocal

/-! Recover the uncut local Hölder norm from the determining partition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a0 S * aB S y)

private theorem landau_cutoff_center_comparison {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (y p : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hp : p ∈ determiningCubesAt x) :
    w y ≤ Real.exp (ρ * (16 * S.L)) * w p ∧ aB S y ≤ (S.L : ℝ) * aB S p := by
  have hp' : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1 := (Finset.mem_filter.mp hp).2
  have hL₀ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hRM' : 2 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL₀]
  have hNear (q : Bp S) (hq : Blocks.dinf x q.1 < S.L ^ S.toDomSeq.sc q.1) :
      S.dF q.1 x ≤ 8 * S.L := by
    apply dF_cube_le S hRM'
    have hq' : (Blocks.dinf x q.1 : ℝ) < (S.L : ℝ)^S.toDomSeq.sc q.1 := by exact_mod_cast hq
    exact hq'.trans_le (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hDist : dB S y p ≤ 16 * S.L := by
    change S.dF y.1 p.1 ≤ _
    have h := S.dF_triangle y.1 x p.1
    rw [S.dF_comm x p.1] at h
    linarith only [h, hNear y hx, hNear p hp']
  constructor
  · exact (hw.2 y p).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hDist hρ)) (hw.1 p).le)
  have hRatio : S.dF y.1 p.1 / RM < 1 := by
    apply (div_lt_iff₀ S.RMS_pos).2
    exact hDist.trans_lt (by nlinarith only [hRM, hL₀])
  have hSc : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 1 := by
    by_contra! h
    have hNat : S.toDomSeq.sc p.1 + 2 ≤ S.toDomSeq.sc y.1 := by omega
    have hReal : (S.toDomSeq.sc p.1 : ℝ) + 2 ≤ S.toDomSeq.sc y.1 := by exact_mod_cast hNat
    have hDiff := (le_abs_self ((S.toDomSeq.sc y.1 : ℝ) - S.toDomSeq.sc p.1)).trans
      (sc_sub_le_dF S y.1 p.1)
    linarith
  unfold aB
  rw [← pow_succ']
  exact pow_le_pow_right₀ hL hSc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
-- Sum only the cutoffs nonzero at one of the two tested sites.
/-- The determining partition transfers cutoff Hölder bounds into the
uncut local norm, with the number of active blocks uniformly bounded. -/
theorem retained_landau_localHolder_of_cutoffs (V : Config N (SequenceAverages.N0 S))
    {ρ β M : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2) (f : Scalars)
    (hCut : ∀ p : Bp S, w p * spacing[p]^2 *
      scalarCutoffNorm V p β (determiningCutoff p) f ≤ M) :
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => f) ≤
      (48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp (ρ * (16 * S.L))) * M := by
  classical
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  let g (p : Bp S) := hmulL (determiningCutoff p) f
  let C := (S.L : ℝ)^2 * Real.exp (ρ * (16 * S.L))
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM' : (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL3]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSp (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hZ : ∀ p x, p ∉ determiningCubesAt x → g p x = 0 := by
    intro p x hx
    have h := (determiningCutoff_holder hRM p (β := 0) le_rfl (by norm_num)).supported x
      (by simpa only [determiningCubesAt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hx)
    change (determiningCutoff p x : ℂ) • f x = 0
    rw [h, Complex.ofReal_zero, zero_smul]
  have hPartition (x : Fine) : f x = ∑ p, g p x := by
    change f x = ∑ p, (determiningCutoff p x : ℂ) • f x
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  unfold landauLocalHolderNorm
  apply ciSup_le
  intro y
  let D := C * M / (w y * spacing[y]^2)
  have hW : 0 < w y * spacing[y]^2 := mul_pos (hw.1 y) (pow_pos (hSp y) _)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hC hM) hW.le
  have hpBound (x : Fine) (hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1)
      (p : Bp S) (hp : p ∈ determiningCubesAt x) : scalarCutoffNorm V p β (determiningCutoff p) f ≤ D := by
    obtain ⟨hWeight, hSpacing⟩ := landau_cutoff_center_comparison hρ hRM w hw y p x hx hp
    have hWeightedSpacing :
        w y * spacing[y]^2 ≤ C * (w p * spacing[p]^2) := by
      have hs : spacing[y] ≤ (S.L : ℝ) * spacing[p] :=
        (mul_le_mul_of_nonneg_left hSpacing (a0_pos S).le).trans_eq (by ring)
      calc
        _ ≤ (Real.exp (ρ * (16 * S.L)) * w p) * ((S.L : ℝ) * spacing[p])^2 :=
          mul_le_mul hWeight (pow_le_pow_left₀ (hSp y).le hs 2) (sq_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (hw.1 p).le)
        _ = _ := by dsimp only [C]; ring
    have hNorm : 0 ≤ scalarCutoffNorm V p β (determiningCutoff p) f :=
      add_nonneg holderNorm_nonneg (norm_nonneg _)
    apply (le_div_iff₀ hW).mpr
    calc
      _ = (w y * spacing[y]^2) * scalarCutoffNorm V p β (determiningCutoff p) f := by ring
      _ ≤ (C * (w p * spacing[p]^2)) * scalarCutoffNorm V p β (determiningCutoff p) f :=
        mul_le_mul_of_nonneg_right hWeightedSpacing hNorm
      _ = C * (w p * spacing[p]^2 * scalarCutoffNorm V p β (determiningCutoff p) f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hCut p) hC
  have hNorm (p : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1)
      (hp : p ∈ determiningCubesAt x) : ‖g p‖ ≤ D :=
    (le_add_of_nonneg_left holderNorm_nonneg).trans (hpBound x hx p hp)
  have hValue (x : Fine) (hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1) : ‖f x‖ ≤ 48 * D := by
    let I := determiningCubesAt (S := S) x
    have hsum : f x = ∑ p ∈ I, g p x := by
      rw [hPartition x]
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hZ p x hp
    rw [hsum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp =>
      (norm_le_pi_norm _ x).trans (hNorm p x hx hp)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast determiningCubesAt_card hRM' x) hD
  have hDiff (x x' : Fine) (γ : List Bnd)
      (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1)
      (hne : x ≠ x') (hlen : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
      (hp : IsShortest x x' γ) :
      ((Blocks.d1 x x' : ℝ) / aB S y)^(-β) * ‖Ad (V.hol γ) (f x') - f x‖ ≤
        288 * (S.L : ℝ) * D := by
    apply (term_le_iff hne S.Lpos _ _).mpr
    let I := determiningCubesAt (S := S) x ∪ determiningCubesAt (S := S) x'
    let τ := (Blocks.d1 x x' : ℝ) / aB S y
    have hτ : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
    have hτ₁ : τ ≤ 1 := (div_le_one (aB_pos S y)).mpr (by dsimp only [aB]; exact_mod_cast hlen)
    have hτp : 0 ≤ τ^β := Real.rpow_nonneg hτ _
    have hLp : (S.L : ℝ)^β ≤ S.L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hβ₁
    have hLocal (p : Bp S) (hp' : p ∈ I) :
        ‖Ad (V.hol γ) (g p x') - g p x‖ ≤ 3 * (S.L : ℝ) * τ^β * D := by
      obtain ⟨hCutP, hSpP⟩ :
          scalarCutoffNorm V p β (determiningCutoff p) f ≤ D ∧ aB S y ≤ S.L * aB S p := by
        rcases Finset.mem_union.mp hp' with hp' | hp'
        · exact ⟨hpBound x hx p hp', (landau_cutoff_center_comparison hρ hRM w hw y p x hx hp').2⟩
        · exact ⟨hpBound x' hx' p hp', (landau_cutoff_center_comparison hρ hRM w hw y p x' hx' hp').2⟩
      by_cases hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc p.1
      · have hHolder : holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => g p) ≤ D :=
          (le_add_of_nonneg_right (norm_nonneg _)).trans hCutP
        have h := (norm_sub_le_holderNorm (f := fun (_ : Unit) => g p) S.Lpos () hne hd hp).trans
          (mul_le_mul_of_nonneg_left hHolder
            (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le) _))
        have hr : (Blocks.d1 x x' : ℝ) / aB S p ≤ (S.L : ℝ) * τ := by
          apply (div_le_iff₀ (aB_pos S p)).mpr
          calc
            (Blocks.d1 x x' : ℝ) = τ * aB S y := by dsimp only [τ]; field_simp [(aB_pos S y).ne']
            _ ≤ τ * ((S.L : ℝ) * aB S p) := mul_le_mul_of_nonneg_left hSpP hτ
            _ = _ := by ring
        have hpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le) hr hβ
        rw [Real.mul_rpow (Nat.cast_nonneg _) hτ] at hpow
        have hSmall := hpow.trans (mul_le_mul_of_nonneg_right hLp hτp)
        exact (h.trans (mul_le_mul_of_nonneg_right hSmall hD)).trans (by
          nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg S.L) hτp) hD])
      · have hA : ‖g p‖ ≤ D := (le_add_of_nonneg_left holderNorm_nonneg).trans hCutP
        have hTr := hTrans y x γ (Or.inl hx) hp.1 (hp.2.2.le.trans hlen) (g p x')
        have hVal : ‖Ad (V.hol γ) (g p x') - g p x‖ ≤ 3 * D := by
          have hx := (norm_le_pi_norm _ x).trans hA
          have hx' := (norm_le_pi_norm _ x').trans hA
          linarith only [(norm_sub_le (Ad (V.hol γ) (g p x')) (g p x)), hTr, hx, hx']
        have hlen' : aB S p ≤ (Blocks.d1 x x' : ℝ) := by
          dsimp only [aB]
          exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hd))
        have ht : 1 ≤ (S.L : ℝ) * τ := by
          dsimp only [τ]
          rw [← mul_div_assoc]
          apply (le_div_iff₀ (aB_pos S y)).mpr
          rw [one_mul]
          exact hSpP.trans (mul_le_mul_of_nonneg_left hlen' (Nat.cast_nonneg _))
        have hτge : τ ≤ τ^β := by
          rcases hβ.eq_or_lt with h0 | hpos
          · rw [← h0, Real.rpow_zero]; exact hτ₁
          · exact LocalLaplacian.rpow_ge_self hτ hτ₁ hpos hβ₁
        have h₁ := ht.trans (mul_le_mul_of_nonneg_left hτge (Nat.cast_nonneg _))
        exact hVal.trans (by
          have h₂ := mul_le_mul_of_nonneg_right h₁ hD
          nlinarith only [h₂])
    have hCount : (I.card : ℝ) ≤ 96 := by
      have h := Finset.card_union_le (determiningCubesAt (S := S) x) (determiningCubesAt (S := S) x')
      exact_mod_cast (h.trans (Nat.add_le_add (determiningCubesAt_card hRM' x) (determiningCubesAt_card hRM' x')))
    have hsum :
        Ad (V.hol γ) (f x') - f x = ∑ p ∈ I, (Ad (V.hol γ) (g p x') - g p x) := by
      rw [hPartition x, hPartition x', Ad_sum, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp' => ?_
      have hz : p ∉ determiningCubesAt x := fun h => hp' (Finset.mem_union.mpr (Or.inl h))
      have hz' : p ∉ determiningCubesAt x' := fun h => hp' (Finset.mem_union.mpr (Or.inr h))
      rw [hZ p x hz, hZ p x' hz']
      simp [Ad]
    rw [hsum]
    calc
      _ ≤ ∑ p ∈ I, ‖Ad (V.hol γ) (g p x') - g p x‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ I, 3 * (S.L : ℝ) * τ^β * D := Finset.sum_le_sum hLocal
      _ = (I.card : ℝ) * (3 * (S.L : ℝ) * τ^β * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 96 * (3 * (S.L : ℝ) * τ^β * D) := mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = _ := by dsimp only [τ, aB]; ring
  have hSup : sSup {t | ∃ x : Fine, Blocks.dinf y.1 x < S.L^S.toDomSeq.sc y.1 ∧ t = ‖f x‖} ≤
      48 * D := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨x, hx, rfl⟩
    exact hValue x (by rwa [Blocks.dinf_comm])
  have hMod : sSup {t | ∃ (x x' : Fine) (γ : List Bnd),
      Blocks.dinf y.1 x < S.L^S.toDomSeq.sc y.1 ∧ Blocks.dinf y.1 x' < S.L^S.toDomSeq.sc y.1 ∧
      x ≠ x' ∧ Blocks.d1 x x' ≤ S.L^S.toDomSeq.sc y.1 ∧ IsShortest x x' γ ∧
      t = ((Blocks.d1 x x' : ℝ) / aB S y)^(-β) * ‖Ad (V.hol γ) (f x') - f x‖} ≤
      288 * (S.L : ℝ) * D := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨x, x', γ, hx, hx', hne, hlen, hp, rfl⟩
    exact hDiff x x' γ (by rwa [Blocks.dinf_comm]) (by rwa [Blocks.dinf_comm]) hne hlen hp
  simp only [Set.mem_setOf_eq, exists_const, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (add_le_add hSup hMod)
    (mul_nonneg (hw.1 y).le (sq_nonneg _))).trans_eq ?_
  dsimp only [D]
  rw [div_eq_mul_inv]
  calc
    _ = (48 + 288 * (S.L : ℝ)) * C * M *
        ((w y * spacing[y]^2) * (w y * spacing[y]^2)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hW.ne', mul_one]

end

end CoreLean.WalkLocal
