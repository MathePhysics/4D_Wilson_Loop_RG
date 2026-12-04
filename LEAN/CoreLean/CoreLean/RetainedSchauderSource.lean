import CoreLean.RetainedSchauderInterior

/-! The transported source modulus used in the physical Schauder estimate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Zp" => (Fin 4 → ℤ)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 2100000 in
-- Pull back the actual shortest path and apply the checked bond transport bound.
/-- The transport error on a short path inside the small gauge chart. -/
theorem retained_schauder_cube_transport (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (y : Bp S) (hTorus : 16 ≤ ellT S.L S.mT)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V i x = expU (Complex.I • ((a0 S : ℂ) • A i x)))
    (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : x ∈ schauderCube y 4) (hx' : x' ∈ schauderCube y 4)
    (hd : Blocks.d1 x x' ≤ K[y]) (hγ : IsShortest x x' γ) (Z : Mat) :
    ‖Ad (V.hol γ) Z - Z‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y) * ‖Z‖ := by
  let K := K[y]
  let c := SFBox.xbar y.1
  let η := a0 S
  let a := spacing[y]
  let A' := schauderLiftField A
  let z := liftZ c x
  let z' := liftZ c x'
  let s := InteriorSchauder.sgnv z z'
  let l := γ.map Bond.dir
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hWidth : 16 * K ≤ SequenceAverages.N0 S := schauder_torus_width hTorus y
  have ηpos : 0 < η := a0_pos S
  have hScale : (K : ℝ) = aB S y := by dsimp only [K, aB]; push_cast; rfl
  have ha : 0 < a := mul_pos ηpos (aB_pos S y)
  have hηa : η ≤ a := by
    have h := (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK)
    exact le_mul_of_one_le_right ηpos.le (hScale ▸ h)
  obtain ⟨hInt, hProj⟩ := schauder_lift_shortest_in_cube hx hd (by omega) hγ
  have hBox (u : Fine) (hu : u ∈ schauderCube y 4) :
      InteriorSchauder.InQ c (8 * K) (liftZ c u) := by
    have e : 2 * ((4 * K : ℕ) : ℤ) = 8 * (K : ℤ) := by push_cast; ring
    exact e ▸ schauder_lift_in_cube hu
  have hCastAdd (w : Zp) (i : Fin 4) :
      SFBox.castS (n := SequenceAverages.N0 S) (w + e4 i) = SFBox.castS w + unit _ i :=
    SFBox.castS_add_e4 w i
  have hLocal (i : Fin 4) (w : Zp) (hw : InteriorSchauder.InQ c (8 * K) w)
      (hw' : InteriorSchauder.InQ c (8 * K) (w + e4 i)) :=
    hA i (SFBox.castS w) (schauder_cast_in_inner_cube hw)
      (hCastAdd w i ▸ schauder_cast_in_inner_cube hw')
  have hLink (i : Fin 4) (w : Zp) (hw : InteriorSchauder.InQ c (8 * K) w)
      (hw' : InteriorSchauder.InQ c (8 * K) (w + e4 i)) :
      V i (SFBox.castS w) = InteriorSchauder.Uf η A' i w := (hLocal i w hw hw').2
  have hSteps := InteriorSchauder.walk_inQ hInt (hBox x hx) (hBox x' hx')
  have hAd : InteriorSchauder.WalkIn s (fun w i => ∀ Z : Mat,
      ‖Ad (InteriorSchauder.bondT η A' s i w) Z - Z‖ ≤ η / (4 * a) * ‖Z‖) z l := by
    refine InteriorSchauder.WalkIn.mono (fun w i ⟨hw, hw', hs⟩ Z => ?_) l z hSteps
    change InteriorSchauder.InQ c (8 * K) (w + s i • e4 i) at hw'
    rcases InteriorSchauder.sgnv_cases z z' i with h₁ | h₂ | h₀
    · have he : s i = 1 := h₁
      have hEnd : InteriorSchauder.InQ c (8 * K) (w + e4 i) := by
        simpa only [he, one_smul] using hw'
      simp only [InteriorSchauder.bondT, he, zero_le_one, ite_true]
      have hSize : a * ‖A' i w‖ ≤ 1 / 32 := (hLocal i w hw hEnd).1
      exact InteriorSchauder.norm_Ad_Uf_sub_le' (A := A') (μ := i) ηpos hηa hSize Z
    · have he : s i = -1 := h₂
      have hStart : InteriorSchauder.InQ c (8 * K) (w - e4 i) := by
        simpa only [he, neg_smul, one_smul, ← sub_eq_add_neg] using hw'
      have hEnd : InteriorSchauder.InQ c (8 * K) (w - e4 i + e4 i) := by
        rwa [sub_add_cancel]
      have hNeg : ¬ (0 : ℤ) ≤ -1 := by decide
      rw [InteriorSchauder.bondT, he, ite_eq_right hNeg]
      have hSize : a * ‖A' i (w - e4 i)‖ ≤ 1 / 32 := (hLocal i (w - e4 i) hStart hEnd).1
      exact InteriorSchauder.norm_Ad_Ub_sub_le' (A := A') (μ := i) ηpos hηa hSize Z
    · exact (hs h₀).elim
  have hLen : (l.length : ℝ) * η ≤ a := by
    have hh : (l.length : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show l.length ≤ K by simpa only [l, List.length_map, hγ.2.2] using hd)
    calc
      _ ≤ (K : ℝ) * η := mul_le_mul_of_nonneg_right hh ηpos.le
      _ = _ := by rw [hScale]; dsimp only [a, η]; ring
  have h := InteriorSchauder.transport_path_le η A' s ha ηpos.le l z hLen hAd Z
  rw [← schauder_project_shortest_hol η A V hInt (hBox x hx) (hBox x' hx') hLink, hProj] at h
  simp only [l, List.length_map, hγ.2.2] at h
  have he : (Blocks.d1 x x' : ℝ) * η / a = (Blocks.d1 x x' : ℝ) / aB S y := by
    dsimp only [a, η]
    field_simp [(a0_pos S).ne', (aB_pos S y).ne']
  rwa [he] at h

/-- If the source block meets the inner cube, its scale and its distance
from the center satisfy the bounds used by the local source estimate. -/
theorem retained_schauder_source_near
    (hRM : 4 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y p : Bp S) (x : Fine) (hx : x ∈ schauderCube y 4) (hp : x ∈ block[p]) :
    aB S y ≤ S.L * aB S p ∧ dB S y p ≤ 4 * (S.L : ℝ) * (4 + 2 * S.L) := by
  have hx' : x ∈ schauderCube y (4 + S.L) :=
    hx.trans (Nat.mul_le_mul_right _ (by omega))
  let p' : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have he : p' = p := Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hp)
  have h := retained_schauder_cube_geometry hRM y x hx'
  change S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p'.1 + 1 ∧
    S.toDomSeq.sc p'.1 ≤ S.toDomSeq.sc y.1 + 1 ∧
    dB S y p' ≤ 4 * (S.L : ℝ) * (4 + 2 * S.L) at h
  rw [he] at h
  refine ⟨?_, h.2.2⟩
  unfold aB
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) h.1

set_option maxHeartbeats 2500000 in
-- Short pairs use the source norm at its own scale; longer pairs use the value bound.
/-- The source modulus in the inner cube, with the source's own scale
converted to the output scale. -/
theorem retained_schauder_source_modulus (V : Config N (SequenceAverages.N0 S)) (A : Forms)
    (y p : Bp S) (hTorus : 16 ≤ ellT S.L S.mT) {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V i x = expU (Complex.I • ((a0 S : ℂ) • A i x)))
    (hScale : aB S y ≤ S.L * aB S p) (f : Scalars)
    (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : x ∈ schauderCube y 4) (hx' : x' ∈ schauderCube y 4)
    (hd : Blocks.d1 x x' ≤ K[y]) (hp : IsShortest x x' γ) :
    ‖Ad (V.hol γ) (f x') - f x‖ ≤
      3 * (S.L : ℝ) * (holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => f) + ‖f‖) *
      ((Blocks.d1 x x' : ℝ) / aB S y) ^ β := by
  let τ := (Blocks.d1 x x' : ℝ) / aB S y
  let H := holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => f)
  have hH : 0 ≤ H := holderNorm_nonneg
  have h₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL : (0 : ℝ) ≤ S.L := by positivity
  have hτ : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
  have hτ₁ : τ ≤ 1 := (div_le_one (aB_pos S y)).2 (by unfold aB; exact_mod_cast hd)
  have hτβ : τ ≤ τ^β := InteriorSchauder.le_rpow_self hτ hτ₁ hβ hβ₁
  by_cases he : x = x'
  · subst x'
    have hnil : γ = [] := List.length_eq_zero_iff.mp (hp.2.2.trans (d1_self x))
    simp only [hnil, Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) (add_nonneg hH (norm_nonneg _)))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
  by_cases hs : Blocks.d1 x x' ≤ K[p]
  · have h := norm_sub_le_holderNorm (f := fun (_ : Unit) => f) (U := V) (β := β)
      S.Lpos () he hs hp
    have hr : (Blocks.d1 x x' : ℝ) / aB S p ≤ (S.L : ℝ) * τ := by
      apply (div_le_iff₀ (aB_pos S p)).2
      calc
        _ = τ * aB S y := by dsimp only [τ]; field_simp [(aB_pos S y).ne']
        _ ≤ τ * (S.L * aB S p) := mul_le_mul_of_nonneg_left hScale hτ
        _ = _ := by ring
    have hpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le) hr hβ.le
    rw [Real.mul_rpow hL hτ] at hpow
    have hLp : (S.L : ℝ)^β ≤ S.L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ hβ₁
    refine h.trans ((mul_le_mul_of_nonneg_right (hpow.trans
      (mul_le_mul_of_nonneg_right hLp (Real.rpow_nonneg hτ _))) hH).trans ?_)
    have hM := mul_nonneg hL (norm_nonneg f)
    have hLH := mul_nonneg hL hH
    change (S.L * τ^β) * H ≤ 3 * S.L * (H + ‖f‖) * τ^β
    calc
      _ = (S.L * H) * τ^β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hM, hLH]) (Real.rpow_nonneg hτ _)
  · have hd' : aB S p ≤ (Blocks.d1 x x' : ℝ) := by
      unfold aB
      exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hs))
    have hLτ : 1 ≤ (S.L : ℝ) * τ := by
      dsimp only [τ]
      rw [← mul_div_assoc, le_div_iff₀ (aB_pos S y), one_mul]
      exact hScale.trans (mul_le_mul_of_nonneg_left hd' hL)
    have hLτβ : 1 ≤ (S.L : ℝ) * τ^β :=
      hLτ.trans (mul_le_mul_of_nonneg_left hτβ hL)
    have hTr := retained_schauder_cube_transport V A y hTorus hA x x' γ hx hx' hd hp (f x')
    have hZ : ‖Ad (V.hol γ) (f x') - f x‖ ≤ 3 * ‖f‖ := by
      have hn := (norm_sub_le_norm_sub_add_norm_sub (Ad (V.hol γ) (f x')) (f x') (f x)).trans
        (add_le_add hTr (norm_sub_le _ _))
      change _ ≤ τ * ‖f x'‖ + (‖f x'‖ + ‖f x‖) at hn
      have h₁ := mul_le_mul_of_nonneg_right hτ₁ (norm_nonneg (f x'))
      linarith only [hn, h₁, norm_le_pi_norm f x, norm_le_pi_norm f x']
    refine hZ.trans ?_
    change 3 * ‖f‖ ≤ 3 * S.L * (H + ‖f‖) * τ^β
    calc
      _ ≤ (3 * (H + ‖f‖)) * ((S.L : ℝ) * τ^β) := by
        simpa only [mul_one] using
          (mul_le_mul (show 3 * ‖f‖ ≤ 3 * (H + ‖f‖) by linarith)
            hLτβ (by norm_num) (mul_nonneg (by norm_num) (add_nonneg hH (norm_nonneg f))))
      _ = _ := by ring

end

end CoreLean.WalkLocal
