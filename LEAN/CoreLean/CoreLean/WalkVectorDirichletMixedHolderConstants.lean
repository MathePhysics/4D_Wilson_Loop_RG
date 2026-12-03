import CoreLean.WalkVectorDirichletHolderMixedCutoff

/-! Uniform local mixed Hölder coefficients on an interior exponent interval. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFLocal SFBounds LocalLaplacian Transports
open scoped Matrix.Norms.L2Operator

theorem continuousOn_ksfb (CN : ℝ) :
    ContinuousOn (Ksfb CN) (Set.Ioo (0 : ℝ) 1) := by
  have hb : ContinuousOn (fun β : ℝ => 8 / β) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.div continuous_id.continuousOn (fun β h => (Set.mem_Ioo.mp h).1.ne')
  have h₁ (c : ℝ) : ContinuousOn (fun β : ℝ => c / (1 - β)) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.sub continuous_id.continuousOn)
      (fun β h => (sub_pos.mpr (Set.mem_Ioo.mp h).2).ne')
  have hCS : ContinuousOn CoreLean.CS (Set.Ioo (0 : ℝ) 1) := by
    unfold CoreLean.CS
    exact continuousOn_const.mul (hb.add (h₁ 12))
  have hCS' : ContinuousOn CoreLean.CS' (Set.Ioo (0 : ℝ) 1) := by
    unfold CoreLean.CS'
    exact continuousOn_const.add (h₁ 4)
  have hKH : ContinuousOn KH (Set.Ioo (0 : ℝ) 1) := by
    unfold KH
    exact (continuousOn_const.mul hCS').add continuousOn_const
  have hKD : ContinuousOn KD (Set.Ioo (0 : ℝ) 1) := by
    unfold KD
    exact ((continuousOn_const.mul hCS).add (continuousOn_const.mul hCS')).add continuousOn_const
  unfold Ksfb
  exact (continuousOn_const.mul hKH).mul hKD

set_option maxHeartbeats 2000000 in
/-- On a compact exponent interval inside (0, 1), the mixed local
coefficient is bounded uniformly for bounded field strengths and
bounded Green constants. -/
theorem exists_mixed_holder_coefficient_bound (b d : Bool) (S : SeqDom)
    (N : ℕ) (ρ A C β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : β₂ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α s β : ℝ, 0 ≤ α → α ≤ A → |s| ≤ C → β₁ ≤ β → β ≤ β₂ →
      2 * |mixedOutputHolderCoefficient b S α *
        (Real.sqrt N * K2g S ρ s (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) α β)| *
        mixedSourceHolderCoefficient d S ρ α 2 (1 + 12 * S.L * α + 2) ≤ B := by
  let I := Set.Icc (0 : ℝ) A ×ˢ (Set.Icc (-C) C ×ˢ Set.Icc β₁ β₂)
  let CN := 864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8
  let F (x : ℝ × ℝ × ℝ) :=
    2 * |mixedOutputHolderCoefficient b S x.1 * (Real.sqrt N * K2g S ρ x.2.1 CN x.1 x.2.2)| *
      mixedSourceHolderCoefficient d S ρ x.1 2 (1 + 12 * S.L * x.1 + 2)
  have hβ : ContinuousOn (fun x : ℝ × ℝ × ℝ => x.2.2) I :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hβM : Set.MapsTo (fun x : ℝ × ℝ × ℝ => x.2.2) I (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨hβ₁.trans_le hx.2.2.1, hx.2.2.2.trans_lt hβ₂⟩
  have hβMin : ContinuousOn (fun x : ℝ × ℝ × ℝ => min x.2.2 (1 / 2)) I :=
    (continuous_min.comp ((continuous_snd.comp continuous_snd).prodMk
      continuous_const)).continuousOn
  have hβMinM :
      Set.MapsTo (fun x : ℝ × ℝ × ℝ => min x.2.2 (1 / 2)) I (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨lt_min (hβM hx).1 (by norm_num), (min_le_left _ _).trans_lt (hβM hx).2⟩
  have hKβ : ContinuousOn (fun x : ℝ × ℝ × ℝ => Ksfb CN x.2.2) I :=
    (continuousOn_ksfb CN).comp hβ hβM
  have hKMin : ContinuousOn (fun x : ℝ × ℝ × ℝ => Ksfb CN (min x.2.2 (1 / 2))) I :=
    (continuousOn_ksfb CN).comp hβMin hβMinM
  have hTh : ContinuousOn (fun x : ℝ × ℝ × ℝ => CTh S ρ x.2.1) I := by
    unfold CTh
    fun_prop
  have h₂ : ContinuousOn (fun x : ℝ × ℝ × ℝ => SFBounds.C2 S ρ x.2.1 CN) I := by
    unfold SFBounds.C2
    exact continuousOn_const.add (continuousOn_const.mul hTh)
  have hK : ContinuousOn (fun x : ℝ × ℝ × ℝ => K2g S ρ x.2.1 CN x.1 x.2.2) I := by
    unfold K2g
    fun_prop
  have hO : ContinuousOn (fun x : ℝ × ℝ × ℝ => mixedOutputHolderCoefficient b S x.1) I := by
    cases b <;> simp only [mixedOutputHolderCoefficient, Bool.false_eq_true, ite_false, ite_true] <;>
      fun_prop
  have hS : ContinuousOn (fun x : ℝ × ℝ × ℝ =>
      mixedSourceHolderCoefficient d S ρ x.1 2 (1 + 12 * S.L * x.1 + 2)) I := by
    cases d <;> simp only [mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false, ite_true, Lw] <;>
      fun_prop
  have hF : ContinuousOn F I :=
    (continuousOn_const.mul (hO.mul (continuousOn_const.mul hK)).abs).mul hS
  have hI : IsCompact I := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨K, hMax⟩ := hI.bddAbove_image hF
  refine ⟨max 0 K, le_max_left _ _, ?_⟩
  intro α s β hα hαA hs hβL hβR
  have hx : (α, s, β) ∈ I := ⟨⟨hα, hαA⟩, abs_le.mp hs, ⟨hβL, hβR⟩⟩
  exact (hMax (Set.mem_image_of_mem F hx)).trans (le_max_right _ _)

/-- A Lipschitz test cutoff which is one on the inner three quarters of
an enlarged block and is admissible at every exponent up to one. -/
theorem exists_block_holder_plateau (S : SeqDom) (y : Bp S) :
    ∃ ζ : Site (SequenceAverages.N0 S) → ℝ,
      (∀ x, (Blocks.dinf x y.1 : ℝ) ≤ 3 / 4 * aB S y → ζ x = 1) ∧
      ∀ β : ℝ, β ≤ 1 → BlockHolderCutoff S y β ζ 1 4 := by
  let a := aB S y
  let g (x : Site (SequenceAverages.N0 S)) : ℝ := 4 * (1 - (Blocks.dinf x y.1 : ℝ) / a)
  let ζ (x : Site (SequenceAverages.N0 S)) := min 1 (max 0 (g x))
  have ha : 0 < a := aB_pos S y
  refine ⟨ζ, ?_, ?_⟩
  · intro x hx
    have h : (Blocks.dinf x y.1 : ℝ) / a ≤ 3 / 4 := (div_le_iff₀ ha).mpr hx
    exact min_eq_left ((show 1 ≤ g x by dsimp only [g]; linarith only [h]).trans (le_max_right _ _))
  intro β hβ
  constructor
  · intro x hx
    have hx' : a ≤ (Blocks.dinf x y.1 : ℝ) := by dsimp only [a, aB]; exact_mod_cast hx
    have h := (le_div_iff₀ ha).mpr (show 1 * a ≤ (Blocks.dinf x y.1 : ℝ) by simpa using hx')
    have h' : g x ≤ 0 := by dsimp only [g]; linarith only [h]
    simp only [ζ, max_eq_left h', min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  · intro x
    have h : 0 ≤ ζ x := le_min zero_le_one (le_max_left _ _)
    rw [abs_of_nonneg h]
    exact min_le_left _ _
  · intro x x' hdist
    let t := (Blocks.d1 x x' : ℝ) / a
    have ht₀ : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) ha.le
    by_cases he : x = x'
    · subst x'
      rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht₀ _)
    have ht : 0 < t := div_pos (by exact_mod_cast Transports.d1_pos he) ha
    have ht₁ : t ≤ 1 := (div_le_one ha).mpr (by dsimp only [a, aB]; exact_mod_cast hdist)
    have hlip : LipschitzWith 1 (fun u : ℝ => min 1 (max 0 u)) :=
      (LipschitzWith.id.const_max 0).const_min 1
    have hClamp : |ζ x' - ζ x| ≤ |g x' - g x| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul (g x') (g x)
    have h₁ : (Blocks.dinf x' y.1 : ℝ) ≤ Blocks.dinf x y.1 + Blocks.d1 x x' := by
      exact_mod_cast (Blocks.dinf_triangle x' x y.1).trans
        (by rw [Blocks.dinf_comm x' x, add_comm]; exact Nat.add_le_add_left (Blocks.dinf_le_d1 x x') _)
    have h₂ : (Blocks.dinf x y.1 : ℝ) ≤ Blocks.dinf x' y.1 + Blocks.d1 x x' := by
      exact_mod_cast (Blocks.dinf_triangle x x' y.1).trans
        (by rw [add_comm]; exact Nat.add_le_add_left (Blocks.dinf_le_d1 x x') _)
    have hAbs : |(Blocks.dinf x y.1 : ℝ) - Blocks.dinf x' y.1| ≤ Blocks.d1 x x' :=
      abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
    have hg : |g x' - g x| ≤ 4 * t := by
      rw [show g x' - g x = 4 * (((Blocks.dinf x y.1 : ℝ) - Blocks.dinf x' y.1) / a) by
        dsimp only [g]; rw [sub_div]; ring, abs_mul, abs_div, abs_of_pos ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAbs ha.le) (by norm_num)
    refine hClamp.trans (hg.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht ht₁ hβ

private theorem block_center_radius_le_half (S : SeqDom) (x : Site (SequenceAverages.N0 S)) :
    let z : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    (Blocks.dinf x z.1 : ℝ) ≤ aB S z / 2 := by
  let z : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let j := S.toDomSeq.sc x
  change (Blocks.dinf x (Blocks.cen S.L j x) : ℝ) ≤ aB S z / 2
  have h₀ : Blocks.dinf x (Blocks.cen S.L j x) ≤ Blocks.half S.L j :=
    Finset.sup_le fun ν _ => Blocks.cd_sub_cen1_le S.L_odd j (x ν)
  have hHalf : (2 : ℝ) * Blocks.half S.L j + 1 = (S.L : ℝ) ^ j := by
    exact_mod_cast Blocks.two_half_add_one S.L_odd j
  have h₁ : (Blocks.dinf x (Blocks.cen S.L j x) : ℝ) ≤ Blocks.half S.L j := by exact_mod_cast h₀
  have h₂ : aB S z = (S.L : ℝ) ^ j := by dsimp only [aB, z]; rw [sc_bc]
  rw [h₂]
  linarith only [hHalf, h₁]

/-- A short transported pair meeting the output support lies in the
plateau of the block of one of its sites. Its center stays within a
uniform weighted distance of the original center. -/
theorem block_holder_plateau_cover (S : SeqDom) (y : Bp S)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (x x' : Site (SequenceAverages.N0 S)) (hne : x ≠ x')
    (hy : (Blocks.dinf x' y.1 : ℝ) < aB S y)
    (hNear : (Blocks.d1 x x' : ℝ) ≤ aB S y / (4 * S.L)) :
    let z : Bp S := ⟨bc S.toDomSeq x', bc_mem_detB S x'⟩
    aB S y / S.L ≤ aB S z ∧ dB S y z ≤ 8 * S.L + 2 ∧
      1 ≤ S.toDomSeq.sc z.1 ∧ Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc z.1 ∧
      (Blocks.dinf x z.1 : ℝ) ≤ 3 / 4 * aB S z ∧
      (Blocks.dinf x' z.1 : ℝ) ≤ 3 / 4 * aB S z := by
  dsimp only
  let z : Bp S := ⟨bc S.toDomSeq x', bc_mem_detB S x'⟩
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hay := aB_pos S y
  have haz := aB_pos S z
  have h2 : (Blocks.dinf x' y.1 : ℝ) < 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by
    change _ < 2 * aB S y
    linarith only [hy, hay]
  have hSc := sc_cube_ge S hRM h2
  have hScZ : S.toDomSeq.sc z.1 = S.toDomSeq.sc x' := sc_bc S.toDomSeq x'
  have hSpacing : aB S y / S.L ≤ aB S z := by
    apply (div_le_iff₀ hL₀).mpr
    change (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (S.L : ℝ) ^ S.toDomSeq.sc z.1 * S.L
    rw [← pow_succ, hScZ]
    exact pow_le_pow_right₀ hL hSc
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have he := mul_nonneg hL₀.le (sub_nonneg.mpr hL)
    nlinarith only [hRM, he, hL]
  have hdist : dB S y z ≤ 8 * S.L + 2 := by
    exact (S.dF_triangle y.1 x' z.1).trans
      (add_le_add (dF_cube_le S hRM' h2) (dF_bc_le S x'))
  have hStep : (Blocks.d1 x x' : ℝ) ≤ aB S z / 4 := by
    have he : aB S y / (4 * S.L) = (aB S y / S.L) / 4 := by ring
    rw [he] at hNear
    exact hNear.trans (div_le_div_of_nonneg_right hSpacing (by norm_num))
  have hPositive : 1 ≤ S.toDomSeq.sc z.1 := by
    by_contra! h
    have hzero : S.toDomSeq.sc z.1 = 0 := by omega
    have hOne : aB S z = 1 := by simp [aB, hzero]
    have hStep₁ : (1 : ℝ) ≤ Blocks.d1 x x' := by
      exact_mod_cast (Transports.d1_pos hne)
    rw [hOne] at hStep
    linarith only [hStep, hStep₁]
  have hRadius : (Blocks.dinf x' z.1 : ℝ) ≤ aB S z / 2 := block_center_radius_le_half S x'
  have hRadius' : (Blocks.dinf x z.1 : ℝ) ≤ 3 / 4 * aB S z := by
    have hTri : (Blocks.dinf x z.1 : ℝ) ≤ Blocks.dinf x x' + Blocks.dinf x' z.1 := by
      exact_mod_cast Blocks.dinf_triangle x x' z.1
    have h₁ : (Blocks.dinf x x' : ℝ) ≤ Blocks.d1 x x' := by
      exact_mod_cast Blocks.dinf_le_d1 x x'
    linarith only [hTri, h₁, hStep, hRadius]
  have hStep' : (Blocks.d1 x x' : ℝ) ≤ aB S z := by linarith only [hStep, haz]
  refine ⟨hSpacing, hdist, hPositive, ?_, hRadius', by linarith only [hRadius, haz]⟩
  dsimp only [aB] at hStep'
  exact_mod_cast hStep'

set_option maxHeartbeats 4000000 in
/-- A larger-exponent cutoff estimate gives the corresponding estimate
at every smaller nonnegative exponent, including zero. -/
theorem block_holder_cutoff_weaken_of_near_bounds {N : ℕ} (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (y p : Bp S)
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    {β β' H Γ σ : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (hβ' : β' ≤ 1)
    (hH : 0 ≤ H) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hTransport : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      (Blocks.dinf x' y.1 : ℝ) < aB S y → ‖Ad (U.hol γ) (f x')‖ ≤ Γ * ‖f x'‖)
    (hStrong : ∀ (z : Bp S), dB S y z ≤ 8 * S.L + 2 →
      ∀ (w : Site (SequenceAverages.N0 S) → ℝ),
      BlockHolderCutoff S z β' w 1 4 →
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
          H * Real.exp (-(σ * dB S z p))) ∧
      ∀ x, ‖(w x : ℂ) • f x‖ ≤ H * Real.exp (-(σ * dB S z p)))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let B := H * Real.exp (σ * (8 * S.L + 2)) * Real.exp (-(σ * dB S y p))
    let D := 4 * (S.L : ℝ) * (Γ + 1) + S.L + 1
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • f x) ≤
      D * (Z₀ + Zβ) * B ∧ ∀ x, ‖(ζ x : ℂ) • f x‖ ≤ Z₀ * B := by
  dsimp only
  let B := H * Real.exp (σ * (8 * S.L + 2)) * Real.exp (-(σ * dB S y p))
  let D := 4 * (S.L : ℝ) * (Γ + 1) + S.L + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL
  have hβ₁ := hββ'.trans hβ'
  have hβ'₀ := hβ.trans hββ'
  have ha := aB_pos S y
  have hR : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have he := mul_nonneg hL₀.le (sub_nonneg.mpr hL)
    nlinarith only [hRM, he, hL]
  have hE (z : Bp S) (hz : dB S y z ≤ 8 * S.L + 2) :
      H * Real.exp (-(σ * dB S z p)) ≤ B := by
    have hTri : dB S y p ≤ dB S y z + dB S z p := S.dF_triangle _ _ _
    have he := mul_le_mul_of_nonneg_left (hTri.trans (add_le_add hz le_rfl)) hσ
    dsimp only [B]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) hH
  have hPoint (x : Site (SequenceAverages.N0 S)) (hx : (Blocks.dinf x y.1 : ℝ) < 2 * aB S y) :
      ‖f x‖ ≤ B := by
    let z : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    obtain ⟨w, hPlateau, hw⟩ := exists_block_holder_plateau S z
    have hp : w x = 1 := hPlateau x ((block_center_radius_le_half S x).trans
      (by have := aB_pos S z; linarith))
    have hdz : dB S y z ≤ 8 * S.L + 2 :=
      (S.dF_triangle y.1 x z.1).trans (add_le_add (dF_cube_le S hR hx) (dF_bc_le S x))
    have h := (hStrong z hdz w (hw β' hβ')).2 x
    rw [hp, Complex.ofReal_one, one_smul] at h
    exact h.trans (hE z hdz)
  have hSupp (x : Site (SequenceAverages.N0 S)) (hx : ζ x ≠ 0) :
      (Blocks.dinf x y.1 : ℝ) < aB S y := by
    have h := lt_of_not_ge (fun hn => hx (hζ.supported x hn))
    dsimp only [aB]
    exact_mod_cast h
  have hCut (x : Site (SequenceAverages.N0 S)) : ‖(ζ x : ℂ) • f x‖ ≤ Z₀ * B := by
    by_cases hx : ζ x = 0
    · rw [hx, Complex.ofReal_zero, zero_smul, norm_zero]
      positivity
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hζ.norm_le x) (hPoint x (by linarith only [hSupp x hx, ha]))
      (norm_nonneg _) hZ₀
  refine ⟨(holderNorm_le_iff (show 0 ≤ D * (Z₀ + Zβ) * B by positivity)).2 ?_, hCut⟩
  intro _ x x' γ hne hd hγ
  let t := (Blocks.d1 x x' : ℝ) / aB S y
  let W := t ^ (-β)
  have ht : 0 < t := div_pos (by exact_mod_cast d1_pos hne) ha
  have ht₁ : t ≤ 1 := (div_le_one ha).mpr (by dsimp only [aB]; exact_mod_cast hd)
  have hW : 0 ≤ W := (Real.rpow_pos_of_pos ht _).le
  have hInv : W * t ^ β = 1 := by
    dsimp only [W]
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  change W * ‖Ad (U.hol γ) ((ζ x' : ℂ) • f x') - (ζ x : ℂ) • f x‖ ≤ D * (Z₀ + Zβ) * B
  have hD₀ : 0 ≤ 4 * (S.L : ℝ) * (Γ + 1) := by positivity
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    linarith only [hD₀, hL]
  by_cases hz' : ζ x' = 0
  · have hZero : Ad (U.hol γ) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [Ad]
    rw [hz', Complex.ofReal_zero, zero_smul, hZero, zero_sub, norm_neg]
    by_cases hz : ζ x = 0
    · rw [hz, Complex.ofReal_zero, zero_smul, norm_zero, mul_zero]
      positivity
    have hζdiff := hζ.modulus x x' hd
    rw [hz', zero_sub, abs_neg] at hζdiff
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ W * ((Zβ * t ^ β) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hζdiff
          (hPoint x (by linarith only [hSupp x hz, ha])) (norm_nonneg _) (by positivity)) hW
      _ = Zβ * B := by rw [show W * (Zβ * t ^ β * B) = (W * t ^ β) * (Zβ * B) by ring, hInv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left hZ₀).trans (le_mul_of_one_le_left (add_nonneg hZ₀ hZβ) hD₁)) hB
  have hy := hSupp x' hz'
  have hPoint' := hPoint x' (by linarith only [hy, ha])
  have hLoc : (Blocks.dinf x y.1 : ℝ) < 2 * aB S y := by
    have h₁ : (Blocks.dinf x y.1 : ℝ) ≤ Blocks.dinf x x' + Blocks.dinf x' y.1 := by
      exact_mod_cast Blocks.dinf_triangle x x' y.1
    have h₂ : (Blocks.dinf x x' : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast Blocks.dinf_le_d1 x x'
    have h₃ : (Blocks.d1 x x' : ℝ) ≤ aB S y := by dsimp only [aB]; exact_mod_cast hd
    linarith only [h₁, h₂, h₃, hy]
  have hPoint₀ := hPoint x hLoc
  have hPair : W * ‖Ad (U.hol γ) (f x') - f x‖ ≤ (D - 1) * B := by
    by_cases hNear : (Blocks.d1 x x' : ℝ) ≤ aB S y / (4 * S.L)
    · let z : Bp S := ⟨bc S.toDomSeq x', bc_mem_detB S x'⟩
      obtain ⟨haZ, hdZ, hPos, hStep, hxZ, hxZ'⟩ := block_holder_plateau_cover S y hRM x x' hne hy hNear
      obtain ⟨w, hPlateau, hw⟩ := exists_block_holder_plateau S z
      have hc := le_holderNorm (L := S.L) (j := S.toDomSeq.sc z.1) (U := U) (β := β')
        (f := fun (_ : Unit) z => (w z : ℂ) • f z) () hne hStep hγ
      have hStrong0 := hc.trans ((hStrong z hdZ w (hw β' hβ')).1 hPos)
      rw [hPlateau x hxZ, hPlateau x' hxZ', Complex.ofReal_one, one_smul, one_smul] at hStrong0
      let u := (Blocks.d1 x x' : ℝ) / aB S z
      have hu : 0 < u := div_pos (by exact_mod_cast d1_pos hne) (aB_pos S z)
      change u ^ (-β') * ‖Ad (U.hol γ) (f x') - f x‖ ≤ _ at hStrong0
      have hRaw : ‖Ad (U.hol γ) (f x') - f x‖ ≤ u ^ β' * B := by
        have he := mul_le_mul_of_nonneg_left (hStrong0.trans (hE z hdZ))
          (Real.rpow_pos_of_pos hu β').le
        rw [← mul_assoc, ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, one_mul] at he
        exact he
      have huT : u ≤ (S.L : ℝ) * t := by
        have hd0 : (0 : ℝ) ≤ Blocks.d1 x x' := Nat.cast_nonneg _
        calc
          _ ≤ (Blocks.d1 x x' : ℝ) / (aB S y / S.L) :=
            div_le_div_of_nonneg_left hd0 (div_pos ha hL₀) haZ
          _ = _ := by dsimp only [t]; rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      have huPow : u ^ β' ≤ (S.L : ℝ) * t ^ β := by
        calc
          _ ≤ ((S.L : ℝ) * t) ^ β' := Real.rpow_le_rpow hu.le huT hβ'₀
          _ = (S.L : ℝ) ^ β' * t ^ β' := Real.mul_rpow hL₀.le ht.le
          _ ≤ _ := mul_le_mul (by simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le hL hβ')
              (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hββ') (by positivity) hL₀.le
      calc
        _ ≤ W * (((S.L : ℝ) * t ^ β) * B) :=
          mul_le_mul_of_nonneg_left (hRaw.trans (mul_le_mul_of_nonneg_right huPow hB)) hW
        _ = S.L * B := by rw [show W * ((S.L : ℝ) * t ^ β * B) = (W * t ^ β) * ((S.L : ℝ) * B) by ring, hInv, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith only [hD₀]) hB
    · have htLower : (4 * (S.L : ℝ))⁻¹ ≤ t := by
        rw [inv_eq_one_div, le_div_iff₀ ha, one_div_mul_eq_div]
        exact (lt_of_not_ge hNear).le
      have htW : W ≤ 4 * (S.L : ℝ) := by
        calc
          _ ≤ t ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (neg_le_neg hβ₁)
          _ = t⁻¹ := by rw [Real.rpow_neg ht.le, Real.rpow_one]
          _ ≤ _ := by
            have h := inv_anti₀ (by positivity : 0 < (4 * (S.L : ℝ))⁻¹) htLower
            simpa using h
      have hh := (norm_sub_le _ _).trans
        (add_le_add ((hTransport x x' γ hd hγ hy).trans (mul_le_mul_of_nonneg_left hPoint' hΓ))
          hPoint₀)
      refine (mul_le_mul htW hh (norm_nonneg _) (by positivity)).trans ?_
      dsimp only [D]
      have he : 0 ≤ (S.L : ℝ) * B := by positivity
      nlinarith only [he]
  have hsplit : Ad (U.hol γ) ((ζ x' : ℂ) • f x') - (ζ x : ℂ) • f x =
      (ζ x' : ℂ) • (Ad (U.hol γ) (f x') - f x) + ((ζ x' - ζ x : ℝ) : ℂ) • f x := by
    rw [Ad_smul, Complex.ofReal_sub]
    module
  rw [hsplit]
  calc
    _ ≤ W * (|ζ x'| * ‖Ad (U.hol γ) (f x') - f x‖ + |ζ x' - ζ x| * ‖f x‖) := by
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) hW
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ = |ζ x'| * (W * ‖Ad (U.hol γ) (f x') - f x‖) + W * |ζ x' - ζ x| * ‖f x‖ := by ring
    _ ≤ Z₀ * ((D - 1) * B) + Zβ * B := by
      apply add_le_add
      · exact mul_le_mul (hζ.norm_le x') hPair (by positivity) hZ₀
      · have h := mul_le_mul_of_nonneg_left (hζ.modulus x x' hd) hW
        rw [show W * (Zβ * t ^ β) = (W * t ^ β) * Zβ by ring, hInv, one_mul] at h
        exact mul_le_mul h hPoint₀ (norm_nonneg _) hZβ
    _ ≤ _ := by
      nlinarith only [mul_nonneg hZ₀ hB, mul_nonneg (sub_nonneg.mpr hD₁) (mul_nonneg hZβ hB)]

/-- The cutoff estimate when the stronger bounds are available at all
determining blocks. -/
theorem block_holder_cutoff_weaken {N : ℕ} (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (y p : Bp S)
    (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    {β β' H Γ σ : ℝ} (hβ : 0 ≤ β) (hββ' : β ≤ β') (hβ' : β' ≤ 1)
    (hH : 0 ≤ H) (hΓ : 0 ≤ Γ) (hσ : 0 ≤ σ)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hTransport : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      (Blocks.dinf x' y.1 : ℝ) < aB S y → ‖Ad (U.hol γ) (f x')‖ ≤ Γ * ‖f x'‖)
    (hStrong : ∀ (z : Bp S) (w : Site (SequenceAverages.N0 S) → ℝ),
      BlockHolderCutoff S z β' w 1 4 →
      (1 ≤ S.toDomSeq.sc z.1 →
        holderNorm S.L (S.toDomSeq.sc z.1) U β' (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
          H * Real.exp (-(σ * dB S z p))) ∧
      ∀ x, ‖(w x : ℂ) • f x‖ ≤ H * Real.exp (-(σ * dB S z p)))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    let B := H * Real.exp (σ * (8 * S.L + 2)) * Real.exp (-(σ * dB S y p))
    let D := 4 * (S.L : ℝ) * (Γ + 1) + S.L + 1
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • f x) ≤
      D * (Z₀ + Zβ) * B ∧ ∀ x, ‖(ζ x : ℂ) • f x‖ ≤ Z₀ * B :=
  block_holder_cutoff_weaken_of_near_bounds S U y p f hβ hββ' hβ' hH hΓ hσ hRM hTransport
    (fun z _ => hStrong z) ζ hZ₀ hZβ hζ

end WalkLocal
end CoreLean
