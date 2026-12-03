import CoreLean.WalkClippedScalarDerivatives
import CoreLean.WalkScalarDirichletWeightedSeries
import CoreLean.WalkUnits

/-! The forward derivative of the retained scalar walk series. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

noncomputable def scalarGradientCoeff (S : SeqDom) (N : ℕ) (α δ : ℝ) : ℝ :=
  Real.sqrt N * Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α

/-- The coefficient of the differentiated first approximation combines
the derivative of the local Green operator and the derivative of the cutoff. -/
noncomputable def scalarFirstGradientCoeff (S : SeqDom) (N : ℕ) (α δ C₁ : ℝ) : ℝ :=
  max 0 (scalarGradientCoeff S N α δ) +
    ((776 * max C₁ 3 * S.L + 3) * S.L) * max 0 (scalarValueCoeff S N δ)

theorem scalarFirstGradientCoeff_nonneg (S : SeqDom) (N : ℕ) (α δ C₁ : ℝ) :
    0 ≤ scalarFirstGradientCoeff S N α δ C₁ := by
  have h : 0 ≤ max C₁ (3 : ℝ) := le_max_of_le_right (by norm_num)
  unfold scalarFirstGradientCoeff
  positivity

private theorem clipped_frame_gradient_values (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (κ : Fin 4) (f : Site (SequenceAverages.N0 T) → Mat)
    (Λ : Site (SequenceAverages.N0 T) → ℝ) (hΛ : ∀ z, 0 ≤ Λ z)
    (hf : ∀ z ∈ detB T.toDomSeq, ∀ t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, ‖f t‖ ≤ Λ z)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y) :
    ‖Dfw 1 U κ (Gp' T.toDomSeq U (Wf T U) D f) x‖ ≤
      scalarGradientCoeff T N α δ * (T.L : ℝ) ^ T.toDomSeq.sc y *
        ∑ z ∈ detB T.toDomSeq, Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z := by
  classical
  have hv := Gp_clip_ker_Dfw T D U F.field F.gauge F.unitary F.estimate F.inverse_cov hbond
    κ f ⟨y, hy⟩
  refine (norm_le_nrmB _ ⟨y, hy⟩ hx).trans (hv.trans ?_)
  unfold scalarGradientCoeff
  rw [← Finset.sum_coe_sort (detB T.toDomSeq)
    (fun z => Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z)]
  have hCg := (consts_nonneg (N := N) F.estimate).2
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (nrmB_le_of (hΛ z.1) (hf z.1 z.2)) (Real.exp_pos _).le

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

set_option maxHeartbeats 4100000 in
-- Both terms of the cutoff product rule have one power of the output spacing.
/-- Differentiating one summand of the scalar first approximation
preserves the exponential profile and gains one inverse spacing. -/
theorem clipped_scalar_first_factor_Dfw (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x)) (κ : Fin 4) (x : Fine)
    (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let h := hWDir S hM hR hD q
    ‖Dfw 1 U κ (hmul h (Gp' T.toDomSeq U (Wf T U) D (hmul h f))) x‖ ≤
      (scalarFirstGradientCoeff S N α δ C₁ * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        ∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let G : Op := Gp' T.toDomSeq U (Wf T U) D
  let a := (S.L : ℝ) ^ S.toDomSeq.sc x
  let A := scalarValueCoeff S N δ
  let B := scalarGradientCoeff S N α δ
  let C := 776 * max C₁ 3 * S.L + 3
  let K := C * S.L
  let W := ∑ z ∈ ptsQ hM hR (q := q),
    Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z
  have hδ := F.estimate.hδ0.le
  have hL : T.L = S.L := rfl
  have hc (T₀ : SeqDom) : T₀.toContSeq.L = T₀.L := rfl
  have hA : scalarValueCoeff T N δ = A := by
    simp only [A, scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, hL]
  have hB : scalarGradientCoeff T N α δ = B := by
    simp only [B, scalarGradientCoeff, Cg, Cd, SFBounds.C2, CTh, CF, Csc,
      Summation.ContSeq.c1, hc, hL]
  obtain ⟨hCv, hCg⟩ := consts_nonneg (N := N) F.estimate
  have hA₀ : 0 ≤ A := by rw [← hA]; unfold scalarValueCoeff; positivity
  have hB₀ : 0 ≤ B := by rw [← hB]; unfold scalarGradientCoeff; positivity
  have hW : 0 ≤ W := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hν₀ z)
  have hv : ‖G (hmul h f) x‖ ≤ (A * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) * W :=
    clipped_scalar_cube_profile hM hR hme heM hD hq hδ hA₀ 2 G
      (fun u Λ h₀ h₁ y t hy ht => by
        have hh := clipped_frame_values T D U F hy ht u Λ h₀ h₁
        rwa [hA] at hh) f ν hν₀ hν x hx
  have hg : ‖Dfw 1 U κ (G (hmul h f)) x‖ ≤ B * a * W := by
    have hh := clipped_scalar_cube_profile hM hR hme heM hD hq hδ hB₀ 1
      (fun u => Dfw 1 U κ (G u))
      (fun u Λ h₀ h₁ y t hy ht => by
        have hd := clipped_frame_gradient_values T D U F hbond κ u Λ h₀ h₁ hy ht
        rw [one_mul]
        rwa [hB] at hd) f ν hν₀ hν x hx
    simpa only [one_mul, a, W] using hh
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hC : 0 ≤ C := by
    have h₀ : (0 : ℝ) ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
    dsimp only [C]
    positivity
  have hη := eta_pos (k := S.k) S.Lpos
  have hL₀ : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hM₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL₁
  have hsc := sc_le_of_near hM hR hqt (hx.trans (by linarith [sM_pos (S := S) q.1]))
  have haL : a ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    change (S.L : ℝ) ^ S.toDomSeq.sc x ≤ _
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL₁ hsc
  have hsM : (WalkBridge.toScales S hM hR).s q.1 =
      ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    show sM S q.1 = _
    unfold sM sp
    push_cast
    ring
  have hδh : |h (x + unit _ κ) - h x| * a ≤ K := by
    have h₀ := (dir_cutoff_first hM hR hD hC₁ hLip q x κ).1
    change |h (x + unit _ κ) - h x| ≤ C / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k at h₀
    rw [hsM] at h₀
    calc
      _ ≤ (C / (((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k) *
            eta S.L S.k) * ((S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ)) := by gcongr
      _ = K / (S.L : ℝ) ^ S.mM := by
        dsimp only [K]
        field_simp
      _ ≤ K := div_le_self (by dsimp only [K]; positivity) hM₁
  have hhs := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S (x + unit _ κ))
  have hshift : h (x + unit _ κ) ∈ Set.Icc (0 : ℝ) 1 := hhs
  have hterm₁ : ‖(h (x + unit _ κ) : ℂ) • Dfw 1 U κ (G (hmul h f)) x‖ ≤ B * a * W := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hshift.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hshift.2).trans hg
  have hterm₂ : ‖((h (x + unit _ κ) - h x : ℝ) : ℂ) • G (hmul h f) x‖ ≤ (K * A) * a * W := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
    have ha₂ : (S.L : ℝ) ^ (2 * S.toDomSeq.sc x) = a * a := by
      dsimp only [a]
      rw [two_mul, pow_add]
    rw [ha₂]
    calc
      _ = (|h (x + unit _ κ) - h x| * a) * (A * a * W) := by ring
      _ ≤ K * (A * a * W) := mul_le_mul_of_nonneg_right hδh (by positivity)
      _ = _ := by ring
  change ‖Dfw 1 U κ (hmul h (G (hmul h f))) x‖ ≤ _
  rw [Dfw_hmul]
  refine (norm_add_le _ _).trans ((add_le_add hterm₁ hterm₂).trans ?_)
  change B * a * W + (K * A) * a * W ≤ scalarFirstGradientCoeff S N α δ C₁ * a * W
  unfold scalarFirstGradientCoeff
  rw [show max 0 (scalarGradientCoeff S N α δ) = B from max_eq_right hB₀,
    show max 0 (scalarValueCoeff S N δ) = A from max_eq_right hA₀]
  dsimp only [K, C]
  apply le_of_eq
  ring

set_option maxHeartbeats 3300000 in
-- The cube and given sequences are identified on the fine stencil.
/-- Summing the differentiated cube terms costs at most the number of
retained cutoffs that meet the output block or a nearest neighbor. -/
theorem scalar_first_approx_Dfw_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {c : ℝ} (hc : 0 ≤ c) (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (hsumν : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) *
      ν z.1) ≤ c * ν y.1) (κ : Fin 4) (x : Fine) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    ‖Dfw 1 U κ (WalksG.G0 H G f) x‖ ≤
      48 * (scalarFirstGradientCoeff S N α (dsf0 S) C₁ * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        c * ν (bc S.toDomSeq x) := by
  classical
  dsimp only
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let b := scalarFirstGradientCoeff S N α (dsf0 S) C₁ * (S.L : ℝ) ^ S.toDomSeq.sc x
  let v := b * c * ν y.1
  have hb : 0 ≤ b := mul_nonneg (scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C₁)
    (by positivity)
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg hb hc) (hν₀ y.1)
  have he (q : (WalkBridge.toScales S hM hR).Idx) :
      ‖Dfw 1 U κ ((H q * G q * H q) f) x‖ ≤ if y ∈ ptsB hM hR q then v else 0 := by
    let h := hWDir S hM hR hD q
    change ‖Dfw 1 U κ (hmul h (G q (hmul h f))) x‖ ≤ _
    by_cases hactive : ∃ w, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0
    · obtain ⟨w, hwx, hw⟩ := hactive
      have hq : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra hh
        exact hw (by simp [h, hWDir, Domains.hpu, hh])
      let hqt := inD_of_inDdir S hM hR hD hq
      have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
        ⟨y.2, x, rfl, w, hwx, dir_cutoff_ne_zero hM hR hD hw⟩
      have hyB : y ∈ ptsB hM hR q := (mem_ptsB hM hR).mpr hyQ
      rw [ite_eq_left hyB]
      have hnear := near_of_ptsQ hM hR hqt hM3 hyQ (x := x) rfl
      have hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
        linarith [sM_pos (S := S) q.1]
      let T := cubeT hM hR hqt hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      have hg : G q = Gp' T.toDomSeq U (Wf T U) D := by
        simp only [G, scalarCubeOp, dite_eq_left hq]
        rfl
      obtain ⟨F, hbond⟩ := hframe q hq
      rw [hg]
      refine (clipped_scalar_first_factor_Dfw hM hR hme heM hD U hq F hbond hC₁ hLip
        f ν hν₀ hν κ x hx).trans ?_
      change b * (∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z)) *
        ν z) ≤ v
      dsimp only [v]
      rw [sum_ptsQ_eq hM hR, mul_assoc b c]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg (Real.exp_pos _).le (hν₀ z.1))).trans (hsumν y)) hb
    · have h₀ : h x = 0 := not_not.mp fun hh =>
        hactive ⟨x, by rw [dinf_self'' S]; omega, hh⟩
      have h₁ : h (x + unit _ κ) = 0 := not_not.mp fun hh =>
        hactive ⟨_, SFBounds.dinf_add_unit' S x κ, hh⟩
      rw [Dfw_hmul]
      simp only [h₀, h₁, sub_zero, Complex.ofReal_zero, zero_smul, add_zero, norm_zero]
      split_ifs
      · exact hv
      · exact le_rfl
  change ‖Dfw 1 U κ (WalksG.G0 H G f) x‖ ≤ _
  rw [← DfwL_apply S U κ, WalksG.G0, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  simp only [DfwL_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => he q).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by
    exact_mod_cast card_ptsB_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hcount hv).trans (le_of_eq (by dsimp only [v, b, y]; ring))

/-- A forward difference of the global clipped scalar Green operator
preserves the exponential profile with one power of the output spacing. -/
theorem scalar_dirichlet_green_gradient_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))
    (κ : Fin 4) (x : Fine) :
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    ‖Dfw 1 U κ (Gp' S.toDomSeq U (Wf S U) (S.ef ⁻¹' ΩD) f) x‖ ≤
      (48 * (scalarFirstGradientCoeff S N α (dsf0 S) C1 * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        c * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r) := by
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (hsum_inst S hsum ⟨bc S.toDomSeq x, bc_mem_detB S x⟩)
  simpa only [DfwL_apply] using
    (scalar_dirichlet_green_profile_of_first_approx hM hR hme heM hD U
      hM3 hC10 hC1 hC20 hC2 hsum (fun q hq => ⟨(hframe q hq).choose⟩)
      hK hsmall hσ₀ hσ y₀ f hm hf (DfwL S U κ) x
      (fun μ ν h₀ h₁ h₂ => by
        simpa only [DfwL_apply] using scalar_first_approx_Dfw_profile hM hR hme heM hD U
          hM3 hC10 hC1 hframe hc μ ν h₀ h₁ h₂ κ x))

/-- The Lie-algebra projection commutes with the forward difference. -/
theorem block_scalar_green_Dfw_le (T : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hGK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (f : Site (SequenceAverages.N0 T) → Mat) (κ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) :
    ‖Dfw 1 U κ (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f) x‖ ≤
      SequenceAverages.a0 T ^ 2 * Real.sqrt N *
        ‖Dfw 1 U κ (Gp' T.toDomSeq U (Wf T U) D f) x‖ := by
  let g := Gp' T.toDomSeq U (Wf T U) D f
  let a : ℂ := (SequenceAverages.a0 T : ℝ)
  rw [Gp_eq T hG U D hcomm hGK]
  change ‖Dd true U κ (a ^ 2 • piF0 hG Set.univ g) x‖ ≤ _
  rw [Dd_smul' true U κ, Dd_comm_pi (S := T) hG U hU]
  have he : piF0 hG Set.univ (Dd true U κ g) x = piProj hG (Dd true U κ g x) := by
    change (Set.univ : Set (Site (SequenceAverages.N0 T))).indicator
      (fun t => piProj hG (Dd true U κ g t)) x = _
    exact Set.indicator_of_mem (Set.mem_univ x) _
  change ‖a ^ 2 • piF0 hG Set.univ (Dd true U κ g) x‖ ≤ _
  rw [he, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (SequenceAverages.a0_pos T).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) (by positivity)

set_option maxHeartbeats 2500000 in
-- The invertibility proof identifies the compressed inverse with the physical one.
/-- The physical scalar Dirichlet propagator inherits the global
forward-gradient bound from the retained walk series. -/
theorem block_scalar_green_gradient_profile {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {α C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ 7 / 16 * dsf0 S)
    (y₀ : Fine) (f : Form) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))
    (κ : Fin 4) (x : Fine) :
    let D := S.ef ⁻¹' ΩD
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    IsUnit (ckern (piF0 hG D) (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1)) ∧
    ‖Dfw 1 U κ (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D f) x‖ ≤
      SequenceAverages.a0 S ^ 2 * Real.sqrt N *
        ((48 * (scalarFirstGradientCoeff S N α (dsf0 S) C1 * (S.L : ℝ) ^ S.toDomSeq.sc x) *
        c * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) y₀)))) / (1 - r)) := by
  dsimp only
  let D := S.ef ⁻¹' ΩD
  have hRn := scalar_remainder_cubes_norm_lt_one hM hR hme heM hD U hM3 hC10 hC1 hC20
    hC2 hsum (fun q hq => ⟨(hframe q hq).choose⟩) hsmall
  have hGK := (scalar_series_cubes hM hR hme heM hD U hK hRn).1
  refine ⟨Gp_exists_dir S hG U D hcomm hGK, ?_⟩
  have hval := scalar_dirichlet_green_gradient_profile hM hR hme heM hD U hM3 hC10 hC1 hC20
    hC2 hsum hframe hK hsmall hσ₀ hσ y₀ f hm hf κ x
  exact (block_scalar_green_Dfw_le S hG U D hU hcomm hGK f κ x).trans
    (mul_le_mul_of_nonneg_left hval (by positivity))

end WalkLocal
end CoreLean
