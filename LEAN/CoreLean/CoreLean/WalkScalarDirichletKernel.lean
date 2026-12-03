import CoreLean.WalkScalarDirichletFrame
import CoreLean.WalkBlockCoinc

/-! Pointwise exponential estimates for the clipped scalar walk factors. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The uniform value coefficient of the scalar small-field estimate in
the operator norm. -/
noncomputable def scalarValueCoeff (T : SeqDom) (N : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)

/-- Scalar value estimates transferred from a unitary local gauge. The
source bounds are measured on the blocks of the local sequence. -/
theorem clipped_frame_values (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y)
    (f : Site (SequenceAverages.N0 T) → Mat) (ν : Site (SequenceAverages.N0 T) → ℝ)
    (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ detB T.toDomSeq, ∀ t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, ‖f t‖ ≤ ν z) :
    ‖Gp' T.toDomSeq U (Wf T U) D f x‖ ≤
      (scalarValueCoeff T N δ * (T.L : ℝ) ^ (2 * T.toDomSeq.sc y)) *
        ∑ z ∈ detB T.toDomSeq, Real.exp (-(7 / 8 * δ * T.dF y z)) * ν z := by
  let lam := SFCov.AdL0 T (fun v => (F.gauge v)⁻¹) f
  have hb : ∀ z ∈ detB T.toDomSeq, ∀ t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z,
      hs (lam t) ≤ ν z := fun z hz t ht => by
    change hs (Ad (F.gauge t)⁻¹ (f t)) ≤ ν z
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary t))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hν z hz t ht)
  rw [F.inverse_cov]
  change ‖Ad (F.gauge x)
    (Gp' T.toDomSeq (cfgX (truncD T D F.field)) (Wf T (cfgX (truncD T D F.field))) D lam x)‖ ≤ _
  rw [SupportCont.opNorm_Ad_unitary (F.unitary x)]
  have hv := values_frame F.estimate hy hx lam ν hν₀ hb
  refine hv.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by unfold scalarValueCoeff; ring

/-- A source on one block gives the local scalar value bound for the
actual Green operator of the frame. -/
theorem clipped_frame_block_values (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) {α δ : ℝ} (F : ClippedScalarFrame T D U α δ)
    (y' : Site (SequenceAverages.N0 T)) (hy' : y' ∈ detB T.toDomSeq)
    (f : Site (SequenceAverages.N0 T) → Mat) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ t, ‖f t‖ ≤ m) (hsupp : ∀ t, bc T.toDomSeq t ≠ y' → f t = 0)
    (x : Site (SequenceAverages.N0 T)) :
    ‖Gp' T.toDomSeq U (Wf T U) D f x‖ ≤
      (scalarValueCoeff T N δ * (T.L : ℝ) ^ (2 * T.toDomSeq.sc x)) *
        (m * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq x) y'))) := by
  classical
  let ν (z : Site (SequenceAverages.N0 T)) := if z = y' then m else 0
  have hν₀ (z : Site (SequenceAverages.N0 T)) : 0 ≤ ν z := by
    dsimp only [ν]
    split_ifs
    · exact hm
    · exact le_rfl
  have hν (z : Site (SequenceAverages.N0 T)) (hz : z ∈ detB T.toDomSeq)
      (t : Site (SequenceAverages.N0 T)) (ht : t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z) :
      ‖f t‖ ≤ ν z := by
    by_cases he : z = y'
    · simpa only [ν, ite_eq_left he] using hf t
    · have hh : bc T.toDomSeq t ≠ y' :=
        fun h => he ((bc_of_mem_blk T.toDomSeq hz ht).symm.trans h)
      simp only [hsupp t hh, norm_zero, ν, ite_eq_right he, le_refl]
  have hvalue := clipped_frame_values T D U F (bc_mem_detB T x) (mem_blk_bc T x)
    f ν hν₀ hν
  refine hvalue.trans (le_of_eq ?_)
  rw [sc_bc, Finset.sum_eq_single_of_mem y' hy' (fun z _ hz => by simp [ν, hz])]
  simp only [ν, ite_eq_left rfl] <;> ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat

set_option maxHeartbeats 3600000 in
-- The source cutoff identifies the local blocks with the given sequence.
/-- Transfer a local scalar kernel acting on a cutoff source to a profile
on the determining blocks of the given sequence. -/
theorem clipped_scalar_cube_profile
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {δ A : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A) (p : ℕ) (Fq : Form → Form)
    (hker : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ (u : Form) (Λ : Fine → ℝ), (∀ z, 0 ≤ Λ z) →
        (∀ z ∈ detB T.toDomSeq, ∀ t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, ‖u t‖ ≤ Λ z) →
        ∀ {y x : Fine}, y ∈ detB T.toDomSeq → x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y →
          ‖Fq u x‖ ≤ (A * (T.L : ℝ) ^ (p * T.toDomSeq.sc y)) *
              ∑ z ∈ detB T.toDomSeq, Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z)
    (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x)) (x : Fine)
    (hx : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1) :
    ‖Fq (hmul (hWDir S hM hR hD q) f) x‖ ≤
      (A * (S.L : ℝ) ^ (p * S.toDomSeq.sc x)) *
        ∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z := by
  classical
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let y := bc S.toDomSeq x
  have hmem (z : Fine) : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
  have hs := sM_pos (S := S) q.1
  have hsc (z : Fine) (hz : h z ≠ 0) : T.toDomSeq.sc z = S.toDomSeq.sc z := by
    have hd := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz)
    exact sc_near_eq hM hR hqt hme heM (by linarith)
  have hbc (z : Fine) (hz : h z ≠ 0) : bc T.toDomSeq z = bc S.toDomSeq z := by
    unfold bc
    rw [hsc z hz]
    rfl
  have hscx : T.toDomSeq.sc x = S.toDomSeq.sc x := sc_near_eq hM hR hqt hme heM hx
  have hbEq : bc T.toDomSeq x = (y : Site (SequenceAverages.N0 T)) := by
    unfold bc y
    rw [hscx]
    rfl
  have hyT : (y : Site (SequenceAverages.N0 T)) ∈ detB T.toDomSeq :=
    hbEq ▸ bc_mem_detB T x
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by
    have hh := mem_blk_bc T x
    rwa [hbEq] at hh
  have hysc : T.toDomSeq.sc y = S.toDomSeq.sc x :=
    (congrArg T.toDomSeq.sc hbEq).symm.trans ((sc_bc T.toDomSeq x).trans hscx)
  let Λ (z : Fine) := if z ∈ ptsQ hM hR (q := q) then ν z else 0
  have hΛ (z : Fine) : 0 ≤ Λ z := by
    dsimp only [Λ]
    split_ifs
    · exact hν₀ z
    · exact le_rfl
  have hsrc (z : Fine) (hz : z ∈ detB T.toDomSeq) (t : Fine)
      (ht : t ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z) : ‖hmul h f t‖ ≤ Λ z := by
    by_cases h0 : h t = 0
    · simpa [hmul, h0] using hΛ z
    · have hbt : bc S.toDomSeq t = z :=
        (hbc t h0).symm.trans (bc_of_mem_blk T.toDomSeq hz ht)
      have hzS : z ∈ detB S.toDomSeq := hbt ▸ bc_mem_detB S t
      have hzQ : z ∈ ptsQ hM hR (q := q) :=
        Finset.mem_filter.mpr ⟨hzS, t, hbt, t, by rw [dinf_self'' S]; omega,
          dir_cutoff_ne_zero hM hR hD h0⟩
      rw [show Λ z = ν z from ite_eq_left hzQ]
      change ‖(h t : ℂ) • f t‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmem t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hmem t).2).trans (hbt ▸ hν t)
  have hG := hker (hmul h f) Λ hΛ hsrc hyT hxT
  have hpow : (T.L : ℝ) ^ (p * T.toDomSeq.sc y) = (S.L : ℝ) ^ (p * S.toDomSeq.sc x) := by
    rw [hysc]
  refine hG.trans ?_
  rw [hpow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let Fset : Finset Fine := detB T.toDomSeq
  change (∑ z ∈ Fset, Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z) ≤
    ∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z
  have hsum := sum_conv (S := S) Fset (ptsQ hM hR (q := q)) 1 zero_le_one
    (fun z => Real.exp (-(7 / 8 * δ * T.dF y z)))
    (fun z => Real.exp (-(7 / 8 * δ * S.dF y z))) ν hν₀
    (fun z => (Real.exp_pos _).le) (fun z _ => Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left
        (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y z) (by positivity))))
  simpa only [Λ, one_mul] using hsum

set_option maxHeartbeats 3600000 in
-- The cutoffs make the block centres in the two sequences agree wherever used.
/-- Pointwise bound for a summand of the first scalar approximation with
the clipped local Green operator and the retained cutoff. -/
theorem clipped_scalar_first_factor (U : Config N (SequenceAverages.N0 S))
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ : ℝ}
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x)) (x : Fine)
    (hx : hWDir S hM hR hD q x ≠ 0) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir (S := S) hM hR hme heM hD q
    let h := hWDir S hM hR hD q
    ‖hmul h (Gp' T.toDomSeq U (Wf T U) D (hmul h f)) x‖ ≤
      (scalarValueCoeff S N δ * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) *
        ∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  have hδ := F.estimate.hδ0.le
  have hCeq : scalarValueCoeff T N δ = scalarValueCoeff S N δ := by
    have hL : T.L = S.L := rfl
    have hc (T₀ : SeqDom) : T₀.toContSeq.L = T₀.L := rfl
    simp only [scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, hL]
  have hcoef : 0 ≤ scalarValueCoeff S N δ := by
    rw [← hCeq]
    have := (consts_nonneg (N := N) F.estimate).1
    unfold scalarValueCoeff
    positivity
  have hs := sM_pos (S := S) q.1
  have hd := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hx)
  have hnear : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by linarith
  have hG := clipped_scalar_cube_profile hM hR hme heM hD hq hδ hcoef 2
    (Gp' T.toDomSeq U (Wf T U) D)
    (fun u Λ h0 h1 y x hy hx => by
      have hh := clipped_frame_values T D U F hy hx u Λ h0 h1
      rwa [hCeq] at hh) f ν hν₀ hν x hnear
  have hm : h x ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
  change ‖(h x : ℂ) • Gp' T.toDomSeq U (Wf T U) D (hmul h f) x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans hG

set_option maxHeartbeats 2200000 in
-- The local inverse is converted through the dependent cube sequence.
/-- The first scalar approximation maps a source profile to the same
profile times the square of the spacing at the output. -/
theorem scalar_first_approx_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α : ℝ}
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    {c : ℝ} (hc : 0 ≤ c) (f : Form) (ν : Fine → ℝ) (hν₀ : ∀ z, 0 ≤ ν z)
    (hν : ∀ x, ‖f x‖ ≤ ν (bc S.toDomSeq x))
    (hsumν : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * ν z.1) ≤
      c * ν y.1) (x : Fine) :
    let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
    let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
      (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
    ‖WalksG.G0 H G f x‖ ≤
      48 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)) *
        c * ν (bc S.toDomSeq x) := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := hCDir S hM hR hD
  let G : (WalkBridge.toScales S hM hR).Idx → Module.End ℂ Form := fun q => cinv
    (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let b := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)
  let v := b * c * ν y.1
  have hb : 0 ≤ b := mul_nonneg (le_max_left _ _) (by positivity)
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg hb hc) (hν₀ y.1)
  have he (q : (WalkBridge.toScales S hM hR).Idx) :
      ‖(H q * G q * H q) f x‖ ≤ if y ∈ ptsB hM hR q then v else 0 := by
    by_cases hx : hWDir S hM hR hD q x = 0
    · change ‖(hWDir S hM hR hD q x : ℂ) • G q (H q f) x‖ ≤ _
      rw [hx, Complex.ofReal_zero, zero_smul, norm_zero]
      split_ifs
      · exact hv
      · exact le_rfl
    · have hq : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra h
        exact hx (by simp [hWDir, Domains.hpu, h])
      have hyQ : y.1 ∈ ptsQ hM hR (q := q) :=
        Finset.mem_filter.mpr ⟨y.2, x, rfl, x, by rw [dinf_self'' S]; omega,
          dir_cutoff_ne_zero hM hR hD hx⟩
      have hyB : y ∈ ptsB hM hR q := (mem_ptsB hM hR).mpr hyQ
      obtain ⟨F⟩ := hframe q hq
      rw [ite_eq_left hyB]
      change ‖hmul (hWDir S hM hR hD q) (G q (hmul (hWDir S hM hR hD q) f)) x‖ ≤ v
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      have hg : G q = Gp' T.toDomSeq U (Wf T U) D := by
        simp only [G, scalarCubeOp, dite_eq_left hq]
        rfl
      rw [hg]
      refine (clipped_scalar_first_factor hM hR hme heM hD U hq F f ν hν₀ hν x hx).trans ?_
      have hs₀ : 0 ≤ ∑ z ∈ ptsQ hM hR (q := q),
          Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z)) * ν z :=
        Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hν₀ z)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right (0 : ℝ) (scalarValueCoeff S N (dsf0 S)))
        (by positivity : 0 ≤ (S.L : ℝ) ^ (2 * S.toDomSeq.sc x))) hs₀).trans ?_
      change b * (∑ z ∈ ptsQ hM hR (q := q), Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z)) * ν z) ≤ v
      dsimp only [v]
      rw [sum_ptsQ_eq hM hR, mul_assoc b c]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun z _ _ => mul_nonneg (Real.exp_pos _).le (hν₀ z.1))).trans (hsumν y)) hb
  change ‖WalksG.G0 H G f x‖ ≤ _
  rw [WalksG.G0, LinearMap.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => he q).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by
    exact_mod_cast card_ptsB_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hcount hv).trans (le_of_eq (by dsimp only [v, b, y]; ring))

end WalkLocal
end CoreLean
