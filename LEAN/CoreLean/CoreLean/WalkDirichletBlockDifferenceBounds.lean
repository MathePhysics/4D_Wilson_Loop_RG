module

public import CoreLean.WalkDirichletBlockDifference
public import CoreLean.WalkProjDiffRho

@[expose] public section

/-! Quantitative comparison of the retained block inverses near a cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

private theorem one_sub_chiq (q : (WalkBridge.toScales S hM hR).Idx) :
    1 - (chiq hM hR q : Op) = hmulL (fun z => 1 - chiC hM hR (q := q) z) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  change f x - (chiC hM hR (q := q) x : ℂ) • f x =
    ((1 - chiC hM hR (q := q) x : ℝ) : ℂ) • f x
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

open scoped Classical in
-- Compose on the clipped sequence before transferring the cutoffs.
/-- The local far defect gains an exponential factor from the distance
between the inner cutoff and the complement of the outer cutoff. -/
theorem block_inverse_clip_local_far_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {k b δ c : ℝ} (hk : 0 ≤ k) (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let X := blockSiteOp hG T Dl U
    let C := blockSiteInverse hG T Dl U
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    BB (aB T) (dB T) X (nrmD T) (nrmD T) Finset.univ Finset.univ b 4 (δ / 2) →
    BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ k (-4) δ →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ c) →
    BB (aB S) (dB S) (χ * blockDirichletLocalOp hM hR hme heM hD hG U q *
        (1 - χ) * blockDirichletLocalInv hM hR hme heM hD hG U q * J : Op)
      (nrmD S) (nrmD S) (chF hM hR (q := q)) (inF hM hR (q := q))
      (c * (S.L : ℝ) ^ 4 * (b * (k * Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))
      0 (δ / 4) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let X := blockSiteOp hG T Dl U
  let C := blockSiteInverse hG T Dl U
  let χ : Op := chiq hM hR q
  let J : Op := hmulL (inC hM hR (q := q))
  let φ (z : Fine) := 1 - chiC hM hR (q := q) z
  let ψ := inC hM hR (q := q)
  let D₀ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
  intro hX hC hε hsum
  change BB (aB T) (dB T) X (nrmD T) (nrmD T) Finset.univ Finset.univ b 4 (δ / 2) at hX
  change BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ k (-4) δ at hC
  have hn := nrmD_nonneg (N := N) T
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL)
    (by positivity : 0 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hfar :
      ∀ y ∈ Finset.univ.filter (fun y : Bp T => φ y.1 ≠ 0),
        ∀ z ∈ Finset.univ.filter (fun z : Bp T => ψ z.1 ≠ 0), D₀ ≤ dB T y z := by
    intro y hy z hz
    have hd := dF_far_in hM hR hqt (one_sub_chiC_ne hM hR (Finset.mem_filter.mp hy).2)
      (inC_ne hM hR (Finset.mem_filter.mp hz).2)
    exact hd.trans (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) _ _)
  have hcut := BB_hmul_out T (φ := φ) (one_sub_chiC_abs (S := S) hM hR)
    (BB_pre_hmul T (ψ := ψ) (inC_abs (S := S) hM hR) hk hC)
  have hg := BB_gain hn hδ (fun y _ => mul_nonneg hk (zpow_pos (aB_pos T y) _).le) hfar hcut
  have hrate : (1 / 2 : ℝ) * (δ / 2) / 2 = δ / 8 := by ring
  have hpow : (-4 : ℤ).natAbs = 4 := by norm_num
  have hL' : T.L = S.L := rfl
  have hcomp := BB_comp (aB_pos T) (dB_nonneg T)
    (fun x y z => T.dF_triangle x.1 y.1 z.1) hL hε₀ (aB_up T) (aB_dn T) hn hn
    hb (mul_nonneg hk (Real.exp_pos _).le) (by positivity : 0 ≤ δ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [hrate, hpow, Nat.cast_ofNat]; exact hε)
    (by rw [hrate]; exact hsum) hX hg
  rw [show (4 : ℤ) + -4 = 0 by norm_num, hpow, hL',
    show (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 by ring] at hcomp
  have ht := BB_given_of_local hM hR hqt hme heM
    (Top := fun v => X (hmul φ (C v))) (φ := chiC hM hR (q := q)) (ψ := ψ)
    (chiC_near hM hR) (inC_near hM hR) (chiC_abs hM hR) (by positivity) (by positivity) hcomp
  have hXt : blockDirichletLocalOp hM hR hme heM hD hG U q = (show Op from X) := by
    dsimp only [blockDirichletLocalOp]
    exact dite_eq_left hq
  have hCt : blockDirichletLocalInv hM hR hme heM hD hG U q = (show Op from C) := by
    dsimp only [blockDirichletLocalInv]
    exact dite_eq_left hq
  rw [hXt, hCt, one_sub_chiq hM hR q]
  intro f y
  exact ht f y

private theorem BB_comp_half_data (S : SeqDom)
    {L R : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {O J I K : Finset (Bp S)} {bL bR δ c : ℝ} {pL pR : ℤ}
    (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) (hδ : 0 ≤ δ)
    (hε : (pR.natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z)) ≤ c)
    (hL : BBon (aB S) (dB S) L (nrmD S) (nrmD S) O J I bL pL δ)
    (hR : BB (aB S) (dB S) R (nrmD S) (nrmD S) I K bR pR δ) :
    BB (aB S) (dB S) (L ∘ R) (nrmD S) (nrmD S) O K
      (c * (S.L : ℝ) ^ pR.natAbs * (bL * bR)) (pL + pR) (δ / 2) := by
  classical
  have hn := nrmD_nonneg (N := N) S
  have hL₀ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL₀)
    (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  have hrate : (1 / 2 : ℝ) * δ / 2 = δ / 4 := by ring
  have h := BB_comp_on (aB_pos S) (dB_nonneg S)
    (fun x y z => S.dF_triangle x.1 y.1 z.1) hL₀ hε₀ (aB_up S) (aB_dn S) hn hn
    hbL hbR hδ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hrate]) (by rwa [hrate]) hL hR
  rwa [show (1 - 1 / 2 : ℝ) * δ = δ / 2 by ring] at h

private theorem BB_neg_data (S : SeqDom)
    {A : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {O I : Finset (Bp S)} {b δ : ℝ} {p : ℤ}
    (h : BB (aB S) (dB S) A (nrmD S) (nrmD S) O I b p δ) :
    BB (aB S) (dB S) (fun f => -A f) (nrmD S) (nrmD S) O I b p δ := by
  intro f y
  simpa only [nrmD, Pi.neg_apply, norm_neg] using h f y

open scoped Classical in
-- Compose the three defects with the retained inverse, keeping the inner support.
/-- The localized retained inverse difference has an order-minus-four
bound. Both far defects carry an exponential gain, and the middle
defect carries the coefficient of the scalar Green comparison. -/
theorem block_inverse_clip_difference_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {bX bXl bC k bM δ cS cT : ℝ}
    (hbX : 0 ≤ bX) (hbXl : 0 ≤ bXl) (hbC : 0 ≤ bC) (hk : 0 ≤ k)
    (hbM : 0 ≤ bM) (hδ : 0 ≤ δ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let D := S.ef ⁻¹' ΩD
    let X := blockSiteOp hG S D U
    let Xl := blockSiteOp hG T Dl U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let C := blockSiteInverse hG S D U
    let Cl := blockSiteInverse hG T Dl U
    let χ : Op := chiq hM hR q
    let J : Op := hmulL (inC hM hR (q := q))
    let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
    IsUnit (ckern (piB S hG D)
      (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dl)
      (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) X (nrmD S) (nrmD S) Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) Xl (nrmD T) (nrmD T) Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) Cl (nrmD T) (nrmD T) Finset.univ Finset.univ k (-4) δ →
    BBon (aB S) (dB S) (χ * (X - Y) : Op) (nrmD S) (nrmD S) Finset.univ I I bM 4 δ →
    4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4 →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 16 * dB S y z)) ≤ cS) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cT) →
    let D₀ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
    let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (k * Real.exp (-(δ / 2 * D₀))))
    let r₂ := cS * (S.L : ℝ) ^ 4 * (bM * k)
    let r₃ := cS * (S.L : ℝ) ^ 4 * (bX * k)
    BB (aB S) (dB S) (J * (C - (show Op from Cl)) * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q))
      (cS * (bC * r₁) + cS * (bC * r₂) + cS * (bC * r₃) * Real.exp (-(δ / 16 * D₀)))
      (-4) (δ / 8) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let Dl : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let D := S.ef ⁻¹' ΩD
  let X := blockSiteOp hG S D U
  let Xq : Op := blockDirichletLocalOp hM hR hme heM hD hG U q
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let C := blockSiteInverse hG S D U
  let Cq : Op := blockDirichletLocalInv hM hR hme heM hD hG U q
  let χ : Op := chiq hM hR q
  let J : Op := hmulL (inC hM hR (q := q))
  let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
  let D₀ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
  let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (k * Real.exp (-(δ / 2 * D₀))))
  let r₂ := cS * (S.L : ℝ) ^ 4 * (bM * k)
  let r₃ := cS * (S.L : ℝ) ^ 4 * (bX * k)
  let R₁ := χ * Xq * (1 - χ) * Cq * J
  let R₂ := χ * (X - Y) * (χ * Cq * J)
  let R₃ := (1 - χ) * X * (χ * Cq * J)
  let O := Finset.univ.filter (fun y : Bp S => 1 - chiC hM hR (q := q) y.1 ≠ 0)
  let U₀ := inF hM hR (q := q)
  intro hK hKl hX hXl hC hCl hM' hεS hεT hsumS hsumT
  have hn := nrmD_nonneg (N := N) S
  have hd := dB_nonneg S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL)
    (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  have hcS : 0 ≤ cS := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumS ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumT ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hr₁ : 0 ≤ r₁ := by dsimp only [r₁]; positivity
  have hr₂ : 0 ≤ r₂ := by dsimp only [r₂]; positivity
  have hr₃ : 0 ≤ r₃ := by dsimp only [r₃]; positivity
  have hsum (r : ℝ) (hr : δ / 16 ≤ r) (y : Bp S) :
      ∑ z : Bp S, Real.exp (-(r * dB S y z)) ≤ cS := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsumS y)
    exact neg_le_neg (mul_le_mul_of_nonneg_right hr (hd y z))
  have hpow : (-4 : ℤ).natAbs = 4 := by norm_num
  have hε4 : ((-4 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4 := by
    rwa [hpow, Nat.cast_ofNat]
  have hε0 (r : ℝ) (hr : 0 ≤ r) :
      ((0 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ r / 4 := by
    simpa using (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 4))
  have h1 : BB (aB S) (dB S) R₁ (nrmD S) (nrmD S) Finset.univ U₀ r₁ 0 (δ / 4) :=
    BB_out_univ hn (fun y => mul_nonneg hr₁ (zpow_pos (aB_pos S y) _).le)
      (block_inverse_clip_local_far_bound hM hR hme heM hD hG U q hq hk hbXl hδ
        hXl hCl hεT hsumT)
  have hN : BB (aB S) (dB S) (χ * Cq * J : Op) (nrmD S) (nrmD S) I U₀ k (-4) δ :=
    block_inverse_clip_near_bound_from_kernel hM hR hme heM hD hG U q hq hk hδ hCl
  have hm := BB_comp_half_data S hbM hk hδ hε4 (hsum _ (by linarith)) hM' hN
  rw [hpow, show (4 : ℤ) + -4 = 0 by norm_num] at hm
  have h2 : BB (aB S) (dB S) R₂ (nrmD S) (nrmD S) Finset.univ U₀ r₂ 0 (δ / 2) := by
    intro f y
    exact hm f y
  have hout := BB_comp_half_data S hbX hk hδ hε4 (hsum _ (by linarith)) (BBon_of_BB hX I) hN
  rw [hpow, show (4 : ℤ) + -4 = 0 by norm_num] at hout
  have h3 : BB (aB S) (dB S) R₃ (nrmD S) (nrmD S) O U₀ r₃ 0 (δ / 2) := by
    dsimp only [R₃]
    rw [one_sub_chiq hM hR q]
    have hv := BB_hmul_out S (φ := fun z => 1 - chiC hM hR (q := q) z) (one_sub_chiC_abs hM hR) hout
    intro f y
    exact hv f y
  have hC₄ := BB_rate_mono hd hn (fun y _ => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le)
    (by linarith : δ / 4 ≤ δ / 2) hC
  have hJ₄ : BB (aB S) (dB S) (J * C : Op) (nrmD S) (nrmD S) U₀ Finset.univ bC (-4) (δ / 4) := by
    intro f y
    exact (BB_hmul_out S (inC_abs hM hR (q := q)) hC₄) f y
  have hJ₂ : BB (aB S) (dB S) (J * C : Op) (nrmD S) (nrmD S) U₀ Finset.univ bC (-4) (δ / 2) := by
    intro f y
    exact (BB_hmul_out S (inC_abs hM hR (q := q)) hC) f y
  have hP₁ := BB_comp_half_data S hbC hr₁ (by positivity : 0 ≤ δ / 4)
    (hε0 _ (by positivity)) (hsum _ (by linarith)) (BBon_of_BB hJ₄ Finset.univ) h1
  have hP₂ := BB_comp_half_data S hbC hr₂ (by positivity : 0 ≤ δ / 2)
    (hε0 _ (by positivity)) (hsum _ (by linarith)) (BBon_of_BB hJ₂ Finset.univ) h2
  have hfar : ∀ y ∈ U₀, ∀ z ∈ O, D₀ ≤ dB S y z := by
    intro y hy z hz
    unfold dB
    rw [S.dF_comm]
    exact dF_far_in hM hR hqt (one_sub_chiC_ne hM hR (Finset.mem_filter.mp hz).2)
      (inC_ne hM hR (Finset.mem_filter.mp hy).2)
  have hhRate : (1 / 2 : ℝ) * (δ / 2) / 4 = δ / 16 := by ring
  have hP₃ := BB_comp_far (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1)
    hL hε₀ (aB_up S) (aB_dn S) hn hn hbC hr₃ (by positivity : 0 ≤ δ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by
      rw [show (1 / 2 : ℝ) * (δ / 2) / 2 = (δ / 2) / 4 by ring]
      exact hε0 (δ / 2) (by positivity))
    (by rwa [hhRate]) hfar hJ₂ h3
  simp only [Int.natAbs_zero, pow_zero, mul_one, add_zero,
    show δ / 4 / 2 = δ / 8 by ring, show δ / 2 / 2 = δ / 4 by ring] at hP₁ hP₂
  simp only [Int.natAbs_zero, pow_zero, mul_one, add_zero, hhRate,
    show (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 by ring] at hP₃
  have hP₂' := BB_rate_mono hd hn (fun y _ => by have := aB_pos S y; positivity)
    (by linarith : δ / 8 ≤ δ / 4) hP₂
  have hP₃' := BB_rate_mono hd hn (fun y _ => by have := aB_pos S y; positivity)
    (by linarith : δ / 8 ≤ δ / 4) hP₃
  have hinv := block_inverse_clip_difference_inner hM hR hme heM hD hG U q hq hK hKl
  have hCq : Cq = (show Op from blockSiteInverse hG T Dl U) := by
    dsimp only [Cq, blockDirichletLocalInv]
    exact dite_eq_left hq
  have hsumOp : J * (C - Cq) * J = -( -(J * C * R₁) + J * C * R₂ + J * C * R₃) := by
    change J * (C - Cq) * J =
      -(J * C * (-(χ * Xq * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cq * J) at hinv
    -- ring algebra, carried out in a general ring
    have key : ∀ {R : Type} [Ring R] (J C Cq χ Xq X Y : R),
        J * (C - Cq) * J = -(J * C * (-(χ * Xq * (1 - χ)) + χ * (X - Y) * χ + (1 - χ) * X * χ) * Cq * J) →
        J * (C - Cq) * J = -(-(J * C * (χ * Xq * (1 - χ) * Cq * J)) + J * C * (χ * (X - Y) * (χ * Cq * J)) +
          J * C * ((1 - χ) * X * (χ * Cq * J))) := by
      intro R _ J C Cq χ Xq X Y h
      rw [h]
      noncomm_ring
    exact key J C Cq χ Xq X Y hinv
  change BB (aB S) (dB S) (J * (C - (show Op from blockSiteInverse hG T Dl U)) * J : Op)
    (nrmD S) (nrmD S) U₀ U₀
    (cS * (bC * r₁) + cS * (bC * r₂) + cS * (bC * r₃) * Real.exp (-(δ / 16 * D₀))) (-4) (δ / 8)
  rw [← hCq, hsumOp]
  have htri (u v : Form) (y : Bp S) : nrmD S (u + v) y ≤ nrmD S u y + nrmD S v y :=
    norm_add_le _ _
  have hh := BB_neg_data S (BB_add htri hn (BB_add htri hn (BB_neg_data S hP₁) hP₂') hP₃')
  intro f y
  exact hh f y

open scoped Classical in
-- The middle defect only reads retained data inside the outer cutoff.
/-- The middle coefficient of the localized inverse comparison is
obtained from the squared scalar Green difference on the retained data. -/
theorem block_inverse_clip_difference_of_scalar_comparison (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {bX bXl bC k δ cS cT : ℝ}
    (hbX : 0 ≤ bX) (hbXl : 0 ≤ bXl) (hbC : 0 ≤ bC) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (hδM : δ ≤ 7 / 64 * dsf0 S) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let D := S.ef ⁻¹' ΩD
    let X := blockSiteOp hG S D U
    let Xl := blockSiteOp hG T Dl U
    let C := blockSiteInverse hG S D U
    let Cl := blockSiteInverse hG T Dl U
    let J : Op := hmulL (inC hM hR (q := q))
    IsUnit (ckern (piB S hG D)
      (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
        (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dl)
      (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl)
        (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) X (nrmD S) (nrmD S) Finset.univ Finset.univ bX 4 δ →
    BB (aB T) (dB T) Xl (nrmD T) (nrmD T) Finset.univ Finset.univ bXl 4 (δ / 2) →
    BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) (δ / 2) →
    BB (aB T) (dB T) Cl (nrmD T) (nrmD T) Finset.univ Finset.univ k (-4) δ →
    4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4 →
    4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 16 * dB S y z)) ≤ cS) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 8 * dB T y z)) ≤ cT) →
    let D₀ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3
    let r₁ := cT * (S.L : ℝ) ^ 4 * (bXl * (k * Real.exp (-(δ / 2 * D₀))))
    let bM := blockMiddleCoeff S T N α C1 C2
    let r₂ := cS * (S.L : ℝ) ^ 4 * (bM * k)
    let r₃ := cS * (S.L : ℝ) ^ 4 * (bX * k)
    BB (aB S) (dB S) (J * (C - (show Op from Cl)) * J : Op) (nrmD S) (nrmD S)
      (inF hM hR (q := q)) (inF hM hR (q := q))
      (cS * (bC * r₁) + cS * (bC * r₂) + cS * (bC * r₃) * Real.exp (-(δ / 16 * D₀)))
      (-4) (δ / 8) := by
  classical
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let I := Finset.univ.filter (fun y : Bp S => chiC hM hR (q := q) y.1 ≠ 0 ∧ y.1 ∈ BD S D)
  let bM := blockMiddleCoeff S T N α C1 C2
  intro hGinv hLinv hX hXl hC hCl hεS hεT hsumG hsumL
  have hI (z : Bp S) (hz : z ∈ I) : z.1 ∈ BD S D ∧
      dist (S.ef z.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1 := by
    obtain ⟨hχ, hD⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨hD, chiC_near hM hR z.1 hχ⟩
  have hbM : 0 ≤ bM := by
    let d := dsf0 S
    let c := (S.toContSeq).c1 (7 / 16) d
    let p := Cw S N d α C1 C2 / (S.L : ℝ) ^ S.mM
    have hr : 48 * max 0 p * c < 1 := by
      by_cases hp : 0 ≤ p
      · simpa only [max_eq_right hp] using hsmall
      · simp [max_eq_left (le_of_not_ge hp)]
    have hden : 0 < 1 - 48 * max 0 p * c := sub_pos.mpr hr
    have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
    have hcs : 0 ≤ (S.toContSeq).c1 (7 / 64) d := by unfold Summation.ContSeq.c1; positivity
    have hct : 0 ≤ (T.toContSeq).c1 (7 / 16) d := by unfold Summation.ContSeq.c1; positivity
    dsimp only [bM, blockMiddleCoeff]
    positivity
  have hv := block_middle_bound_on hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hcomm q hq hU hWS hWT hcommT hε hsumS hsumT I hI
  have hMid := BBon_rate_mono (dB_nonneg S) (nrmD_nonneg S)
    (fun y _ => mul_nonneg hbM (zpow_pos (aB_pos S y) _).le) hδM hv
  exact block_inverse_clip_difference_bound hM hR hme heM hD hG U q hq hbX hbXl hbC hk hbM hδ
    hGinv hLinv hX hXl hC hCl hMid hεS hεT hsumG hsumL

end WalkLocal
end CoreLean
