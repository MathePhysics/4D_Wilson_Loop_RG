import CoreLean.WalkVectorDirichletMixedL2

/-! Geometry and cutoff estimates for the mixed Hilbert–Schmidt norm
of an active vector walk cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks
  WalkBridge SmallFieldDecay BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
set_option quotPrecheck false in
local notation "block(" T "," y ")" =>
  (Blk (T).toDomSeq ((T).toDomSeq.sc y) y : Set (Site (SequenceAverages.N0 T)))

set_option maxHeartbeats 1900000 in
-- The block spacing ratio uses part of the kernel decay.
/-- The geometric hypotheses in the mixed cutoff estimate follow from the
block distance and its summability. A single lattice shift needs only
blocks in a fixed weighted-distance ball about the source. -/
theorem clipped_vector_mixed_cutoff_l2_of_summability
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ρ σ C c : ℝ} (hσ : 0 ≤ σ)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ)
    (hC : 0 ≤ C) (hP : ClippedVectorL2Kernel S U P ρ C)
    (y y' : Bp S)
    (hsum : ∑ i : Bp S, Real.exp (-(σ * S.dF y'.1 i.1)) ≤ c)
    (ν κ : Fin 4) (h g : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {m Ch H : ℝ} (hCh : 1 ≤ Ch)
    (hm : ∀ x, |h (x + sh true ν) - h x| ≤ m)
    (hm' : ∀ x, |h (x + sh false κ) - h x| ≤ m)
    (hsize : m * (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ Ch)
    (hH : 0 ≤ H) (hg : IsWt block(S, y.1) g H)
    (J : Forms) (hJ : SuppIn block(S, y'.1) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let a := SequenceAverages.a0 S
    let E := Real.exp (σ * (8 * S.L + 2))
    n2 (HL g (vectorDfw (a : ℂ) U ν (HL h (P (HL h (vectorDbw (a : ℂ) U κ J)))))) ≤
      6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
        Real.exp (-(σ * S.dF y.1 y'.1)) * n2 J) := by
  classical
  let R := 8 * (S.L : ℝ) + 2
  let E := Real.exp (σ * R)
  let I := Finset.univ.filter (fun i : Bp S => S.dF y'.1 i.1 ≤ R)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hσ hR)
  have hε : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL) (by positivity)
  have hσρ : σ ≤ ρ := by linarith only [hRate, hε]
  have hcover (x : Fine) (hx : x + sh false κ ∈ block(S, y'.1)) :
      ∃ i ∈ I, x ∈ block(S, i.1) := by
    let w := x - unit (SequenceAverages.N0 S) κ
    have hw : w ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 := by
      have he : x + sh false κ = w := (sub_eq_add_neg _ _).symm
      rw [he] at hx
      exact hx
    have hxw : Blocks.dinf x w ≤ 1 := by
      have hn := SFBounds.dinf_add_unit' S w κ
      simpa only [w, sub_add_cancel] using hn
    have hd := dinf_lt_of_blk S hw
    have hxR : (Blocks.dinf x y'.1 : ℝ) ≤ 1 + (Blocks.dinf w y'.1 : ℝ) := by
      exact_mod_cast (Blocks.dinf_triangle x w y'.1).trans (Nat.add_le_add_right hxw _)
    have hu : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y'.1 := one_le_pow₀ hL
    have hdy := dF_cube_le (S := S) hRM (y := y'.1) (z := x) (by linarith only [hd, hxR, hu])
    have hp := dF_bc_le (S := S) x
    have ht := S.dF_triangle y'.1 x (bc S.toDomSeq x)
    refine ⟨⟨bc S.toDomSeq x, bc_mem_detB S x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      mem_blk_bc S x⟩
    dsimp only [R]
    linarith only [hdy, hp, ht]
  have hCard : (I.card : ℝ) ≤ E * c := by
    calc
      _ = ∑ _i ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ I, E * Real.exp (-(σ * S.dF y'.1 i.1)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hid := (Finset.mem_filter.mp hi).2
        rw [show E = Real.exp (σ * R) from rfl, ← Real.exp_add]
        apply Real.one_le_exp
        linarith only [mul_le_mul_of_nonneg_left hid hσ]
      _ = E * ∑ i ∈ I, Real.exp (-(σ * S.dF y'.1 i.1)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun i _ _ => Real.exp_nonneg _)).trans hsum) (Real.exp_nonneg _)
  have hc : 1 ≤ c := by
    have hs := Finset.single_le_sum (f := fun i : Bp S => Real.exp (-(σ * S.dF y'.1 i.1)))
      (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ y')
    simp only [S.dF_self, mul_zero, neg_zero, Real.exp_zero] at hs
    exact hs.trans hsum
  have hnear (i : Bp S) (hi : i ∈ I) :
      (S.L : ℝ) ^ S.toDomSeq.sc i.1 * Real.exp (-(ρ * S.dF y.1 i.1)) ≤
        (S.L * E) * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (-(σ * S.dF y.1 y'.1)) := by
    let d := S.dF y.1 i.1
    let δ := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let u := (S.L : ℝ) ^ S.toDomSeq.sc y.1
    have hdist : S.dF y.1 y'.1 ≤ d + R := by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [S.dF_comm y'.1 i.1] at hi'
      exact (S.dF_triangle y.1 i.1 y'.1).trans (add_le_add le_rfl hi')
    have hpow := (pow_sc_le_dF S y.1 i.1).1
    calc
      _ ≤ (S.L * u * Real.exp (δ * d)) * Real.exp (-(ρ * d)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (S.L * u) * Real.exp (δ * d - ρ * d) := by
        rw [mul_assoc (S.L * u), ← Real.exp_add, sub_eq_add_neg]
      _ ≤ (S.L * u) * Real.exp (σ * R - σ * S.dF y.1 y'.1) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp only [u]; positivity)
        linarith only [mul_le_mul_of_nonneg_right (show σ + δ ≤ ρ from hRate) (S.dF_nonneg y.1 i.1),
          mul_le_mul_of_nonneg_left hdist hσ]
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; dsimp only [E, u]; ring
  exact clipped_vector_mixed_cutoff_l2 U P hσρ hC hP y y' ν κ h g hh I hcover hCh
    (one_le_mul_of_one_le_of_one_le hL hE) (one_le_mul_of_one_le_of_one_le hE hc) hCard hm hm' hsize
    hnear hH hg J hJ htransport

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

set_option maxHeartbeats 2400000 in
-- The differentiated output cutoff can be nonzero only on the nearest-neighbour stencil.
/-- The mixed physical (L^2) estimate for an active retained walk factor.
The actual partition-of-unity cutoff satisfies the scale bound at all
output blocks where the differentiated factor can be nonzero. -/
theorem vector_dirichlet_factor_mixed_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {Ccut : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x y, |prof x - prof y| ≤ Ccut * |x - y|)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {ρ σ C c : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (ν κ : Fin 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let a := SequenceAverages.a0 S
    let E := Real.exp (σ * (8 * S.L + 2))
    let Ch := max 1 ((776 * max Ccut 3 * S.L + 3) * S.L)
    2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ →
    ClippedVectorL2Kernel T U P ρ C →
    ∀ (y y' : Bp T), (∑ i : Bp T, Real.exp (-(σ * T.dF y'.1 i.1)) ≤ c) →
    ∀ (g : Fine → ℝ) {H : ℝ}, 0 ≤ H → IsWt block(T, y.1) g H →
    ∀ (J : Forms), SuppIn block(T, y'.1) J →
    (∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) →
    n2 (HL g (vectorDfw (a : ℂ) U ν (HL h (P (HL h (vectorDbw (a : ℂ) U κ J)))))) ≤
      6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
        Real.exp (-(σ * T.dF y.1 y'.1)) * n2 J) := by
  classical
  dsimp only
  intro hRM hRate hP y y' hc g H hH hg J hJ htransport
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let a := SequenceAverages.a0 S
  let s := sM S q.1
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let E := Real.exp (σ * (8 * S.L + 2))
  let Ch := max 1 (k * S.L)
  let v := P (HL h (vectorDbw (a : ℂ) U κ J))
  let yy : Bp T := y
  let pp : Bp T := y'
  let UT : Config N (SequenceAverages.N0 T) := U
  let PT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := P
  have hs : 0 < s := sM_pos (S := S) q.1
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hCh : 1 ≤ Ch := le_max_left _ _
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  change n2 (HL g (vectorDfw (a : ℂ) U ν (HL h v))) ≤
    6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
      Real.exp (-(σ * T.dF yy.1 pp.1)) * n2 J)
  by_cases htouch : ∃ x ∈ block(T, yy.1), ∃ w : Fine, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0
  · obtain ⟨x, hx, w, hwx, hw⟩ := htouch
    have hQ : bc S.toDomSeq x ∈ ptsQ hM hR (q := q) :=
      Finset.mem_filter.mpr
        ⟨bc_mem_detB S x, x, rfl, w, hwx, dir_cutoff_ne_zero hM hR hD hw⟩
    have hnear : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * s := by
      have h := near_of_ptsQ hM hR hqt hM3 hQ (x := x) rfl
      linarith only [h, hs]
    have hsc : T.toDomSeq.sc yy.1 ≤ (q.1 : ℕ) + 1 := by
      rw [← sc_of_mem_blk T yy.2 hx, sc_near_eq hM hR hqt hme heM hnear]
      exact sc_le_of_near hM hR hqt (x := x) (hnear.trans (by linarith only [hs]))
    have hRatio : a * (S.L : ℝ) ^ T.toDomSeq.sc yy.1 / s ≤ (S.L : ℝ) := by
      have hsEq : s = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * a := by
        dsimp only [s, sM, sp, a]
        change _ = _ * _ * eta S.L S.k
        push_cast
        ring
      have hM₁ : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL
      have hu := pow_le_pow_right₀ hL hsc
      refine (div_le_iff₀ hs).mpr ?_
      rw [hsEq, pow_succ] at *
      have hp := mul_le_mul_of_nonneg_left hu ha.le
      have hh := mul_le_mul_of_nonneg_right hM₁
        (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * a)
      nlinarith only [hp, hh]
    have hsize : (k / s * a) * (T.L : ℝ) ^ T.toDomSeq.sc yy.1 ≤ Ch := by
      have h := mul_le_mul_of_nonneg_left hRatio hk
      refine (le_of_eq ?_).trans (h.trans (le_max_right _ _))
      change (k / s * a) * (S.L : ℝ) ^ T.toDomSeq.sc yy.1 = k * _
      ring
    have hm (t : Fine) (b : Bool) (i : Fin 4) : |h (t + sh b i) - h t| ≤ k / s * a :=
      dir_cutoff_signed_first hM hR hD hCcut hLip q t b i
    have hh (t : Fine) : |h t| ≤ 1 := by
      have hb := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S t)
      exact (abs_of_nonneg hb.1).trans_le hb.2
    exact clipped_vector_mixed_cutoff_l2_of_summability UT PT hRM hσ hRate hC hP yy pp hc
      ν κ h g hh hCh (fun t => hm t true ν) (fun t => hm t false κ) hsize hH hg J hJ htransport
  · have hz : HL g (vectorDfw (a : ℂ) U ν (HL h v)) = 0 := by
      funext i x
      by_cases hx : x ∈ block(T, yy.1)
      · have h0 : h x = 0 :=
          Classical.not_not.mp fun h0 => htouch ⟨x, hx, x, by rw [dinf_self'' S]; omega, h0⟩
        have h1 : h (x + unit _ ν) = 0 := Classical.not_not.mp fun h1 =>
          htouch ⟨x, hx, _, SFBounds.dinf_add_unit' S x ν, h1⟩
        simp only [HL_apply, hmul, vectorDfw_apply, Dfw, h0, h1, Complex.ofReal_zero, zero_smul,
          show Ad (U ν x) (0 : Matrix (Fin N) (Fin N) ℂ) = 0 by simp [Ad], sub_zero, smul_zero, Pi.zero_apply]
      · simp only [HL_apply, hmul, hg.1 x hx, Complex.ofReal_zero, zero_smul, Pi.zero_apply]
    rw [hz, n2_zero]
    have hc₀ : 0 ≤ c := (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _).trans hc
    have hn := n2_nonneg J
    dsimp only [E]
    positivity

/-- The mixed cutoff factor bound on two blocks of the original sequence.
The cutoff is zero on the differentiated stencil of any output block
outside the cube's determining set. -/
theorem vector_dirichlet_factor_mixed_l2_original
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {Ccut : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x y, |prof x - prof y| ≤ Ccut * |x - y|)
    (q : (WalkBridge.toScales S hM hR).Idx)
    {ρ σ C c : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ν κ : Fin 4)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C ∧
      ∀ p : Bp T, ∑ i : Bp T, Real.exp (-(σ * T.dF p.1 i.1)) ≤ c)
    (y p : Bp S) (g : Fine → ℝ) {H : ℝ} (hH : 0 ≤ H) (hg : IsWt block(S, y.1) g H)
    (J : Forms) (hJ : SuppIn block(S, p.1) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let a := SequenceAverages.a0 S
    let E := Real.exp (σ * (8 * S.L + 2))
    let Ch := max 1 ((776 * max Ccut 3 * S.L + 3) * S.L)
    n2 (HL g (vectorDfw (a : ℂ) U ν (HL h (P (HL h (vectorDbw (a : ℂ) U κ J)))))) ≤
      if y ∈ ptsB hM hR q then
        6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
          Real.exp (-(σ * S.dF y.1 p.1)) * n2 J)
      else 0 := by
  classical
  dsimp only
  let a := SequenceAverages.a0 S
  let h := hWDir S hM hR hD q
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let v := P (HL h (vectorDbw (a : ℂ) U κ J))
  let E := Real.exp (σ * (8 * S.L + 2))
  let Ch := max 1 ((776 * max Ccut 3 * S.L + 3) * S.L)
  let B := 6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J)
  have hB : 0 ≤ B := by
    have h := n2_nonneg J
    dsimp only [B, E]
    positivity
  change n2 (HL g (vectorDfw (a : ℂ) U ν (HL h v))) ≤ if y ∈ ptsB hM hR q then B else 0
  by_cases hn : ∃ x ∈ block(S, y.1), ∃ w : Fine, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0
  swap
  · have hz : HL g (vectorDfw (a : ℂ) U ν (HL h v)) = 0 := by
      funext i x
      by_cases hx : x ∈ block(S, y.1)
      · have h0 : h x = 0 :=
          Classical.not_not.mp fun h0 => hn ⟨x, hx, x, by rw [dinf_self'' S]; omega, h0⟩
        have h1 : h (x + unit _ ν) = 0 :=
          Classical.not_not.mp fun h1 => hn ⟨x, hx, _, SFBounds.dinf_add_unit' S x ν, h1⟩
        simp [HL_apply, hmul, vectorDfw_apply, Dfw, h0, h1, Ad]
      · simp [HL_apply, hmul, hg.1 x hx]
    rw [hz, n2_zero]
    split_ifs
    · exact hB
    · exact le_rfl
  obtain ⟨x, hx, w, hwx, hw⟩ := hn
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hw (by simp [h, hWDir, Domains.hpu, he])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, w, hwx, dir_cutoff_ne_zero hM hR hD hw⟩
  rw [if_pos ((mem_ptsB hM hR).mpr hyQ)]
  by_cases hpQ : p.1 ∈ ptsQ hM hR (q := q)
  swap
  · have ht : HL h (vectorDbw (a : ℂ) U κ J) = 0 := by
      funext i z
      by_cases hz : h z = 0
      · simp [HL_apply, hmul, hz]
      · have hnot (t : Fine) (ht : Blocks.dinf z t ≤ 1) : t ∉ block(S, p.1) := by
          intro hm
          exact hpQ (Finset.mem_filter.mpr
            ⟨p.2, t, bc_of_mem_blk S.toDomSeq p.2 hm, z, ht, dir_cutoff_ne_zero hM hR hD hz⟩)
        have h0 := hJ i z (hnot z (by rw [dinf_self'' S]; omega))
        have h1 := hJ i (z - unit _ κ) (hnot _ (by
          have he := SFBounds.dinf_add_unit' S (z - unit _ κ) κ
          rwa [sub_add_cancel] at he))
        simp [HL_apply, hmul, vectorDbw_apply, Dbw, Ad, h0, h1]
    have hv : v = 0 := by dsimp only [v]; rw [ht, map_zero]
    simp only [hv, map_zero, n2_zero]
    exact hB
  have hnear (r : Bp S) (hr : r.1 ∈ ptsQ hM hR (q := q)) (z : Fine) (hz : bc S.toDomSeq z = r.1) :
      dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have ht := near_of_ptsQ hM hR hqt hM3 hr hz
    linarith only [ht, sM_pos (S := S) q.1]
  have hdet (r : Bp S) (hr : r.1 ∈ ptsQ hM hR (q := q)) : r.1 ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM (hnear r hr _ (bc_of_detB S r.2))).mpr r.2
  let yy : Bp T := ⟨y.1, hdet y hyQ⟩
  let pp : Bp T := ⟨p.1, hdet p hpQ⟩
  have hblk (r : Bp S) (hr : r.1 ∈ ptsQ hM hR (q := q)) {z : Fine}
      (hz : z ∈ block(S, r.1)) : z ∈ block(T, r.1) := by
    have hb := bc_of_mem_blk S.toDomSeq r.2 hz
    have hb' := (bc_local_eq hM hR hqt hme heM (hnear r hr z hb)).trans hb
    have hmem := mem_blk_bc T z
    rw [hb'] at hmem
    exact hmem
  have hgT : IsWt block(T, yy.1) g H := ⟨fun z hz => hg.1 z fun h => hz (hblk y hyQ h), hg.2⟩
  have hJT : SuppIn block(T, pp.1) J := fun i z hz => hJ i z fun h => hz (hblk p hpQ h)
  obtain ⟨hRM, hRate, hP, hsum⟩ := hKernel hq
  have hlocal := vector_dirichlet_factor_mixed_l2 hM hR hme heM hD hG U hM3 hCcut hLip
    q hq hσ hC ν κ hRM hRate hP yy pp (hsum pp) g hH hgT J hJT htransport
  refine hlocal.trans ?_
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  have hEdist : Real.exp (-(σ * T.dF yy.1 pp.1)) ≤ Real.exp (-(σ * S.dF y.1 p.1)) := by
    change S.dF y.1 p.1 ≤ T.dF yy.1 pp.1 at hd
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hσ))
  dsimp only [B, E, Ch]
  have hnJ := n2_nonneg J
  gcongr

/-- The uniform mixed block bound for the first vector Green approximation.
At most 48 cube factors can contribute on its differentiated output block. -/
theorem vector_dirichlet_first_approx_mixed_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {Ccut : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x y, |prof x - prof y| ≤ Ccut * |x - y|)
    {ρ σ C c : ℝ} (hσ : 0 ≤ σ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ν κ : Fin 4)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ ∧
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C ∧
      ∀ p : Bp T, ∑ i : Bp T, Real.exp (-(σ * T.dF p.1 i.1)) ≤ c)
    (y p : Bp S) (g : Fine → ℝ) {H : ℝ} (hH : 0 ≤ H) (hg : IsWt block(S, y.1) g H)
    (J : Forms) (hJ : SuppIn block(S, p.1) J)
    (htransport : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let A : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let a := SequenceAverages.a0 S
    let E := Real.exp (σ * (8 * S.L + 2))
    let Ch := max 1 ((776 * max Ccut 3 * S.L + 3) * S.L)
    n2 (HL g (vectorDfw (a : ℂ) U ν (WalkIdentities.G0 A F (vectorDbw (a : ℂ) U κ J)))) ≤
      48 * (6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J)) := by
  classical
  dsimp only
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let A : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let a := SequenceAverages.a0 S
  let E := Real.exp (σ * (8 * S.L + 2))
  let Ch := max 1 ((776 * max Ccut 3 * S.L + 3) * S.L)
  let B := 6 * (E * c) * Ch ^ 2 * (S.L * E) * (3 * S.L * C * Real.exp (4 * ρ) * H *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J)
  let Jd := vectorDbw (a : ℂ) U κ J
  let L : Op := HL g * vectorDfw (a : ℂ) U ν
  have hB : 0 ≤ B := by
    have h := n2_nonneg J
    dsimp only [B, E]
    positivity
  have hterm (q : (WalkBridge.toScales S hM hR).Idx) :
      n2 (L ((A q * F q * A q) Jd)) ≤ if y ∈ ptsB hM hR q then B else 0 :=
    vector_dirichlet_factor_mixed_l2_original hM hR hme heM hD hG U hM3 hCcut hLip
      q hσ hC hc ν κ (hKernel q) y p g hH hg J hJ htransport
  change n2 (L (WalkIdentities.G0 A F Jd)) ≤ 48 * B
  rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum]
  refine (Finset.le_sum_of_subadditive (fun f : Forms => n2 f) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact mul_le_mul_of_nonneg_right hcount hB

end WalkLocal
end CoreLean
