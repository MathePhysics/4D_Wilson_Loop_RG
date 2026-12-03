import CoreLean.WalkClippedVectorMixedProfile
import CoreLean.WalkVectorDirichletHolderCount

/-! Pointwise control of the mixed first approximation. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators VecUnits
  CompressedInverse BlockCalc WalkCommutators SmallPlaquettes SFBox Transports SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- The pointwise first-approximation coefficient, including one-site
output blocks. -/
noncomputable def mixedFirstPointwiseConstant (l N : ℕ)
    (ρ τ σ Bv Bg Hm c C₁ : ℝ) : ℝ :=
  let L := (l : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let t₀ := k₁ * L
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
    Real.exp (3 * ρ + τ * (16 * L + 2) + Real.log L * (8 * L)) * Real.exp (2 * τ)
  let W := c * (2 * t₀ * L) * Real.exp (τ * (8 * L + 2))
  let V := Hsrc + (2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * τ)) * W
  let G₁ := 4 * Hm * Real.exp (2 * τ) * (1 + t₀) + (2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * τ)) * W
  let C := (G₁ + t₀ * L * V) * Real.exp (2 * σ)
  48 * C

set_option maxRecDepth 4300 in
set_option maxHeartbeats 15000000 in
/-- Pointwise bound for the first approximation with a signed
source and a forward output difference. The output block may be a
one-site block. -/
theorem vector_dirichlet_first_approx_mixed_forward_pointwise_uniform
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    {β ρ τ σ Bv Bg Hm c C₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hτρ : τ ≤ ρ / 2) (hσ : 0 ≤ σ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hHm : 0 ≤ Hm) (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    (∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorMixedHolderKernel T U (F q) true d β τ Hm ∧
      σ + 2 * ε ≤ τ ∧
      ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
    let C := mixedFirstPointwiseConstant S.L N ρ τ σ Bv Bg Hm c C₁
    0 ≤ C ∧ ∀ (p : Bp S) (κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      ∀ i x, ‖vectorDfw (a : ℂ) U κ (G₀ (vectorSignedDiff d (a : ℂ) U ν J)) i x‖ ≤
        C * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * (B + m) := by
  classical
  dsimp only
  intro hData
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let k₁ := 776 * max C₁ 3 * L + 3
  let t₀ := k₁ * L
  let Hsrc := (4 * Real.sqrt N * Bv * c * L) *
    Real.exp (3 * ρ + τ * (16 * L + 2) + Real.log S.L * (8 * L)) * Real.exp (2 * τ)
  let W := c * (2 * t₀ * L) * Real.exp (τ * (8 * L + 2))
  let V := Hsrc + (2 * Real.sqrt N * Bv * Real.exp (4 * ρ + 2 * τ)) * W
  let G₁ := 4 * Hm * Real.exp (2 * τ) * (1 + t₀) + (2 * Real.sqrt N * Bg * Real.exp (4 * ρ + 2 * τ)) * W
  let C := (G₁ + t₀ * L * V) * Real.exp (2 * σ)
  have hCoeff : mixedFirstPointwiseConstant S.L N ρ τ σ Bv Bg Hm c C₁ = 48 * C := rfl
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hV : 0 ≤ V := by dsimp only [V, Hsrc, W, t₀, k₁]; positivity
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁, W, t₀, k₁]; positivity
  have hC : 0 ≤ C := by dsimp only [C, t₀, k₁]; positivity
  refine ⟨show 0 ≤ 48 * C by positivity, ?_⟩
  intro p κ ν J m B hm hB hJ hJH hSrc i x
  let Jd := vectorSignedDiff d (a : ℂ) U ν J
  let I := (holderCutoffCubes hM hR p).filter (toDomainsDirichlet S hM hR hD).InD
  let E := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let f (q : (WalkBridge.toScales S hM hR).Idx) := vectorDfw (a : ℂ) U κ ((H q) (F q ((H q) Jd))) i x
  have hZero (q : (WalkBridge.toScales S hM hR).Idx) (hq : q ∉ I) : f q = 0 := by
    have hOff : (H q) Jd = 0 := by
      let h := hWDir S hM hR hD q
      funext k t
      change (h t : ℂ) • Jd k t = 0
      by_cases ht : h t = 0
      · rw [ht, Complex.ofReal_zero, zero_smul]
      have hRet : (toDomainsDirichlet S hM hR hD).InD q := by
        by_contra he
        exact ht (by simp [h, hWDir, Domains.hpu, he])
      have hz (z : Fine) (hzt : Blocks.dinf t z ≤ 1) : J k z = 0 := by
        apply hSrc
        by_contra hn
        apply hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hRet⟩
        exact Finset.mem_filter.mpr ⟨p.2, z, lt_of_not_ge hn, t, hzt, dir_cutoff_ne_zero hM hR hD ht⟩
      have h₀ := hz t (by rw [dinf_self'' S]; omega)
      have h₁ := hz (t + sh d ν) (by rw [Blocks.dinf_comm]; exact dinf_sh_le d ν t)
      dsimp only [Jd]
      rw [vectorSignedDiff_apply]
      cases d
      · simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg] at h₁
        simp [signedDiff, Dbw, h₀, h₁, Ad]
      · simp only [sh, ite_true] at h₁
        simp [signedDiff, Dfw, h₀, h₁, Ad]
    simp only [f, hOff, map_zero, Pi.zero_apply]
  have hSum : vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F Jd) i x = ∑ q ∈ I, f q := by
    rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply]
    exact (Finset.sum_subset (Finset.subset_univ I) fun q _ hq => hZero q hq).symm
  change ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F Jd) i x‖ ≤ _
  rw [hSum]
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) (hqI : q ∈ I) : ‖f q‖ ≤ C * E * (B + m) := by
    obtain ⟨hqP, hq⟩ := Finset.mem_filter.mp hqI
    obtain ⟨hRMT₂, hρT, hKT, hMixed, hRate, hsumT⟩ := hData q hq
    let hqt := inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let r := sM S q.1
    let t := k₁ / r
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    have ht₀ : 0 ≤ t₀ := by dsimp only [t₀, k₁]; positivity
    have hr : 0 < r := sM_pos (S := S) q.1
    have hk₁ : 0 ≤ k₁ := by dsimp only [k₁]; positivity
    have ht : 0 ≤ t := div_nonneg hk₁ hr.le
    have hTL : T.L = S.L := rfl
    have hpQt : p.1 ∈ ptsQt hM hR (q := q) := (Finset.mem_filter.mp hqP).2
    obtain ⟨hpDet, hpSc⟩ := ptsQt_T hM hR hqt hme heM hM3 hpQt
    let pT : Bp T := ⟨p.1, hpDet⟩
    have hpSc' : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpSc
    have haB : aB T pT = aB S p := by change L ^ T.toDomSeq.sc pT.1 = L ^ S.toDomSeq.sc p.1; rw [hpSc']
    have hRatio : (a * aB S p) / r ≤ L := by
      have hsc := (holderCutoffCube_scales hM hR hM3 p hqP).2
      have hpow : aB S p ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
      have h₁ := mul_le_mul_of_nonneg_left hpow ha.le
      rw [pow_succ] at h₁
      have he : r = L ^ S.mM * L ^ (q.1 : ℕ) * a := by
        change sM S q.1 = (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k
        simp only [sM, sp, Nat.cast_pow]
        ring
      have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n := S.mM))
        (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
      apply (div_le_iff₀ hr).2
      rw [he]
      nlinarith only [h₁, h₂]
    have hScale : t * (a * aB T pT) ≤ t₀ := by
      rw [haB]
      calc
        _ = k₁ * ((a * aB S p) / r) := by dsimp only [t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hRatio hk₁
    have hh (z : Fine) : |h z| ≤ 1 := by
      have hMem := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
      exact (abs_of_nonneg hMem.1).trans_le hMem.2
    have hLipH (z z' : Fine) : |h z' - h z| ≤ t * a * (Blocks.d1 z z' : ℝ) := by
      have he := hWDir_lip S hM hR hD hC₁ hLip q z' z
      have hd : (Blocks.dinf z' z : ℝ) ≤ Blocks.d1 z z' := by
        rw [Blocks.dinf_comm]
        exact_mod_cast Blocks.dinf_le_d1 z z'
      exact he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd ha.le) ht).trans_eq (by ring))
    have hSrcT (i : Fin 4) (z : Fine) (hz : aB T pT ≤ (Blocks.dinf z pT.1 : ℝ)) : J i z = 0 := by
      apply hSrc
      simpa only [haB] using hz
    have hJHT (i : Fin 4) : holderNorm T.L (T.toDomSeq.sc pT.1) U β (fun (_ : Unit) z => J i z) ≤ B := by
      rw [hTL, hpSc']
      exact hJH i
    obtain ⟨hVal, hGrad⟩ := clipped_vector_signed_source_site_profiles (S := T) U P d hRMT₂ hβ₀ hβ₁
      hρ hτ hτρ hρT hBv hBg hHm hc ht ht₀ hKT hMixed hsumT hAd pT h ν hScale hh
      hLipH (fun z => dir_cutoff_signed_first hM hR hD hC₁ hLip q z d ν) J m B hm hB hJ hJHT hSrcT
    let v := P (HL h Jd)
    have hε : 0 ≤ εT := div_nonneg (Real.log_nonneg hL) (by positivity)
    have hScaleX : t * vectorBlockSpacing T x ≤ t₀ * L * Real.exp (εT * T.dF x pT.1) := by
      have he := (pow_sc_le_dF T pT.1 x).1
      rw [T.dF_comm pT.1 x] at he
      have hf := mul_le_mul_of_nonneg_left he (mul_nonneg ht ha.le)
      change t * a * L ^ T.toDomSeq.sc x ≤
        (t * a) * (L * L ^ T.toDomSeq.sc pT.1 * Real.exp (εT * T.dF x pT.1)) at hf
      calc
        _ ≤ (t * (a * aB T pT)) * L * Real.exp (εT * T.dF x pT.1) := by
          convert hf using 1 <;> dsimp only [vectorBlockSpacing, aB, L, a] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (by positivity)) (Real.exp_pos _).le
    have hMove : S.dF (bc S.toDomSeq x) p.1 ≤ 2 + T.dF x pT.1 := by
      have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x p.1
      have hb := dF_bc_le S x
      rw [S.dF_comm x (bc S.toDomSeq x)] at hb
      have ht := S.dF_triangle (bc S.toDomSeq x) x p.1
      change _ ≤ 2 + T.dF x p.1
      linarith only [hd, hb, ht]
    have hσT : σ ≤ τ - εT := by linarith only [hRate, hε]
    have hE₁ : Real.exp (-((τ - εT) * T.dF x pT.1)) ≤ Real.exp (2 * σ) * E := by
      dsimp only [E]
      rw [← Real.exp_add]
      have hd := mul_le_mul_of_nonneg_left hMove hσ
      have hr := mul_le_mul_of_nonneg_right hσT (T.dF_nonneg x pT.1)
      exact Real.exp_le_exp.mpr (by linarith only [hd, hr])
    have hE₂ : Real.exp (εT * T.dF x pT.1) *
        Real.exp (-((τ - εT) * T.dF x pT.1)) ≤ Real.exp (2 * σ) * E := by
      dsimp only [E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hRate (T.dF_nonneg x pT.1)
      linarith only [h, mul_le_mul_of_nonneg_left hMove hσ]
    have hRule : Dfw (a : ℂ) U κ (hmul h (v i)) x =
        (h (x + unit _ κ) : ℂ) • Dfw (a : ℂ) U κ (v i) x +
          (((h (x + unit _ κ) - h x) / a : ℝ) : ℂ) • v i x := by
      simp only [Dfw, hmul, Ad_smul]
      push_cast
      rw [div_eq_mul_inv]
      module
    have hslope : |(h (x + unit _ κ) - h x) / a| ≤ t := by
      rw [abs_div, abs_of_pos ha]
      apply (div_le_iff₀ ha).2
      have he := dir_cutoff_signed_first hM hR hD hC₁ hLip q x true κ
      simp only [sh, ite_true] at he
      exact he
    have hMain : ‖Dfw (a : ℂ) U κ (v i) x‖ ≤ G₁ * (Real.exp (2 * σ) * E) * (B + m) := by
      refine (hGrad i κ x).trans ?_
      change G₁ * Real.exp (-((τ - εT) * T.dF x pT.1)) * (B + m) ≤ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁ hG₁) (add_nonneg hB hm)
    have hError : t * ‖v i x‖ ≤ (t₀ * L * V) * (Real.exp (2 * σ) * E) * (B + m) := by
      refine (mul_le_mul_of_nonneg_left (hVal i x) ht).trans ?_
      change t * (vectorBlockSpacing T x * V * Real.exp (-((τ - εT) * T.dF x pT.1)) * m) ≤ _
      have hmB : m ≤ B + m := by linarith only [hB]
      calc
        _ = (t * vectorBlockSpacing T x) * (V * Real.exp (-((τ - εT) * T.dF x pT.1)) * m) := by ring
        _ ≤ (t₀ * L * Real.exp (εT * T.dF x pT.1)) *
            (V * Real.exp (-((τ - εT) * T.dF x pT.1)) * m) :=
          mul_le_mul_of_nonneg_right hScaleX (by positivity)
        _ = (t₀ * L * V) * (Real.exp (εT * T.dF x pT.1) *
            Real.exp (-((τ - εT) * T.dF x pT.1))) * m := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hE₂ (by positivity)) hmB hm (by positivity)
    change ‖vectorDfw (a : ℂ) U κ (HL h v) i x‖ ≤ _
    rw [vectorDfw_apply]
    change ‖Dfw (a : ℂ) U κ (hmul h (v i)) x‖ ≤ _
    rw [hRule]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hh _)).trans hMain)
      ((mul_le_mul_of_nonneg_right hslope (norm_nonneg _)).trans hError)).trans_eq ?_
    dsimp only [C]
    ring
  calc
    _ ≤ ∑ q ∈ I, ‖f q‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ I, C * E * (B + m) := Finset.sum_le_sum hTerm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (I.card : ℝ) ≤ 48 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_holderCutoffCubes_le hM hR hM3 p)
      exact (mul_le_mul_of_nonneg_right hcard (by dsimp only [E]; positivity)).trans_eq (by rw [hCoeff]; dsimp only [E]; ring)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 2300000 in
-- Supply the explicit coefficient to the existential pointwise statement.
/-- The pointwise bound with its coefficient left existential. -/
theorem vector_dirichlet_first_approx_mixed_forward_pointwise
    (U : Config N (SequenceAverages.N0 S)) (d : Bool) (hM3 : 3 ≤ S.mM)
    {β ρ τ σ Bv Bg Hm c C₁ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hτρ : τ ≤ ρ / 2) (hσ : 0 ≤ σ)
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hHm : 0 ≤ Hm) (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hAd : ∀ ν x Z, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let G₀ := WalkIdentities.G0 H F
    (∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) ∧
      ρ ≤ 7 / 8 * dsf1 T N ∧ ClippedVectorKernel T U (F q) Bv Bg ∧
      ClippedVectorMixedHolderKernel T U (F q) true d β τ Hm ∧
      σ + 2 * ε ≤ τ ∧
      ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Bp S) (κ ν : Fin 4) (J : Forms) (m B : ℝ), 0 ≤ m → 0 ≤ B →
      (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i, holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) x => J i x) ≤ B) →
      (∀ i x, aB S p ≤ (Blocks.dinf x p.1 : ℝ) → J i x = 0) →
      ∀ i x, ‖vectorDfw (a : ℂ) U κ (G₀ (vectorSignedDiff d (a : ℂ) U ν J)) i x‖ ≤
        C * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * (B + m) := by
  dsimp only
  intro hData
  have h := vector_dirichlet_first_approx_mixed_forward_pointwise_uniform hG hM hR hme heM hD
    U d hM3 hβ₀ hβ₁ hρ hτ hτρ hσ hBv hBg hHm hc hC₁ hLip hAd hData
  exact ⟨mixedFirstPointwiseConstant S.L N ρ τ σ Bv Bg Hm c C₁, h.1, h.2⟩

set_option maxHeartbeats 2300000 in
-- The shifted stencil needs the two block-centre distance comparisons.
/-- Convert a forward pointwise derivative bound to either sign.
The shift is valid at every output scale. -/
theorem vector_signed_pointwise_of_forward
    {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (b : Bool)
    (p : Bp S) (v : Form1 N (SequenceAverages.N0 S)) (k : ℕ) (i κ : Fin 4) {σ C : ℝ}
    (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hLink : ∀ μ x Z, ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hFw : ∀ x, ‖vectorDfw (SequenceAverages.a0 S : ℂ) U κ v i x‖ ≤
      C * vectorBlockSpacing S x ^ k * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (x : Site (SequenceAverages.N0 S)) :
    ‖vectorSignedDiff b (SequenceAverages.a0 S : ℂ) U κ v i x‖ ≤
      (if b then 1 else 2 * (S.L : ℝ) ^ k * Real.exp (σ * (S.L + 4))) *
        C * vectorBlockSpacing S x ^ k * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
  cases b
  · let z := x - unit _ κ
    let a := SequenceAverages.a0 S
    have ha : 0 < a := SequenceAverages.a0_pos S
    have hS : 0 < vectorBlockSpacing S x := vectorBlockSpacing_pos S x
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hRM : 1 ≤ S.R * S.L ^ S.mM := Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (by have := S.one_le_R; omega) (pow_ne_zero _ S.Lpos.ne'))
    have hShift : ‖vectorDbw (a : ℂ) U κ v i x‖ ≤ 2 * ‖vectorDfw (a : ℂ) U κ v i z‖ := by
      rw [vectorDbw_apply, Dbw_eq_Dfw_a S, norm_neg, vectorDfw_apply]
      exact hLink κ z _
    have hSc := (S.sc_sub_le hRM z κ).1
    rw [show z + unit _ κ = x from sub_add_cancel _ _] at hSc
    have hScale : vectorBlockSpacing S z ≤ (S.L : ℝ) * vectorBlockSpacing S x := by
      have hp : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ (S.L : ℝ) * (S.L : ℝ) ^ S.toDomSeq.sc x := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hL hSc
      exact (mul_le_mul_of_nonneg_left hp ha.le).trans_eq (by dsimp only [vectorBlockSpacing, a]; ring)
    have hD : S.dF (bc S.toDomSeq x) p.1 ≤ S.L + 4 + S.dF (bc S.toDomSeq z) p.1 := by
      have hb := dF_bc_le S x
      rw [S.dF_comm x (bc S.toDomSeq x)] at hb
      have h₁ := S.dF_triangle (bc S.toDomSeq x) x p.1
      have h₂ := S.dF_triangle x z p.1
      have h₃ := S.dF_triangle z (bc S.toDomSeq z) p.1
      have h₄ := dF_bc_le S z
      have h₅ : S.dF x z ≤ S.L := (dF_unit_le S hRM x κ).2
      linarith only [hb, h₁, h₂, h₃, h₄, h₅]
    have hE : Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) ≤
        Real.exp (σ * (S.L + 4)) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hD hσ])
    simp only [vectorSignedDiff, Bool.false_eq_true, ite_false]
    refine (hShift.trans (mul_le_mul_of_nonneg_left (hFw z) (by norm_num))).trans ?_
    calc
      _ ≤ 2 * (C * ((S.L : ℝ) * vectorBlockSpacing S x) ^ k *
          (Real.exp (σ * (S.L + 4)) * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))) := by
        have hs := pow_le_pow_left₀ (vectorBlockSpacing_pos S z).le hScale k
        gcongr
      _ = _ := by rw [mul_pow]; ring
  · simpa only [vectorSignedDiff, ite_true, one_mul] using hFw x

end WalkLocal
end CoreLean
