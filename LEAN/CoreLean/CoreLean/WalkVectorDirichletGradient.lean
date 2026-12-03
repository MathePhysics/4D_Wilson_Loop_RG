import CoreLean.WalkVectorDirichletContraction
import CoreLean.WalkClippedVectorProfiles
import CoreLean.WalkUnits

/-! First differences of the retained vector Green approximation. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
private theorem Dfw_hmul_physical {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n)
    (κ : Fin 4) (h : Site n → ℝ) (f : Site n → Mat) (x : Site n) :
    Dfw a U κ (hmul h f) x =
      (h (x + unit _ κ) : ℂ) • Dfw a U κ f x +
        (a⁻¹ * ((h (x + unit _ κ) - h x : ℝ) : ℂ)) • f x := by
  simp only [Dfw, hmul, Ad_smul]
  push_cast
  module

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- The physical forward difference on each component of a vector form. -/
noncomputable def vectorDfw (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4) : Op :=
  LinearMap.pi fun i => (a⁻¹ • DfwL S U κ) ∘ₗ LinearMap.proj i

omit [NeZero N] in
theorem vectorDfw_apply (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    (J : Forms) (i : Fin 4) (x : Fine) :
    vectorDfw a U κ J i x = Dfw a U κ (J i) x := by
  change a⁻¹ • DfwL S U κ (J i) x = _
  rw [DfwL_apply, Dfw_scale a U κ (J i), Pi.smul_apply]

/-- The coefficient of the differentiated first approximation, before
summing the cube factors. -/
noncomputable def vectorCutoffGradientConstant (S : SeqDom) (N : ℕ)
    (Bv Bg ρ C : ℝ) : ℝ :=
  2 * Real.sqrt N * Real.exp (4 * ρ) *
    (Bg + (776 * max C 3 * S.L + 3) * (S.L : ℝ) * Bv)

set_option maxHeartbeats 4100000 in
-- The first-difference stencil may meet the cutoff without its base site meeting it.
/-- The physical first difference of a clipped vector cube factor on
one original source block. The derivative loses one power of the
output block spacing. -/
theorem vector_cutoff_green_Dfw_single (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (q : (WalkBridge.toScales S hM hR).Idx)
    {Bv Bg ρ C : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ j x, ‖J j x‖ ≤ m)
    (hsrc : ∀ j x, bc S.toDomSeq x ≠ p.1 → J j x = 0)
    (i κ : Fin 4) (x : Fine) :
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    let a := SequenceAverages.a0 S
    ‖vectorDfw (a : ℂ) U κ (H (F (H J))) i x‖ ≤
      if y ∈ ptsB hM hR q then vectorCutoffGradientConstant S N Bv Bg ρ C *
        a * (S.L : ℝ) ^ S.toDomSeq.sc x * Real.exp (-(ρ * dB S y p)) * m else 0 := by
  classical
  dsimp only
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let v := F (H J)
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let u := L ^ S.toDomSeq.sc x
  let k := 776 * max C 3 * L + 3
  let s := sM S q.1
  let M := L ^ S.mM
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let E := Real.exp (-(ρ * dB S y p))
  let B := vectorCutoffGradientConstant S N Bv Bg ρ C
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hk : 0 ≤ k := by
    have h₃ : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    dsimp only [k]
    positivity
  have hB : 0 ≤ B := by
    have hk' : 0 ≤ 776 * max C 3 * (S.L : ℝ) + 3 := hk
    unfold B vectorCutoffGradientConstant
    positivity
  have hRHS : 0 ≤ B * a * u * E * m := by dsimp only [u, E]; positivity
  change ‖vectorDfw (a : ℂ) U κ (H v) i x‖ ≤
    if y ∈ ptsB hM hR q then B * a * u * E * m else 0
  rw [vectorDfw_apply]
  change ‖Dfw (a : ℂ) U κ (hmul h (v i)) x‖ ≤ _
  rw [Dfw_hmul_physical]
  by_cases hactive : ∃ w : Fine, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0
  swap
  · have h₀ : h x = 0 := not_not.mp fun hh => hactive ⟨x, by rw [dinf_self'' S]; omega, hh⟩
    have h₁ : h (x + unit _ κ) = 0 := not_not.mp fun hh => hactive ⟨_, SFBounds.dinf_add_unit' S x κ, hh⟩
    simp only [h₀, h₁, sub_zero, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, norm_zero]
    split_ifs
    · exact hRHS
    · exact le_rfl
  obtain ⟨w, hwx, hw⟩ := hactive
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hh
    exact hw (by simp [h, hWDir, Domains.hpu, hh])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, x, rfl, w, hwx, dir_cutoff_ne_zero hM hR hD hw⟩
  rw [ite_eq_left ((mem_ptsB hM hR).mpr hyQ)]
  have hs : 0 < s := sM_pos (S := S) q.1
  have hx := near_of_ptsQ hM hR hqt hM3 hyQ (x := x) rfl
  have hx' : dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * s := by linarith
  have hsc : T.toDomSeq.sc x = S.toDomSeq.sc x := sc_near_eq hM hR hqt hme heM hx'
  have hsource (j : Fin 4) (z : Fine) (hz : H J j z ≠ 0) :
      h z ≠ 0 ∧ bc S.toDomSeq z = p.1 := by
    change (h z : ℂ) • J j z ≠ 0 at hz
    refine ⟨fun he => hz (by simp [he]), ?_⟩
    by_contra he
    exact hz (by rw [hsrc j z he, smul_zero])
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have hz : H J = 0 := by
      funext j z
      by_contra hn
      obtain ⟨hh, hb⟩ := hsource j z hn
      exact hp ((Subtype.ext hb : (⟨bc S.toDomSeq z, bc_mem_detB S z⟩ : Bp S) = p) ▸
        dir_cutoff_block_mem hM hR hD hh)
    have hv : v = 0 := by dsimp only [v]; rw [hz, map_zero]
    rw [hv]
    simpa [Dfw, Ad] using hRHS
  have hpnear (z : Fine) (hz : bc S.toDomSeq z = p.1) :
      dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * s := by
    have hh := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hp) hz
    linarith [sM_pos (S := S) q.1]
  have hpdet : p.1 ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM (hpnear _ (bc_of_detB S p.2))).mpr p.2
  let p' : Bp T := ⟨p.1, hpdet⟩
  let JT : Form1 N (SequenceAverages.N0 T) := H J
  let FT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := F
  have hmem (z : Fine) : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  have hnorm (j : Fin 4) (z : Site (SequenceAverages.N0 T)) : ‖JT j z‖ ≤ m := by
    change ‖(h z : ℂ) • J j z‖ ≤ m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hmem z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmem z).2).trans (hJ j z)
  have hsrc' (j : Fin 4) (z : Site (SequenceAverages.N0 T)) (hz : bc T.toDomSeq z ≠ p'.1) : JT j z = 0 := by
    by_contra hh
    have hbc := (hsource j z hh).2
    exact hz ((bc_local_eq hM hR hqt hme heM (hpnear z hbc)).trans hbc)
  obtain ⟨hρv, hK⟩ := hKernel hq
  obtain ⟨hVal, hGrad⟩ := clipped_vector_site_profiles T U FT hBv hBg hρ hρv hK p' JT hm hnorm hsrc'
  have hdist : dB S y p ≤ 2 + T.dF x p'.1 := by
    have hd := dF_bc_le (S := S) x
    rw [S.dF_comm] at hd
    have ht := S.dF_triangle (bc S.toDomSeq x) x p.1
    have he := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x p.1
    change dB S y p ≤ _ at ht
    change S.dF x p.1 ≤ T.dF x p'.1 at he
    linarith only [hd, ht, he]
  have hEx : Real.exp (-(ρ * T.dF x p'.1)) ≤ Real.exp (2 * ρ) * E := by
    dsimp only [E]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hdist hρ])
  have hV : ‖v i x‖ ≤ a ^ 2 * u ^ 2 * (2 * Real.sqrt N * Bv * m * Real.exp (4 * ρ)) * E := by
    have h := hVal i x
    rw [hsc] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hEx (by positivity :
      0 ≤ a ^ 2 * u ^ 2 * (2 * Real.sqrt N * Bv * m * Real.exp (2 * ρ)))).trans_eq ?_)
    rw [show Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hG' : ‖Dfw (a : ℂ) U κ (v i) x‖ ≤
      a * u * (2 * Real.sqrt N * Bg * m * Real.exp (4 * ρ)) * E := by
    have h := hGrad i κ x
    rw [hsc] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hEx (by positivity :
      0 ≤ a * u * (2 * Real.sqrt N * Bg * m * Real.exp (2 * ρ)))).trans_eq ?_)
    rw [show Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hRatio : a * u / s ≤ L := by
    have hsc' := sc_le_of_near hM hR hqt (x := x) (hx'.trans (by linarith))
    have hsEq : s = M * L ^ (q.1 : ℕ) * a := by
      dsimp only [s, M, L, sM, sp]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hM₁ : 1 ≤ M := one_le_pow₀ hL
    have hu : u ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc'
    refine (div_le_iff₀ hs).2 ?_
    rw [hsEq, pow_succ] at *
    have hp := mul_le_mul_of_nonneg_left hu ha.le
    have hh := mul_le_mul_of_nonneg_right hM₁
      (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
    nlinarith only [hp, hh]
  have hCut : ‖(a : ℂ)⁻¹ * ((h (x + unit _ κ) - h x : ℝ) : ℂ)‖ ≤ k / s := by
    have hh := dir_cutoff_signed_first hM hR hD hC hLip q x true κ
    have hd : |h (x + unit _ κ) - h x| ≤ k / s * a := by
      simp only [sh, ite_true] at hh
      exact hh
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])
  have h₁ : ‖(h (x + unit _ κ) : ℂ) • Dfw (a : ℂ) U κ (v i) x‖ ≤
      a * u * (2 * Real.sqrt N * Bg * m * Real.exp (4 * ρ)) * E := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hmem _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmem _).2).trans hG'
  have h₂ : ‖((a : ℂ)⁻¹ * ((h (x + unit _ κ) - h x : ℝ) : ℂ)) • v i x‖ ≤
      L * (k * a * u * (2 * Real.sqrt N * Bv * m * Real.exp (4 * ρ)) * E) := by
    rw [norm_smul]
    have hv := mul_le_mul hCut hV (norm_nonneg _) (div_nonneg hk hs.le)
    refine hv.trans ?_
    calc
      _ = (a * u / s) * (k * a * u * (2 * Real.sqrt N * Bv * m * Real.exp (4 * ρ)) * E) := by ring
      _ ≤ L * (k * a * u * (2 * Real.sqrt N * Bv * m * Real.exp (4 * ρ)) * E) :=
        mul_le_mul_of_nonneg_right hRatio (by dsimp only [u, E]; positivity)
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq
    (by dsimp only [B, k, L, vectorCutoffGradientConstant]; ring)

set_option maxHeartbeats 2400000 in
-- Only cubes meeting the forward stencil contribute.
/-- The differentiated first approximation on an original source
block, summed over the retained cubes. -/
theorem vector_dirichlet_first_approx_Dfw_single (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ C : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m) (hJ : ∀ j x, ‖J j x‖ ≤ m)
    (hsrc : ∀ j x, bc S.toDomSeq x ≠ p.1 → J j x = 0)
    (i κ : Fin 4) (x : Fine) :
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let a := SequenceAverages.a0 S
    ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F J) i x‖ ≤
      48 * vectorCutoffGradientConstant S N Bv Bg ρ C *
        a * (S.L : ℝ) ^ S.toDomSeq.sc x *
          Real.exp (-(ρ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let a := SequenceAverages.a0 S
  let B := vectorCutoffGradientConstant S N Bv Bg ρ C
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let b := B * a * (S.L : ℝ) ^ S.toDomSeq.sc x * Real.exp (-(ρ * dB S y p)) * m
  have hb : 0 ≤ b := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [b, B, vectorCutoffGradientConstant]
    positivity
  have ht (q : (WalkBridge.toScales S hM hR).Idx) :
      ‖vectorDfw (a : ℂ) U κ ((H q * F q * H q) J) i x‖ ≤
        if y ∈ ptsB hM hR q then b else 0 :=
    vector_cutoff_green_Dfw_single hG hM hR hme heM hD U hM3 q hBv hBg hρ
      hC hLip (hKernel q) p J hm hJ hsrc i κ x
  change ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F J) i x‖ ≤ _
  rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => ht q).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hc hb).trans_eq (by dsimp only [b, B, dB, y]; ring)

set_option maxHeartbeats 2600000 in
-- Keep one half of the decay for summation and one half for the source weight.
/-- The differentiated vector first approximation preserves a weighted
source profile at any rate at most half its block decay. -/
theorem vector_dirichlet_first_approx_Dfw_weighted (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ C σ c : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hC : 0 ≤ C) (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i κ : Fin 4) (x : Fine) :
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let a := SequenceAverages.a0 S
    ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F J) i x‖ ≤
      48 * vectorCutoffGradientConstant S N Bv Bg ρ C *
        a * (S.L : ℝ) ^ S.toDomSeq.sc x * c *
          Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let a := SequenceAverages.a0 S
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let bl (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let Jb (z : Bp S) := WalkGSeries.rst bl z J
  let A := 48 * vectorCutoffGradientConstant S N Bv Bg ρ C * a * (S.L : ℝ) ^ S.toDomSeq.sc x
  have hA : 0 ≤ A := by
    have hk : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [A, vectorCutoffGradientConstant]
    positivity
  have hJb (z : Bp S) (j : Fin 4) (t : Fine) :
      ‖Jb z j t‖ ≤ m * Real.exp (-(σ * dB S z p)) := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · have ht : bc S.toDomSeq t = z.1 := congrArg Subtype.val h
      have hh := hJ j t
      rwa [ht] at hh
    · rw [norm_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
  have hsrc (z : Bp S) (j : Fin 4) (t : Fine) (ht : bc S.toDomSeq t ≠ z.1) :
      Jb z j t = 0 :=
    ite_eq_right fun h => ht (congrArg Subtype.val h)
  have ht (z : Bp S) : ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F (Jb z)) i x‖ ≤
      A * Real.exp (-(ρ * dB S y z)) * (m * Real.exp (-(σ * dB S z p))) :=
    vector_dirichlet_first_approx_Dfw_single hG hM hR hme heM hD U hM3 hBv hBg hρ hC hLip hKernel
      z (Jb z) (by positivity) (hJb z) (hsrc z) i κ x
  have hsumJ : ∑ z : Bp S, Jb z = J := WalkGSeries.sum_rst bl J
  change ‖vectorDfw (a : ℂ) U κ (WalkIdentities.G0 H F J) i x‖ ≤ _
  rw [← hsumJ, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => ht z).trans ?_)
  have hexp (z : Bp S) : Real.exp (-(ρ * dB S y z)) * Real.exp (-(σ * dB S z p)) ≤
      Real.exp (-(ρ / 2 * dB S y z)) * Real.exp (-(σ * dB S y p)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 z.1 p.1) hσ
    have h₂ := mul_le_mul_of_nonneg_right hσρ (dB_nonneg S y z)
    dsimp only [dB] at h₂ ⊢
    linarith only [h₁, h₂]
  calc
    _ ≤ ∑ z : Bp S, (A * m * Real.exp (-(σ * dB S y p))) * Real.exp (-(ρ / 2 * dB S y z)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hexp z) (mul_nonneg hA hm)
      convert h using 1 <;> ring
    _ ≤ (A * m * Real.exp (-(σ * dB S y p))) * c := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)
    _ = _ := by dsimp only [A, a, dB, y]; ring

end WalkLocal
end CoreLean
