import CoreLean.WalkVectorDirichletBackwardSeries
import CoreLean.WalkVectorDirichletSourceProfile

/-! A source difference in the first vector Green approximation. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 1700000 in
-- Sum the per-block inputs before evaluating the clipped Green operator.
private theorem clipped_vector_value_block_sum (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hK : ClippedVectorKernel T U F Bv Bg)
    (J : Form1 N (SequenceAverages.N0 T)) (m : Bp T → ℝ)
    (hm : ∀ y, 0 ≤ m y)
    (hJ : ∀ i z, ‖J i z‖ ≤ m ⟨bc T.toDomSeq z, bc_mem_detB T z⟩)
    (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    ‖F J i x‖ ≤ (SequenceAverages.a0 T * (T.L : ℝ) ^ T.toDomSeq.sc x) ^ 2 *
      (2 * Real.sqrt N * Bv * Real.exp (2 * ρ)) * ∑ y : Bp T, Real.exp (-(ρ * T.dF x y.1)) * m y := by
  classical
  let bl (z : Site (SequenceAverages.N0 T)) : Bp T := ⟨bc T.toDomSeq z, bc_mem_detB T z⟩
  let Jb (y : Bp T) := WalkGSeries.rst bl y J
  have hsum : ∑ y : Bp T, Jb y = J := WalkGSeries.sum_rst bl J
  rw [← hsum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hnorm (j : Fin 4) (z : Site (SequenceAverages.N0 T)) : ‖Jb y j z‖ ≤ m y := by
    dsimp only [Jb, WalkGSeries.rst]
    split_ifs with h
    · simpa only [← h] using hJ j z
    · rw [norm_zero]
      exact hm y
  have hsrc (j : Fin 4) (z : Site (SequenceAverages.N0 T))
      (hz : bc T.toDomSeq z ≠ y.1) : Jb y j z = 0 :=
    ite_eq_right fun h => hz (congrArg Subtype.val h)
  have h := (clipped_vector_site_profiles T U F hBv hBg hρ hρ' hK y (Jb y) (hm y) hnorm hsrc).1 i x
  exact h.trans_eq (by ring)

omit [NeZero N] in
private theorem hmul_Dbw_physical {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (κ : Fin 4)
    (h : Site n → ℝ) (f : Site n → Mat) (x : Site n) :
    hmul h (Dbw a U κ f) x = Dbw a U κ (hmul h f) x -
      (a⁻¹ * ((h (x - unit _ κ) - h x : ℝ) : ℂ)) •
        Ad (U κ (x - unit _ κ))⁻¹ (f (x - unit _ κ)) := by
  simp only [Dbw, hmul, Ad_smul, Config.val, Bool.false_eq_true, ite_false]
  push_cast
  module

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

/-- The constant for a source difference in the vector cube factor
when the input has a weighted supremum profile. -/
noncomputable def vectorCutoffSourceConstant (S : SeqDom) (N : ℕ)
    (Bv ρ σ C : ℝ) : ℝ :=
  2 * Real.sqrt N * Bv * Real.exp (2 * ρ) * Real.exp (ρ + 2 * σ) *
    (1 + 2 * (776 * max C 3 * S.L + 3) * S.L * Real.exp (5 * σ))

set_option maxHeartbeats 2300000 in
-- Move the source difference past the input cutoff, then bound its commutator.
/-- One source backward difference in the clipped vector cube factor.
The input weight is measured on the original sequence and the local
Green estimates are measured on the clipped sequence. -/
theorem vector_cutoff_green_source_Dbw (U : Config N (SequenceAverages.N0 S))
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : (WalkBridge.toScales S hM hR).Idx)
    {Bv Bg ρ σ C c : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hlink : ∀ κ z (Z : Mat), ‖Ad (U κ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg ∧
        ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i κ : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    ‖H (F (H (vectorDbw (a : ℂ) U κ J))) i x‖ ≤
      if y ∈ ptsB hM hR q then vectorCutoffSourceConstant S N Bv ρ σ C * c *
        a * (S.L : ℝ) ^ S.toDomSeq.sc x * Real.exp (-(σ * dB S y p)) * m else 0 := by
  classical
  dsimp only
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let a := SequenceAverages.a0 S
  let L := (S.L : ℝ)
  let u := L ^ S.toDomSeq.sc x
  let k := 776 * max C 3 * L + 3
  let s := sM S q.1
  let M := L ^ S.mM
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let E := Real.exp (-(σ * dB S y p))
  let B := vectorCutoffSourceConstant S N Bv ρ σ C
  let Jd := vectorDbw (a : ℂ) U κ J
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hk : 0 ≤ k := by
    have h₃ : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    dsimp only [k]
    positivity
  have hB : 0 ≤ B := by
    have hk' : 0 ≤ 776 * max C 3 * (S.L : ℝ) + 3 := hk
    dsimp only [B, vectorCutoffSourceConstant]
    positivity
  change ‖H (F (H Jd)) i x‖ ≤ if y ∈ ptsB hM hR q then B * c * a * u * E * m else 0
  by_cases hx : h x = 0
  · change ‖(h x : ℂ) • F (H Jd) i x‖ ≤ _
    simp only [hx, Complex.ofReal_zero, zero_smul, norm_zero]
    split_ifs
    · positivity
    · exact le_rfl
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra hn
    exact hx (by simp [h, hWDir, Domains.hpu, hn])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let FT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := F
  let w (z : Fine) := Real.exp (-(σ * S.dF z p.1))
  have hs : 0 < s := sM_pos (S := S) q.1
  have hNear (z : Fine) (hz : h z ≠ 0) :
      dist (S.ef z) (cubeC (S := S) hM hR (q := q)) ≤ 3 * s := by
    have hh := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz)
    change _ < 2 / 3 * s at hh
    linarith
  have hsc : T.toDomSeq.sc x = S.toDomSeq.sc x := sc_near_eq hM hR hqt hme heM (hNear x hx)
  rw [ite_eq_left (dir_cutoff_block_mem hM hR hD hx)]
  have hmem (z : Fine) : h z ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S z)
  have hH (j : Fin 4) (z : Fine) :
      ‖H J j z‖ ≤ m * w (bc T.toDomSeq z) := by
    change ‖(h z : ℂ) • J j z‖ ≤ _
    by_cases hz : h z = 0
    · simp only [hz, Complex.ofReal_zero, zero_smul, norm_zero]
      exact mul_nonneg hm (Real.exp_pos _).le
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hmem z).1]
      have hb := bc_local_eq hM hR hqt hme heM (hNear z hz)
      have hweight : w (bc T.toDomSeq z) = Real.exp (-(σ * S.dF (bc S.toDomSeq z) p.1)) :=
        congrArg w hb
      exact (mul_le_of_le_one_left (norm_nonneg _) (hmem z).2).trans
        (by rw [hweight]; exact hJ j z)
  let K : Forms := fun j z =>
    ((a : ℂ)⁻¹ * ((h (z - unit _ κ) - h z : ℝ) : ℂ)) •
      Ad (U κ (z - unit _ κ))⁻¹ (J j (z - unit _ κ))
  have hK (j : Fin 4) (z : Fine) :
      ‖K j z‖ ≤ (2 * (k / s) * Real.exp (5 * σ) * m) * w (bc T.toDomSeq z) := by
    let z' := z - unit _ κ
    have hd : S.dF (bc T.toDomSeq z) p.1 ≤ 5 + S.dF (bc S.toDomSeq z') p.1 := by
      have h₁ : S.dF (bc T.toDomSeq z) z ≤ 2 :=
        (S.dF_comm _ _).trans_le ((dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num)
          z (bc T.toDomSeq z)).trans (dF_bc_le (S := T) z))
      have h₂ : S.dF z z' ≤ 1 := (dF_nbr_le hRMS z κ).2
      have h₃ := dF_bc_le (S := S) z'
      have h₄ := S.dF_triangle (bc T.toDomSeq z) z p.1
      have h₅ := S.dF_triangle z z' p.1
      have h₆ := S.dF_triangle z' (bc S.toDomSeq z') p.1
      linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
    have he : Real.exp (-(σ * S.dF (bc S.toDomSeq z') p.1)) ≤
        Real.exp (5 * σ) * w (bc T.toDomSeq z) := by
      dsimp only [w]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ht := mul_le_mul_of_nonneg_left hd hσ
      change -(σ * S.dF (bc S.toDomSeq z') p.1) ≤ 5 * σ + -(σ * S.dF (bc T.toDomSeq z) p.1)
      linarith only [ht]
    have hcut := dir_cutoff_signed_first (S := S) hM hR hD hC hLip q z false κ
    have hdiff : |h z' - h z| ≤ k / s * a := by
      have hs' : z + sh (n := SequenceAverages.N0 S) false κ = z' := by
        simp only [sh, Bool.false_eq_true, ite_false, ← sub_eq_add_neg, z']
      rw [hs'] at hcut
      exact hcut
    have hcut' : ‖(a : ℂ)⁻¹ * ((h z' - h z : ℝ) : ℂ)‖ ≤ k / s := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])
    change ‖((a : ℂ)⁻¹ * ((h z' - h z : ℝ) : ℂ)) • Ad (U κ z')⁻¹ (J j z')‖ ≤ _
    rw [norm_smul]
    refine (mul_le_mul hcut' (hlink κ z' _) (norm_nonneg _) (div_nonneg hk hs.le)).trans ?_
    calc
      _ ≤ k / s * (2 * (m * Real.exp (-(σ * S.dF (bc S.toDomSeq z') p.1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ j z') (by norm_num))
          (div_nonneg hk hs.le)
      _ ≤ k / s * (2 * (m * (Real.exp (5 * σ) * w (bc T.toDomSeq z)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hm)
          (by norm_num)) (div_nonneg hk hs.le)
      _ = _ := by ring
  obtain ⟨hρv, hkernel, hsum⟩ := hKernel hq
  have hwSum : (∑ z : Bp T, Real.exp (-(ρ * T.dF x z.1)) * w z.1) ≤
      Real.exp (ρ + 2 * σ) * E * c := by
    let yT : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
    calc
      _ ≤ ∑ z : Bp T, (Real.exp (ρ + 2 * σ) * E) * Real.exp (-(ρ / 2 * dB T yT z)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        dsimp only [E, w, dB, yT, y]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h₁ := dF_bc_le (S := S) x
        rw [S.dF_comm] at h₁
        have h₂ := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) x z.1
        change S.dF x z.1 ≤ T.dF x z.1 at h₂
        have h₃ := S.dF_triangle (bc S.toDomSeq x) x p.1
        have h₄ := S.dF_triangle x z.1 p.1
        have h₅ : T.dF (bc T.toDomSeq x) x ≤ 2 :=
          (T.dF_comm _ _).trans_le (dF_bc_le (S := T) x)
        have h₆ := T.dF_triangle (bc T.toDomSeq x) x z.1
        have hs₁ := mul_le_mul_of_nonneg_left (show S.dF (bc S.toDomSeq x) p.1 ≤
            2 + T.dF x z.1 + S.dF z.1 p.1 by linarith only [h₁, h₂, h₃, h₄]) hσ
        have hs₂ := mul_le_mul_of_nonneg_left (show T.dF (bc T.toDomSeq x) z.1 ≤
            2 + T.dF x z.1 by linarith only [h₅, h₆]) (by positivity : 0 ≤ ρ / 2)
        have hs₃ := mul_le_mul_of_nonneg_right hσρ (T.dF_nonneg x z.1)
        linarith only [hs₁, hs₂, hs₃]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum yT) (by positivity)
  have hDecomp : H Jd = vectorDbw (a : ℂ) U κ (H J) - K := by
    funext j z
    change hmul h (Jd j) z = vectorDbw (a : ℂ) U κ (H J) j z - K j z
    have h₁ : Jd j = Dbw (a : ℂ) U κ (J j) := funext fun t => vectorDbw_apply _ _ _ _ _ _
    rw [h₁, vectorDbw_apply]
    exact hmul_Dbw_physical _ _ _ _ _ _
  let C₀ := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let W := Real.exp (ρ + 2 * σ) * E * c
  let qK := 2 * (k / s) * Real.exp (5 * σ) * m
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hqK : 0 ≤ qK := by dsimp only [qK]; positivity
  have hD₁ : ‖F (vectorDbw (a : ℂ) U κ (H J)) i x‖ ≤ a * u * C₀ * (m * W) := by
    have he : (fun i => Dbw (a : ℂ) U κ (H J i)) = vectorDbw (a : ℂ) U κ (H J) :=
      funext fun j => funext fun z => (vectorDbw_apply _ _ _ _ _ _).symm
    have h := clipped_vector_backward_source_blocks T U FT hBv hρ hρv hkernel Finset.univ κ
      (H J) (fun y => m * w y.1) (fun _ _ => by positivity) hH
      (fun _ _ hz => (hz (Finset.mem_univ _)).elim) i x
    change ‖F (fun j => Dbw (a : ℂ) U κ (H J j)) i x‖ ≤
      (_ * (T.L : ℝ) ^ T.toDomSeq.sc x * C₀) * _ at h
    rw [he, hsc] at h
    refine h.trans ?_
    rw [show (∑ z : Bp T, Real.exp (-(ρ * T.dF x z.1)) * (m * w z.1)) =
      m * ∑ z : Bp T, Real.exp (-(ρ * T.dF x z.1)) * w z.1 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwSum hm)
      (by positivity)
  have hD₂ : ‖F K i x‖ ≤ (a * u) ^ 2 * C₀ * (qK * W) := by
    have h := clipped_vector_value_block_sum T U FT hBv hBg hρ hρv hkernel K
      (fun y => qK * w y.1) (fun _ => by positivity) hK i x
    rw [hsc] at h
    refine h.trans ?_
    rw [show (∑ z : Bp T, Real.exp (-(ρ * T.dF x z.1)) * (qK * w z.1)) =
      qK * ∑ z : Bp T, Real.exp (-(ρ * T.dF x z.1)) * w z.1 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwSum hqK) (by positivity)
  have hRatio : a * u / s ≤ L := by
    have hx' := (hNear x hx).trans (by linarith : 3 * s ≤ 10 * s)
    have hsc' := sc_le_of_near hM hR hqt (x := x) hx'
    have hsEq : s = M * L ^ (q.1 : ℕ) * a := by
      dsimp only [s, M, L, sM, sp]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hM₁ : 1 ≤ M := one_le_pow₀ hL
    have hu : u ≤ L ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc'
    refine (div_le_iff₀ hs).2 ?_
    rw [pow_succ] at hu
    rw [hsEq]
    have hp := mul_le_mul_of_nonneg_left hu ha.le
    have hh := mul_le_mul_of_nonneg_right hM₁ (by positivity : 0 ≤ L * L ^ (q.1 : ℕ) * a)
    nlinarith only [hp, hh]
  change ‖(h x : ℂ) • F (H Jd) i x‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hmem x).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hmem x).2).trans ?_
  rw [hDecomp, map_sub, Pi.sub_apply, Pi.sub_apply]
  refine ((norm_sub_le _ _).trans (add_le_add hD₁ hD₂)).trans ?_
  calc
    _ = a * u * C₀ * (m * W) +
        (a * u / s) * (a * u * C₀ * (2 * k * Real.exp (5 * σ) * m * W)) := by dsimp only [qK]; ring
    _ ≤ a * u * C₀ * (m * W) +
        L * (a * u * C₀ * (2 * k * Real.exp (5 * σ) * m * W)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hRatio (by dsimp only [W, u, E]; positivity))
    _ = _ := by dsimp only [B, vectorCutoffSourceConstant, C₀, W, k, L]; ring

set_option maxHeartbeats 2100000 in
-- The output cutoff bounds the number of contributing cubes.
/-- A backward difference on the source of the first vector
approximation preserves the source weight with one output spacing. -/
theorem vector_dirichlet_first_approx_source_Dbw (U : Config N (SequenceAverages.N0 S))
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hM3 : 3 ≤ S.mM)
    {Bv Bg ρ σ C c : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ / 2) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hLip : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (hlink : ∀ κ z (Z : Mat), ‖Ad (U κ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N ∧
        ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg ∧
        ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c)
    (p : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (i κ : Fin 4) (x : Fine) :
    let a := SequenceAverages.a0 S
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    ‖WalkIdentities.G0 H F (vectorDbw (a : ℂ) U κ J) i x‖ ≤
      48 * vectorCutoffSourceConstant S N Bv ρ σ C * c * a * (S.L : ℝ) ^ S.toDomSeq.sc x *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m := by
  classical
  dsimp only
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let a := SequenceAverages.a0 S
  let B := vectorCutoffSourceConstant S N Bv ρ σ C
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let b := B * c * a * (S.L : ℝ) ^ S.toDomSeq.sc x * Real.exp (-(σ * dB S y p)) * m
  let Jd := vectorDbw (a : ℂ) U κ J
  have hb : 0 ≤ b := by
    have hmax : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    have ha := (SequenceAverages.a0_pos S).le
    dsimp only [b, B, vectorCutoffSourceConstant]
    positivity
  have hterm (q : (WalkBridge.toScales S hM hR).Idx) :
      ‖((H q * F q * H q) Jd) i x‖ ≤ if y ∈ ptsB hM hR q then b else 0 :=
    vector_cutoff_green_source_Dbw hG hM hR hme heM hD U hRMS q hBv hBg hρ
      hσ hσρ hC hc hLip hlink (hKernel q) p J hm hJ i κ x
  change ‖WalkIdentities.G0 H F Jd i x‖ ≤ _
  rw [WalkIdentities.G0, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => hterm q).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact (mul_le_mul_of_nonneg_right hcount hb).trans_eq (by dsimp only [b, B, dB, y]; ring)

end WalkLocal
end CoreLean
