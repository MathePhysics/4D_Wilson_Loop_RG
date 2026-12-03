import CoreLean.WalkVectorDirichletMixedFactor
import CoreLean.WalkVectorDirichletProjectionCommutatorL2

/-! Hilbert–Schmidt value and gradient profiles for the local vector
Green field with a cutoff differentiated source. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks
  WalkBridge SmallFieldDecay
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 3000000 in
-- The cutoff slope is paired with the source-block spacing of the correction term.
/-- A Green operator with a cutoff backward difference on the source
has one power of the output spacing in its value estimate and order
zero in its forward gradient estimate. The cutoff scale is needed
only at the source, so both bounds hold on every local output block. -/
theorem clipped_vector_cutoff_source_l2
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {ρ σ C c : ℝ} (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hP : ClippedVectorL2Kernel S U P ρ C)
    (p y : Bp S) (hsum : ∑ z : Bp S, Real.exp (-(σ * S.dF p.1 z.1)) ≤ c)
    (ν κ : Fin 4) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {m Ch : ℝ} (hm : 0 ≤ m) (hCh : 0 ≤ Ch)
    (hSlope : ∀ x, |h (x + sh false κ) - h x| ≤ m)
    (hsize : m * aB S p ≤ Ch)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    (hAd : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let s := SequenceAverages.a0 S
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let R := 8 * (S.L : ℝ) + 2
    let K := C * Real.exp (4 * ρ) * (1 + 2 * Ch * c * S.L * Real.exp ((2 * σ + ε) * R))
    let v := P (HL h (vectorDbw (s : ℂ) U κ J))
    n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (s * aB S y) * K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J ∧
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν v)) ≤
      (3 * S.L) * K * Real.exp (-(σ * S.dF y.1 p.1)) * n2 J := by
  classical
  let s := SequenceAverages.a0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let R := 8 * (S.L : ℝ) + 2
  let E := Real.exp (σ * R)
  let D := Real.exp (-(σ * S.dF y.1 p.1))
  let K := C * Real.exp (4 * ρ) * (1 + 2 * Ch * c * S.L * Real.exp ((2 * σ + ε) * R))
  let a := aB S y
  let U₀ := (S.L : ℝ) * aB S p * Real.exp (ε * R)
  let B := s ^ 2 * C * Real.exp (4 * ρ)
  let I := Finset.univ.filter (fun z : Bp S => S.dF p.1 z.1 ≤ R)
  let Bk (z : Bp S) : Set Fine := ↑(block(z.1))
  let g (x : Fine) : ℝ := if x ∈ block(y.1) then 1 else 0
  let μ := muSrc false U κ h J
  let J₀ := D1L false U κ (HL h J)
  let v₁ := P J₀
  let v₂ := P μ
  have hs : 0 < s := SequenceAverages.a0_pos S
  have ha := aB_pos S y
  have hp := aB_pos S p
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hU₀ : 0 ≤ U₀ := by dsimp only [U₀]; positivity
  have hnJ := n2_nonneg J
  have hg : IsWt (Bk y) g 1 := by
    constructor
    · intro x hx
      change x ∉ block(y.1) at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hG (v : Forms) : HL g v = restr (Bk y) v := by
    funext i x
    by_cases hx : x ∈ block(y.1) <;> simp [g, HL_apply, hmul, restr, Bk, hx]
  have hCover (x : Fine) (hx : x + sh false κ ∈ Bk p) : ∃ z ∈ I, x ∈ Bk z := by
    let t := x - unit (SequenceAverages.N0 S) κ
    have ht : t ∈ block(p.1) := by
      have he : x + sh false κ = t := (sub_eq_add_neg _ _).symm
      rwa [he] at hx
    have hxt : Blocks.dinf x t ≤ 1 := by
      have hn := SFBounds.dinf_add_unit' S t κ
      simpa only [t, sub_add_cancel] using hn
    have hd := dinf_lt_of_blk S ht
    have hxR : (Blocks.dinf x p.1 : ℝ) ≤ 1 + (Blocks.dinf t p.1 : ℝ) := by
      exact_mod_cast (Blocks.dinf_triangle x t p.1).trans (Nat.add_le_add_right hxt _)
    have hu : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 := one_le_pow₀ hL
    have hdy := dF_cube_le (S := S) hRM (y := p.1) (z := x) (by linarith only [hd, hxR, hu])
    have hp := dF_bc_le (S := S) x
    have htri := S.dF_triangle p.1 x (bc S.toDomSeq x)
    refine ⟨⟨bc S.toDomSeq x, bc_mem_detB S x⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      mem_blk_bc S x⟩
    dsimp only [R]
    linarith only [hdy, hp, htri]
  have hDisj (i : Bp S) (_ : i ∈ I) (j : Bp S) (_ : j ∈ I) (hij : i ≠ j) : Disjoint (Bk i) (Bk j) := by
    refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
    exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
  have hCard : (I.card : ℝ) ≤ E * c := by
    calc
      _ = ∑ _z ∈ I, (1 : ℝ) := by simp
      _ ≤ ∑ z ∈ I, E * Real.exp (-(σ * S.dF p.1 z.1)) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have hd := (Finset.mem_filter.mp hz).2
        dsimp only [E]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hd hσ])
      _ = E * ∑ z ∈ I, Real.exp (-(σ * S.dF p.1 z.1)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun _ _ _ => Real.exp_nonneg _)).trans hsum) (Real.exp_nonneg _)
  have hNear (z : Bp S) (hz : z ∈ I) : aB S z ≤ U₀ ∧ Real.exp (-(ρ * S.dF y.1 z.1)) ≤ E * D := by
    have hd := (Finset.mem_filter.mp hz).2
    constructor
    · have hr := (pow_sc_le_dF S p.1 z.1).1
      exact hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hε))
        (by positivity))
    · have hd' : S.dF y.1 p.1 ≤ S.dF y.1 z.1 + R := by
        rw [S.dF_comm p.1 z.1] at hd
        exact (S.dF_triangle y.1 z.1 p.1).trans (add_le_add le_rfl hd)
      dsimp only [E, D]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hd' hσ, mul_le_mul_of_nonneg_right hσρ (S.dF_nonneg y.1 z.1)]
  have hμ : n2 μ ≤ 2 * m * n2 J := by
    have key := n2_HL_le (fun x => h (x + sh false κ) - h x) hm hSlope
      (fun i => Tsh false U κ (J i))
    exact (key.trans (mul_le_mul_of_nonneg_left (n2_Tsh_false_le U κ J hAd) hm)).trans_eq (by ring)
  have hJ₀ : n2 (HL h J) ≤ n2 J := by
    simpa only [one_mul] using n2_HL_le h zero_le_one hh J
  have hEl (f z : Forms) : restr (Bk y) (f + z) = restr (Bk y) f + restr (Bk y) z := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  have hSub (f z : Forms) : restr (Bk y) (f - z) = restr (Bk y) f - restr (Bk y) z := by
    funext i x
    simp only [restr, Pi.sub_apply]
    split_ifs <;> simp
  have hzero : restr (Bk y) (0 : Forms) = 0 := by funext i x; simp [restr]
  have hEl' (L : Op) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
      (hl : ∀ z ∈ I, ∀ f, SuppIn (Bk z) f →
        n2 (restr (Bk y) (L (P f))) ≤ C₀ * aB S z * Real.exp (-(ρ * S.dF y.1 z.1)) * n2 f) :
      n2 (restr (Bk y) (L v₂)) ≤
        C₀ * (2 * Ch * c * S.L * Real.exp ((2 * σ + ε) * R)) * D * n2 J := by
    let W := C₀ * U₀ * (E * D) * (2 * m * n2 J)
    have hW : 0 ≤ W := by dsimp only [W, E, D]; positivity
    have key := split_bound I Bk hDisj (fun f : Forms => n2 (restr (Bk y) (L f)))
      (by rw [map_zero, hzero, n2_zero]) (fun f g => by rw [map_add, hEl]; exact n2_add _ _)
      P μ (muSrc_supp false U κ h hJ I Bk hCover) (K := W) (fun z hz => by
        have hn := (n2_restr_le (Bk z) μ).trans hμ
        have hr := (hNear z hz).1
        have he := (hNear z hz).2
        refine (hl z hz _ (restr_supp _ _)).trans ?_
        dsimp only [W]
        refine mul_le_mul ?_ hn (n2_nonneg _) (by dsimp only [E, D]; positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr hC₀) he (Real.exp_nonneg _) (by positivity))
    refine (key.trans (mul_le_mul_of_nonneg_right hCard hW)).trans ?_
    have h := mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ C₀ * (2 * c * S.L * Real.exp ((2 * σ + ε) * R)) * D * n2 J by dsimp only [D]; positivity)
    dsimp only [W, U₀, E]
    rw [show Real.exp ((2 * σ + ε) * R) = Real.exp (σ * R) ^ 2 * Real.exp (ε * R) by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring] at h ⊢
    nlinarith only [h]
  have h0 (z : Bp S) : SuppIn (Bk z) (0 : Forms) := fun _ _ _ => rfl
  have hdec (z : Bp S) : Real.exp (-(ρ * S.dF y.1 z.1)) ≤ Real.exp (-(σ * S.dF y.1 z.1)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hσρ (S.dF_nonneg y.1 z.1)))
  obtain ⟨hV₁, hD₁⟩ := hP.single U P y.2 p.2 ν κ 0 (HL h J) (h0 p) (HL_supp h hJ) g (by norm_num) hg
  simp only [zero_add, n2_zero, mul_zero, mul_one] at hV₁ hD₁
  rw [hG] at hV₁ hD₁
  let D₁ := D1L true U ν
  have hV₁' : n2 (restr (Bk y) v₁) ≤ B * a * D * n2 J := by
    calc
      _ ≤ (B * a) * (Real.exp (-(ρ * S.dF y.1 p.1)) * n2 (HL h J)) :=
        hV₁.trans_eq (by dsimp only [B, a, aB]; ring)
      _ ≤ (B * a) * (D * n2 J) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hdec p) hJ₀ (n2_nonneg _) (Real.exp_nonneg _)) (mul_nonneg hB ha.le)
      _ = _ := by ring
  have hD₁' : n2 (restr (Bk y) (D₁ v₁)) ≤ B * (3 * S.L) * D * n2 J := by
    calc
      _ ≤ (B * (3 * S.L)) * (Real.exp (-(ρ * S.dF y.1 p.1)) * n2 (HL h J)) :=
        hD₁.trans_eq (by dsimp only [B]; ring)
      _ ≤ (B * (3 * S.L)) * (D * n2 J) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hdec p) hJ₀ (n2_nonneg _) (Real.exp_nonneg _)) (by positivity)
      _ = _ := by ring
  have hPlain (z : Bp S) (f : Forms) (hf : SuppIn (Bk z) f) :
      n2 (restr (Bk y) (P f)) ≤ B * a * aB S z * Real.exp (-(ρ * S.dF y.1 z.1)) * n2 f ∧
      n2 (restr (Bk y) (D₁ (P f))) ≤
        B * (3 * S.L) * aB S z * Real.exp (-(ρ * S.dF y.1 z.1)) * n2 f := by
    obtain ⟨hv, hd⟩ := hP.single U P y.2 z.2 ν κ f 0 hf (h0 z) g (by norm_num) hg
    simp only [map_zero, add_zero, n2_zero, mul_one] at hv hd
    rw [hG] at hv hd
    exact ⟨hv.trans_eq (by dsimp only [B, a, aB]; ring), hd.trans_eq (by dsimp only [B, aB]; ring)⟩
  have hV₂ := hEl' 1 (B * a) (mul_nonneg hB ha.le)
    (fun z _ f hf => by simpa only [Module.End.one_apply] using (hPlain z f hf).1)
  have hV₂' : n2 (restr (Bk y) v₂) ≤
      (B * a) * (2 * Ch * c * S.L * Real.exp ((2 * σ + ε) * R)) * D * n2 J := by
    simpa only [Module.End.one_apply] using hV₂
  have hD₂ := hEl' D₁ (B * (3 * S.L)) (by positivity) (fun z _ f hf => (hPlain z f hf).2)
  have hsplit : P (HL h (D1L false U κ J)) = v₁ - v₂ := by
    rw [D1L_apply, vec_DFD]
    rfl
  have hu : P (HL h (vectorDbw (s : ℂ) U κ J)) = (s : ℂ)⁻¹ • (v₁ - v₂) := by
    have h : vectorDbw (s : ℂ) U κ J = (s : ℂ)⁻¹ • D1L false U κ J := by
      funext i x
      simp only [vectorDbw_apply, D1L_apply, Dd_false, Dbw_scale (s : ℂ), Pi.smul_apply]
    rw [h, map_smul, map_smul, hsplit]
  have hsm (d : ℂ) (f : Forms) : restr (Bk y) (d • f) = d • restr (Bk y) f := by
    funext i x
    simp only [restr, Pi.smul_apply]
    split_ifs <;> simp
  let w := v₁ - v₂
  have h₁ : n2 (restr (Bk y) w) ≤ s ^ 2 * a * K * D * n2 J := by
    dsimp only [w]
    rw [hSub]
    refine (n2_sub _ _).trans ((add_le_add hV₁' hV₂').trans_eq ?_)
    dsimp only [B, K]
    ring
  have h₂ : n2 (restr (Bk y) (D₁ w)) ≤ s ^ 2 * (3 * S.L) * K * D * n2 J := by
    dsimp only [w]
    rw [map_sub, hSub]
    refine (n2_sub _ _).trans ((add_le_add hD₁' hD₂).trans_eq ?_)
    dsimp only [B, K]
    ring
  have hfw (f : Forms) : vectorDfw (s : ℂ) U ν f = (s : ℂ)⁻¹ • D₁ f := by
    funext i x
    simp only [D₁, vectorDfw_apply, D1L_apply, Dd_true, Dfw_scale (s : ℂ), Pi.smul_apply]
  change n2 (restr (Bk y) (P (HL h (vectorDbw (s : ℂ) U κ J)))) ≤ (s * a) * K * D * n2 J ∧
    n2 (restr (Bk y) (vectorDfw (s : ℂ) U ν (P (HL h (vectorDbw (s : ℂ) U κ J))))) ≤
      (3 * S.L) * K * D * n2 J
  rw [hu, hfw]
  simp only [map_smul, smul_smul, hsm, n2_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact ⟨(mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by field_simp),
    (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by field_simp)⟩

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

set_option maxHeartbeats 3100000 in
-- The original source block agrees with its local copy throughout the stencil region.
/-- The local field entering the differentiated vector remainder has
the order-one value and order-zero forward gradient profiles on the
clipped sequence. The source is supported on an original block in the
cutoff stencil, and the constants are uniform in the cube. -/
theorem vector_dirichlet_local_source_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p : Bp S) (hp : p ∈ ptsB hM hR q) (κ : Fin 4) (J : Forms)
    (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    {Ccut ρ σ C c : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hAd : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let s := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let v := P (HL h (vectorDbw (s : ℂ) U κ J))
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let K := C * Real.exp (4 * ρ) * (1 + 2 * (k * S.L) * c * S.L * Real.exp (3 * σ * (8 * S.L + 2)))
    2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ σ →
    ClippedVectorL2Kernel T U P ρ C →
    (∑ z : Bp T, Real.exp (-(σ * T.dF p.1 z.1)) ≤ c) →
    ∀ (y : Bp T) (ν : Fin 4),
      let Y := (↑(Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 T)))
      n2 (restr Y v) ≤ (s * aB T y) * K * Real.exp (-(σ * T.dF y.1 p.1)) * n2 J ∧
      n2 (restr Y (vectorDfw (S := T) (s : ℂ) U ν v)) ≤
        (3 * S.L) * K * Real.exp (-(σ * T.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hRM hε hP hsum y ν
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let UT : Config N (SequenceAverages.N0 T) := U
  let PT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := vectorCubeGreen hM hR hme heM hD hG U q
  let h : Site (SequenceAverages.N0 T) → ℝ := hWDir S hM hR hD q
  let s := SequenceAverages.a0 S
  let r := sM S q.1
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let M := (S.L : ℝ) ^ S.mM
  let m := k / r * s
  have hr : 0 < r := sM_pos (S := S) q.1
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hpQ := (mem_ptsB hM hR).mp hp
  have hNear (x : Fine) (hx : bc S.toDomSeq x = p.1) :
      dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := near_of_ptsQ hM hR hqt hM3 hpQ hx
    linarith only [h, hr]
  have hNear₀ := hNear p.1 (bc_of_detB S p.2)
  let pT : Bp T := ⟨p.1, (detB_near_iff hM hR hqt hme heM hNear₀).mpr p.2⟩
  have hJ' : SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) :
      Set (Site (SequenceAverages.N0 T))) J := by
    intro i x hx
    apply hJ i x
    intro hx'
    have hbc := bc_of_mem_blk S.toDomSeq p.2 hx'
    have he := (bc_local_eq hM hR hqt hme heM (hNear x hbc)).trans hbc
    have hb := mem_blk_bc T x
    rw [he] at hb
    exact hx hb
  have hsc : S.toDomSeq.sc p.1 ≤ (q.1 : ℕ) + 1 :=
    sc_le_of_near hM hR hqt (x := p.1) (hNear₀.trans (by linarith only [hr]))
  have hSize : m * aB T pT ≤ k * S.L := by
    have he : r = M * (S.L : ℝ) ^ (q.1 : ℕ) * s := by
      dsimp only [r, M, sM, sp, s]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hpow : (S.L : ℝ) ^ S.toDomSeq.sc p.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ hL hsc
    have hr' : s * (S.L : ℝ) ^ S.toDomSeq.sc p.1 / r ≤ S.L := by
      refine (div_le_iff₀ hr).mpr ?_
      rw [he, pow_succ] at *
      have hM₁ : 1 ≤ M := one_le_pow₀ hL
      have hle := mul_le_mul_of_nonneg_left hpow hs.le
      have hle' := mul_le_mul_of_nonneg_right hM₁
        (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * s)
      nlinarith only [hle, hle']
    change m * ((S.L : ℝ) ^ T.toDomSeq.sc p.1) ≤ _
    rw [sc_near_eq hM hR hqt hme heM hNear₀]
    exact (le_of_eq (by dsimp only [m]; ring)).trans (mul_le_mul_of_nonneg_left hr' hk)
  have hh (x : Site (SequenceAverages.N0 T)) : |h x| ≤ 1 := by
    have hx := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    exact (abs_of_nonneg hx.1).trans_le hx.2
  have hSlope (x : Site (SequenceAverages.N0 T)) : |h (x + sh false κ) - h x| ≤ m :=
    dir_cutoff_signed_first hM hR hD hCcut hLip q x false κ
  obtain ⟨hval, hgrad⟩ := clipped_vector_cutoff_source_l2 UT PT hRM hσ hσρ hC hc hP
    pT y hsum ν κ h hh hm (by positivity : 0 ≤ k * S.L) hSlope hSize J hJ' hAd
  have hex : Real.exp ((2 * σ + Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) * (8 * T.L + 2)) ≤
      Real.exp (3 * σ * (8 * S.L + 2)) := by
    apply Real.exp_le_exp.mpr
    change _ * (8 * (S.L : ℝ) + 2) ≤ _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [hε]
  have hJ₀ := n2_nonneg J
  have ha := (aB_pos T y).le
  exact ⟨hval.trans (by gcongr <;> first | exact le_rfl | exact hex | positivity),
    hgrad.trans (by gcongr <;> first | exact le_rfl | exact hex | positivity)⟩

set_option maxHeartbeats 2900000 in
-- Transfer the values with spacing order one and the gradients with spacing order zero.
/-- The field of a cutoff backward-differentiated source has the two
block profiles needed by the elliptic and projection contributions
on the original sequence. -/
theorem vector_dirichlet_local_source_original_profiles_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p y : Bp S) (hp : p ∈ ptsB hM hR q) (ν κ : Fin 4) (J : Forms)
    (hJ : SuppIn (↑(block(p.1)) : Set Fine) J)
    {Ccut ρ σ τ C c c' : ℝ} (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hAd : ∀ x Z, hs (Ad (U κ x)⁻¹ Z) ≤ 2 * hs Z) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
    let s := SequenceAverages.a0 S
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let v := P (HL h (vectorDbw (s : ℂ) U κ J))
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    let K := C * Real.exp (4 * ρ) * (1 + 2 * (k * S.L) * c * S.L * Real.exp (3 * σ * (8 * S.L + 2)))
    let A := K * (S.L : ℝ) ^ 2 * Real.exp (4 * (τ + εS)) * c'
    let B := (3 * S.L) * K * Real.exp (4 * τ) * c'
    2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
    εS + εT + 2 * τ ≤ σ →
    ClippedVectorL2Kernel T U P ρ C →
    (∑ z : Bp T, Real.exp (-(σ * T.dF p.1 z.1)) ≤ c) →
    (∑ z : Bp T, Real.exp (-(τ * T.dF p.1 z.1)) ≤ c') →
    n2 (restr (↑(block(y.1)) : Set Fine) v) ≤
      (s * aB S y) * A * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J ∧
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν v)) ≤
      B * Real.exp (-(τ * S.dF y.1 p.1)) * n2 J := by
  dsimp only
  intro hRM hRate hP hsum hsum'
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let s := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let v := P (HL h (vectorDbw (s : ℂ) U κ J))
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let K := C * Real.exp (4 * ρ) * (1 + 2 * (k * S.L) * c * S.L * Real.exp (3 * σ * (8 * S.L + 2)))
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLT : (1 : ℝ) ≤ T.L := hL
  have hεS : 0 ≤ εS := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hεT : 0 ≤ εT := div_nonneg (Real.log_nonneg hLT) (by positivity)
  have hRate' : εS + εT + 2 * τ ≤ σ := hRate
  have hε : εT ≤ σ := by linarith only [hRate', hεS, hτ]
  have hK : 0 ≤ K := by dsimp only [K, k]; positivity
  have hJ₀ := n2_nonneg J
  have hnear : dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hp) (bc_of_detB S p.2)
    linarith only [h, sM_pos (S := S) q.1]
  let pT : Bp T := ⟨p.1, (detB_near_iff hM hR hqt hme heM hnear).mpr p.2⟩
  have hap : aB T pT = aB S p := by
    change (S.L : ℝ) ^ T.toDomSeq.sc p.1 = (S.L : ℝ) ^ S.toDomSeq.sc p.1
    rw [sc_near_eq hM hR hqt hme heM hnear]
  have hloc (z : Bp T) := vector_dirichlet_local_source_l2 hM hR hme heM hD hG U hM3
    q hq p hp κ J hJ hCcut hLip hσ hσρ hC hc hAd hRM hε hP hsum z ν
  have hv (z : Bp T) :
      n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) : Set (Site (SequenceAverages.N0 T))) v) ≤
        (s * K * n2 J) * aB T z ^ (1 : ℤ) * Real.exp (-(σ * T.dF z.1 pT.1)) :=
    (hloc z).1.trans_eq (by
      rw [zpow_one]
      change (s * aB T z) * K * Real.exp (-(σ * T.dF z.1 pT.1)) * n2 J = _
      ring)
  let vg := vectorDfw (s : ℂ) U ν v
  have he : vectorDfw (S := T) (s : ℂ) U ν v = vg := by
    funext i x
    exact (vectorDfw_apply (S := T) (s : ℂ) U ν v i x).trans
      (vectorDfw_apply (S := S) (s : ℂ) U ν v i x).symm
  have hg (z : Bp T) :
      n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1) : Set (Site (SequenceAverages.N0 T))) vg) ≤
        ((3 * S.L) * K * n2 J) * aB T z ^ (0 : ℤ) * Real.exp (-(σ * T.dF z.1 pT.1)) := by
    have h := (hloc z).2
    rw [he] at h
    refine h.trans_eq ?_
    rw [zpow_zero, mul_one]
    ring
  have keyV := vector_cube_spacing_profile_original hM hR hme heM hD q hq p y v 1
    (by positivity : 0 ≤ s * K * n2 J) hτ (by
      change (Int.natAbs (1 : ℤ) : ℝ) * (εS + εT) + 2 * τ ≤ σ
      simpa using hRate') pT rfl hap hsum' hv
  have keyG := vector_cube_spacing_profile_original hM hR hme heM hD q hq p y vg 0
    (by positivity : 0 ≤ (3 * S.L) * K * n2 J) hτ
    (by change (Int.natAbs (0 : ℤ) : ℝ) * (εS + εT) + 2 * τ ≤ σ
        simp; linarith only [hRate', hεS, hεT]) pT rfl hap hsum' hg
  constructor
  · refine keyV.trans_eq ?_
    norm_num
    ring
  · refine keyG.trans_eq ?_
    norm_num
    ring

end WalkLocal
end CoreLean
