import CoreLean.WalkVectorDirichletMixedFactor
import CoreLean.WalkVectorDirichletLaplacianL2

/-! Block Hilbert–Schmidt bounds for a forward difference of the
first vector Green approximation. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom PartitionUnity SFBounds VecUnits SmallFieldBlocks WalkBridge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 1000000 in
-- Compare the two lattice-stencil expressions componentwise.
private theorem vectorDfw_HL (U : Config N (SequenceAverages.N0 S)) (a : ℂ)
    (ν : Fin 4) (h : Fine → ℝ) (v : Forms) :
    let hp (x : Fine) := h (x + unit _ ν)
    vectorDfw a U ν (HL h v) =
      HL hp (vectorDfw a U ν v) + fun i x => (a⁻¹ * ((hp x - h x : ℝ) : ℂ)) • v i x := by
  dsimp only
  funext i x
  simp only [vectorDfw_apply, HL_apply, Pi.add_apply, Dfw, hmul, Ad_smul]
  push_cast
  module

set_option maxHeartbeats 2400000 in
-- The undifferentiated Green term pays for the cutoff slope at the output spacing.
/-- A single clipped vector factor with a forward output difference.
The coefficient contains one physical source-block spacing. -/
theorem clipped_vector_forward_cutoff_l2 (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ C : ℝ} (hC : 0 ≤ C) (hP : ClippedVectorL2Kernel S U P ρ C)
    (y p : Bp S) (ν : Fin 4) (h : Fine → ℝ) (hh : ∀ x, |h x| ≤ 1)
    {m Ch : ℝ} (hm : 0 ≤ m)
    (hSlope : ∀ x ∈ block(y.1), |h (x + unit _ ν) - h x| ≤ m)
    (hsize : m * aB S y ≤ Ch)
    (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let s := SequenceAverages.a0 S
    let v := P (HL h J)
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (HL h v))) ≤
      (s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + Ch)) *
        Real.exp (-(ρ * S.dF y.1 p.1)) * n2 J := by
  classical
  let s := SequenceAverages.a0 S
  let Y := block(y.1)
  let g (x : Fine) : ℝ := if x ∈ Y then 1 else 0
  let v := P (HL h J)
  let D := Real.exp (-(ρ * S.dF y.1 p.1))
  let B := s ^ 2 * C * Real.exp (4 * ρ) * D
  let ap := aB S p
  let ay := aB S y
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hap : 0 < ap := aB_pos S p
  have hay : 0 < ay := aB_pos S y
  have hB : 0 ≤ B := by dsimp only [B, D]; positivity
  have hg : IsWt (↑Y : Set Fine) g 1 := by
    constructor
    · intro x hx
      change x ∉ Y at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hG (f : Forms) : HL g f = restr (↑Y : Set Fine) f := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, HL_apply, hmul, restr, hx]
  have h0 : SuppIn (↑(block(p.1)) : Set Fine) (0 : Forms) := fun _ _ _ => rfl
  obtain ⟨hV, hD⟩ := hP.single U P y.2 p.2 ν 0 (HL h J) 0 (HL_supp h hJ) h0 g (by norm_num) hg
  simp only [map_zero, add_zero, n2_zero, mul_one] at hV hD
  rw [hG] at hV hD
  have hJ₀ : n2 (HL h J) ≤ n2 J := by simpa only [one_mul] using n2_HL_le h zero_le_one hh J
  have hVal : n2 (restr (↑Y : Set Fine) v) ≤ B * ay * ap * n2 J := by
    have he : n2 (restr (↑Y : Set Fine) v) ≤ (B * ay * ap) * n2 (HL h J) := by
      exact hV.trans_eq (by dsimp only [B, D, ay, ap, aB]; ring)
    exact he.trans (mul_le_mul_of_nonneg_left hJ₀ (by positivity))
  let F := vectorDfw (s : ℂ) U ν v
  have he : F = (s : ℂ)⁻¹ • D1L true U ν v := by
    funext i x
    simp only [F, vectorDfw_apply, D1L_apply, Dd_true, Dfw_scale (s : ℂ), Pi.smul_apply]
  have hSmul (c : ℂ) (f : Forms) : restr (↑Y : Set Fine) (c • f) = c • restr (↑Y : Set Fine) f := by
    funext i x
    simp only [restr, Pi.smul_apply]
    split_ifs <;> simp
  have hGrad : n2 (restr (↑Y : Set Fine) F) ≤ s⁻¹ * (B * (3 * S.L) * ap * n2 J) := by
    rw [he, hSmul, n2_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs.le)
    have hd : n2 (restr (↑Y : Set Fine) (D1L true U ν v)) ≤
        (B * (3 * S.L) * ap) * n2 (HL h J) := by
      exact hD.trans_eq (by dsimp only [B, D, ap, aB]; ring)
    exact hd.trans (mul_le_mul_of_nonneg_left hJ₀ (by positivity))
  let hp (x : Fine) := h (x + unit _ ν)
  let f (x : Fine) : ℂ := (s : ℂ)⁻¹ * ((hp x - h x : ℝ) : ℂ)
  have hf (x : Fine) (hx : x ∈ Y) : ‖f x‖ ≤ m / s := by
    dsimp only [f]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hSlope x hx) (inv_nonneg.mpr hs.le)
  have h1 : n2 (restr (↑Y : Set Fine) (HL hp F)) ≤ s⁻¹ * (B * (3 * S.L) * ap * n2 J) := by
    have h := n2_restr_site_smul Y (fun x => (hp x : ℂ)) F zero_le_one
      (fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hh _)
    rw [one_mul] at h
    exact h.trans hGrad
  have h2 : n2 (restr (↑Y : Set Fine) (fun i x => f x • v i x)) ≤ s⁻¹ * (B * Ch * ap * n2 J) := by
    refine (n2_restr_site_smul Y f v (div_nonneg hm hs.le) hf).trans ?_
    refine (mul_le_mul_of_nonneg_left hVal (div_nonneg hm hs.le)).trans ?_
    calc
      _ = (s⁻¹ * B * ap * n2 J) * (m * ay) := by ring
      _ ≤ (s⁻¹ * B * ap * n2 J) * Ch := mul_le_mul_of_nonneg_left hsize
        (by have := n2_nonneg J; positivity)
      _ = _ := by ring
  have hAdd (u w : Forms) :
      restr (↑Y : Set Fine) (u + w) = restr (↑Y : Set Fine) u + restr (↑Y : Set Fine) w := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  change n2 (restr (↑Y : Set Fine) (vectorDfw (s : ℂ) U ν (HL h v))) ≤ _
  rw [vectorDfw_HL, hAdd]
  refine (n2_add _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  change s⁻¹ * (B * (3 * S.L) * ap * n2 J) + s⁻¹ * (B * Ch * ap * n2 J) =
    (s * ap) * (C * Real.exp (4 * ρ) * (3 * S.L + Ch)) * D * n2 J
  dsimp only [B]
  field_simp [hs.ne']
  <;> ring

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- Transfer an original block meeting a cutoff stencil to the local sequence. -/
theorem stencil_block_copy (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (p : Bp S) (hp : p.1 ∈ ptsQ hM hR (q := q)) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    ∃ z : Bp T, z.1 = p.1 ∧ aB T z = aB S p ∧
      ∀ x ∈ block(p.1), x ∈ Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1 := by
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  have hnear (x : Fine) (hx : bc S.toDomSeq x = p.1) :
      dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have h := near_of_ptsQ hM hR hqt hM3 hp hx
    linarith only [h, sM_pos (S := S) q.1]
  have hp₀ := hnear p.1 (bc_of_detB S p.2)
  let z : Bp T := ⟨p.1, (detB_near_iff hM hR hqt hme heM hp₀).mpr p.2⟩
  refine ⟨z, rfl, ?_, ?_⟩
  · change (S.L : ℝ) ^ T.toDomSeq.sc p.1 = (S.L : ℝ) ^ S.toDomSeq.sc p.1
    rw [sc_near_eq hM hR hqt hme heM hp₀]
  · intro x hx
    have hb := bc_of_mem_blk S.toDomSeq p.2 hx
    have hbc := (bc_local_eq hM hR hqt hme heM (hnear x hb)).trans hb
    have hm := mem_blk_bc T x
    rwa [hbc] at hm

set_option maxHeartbeats 3200000 in
-- Only an output block touching the cutoff or its forward translate contributes.
/-- The differentiated retained Green factor on original blocks,
with its explicit cutoff stencil and physical source spacing. -/
theorem vector_dirichlet_factor_Dfw_l2_original
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) {Ccut ρ σ C : ℝ}
    (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (ν : Fin 4)
    (hKernel : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let P := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let s := SequenceAverages.a0 S
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (HL h (P (HL h J))))) ≤
      if y ∈ ptsB hM hR q then
        (s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) *
          Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
      else 0 := by
  classical
  dsimp only
  let s := SequenceAverages.a0 S
  let P := vectorCubeGreen hM hR hme heM hD hG U q
  let h := hWDir S hM hR hD q
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let Y := block(y.1)
  let v := P (HL h J)
  let W := (s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  have hs : 0 < s := SequenceAverages.a0_pos S
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hW : 0 ≤ W := by
    have hp := aB_pos S p
    have hn := n2_nonneg J
    dsimp only [W]
    positivity
  have hZero : n2 (restr (↑Y : Set Fine) (0 : Forms)) = 0 := by
    rw [n2_restr_finset]
    simp [hs2, ntr]
  change n2 (restr (↑Y : Set Fine) (vectorDfw (s : ℂ) U ν (HL h v))) ≤ if y ∈ ptsB hM hR q then W else 0
  by_cases hTouch : ∃ x ∈ Y, ∃ z : Fine, Blocks.dinf z x ≤ 1 ∧ h z ≠ 0
  swap
  · have hZ : restr (↑Y : Set Fine) (vectorDfw (s : ℂ) U ν (HL h v)) = 0 := by
      funext i x
      by_cases hx : x ∈ Y
      · have h₀ : h x = 0 := Classical.not_not.mp fun hn =>
          hTouch ⟨x, hx, x, by rw [dinf_self'' S]; omega, hn⟩
        have h₁ : h (x + unit _ ν) = 0 := Classical.not_not.mp fun hn =>
          hTouch ⟨x, hx, _, SFBounds.dinf_add_unit' S x ν, hn⟩
        simp [restr, hx, vectorDfw_apply, HL_apply, Dfw, hmul, h₀, h₁, Ad]
      · simp [restr, hx]
    rw [hZ, n2_zero]
    split_ifs
    · exact hW
    · exact le_rfl
  obtain ⟨x, hx, z, hzx, hz⟩ := hTouch
  have hq : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra he
    exact hz (by simp [h, hWDir, Domains.hpu, he])
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let r := sM S q.1
  have hr : 0 < r := sM_pos (S := S) q.1
  have hyQ : y.1 ∈ ptsQ hM hR (q := q) := Finset.mem_filter.mpr
    ⟨y.2, x, bc_of_mem_blk S.toDomSeq y.2 hx, z, hzx, dir_cutoff_ne_zero hM hR hD hz⟩
  rw [if_pos ((mem_ptsB hM hR).mpr hyQ)]
  by_cases hp : p ∈ ptsB hM hR q
  swap
  · have hJ₀ : HL h J = 0 := by
      funext i t
      by_cases ht : h t = 0
      · simp [HL_apply, hmul, ht]
      · have hn : t ∉ block(p.1) := by
          intro hb
          have he : (⟨bc S.toDomSeq t, bc_mem_detB S t⟩ : Bp S) = p :=
            Subtype.ext (bc_of_mem_blk S.toDomSeq p.2 hb)
          exact hp (he ▸ dir_cutoff_block_mem hM hR hD ht)
        simp [HL_apply, hmul, hJ i t hn]
    have hv : v = 0 := by dsimp only [v]; rw [hJ₀, map_zero]
    rw [hv, map_zero, map_zero, hZero]
    exact hW
  obtain ⟨yT, hyT, hay, hYT⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq y hyQ
  obtain ⟨pT, hpT, hap, hpB⟩ := stencil_block_copy hM hR hme heM hD hM3 q hq p ((mem_ptsB hM hR).mp hp)
  let UT : Config N (SequenceAverages.N0 T) := U
  let PT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := P
  let hT : Site (SequenceAverages.N0 T) → ℝ := h
  let m := k / r * s
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hh (t : Site (SequenceAverages.N0 T)) : |hT t| ≤ 1 := by
    have h := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S t)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hSlopeS (t : Fine) : |h (t + unit _ ν) - h t| ≤ m := by
    change |hWDir S hM hR hD q (t + unit (SequenceAverages.N0 S) ν) - hWDir S hM hR hD q t| ≤
      (776 * max Ccut 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k
    simpa only [sh, ite_true] using dir_cutoff_signed_first hM hR hD hCcut hLip q t true ν
  have hSlope (t : Site (SequenceAverages.N0 T)) : |hT (t + unit _ ν) - hT t| ≤ m :=
    hSlopeS (show Fine from t)
  have hsc : S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 := by
    rw [← sc_of_mem_blk S y.2 hx]
    have hn := near_of_ptsQ hM hR hqt hM3 hyQ (bc_of_mem_blk S.toDomSeq y.2 hx)
    exact sc_le_of_near hM hR hqt (x := x) (by linarith only [hn, hr])
  have hSize : m * aB T yT ≤ k * S.L := by
    let M := (S.L : ℝ) ^ S.mM
    have he : r = M * (S.L : ℝ) ^ (q.1 : ℕ) * s := by
      dsimp only [r, M, sM, sp, s]
      change _ = _ * _ * eta S.L S.k
      push_cast
      ring
    have hr' : s * aB S y / r ≤ (S.L : ℝ) := by
      refine (div_le_iff₀ hr).2 ?_
      rw [he]
      have hpow : aB S y ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL hsc
      have hM₁ : 1 ≤ M := one_le_pow₀ hL
      have hu := mul_le_mul_of_nonneg_left hpow hs.le
      rw [pow_succ] at hu
      have hm := mul_le_mul_of_nonneg_right hM₁
        (by positivity : 0 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * s)
      nlinarith only [hu, hm]
    rw [hay]
    exact (le_of_eq (by dsimp only [m]; ring)).trans (mul_le_mul_of_nonneg_left hr' hk)
  have hJT : SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc pT.1) pT.1) : Set (Site (SequenceAverages.N0 T))) J :=
    fun i t ht => hJ i t fun he => ht (hpB t he)
  have hLocal := clipped_vector_forward_cutoff_l2 UT PT hC (hKernel hq) yT pT ν hT hh hm
    (fun t _ => hSlope t) hSize J hJT
  let V := vectorDfw (s : ℂ) U ν (HL h v)
  have hFw : vectorDfw (S := T) (s : ℂ) UT ν (HL h v) = V := by
    funext i t
    exact (vectorDfw_apply (S := T) (s : ℂ) UT ν (HL h v) i t).trans
      (vectorDfw_apply (S := S) (s : ℂ) U ν (HL h v) i t).symm
  change n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1) : Set (Site (SequenceAverages.N0 T)))
      (vectorDfw (S := T) (s : ℂ) UT ν (HL h v))) ≤ _ at hLocal
  rw [hFw, hap] at hLocal
  let YT : Finset Fine := Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1
  have hSub : Y ⊆ YT := hYT
  refine ((n2_restr_mono hSub V).trans hLocal).trans ?_
  have hd : S.dF y.1 p.1 ≤ T.dF yT.1 pT.1 := by
    rw [hyT, hpT]
    exact dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y.1 p.1
  have he : Real.exp (-(ρ * T.dF yT.1 pT.1)) ≤ Real.exp (-(σ * S.dF y.1 p.1)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd hσ, mul_le_mul_of_nonneg_right hσρ (T.dF_nonneg yT.1 pT.1)]
  have hn := n2_nonneg J
  have hp₀ := aB_pos S p
  change (s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) *
    Real.exp (-(ρ * T.dF yT.1 pT.1)) * n2 J ≤ W
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hn

/-- The first vector Green approximation maps a single-block source
to a forward output gradient with an exponentially decaying block
Hilbert–Schmidt norm. Only the at most 48 cubes meeting the output
stencil contribute. -/
theorem vector_dirichlet_first_approx_Dfw_l2
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {Ccut ρ σ C : ℝ}
    (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (ν : Fin 4)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p : Bp S) (J : Forms) (hJ : SuppIn (↑(block(p.1)) : Set Fine) J) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (WalkIdentities.G0 H F J))) ≤
      48 * ((s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) *
        Real.exp (-(σ * S.dF y.1 p.1)) * n2 J) := by
  classical
  dsimp only
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let s := SequenceAverages.a0 S
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let W := (s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) *
    Real.exp (-(σ * S.dF y.1 p.1)) * n2 J
  let D := vectorDfw (s : ℂ) U ν
  let Y := (↑(block(y.1)) : Set Fine)
  have hW : 0 ≤ W := by
    have hs := SequenceAverages.a0_pos S
    have hp := aB_pos S p
    have hJ := n2_nonneg J
    dsimp only [W, k]
    positivity
  have hTerm (q : (WalkBridge.toScales S hM hR).Idx) :
      n2 (restr Y (D ((H q * F q * H q) J))) ≤ if y ∈ ptsB hM hR q then W else 0 :=
    vector_dirichlet_factor_Dfw_l2_original hM hR hme heM hD hG U hM3 q
      hCcut hLip hσ hσρ hC ν (hKernel q) y p J hJ
  have hSplit : restr Y (D (WalkIdentities.G0 H F J)) =
      ∑ q, restr Y (D ((H q * F q * H q) J)) := by
    rw [WalkIdentities.G0, LinearMap.sum_apply, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr Y (D (WalkIdentities.G0 H F J))) ≤ 48 * W
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => hTerm q).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (((Finset.univ.filter fun q : (WalkBridge.toScales S hM hR).Idx =>
      y ∈ ptsB hM hR q).card : ℕ) : ℝ) ≤ 48 := by exact_mod_cast card_ptsB_le hM hR hM3 y
  exact mul_le_mul_of_nonneg_right hc hW

set_option maxHeartbeats 2100000 in
-- The source spacing of the differentiated Green factor cancels the inverse source profile.
/-- Apply the differentiated first approximation to a form with an
inverse-spacing block profile. The output has order zero in the
physical Hilbert–Schmidt block norm. -/
theorem vector_dirichlet_first_approx_Dfw_l2_profile
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM) {Ccut ρ σ τ C B c : ℝ}
    (hCcut : 0 ≤ Ccut) (hLip : ∀ x z, |prof x - prof z| ≤ Ccut * |x - z|)
    (hτ : 0 ≤ τ) (hτσ : 2 * τ ≤ σ) (hσρ : σ ≤ ρ) (hC : 0 ≤ C) (hB : 0 ≤ B) (ν : Fin 4)
    (hKernel : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorL2Kernel T U (vectorCubeGreen hM hR hme heM hD hG U q) ρ C)
    (y p₀ : Bp S) (hsum : ∑ p : Bp S, Real.exp (-(τ * S.dF y.1 p.1)) ≤ c)
    (J : Forms) (hJ : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) J) ≤
      (SequenceAverages.a0 S * aB S p)⁻¹ * B * Real.exp (-(τ * S.dF p.1 p₀.1))) :
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let s := SequenceAverages.a0 S
    let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
    n2 (restr (↑(block(y.1)) : Set Fine) (vectorDfw (s : ℂ) U ν (WalkIdentities.G0 H F J))) ≤
      (48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) * c * B *
        Real.exp (-(τ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let s := SequenceAverages.a0 S
  let k := 776 * max Ccut 3 * (S.L : ℝ) + 3
  let K := 48 * C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)
  let DG := vectorDfw (s : ℂ) U ν * WalkIdentities.G0 H F
  let Bk (p : Bp S) : Set Fine := ↑(block(p.1))
  let Jb (p : Bp S) := restr (Bk p) J
  let E := Real.exp (-(τ * S.dF y.1 p₀.1))
  have hK : 0 ≤ K := by dsimp only [K, k]; positivity
  have hs := SequenceAverages.a0_pos S
  have hσ : 0 ≤ σ := by linarith only [hτ, hτσ]
  have hpart : J = ∑ p : Bp S, Jb p := by
    refine split_eq Finset.univ Bk ?_ J ?_
    · intro i _ j _ hij
      refine Set.disjoint_left.mpr fun x hi hj => hij (Subtype.ext ?_)
      exact (bc_of_mem_blk S.toDomSeq i.2 hi).symm.trans (bc_of_mem_blk S.toDomSeq j.2 hj)
    · intro i x hx
      exact (hx ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ (Finset.mem_univ _) (mem_blk_bc S x)).elim
  have hTerm (p : Bp S) : n2 (restr (Bk y) (DG (Jb p))) ≤
      (K * B * E) * Real.exp (-(τ * S.dF y.1 p.1)) := by
    have hp := aB_pos S p
    let W := Real.exp (-(σ * S.dF y.1 p.1))
    let Ep := Real.exp (-(τ * S.dF p.1 p₀.1))
    have key := vector_dirichlet_first_approx_Dfw_l2 hM hR hme heM hD hG U hM3
      hCcut hLip hσ hσρ hC ν hKernel y p (Jb p) (restr_supp _ _)
    have hE : W * Ep ≤ E * Real.exp (-(τ * S.dF y.1 p.1)) := by
      dsimp only [W, Ep, E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (S.dF_triangle y.1 p.1 p₀.1) hτ,
        mul_le_mul_of_nonneg_right hτσ (S.dF_nonneg y.1 p.1)]
    calc
      _ ≤ K * (s * aB S p) * W * n2 (Jb p) := key.trans_eq (by
        change 48 * ((s * aB S p) * (C * Real.exp (4 * ρ) * (3 * S.L + k * S.L)) * W * n2 (Jb p)) = _
        dsimp only [K]
        ring)
      _ ≤ K * (s * aB S p) * W * ((s * aB S p)⁻¹ * B * Ep) :=
        mul_le_mul_of_nonneg_left (hJ p) (by dsimp only [W]; positivity)
      _ = K * B * (W * Ep) := by
        have he : s * aB S p * (s * aB S p)⁻¹ = 1 :=
          mul_inv_cancel₀ (mul_pos hs hp).ne'
        calc
          _ = (s * aB S p * (s * aB S p)⁻¹) * (K * B * (W * Ep)) := by ring
          _ = _ := by rw [he, one_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE (mul_nonneg hK hB)).trans_eq (by ring)
  have hSplit : restr (Bk y) (DG J) = ∑ p : Bp S, restr (Bk y) (DG (Jb p)) := by
    rw [hpart, map_sum]
    funext i x
    simp only [restr, Finset.sum_apply]
    split_ifs <;> simp
  change n2 (restr (Bk y) (DG J)) ≤ K * c * B * E
  rw [hSplit]
  refine (Finset.le_sum_of_subadditive (fun v : Forms => n2 v) n2_zero.le n2_add _ _).trans ?_
  refine (Finset.sum_le_sum fun p _ => hTerm p).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by dsimp only [E]; positivity)).trans_eq (by ring)

end WalkLocal
end CoreLean
