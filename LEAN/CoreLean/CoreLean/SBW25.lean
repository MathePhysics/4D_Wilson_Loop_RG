module

public import CoreLean.SBW24
public import CoreLean.SupW14

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `𝒵_□` at a configuration with the global data

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "For `𝒵_□` let `ν` be data at
a point `y₁ ∈ □`, `F ≔ 𝒬_□ν`, and `w ≔ G'_□F` … By `eq:domain-difference-values` … `Z_□w` vanishes on `□̃²`; at the other
sites `d(y(z), y₁) ≥ M_w/L³ − 2` … so that `𝒵_□` has the block bound … in `□̃⁶`." At a configuration `V` whose links
and the transports of the sequence and of the local sequence at most double the norms, with the kernel bound of `C_□`
at the rate `θ ≤ (7/8)δ` and the frame of the local sequence of `local_value`:
* `Z1_apply`: `𝒵_□ν = Z_□G'_□𝒬_□ν`;
* `zConst`: the constant `32B_se^{3θ}e^{-(θ/4)(M/L³-2)}L⁸`, `B_s = C_l·2b_E·L⁸e^θc`;
* `Z1_single`: the block norm of `𝒵_□(Zδ_{y'})` at `y'' ∈ □̃⁶` is at most `zConst·a_{j(y'')}^{-4}e^{-(θ/4)d(y'', y')}‖Z‖`
  (`Gq_single` with `local_value`, then `Zq_val_far`, and `vbs_ratio` for the spacings);
* `Z1_HB_frame`: `HasBlockBound` of `𝒵_□` in `□̃⁶`, `(zConst, -4, θ/4)`, from data into sources (`Q1op_single_sum`,
  `Q1op_single_zero`, `Zq_vanish_far`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`𝒵_□ν = Z_□G'_□𝒬_□ν`.** -/
lemma Z1_apply {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
    (ν : Fine → Mat) :
    (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
        Q1op hG hM hR hme heM hD q U : Op) ν =
      Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
        (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q U ν)) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  simp only [Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ ha,
    one_smul]
  rfl

omit [NeZero N] in
/-- **The constant of the block bound of `𝒵_□`**: `32B_se^{3θ}e^{-(θ/4)(M/L³-2)}L⁸` with `B_s = C_l·2b_E·L⁸e^θc`. -/
def zConst (S : SeqDom) (Cl bE c θ : ℝ) : ℝ :=
  32 * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
    Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 8

omit [NeZero N] in
lemma zConst_nonneg (S : SeqDom) {Cl bE c : ℝ} (θ : ℝ) (hCl : 0 ≤ Cl) (hbE : 0 ≤ bE) (hc : 0 ≤ c) :
    0 ≤ zConst S Cl bE c θ := by
  unfold zConst
  have hL : (0 : ℝ) ≤ (S.L : ℝ) ^ 8 := by positivity
  have h1 : 0 ≤ Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c * Real.exp (6 * (θ / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl (by linarith)) hL) (Real.exp_pos _).le) hc)
      (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) (Real.exp_pos _).le) hL

open scoped Classical in
include hme heM in
/-- **The block norm of `𝒵_□` on single data**: at `y'' ∈ □̃⁶`,
`‖𝒵_□(Zδ_{y'})‖_{y''} ≤ zConst·a_{j(y'')}^{-4}e^{-(θ/4)d(y'', y')}‖Z‖`. -/
theorem Z1_single (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hθδ : θ ≤ 7 / 8 * δ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (y' : Bp S) (Z : Mat) (y'' : Bp S) (hy'' : y''.1 ∈ enl q 6) :
    nrmB S ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Q1op hG hM hR hme heM hD q V : Op) (Pi.single y'.1 Z)) y'' ≤
      zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
  classical
  have hsM := sM_pos (S := S) q.1
  have hCl0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (CoreLean.WalkLocal.consts_nonneg (N := N) H).1
  have hbE : 0 ≤ Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) := by positivity
  have hZ0 := zConst_nonneg S θ hCl0 hbE hc
  have hv'' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y''.1).le (-4 : ℤ)
  have hRHS : 0 ≤ zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) :=
    mul_nonneg (mul_nonneg hZ0 hv'') (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  by_cases h0 : hWDir S hM hR hD q y'.1 = 0
  · have e0 : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op)
          (Pi.single y'.1 Z) = 0 := by
      simp only [Module.End.mul_apply, Q1op_single_zero hG hM hR hme heM hD q V y'.1 Z h0, map_zero]
    rw [e0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  -- the data point lies within `(2/3)M_wa_j` of the centre
  have hyc : dist (S.ef y'.1) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 :=
    dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hy'sc : S.toDomSeq.sc y'.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hNear : ∀ y, hWDir S hM hR hD q y ≠ 0 → (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 := fun y hy => by
    have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hy)
    exact sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hy''c : dist (S.ef y''.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy''
  have hy''sc : S.toDomSeq.sc y''.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by push_cast at hy''c; linarith)
  -- the block bound of `A = Eh_□C_□h_□E`
  have hIE := IE_blockBound hG hM hR hme heM hD V hK hθ q hq hlocq
  have hE := corner_pt (S := S) hG DD
  have hA := bb_comp_left_pt hIE (Real.sqrt_nonneg _) hE.2
  have hQ : Q1op hG hM hR hme heM hD q V (Pi.single y'.1 Z) =
      Qsd S V ((blockSiteCorner hG S DD ∘ₗ (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG V q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) (Pi.single y'.1 Z)) := by
    rw [Q1op_apply]; rfl
  -- the local bound of `G'_□𝒬_□(Zδ_{y'})`
  have hw := Gq_single V (blockSiteCorner hG S DD ∘ₗ (hCDir S hM hR hD q *
      blockDirichletLocalInv hM hR hme heM hD hG V q * hCDir S hM hR hD q * blockSiteCorner hG S DD : Op))
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) : Op)
    (bc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (fun z => (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc z))
    (fun z => by positivity) (fun y => hWDir S hM hR hD q y ≠ 0) (j := q.1) hNear hbE hθ hθδ hCl0 hA
    (fun f y hy => A_supp hG hM hR hme heM hD q V f y.1 (Or.inr hy))
    (fun y _ x Z => (hWS y.1 y.2 x Z).2)
    (fun g y₂ hy₂ gs hgs hsupp hb z' => local_value hM hR (inD_of_inDdir S hM hR hD hq) hme heM hM3 V B u hu H hGp
      g y₂.2 (by have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hy₂); linarith) hgs hsupp hb z')
    (fun z => dF_bc_le S z) hsum y' hy'sc Z
  -- the value of `Z_□w`
  have hBs0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
      (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)))) * (S.L : ℝ) ^ 8 *
      Real.exp θ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl0 (by linarith)) (by positivity)) (Real.exp_pos _).le) hc
  have hv' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y'.1).le (-4 : ℤ)
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    (Qsd S V ((blockSiteCorner hG S DD ∘ₗ (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG V q *
      hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) (Pi.single y'.1 Z))) (y' := y'.1) (by linarith) hy'sc
    hBs0 (mul_nonneg hv' (norm_nonneg Z)) (by linarith : (0 : ℝ) ≤ θ / 2) (fun z' => hw z') y''
  have hvb := vbs_ratio (j := q.1) (hNear y'.1 h0) hy''sc
  rw [Z1_apply hG hM hR hme heM hD hq, hQ]
  refine hr.trans ?_
  have hg : WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) * ‖Z‖ ≤
      (S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * ‖Z‖ :=
    mul_le_mul_of_nonneg_right hvb (norm_nonneg _)
  calc _ ≤ 32 * (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
          (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)))) * (S.L : ℝ) ^ 8 *
          Real.exp θ * c * Real.exp (6 * (θ / 2)) *
          ((S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * ‖Z‖)) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
        Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
            (mul_nonneg hBs0 (Real.exp_pos _).le)) (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by unfold zConst; ring

open scoped Classical in
include hme heM in
/-- **The block bound of `𝒵_□` in `□̃⁶`** at a configuration with the global data: `(zConst, -4, θ/4)`, from data into
sources. -/
theorem Z1_HB_frame (he : 1 ≤ e) (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hθδ : θ ≤ 7 / 8 * δ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V
      (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Q1op hG hM hR hme heM hD q V : Op) (enl q 6)
      (zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c θ) (-4) (θ / 2 / 2) := by
  classical
  have h46 : ∀ {x : Fine}, x ∈ enl q 4 → x ∈ enl q 6 := fun hx => tcube_mono S q.1 _ (by norm_num : 4 ≤ 6) hx
  have hQ1 := (Q1_blockBound hG hM hR hme heM hD V hK hθ q hq hlocq fun y _ x Z => (hWS y.1 y.2 x Z).2).1
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · -- `𝒵_□` reads the data on `□̃⁴ ⊆ □̃⁶`
    have hr : (pointDataKind (N := N) (S := S)).rest (enl q 4) f =
        (pointDataKind (N := N) (S := S)).rest (enl q 4) ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      funext x
      change (if x ∈ enl q 4 then f x else 0) = if x ∈ enl q 4 then (if x ∈ enl q 6 then f x else 0) else 0
      by_cases h4 : x ∈ enl q 4
      · rw [if_pos h4, if_pos h4, if_pos (h46 h4)]
      · rw [if_neg h4, if_neg h4]
    have e : Q1op hG hM hR hme heM hD q V f =
        Q1op hG hM hR hme heM hD q V ((pointDataKind (N := N) (S := S)).rest (enl q 6) f) := by
      rw [hQ1 f, hr, ← hQ1]
    simp only [Module.End.mul_apply]
    rw [e]
  · -- `𝒵_□` vanishes on the blocks whose centre lies outside `□̃⁶`
    refine le_antisymm ((sourceKind_le_nrmB V _ y).trans (nrmB_le_of le_rfl fun x hx => ?_)) (supSet_nonneg _ _)
    have hsupp : ∀ z, z ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM →
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q V f) z = 0 :=
      fun z hz => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Q1op hG hM hR hme heM hD q V f) hz
    have hbx : bc S.toDomSeq x ∉ enl q 6 := by rw [bc_of_mem_blk S.toDomSeq y.2 hx]; exact hy
    rw [Z1_apply hG hM hR hme heM hD hq, Zq_vanish_far hme heM hD he hq V _ hsupp hbx, norm_zero]
  · -- the sum over single data
    have hdec : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op) f =
        ∑ y' : Bp S, (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op)
            (Pi.single y'.1 (f y'.1)) := by
      simp only [Module.End.mul_apply]
      rw [Q1op_single_sum hG hM hR hme heM hD q V f, map_sum, map_sum]
    refine (sourceKind_le_nrmB V _ y).trans ?_
    rw [hdec]
    refine (nrmB_sum_le _ _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun y' _ => ?_
    by_cases h6 : y'.1 ∈ enl q 6
    · rw [if_pos h6]
      exact Z1_single hG hM hR hme heM hD hM3 hq V hU hWS hWT hRM2 hR1 hK hθ hc hlocq B u hu H hGp hθδ hsum y'
        (f y'.1) y hy
    · rw [if_neg h6]
      have h0 : hWDir S hM hR hD q y'.1 = 0 := by
        by_contra h
        exact h6 (h46 (mem_enl4_of_hW hM hR hD q h))
      have e0 : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op)
            (Pi.single y'.1 (f y'.1)) = 0 := by
        simp only [Module.End.mul_apply, Q1op_single_zero hG hM hR hme heM hD q V y'.1 (f y'.1) h0, map_zero]
      rw [e0]
      exact nrmB_le_of le_rfl fun x _ => by simp

end WalkFamilies
end CoreLean

end
