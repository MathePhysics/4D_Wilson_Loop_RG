module

public import CoreLean.SBW28

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bound of `𝒵'_□` at a configuration with the global data

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9937): "In the same way, with the
local block bound … of `G'^2_□` and `a^□(z')² ≤ L⁴a_{j(y₁)}²`, `𝒵'_□` has the block bound `(K'_Ze^{-δM_w/(8L³)}, -2, δ/16)`
in `□̃⁶`." For single data `Zδ_{y'}` at a point where `h_□` does not vanish, `w₁ = G'_□𝒬_□(Zδ_{y'})` has the local bound of
`Gq_single`; it takes values in `𝔤^c` (`w1_pi`), so the second `G'_□` has the block kernel of `Gp'_kernel_pi`, and
`second_local_gen` gives the local bound of `G'_□w₁` about `y'`; `Zq_val_far` bounds `Z_□G'_□w₁`, and
`𝒵'_□(Zδ_{y'}) = a₀²Z_□G'_□w₁` (`Z2_apply`). The spacings: `a₀²L^{2(j+1)}a_{j(y')}^{-4} ≤ L⁸a_{j(y'')}^{-2}`.
* `z2Const`, `Z2_single`, `Z2_HB_frame`: HasBlockBound of `𝒵'_□` in `□̃⁶`, `(z2Const, -2, θ/4)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal CompressedInverse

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

omit [NeZero N] in
/-- **The constant of the block bound of `𝒵'_□`**: `32B_lB_sc_Te^{3θ}e^{-(θ/4)(M/L³-2)}L⁸`, `B_s = C_l·2b_E·L⁸e^θc`. -/
def z2Const (S : SeqDom) (Cl bE c cT Bl θ : ℝ) : ℝ :=
  32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * Real.exp (6 * (θ / 2))) *
    Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 8

omit [NeZero N] in
lemma z2Const_nonneg (S : SeqDom) {Cl bE c cT Bl : ℝ} (θ : ℝ) (hCl : 0 ≤ Cl) (hbE : 0 ≤ bE) (hc : 0 ≤ c)
    (hcT : 0 ≤ cT) (hBl : 0 ≤ Bl) : 0 ≤ z2Const S Cl bE c cT Bl θ := by
  unfold z2Const
  have hL : (0 : ℝ) ≤ (S.L : ℝ) ^ 8 := by positivity
  have h1 : 0 ≤ Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl (by linarith)) hL) (Real.exp_pos _).le) hc
  have h2 : 0 ≤ Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * Real.exp (6 * (θ / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hBl h1) hcT) (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) (Real.exp_pos _).le) hL

open scoped Classical in
include hme heM in
/-- **The block norm of `𝒵'_□` on single data**: at `y'' ∈ □̃⁶`,
`‖𝒵'_□(Zδ_{y'})‖_{y''} ≤ z2Const·a_{j(y'')}^{-2}e^{-(θ/4)d(y'', y')}‖Z‖`. -/
theorem Z2_single (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWSc : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWTc : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x,
      Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x ∈ G.complexified)
    {α : ℝ} (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) V α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))))
    (hcommT : ∀ f, piF0 hG Set.univ (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) f) =
      DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (piF0 hG Set.univ f))
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c cT : ℝ} (hK0 : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (hcT : 0 ≤ cT)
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
    (hθδ : θ ≤ 7 / 8 * δ) (hθd : θ ≤ 7 / 8 * dsf0 S)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(θ / 2 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT)
    (y' : Bp S) (Z : Mat) (y'' : Bp S) (hy'' : y''.1 ∈ enl q 6) :
    nrmB S ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Q1op hG hM hR hme heM hD q V : Op)
          (Pi.single y'.1 Z)) y'' ≤
      z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c cT
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
  classical
  have hsM := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCl0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (CoreLean.WalkLocal.consts_nonneg (N := N) H).1
  have hbE : 0 ≤ Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) := by positivity
  have hBl : 0 ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  have hZ0 := z2Const_nonneg S θ hCl0 hbE hc hcT hBl
  have hv'' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y''.1).le (-2 : ℤ)
  have hRHS : 0 ≤ z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) c cT
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) :=
    mul_nonneg (mul_nonneg hZ0 hv'') (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  by_cases h0 : hWDir S hM hR hD q y'.1 = 0
  · have e0 : (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
          Q1op hG hM hR hme heM hD q V : Op) (Pi.single y'.1 Z) = 0 := by
      simp only [Module.End.mul_apply, Q1op_single_zero hG hM hR hme heM hD q V y'.1 Z h0, map_zero]
    rw [e0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  -- the geometry of the data point and of `y''`
  have hyc : dist (S.ef y'.1) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 :=
    dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hy'sc : S.toDomSeq.sc y'.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hNear : ∀ y, hWDir S hM hR hD q y ≠ 0 → (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 := fun y hy => by
    have := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD hy)
    exact sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hy''c : dist (S.ef y''.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy''
  have hy''sc : S.toDomSeq.sc y''.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by push_cast at hy''c; linarith)
  -- the first `G'_□`
  have hIE := IE_blockBound hG hM hR hme heM hD V hK0 hθ q hq hlocq
  have hE := corner_pt (S := S) hG DD
  have hA := bb_comp_left_pt hIE (Real.sqrt_nonneg _) hE.2
  have hQ : Q1op hG hM hR hme heM hD q V (Pi.single y'.1 Z) =
      Qsd S V ((blockSiteCorner hG S DD ∘ₗ (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG V q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) (Pi.single y'.1 Z)) := by
    rw [Q1op_apply]; rfl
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
  -- the first `G'_□` takes values in `𝔤^c`
  have hwπ := w1_pi hG hM hR hme heM hD hq V hUc (fun y hy x _ => hWSc y hy x) (fun y hy x _ => hWTc y hy x)
    (by rw [← scalarCubeDir_univ hM hR hme heM hD hq]; exact hK) (Pi.single y'.1 Z)
  rw [hQ] at hwπ
  -- the second `G'_□`
  have hP := Gp'_kernel_pi hG hM hR hme heM hD hq V hUc (fun y hy x _ => hWTc y hy x) hframe hK hcommT _ hwπ
  have hBs0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
      (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)))) * (S.L : ℝ) ^ 8 *
      Real.exp θ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl0 (by linarith)) (by positivity)) (Real.exp_pos _).le) hc
  have hv' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y'.1).le (-4 : ℤ)
  have hw2 := second_local_gen (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
    _ S.dF (fun a b c => S.dF_triangle a b c)
    (fun a b => dF_cube_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq) (r := 0) (by norm_num) a b)
    (J := (q.1 : ℕ) + 1) (fun x => CoreLean.WalkLocal.sc_cube_le_succ hM hR (inD_of_inDdir S hM hR hD hq) hme heM x) (y' := y'.1)
    (Λ := (S.L : ℝ)) hL1 hBs0 hBl (by linarith : (0 : ℝ) ≤ θ / 2) (by linarith : 2 * (θ / 2) ≤ 7 / 8 * dsf0 S)
    (mul_nonneg hv' (norm_nonneg Z)) (fun x => hw x) hP hsumT
  -- `Z_□` on the second `G'_□`
  have hBs2 : 0 ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
      (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
        (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
        (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
        (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)))) * (S.L : ℝ) ^ 8 *
        Real.exp θ * c) * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * cT :=
    mul_nonneg (mul_nonneg (mul_nonneg hBl hBs0) (by positivity)) hcT
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (Qsd S V ((blockSiteCorner hG S DD ∘ₗ (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG V q *
        hCDir S hM hR hD q * blockSiteCorner hG S DD : Op)) (Pi.single y'.1 Z))))
    (y' := y'.1) (by linarith) hy'sc hBs2 (mul_nonneg hv' (norm_nonneg Z)) (by linarith : (0 : ℝ) ≤ θ / 2)
    (fun z' => hw2 z') y''
  have hvb := vbs_ratio_Z2 (j := q.1) (hNear y'.1 h0) hy''sc
  -- `𝒵'_□ = a₀²Z_□G'_□G'_□𝒬_□`
  rw [Z2_apply hG hM hR hme heM hD hq, hQ]
  refine (nrmB_smul_le _ _ y'').trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  set Cl := Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
    (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
    (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) with hCld
  set bE := Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) with hbEd
  set Bl := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) with hBld
  set E6 := Real.exp (6 * (θ / 2)) with hE6
  set EM := Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) with hEM
  set Ed := Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) with hEd
  set v' := WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) with hv'd
  set v'' := WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) with hv''d
  have hK1 : 0 ≤ 32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖ := by
    have := (Real.exp_pos (6 * (θ / 2))).le
    have := (Real.exp_pos (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))).le
    have := (Real.exp_pos (-(θ / 2 / 2 * S.dF y''.1 y'.1))).le
    have h5 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hBl) hBs0) hcT) (Real.exp_pos (6 * (θ / 2))).le)
      (Real.exp_pos (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))).le)
      (Real.exp_pos (-(θ / 2 / 2 * S.dF y''.1 y'.1))).le) (norm_nonneg Z)
    exact h5
  calc SequenceAverages.a0 S ^ 2 * (32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) *
        (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * cT * E6 * (v' * ‖Z‖)) * EM * Ed)
      = (32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖) *
          (SequenceAverages.a0 S ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * v') := by ring
    _ ≤ (32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖) *
          ((S.L : ℝ) ^ 8 * v'') := mul_le_mul_of_nonneg_left hvb hK1
    _ = _ := by unfold z2Const; ring

end WalkFamilies
end CoreLean

end
