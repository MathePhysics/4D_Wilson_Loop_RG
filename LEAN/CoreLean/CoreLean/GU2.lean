module

public import CoreLean.GU1

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^u_□ = Z_□G'_□𝒢_□` on a source in one block

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `𝒵^u_□ ≔ Z_□G'_□𝒢_□`. Let `J` be a source
supported in the block of `y'` with `‖J‖_∞ ≤ g`. If the block does not meet the support of `h_□`, `𝒢_□J = 0`
(`gwG_piece_zero`). Otherwise `y'` lies within `2M_wa_j` of the centre of `□` (`src_piece_near`); the block bound of
`𝒢_□` gives `‖𝒢_□J‖_{∞,Δ(y₂)} ≤ b_𝒢a_{j(y₂)}e^{-κd(y₂, y')}g`, the blocks of `𝒢_□J` lie near `□` (`gwG_piece_near`), and
`a_{j(y₂)} ≤ L²a_{j(y')}`; `local_value` and `P_piece_sum` bound `G'_□𝒢_□J` at every site, and `Zq_val_far` bounds
`Z_□G'_□𝒢_□J` on the blocks, with the factor `e^{-(θ/4)(M/L³ − 2)}`. At `y'' ∈ □̃⁶`, `a_{j(y')} ≤ L²a_{j(y'')}`.
* `gwZU`, `gwZU_apply`, `vbs_le_two`, `blk1_single_sum`, `zUConst`, `gwZU_single`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)

/-- **`𝒵^u_□ = Z_□G_q𝒢_□`**, from sources (`1`-forms) to sources. -/
def gwZU {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Forms →ₗ[ℂ] (Fine → Mat) :=
  ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U : Op)) ∘ₗ
    gwG hG hM hR hme heM hD U q

lemma gwZU_apply {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    gwZU hme heM hD hG hq U J = Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (gwG hG hM hR hme heM hD U q J)) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  unfold gwZU
  simp only [LinearMap.comp_apply, Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul,
    mul_inv_cancel₀ ha, one_smul]
  rfl

omit [NeZero N] in
/-- `a_{j(y₂)} ≤ L²a_{j(y')}` when `j(y₂) ≤ j(y') + 2`. -/
lemma vbs_le_two {y₂ y' : Fine} (h : S.toDomSeq.sc y₂ ≤ S.toDomSeq.sc y' + 2) :
    WalkLocal.vectorBlockSpacing S y₂ ≤ (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y' := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  unfold WalkLocal.vectorBlockSpacing
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc y₂ ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ S.toDomSeq.sc y' := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  nlinarith

open scoped Classical in
omit [NeZero N] hD in
/-- **The source sum of a source in one block**: `Σ_{y'' ∈ X}e^{-κd(y, y'')}‖J‖_{∞,Δ(y'')} ≤ e^{-κd(y, y')}g`. -/
lemma blk1_single_sum (U : Config N (SequenceAverages.N0 S)) (X : Set Fine) (κ : ℝ) (y : Fine) (J : Forms)
    (y' : Bp S) (hJ : ∀ μ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → J μ x = 0) {gs : ℝ} (hgs : 0 ≤ gs)
    (hJb : ∀ μ x, ‖J μ x‖ ≤ gs) :
    ∑ y'' ∈ Finset.univ.filter (fun y'' : Bp S => y''.1 ∈ X),
      Real.exp (-(κ * S.dF y y''.1)) * (sourceKind1 (N := N) (S := S)).blk U J y'' ≤
      Real.exp (-(κ * S.dF y y'.1)) * gs := by
  have hterm : ∀ y'' : Bp S, Real.exp (-(κ * S.dF y y''.1)) * (sourceKind1 (N := N) (S := S)).blk U J y'' ≤
      if y'' = y' then Real.exp (-(κ * S.dF y y'.1)) * gs else 0 := by
    intro y''
    rw [src1_eq]
    split_ifs with h
    · subst h
      refine mul_le_mul_of_nonneg_left (supSet_le _ _ hgs fun x _ => ?_) (Real.exp_pos _).le
      exact (pi_norm_le_iff_of_nonneg hgs).2 fun μ => hJb μ x
    · have h0 : supSet J (blockOf y'' : Set Fine) ≤ 0 := by
        refine supSet_le _ _ le_rfl fun x hx => ?_
        have hx' : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y''.1) y''.1 := hx
        have hn : x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 := by
          intro hx2
          apply h
          exact Subtype.ext ((bc_of_mem_blk S.toDomSeq y''.2 hx').symm.trans (bc_of_mem_blk S.toDomSeq y'.2 hx2))
        refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun μ => ?_
        rw [hJ μ x hn, norm_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0
  calc _ ≤ ∑ y'' ∈ Finset.univ.filter (fun y'' : Bp S => y''.1 ∈ X),
        (if y'' = y' then Real.exp (-(κ * S.dF y y'.1)) * gs else 0) := Finset.sum_le_sum fun y'' _ => hterm y''
    _ ≤ Real.exp (-(κ * S.dF y y'.1)) * gs := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity

omit [NeZero N] in
/-- **The constant of the block bound of `𝒵^u_□`**: `32(C_lb_𝒢L²e^θc·e^{3θ})e^{-(θ/4)(M/L³ − 2)}L²`. -/
def zUConst (S : SeqDom) (Cl bG c θ : ℝ) : ℝ :=
  32 * (Cl * bG * (S.L : ℝ) ^ 2 * Real.exp θ * c * Real.exp (6 * (θ / 2))) *
    Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.L : ℝ) ^ 2

omit [NeZero N] in
lemma zUConst_nonneg (S : SeqDom) {Cl bG c : ℝ} (θ : ℝ) (hCl : 0 ≤ Cl) (hbG : 0 ≤ bG) (hc : 0 ≤ c) :
    0 ≤ zUConst S Cl bG c θ := by
  unfold zUConst; positivity

open scoped Classical in
/-- **`𝒵^u_□` on a source in one block**: at `y'' ∈ □̃⁶`,
`‖𝒵^u_□J‖_{∞,Δ(y'')} ≤ zUConst·a_{j(y'')}e^{-(θ/4)d(y'', y')}g` for `J` supported in `Δ(y')` with `‖J‖_∞ ≤ g`. -/
theorem gwZU_single (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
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
    {bG κ θ c : ℝ} (hbG : 0 ≤ bG) (hθ : 0 ≤ θ) (hθκ : θ ≤ κ) (hθδ : θ ≤ 7 / 8 * δ) (hc : 0 ≤ c)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwG hG hM hR hme heM hD V q) (enl q 4)
      bG 1 κ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (J : Forms) (y' : Bp S) (hJ : ∀ μ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → J μ x = 0)
    {gs : ℝ} (hgs : 0 ≤ gs) (hJb : ∀ μ x, ‖J μ x‖ ≤ gs) (y'' : Bp S) (hy'' : y''.1 ∈ enl q 6) :
    nrmB S (gwZU hme heM hD hG hq V J) y'' ≤
      zUConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)) bG c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (1 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * gs) := by
  have hsM := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCl0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (CoreLean.WalkLocal.consts_nonneg (N := N) H).1
  have hZ0 := zUConst_nonneg S θ hCl0 hbG hc
  have hv'' := (WalkLocal.vectorBlockSpacing_pos S y''.1).le
  have hRHS : 0 ≤ zUConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)) bG c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (1 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * gs) := by
    rw [zpow_one]; positivity
  by_cases hh : ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1, hWDir S hM hR hD q x ≠ 0
  swap
  · push_neg at hh
    have h0 := gwG_piece_zero hme heM hD hG V q J y' hJ hh
    have e0 : gwZU hme heM hD hG hq V J = 0 := by
      show ((Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V *
        Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) V : Op)) (gwG hG hM hR hme heM hD V q J) = 0
      rw [h0, map_zero]
    rw [e0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  obtain ⟨x₀, hx₀, h0⟩ := hh
  obtain ⟨hy'c, -, hy'sc, hy'sc2⟩ := src_piece_near hD hq y' hx₀ h0
  have hy''c : dist (S.ef y''.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy''
  have hy''sc2 : (q.1 : ℕ) ≤ S.toDomSeq.sc y''.1 + 1 :=
    sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by push_cast at hy''c; linarith)
  set w := gwG hG hM hR hme heM hD V q J with hwd
  -- the block norms of `w = 𝒢_□J`
  have hwB : ∀ y₂ : Bp S, nrmB S w y₂ ≤
      bG * WalkLocal.vectorBlockSpacing S y₂.1 * (Real.exp (-(κ * S.dF y₂.1 y'.1)) * gs) := by
    intro y₂
    rw [← sourceKind_blk_eq V w y₂]
    by_cases h4 : y₂.1 ∈ enl q 4
    · refine (hGB.2.2 J y₂ h4).trans ?_
      rw [zpow_one]
      exact mul_le_mul_of_nonneg_left (blk1_single_sum V (enl q 4) κ y₂.1 J y' hJ hgs hJb)
        (mul_nonneg hbG (WalkLocal.vectorBlockSpacing_pos S y₂.1).le)
    · rw [hGB.2.1 J y₂ h4]
      have := (WalkLocal.vectorBlockSpacing_pos S y₂.1).le
      positivity
  have hK₀ : 0 ≤ bG * ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y'.1) * gs := by
    have := (WalkLocal.vectorBlockSpacing_pos S y'.1).le
    positivity
  -- the block pieces of `w`
  have hpb : ∀ (y₂ : Bp S) x, ‖blockPiece w y₂ x‖ ≤
      bG * ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y'.1) * gs * Real.exp (-(θ * S.dF y₂.1 y'.1)) := by
    intro y₂ x
    by_cases hP : blockPiece w y₂ = 0
    · rw [hP, Pi.zero_apply, norm_zero]; positivity
    by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1
    · have hnear := gwG_piece_near hme heM hD hG V hq J y₂ hP
      have hsc2 : S.toDomSeq.sc y₂.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
      have hvb := vbs_le_two (S := S) (y₂ := y₂.1) (y' := y'.1) (by omega)
      have hE : Real.exp (-(κ * S.dF y₂.1 y'.1)) ≤ Real.exp (-(θ * S.dF y₂.1 y'.1)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hθκ ENNReal.toReal_nonneg))
      have h1 : ‖blockPiece w y₂ x‖ ≤ nrmB S w y₂ := by
        simp only [blockPiece, if_pos hx]
        exact norm_le_nrmB w y₂ hx
      refine h1.trans ((hwB y₂).trans ?_)
      have hv2 := (WalkLocal.vectorBlockSpacing_pos S y₂.1).le
      have hv1 := (WalkLocal.vectorBlockSpacing_pos S y'.1).le
      have hb2 : 0 ≤ bG * ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y'.1) := by positivity
      calc bG * WalkLocal.vectorBlockSpacing S y₂.1 * (Real.exp (-(κ * S.dF y₂.1 y'.1)) * gs)
          ≤ bG * ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y'.1) *
              (Real.exp (-(θ * S.dF y₂.1 y'.1)) * gs) := by gcongr
        _ = _ := by ring
    · rw [blockPiece_of_not_mem _ y₂ hx, norm_zero]; positivity
  -- the local bound of `G'_□w`
  have hw := P_piece_sum
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) : Op)
    (bc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (fun z => (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc z))
    (fun z => by positivity) (fun y => dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    hθ hθδ hCl0 hK₀ w y'.1 (fun y₂ hP => gwG_piece_near hme heM hD hG V hq J y₂ hP) hpb
    (fun g y₂ hy₂ gs hgs hsupp hb z' => local_value hM hR (inD_of_inDdir S hM hR hD hq) hme heM hM3 V B u hu H hGp
      g y₂.2 hy₂ hgs hsupp hb z')
    (fun z => dF_bc_le S z) hsum
  -- `Z_□` on `G'_□w`
  have hBs0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) * bG * (S.L : ℝ) ^ 2 *
      Real.exp θ * c := by positivity
  have hv' := (WalkLocal.vectorBlockSpacing_pos S y'.1).le
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    w (y' := y'.1) hy'c hy'sc hBs0 (mul_nonneg hv' hgs) (by linarith : (0 : ℝ) ≤ θ / 2)
    (fun z' => (hw z').trans (le_of_eq (by ring))) y''
  have hvb := vbs_le_two (S := S) (y₂ := y'.1) (y' := y''.1) (by omega)
  rw [gwZU_apply hme heM hD hG hq]
  refine hr.trans ?_
  rw [zpow_one]
  have hE1 := (Real.exp_pos (6 * (θ / 2))).le
  have hE2 := (Real.exp_pos (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))).le
  have hE3 := (Real.exp_pos (-(θ / 2 / 2 * S.dF y''.1 y'.1))).le
  calc 32 * (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) * bG * (S.L : ℝ) ^ 2 *
          Real.exp θ * c * Real.exp (6 * (θ / 2)) * (WalkLocal.vectorBlockSpacing S y'.1 * gs)) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
        Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1))
      ≤ 32 * (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) * bG * (S.L : ℝ) ^ 2 *
          Real.exp θ * c * Real.exp (6 * (θ / 2)) *
            ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y''.1 * gs)) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
        Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) := by gcongr
    _ = _ := by unfold zUConst; ring

end WalkFamilies
end CoreLean

end
