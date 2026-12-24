module

public import CoreLean.GD28

@[expose] public section

/-! # `lem:g-walks`: the normalised constants of the factors

For each family of a factor of `R_G` and for the family of `G_0`, the number `n` with constant `a₀^k·n` or `n/M_w`
(`gw_seq`), as a function of the sequence which depends on it through `L` only (`*_congr`), and the bound of the
constant of the family by it.
* `nAf`, `nBf`, `nZPf`, `nQ1`, `nZRf`, `nZR2f`, `nRhof`, `nGf`, `nZUf`, `rhoT`, `nTf`, `nKf`, `nCff`, `nB0f` with their
  congruences and bounds. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable (N : ℕ)

lemma sGC_congr {S T : SeqDom} (h : S.L = T.L) (α δ : ℝ) :
    scalarGradientCoeff S N α δ = scalarGradientCoeff T N α δ := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  simp only [scalarGradientCoeff, Cg, Cd, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, h]

lemma Cg_nonneg' (S : SeqDom) (δ α : ℝ) (hα : 0 ≤ α) : 0 ≤ Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α := by
  have h1 : 0 ≤ LocalLaplacian.KH (1 / 2) := by have := SFLocal.KH_ge (1 / 2) (by norm_num); linarith
  have h2 : 0 ≤ LocalLaplacian.KD (1 / 2) := by have := SFLocal.KD_ge (1 / 2) (by norm_num) (by norm_num); linarith
  unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
  positivity

/-- `𝒜_□`: `B_𝒜 = a₀·nAf`. -/
def nAf (aP : ℝ) (T : SeqDom) : ℝ :=
  2 * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) aP) * (T.L : ℝ) ^ 2 *
    Real.exp (4 * (7 / 8 * dsf0 T))

lemma nAf_congr {S T : SeqDom} (h : S.L = T.L) (aP : ℝ) : nAf N aP S = nAf N aP T := by
  unfold nAf
  rw [Cg_congr h, dsf0_congr h, Csc_congr h, h]

lemma gwA_const (S : SeqDom) (aP : ℝ) :
    gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) aP) (dsf0 S) =
      SequenceAverages.a0 S * nAf N aP S :=
  gwAConst_eq S N _ _

/-- `ℬ_□`: `B_ℬ = a₀·nBf`, with the summation constant `c₁(½, θ_C/2)`. -/
def nBf (aP : ℝ) (T : SeqDom) : ℝ :=
  (T.toContSeq).c1 (1 / 2) (thetaC T N / 2) * (T.L : ℝ) ^ 4 * (nAf N aP T * (Real.sqrt N * (2 / xiC N) * 2))

lemma nBf_congr {S T : SeqDom} (h : S.L = T.L) (aP : ℝ) : nBf N aP S = nBf N aP T := by
  unfold nBf
  rw [nAf_congr N h, CoreLean.SFBounds.c1_congr h, thetaC_congrL h, h]

lemma gwB_const (S : SeqDom) (aP : ℝ) :
    gwBConst (N := N) S ((S.toContSeq).c1 (1 / 2) (thetaC S N / 2))
      (gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) aP) (dsf0 S)) (KcC S N) =
      SequenceAverages.a0 S * nBf N aP S := by
  rw [gwA_const, gwBConst_eq]
  rfl

/-- `𝒵^P_□`: `B ≤ nZPf/M_w`. -/
def nZPf (T : SeqDom) : ℝ :=
  32 * (Real.sqrt N * Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (6 * (7 / 8 * dsf0 T)) * 2) *
    (Real.exp (2 * (7 / 8 * dsf0 T / 2)) * ((T.L : ℝ) ^ 3 / (7 / 8 * dsf0 T / 2)))

lemma nZPf_congr {S T : SeqDom} (h : S.L = T.L) : nZPf N S = nZPf N T := by
  unfold nZPf
  rw [Cv_congr h, dsf0_congr h, Csc_congr h, h]

lemma zP_const (S : SeqDom) :
    zPConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) (dsf0 S) ≤
      nZPf N S / (S.L : ℝ) ^ S.mM :=
  zPConst_le S (mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)) (dsf0_pos S)

/-- `𝒬¹_□`: the constant `2√N√N·2/ξ`. -/
def nQ1 : ℝ := 2 * (Real.sqrt N * (Real.sqrt N * (2 / xiC N)))

lemma q1_const (S : SeqDom) : 2 * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) = nQ1 N := by
  unfold nQ1
  rw [mul_assoc (Real.sqrt N) (KcC S N), KcC_a0]

lemma bE_eq (S : SeqDom) : Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4) =
    Real.sqrt N * (Real.sqrt N * (2 / xiC N)) := by
  rw [mul_assoc (Real.sqrt N) (KcC S N), KcC_a0]

/-- `𝒵^ρ_□`: `B ≤ nZRf/M_w`. -/
def nZRf (T : SeqDom) : ℝ :=
  32 * (Real.sqrt N * Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
      (2 * (Real.sqrt N * (Real.sqrt N * (2 / xiC N)))) * (T.L : ℝ) ^ 8 * Real.exp (thetaC T N) *
      (T.toContSeq).c1 (1 / 2) (thetaC T N) * Real.exp (6 * (thetaC T N / 2))) *
    (T.L : ℝ) ^ 8 * (Real.exp (thetaC T N / 2) * (4 * (T.L : ℝ) ^ 3 / thetaC T N))

lemma nZRf_congr {S T : SeqDom} (h : S.L = T.L) : nZRf N S = nZRf N T := by
  unfold nZRf
  rw [Cv_congr h, dsf0_congr h, Csc_congr h, thetaC_congrL h, CoreLean.SFBounds.c1_congr h, h]

lemma zR_const (S : SeqDom) :
    zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
      (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
      ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N) ≤ nZRf N S / (S.L : ℝ) ^ S.mM := by
  rw [bE_eq]
  exact zConst_le S (mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)) (by unfold xiC; positivity)
    (c1_nonneg (S := S) _ _) (thetaC_pos S N)

/-- `𝒵^ρ'_□`: `B ≤ nZR2f/M_w`. -/
def nZR2f (T : SeqDom) : ℝ :=
  32 * (Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 T)) *
      (Real.sqrt N * Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        (2 * (Real.sqrt N * (Real.sqrt N * (2 / xiC N)))) * (T.L : ℝ) ^ 8 * Real.exp (thetaC T N) *
        (T.toContSeq).c1 (1 / 2) (thetaC T N)) * (T.toContSeq).c1 1 (dirichletBlockRate T N) *
      Real.exp (6 * (thetaC T N / 2))) * (T.L : ℝ) ^ 8 * (Real.exp (thetaC T N / 2) * (4 * (T.L : ℝ) ^ 3 / thetaC T N))

lemma nZR2f_congr {S T : SeqDom} (h : S.L = T.L) : nZR2f N S = nZR2f N T := by
  unfold nZR2f
  rw [Cv_congr h, dsf0_congr h, Csc_congr h, thetaC_congrL h, CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h, CoreLean.WalkLocal.dirichletBlockRate_congr h,
    scalarValueCoeff_congr h, h]

lemma zR2_const (S : SeqDom) :
    z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
      (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
      ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
      (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N) ≤ nZR2f N S / (S.L : ℝ) ^ S.mM := by
  rw [bE_eq]
  exact z2Const_le S (mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _)) (by unfold xiC; positivity)
    (c1_nonneg (S := S) _ _) (c1_nonneg (S := S) _ _) (mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _))
    (thetaC_pos S N)

/-- `ρ₁`: `B ≤ nRhof/M_w`. -/
def nRhof (T : SeqDom) : ℝ :=
  (T.toContSeq).c1 1 (dirichletBlockRate T N) * (T.L : ℝ) ^ 4 *
    (4 * Real.sqrt N ^ 2 * (T.toContSeq).c1 1 (dirichletBlockRate T N) * (T.L : ℝ) ^ 2 *
      (Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 T))) ^ 2 * (Real.sqrt N * (2 / xiC N)) *
      (2 * (T.L : ℝ) ^ 3 / thetaC T N))

lemma nRhof_congr {S T : SeqDom} (h : S.L = T.L) : nRhof N S = nRhof N T := by
  unfold nRhof
  rw [CoreLean.SFBounds.c1_congr h, CoreLean.WalkLocal.dirichletBlockRate_congr h, scalarValueCoeff_congr h, dsf0_congr h, thetaC_congrL h, h]

lemma rho_const (S : SeqDom) : rho1Const S N ≤ nRhof N S / (S.L : ℝ) ^ S.mM :=
  rho1Const_le S N

/-- `𝒢_□`: the bound `nGf` of `gwGbE`. -/
def nGf (C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ : ℝ) (T : SeqDom) : ℝ :=
  4 * (4 * (4 * (2 * (Real.sqrt N * gwKg T N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (T.L : ℝ) ^ 2 * cb) *
      Real.exp (2 * (7 / 8 * dsf1 T N)) * 2) * T.L * ((T.L : ℝ) * Real.exp (7 / 8 * dsf1 T N)) +
    (776 * max C 3 * T.L + 3) * (Real.sqrt N * gwKv T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb) *
      Real.exp (2 * (7 / 8 * dsf1 T N)) * 2)) * Real.exp (2 * (7 / 8 * dsf1 T N))))

lemma nGf_congr {S T : SeqDom} (h : S.L = T.L) (C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ : ℝ) :
    nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ S = nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ T := by
  unfold nGf
  rw [gwKg_congr h, gwKv_congr h, dsf1_congr h, h]

lemma gwG_const (S : SeqDom) (e m' : ℕ) (C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ : ℝ) :
    gwGbE S N e m' (776 * max C 3 * S.L + 3) (WalkLocal.gwA S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
      (WalkLocal.gwB S N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb)) (7 / 8 * dsf1 S N) ≤
      nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ S := by
  have hL : (0 : ℝ) ≤ S.L := by positivity
  exact gwGbE_le S N e m' (by have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num); positivity) _ _ _ _ _ _
    _ _ _

lemma nGf_nonneg (T : SeqDom) (C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ : ℝ) :
    0 ≤ nGf N C cb KoW CW' Koₜ Cₜ KoW₂ CW'₂ Koₜ₂ Cₜ₂ T := by
  have h1 : 0 ≤ gwKg T N KoW₂ CW'₂ Koₜ₂ Cₜ₂ (18 * (T.L : ℝ) ^ 2 * cb) := abs_nonneg _
  have h2 : 0 ≤ gwKv T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb) := abs_nonneg _
  have h3 : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
  unfold nGf
  positivity

/-- The rate `θ` of `𝒵^u_□`. -/
def thZU (T : SeqDom) : ℝ := min (7 / 8 * dsf1 T N) (7 / 8 * dsf0 T)

lemma thZU_congr {S T : SeqDom} (h : S.L = T.L) : thZU N S = thZU N T := by
  unfold thZU
  rw [dsf1_congr h, dsf0_congr h]

/-- `𝒵^u_□`: `B ≤ nZUf/M_w`. -/
def nZUf (nG : ℝ) (T : SeqDom) : ℝ :=
  32 * (Real.sqrt N * Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * nG * (T.L : ℝ) ^ 2 * Real.exp (thZU N T) *
      (T.toContSeq).c1 (1 / 2) (thZU N T) * Real.exp (6 * (thZU N T / 2))) *
    (T.L : ℝ) ^ 2 * (Real.exp (thZU N T / 2) * (4 * (T.L : ℝ) ^ 3 / thZU N T))

lemma nZUf_congr {S T : SeqDom} (h : S.L = T.L) (nG : ℝ) : nZUf N nG S = nZUf N nG T := by
  unfold nZUf
  rw [Cv_congr h, dsf0_congr h, Csc_congr h, thZU_congr N h, CoreLean.SFBounds.c1_congr h, h]

/-- The rate `ρ` of `𝒯⁵_□`. -/
def rhoT (T : SeqDom) : ℝ := min (thetaC T N) (thZU N T)

lemma rhoT_congr {S T : SeqDom} (h : S.L = T.L) : rhoT N S = rhoT N T := by
  unfold rhoT
  rw [thetaC_congrL h, thZU_congr N h]

/-- `𝒯⁵_□`: `B ≤ a₀·nTf/M_w`. -/
def nTf (aP nG : ℝ) (T : SeqDom) : ℝ :=
  ((T.toContSeq).c1 1 (rhoT N T / 16) * (T.L : ℝ) ^ 2 *
      ((Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) aP)) * 2 *
        ((T.toContSeq).c1 1 (rhoT N T / 16) * (T.L : ℝ) ^ 2 *
          (Real.sqrt N * (2 / xiC N) * (2 * (Real.sqrt N * (Real.sqrt N * Cv T (dsf0 T) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4))))) * (32 * (T.L : ℝ) ^ 3 / rhoT N T))) +
    (T.toContSeq).c1 1 (rhoT N T / 16) * (T.L : ℝ) ^ 2 *
      ((Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) aP)) * 2 *
        ((T.toContSeq).c1 1 (rhoT N T / 16) * (T.L : ℝ) ^ 2 *
          (Real.sqrt N * (2 / xiC N) * (2 * (Real.sqrt N * (Real.sqrt N * Cv T (dsf0 T) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4))) * (16 * (T.L : ℝ) ^ 3 / rhoT N T)))))) * (T.L : ℝ) *
    Real.exp (2 * (rhoT N T / 2 / 2 / 2)) * (nG * (T.toContSeq).c1 (1 / 2) (rhoT N T / 16))

lemma nTf_congr {S T : SeqDom} (h : S.L = T.L) (aP nG : ℝ) : nTf N aP nG S = nTf N aP nG T := by
  unfold nTf
  rw [CoreLean.SFBounds.c1_congr h, CoreLean.SFBounds.c1_congr h, rhoT_congr N h, Cg_congr h, Cv_congr h, dsf0_congr h, Csc_congr h, h]

lemma t5_const [NeZero N] (S : SeqDom) {aP bG nG : ℝ} (haP : 0 ≤ aP) (hbG : 0 ≤ bG) (hG : bG ≤ nG) :
    t5Const S N (S.L : ℝ)
      (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))
      (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) aP))
      (KcC S N) ((S.toContSeq).c1 1 (rhoT N S / 16)) (rhoT N S) bG ((S.toContSeq).c1 (1 / 2) (rhoT N S / 16)) ≤
      SequenceAverages.a0 S * (nTf N aP nG S / (S.L : ℝ) ^ S.mM) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have ha := SequenceAverages.a0_pos S
  have hρ : 0 < rhoT N S := by
    unfold rhoT thZU
    exact lt_min (thetaC_pos S N) (lt_min (by have := dsf1_pos S N; positivity) (by have := dsf0_pos S; positivity))
  have hcT := c1_nonneg (S := S) 1 (rhoT N S / 16)
  have hcS := c1_nonneg (S := S) (1 / 2) (rhoT N S / 16)
  have hg : 0 ≤ Real.sqrt N * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Cv_nonneg S _ _))
  have hd : 0 ≤ Real.sqrt N * (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) aP) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Cg_nonneg' N S _ _ haP))
  rw [mul_assoc (SequenceAverages.a0 S ^ 2) (Real.sqrt N), mul_assoc (SequenceAverages.a0 S ^ 2) (Real.sqrt N)]
  refine (t5Const_le S N hL.le hd hg hcT hρ hbG hcS).trans ?_
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hX.le) ha.le
  unfold nTf
  gcongr

/-- `K(h_□)G_□h_□`: the constant is `nKf/M_w`. -/
def nKf (KoW CW' Koₜ Cₜ C1 C2 cb : ℝ) (T : SeqDom) : ℝ :=
  vectorEllipticConstant T N (10 * (18 * (T.L : ℝ) ^ 2 * cb) * T.L) 3 (7 / 8 * dsf1 T N) C1 C2
    (gwKv T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb)) (gwKg T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb))

lemma nKf_congr {S T : SeqDom} (h : S.L = T.L) (KoW CW' Koₜ Cₜ C1 C2 cb : ℝ) :
    nKf N KoW CW' Koₜ Cₜ C1 C2 cb S = nKf N KoW CW' Koₜ Cₜ C1 C2 cb T := by
  unfold nKf
  rw [vEC_congr h, gwKv_congr h, gwKg_congr h, dsf1_congr h, h]

lemma gwK_const (S : SeqDom) (KoW CW' Koₜ Cₜ C1 C2 cb : ℝ) :
    gwKbS S S N KoW CW' Koₜ Cₜ C1 C2 (18 * (S.L : ℝ) ^ 2 * cb) =
      nKf N KoW CW' Koₜ Cₜ C1 C2 cb S / (S.L : ℝ) ^ S.mM := rfl

/-- `P_{□,1}(h_□)G_□h_□`: the constant is `nCff/M_w`. -/
def nCff [NeZero N] (KoW CW' Koₜ Cₜ C1 cb : ℝ) (T : SeqDom) : ℝ :=
  gwCbN T N (gwKv T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb)) C1 (18 * (T.L : ℝ) ^ 2 * cb)

lemma nCff_congr [NeZero N] {S T : SeqDom} (h : S.L = T.L) (KoW CW' Koₜ Cₜ C1 cb : ℝ) :
    nCff N KoW CW' Koₜ Cₜ C1 cb S = nCff N KoW CW' Koₜ Cₜ C1 cb T := by
  unfold nCff gwCbN gwCbLn projectionMixedCoefficient
  rw [gwKv_congr h, CoreLean.SFBounds.c1_congr h, gwCrate_congr h, sGC_congr N h, scalarValueCoeff_congr h, dsf0_congr h, h]

lemma gwC_const [NeZero N] (S : SeqDom) (KoW CW' Koₜ Cₜ C1 cb : ℝ) :
    gwCb S S N (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) C1 (18 * (S.L : ℝ) ^ 2 * cb) =
      nCff N KoW CW' Koₜ Cₜ C1 cb S / (S.L : ℝ) ^ S.mM :=
  gwCb_eq S N _ _ _

/-- `h_□G_□h_□`: the constant is `nB0f`. -/
def nB0f (KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β : ℝ) (T : SeqDom) : ℝ :=
  4 * ffKn T N (gwKv T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb)) (gwKg T N KoW CW' Koₜ Cₜ (18 * (T.L : ℝ) ^ 2 * cb))
    (gwFh T N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (T.L : ℝ) ^ 2 * cb) β) C1 C2

lemma nB0f_congr {S T : SeqDom} (h : S.L = T.L) (KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β : ℝ) :
    nB0f N KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β S = nB0f N KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β T := by
  unfold nB0f ffKn
  rw [gwKv_congr h, gwKg_congr h, gwFh_congr h, dsf1_congr h, h]

lemma gwF_const (S : SeqDom) (KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β : ℝ) :
    4 * ((SequenceAverages.a0 S)⁻¹ * ffK S S N
      (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) (gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
      (gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb) β) C1 C2) / SequenceAverages.a0 S =
      nB0f N KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 cb β S :=
  ffB0_eq S N _ _ _ _ _

end WalkFamilies
end CoreLean

end
