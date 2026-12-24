module

public import CoreLean.PropagatorsCorGaugeTrivial
public import CoreLean.WalkClippedBlockKernel

@[expose] public section

/-! Physical projection and block-inverse kernels at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SequenceAverages SequenceIndex SequenceOperators
  SmallFieldBlocks SmallFieldDecay BlockCalc SFLocal
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form[" T "]" => Fine[T] → Mat
local notation "spacing[" T "," y "]" => (a0 T * aB T y)
local notation "oneC" => RelativeAverage.oneC (N := N)

theorem CPg_congr {T R : SeqDom} (h : T.L = R.L) (N : ℕ) (δ α : ℝ) :
    ScalarHyp.CPg T N δ α = ScalarHyp.CPg R N δ α := by
  unfold ScalarHyp.CPg Cg Cd Cv C2 CTh CF Ksf Ksfb Csc
  simp only [c1_congr h, thetaB_congr h, h]

open Classical in
private theorem block_inverse_single {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S))
    (D : Set Fine[S]) (y p : Bp S) (Z : Mat) :
    blockSiteInverse hG S D V (Pi.single p.1 Z) y.1 =
      blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
        (Pi.single (toBP S p.1 p.2) Z) (toBP S y.1 y.2) := by
  change extB S (blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (RpL S (Pi.single p.1 Z))) y.1 = _
  rw [restrict_single_det S p.1 p.2 Z]
  exact dite_eq_left y.2
-- Apply the existing small-field operator estimates to point data before rescaling.
/-- The four physical projection kernels and the block inverse of (vii)
under the gauge-trivial hypotheses, with one rate and coefficient. -/
theorem retained_projection_kernels_of_gauge_trivial
    (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r C : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ C ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        RetainedProjectionKernelClaims hG
          (AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)) ΩD r C := by
  classical
  have hN := NeZero.pos N
  have hL := R.three_le_L
  obtain ⟨mB, hmB, cB, hcB, hBlock⟩ := blockInv_kernel_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mP, _, cP, hcP, hValue⟩ := Ps_kernel_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mG, _, cG, hcG, hGrad⟩ := Ps_gradient_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mD, _, cD, hcD, hDiv⟩ := Ps_Dstar_sfG G hGc hG hN hconn R.L hL
  obtain ⟨mS, _, hSize⟩ := M_choice R.L N
  let m := max mB (max mP (max mG (max mD mS)))
  let αsf := min cB (min cP (min cG cD))
  let θ := thetaB R N (dsf0 R)
  let r := (7 / 32 : ℝ) * θ
  let CB := 2 / gammaB N
  let CP := max 0 (CPk R N (dsf0 R))
  let CD := max 0 (ScalarHyp.CPg R N (dsf0 R) αsf)
  let C := Real.sqrt N * max CB (max CP (4 * (R.L : ℝ) * CD))
  have hαsf : 0 < αsf := lt_min hcB (lt_min hcP (lt_min hcG hcD))
  have hθ : 0 < θ := thetaB_pos' R N (dsf0_pos R)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hCD : 0 ≤ CD := le_max_left _ _
  have hC : 0 ≤ C := by dsimp only [C, CB, gammaB]; positivity
  refine ⟨m, hmB.trans (le_max_left _ _), αsf / (R.L : ℝ) ^ 2, r, C,
    div_pos hαsf (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), hr, hC, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hαSmall hAc hA
  obtain ⟨hmB, hmP, hmG, hmD, hmS⟩ :
    mB ≤ S.mM ∧ mP ≤ S.mM ∧ mG ≤ S.mM ∧ mD ≤ S.mM ∧ mS ≤ S.mM := by
      simpa only [m, max_le_iff] using hm
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun x => (u x)⁻¹) A)
  let v (x : Site (SequenceAverages.N0 S)) := (u x)⁻¹
  let U := AverageHolo.moveC ((oneC).gauge u) (truncD S D A)
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let a := a0 S
  let invBlock (y : Bp S) := (aB S y)⁻¹
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ αsf := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hαSmall
  have hXsf : RegFieldOn S D X αsf := ⟨fun i x μ hx hi hj =>
      (hX.hA i x μ hx hi hj).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun i x μ ν hx hx' hi hi' =>
      (hX.hdA i x μ ν hx hx' hi hi').trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hθS : thetaB S N (dsf0 S) = θ := by
    rw [dsf0_congr hSL, thetaB_congr hSL]
  have hCP : CPk S N (dsf0 S) ≤ CP := by
    rw [dsf0_congr hSL, CPk_congr hSL]
    exact le_max_right _ _
  have hCG : ScalarHyp.CPg S N (dsf0 S) αsf ≤ CD := by
    rw [dsf0_congr hSL, CPg_congr hSL]
    exact le_max_right _ _
  have hC₀ : Real.sqrt N * CB ≤ C :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
  have hC₁ : Real.sqrt N * CP ≤ C :=
    mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hC₂ : Real.sqrt N * (4 * (R.L : ℝ) * CD) ≤ C :=
    mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hL₁ : (1 : ℝ) ≤ R.L := by exact_mod_cast R.Lpos
  have hC₃ : Real.sqrt N * CD ≤ C :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hCD (by linarith)) (Real.sqrt_nonneg _)).trans hC₂
  have hGrad' := hGrad S hSL hmG hR X αsf D hWide.hwide hXsf hαsf.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hXc u hu
  have hDiv' := hDiv S hSL hmD hR X αsf D hWide.hwide hXsf hαsf.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hXc u hu
  have hValue' := hValue S hSL hmP hR X αsf D hWide.hwide hXsf hαsf.le
    ((min_le_right _ _).trans (min_le_left _ _)) hXc u hu
  have hBlock' := hBlock S hSL hmB hR X αsf D hWide.hwide hXsf hαsf.le
    (min_le_left _ _) hXc u hu
  rw [hCfg, hθS] at hGrad' hDiv' hValue'
  have hsp (y : Bp S) : 0 < spacing[S,y] := mul_pos (a0_pos S) (aB_pos S y)
  have hinvBlock (y : Bp S) : 0 ≤ invBlock y := inv_nonneg.mpr (aB_pos S y).le
  have hFour (y : Bp S) : spacing[S,y] ^ (-4 : ℤ) = a ^ (-4 : ℤ) * aB S y ^ (-4 : ℤ) :=
    mul_zpow _ _ _
  have hzpow (x : ℝ) : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
  have hDecay (y p : Bp S) :
      Real.exp (-(θ * dB S y p)) ≤ Real.exp (-(r * dB S y p)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by dsimp only [r]; linarith) (dB_nonneg S y p)))
  have hRatio (y p : Bp S) :
      invBlock p * Real.exp (-(r * dB S y p)) ≤ (R.L : ℝ) * invBlock y * Real.exp (-((r / 2) * dB S y p)) := by
    have hη := (hSize S hSL hmS hR).hRMF
    rw [hθS] at hη
    have hη' : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ r / 2 := by
      convert hη using 1
      dsimp only [r]
      ring
    -- Use the actual separation bound, whose exponent is at most half the kernel rate.
    have hE' : invBlock p ≤ (R.L : ℝ) * invBlock y * Real.exp ((r / 2) * dB S y p) := by
      refine (aB_dn S y p).trans ?_
      rw [← hSL]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hη' (dB_nonneg S y p)))
        (mul_nonneg (Nat.cast_nonneg _) (hinvBlock y))
    calc
      _ ≤ ((R.L : ℝ) * invBlock y * Real.exp ((r / 2) * dB S y p)) *
          Real.exp (-(r * dB S y p)) := mul_le_mul_of_nonneg_right hE' (Real.exp_pos _).le
      _ = (R.L : ℝ) * invBlock y *
          (Real.exp ((r / 2) * dB S y p) * Real.exp (-(r * dB S y p))) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 2 <;> ring
  unfold RetainedProjectionKernelClaims
  intro D' P'
  constructor
  · intro y p Z
    let b := toBP S y.1 y.2
    let b' := toBP S p.1 p.2
    let Z' := Ad (SFCov.uB S u b')⁻¹ Z
    have hSingle : (fun q => Ad (SFCov.uB S u q)
        ((Pi.single b' Z' : BPt S → Mat) q)) = Pi.single b' Z := by
      funext q
      by_cases hq : q = b'
      · subst q
        simp [Z', ← Ad_mul]
      · simp [Pi.single_eq_of_ne hq, Ad]
    have h := hBlock' b b' Z'
    rw [hSingle, ptOfBP_toBP S y.1 y.2, ptOfBP_toBP S p.1 p.2] at h
    change hs (blockInvD S hG (fun _ => True) (fun W => LogM (W : Mat))
      ((cfgX (truncD S D X)).gauge u) 1 D (Pi.single b' Z) b) ≤ _ at h
    rw [hCfg, ← block_inverse_single hG U D y p Z] at h
    have hZ' : hs Z' ≤ ‖Z‖ := by
      refine (hs_le_opNorm hN _).trans_eq ?_
      dsimp only [Z']
      exact SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu _))) Z
    have hI : hs (blockSiteInverse hG S D U (Pi.single p.1 Z) y.1) ≤
        CB * spacing[S,y] ^ (-4 : ℤ) * Real.exp (-(θ * dB S y p)) * ‖Z‖ := by
      rw [← aB_zpow_neg_four S y] at h
      change hs (blockSiteInverse hG S D U (Pi.single p.1 Z) y.1) ≤
        (a ^ 4)⁻¹ * (aB S y ^ (-4 : ℤ) *
          (CB * Real.exp (-thetaB S N (dsf0 S) * dB S y p) * hs Z')) at h
      rw [hθS, neg_mul] at h
      have hm : 0 ≤ CB * spacing[S,y] ^ (-4 : ℤ) * Real.exp (-(θ * dB S y p)) := by
        dsimp only [CB, gammaB]
        exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg (hsp y).le _)) (Real.exp_pos _).le
      refine h.trans ?_
      convert mul_le_mul_of_nonneg_left hZ' hm using 1 <;>
        simp only [hFour, zpow_neg, zpow_ofNat, CB, gammaB, dB] <;> ring
    rw [projectionMiddleKernel_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg (hsp p).le _)]
    have hq : 0 ≤ spacing[S,p] ^ (-4 : ℤ) := zpow_nonneg (hsp p).le _
    have hy : 0 ≤ spacing[S,y] ^ (-4 : ℤ) := zpow_nonneg (hsp y).le _
    refine (mul_le_mul_of_nonneg_left ((opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _))) hq).trans ?_
    calc
      _ = (Real.sqrt N * CB) * spacing[S,y] ^ (-4 : ℤ) * spacing[S,p] ^ (-4 : ℤ) *
          Real.exp (-(θ * dB S y p)) * ‖Z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ hy) hq)
          (hDecay y p) (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
  · intro y p Z hZ J hJ x hx x' hx' f g c K
    have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
    have hbc' := bc_of_mem_blk S.toDomSeq p.2 hx'
    let E := Real.exp (-(r * dB S y p))
    let E' := Real.exp (-((r / 2) * dB S y p))
    let Q := aB S p ^ (-4 : ℤ)
    have hQ : 0 ≤ Q := zpow_nonneg (aB_pos S p).le _
    have hE : E ≤ E' := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))
    have hsum (Z : Mat) :
        (∑ z : Site (SequenceAverages.N0 S),
          ((S.L : ℝ) ^ (4 * S.toDomSeq.sc (bc S.toDomSeq z)))⁻¹ *
            Real.exp (-(r * S.dF y.1 (bc S.toDomSeq z))) *
            hs ((Pi.single x' Z : Form[S]) z)) = Q * E * hs Z := by
      rw [Finset.sum_eq_single x']
      · rw [Pi.single_eq_same, hbc', ← aB_zpow_neg_four S p]
        rfl
      · intro z _ hz
        simp [Pi.single_eq_of_ne hz, CoreLean.SupportCont.hs_zero]
      · simp
    have hsumJ :
        (∑ z : Site (SequenceAverages.N0 S), ((S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq z))⁻¹ *
          ((S.L : ℝ) ^ (4 * S.toDomSeq.sc (bc S.toDomSeq z)))⁻¹ *
          Real.exp (-(r * S.dF y.1 (bc S.toDomSeq z))) * ∑ ν, hs (g ν z)) =
          invBlock p * Q * E * ∑ ν, hs (J ν) := by
      rw [Finset.sum_eq_single x']
      · simp only [g, Pi.single_eq_same, hbc', ← aB_zpow_neg_four S p]
        rfl
      · intro z _ hz
        simp [g, Pi.single_eq_of_ne hz, CoreLean.SupportCont.hs_zero]
      · simp
    have hV := hValue' (AdF0 v f) x
    obtain ⟨hD₁, hD₂⟩ := hDiv' 0 (AdF1 v g) x
    have hf' : AdF0 u (AdF0 v f) = f := AdF0_inv u f
    have hg' : AdF1 u (AdF1 v g) = g := AdF1_inv u g
    rw [hf', hbc] at hV
    rw [hg', hbc] at hD₁ hD₂
    change hs (P f x) ≤ CPk S N (dsf0 S) * _ at hV
    change hs (P (Ds1L (a : ℂ) U g) x) ≤ _ at hD₁
    simp_rw [show 7 / 32 * θ = r from rfl] at hV hD₁ hD₂
    rw [hsum Z] at hV
    have hg (ν : Fin 4) : hs (Dfw (a : ℂ) U ν (P f) x) ≤
        a⁻¹ * (ScalarHyp.CPg S N (dsf0 S) αsf * invBlock y * (Q * E * hs Z)) := by
      have h := hGrad' ν (AdF0 v f) x
      rw [hf', hbc] at h
      change hs (Dfw (a : ℂ) U ν (P f) x) ≤
        a⁻¹ * (ScalarHyp.CPg S N (dsf0 S) αsf * invBlock y *
          ∑ z : Site (SequenceAverages.N0 S),
            ((S.L : ℝ) ^ (4 * S.toDomSeq.sc (bc S.toDomSeq z)))⁻¹ *
              Real.exp (-(r * S.dF y.1 (bc S.toDomSeq z))) *
              hs ((Pi.single x' Z : Form[S]) z)) at h
      rwa [hsum Z] at h
    rw [hsumJ] at hD₁ hD₂
    have hJhs : (∑ ν, hs (J ν)) ≤ 4 * ‖J‖ := by
      calc
        _ ≤ ∑ _ν : Fin 4, ‖J‖ := Finset.sum_le_sum fun ν _ =>
          (hs_le_opNorm hN _).trans (norm_le_pi_norm J ν)
        _ = _ := by simp
    have hQE : 0 ≤ Q * E := mul_nonneg hQ (Real.exp_pos _).le
    have hPacket : 0 ≤ Q * E * hs Z := mul_nonneg hQE (hs_nonneg _)
    have hJWeight : 0 ≤ invBlock p * Q * E :=
      mul_nonneg (mul_nonneg (hinvBlock p) hQ) (Real.exp_pos _).le
    have hJPacket : 0 ≤ invBlock p * Q * E * ∑ ν, hs (J ν) :=
      mul_nonneg hJWeight (Finset.sum_nonneg fun _ _ => hs_nonneg _)
    have hSp : ∀ b : Bp S, spacing[S,b]⁻¹ = a⁻¹ * invBlock b := by
      intro b
      change (a * aB S b)⁻¹ = a⁻¹ * (aB S b)⁻¹
      rw [mul_inv_rev, mul_comm]
    have hNorm₀ (z : Mat) : ‖c • z‖ ≤ a ^ (-4 : ℤ) * (Real.sqrt N * hs z) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (a0_pos S).le _)]
      exact mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs z) (zpow_nonneg (a0_pos S).le _)
    have hK : K = C * spacing[S,p] ^ (-4 : ℤ) * E' := rfl
    have hp4 : 0 ≤ spacing[S,p] ^ (-4 : ℤ) := zpow_nonneg (hsp p).le _
    have hy1 : 0 ≤ spacing[S,y] ^ (-1 : ℤ) := zpow_nonneg (hsp y).le _
    have hy2 : 0 ≤ spacing[S,y] ^ (-2 : ℤ) := zpow_nonneg (hsp y).le _
    have haInv : 0 ≤ a⁻¹ := inv_nonneg.mpr (a0_pos S).le
    have ha2Inv : 0 ≤ (a ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg a)
    have widen {B W k n : ℝ} (hB : B ≤ C) (hW : W ≤ E') (hW₀ : 0 ≤ W)
        (hk : 0 ≤ k) (hn : 0 ≤ n) :
        B * spacing[S,p] ^ (-4 : ℤ) * W * k * n ≤ K * k * n := by
      rw [hK]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hB hp4) hW hW₀ (mul_nonneg hC hp4)) hk) hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hNorm₀ _).trans ?_
      calc
        _ ≤ a ^ (-4 : ℤ) * (Real.sqrt N * (CP * (Q * E * ‖Z‖))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV.trans ?_)
            (Real.sqrt_nonneg _)) (zpow_nonneg (a0_pos S).le _)
          exact mul_le_mul hCP
            (mul_le_mul_of_nonneg_left (hs_le_opNorm hN Z) hQE) hPacket (le_max_left _ _)
        _ = (Real.sqrt N * CP) * spacing[S,p] ^ (-4 : ℤ) * E * ‖Z‖ := by
          rw [hFour]
          dsimp only [Q]
          ring
        _ ≤ _ := by
          simpa only [mul_one] using widen hC₁ hE (Real.exp_pos _).le zero_le_one (norm_nonneg Z)
    · refine (pi_norm_le_iff_of_nonneg ?_).2 fun ν => ?_
      · rw [hK]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hp4) (Real.exp_pos _).le) hy1)
          (norm_nonneg Z)
      change ‖c • Dfw (a : ℂ) U ν (P f) x‖ ≤ _
      have h := hg ν
      change hs (Dfw (a : ℂ) U ν (P f) x) ≤ _ at h
      refine (hNorm₀ _).trans ?_
      calc
        _ ≤ a ^ (-4 : ℤ) * (Real.sqrt N * (a⁻¹ * (CD * invBlock y * (Q * E * ‖Z‖)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans ?_)
            (Real.sqrt_nonneg _)) (zpow_nonneg (a0_pos S).le _)
          exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hCG (hinvBlock y))
             (mul_le_mul_of_nonneg_left (hs_le_opNorm hN Z) hQE)
             hPacket (mul_nonneg hCD (hinvBlock y))) haInv
        _ = (Real.sqrt N * CD) * spacing[S,p] ^ (-4 : ℤ) * E * spacing[S,y] ^ (-1 : ℤ) * ‖Z‖ := by
          rw [hFour, hzpow, hSp]
          dsimp only [Q]
          ring
        _ ≤ _ := widen hC₃ hE (Real.exp_pos _).le hy1 (norm_nonneg Z)
    · refine (hNorm₀ _).trans ?_
      have h := hD₁
      have hθ₁ : a⁻¹ * (ScalarHyp.CPg S N (dsf0 S) αsf * (invBlock p * Q * E * ∑ ν, hs (J ν))) ≤
          a⁻¹ * (CD * (invBlock p * Q * E * (4 * ‖J‖))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hCG (mul_le_mul_of_nonneg_left hJhs hJWeight)
          hJPacket hCD) haInv
      calc
        _ ≤ a ^ (-4 : ℤ) * (Real.sqrt N * (a⁻¹ * (CD * (invBlock p * Q * E * (4 * ‖J‖))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans hθ₁)
            (Real.sqrt_nonneg _)) (zpow_nonneg (a0_pos S).le _)
        _ = (Real.sqrt N * (4 * CD)) * spacing[S,p] ^ (-4 : ℤ) * (a⁻¹ * (invBlock p * E)) * ‖J‖ := by
          rw [hFour]
          dsimp only [Q]
          ring
        _ ≤ (Real.sqrt N * (4 * CD)) * spacing[S,p] ^ (-4 : ℤ) *
            (a⁻¹ * ((R.L : ℝ) * invBlock y * E')) * ‖J‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hRatio y p) haInv)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hCD)) hp4))
            (norm_nonneg J)
        _ = (Real.sqrt N * (4 * (R.L : ℝ) * CD)) * spacing[S,p] ^ (-4 : ℤ) *
            E' * spacing[S,y] ^ (-1 : ℤ) * ‖J‖ := by rw [hzpow, hSp]; ring
        _ ≤ _ := widen hC₂ le_rfl (Real.exp_pos _).le hy1 (norm_nonneg J)
    · refine (pi_norm_le_iff_of_nonneg ?_).2 fun ν => ?_
      · rw [hK]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC hp4) (Real.exp_pos _).le) hy2)
          (norm_nonneg J)
      change ‖c • Dfw (a : ℂ) U ν (P (Ds1L (a : ℂ) U g)) x‖ ≤ _
      refine (hNorm₀ _).trans ?_
      have h : hs (Dfw (a : ℂ) U ν (P (Ds1L (a : ℂ) U g)) x) ≤
          (a ^ 2)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) αsf * invBlock y *
            (invBlock p * Q * E * ∑ ν, hs (J ν))) := by
        have hh := (hDiv' ν (AdF1 v g) x).2
        rw [hg', hbc] at hh
        simp_rw [show 7 / 32 * θ = r from rfl] at hh
        rwa [hsumJ] at hh
      have hd : (a ^ 2)⁻¹ * (ScalarHyp.CPg S N (dsf0 S) αsf * invBlock y * (invBlock p * Q * E * ∑ ν, hs (J ν))) ≤
          (a ^ 2)⁻¹ * (CD * invBlock y * (invBlock p * Q * E * (4 * ‖J‖))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hCG (hinvBlock y))
          (mul_le_mul_of_nonneg_left hJhs hJWeight) hJPacket (mul_nonneg hCD (hinvBlock y))) ha2Inv
      have ha2 (y : Bp S) : spacing[S,y] ^ (-2 : ℤ) = (a⁻¹ * invBlock y) ^ 2 := by
        rw [zpow_neg, zpow_ofNat, ← inv_pow, hSp]
      calc
        _ ≤ a ^ (-4 : ℤ) * (Real.sqrt N * ((a ^ 2)⁻¹ * (CD * invBlock y * (invBlock p * Q * E * (4 * ‖J‖))))) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans hd)
            (Real.sqrt_nonneg _)) (zpow_nonneg (a0_pos S).le _)
        _ = (Real.sqrt N * (4 * CD)) * spacing[S,p] ^ (-4 : ℤ) *
            ((a ^ 2)⁻¹ * invBlock y * (invBlock p * E)) * ‖J‖ := by rw [hFour]; dsimp only [Q]; ring
        _ ≤ (Real.sqrt N * (4 * CD)) * spacing[S,p] ^ (-4 : ℤ) *
            ((a ^ 2)⁻¹ * invBlock y * ((R.L : ℝ) * invBlock y * E')) * ‖J‖ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hRatio y p) (mul_nonneg ha2Inv (hinvBlock y)))
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hCD)) hp4))
            (norm_nonneg J)
        _ = (Real.sqrt N * (4 * (R.L : ℝ) * CD)) * spacing[S,p] ^ (-4 : ℤ) *
             E' * spacing[S,y] ^ (-2 : ℤ) * ‖J‖ := by rw [ha2, ← inv_pow]; ring
         _ ≤ _ := widen hC₂ le_rfl (Real.exp_pos _).le hy2 (norm_nonneg J)

end CoreLean.WalkLocal
