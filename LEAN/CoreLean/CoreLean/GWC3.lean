module

public import CoreLean.GWC2
public import CoreLean.WalkVectorDirichletProjectionCommGlobal
public import CoreLean.WalkVectorDirichletProjectionUniformForward
public import CoreLean.WalkDirichletProjectionScalarMixed
public import CoreLean.WalkBlockDirichletComm
public import CoreLean.WalkClippedBlockKernel
public import CoreLean.WalkScalarDirichletFrame
public import CoreLean.SBW18
public import CoreLean.SBW31

@[expose] public section

/-! # `lem:g-walks`: `P_{□,1}(h_□)G_□h_□` on a single block at a configuration small on `□̃⁵`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the block bound of `P_{□,1}(h_□)G_□h_□` with
the factor `M_w^{-1}`. At a configuration `V` small on `□̃⁵` whose links and transports of the local sequence lie in
`G^c` and at most double norms:
* the entries of the local block inverse `C_□` decay at the rate `θ_C` (`clipped_cube_block_kernel`), so `C_□` has the
  block bound `(√N K_C, -4, θ_C)` (`block_site_inverse_bound`);
* with the clipped scalar frame and the unit of the local scalar operator (`clipped_scalar_frame_and_bonds`), the mixed
  derivatives `D_κP_□D^*_ν` have the block bound `(b_L, -2, ρ₀/4)` (`clipped_scalar_projection_two_derivative_uniform`), so
  `Q = DP_□D^*` has `(a₀^{-2}·4b_L, -2, ρ₀/4)` (`vector_dirichletDP_BB_of_scalar`);
* with the clipped vector kernel of `G_□` (`clipped_cube_vector_estimates_of_agree`), the commutator `[Q, h_□]G_□h_□` on a
  source supported in one block is bounded by `gwCb·e^{-(ρ₀/16)d}` (`vector_dirichlet_projection_commutator_global`).
The rate is `ρ₀ = min(θ_C, δ_{sf,1})`; the spacing and summation conditions of the local sequence and of the sequence
follow from `r₁(1, ρ₀/64) ≤ L^e` (`spacing_of_r1'`, `block_sum_of_rate_le'`).
* `gwCrate`, `gwCbL`, `gwCb`, `gwC_single_small`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The rate `ρ₀ = min(θ_C, δ_{sf,1})` of `P_{□,1}(h_□)G_□h_□`. -/
def gwCrate (S : SeqDom) (N : ℕ) : ℝ := min (thetaC S N) (dsf1 S N)

lemma gwCrate_pos (S : SeqDom) (N : ℕ) [NeZero N] : 0 < gwCrate S N := lt_min (thetaC_pos S N) (dsf1_pos S N)

/-- The number `b_L` of the mixed derivatives of the local projection. -/
def gwCbL (T : SeqDom) (N : ℕ) [NeZero N] (c A K : ℝ) : ℝ :=
  projectionMixedCoefficient T c (Real.sqrt N * max 0 (scalarGradientCoeff T N A (dsf0 T)))
    (SequenceAverages.a0 T ^ 4 * (Real.sqrt N * K)) (Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 T)))

/-- **The number of the single-block bound of `P_{□,1}(h_□)G_□h_□`.** -/
def gwCb (S T : SeqDom) (N : ℕ) [NeZero N] (Bv C1 A : ℝ) : ℝ :=
  16 * (S.toContSeq).c1 1 (gwCrate S N / 64) * (S.L : ℝ) ^ 4 * Real.sqrt N *
    (4 * gwCbL T N ((S.toContSeq).c1 1 (gwCrate S N / 64)) A (KcC S N)) * Bv * (776 * max C1 3 * S.L + 3) *
    Real.exp (5 * (gwCrate S N / 4 + gwCrate S N / 8)) / (gwCrate S N / 8) / (S.L : ℝ) ^ S.mM

/-- **`P_{□,1}(h_□)G_□h_□` on a single block at a configuration small on `□̃⁵`.** -/
theorem gwC_single_small (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧
      ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (gwCrate S N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q) (V : Config N (SequenceAverages.N0 S)) {α₀ α₁ : ℝ},
        0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α₀ α₁ →
        (∀ μ z, V μ z ∈ G.complexified) →
        (∀ μ z (Z : Mat), ‖Ad (V μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
        (∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
          ∀ x : Site (SequenceAverages.N0 S),
            Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x ∈ G.complexified ∧
            ∀ Z : Mat, ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
              ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
        ∀ {C1 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) →
        ∀ (J : Form1 N (SequenceAverages.N0 S)) (y₀ : Bp S) {m : ℝ}, 0 ≤ m → (∀ μ x, ‖J μ x‖ ≤ m) →
          (∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0) → ∀ μ x,
          ‖gwC hG hM hR hme heM hD V q J μ x‖ ≤
            gwCb S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
              (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
                (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁))) C1 (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) *
              Real.exp (-(gwCrate S N / 4 / 4 * S.dF (bc S.toDomSeq x) y₀.1)) * m := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mV, hmV, aV, KoW, CW', Koₜ, Cₜ, haV, hKer⟩ := clipped_cube_vector_estimates_of_agree G hGc hG hconn
    (2 * h₀ + 1) hL3
  obtain ⟨mK, hmK, aK, haK, hBlk⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mF, hmF, aF, haF, hFr⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  refine ⟨max mV (max mK mF), hmV.trans (le_max_left _ _), min aV (min aK aF), KoW, CW', Koₜ, Cₜ,
    lt_min haV (lt_min haK haF), ?_⟩
  intro S hSh hM3 hM hR e m' hme heM he hm hRe hr1 hD q hq V α₀ α₁ hα₀ hα₁ h32 ha hsmall hVc hVb hWT C1 hC10 hC1
    J y₀ m hm0 hJ hsupp μ x
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hmV' : mV ≤ m' := (le_max_left _ _).trans hm
  have hmK' : mK ≤ m' := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmF' : mF ≤ m' := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have haV' : 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ aV := ha.trans (min_le_left _ _)
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ aK := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ aF := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the rates
  have hρ₀ := gwCrate_pos S N
  have hρθ : gwCrate S N ≤ thetaC S N := min_le_left _ _
  have hρ1 : gwCrate S N ≤ dsf1 S N := min_le_right _ _
  have hθd : thetaC S N ≤ 1 / 64 * dsf0 S := by unfold thetaC; exact min_le_left _ _
  have hd0 := dsf0_pos S
  have hρd0 : gwCrate S N ≤ 7 / 8 * dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) := by
    change gwCrate S N ≤ 7 / 8 * dsf0 S
    linarith
  have hρv : gwCrate S N / 4 ≤ 7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N := by
    rw [dsf1_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl N]
    linarith [dsf1_pos S N]
  -- the spacings and the sums
  have hη : 0 < gwCrate S N / 64 := by positivity
  have hTRM : ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toContSeq).r1 1 (gwCrate S N / 64) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
    have hpe : (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hpe, r1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM]
    exact hr1
  have hSRM : (S.toContSeq).r1 1 (gwCrate S N / 64) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine hr1.trans ?_
    have h1 : S.L ^ e ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
    have h2 : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h1.trans h2
  have hspT := CoreLean.WalkLocal.spacing_of_r1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hη hTRM
  have hspS := CoreLean.WalkLocal.spacing_of_r1 S hη hSRM
  have hcc : 0 ≤ (S.toContSeq).c1 1 (gwCrate S N / 64) := by unfold Summation.ContSeq.c1; positivity
  have hsumT : ∀ r, gwCrate S N / 64 ≤ r → ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(r * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤
          (S.toContSeq).c1 1 (gwCrate S N / 64) := fun r hr y =>
    (CoreLean.WalkLocal.block_sum_of_rate_le (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hη hr hTRM y).trans_eq
      (c1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM _ _)
  -- the block inverse `C_□`
  have hloc := hBlk S hSL hM hR hme heM he hmK' hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl) α₀ α₁ hα₀ hα₁ h32
    haK' q hq hsmall
  have hCb := block_site_inverse_bound hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) V (KcC_nonneg S N) hloc
  have ha0 := SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
  have hcoef : Real.sqrt N * KcC S N = (SequenceAverages.a0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) ^ 4)⁻¹ *
      (SequenceAverages.a0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) ^ 4 * (Real.sqrt N * KcC S N)) := by
    field_simp
  rw [hcoef] at hCb
  have hbC : 0 ≤ SequenceAverages.a0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) ^ 4 *
      (Real.sqrt N * KcC S N) := by
    have := KcC_nonneg S N
    positivity
  have hC := BB_rate_mono (dB_nonneg _) (nrmD_nonneg _)
    (fun y _ => mul_nonneg (mul_nonneg (by positivity) hbC) (zpow_pos (aB_pos _ y) _).le) hρθ hCb
  -- the clipped scalar frame and the unit of the local scalar operator
  obtain ⟨hKV, F, hbond⟩ := hFr S hSL hM hR hme heM he hmF' hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl) α₀ α₁
    hα₀ hα₁ h32 haF' q hq hsmall
  have hKV' : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))) := by
    have hop : scalarCubeOp hM hR hme heM hD V q =
        (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
    rw [hop] at hKV
    exact hKV
  have hcommT := DeltaS_comm_pi (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (fun μ x Z => proj_Ad hG (hVc μ x) Z)
    (fun y hy x _ Z => proj_Ad hG (hWT y hy x).1 Z)
  -- the mixed derivatives of `P_□` and the block bound of `Q`
  have hεR : Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) ≤ gwCrate S N / 4 := by linarith
  have hεCR : 3 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) ≤ gwCrate S N / 8 := by
    have h0 : 0 ≤ Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
        (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) (Nat.cast_nonneg _)
    linarith
  have hrow := fun κ ν => clipped_scalar_projection_two_derivative_uniform hG
    (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) V
    (le_refl (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁))) F hbond hVc hcommT hKV' κ ν hbC hρ₀.le hρd0 hεR hεCR
    (hsumT _ (by linarith)) (fun y hy x _ Z => (hWT y hy x).2 Z) hC
  have hbL : 0 ≤ gwCbL (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
      ((S.toContSeq).c1 1 (gwCrate S N / 64)) (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) (KcC S N) := by
    unfold gwCbL projectionMixedCoefficient
    positivity
  have hQ := vector_dirichletDP_BB_of_scalar hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
    (scalarCubeDir (S := S) hM hR hme heM hD q) hbL hrow
  -- the clipped vector kernel of `G_□`
  have hker := (hKer S hSL hM hR hme heM he hmV' hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl) α₀ α₁ hα₀ hα₁ h32
    haV' q hq hsmall).abs
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hker
  have hker' : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q)
      (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)))
      (gwKg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
        (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁))) := by
    rw [vectorCubeGreen_cubeT hme heM hD hG V hq]
    exact hker
  -- the commutator
  have hγS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ gwCrate S N / 8 / 2 := by linarith
  have hεV : 2 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) ≤ gwCrate S N / 4 / 8 := by linarith
  have hcomm := vector_dirichlet_projection_commutator_global hG hM hR hme heM hD V hM3 q hq J y₀ hm0 hJ hsupp
    (by positivity : (0 : ℝ) ≤ 4 * gwCbL (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N
      ((S.toContSeq).c1 1 (gwCrate S N / 64)) (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) (KcC S N))
    (abs_nonneg _) (abs_nonneg _) hcc hC10 hC1 (by positivity : (0 : ℝ) ≤ gwCrate S N / 4)
    (by positivity : (0 : ℝ) < gwCrate S N / 8) (by linarith) hγS hρv hker' hεV
    (hsumT _ (by linarith)) hQ μ x
  rw [gwC_eq hme heM hD hG V q, gwQ_apply hme heM hD hG V hq, gwQ_apply hme heM hD hG V hq]
  refine hcomm.trans (le_of_eq ?_)
  unfold gwCb gwKv
  ring

end WalkFamilies
end CoreLean

end
