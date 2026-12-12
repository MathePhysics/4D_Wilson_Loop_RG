import CoreLean.SBW17
import CoreLean.WalkBlockDirichletUniform

/-! # `lem:scalar-block-inverse-walks`: the bound of `ℰ_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "By the step on the bound of
`R_C` in the proof of the statements of Theorem `thm:walks` on the block inverse, `ℰ_□` has the block bound
`(2^{10}c_Σ²L⁷C_hB_sf³δ^{-1}M_w^{-1}, 0, δ/8)` in `□̃¹`". That step is `blockDirichlet_comm_remainder_bound`, for one
cube: the commutator `[χ_□X_□, h_□]` has the kernel of `X_□` (`block_site_kernel_bound`, from the clipped Green kernel
`clipped_block_scalar_green_kernel`) times the Lipschitz constant of `h_□`, which is `≲ M_w^{-1}` in the local distance
(`hWDir_lip_dT`), composed with the kernel of `C_□` (`block_site_inverse_bound`). Here it is stated for one cube, at a
configuration with the clipped frame and the unit of the local sequence, the doubling of its transports, the commutation
of `π` with its `Δ'_𝖺`, and the kernel bound of `C_□` — the data which the frame of SBW17 has (SBW19).
* `spacing_of_r1'`, `block_sum_of_rate_le'`, `scalarValueCoeff_cubeT'` (the private helpers of
  `WalkBlockDirichletUniform`, restated);
* `ecommConst`, `Ecomm_BB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc

theorem spacing_of_r1' (S : SeqDom) {η : ℝ} (hη : 0 < η)
    (hs : (S.toContSeq).r1 1 η ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 2 * η := by
  let RM : ℝ := (S.R * S.L ^ S.mM : ℕ)
  have hlog := Real.log_nonneg (by exact_mod_cast S.Lpos : (1 : ℝ) ≤ S.L)
  change max 1 ((16 * Real.log S.L + 4) / (1 * η)) ≤ RM at hs
  have hRM : 0 < RM := lt_of_lt_of_le zero_lt_one (le_max_left _ _ |>.trans hs)
  have hp := (div_le_iff₀ (show 0 < 1 * η by positivity)).mp (le_max_right _ _ |>.trans hs)
  change 4 * (Real.log S.L / RM) ≤ 2 * η
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hRM).mpr
  nlinarith only [hp, hlog, mul_nonneg hη.le hRM.le]

theorem block_sum_of_rate_le' (S : SeqDom) {η r : ℝ} (hη : 0 < η) (hr : η ≤ r)
    (hs : (S.toContSeq).r1 1 η ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ z : Bp S, Real.exp (-(r * dB S y z)) ≤ (S.toContSeq).c1 1 η :=
  (sum_exp_rate_le _ (fun z => dB_nonneg S y z) hr).trans (sum_dB_le S hη hs y)

theorem scalarValueCoeff_cubeT' {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (N : ℕ) (δ : ℝ) :
    scalarValueCoeff (cubeT hM hR hq hme heM) N δ = scalarValueCoeff S N δ := by
  unfold scalarValueCoeff
  rw [L_cubeT, Csc_cubeT, Cv_cubeT]

/-- **The constant of `ℰ_□`**: `c L⁴ (K_l K_h (2/ρ)) K √N` with the kernel constant `K_l` of `X_□`, the Lipschitz
constant `K_h = (776 max(C₁, 3)L + 3)L/M_w` of `h_□`, `ρ = 7δ/16`, the kernel constant `K = √N K_C` of `C_□` and the
summation constant `c = c₁(1, θ_C/8)`. -/
def ecommConst (S : SeqDom) (N : ℕ) (C₁ : ℝ) : ℝ :=
  let δ := dsf0 S
  let c := (S.toContSeq).c1 1 (dirichletBlockRate S N)
  let Bl := SequenceAverages.a0 S ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let Kl := 4 * Real.sqrt N ^ 2 * c * (S.L : ℝ) ^ 2 * Bl ^ 2
  let Kh := (776 * max C₁ 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM
  c * (S.L : ℝ) ^ 4 * ((Kl * Kh * (2 / (7 / 16 * δ))) * (Real.sqrt N * KcC S N)) * Real.sqrt N

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
/-- **The block bound of `ℰ_□`** at a configuration with the clipped frame and the unit of the local sequence, the
doubling of its transports, the commutation of `π` with its `Δ'_𝖺`, and the kernel bound of `C_□`. -/
theorem Ecomm_BB (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {α C1 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    (hlRM : (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ))
    (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) = DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C (Pi.single b' Z) b) ≤
          KcC S N * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(thetaC S N * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    BB (aB S) (dB S) (Ecomm hG hM hR hme heM hD q U) (nrmD S) (nrmD S) Finset.univ
      (blockDirichletCutoffData hM hR hD q) (ecommConst S N C1) 0 (thetaC S N / 2) := by
  classical
  dsimp only at hWT hcommT hloc
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let δ := dsf0 S
  let θ := thetaC S N
  let η := dirichletBlockRate S N
  let c := (S.toContSeq).c1 1 η
  let A := SequenceAverages.a0 S
  let Bl := A ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let Kl := 4 * Real.sqrt N ^ 2 * c * (S.L : ℝ) ^ 2 * Bl ^ 2
  let K := Real.sqrt N * KcC S N
  have hθ : 0 < θ := thetaC_pos S N
  have hη : 0 < η := div_pos hθ (by norm_num)
  have hδ : 0 < δ := dsf0_pos S
  have hθδ : θ ≤ 1 / 64 * δ := by
    show thetaC S N ≤ 1 / 64 * dsf0 S
    unfold thetaC
    exact min_le_left _ _
  have hηθ : η = θ / 8 := rfl
  have hc : 0 ≤ c := by dsimp [c, Summation.ContSeq.c1]; positivity
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (KcC_nonneg S N)
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hKl : 0 ≤ Kl := by dsimp only [Kl]; positivity
  have hTRM : (T.toContSeq).r1 1 η ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have hm : T.R * T.L ^ T.mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hm, r1_cubeT hM hR hqt hme heM]
    exact hlRM
  have hTε := spacing_of_r1' T hη hTRM
  have hTc : (T.toContSeq).c1 1 η = c := c1_cubeT hM hR hqt hme heM _ _
  have hθ₃ : min (7 / 16 * δ / 2) θ = θ := min_eq_right (by linarith)
  have hsmallT : 4 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ θ / 4 := by
    linarith only [hTε, hηθ]
  have hFT := clipped_block_scalar_green_kernel hG T U C hframe.some hcommT hK
  have haT : SequenceAverages.a0 T = A := rfl
  have hvT : scalarValueCoeff T N (dsf0 S) = scalarValueCoeff S N (dsf0 S) :=
    scalarValueCoeff_cubeT' hM hR hqt hme heM N _
  have hXl' := block_site_kernel_bound hG T C U
    (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C) hWT
    (B := Bl) (ρ := 7 / 8 * δ) (c := c) hBl (by positivity) hc
    (fun f y => by
      have h := hFT f y
      dsimp only at h
      simpa only [Bl, δ, haT, hvT] using h)
    (by linarith only [hTε, hθδ, hηθ, hδ])
    (fun y => (block_sum_of_rate_le' T hη (by linarith only [hθδ, hηθ, hδ]) hTRM y).trans_eq hTc)
  have hXl : BB (aB T) (dB T) (blockSiteOp hG T C U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ Kl 4 (7 / 16 * δ) := by
    have hb : (2 * Real.sqrt N * (c * (T.L : ℝ) ^ 2 * (Bl * Bl) * 2)) * Real.sqrt N = Kl := by
      simp only [Kl, T, L_cubeT]
      ring
    rw [hb, show (1 - 1 / 2 : ℝ) * (7 / 8 * δ) = 7 / 16 * δ by ring] at hXl'
    exact hXl'
  have hIl := block_site_inverse_bound hG T C U (KcC_nonneg S N) hloc
  have hComm := blockDirichlet_comm_remainder_bound hM hR hme heM hD hG U q hq
    hKl (show 0 < 7 / 16 * δ by positivity) hK0 hθ.le hC10 hC1 hXl hIl
    (by rw [hθ₃]; exact hsmallT)
    (by
      dsimp only
      rw [hθ₃]
      intro y
      exact (block_sum_of_rate_le' T hη (by linarith) hTRM y).trans_eq hTc)
  simp only [hθ₃] at hComm
  exact hComm

end WalkFamilies
end CoreLean

end
