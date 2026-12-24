module

public import CoreLean.WalkBlockDirichletUniform
public import CoreLean.WalkBlockDirichletWeightedSeries

@[expose] public section

/-! The block series with uniform geometry and field thresholds. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators WalkIdentities BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The kernel coefficient is determined by the lattice ratio. -/
theorem dirichletBlockRemainderKernelConstant_congr {S T : SeqDom} (h : S.L = T.L)
    (N : ℕ) (C₁ : ℝ) :
    dirichletBlockRemainderKernelConstant S N C₁ = dirichletBlockRemainderKernelConstant T N C₁ := by
  have hc (V : SeqDom) : V.toContSeq.L = V.L := rfl
  have hSum : S.toContSeq.c1 1 (dirichletBlockRate S N) =
      T.toContSeq.c1 1 (dirichletBlockRate T N) := by
    simp only [dirichletBlockRate, thetaC, dsf0, kappaB, CG2, Cv, SFBounds.C2, CTh, CF,
      Csc, Summation.ContSeq.c1, hc, h]
  have hPos : 0 < T.toContSeq.c1 1 (dirichletBlockRate T N) := by
    have hRate : 0 < dirichletBlockRate T N := div_pos (thetaC_pos T N) (by norm_num)
    have hL : (0 : ℝ) < T.toContSeq.L := by rw [hc]; exact_mod_cast T.Lpos
    unfold Summation.ContSeq.c1
    positivity
  have he := dirichletBlockRemainderConstant_congr h N C₁
  unfold dirichletBlockRemainderConstant at he
  rw [hSum] at he
  exact mul_right_cancel₀ hPos.ne' he

-- The clipped-cube estimates give a uniform size threshold for the weighted series.
/-- The retained block inverse has an absolutely convergent weighted
Neumann series at uniform thresholds for the cube sizes and fields. -/
theorem block_inverse_dirichlet_weighted_with_remainder (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a C₁ : ℝ, 0 < a ∧ 0 ≤ C₁ ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → e₀ ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → m_w ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
            18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) →
            (∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
              DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f)) →
            (∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
              ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
                ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
                DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) →
            let Sites := Site (SequenceAverages.N0 S) → Mat
            let Op := Module.End ℂ Sites
            let D := S.ef ⁻¹' ΩD
            let E₀ : Op := blockSiteCorner hG S D
            let X₀ := blockSiteOp hG S D U
            let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
            let L := blockDirichletLocalInv hM hR hme heM hD hG U
            let C₀ := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
            let E := LinearMap.toContinuousLinearMap E₀
            let R := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
              (blockDirichletMixed hM hR hme heM hD hG U q)
              (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
            ‖R * E‖ < 1 ∧
              IsUnit (ckern (piB S hG D)
                (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
                  (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
                  (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
              HasSum (fun n : ℕ => C₀ * E * (R * E) ^ n * E)
                (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)) ∧
              HasSum (fun n : ℕ => weightedBlockKernel S (thetaC S N / 4) (C₀ * E * (R * E) ^ n))
                (weightedBlockKernel S (thetaC S N / 4)
                  (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U))) ∧
              Summable (fun n : ℕ => ‖weightedBlockKernel S (thetaC S N / 4)
                (C₀ * E * (R * E) ^ n)‖) ∧
              BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
                Finset.univ Finset.univ (2 * (48 * (Real.sqrt N * KcC S N))) (-4) (thetaC S N / 4) ∧
              BB (aB S) (dB S) (fun f => (R * E) f) (nrmD S) (nrmD S) Finset.univ Finset.univ
                (dirichletBlockRemainderKernelConstant S N C₁ / (S.L : ℝ) ^ S.mM) 0 (thetaC S N / 2) := by
  classical
  obtain ⟨mF, hmF, aF, haF, frames⟩ := clipped_scalar_frame_of_agree G hGc hG hconn L hL
  obtain ⟨mK, hmK, aK, haK, kernels⟩ := clipped_cube_block_kernel G hGc hG hconn L hL
  obtain ⟨mU, hmU, aU, haU, units⟩ := clipped_cube_block_vector_units G hGc hG hconn L hL
  obtain ⟨C₁, hC₁, hprof₁⟩ := prof_lip
  obtain ⟨C₂, hC₂, hprof₂⟩ := prof_second
  let a := min (min aF aK) aU
  have ha : 0 < a := lt_min (lt_min haF haK) haU
  obtain ⟨e₀, m_w, hm₃, sizes⟩ := exists_dirichlet_block_sizes_half L N hL a C₁ C₂ hC₂
  have halfSize : ∀ S : SeqDom, S.L = L → e₀ ≤ S.mM → m_w ≤ S.mM → 1 ≤ S.R → ∀ e : ℕ, e₀ ≤ e →
      ∀ α : ℝ, α ≤ a → dirichletBlockRemainderConstant S N C₁ ≤ 1 / 2 * (S.L : ℝ) ^ S.mM :=
    fun S h₁ h₂ h₃ h₄ e h₅ α h₆ => by
      obtain ⟨-, -, -, t⟩ := sizes S h₁ h₂ h₃ h₄ e h₅ α h₆
      calc dirichletBlockRemainderConstant S N C₁ = 1 / 2 * (2 * dirichletBlockRemainderConstant S N C₁) := by
            ring
        _ ≤ 1 / 2 * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left t.le (by norm_num)
  refine ⟨max (max mF mK) mU, e₀, m_w, hmF.trans (le_max_left _ _ |>.trans (le_max_left _ _)),
    a, C₁, ha, hC₁, ?_⟩
  intro S hSL hM hR e m' hme heM he hE hm hRe hmw ΩD hD hwide U V hUV α₀ α₁
    hα₀ hα₁ hα ha' hsmall hcomm hU hWS hWT hcommT
  dsimp only
  let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
  have hF : mF ≤ m' := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hK : mK ≤ m' := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hU' : mU ≤ m' := (le_max_right _ _).trans hm
  have haF' : α ≤ aF := ha'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have haK' : α ≤ aK := ha'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have haU' : α ≤ aU := ha'.trans (min_le_right _ _)
  have hR₀ : 1 ≤ S.R := by have := S.Lpos; omega
  obtain ⟨hRS, hRT, hhalf, -⟩ := sizes S hSL (hE.trans (Nat.le_of_succ_le heM)) hmw hR₀ e hE α ha'
  have hf (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    frames S hSL hM hR hme heM he hF hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα haF' q hq (hsmall q hq)
  have hk (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    kernels S hSL hM hR hme heM he hK hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα haK' q hq (hsmall q hq)
  have hu (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :=
    (units S hSL hM hR hme heM he hU' hRe hD hwide U V hUV α₀ α₁ hα₀ hα₁ hα haU' q hq (hsmall q hq)).1
  have hbb := blockDirichlet_remainder_bound_of_size hM hR hme heM hD hG U
    (hm₃.trans hmw) hC₁ hprof₁ hC₂ hprof₂ hRS hRT hhalf
    (fun q hq => (hf q hq).2) (fun q hq => (hf q hq).1) hcomm hU hWS hWT hcommT hk
  let θ := thetaC S N
  let η := dirichletBlockRate S N
  let c := S.toContSeq.c1 1 η
  let b := dirichletBlockRemainderKernelConstant S N C₁ / (S.L : ℝ) ^ S.mM
  have hθ : 0 < θ := thetaC_pos S N
  have hη : 0 < η := div_pos hθ (by norm_num)
  have hηθ : η = θ / 8 := rfl
  have hmin : min θ (θ / 2) = θ / 2 := min_eq_right (by linarith)
  have hb : 0 ≤ b := div_nonneg (dirichletBlockRemainderKernelConstant_nonneg S N C₁) (by positivity)
  have hcb : b * c ≤ 1 / 2 := by
    have hM₀ : 0 < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
    have he : b * c = dirichletBlockRemainderConstant S N C₁ / (S.L : ℝ) ^ S.mM := by
      dsimp only [b, c, η, dirichletBlockRemainderConstant]
      ring
    rw [he]
    exact (div_le_iff₀ hM₀).mpr (halfSize S hSL (hE.trans (Nat.le_of_succ_le heM)) hmw hR₀ e hE α ha')
  have hsum {r : ℝ} (hr : η ≤ r) (y : Bp S) :
      ∑ z : Bp S, Real.exp (-(r * dB S y z)) ≤ c :=
    (sum_exp_rate_le _ (fun z => dB_nonneg S y z) hr).trans (sum_dB_le S hη hRS y)
  have hnorm := (blockDirichlet_remainder_norm_of_bound hM hR hme heM hD hG U hb
    (hsum (r := θ / 2) (by linarith only [hηθ, hθ])) hu hbb).trans_lt
    (hcb.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨hunit, hseries⟩ := block_inverse_dirichlet_series hG hM hR hme heM hD U hu hnorm
  have hweight := block_inverse_dirichlet_weighted_series hM hR hme heM hD hG U
    (hm₃.trans hmw) (KcC_nonneg S N) hθ hb (by positivity : 0 < θ / 2)
    hk hu hbb (by rw [hmin]; exact hsum (by linarith only [hηθ, hθ])) hcb
  rw [hmin, show θ / 2 / 2 = θ / 4 by ring] at hweight
  exact ⟨hnorm, hunit, hseries, hweight.1, hweight.2.2.1, hweight.2.2.2, hbb⟩

/-- The weighted block-inverse series and inverse bound at uniform cube thresholds. -/
theorem block_inverse_dirichlet_weighted_of_cube_smallness (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → e₀ ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → m_w ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
            18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) →
            (∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
              DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f)) →
            (∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
              ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
                ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
                DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) →
            let Sites := Site (SequenceAverages.N0 S) → Mat
            let Op := Module.End ℂ Sites
            let D := S.ef ⁻¹' ΩD
            let E₀ : Op := blockSiteCorner hG S D
            let X₀ := blockSiteOp hG S D U
            let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
            let L := blockDirichletLocalInv hM hR hme heM hD hG U
            let C₀ := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
            let E := LinearMap.toContinuousLinearMap E₀
            let R := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
              (blockDirichletMixed hM hR hme heM hD hG U q)
              (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
            ‖R * E‖ < 1 ∧
              IsUnit (ckern (piB S hG D)
                (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
                  (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
                  (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
              HasSum (fun n : ℕ => C₀ * E * (R * E) ^ n * E)
                (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)) ∧
              HasSum (fun n : ℕ => weightedBlockKernel S (thetaC S N / 4) (C₀ * E * (R * E) ^ n))
                (weightedBlockKernel S (thetaC S N / 4)
                  (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U))) ∧
              Summable (fun n : ℕ => ‖weightedBlockKernel S (thetaC S N / 4)
                (C₀ * E * (R * E) ^ n)‖) ∧
              BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
                Finset.univ Finset.univ (2 * (48 * (Real.sqrt N * KcC S N))) (-4) (thetaC S N / 4) := by
  obtain ⟨m₀, e₀, m_w, hm₀, a, C₁, ha, _, h⟩ :=
    block_inverse_dirichlet_weighted_with_remainder G hGc hG hconn L hL
  refine ⟨m₀, e₀, m_w, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hE hm hRe hmw ΩD hD hWide U V hUV α₀ α₁
    hα₀ hα₁ hα ha' hSmall hComm hU hWS hWT hcommT
  have hh := h S hSL hM hR hme heM he hE hm hRe hmw hD hWide U V hUV α₀ α₁
    hα₀ hα₁ hα ha' hSmall hComm hU hWS hWT hcommT
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1⟩

-- The local scalar and block inverses use the three clipped-cube estimates.
/-- Uniform block-inverse convergence from cube smallness, bond and average
transport estimates, and commutation with the Lie-algebra projection. -/
theorem block_inverse_dirichlet_series_of_cube_smallness (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → e₀ ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → m_w ≤ S.mM →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U V : Config N (SequenceAverages.N0 S)),
            (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) →
          ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 →
            18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              SmallOn G S q.1 (tcube S q.1 (cubeC (S := S) hM hR (q := q)) 5) V α₀ α₁) →
            (∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
              DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f)) →
            (∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
              ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
                ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
            (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
                DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f)) →
            let Sites := Site (SequenceAverages.N0 S) → Mat
            let Op := Module.End ℂ Sites
            let D := S.ef ⁻¹' ΩD
            let E₀ : Op := blockSiteCorner hG S D
            let X₀ := blockSiteOp hG S D U
            let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
            let L := blockDirichletLocalInv hM hR hme heM hD hG U
            let C₀ := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
            let E := LinearMap.toContinuousLinearMap E₀
            let R := LinearMap.toContinuousLinearMap (-∑ q, RCterm' X₀
              (blockDirichletMixed hM hR hme heM hD hG U q)
              (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q))
            ‖R * E‖ < 1 ∧
              IsUnit (ckern (piB S hG D)
                (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
                  (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
                  (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
              HasSum (fun n : ℕ => C₀ * E * (R * E) ^ n * E)
                (LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)) := by
  obtain ⟨m₀, e₀, m_w, hm₀, a, ha, h⟩ :=
    block_inverse_dirichlet_weighted_of_cube_smallness G hGc hG hconn L hL
  refine ⟨m₀, e₀, m_w, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM he hE hm hRe hmw ΩD hD hwide U V hUV α₀ α₁
    hα₀ hα₁ hα ha' hsmall hcomm hU hWS hWT hcommT
  have hspec := h S hSL hM hR hme heM he hE hm hRe hmw hD hwide U V hUV α₀ α₁
    hα₀ hα₁ hα ha' hsmall hcomm hU hWS hWT hcommT
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

end WalkLocal
end CoreLean
