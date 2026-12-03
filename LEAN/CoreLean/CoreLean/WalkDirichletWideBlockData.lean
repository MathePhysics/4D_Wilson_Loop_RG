import CoreLean.WalkBlockDirichletUniformSeries

/-! Scalar frames and block inverse kernels for the retained projection. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
/-- Common thresholds for the retained block inverse and the scalar
frames and block inverses on all clipped cubes. -/
theorem retained_scalar_projection_block_data (G : GaugeGroup N) (hGc : IsClosed G.mats)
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
            let D := S.ef ⁻¹' ΩD
            let α := 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)
            let a := SequenceAverages.a0 S
            let k := Real.sqrt N * (2 / xiC N)
            IsUnit (ckern (piB S hG D)
              (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
                (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
                (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
            BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
              Finset.univ Finset.univ ((a ^ 4)⁻¹ * (96 * k)) (-4) (thetaC S N / 4) ∧
            ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
              let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
              let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
              IsUnit (ckern (piD Dq) (DeltaS T.toDomSeq U (Wf T U))) ∧
              (∃ F : ClippedScalarFrame T Dq U α (dsf0 S), ∀ μ x, x ∈ nearD T Dq →
                U μ x = (cfgX (truncD T Dq F.field)).gauge F.gauge μ x) ∧
              IsUnit (ckern (piB T hG Dq)
                (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dq)
                  (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
                  (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) ∧
              BB (aB T) (dB T) (blockSiteInverse hG T Dq U) (nrmD T) (nrmD T)
                Finset.univ Finset.univ ((a ^ 4)⁻¹ * k) (-4) (thetaC S N) := by
  obtain ⟨mG, e₀, m_w, hmG, aG, haG, hGlob⟩ :=
    block_inverse_dirichlet_weighted_of_cube_smallness G hGc hG hconn L hL
  obtain ⟨mF, _, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn L hL
  obtain ⟨mU, _, aU, haU, hUnit⟩ := clipped_cube_block_vector_units G hGc hG hconn L hL
  obtain ⟨mK, _, aK, haK, hKernel⟩ := clipped_cube_block_kernel G hGc hG hconn L hL
  let m₀ := max (max mG mF) (max mU mK)
  let A := min (min aG aF) (min aU aK)
  have hm₀ : 2 ≤ m₀ := hmG.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hA : 0 < A := lt_min (lt_min haG haF) (lt_min haU haK)
  refine ⟨m₀, e₀, m_w, hm₀, A, hA, ?_⟩
  intro S hSL hM hR e m' hme heM he hE hm hRe hmw ΩD hD hwide U V hUV α₀ α₁
    hα₀ hα₁ hα hSmall hCube hcomm hAd hWS hWT hcommT
  have hmG' : mG ≤ m' := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hmF' : mF ≤ m' := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hmU' : mU ≤ m' := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmK' : mK ≤ m' := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hSmallG := hSmall.trans ((min_le_left _ _).trans (min_le_left aG aF))
  have hSmallF := hSmall.trans ((min_le_left _ _).trans (min_le_right aG aF))
  have hSmallU := hSmall.trans ((min_le_right _ _).trans (min_le_left aU aK))
  have hSmallK := hSmall.trans ((min_le_right _ _).trans (min_le_right aU aK))
  have hGdata := hGlob S hSL hM hR hme heM he hE hmG' hRe hmw hD hwide U V hUV α₀ α₁
    hα₀ hα₁ hα hSmallG hCube hcomm hAd hWS hWT hcommT
  dsimp only
  refine ⟨hGdata.2.1, ?_, ?_⟩
  · have h := hGdata.2.2.2.2.2
    have he : 2 * (48 * (Real.sqrt N * KcC S N)) =
        (SequenceAverages.a0 S ^ 4)⁻¹ * (96 * (Real.sqrt N * (2 / xiC N))) := by
      unfold KcC
      ring
    simpa only [he] using h
  · intro q hq
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
    have hF := hFrame S hSL hM hR hme heM he hmF' hRe hD hwide U V hUV α₀ α₁
      hα₀ hα₁ hα hSmallF q hq (hCube q hq)
    have hU := hUnit S hSL hM hR hme heM he hmU' hRe hD hwide U V hUV α₀ α₁
      hα₀ hα₁ hα hSmallU q hq (hCube q hq)
    have hK := hKernel S hSL hM hR hme heM he hmK' hRe hD hwide U V hUV α₀ α₁
      hα₀ hα₁ hα hSmallK q hq (hCube q hq)
    have hK' : IsUnit (ckern (piD Dq) (DeltaS T.toDomSeq U (Wf T U))) := by
      have hOp := hF.1
      rw [scalarCubeOp, dite_eq_left hq] at hOp
      exact hOp
    refine ⟨hK', hF.2, hU.1, ?_⟩
    have h := block_site_inverse_bound hG T Dq U (KcC_nonneg S N) hK
    have he : Real.sqrt N * KcC S N =
        (SequenceAverages.a0 S ^ 4)⁻¹ * (Real.sqrt N * (2 / xiC N)) := by
      unfold KcC
      ring
    simpa only [he] using h

end WalkLocal
end CoreLean
