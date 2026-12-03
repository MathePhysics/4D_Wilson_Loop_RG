import CoreLean.WalkVectorDirichletWideKernel

/-! Uniform retained-cube operator data from the wide-field hypotheses. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox SFLocal CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5400000 in
-- The quantified regional data exceed the constructor-name linter's limit.
/-- Retained block and vector inverses and the uniform vector value
and gradient kernels under one wide-field smallness threshold. -/
theorem retained_vector_walk_kernel_and_units_of_boundary
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a_w Bv Bg : ℝ, 0 < a_w ∧ 0 ≤ Bv ∧ 0 ≤ Bg ∧
      ∀ S : SeqDom, S.L = L →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
          {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
          10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → 21 * L ≤ S.L ^ (e - m') →
          21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U₀ →
            (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
            ∀ (A : Form1 N (SequenceAverages.N0 S)),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
              ∀ α₁ : ℝ, 0 ≤ α₁ →
              RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
              ∀ U : Config N (SequenceAverages.N0 S),
              (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
              (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
              ∃ V : Config N (SequenceAverages.N0 S),
                V = (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) ∧
                (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = V μ x) ∧
                (∀ μ x, V μ x ∈ G.complexified) ∧
                (∀ μ x Z, ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
                ∀ q, ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
                  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
                  let Dq := scalarCubeDir (S := S) hM hR hme heM hD q
                  let P := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Dq
                  let Q := Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) V
                  let Qs := QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) V
                  let Δ := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 Dq
                    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
                  ClippedVectorKernel T V (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg ∧
                    IsUnit (ckern (piB T hG Dq) (Mop P Q Qs)) ∧
                    IsUnit (ckern (piF1 hG Dq) Δ) := by
  obtain ⟨mK, hmK, aK, Bv, Bg, haK, hBv, hBg, hKernel⟩ :=
    retained_vector_walk_kernel_uniform_of_boundary G hGc hG hconn L hL
  obtain ⟨mU, hmU, aU, haU, hUnits⟩ :=
    clipped_cube_block_vector_units G hGc hG hconn L hL
  let C := 20 * (L : ℝ) ^ 3
  let aW := min ((1 / 32) / C) (aU / (18 * (L : ℝ) ^ 2 * C))
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have haW : 0 < aW := by
    dsimp only [aW, C]
    exact lt_min (by positivity) (by positivity)
  refine ⟨max mK mU, hmK.trans (le_max_left _ _), min aK aW, Bv, Bg,
    lt_min haK haW, hBv, hBg, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm' hRe hRM ΩD hD hW U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hsmall
  have hSmallK := hsmall.trans (min_le_left _ _)
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hQ⟩ :=
    hKernel S hSL hM hR hme heM hT he ((le_max_left _ _).trans hm') hRe hRM hD hW
      U₀ α₀ hα₀ hU₀ hreg A hAc α₁ hα₁ hA U hU hSmallK
  have hSmallU : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
        (aU / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    have h := hsmall.trans (min_le_right _ _)
    rw [hSL] at h ⊢
    exact h
  obtain ⟨W, _, hAgreeW, _, _, hβ₀, hβ₁, hβ, hβ', hCubes⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hW U₀ hU₀ hα₀ hα₁ haU
      hreg A hAc hA U hU hSmallU
  refine ⟨V, hCanonical, hAgree, hGroup, hAd, ?_⟩
  intro q hq
  have hV : ∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → V μ x = W μ x :=
    fun μ x hx => (hAgree μ x hx).symm.trans (hAgreeW μ x hx)
  have h := hUnits S hSL hM hR hme heM he ((le_max_right _ _).trans hm') hRe hD hW
    V W hV _ _ hβ₀ hβ₁ hβ hβ' q hq (hCubes q hq)
  exact ⟨hQ q hq, h.1, h.2⟩

end WalkLocal
end CoreLean
