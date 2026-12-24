module

public import CoreLean.PropagatorsCorParameterOrder
public import CoreLean.PropagatorsCorGaugeTrivialVector
public import CoreLean.PropagatorsCorGaugeTrivialL2

@[expose] public section

/-! Assembly of the gauge-trivial propagator alternative. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  VecUnits RegularAverages Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => Site[T] → Mat
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)
-- The scalar, vector, and projection estimates use the same retained configuration.
/-- The entire gauge-trivial alternative of the retained propagator theorem. -/
theorem retained_propagators_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        RetainedPropagatorConclusion hG ΩD ((oneC).gauge u) A r β₀ ε B Bβ B'₀ B'β := by
  obtain ⟨mQ, hmQ, aQ, haQ, hQ⟩ :=
    retained_propagators_qualitative_of_gauge_trivial G hGc hG hconn R.L R.three_le_L
  obtain ⟨mK, _, aK, rK, CK, haK, hrK, hCK, hK⟩ :=
    retained_projection_kernels_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mP, _, aP, rP, CP, haP, hrP, hCP, hP⟩ :=
    scalar_propagator_pointwise_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mX, _, aX, rX, haX, hrX, hX⟩ :=
    scalar_propagator_mixed_pointwise_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mH, _, aH, rH, haH, hrH, hH⟩ :=
    scalar_propagator_first_holder_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mM, _, aM, rM, haM, hrM, hM⟩ :=
    scalar_propagator_mixed_holder_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mL, _, aL, rL, CL, haL, hrL, hCL, hL⟩ :=
    scalar_propagator_blockL2_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mV, _, aV, rV, CV, haV, hrV, hCV, hV⟩ :=
    retained_vector_physical_of_gauge_trivial R G hGc hG hconn
  let m := max mQ (max mK (max mP (max mX (max mH (max mM (max mL mV))))))
  let a := min aQ (min aK (min aP (min aX (min aH (min aM (min aL aV))))))
  let r := min rK (min rP (min rX (min rH (min rM (min rL rV)))))
  let B := max CP (max CL (max CK CV))
  have hloP : CP ≤ B := le_max_left _ _
  have hloL : CL ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hloK : CK ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hloV : CV ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB : 0 ≤ B := hCP.trans hloP
  refine ⟨m, hmQ.trans (le_max_left _ _), a, r, B,
    lt_min haQ (lt_min haK (lt_min haP (lt_min haX (lt_min haH (lt_min haM (lt_min haL haV)))))),
    lt_min hrK (lt_min hrP (lt_min hrX (lt_min hrH (lt_min hrM (lt_min hrL hrV))))), hB, ?_⟩
  intro β₀ hβ₀ hβ₀'
  obtain ⟨CH, hCH, holder⟩ := hH β₀ hβ₀ hβ₀'
  obtain ⟨CVβ, hCVβ, vectorε⟩ := hV β₀ hβ₀ hβ₀'
  let Bβ := max CH CVβ
  have hBβ : 0 ≤ Bβ := hCH.trans (le_max_left _ _)
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε hε'
  obtain ⟨CX, hCX, pointMixed⟩ := hX ε hε hε'
  obtain ⟨CM, hCM, holderMixed⟩ := hM β₀ hβ₀ hβ₀' ε hε hε'
  obtain ⟨CV'₀, CV'β, hCV'₀, hCV'β, vector⟩ := vectorε ε hε hε'
  let B'₀ := max CX CV'₀
  let B'β := max CM CV'β
  have hB'₀ : 0 ≤ B'₀ := hCX.trans (le_max_left _ _)
  have hB'β : 0 ≤ B'β := hCM.trans (le_max_left _ _)
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA
  obtain ⟨hmQ, hmK, hmP, hmX, hmH, hmM, hmL, hmV⟩ :
      mQ ≤ S.mM ∧ mK ≤ S.mM ∧ mP ≤ S.mM ∧ mX ≤ S.mM ∧ mH ≤ S.mM ∧ mM ≤ S.mM ∧ mL ≤ S.mM ∧ mV ≤ S.mM := by
    simpa only [m, max_le_iff] using hm
  obtain ⟨haQ, haK, haP, haX, haH, haM, haL, haV⟩ :
      a ≤ aQ ∧ a ≤ aK ∧ a ≤ aP ∧ a ≤ aX ∧ a ≤ aH ∧ a ≤ aM ∧ a ≤ aL ∧ a ≤ aV := by
    simpa only [a, le_min_iff] using (le_refl a)
  obtain ⟨hrK, hrP, hrX, hrH, hrM, hrL, hrV⟩ :
      r ≤ rK ∧ r ≤ rP ∧ r ≤ rX ∧ r ≤ rH ∧ r ≤ rM ∧ r ≤ rL ∧ r ≤ rV := by
    simpa only [r, le_min_iff] using (le_refl r)
  let U := (oneC).gauge u
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
  obtain ⟨hInv, hPos, hAn, hCov⟩ := hQ S hSL hmQ hR ΩD hWide u hu A α hα
    (hSmall.trans haQ) hAc hA
  have project := hK S hSL hmK hR ΩD hWide u hu A α hα (hSmall.trans haK) hAc hA
  have vect := vector S hSL hmV hR ΩD hWide u hu A α hα (hSmall.trans haV) hAc hA
  refine ⟨hInv, hPos, hAn, hCov, ?_⟩
  refine ⟨?_, project.weaken hrK hloK hB,
    vect.weaken hrV hloV (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      hB hBβ hB'₀ hB'β⟩
  have plain := hP S hSL hmP hR ΩD hWide u hu A α hα (hSmall.trans haP) hAc hA
  have mixed := pointMixed S hSL hmX hR ΩD hWide u hu A α hα (hSmall.trans haX) hAc hA
  have firstH := holder S hSL hmH hR ΩD hWide u hu A α hα (hSmall.trans haH) hAc hA
  have mixedH := holderMixed S hSL hmM hR ΩD hWide u hu A α hα (hSmall.trans haM) hAc hA
  have blockNorm := hL S hSL hmL hR ΩD hWide u hu A α hα (hSmall.trans haL) hAc hA
  have hScale (y p : Bp S) {r' C C' t : ℝ} (hr' : r ≤ r') (hC : C ≤ C') (hC' : 0 ≤ C')
      (ht : 0 ≤ t) :
      C * Real.exp (-(r' * dB S y p)) * t ≤ C' * Real.exp (-(r * dB S y p)) * t :=
    mul_le_mul_of_nonneg_right (CoreLean.WalkLocal.weight_mul_le y p hr' hC hC') ht
  have hs (y : Bp S) : 0 ≤ a0 S * aB S y := mul_nonneg (a0_pos S).le (aB_pos S y).le
  constructor
  · intro y p x hx f M hM _ hSupp hBound F E
    obtain ⟨hv,hg,hl⟩ := (plain y p x hx M hM).1 f hBound hSupp
    exact ⟨hv.trans (hScale y p hrP hloP hB (mul_nonneg (sq_nonneg _) hM)),
      fun b κ => (hg b κ).trans (hScale y p hrP hloP hB (mul_nonneg (hs y) hM)),
      hl.trans (hScale y p hrP hloP hB hM)⟩
  · intro y p x hx b d κ f M hM _ hBound F g
    exact ⟨fun hSupp =>
      ((plain y p x hx M hM).2 d f hBound hSupp).trans (hScale y p hrP hloP hB (mul_nonneg (hs y) hM)),
      fun hSupp H hH hMod =>
        (mixed y p x hx b d κ f M H hM hH hBound hSupp hMod).trans
          (hScale y p hrX (le_max_left _ _) hB'₀ (add_nonneg hH hM))⟩
  · intro y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b κ f M hM _ hSupp hBound
    have h := (firstH y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b κ M hM).1 f hBound hSupp
    refine CoreLean.WalkLocal.cutoff_holder_mono h ?_
    have h' := hScale y p hrH (le_max_left CH CVβ) hBβ
      (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM))
    convert h' using 1 <;> ring
  · intro y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ b d κ f M hM _ hSupp hBound g cut
    refine ⟨?_, ?_⟩
    · have h := (firstH y p β hb hb' ζ Z₀ Zβ hZ₀ hZβ hζ d κ M hM).2 f hBound hSupp
      refine CoreLean.WalkLocal.cutoff_holder_mono h ?_
      have h' := hScale y p hrH (le_max_left CH CVβ) hBβ
        (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM))
      convert h' using 1 <;> ring
    · intro hβε H hH hMod
      have h := mixedH y p β hb hb' hβε ζ Z₀ Zβ hZ₀ hZβ hζ b d κ f M H hM hH hBound hSupp hMod
      refine CoreLean.WalkLocal.cutoff_holder_mono h ?_
      have h' := hScale y p hrM (le_max_left CM CV'β) hB'β
        (mul_nonneg (add_nonneg hZ₀ hZβ) (add_nonneg hH hM))
      convert h' using 1 <;> ring
  · intro y p s t ζ F D div cut out W admissible
    obtain ⟨hv, hd, hdd⟩ := blockNorm y p s t ζ
    have hNorm (f : Form[S]) : 0 ≤ physicalScalarBlockL2 p f := by
      unfold physicalScalarBlockL2
      exact mul_nonneg (sq_nonneg _) (nrm2_nonneg _ _ _)
    refine ⟨?_, ?_, ?_⟩
    · intro f hf E
      obtain ⟨h1,h2,h3⟩ := hv f hf.2
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (hNorm f)
      exact ⟨h1.trans (hScale y p hrL hloL hB (mul_nonneg (sq_nonneg _) hE)),
        h2.trans (hScale y p hrL hloL hB (mul_nonneg (hs y) hE)), h3.trans (hScale y p hrL hloL hB hE)⟩
    · intro f hf E
      obtain ⟨h1,h2⟩ := hd f (fun i => (hf i).2)
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      exact ⟨h1.trans (hScale y p hrL hloL hB (mul_nonneg (hs y) hE)), h2.trans (hScale y p hrL hloL hB hE)⟩
    · intro f hf
      exact (hdd f (fun i j => (hf i j).2)).trans
        (hScale y p hrL hloL hB (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

end CoreLean.WalkLocal
