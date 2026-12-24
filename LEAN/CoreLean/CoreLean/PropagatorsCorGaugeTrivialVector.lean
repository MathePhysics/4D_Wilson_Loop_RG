module

public import CoreLean.PropagatorsCorGaugeTrivialVectorHolder

@[expose] public section

/-! Common physical vector bounds in the gauge-trivial alternative. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  VecUnits RegularAverages Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)

private lemma weaker_vector_weight {r r' d : ℝ} (hr : r ≤ r') (hd : 0 ≤ d) :
    Real.exp (-(r' * d)) ≤ Real.exp (-(r * d)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr hd))

private theorem vectorPointwise_rate_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {ε C C' r r' : ℝ} (hr : r ≤ r') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (h : VectorWalkPointwiseClaims S hG ΩD U V ε C C' r') :
    VectorWalkPointwiseClaims S hG ΩD U V ε C C' r := by
  unfold VectorWalkPointwiseClaims
  intro D a π Δ F p J M hM hJ b d i κ ν x D₁ Jd E hsp
  have hE : Real.exp (-(r' * S.dF (bc S.toDomSeq x) p.1)) ≤ E :=
    weaker_vector_weight hr (S.dF_nonneg _ _)
  have hs : 0 ≤ hsp := (vectorBlockSpacing_pos S x).le
  have hp := h p J M hM hJ b d i κ ν x
  constructor
  · intro hSupp
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hp.1 hSupp
    exact ⟨h₀.trans (by gcongr), h₁.trans (by gcongr),
      h₂.trans (by gcongr), h₃.trans (by gcongr)⟩
  · intro hSupp H hH hMod
    exact (hp.2 hSupp H hH hMod).trans (by gcongr)

private theorem vectorBlockL2_rate_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {C r r' : ℝ} (hr : r ≤ r') (hC : 0 ≤ C) (h : VectorWalkL2Claims S hG ΩD V C r') :
    VectorWalkL2Claims S hG ΩD V C r := by
  unfold VectorWalkL2Claims
  intro D a π Δ F y p J hJ b d κ ν Y D₁ D₂ E
  obtain ⟨hv, hg, hd, hdd, hm, hss⟩ := h y p J hJ b d κ ν
  have hE : C * Real.exp (-(r' * dB S y p)) * n2 J ≤ E :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weaker_vector_weight hr (dB_nonneg S y p)) hC) (n2_nonneg _)
  have hs : 0 ≤ a * aB S y := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have he₁ := mul_le_mul_of_nonneg_left hE hs
  exact ⟨hv.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _)),
    hg.trans he₁, hd.trans he₁, hdd.trans hE, hm.trans hE, hss.trans hE⟩

private theorem vectorHolder_rate_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {β₀ ε C C' r r' : ℝ} (hr : r ≤ r') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (h : VectorWalkFullHolderClaims S hG ΩD U V β₀ ε C C' r') :
    VectorWalkFullHolderClaims S hG ΩD U V β₀ ε C C' r := by
  unfold VectorWalkFullHolderClaims
  intro D a π Δ F β hβ hβ₀ y z b d i κ ν J M hM hJ hSupp ζ Z₀ Zβ hZ₀ hZβ hζ D₁ Jd E cut
  have hE : (Z₀ + Zβ) * Real.exp (-(r' * dB S y z)) ≤ E :=
    mul_le_mul_of_nonneg_left (weaker_vector_weight hr (dB_nonneg S y z)) (add_nonneg hZ₀ hZβ)
  have hs : 0 ≤ a * aB S y := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have weaken {f : Site[S] → Mat} {A B : ℝ}
      (hf : ScalarCutoffHolderBound U V y β f A) (hAB : A ≤ B) :
      ScalarCutoffHolderBound U V y β f B :=
    ⟨hf.1.trans hAB, hf.2.trans (mul_le_mul_of_nonneg_left hAB (Real.rpow_nonneg hs _))⟩
  obtain ⟨hOut, hIn, hMix⟩ := h β hβ hβ₀ y z b d i κ ν J M hM hJ hSupp ζ Z₀ Zβ hZ₀ hZβ hζ
  refine ⟨weaken hOut (by gcongr), weaken hIn (by gcongr), ?_⟩
  intro hβε H hH hMod
  exact weaken (hMix hβε H hH hMod) (by gcongr)
-- Use the shared physical assembly after choosing common vector thresholds.
/-- All the physical vector estimates of clause (viii) at a gauge-trivial
background, with one set of thresholds and decay rate. -/
theorem retained_vector_physical_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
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
        let U := (oneC).gauge u
        let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) A)
        VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B Bβ B'₀ B'β := by
  obtain ⟨mP, hmP, aP, rP, C₁, haP, hrP, hC₁, hPoint⟩ :=
    retained_vector_pointwise_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mL, _, aL, rL, C₂, haL, hrL, hC₂, hBlock⟩ :=
    retained_vector_l2_of_gauge_trivial R G hGc hG hconn
  obtain ⟨mH, _, aH, rH, haH, hrH, hHold⟩ :=
    retained_vector_holder_of_gauge_trivial R G hGc hG hconn
  let m := max mP (max mL mH)
  let a := min aP (min aL aH)
  let r := min rP (min rL rH)
  let C := max C₁ C₂
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨m, hmP.trans (le_max_left _ _), a, r, 16 * C,
    lt_min haP (lt_min haL haH), lt_min hrP (lt_min hrL hrH), mul_nonneg (by norm_num) hC, ?_⟩
  intro β₀ hβ₀ hβ₀'
  obtain ⟨H, hH, hHold⟩ := hHold β₀ hβ₀ hβ₀'
  refine ⟨4 * H, mul_nonneg (by norm_num) hH, ?_⟩
  intro ε hε hε'
  obtain ⟨C', hC', hPoint⟩ := hPoint ε hε hε'
  obtain ⟨H', hH', hHold⟩ := hHold ε hε hε'
  refine ⟨4 * C', 4 * H', mul_nonneg (by norm_num) hC', mul_nonneg (by norm_num) hH', ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA U V
  have hP := hPoint S hSL ((le_max_left _ _).trans hm) hR ΩD hWide u hu A α hα
    (hSmall.trans (min_le_left _ _)) hAc hA
  have hL := hBlock S hSL ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
    hR ΩD hWide u hu A α hα (hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))) hAc hA
  have hHV := hHold S hSL ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
    hR ΩD hWide u hu A α hα (hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))) hAc hA
  exact vector_physical_propagator_estimates hG U V hC le_rfl le_rfl (mul_nonneg (by norm_num) hH)
    le_rfl le_rfl
    (VectorWalkPointwiseClaims.mono S hG ΩD U V (le_max_left _ _) le_rfl
      (vectorPointwise_rate_mono hG (min_le_left _ _) hC₁ hC' hP))
    (VectorWalkL2Claims.mono S hG ΩD V (le_max_right _ _)
      (vectorBlockL2_rate_mono hG ((min_le_right _ _).trans (min_le_left _ _)) hC₂ hL))
    (vectorHolder_rate_mono hG ((min_le_right _ _).trans (min_le_right _ _)) hH hH' hHV)

end CoreLean.WalkLocal
