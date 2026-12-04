import CoreLean.RetainedLandauOperatorsFinal
import CoreLean.RetainedFluctuationPropagatorTheorem

/-! The common constants for the Landau operators and the fluctuation propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete SFBounds SmallFieldBlocks WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "spacing[" y "]" => (a0 S * aB S y)

private theorem decay_le (y p : Bp S) {δ δ' : ℝ} (hδ : δ' ≤ δ) :
    Real.exp (-(δ * dB S y p)) ≤ Real.exp (-(δ' * dB S y p)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ (dB_nonneg S y p)))

omit [NeZero N] in
private theorem cutoff_le {U V : Config N (SequenceAverages.N0 S)} {y : Bp S} {β M M' : ℝ}
    {v : Site (SequenceAverages.N0 S) → Mat} (hv : ScalarCutoffHolderBound U V y β v M)
    (hM : M ≤ M') : ScalarCutoffHolderBound U V y β v M' :=
  ⟨hv.1.trans hM, hv.2.trans
    (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
private theorem green_bounds_mono {U V : Config N (SequenceAverages.N0 S)} {F : Module.End ℂ Forms}
    {δ δ' B B' β₀ ε Bβ B'₀ B'β : ℝ} (hδ : δ' ≤ δ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀) (hB'β : 0 ≤ B'β)
    (h : RetainedLandauGreenBounds U V F δ β₀ ε B Bβ B'₀ B'β) :
    RetainedLandauGreenBounds U V F δ' β₀ ε B' Bβ B'₀ B'β := by
  have hExp (y p : Bp S) := decay_le y p hδ
  have hW (y p : Bp S) := mul_le_mul hBB' (hExp y p) (Real.exp_pos _).le (hB.trans hBB')
  have ha (y : Bp S) : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  constructor
  · intro y p x hx b i κ f M hM hf hs
    obtain ⟨hv, hg⟩ := h.pointwise y p x hx b i κ f M hM hf hs
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right (hW y p) (mul_nonneg (sq_nonneg _) hM)),
      hg.trans (mul_le_mul_of_nonneg_right (hW y p) (mul_nonneg (ha y) hM))⟩
  · intro y p x hx b d i κ f M hM hf
    obtain ⟨hv, hg⟩ := h.sourcePointwise y p x hx b d i κ f M hM hf
    exact ⟨fun hs => (hv hs).trans (mul_le_mul_of_nonneg_right (hW y p) (mul_nonneg (ha y) hM)),
      fun hs H hH hF => (hg hs H hH hF).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp y p) hB'₀) (add_nonneg hH hM))⟩
  · intro y p β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f M hM hs hf
    exact cutoff_le (h.outputHolder y p β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ b i κ f M hM hs hf)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp y p) hBβ)
        (mul_nonneg (ha y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM)))
  · intro y p β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hs hf
    obtain ⟨hv, hg⟩ := h.sourceHolder y p β hβ hβ' ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ f M hM hs hf
    refine ⟨cutoff_le hv (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp y p) hBβ)
      (mul_nonneg (ha y) (mul_nonneg (add_nonneg hZ₀ hZβ) hM))), ?_⟩
    intro hs H hH hF
    exact cutoff_le (hg hs H hH hF)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp y p) hB'β)
        (mul_nonneg (add_nonneg hZ₀ hZβ) (add_nonneg hH hM)))

private theorem layer_bounds_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {F : Module.End ℂ Forms}
    {δ δ' B B' : ℝ} (hδ : δ' ≤ δ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (h : RetainedLandauLayerKernelBounds hG ΩD V F δ B) :
    RetainedLandauLayerKernelBounds hG ΩD V F δ' B' := by
  intro c p Z hZ
  have hExp := decay_le (layerInitialCenter c.val) (layerInitialCenter p.val) hδ
  have hp := p.val.ac_pos.le
  have hB' : 0 ≤ B' := hB.trans hBB'
  exact (h c p Z hZ).trans (by gcongr)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
private theorem minimiser_bounds_mono {G : GaugeGroup N} {ΩD : Set (Tor (ellT S.L S.mT))}
    {U V : Config N (SequenceAverages.N0 S)} {H : (LBond S → Mat) →ₗ[ℂ] Forms}
    {δ δ' B B' : ℝ} {Bβ : ℝ → ℝ} (hδ : δ' ≤ δ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (hBβ : ∀ β, 0 ≤ β → β < 1 → 0 ≤ Bβ β)
    (h : RetainedLandauMinimiserKernelBounds (G := G) ΩD U V H δ B Bβ) :
    RetainedLandauMinimiserKernelBounds (G := G) ΩD U V H δ' B' Bβ := by
  intro y p Z hZ
  obtain ⟨hv, hg⟩ := h y p Z hZ
  have hExp := decay_le y (layerInitialCenter p.val)
    (show δ' / 2 ≤ δ / 2 by linarith only [hδ])
  have hPos := p.val.ac_pos.le
  have hInv : 0 ≤ spacing[y]⁻¹ := inv_nonneg.mpr (mul_pos (a0_pos S) (aB_pos S y)).le
  have hB' : 0 ≤ B' := hB.trans hBB'
  refine ⟨fun x hx i κ b => (hv x hx i κ b).trans (by gcongr), ?_⟩
  intro β β₀ hb hb' hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ i κ b
  have hK := hBβ β₀ (hb.trans hb') hβ₀
  apply cutoff_le (hg β β₀ hb hb' hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ i κ b)
  gcongr

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
-- Only the estimates in the four-clause conjunction depend on the two constants.
theorem retained_landau_operators_at_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {X J : Forms} {γ δ δ' B B' : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hδ : δ' ≤ δ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (hConst : ∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
      0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β)
    (h : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix) :
    RetainedLandauOperatorsAt hG ΩD U X J γ δ' B' Bβ Bmix := by
  obtain ⟨hInv, hQuad, ⟨hGreen, hLayerπ, hLayer₁, hHπ, hH₁⟩, hRight, hCur⟩ := h
  have hBβ (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1) : 0 ≤ Bβ β :=
    (hConst β 1 hβ hβ' (by norm_num) le_rfl).1
  refine ⟨hInv, ?_, ⟨?_, layer_bounds_mono hG hδ hB hBB' hLayerπ,
    layer_bounds_mono hG hδ hB hBB' hLayer₁,
    minimiser_bounds_mono hδ hB hBB' hBβ hHπ, minimiser_bounds_mono hδ hB hBB' hBβ hH₁⟩, hRight, hCur⟩
  · intro y i x hx f M hM hf
    exact (hQuad y i x hx f M hM hf).trans (by gcongr)
  · intro β ε hβ hβ' hε hε'
    obtain ⟨hBβ, hB'₀, hB'β⟩ := hConst β ε hβ hβ' hε hε'
    obtain ⟨hπ, h₁⟩ := hGreen β ε hβ hβ' hε hε'
    exact ⟨green_bounds_mono hδ hB hBB' hBβ hB'₀ hB'β hπ,
      green_bounds_mono hδ hB hBB' hBβ hB'₀ hB'β h₁⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 3500000 in
theorem retained_fluctuation_claims_mono {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {X J : Forms} {δ δ' B B' : ℝ}
    (hδ : δ' ≤ δ) (hB : 0 ≤ B) (hBB' : B ≤ B')
    (h : RetainedFluctuationClaims hG ΩD U X J B δ) :
    RetainedFluctuationClaims hG ΩD U X J B' δ' := by
  obtain ⟨⟨hP, hC, hPoint⟩, hCurrent, hGauss⟩ := h
  refine ⟨⟨hP, hC, ?_⟩, hCurrent, hGauss⟩
  intro y p x hx b i κ f M hM hf hs
  obtain ⟨hv, hg⟩ := hPoint y p x hx b i κ f M hM hf hs
  have hE : B * Real.exp (-δ * dB S y p) ≤ B' * Real.exp (-δ' * dB S y p) := by
    simp only [neg_mul]
    exact mul_le_mul hBB' (decay_le y p hδ) (Real.exp_pos _).le (hB.trans hBB')
  exact ⟨hv.trans (mul_le_mul_of_nonneg_right hE (mul_nonneg (sq_nonneg _) hM)),
    hg.trans (mul_le_mul_of_nonneg_right hE (mul_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le hM))⟩

/-- The two results at the same wide pair with the same pointwise
coefficient, decay rate, and chart radius. -/
def RetainedLandauAndFluctuationTheorems {G : GaugeGroup N} (hG : G.LieInput)
    (L M₁ R₁ : ℕ) (ϱb ā₀ cPair c₄ cRS cDiv : ℝ) : Prop :=
  ∃ a₂ δ₁ B₁ : ℝ, 0 < a₂ ∧ 0 < δ₁ ∧ 0 ≤ B₁ ∧
    a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
    a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
    a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
    a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧ a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
      (∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
        0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β) ∧
      ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
        ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
      ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
        0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
        (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
        (∀ i x, vectorBlockSpacing S x^3 * ‖J i x‖ ≤ γ) →
        (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
        RetainedLandauOperatorsAt hG ΩD U X J γ δ₁ B₁ Bβ Bmix ∧
          RetainedFluctuationClaims hG ΩD U X J B₁ δ₁

set_option maxRecDepth 7000 in
set_option maxHeartbeats 6800000 in
-- Increase the geometric thresholds and trim the two estimates to common constants.
/-- The fluctuation propagator and Landau operators on the same wide pair,
with shared constants as in the manuscript. -/
theorem retained_landau_and_fluctuation_theorems (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {ā₀ cPair c₄ cRS cDiv : ℝ} (hā₀ : 0 < ā₀) (hcPair : 0 < cPair) (hc₄ : 0 < c₄)
    (hcRS : 0 < cRS) (hcDiv : 0 < cDiv) :
    ∃ M₁ R₁ : ℕ, 10 ≤ M₁ ∧ 21 * R.L ≤ R₁ ∧ ∃ ϱb : ℝ,
      RetainedLandauAndFluctuationTheorems hG R.L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv := by
  obtain ⟨ML, RL, hML, hRL, ϱL, aL, δL, BL, haL, hδL, hBL,
    hL₁, hL₂, hL₃, hL₄, hL₅, hL₆, Bβ, Bmix, hConst, hAtLandau⟩ :=
    retained_landau_operators R G hGc hG hconn hā₀ hcPair hc₄ hcRS hcDiv
  obtain ⟨MF, RF, ϱF, aF, BF, δF, _, hϱF, haF, _, hBF, hδF, hAtFluctuation⟩ :=
    retained_fluctuation_propagator_theorem R G hGc hG hconn (a_sf := 1) (δ_base := 1)
      zero_lt_one zero_lt_one hcPair
  let M₁ := max (R.L^5) (max ML MF)
  let R₁ := max RL RF
  let ϱb := max ϱL ϱF
  let a₂ := min aL aF
  let δ₁ := min δL δF
  let B₁ := max BL BF
  have hM₁ : 10 ≤ M₁ := hML.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨M₁, R₁, hM₁, hRL.trans (le_max_left _ _), ϱb, a₂, δ₁, B₁, lt_min haL haF,
    lt_min hδL hδF, hBL.trans (le_max_left _ _), (min_le_left _ _).trans hL₁, (min_le_left _ _).trans hL₂,
    (min_le_left _ _).trans hL₃, (min_le_left _ _).trans hL₄, (min_le_left _ _).trans hL₅,
    (min_le_left _ _).trans hL₆, Bβ, Bmix, hConst, ?_⟩
  intro S hSL hM hR hϱ hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X J α γ hα hγ hX hXc hJ hJw hSmall
  have hM₅ : 5 ≤ S.mM := by
    have hM' : S.L^5 ≤ S.L ^ S.mM := by
      calc
        S.L^5 = R.L^5 := by rw [hSL]
        _ ≤ S.L ^ S.mM := (le_max_left _ _).trans hM
    by_contra hn
    exact (not_lt_of_ge hM') (Nat.pow_lt_pow_right (by have := S.three_le_L; omega : 1 < S.L)
      (lt_of_not_ge hn))
  have hBigR : 21 * S.L ≤ S.R := by
    rw [hSL]
    exact hRL.trans ((le_max_left _ _).trans hR)
  have hMsub : max 0 (0 + 4) ≤ S.mM - 1 := by omega
  have hMsub' : S.mM - 1 + 1 ≤ S.mM := by omega
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := retained_walk_product_geometry S 0 0 (S.mM - 1)
    hMsub hMsub' hBigR hTor
  have hJlevel (j : ℕ) (_ : j ≤ S.k) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : x ∈ SequenceOperators.bondsOf (S.toDomSeq.Ω j) i) :
      (a0 S * (S.L : ℝ)^j)^3 * ‖J i x‖ ≤ γ := by
    have hj := (S.toDomSeq.mem_iff x j).1 hx.1
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hLe : a0 S * (S.L : ℝ)^j ≤ vectorBlockSpacing S x :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hj) (a0_pos S).le
    have ha : 0 ≤ a0 S * (S.L : ℝ)^j := mul_nonneg (a0_pos S).le (pow_nonneg (Nat.cast_nonneg _) _)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hLe 3) (norm_nonneg _)).trans (hJw i x)
  have hX' : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hlandau := hAtLandau S hSL ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    ((le_max_left _ _).trans hR) ((le_max_left _ _).trans hϱ) hTor ΩD hWide hGrid
    U α₀ hα₀ hU hReg X J α γ hα hγ hX hXc hJ hJw (hSmall.trans (min_le_left _ _))
  have hfluctuation := hAtFluctuation S hSL ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
    ((le_max_right _ _).trans hR) ((le_max_right _ _).trans hϱ) hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hReg X J α γ hα hγ (fun i x _ => hXc i x) hX' hJ hJlevel
    (hSmall.trans (min_le_right _ _))
  exact ⟨retained_landau_operators_at_mono hG hγ (min_le_left _ _) hBL (le_max_left _ _) hConst hlandau,
    retained_fluctuation_claims_mono hG (min_le_right _ _) hBF (le_max_right _ _) hfluctuation⟩

end

end CoreLean.WalkLocal
