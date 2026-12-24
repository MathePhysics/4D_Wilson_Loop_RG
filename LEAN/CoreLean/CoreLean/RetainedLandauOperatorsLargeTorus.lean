module

public import CoreLean.RetainedLandauOperatorsAnalytic
public import CoreLean.RetainedLandauOperatorsAssemble
public import CoreLean.RetainedLandauOperatorsLocalWide
public import CoreLean.RetainedLandauOperatorsManuscript
public import CoreLean.RetainedLandauOperatorsWeightedWide
public import CoreLean.WalkDirichletSharedBounds

@[expose] public section

/-! Assembly of the large-torus theorem from the uniform estimates of clause (iii). -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds SmallFieldBlocks WalkBridge MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- Clause (iii) for a single wide pair. -/
def RetainedLandauEstimatesAt {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    (ΩD : Set (Tor (ellT S.L S.mT))) (U V : Config N (SequenceAverages.N0 S)) (J : Forms[S])
    (δ B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ) : Prop :=
  let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
  let Fπ := dirichletGpi S hG d
  let F₁ := dirichletG1 hG ΩD V J
  (∀ β₀ ε : ℝ, 0 ≤ β₀ → β₀ < 1 → 0 < ε → ε ≤ 1 →
    RetainedLandauGreenBounds U V Fπ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀) ∧
      RetainedLandauGreenBounds U V F₁ δ β₀ ε B (Bβ β₀) (Bmix ε 0) (Bmix ε β₀)) ∧
  RetainedLandauLayerKernelBounds hG ΩD V Fπ δ B ∧
  RetainedLandauLayerKernelBounds hG ΩD V F₁ δ B ∧
  RetainedLandauMinimiserKernelBounds (G := G) ΩD U V (dirichletHpi hG ΩD V J) δ B Bβ ∧
  RetainedLandauMinimiserKernelBounds (G := G) ΩD U V (dirichletH1 hG ΩD V J) δ B Bβ

/-- Uniform form of the remaining estimate, with the common fine/layer
resolvent data and a lower bound on the final pointwise coefficient. -/
def RetainedLandauUniformEstimates {G : GaugeGroup N} (hG : G.LieInput) (R : SeqDom) : Prop :=
  ∀ (r ρ θ B₀ Bfine Clayer BH CQ C₂ Bmin : ℝ),
    0 < r → 0 < ρ → ρ ≤ r / 16 → 0 < θ → θ ≤ ρ / 2 →
    0 ≤ B₀ → 0 ≤ Bfine → 0 < Clayer → 0 ≤ BH → 0 ≤ CQ → 0 ≤ C₂ → 0 ≤ Bmin →
  ∀ (Cβ C'₀ C'β : {β : ℝ // 0 ≤ β ∧ β < 1} → {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℝ),
    (∀ β ε, 0 ≤ Cβ β ε) → (∀ β ε, 0 ≤ C'₀ β ε) → (∀ β ε, 0 ≤ C'β β ε) →
  ∃ e ϱ δ B : ℝ, 0 < e ∧ 0 < δ ∧ Bmin ≤ B ∧
    ∃ (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ),
      (∀ β ε : ℝ, 0 ≤ β → β < 1 → 0 < ε → ε ≤ 1 →
        0 ≤ Bβ β ∧ 0 ≤ Bmix ε 0 ∧ 0 ≤ Bmix ε β) ∧
    ∀ S : SeqDom, S.L = R.L → ϱ ≤ RM[S] →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
    ∀ (X J : Forms[S]) (α γ : ℝ), 0 ≤ α → 0 ≤ γ → α + γ ≤ e →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
      (∀ i x, J i x ∈ G.lieC) → (∀ i x, vectorBlockSpacing S x^3 * ‖J i x‖ ≤ γ) →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      (∀ i x, V i x ∈ G.complexified) →
      RetainedLandauWeightedPairData hG ΩD V J ρ θ Bfine Clayer BH CQ →
      (∀ (A : Forms[S]) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
        ‖Qat S V A q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) →
      (∀ (W : Forms[S]) (σ K : ℝ) (base : Bp S), 0 ≤ σ → σ ≤ ρ → 0 ≤ K →
        (∀ i x, fineAveragingWeight S σ 1 base x * ‖W i x‖ ≤ K) →
        ∀ i x, fineAveragingWeight S σ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) →
      (∀ β ε, PhysicalPropagatorBounds hG ΩD U V r β.val ε.val B₀ (Cβ β ε) (C'₀ β ε) (C'β β ε)) →
      RetainedLandauEstimatesAt hG ΩD U V J δ B Bβ Bmix
-- Fix all physical parameters before choosing the final smallness threshold.
/-- The large-torus Landau theorem follows from uniform estimates (iii).
The weighted pair supplies the remaining inversion, current and Lie constraints. -/
theorem retained_landau_operators_large_torus_of_uniform_estimates (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {ā₀ cPair c₄ cRS cDiv : ℝ} (hā₀ : 0 < ā₀) (hcPair : 0 < cPair) (hc₄ : 0 < c₄)
    (hcRS : 0 < cRS) (hcDiv : 0 < cDiv)
    (hEstimates : RetainedLandauUniformEstimates hG R) :
    ∃ M₁ R₁ : ℕ, 10 ≤ M₁ ∧ 21 * R.L ≤ R₁ ∧ ∃ ϱb : ℝ,
      RetainedLandauOperatorsLargeTorusTheorem hG R.L M₁ R₁ ϱb ā₀ cPair c₄ cRS cDiv := by
  classical
  obtain ⟨mW, eW, r, ρ, θ, ϱW, B₀, Bfine, Clayer, BH, CQ, heW, _, hr, _,
    hρ, hρr, hθ, hθρ, hB₀, hBfine, hClayer, hBH, hCQ, _, hWidePair⟩ :=
    retained_landau_weighted_pair_of_global_wide R G hGc hG hconn
      (a_sf := 1) (δ_base := 1) zero_lt_one zero_lt_one hcPair
  obtain ⟨mA, eA, heA, _, hAnalytic⟩ :=
    retained_landau_analytic_of_wide_regular G hGc hG hconn R.L R.three_le_L (a_sf := 1) zero_lt_one
  obtain ⟨eQ, heQ, hComplex⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn R.L R.three_le_L
  obtain ⟨eV, heV, hTrans⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn R.L R.three_le_L
  obtain ⟨e₂, K₂, he₂, hK₂, hQuad⟩ := dirichletDelta2_weighted_of_wide_regular G hGc hG hconn R.L R.three_le_L
  let cθ := R.toContSeq.c1 1 (θ / 2)
  have hcθ : 0 ≤ cθ := by dsimp only [cθ, Summation.ContSeq.c1]; positivity
  obtain ⟨eL, Kloc, heL, hKloc, hLocal⟩ := retained_landau_quadratic_local_of_weighted_wide
    G hGc hG hconn R.L R.three_le_L (ρ := ρ) (θ := θ) (B := Bfine) (C := Clayer) (BH := BH)
      (CQ := CQ) (cθ := cθ) hρ.le hθ hBfine hClayer.le hcθ
  let H := Clayer * (8 * Real.exp ((θ / 2) * (R.L + 2)) * cθ) *
    (Real.sqrt N * (8 * 2 * (R.L : ℝ)^3 * Bfine))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let C₂ := 48 * (N : ℝ) * K₂ * averagingWeightLoss R ρ ^ 2 * H
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂, averagingWeightLoss]; positivity
  have hPhysicalUniform (β : {β : ℝ // 0 ≤ β ∧ β < 1}) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :=
    hWidePair β.val ε.val β.property.1 β.property.2 ε.property.1 ε.property.2
  choose Cβ C'₀ C'β hCβ hC'₀ hC'β hPhysicalUniform using hPhysicalUniform
  obtain ⟨eE, ϱE, δ, B, heE, hδ, hBmin, Bβ, Bmix, hConstants, hEst⟩ :=
    hEstimates r ρ θ B₀ Bfine Clayer BH CQ C₂ Kloc hr hρ hρr hθ hθρ hB₀ hBfine hClayer hBH hCQ hC₂ hKloc
      Cβ C'₀ C'β hCβ hC'₀ hC'β
  let m := max mW (max mA 5)
  let ϱ := max ϱW (max ϱE (max (18 * (R.L : ℝ)) (R.toContSeq.r1 1 (θ / 2))))
  let c₀ := min (ā₀ / 2) (1 / (320 * (R.L : ℝ)))
  let c₁ := min (cPair / (30 * Real.sqrt N * (R.L : ℝ)^3)) (c₄ / (30 * Real.sqrt N * (R.L : ℝ)^5))
  let c₂ := min (cRS / (30 * (N : ℝ) * (R.L : ℝ)^3)) (cDiv / (4 * (R.L : ℝ)^3))
  let c₃ := min (min eW eA) (min eQ eV)
  let c₄' := min (min e₂ eL) (min eE 1)
  let a := min (min c₀ c₁) (min c₂ (min c₃ c₄'))
  have hLpos : (0 : ℝ) < R.L := by exact_mod_cast R.Lpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hcp : 0 < cPair / (30 * Real.sqrt N * (R.L : ℝ)^3) := by positivity
  have hc4 : 0 < c₄ / (30 * Real.sqrt N * (R.L : ℝ)^5) := by positivity
  have ha₃ : 0 < c₃ := lt_min (lt_min heW heA) (lt_min heQ heV)
  have ha₄ : 0 < c₄' := lt_min (lt_min he₂ heL) (lt_min heE one_pos)
  have ha : 0 < a := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min hcp hc4))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min ha₃ ha₄))
  have hBounds := (show a ≤ a by rfl)
  simp only [a, c₀, c₁, c₂, c₃, c₄', le_min_iff] at hBounds
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, ⟨⟨heW', heA'⟩, heQ', heV'⟩, ⟨he₂', heL'⟩, heE', hOne⟩ := hBounds
  have hM₁ : 10 ≤ R.L^m := by
    have hm₀ : 3 ≤ m := (by norm_num : 3 ≤ 5).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (by norm_num : 10 ≤ (3 : ℕ)^3).trans ((Nat.pow_le_pow_left R.three_le_L _).trans
      (Nat.pow_le_pow_right R.Lpos hm₀))
  refine ⟨R.L^m, 21 * R.L, hM₁, le_rfl, ϱ, a, δ, B, ha, hδ, hKloc.trans hBmin,
    h1, h2, h3, h4, h5, h6, Bβ, Bmix, hConstants, ?_⟩
  intro S hSL hm hR hϱ hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X J α γ hα hγ hX hXc hJ hJw hSmall
  have hm' : m ≤ S.mM := by
    by_contra hn
    apply (not_lt_of_ge hm)
    rw [hSL]
    exact Nat.pow_lt_pow_right (by have := R.three_le_L; omega : 1 < R.L) (lt_of_not_ge hn)
  have hR' : 21 * S.L ≤ S.R := by rwa [hSL]
  have hS₅ : 5 ≤ S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hm'
  have he : max 0 (0 + 4) ≤ S.mM - 1 := by omega
  have heM : S.mM - 1 + 1 ≤ S.mM := by omega
  obtain ⟨_, _, _, _, _, _, _, hn, _⟩ := retained_walk_product_geometry S 0 0 (S.mM - 1) he heM hR' hTor
  have hWideFine := (retained_landau_wide_domain_conditions ΩD hWide).1
  have hReg' := retained_landau_regWide_restrict ΩD U α₀ hReg
  have hX' : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hα₀α := (le_add_of_nonneg_right hγ).trans hSmall
  have hαγ := (le_add_of_nonneg_left (by positivity : 0 ≤ (S.L : ℝ)^S.mM * α₀)).trans
    (show (S.L : ℝ)^S.mM * α₀ + (α + γ) ≤ a by rwa [← add_assoc])
  have hγ₁ : γ ≤ 1 := ((le_add_of_nonneg_left hα).trans hαγ).trans hOne
  have hData := hPhysicalUniform ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩
  obtain ⟨_, hPair, hRow, hCurrent⟩ := hData S hSL ((le_max_left _ _).trans hm') hR' hTor
    ((le_max_left _ _).trans hϱ) hn ΩD hGrid hWide U α₀ hα₀ hU hReg X J α γ hα hγ hXc hJ hX hJw
      (hSmall.trans heW')
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  have hV := (hTrans S hSL hR' hn hWideFine U α₀ hα₀ hU hReg' X (fun i x _ => hXc i x)
    α hα hX' (hα₀α.trans heV')).1
  have hEqc : S.toContSeq.c1 1 (θ / 2) = cθ := by simp only [cθ, Summation.ContSeq.c1, SeqDom.toContSeq, hSL]
  have hS₁₈ : 18 * (S.L : ℝ) ≤ RM[S] := by
    rw [show (S.L : ℝ) = R.L by exact_mod_cast hSL]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM[S] := by
    rw [show S.toContSeq.r1 1 (θ / 2) = R.toContSeq.r1 1 (θ / 2) by
      simp only [Summation.ContSeq.r1, SeqDom.toContSeq, hSL]]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hϱ
  have hQraw (A : Forms[S]) (hPA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (c : retainedLayerBonds S ΩD) :
      Qseq S (fun _ => True) logM V A c.val ∈ G.lieC :=
    hComplex S hSL hR' hn hWideFine U α₀ hα₀ hU hReg' X α hα hX' (fun i x _ => hXc i x)
      (hα₀α.trans heQ') A (by rw [← hPA]; exact QLieC.piF1_mem hG _ A) c.val
  obtain ⟨hAnalGreen, hAnalLayer⟩ := hAnalytic S hSL (((le_max_left _ _).trans (le_max_right _ _)).trans hm')
    hR' hTor hn ΩD hGrid hWideFine U α₀ hα₀ hU hReg' X α hα hX' (fun i x _ => hXc i x)
    (hα₀α.trans heA') J hPair.firstUnit hPair.fullUnit hPair.firstLayer.1 hPair.fullLayer.1
  have hLocal' := hLocal S hSL hR' hn hEqc hS₁₈ hSum hWideFine U α₀ hα₀ hU hReg' X J α γ hα hγ hX'
    (fun i x _ => hXc i x) (hα₀α.trans heL') hJw hPair hRow
  have hAdj (c : LBond S) : c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J c‖ ≤ H * γ := by
    simpa only [H, hEqc, averagingWeightLoss, hSL, zero_mul, Real.exp_zero, mul_one] using
      retained_landau_transpose_current_bound_of_pair hG hPair hρ.le hθ hBfine hClayer.le hγ hS₁₈ hSum hRow hJw c
  have hQuad' (W : Forms[S]) (σ K : ℝ) (base : Bp S) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (hK : 0 ≤ K)
      (hW : ∀ i x, fineAveragingWeight S σ 1 base x * ‖W i x‖ ≤ K) (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      fineAveragingWeight S σ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K := by
    have hApply := hQuad S hSL hR' hn hWideFine U α₀ hα₀ hU hReg' X (fun i x _ => hXc i x) α hα hX'
      (hα₀α.trans he₂') J (mul_nonneg hH hγ) hσ hAdj base W K
    have h : fineAveragingWeight S σ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤
        48 * (N : ℝ) * K₂ * averagingWeightLoss S σ ^ 2 * (H * γ) * K := by
      apply hApply <;> assumption
    have hLoss : averagingWeightLoss S σ ≤ averagingWeightLoss R ρ := by
      unfold averagingWeightLoss
      rw [hSL]
      gcongr
    have hNonneg : 0 ≤ averagingWeightLoss S σ := by unfold averagingWeightLoss; positivity
    have hCoefficient : 48 * (N : ℝ) * K₂ * averagingWeightLoss S σ ^ 2 * (H * γ) ≤ C₂ := by
      dsimp only [C₂]
      calc
        _ ≤ 48 * (N : ℝ) * K₂ * averagingWeightLoss R ρ ^ 2 * (H * γ) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hH hγ₁) (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right hCoefficient hK)
  have hPhysical (β : {β : ℝ // 0 ≤ β ∧ β < 1}) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
      PhysicalPropagatorBounds hG ΩD U V r β.val ε.val B₀ (Cβ β ε) (C'₀ β ε) (C'β β ε) :=
    (hPhysicalUniform β ε S hSL ((le_max_left _ _).trans hm') hR' hTor
      ((le_max_left _ _).trans hϱ) hn ΩD hGrid hWide U α₀ hα₀ hU hReg X J α γ hα hγ hXc hJ hX hJw
        (hSmall.trans heW')).1
  obtain ⟨hGreen, hLayerπ, hLayer₁, hHπ, hH₁⟩ := hEst S hSL (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ)
    ΩD hWideFine U hU X J α γ hα hγ (hαγ.trans heE') hX' hJ hJw hV hPair hRow hQuad' hPhysical
  apply retained_landau_operators_at_of_bounds hG ΩD U X J γ δ B Bβ Bmix hPair hQraw hAnalGreen hAnalLayer
    _ hGreen hLayerπ hLayer₁ hHπ hH₁ hCurrent
  intro y i x hx A M hM hA
  exact (hLocal' y i x hx A M hM hA).trans (by gcongr)

end

end CoreLean.WalkLocal
