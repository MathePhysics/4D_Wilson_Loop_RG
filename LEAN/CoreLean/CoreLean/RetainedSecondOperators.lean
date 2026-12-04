import CoreLean.RetainedPairOperators
import CoreLean.RetainedLandauOperatorsLayerWide

/-! The operators of the second variational equation on the retained domains. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete BlockFormDirichlet CompressedInverse SFBounds WalkBridge
  MultiscaleAverages BlockHolonomies
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The second Green operator with its response to retained layer data removed. -/
def retainedSecondProjectedGreen {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (J : Forms) : Module.End ℂ Forms :=
  let F := dirichletGc hG ΩD V J
  F - F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F ∘ₗ
    Qseq S (fun _ => True) logM V ∘ₗ F

/-- The unweighted order minus one norm of the retained layer data. -/
def retainedSecondLayerNorm (ΩD : Set Torus) (ν : Layer[ΩD] → Mat) : ℝ :=
  sSup (Set.range fun c : Layer[ΩD] => c.val.ac * ‖ν c‖)

/-- The operators of the second equation at a retained pair. -/
def RetainedSecondOperatorsAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X J : Forms) (Bb : ℝ) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V (Y : Forms) := AverageHolo.moveC U (truncD S D Y)
  let F := GsD S hG (fun _ => True) logM (V X) 1 D (aC_ne S)
  let Fc := dirichletGc hG ΩD (V X) J
  let Δ₂ := dirichletDelta2 hG ΩD (V X) J
  let P := piF1 hG D
  let p₀ := (X, J)
  IsUnit (ckern P (DeltaAD S hG (fun _ => True) logM (V X) 1 D (aC_ne S))) ∧
    IsUnit (ckern P (dirichletGcOperator hG ΩD (V X) J)) ∧
    IsUnit (kerLin (ι := Layer[ΩD]) (V := lieCE hG) (retainedLayerGreenKernel hG (V X) F)) ∧
    IsUnit (kerLin (ι := Layer[ΩD]) (V := lieCE hG) (retainedLayerGreenKernel hG (V X) Fc)) ∧
    (∀ A : Forms,
      HasSum (fun n : ℕ => ((F * Δ₂)^n) (F A)) (Fc A) ∧
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletGc hG ΩD (V p.1) p.2 A) p₀ ∧
      AnalyticAt ℂ (fun p : Forms × Forms => retainedSecondProjectedGreen hG ΩD (V p.1) p.2 A) p₀) ∧
    (∀ ν : Layer[ΩD] → Mat,
      AnalyticAt ℂ (fun p : Forms × Forms => dirichletH0 hG ΩD (V p.1) (extendLayerData S ν)) p₀ ∧
      landauFieldNorm (V X) (fun _ => 1) (dirichletH0 hG ΩD (V X) (extendLayerData S ν)) ≤
        Bb * retainedSecondLayerNorm ΩD ν)

/-- The uniform conclusion under the large-torus Landau hypotheses.
The layer coefficient is the one from the pair theorem. -/
def RetainedSecondOperatorsTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (ā₀ c₄ cRS cDiv : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ Bb a₂ : ℝ),
    10 ≤ L ^ P.size.m₁ ∧ P.size.m_sf ≤ P.size.m₁ ∧ 0 < P.cutoff N c₄ ∧
    0 < cPair ∧ 0 < θ ∧ 0 < Bb ∧ 0 < a₂ ∧
    max (4 * (L : ℝ)^2) (12 * θ⁻¹ * Real.log L) ≤ ϱ ∧
    a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
    a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
    a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
    a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧ a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧
    ∀ S : SeqDom, S.L = L → P.size.m₁ ≤ S.mM → P.size.R_sf ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
      0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
      RetainedSecondOperatorsAt hG ΩD U X J Bb

set_option maxRecDepth 5000 in
-- Use the same retained layer inverse for the holomorphic projection and H₀.
/-- Read the second equation from the physical pair estimates. -/
theorem retained_second_operators_at_of_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {δ₀ Bg θ Bb κ γb CT α₁ γ : ℝ} (hθ : 0 ≤ θ)
    (hPair : RetainedPairOperatorsAt hG ΩD U X J δ₀ Bg θ Bb κ γb CT α₁ γ)
    (hAverage : RetainedPairAverageAnalytic ΩD U X) :
    RetainedSecondOperatorsAt hG ΩD U X J Bb := by
  classical
  unfold RetainedSecondOperatorsAt
  intro D V F Fc Δ₂ P p₀
  obtain ⟨⟨hF, _, _, hc, hAnal, hAnalLift, hSeries, _, _, _⟩,
    ⟨hBlock, _, _, hBlockC, _⟩, ⟨_, _, hH₀, _⟩, _⟩ := hPair
  refine ⟨hF.2.2, hc, hBlock.unit, hBlockC.unit, ?_, ?_⟩
  · intro A
    have hFst : AnalyticAt ℂ (Prod.fst : Forms × Forms → Forms) p₀ := analyticAt_fst
    have hQ (W : Forms) : AnalyticAt ℂ (fun p : Forms × Forms =>
        Qseq S (fun _ => True) logM (V p.1) W) p₀ := by
      have h := (hAverage.average W).comp hFst
      exact h
    have hFc (W : Forms) : AnalyticAt ℂ (fun p : Forms × Forms =>
        dirichletGc hG ΩD (V p.1) p.2 W) p₀ := (hAnal W).2.2.2
    have hQFc := analyticAt_linearMap_apply hQ (hFc A)
    have hLift (ν : LBond S → Mat) :=
      retainedLayerLift_background_analyticAt hG ΩD hQ hFc hBlockC.unit ν
    have hCorrection := analyticAt_linearMap_apply
      (T := fun p : Forms × Forms =>
        let Fp := dirichletGc hG ΩD (V p.1) p.2
        Fp ∘ₗ QseqStar S (fun _ => True) logM (V p.1) ∘ₗ retainedLayerInverseL hG ΩD (V p.1) Fp)
      (by intro ν; simpa only [LinearMap.comp_apply] using hLift ν) hQFc
    refine ⟨(hSeries A).2.2, hFc A, ?_⟩
    exact ((hFc A).sub hCorrection).congr (Filter.Eventually.of_forall fun _ => rfl)
  · intro ν
    refine ⟨(hAnalLift ν).2.2, ?_⟩
    have hW : landauWeightOfRate (S := S) 0 (fun _ => 1) := by
      refine ⟨fun _ => zero_lt_one, fun p q => ?_⟩
      simp
    have hNorm : 0 ≤ retainedSecondLayerNorm ΩD ν := by
      apply Real.sSup_nonneg
      rintro _ ⟨b, rfl⟩
      exact mul_nonneg b.val.ac_pos.le (norm_nonneg _)
    have hν : RetainedPairLayerBound ΩD (fun _ => 1) (-1) ν (retainedSecondLayerNorm ΩD ν) := by
      intro b
      simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
      exact le_csSup (Set.finite_range _).bddAbove ⟨b, rfl⟩
    exact hH₀ (fun _ => 1) 0 le_rfl (by positivity) hW ν _ hNorm hν

set_option maxRecDepth 6000 in
-- Choose the radius after the common pair bounds so the H₀ constant is unchanged.
/-- The operators of the second equation under the retained wide-class hypotheses. -/
theorem retained_second_operators (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {ā₀ c₄ cRS cDiv : ℝ} (hā₀ : 0 < ā₀) (hc₄ : 0 < c₄)
    (hcRS : 0 < cRS) (hcDiv : 0 < cDiv) :
    RetainedSecondOperatorsTheorem hG R.L ā₀ c₄ cRS cDiv := by
  let L := R.L
  have hL : 3 ≤ L := R.three_le_L
  have hLp : 0 < (L : ℝ) := by exact_mod_cast R.Lpos
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast R.Lpos
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hsqrt : 1 ≤ Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
  obtain ⟨CQ, _, P, hM₁, hm_sf, hPcut, _, cPair, θ, ϱ, Bb, κ, γb, CT,
    hcPair, hθ, _, hBb, _, _, _, _, _, hϱ, hPair⟩ :=
    retained_pair_operators R G hGc hG hconn hc₄
  obtain ⟨aA, haA, hAverage⟩ := retained_pair_average_analytic_uniform G hGc L hL
  let e := min (P.cutoff N c₄ / 2) (min aA (cPair / (L : ℝ)^3))
  let a₂ := min (ā₀ / 2) (min (1 / (320 * (L : ℝ)))
    (min (cPair / (30 * Real.sqrt N * (L : ℝ)^3))
      (min (c₄ / (30 * Real.sqrt N * (L : ℝ)^5))
        (min (cRS / (30 * (N : ℝ) * (L : ℝ)^3)) (min (cDiv / (4 * (L : ℝ)^3)) e)))))
  have ha₂ : 0 < a₂ := by dsimp only [a₂, e]; positivity
  have hCuts : a₂ ≤ ā₀ / 2 ∧ a₂ ≤ 1 / (320 * (L : ℝ)) ∧
      a₂ ≤ cPair / (30 * Real.sqrt N * (L : ℝ)^3) ∧
      a₂ ≤ c₄ / (30 * Real.sqrt N * (L : ℝ)^5) ∧
      a₂ ≤ cRS / (30 * (N : ℝ) * (L : ℝ)^3) ∧
      a₂ ≤ cDiv / (4 * (L : ℝ)^3) ∧ a₂ ≤ e := by
    simpa only [a₂, le_min_iff] using (le_refl a₂)
  obtain ⟨hCut0, hCut320, hCutP, hCut4, hCutRS, hCutDiv, hCutE⟩ := hCuts
  have hSep : max (4 * (L : ℝ)^2) (12 * θ⁻¹ * Real.log L) ≤ ϱ :=
    max_le ((le_max_left _ _).trans hϱ)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))
  refine ⟨P, cPair, θ, ϱ, Bb, a₂, hM₁, hm_sf, hPcut, hcPair, hθ, hBb, ha₂, hSep,
    hCut0, hCut320, hCutP, hCut4, hCutRS, hCutDiv, ?_⟩
  intro S hSL hM hR hRM hTor ΩD hWide hGrid U α₀ hα₀ hU hReg
    X J α₁ γ hα₁ hγ hX hXc hJ hJw hSize
  have hSₗ : (S.L : ℝ) = L := by exact_mod_cast hSL
  have hRS : 21 * S.L ≤ S.R := by rw [hSL]; exact P.size.R_sf_ge.trans hR
  have hm₂ : 2 ≤ S.mM := P.size.m_sf_two.trans (hm_sf.trans hM)
  have hα₀M : 0 ≤ (S.L : ℝ)^S.mM * α₀ := by positivity
  have hα₀a : (S.L : ℝ)^S.mM * α₀ ≤ a₂ := by linarith
  have hα₁a : α₁ ≤ a₂ := by linarith
  have hγa : γ ≤ a₂ := by linarith
  have hα₀Cut : (S.L : ℝ)^S.mM * α₀ ≤ P.cutoff N c₄ / 2 :=
    hα₀a.trans (hCutE.trans (min_le_left _ _))
  have hαa : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aA :=
    ((le_add_of_nonneg_right hγ).trans hSize).trans
      (hCutE.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCutγ : a₂ ≤ cPair / (L : ℝ)^3 :=
    hCutE.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα₁P : α₁ ≤ cPair :=
    (hα₁a.trans hCutγ).trans (div_le_self hcPair.le (one_le_pow₀ hL1))
  have hγP : (S.L : ℝ)^3 * γ ≤ cPair := by
    rw [hSₗ, mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 3)).mp (hγa.trans hCutγ)
  have hJnorm : landauValueNorm (fun _ => 1) (-3) J ≤ (S.L : ℝ)^3 * γ := by
    apply landauValueNorm_le
    intro i x
    have hγL : γ ≤ (S.L : ℝ)^3 * γ := by
      rw [hSₗ]
      exact le_mul_of_one_le_left hγ (one_le_pow₀ hL1)
    exact (by simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat] using hJw i x :
      landauSiteWeight (fun _ => 1) x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖J i x‖ ≤ γ).trans hγL
  let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  have hεp : 0 ≤ εp := by dsimp only [εp]; positivity
  have hεpP : εp ≤ cPair := by
    have ha := (le_div_iff₀ (show 0 < 30 * Real.sqrt N * (L : ℝ)^3 by positivity)).mp
      (hα₀a.trans hCutP)
    dsimp only [εp]
    rw [← hSₗ] at ha
    nlinarith only [ha]
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1 := by
    have ha := (le_div_iff₀ (show 0 < 320 * (L : ℝ) by positivity)).mp (hα₀a.trans hCut320)
    rw [← hSₗ] at ha
    nlinarith only [ha]
  have hRM' : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hRS
  have hPlaq : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2) := by
    intro j _ i k x hx
    have hp := S.toDomSeq.wide_plaquettes_torus hRM' hα₀ h320 hReg i k hx
    change _ ≤ 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ / ((S.L : ℝ)^j)^2 at hp
    have hSpacing : a0 S / sp S.L S.k j = ((S.L : ℝ)^j)⁻¹ := by
      change eta S.L S.k / ((S.L : ℝ)^j * eta S.L S.k) = _
      field_simp [(eta_pos (k := S.k) S.Lpos).ne']
    rw [hSpacing, inv_pow, ← div_eq_mul_inv]
    refine hp.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    dsimp only [εp]
    calc
      _ = 1 * (30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) := by ring
      _ ≤ Real.sqrt N * (30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = _ := by ring
  have hRegD := retained_landau_regWide_restrict ΩD U α₀ hReg
  have hWideD := (retained_landau_wide_domain_conditions ΩD hWide).1
  have hXD : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hAvg := hAverage S hSL hRS hm₂ hWideD U α₀ hα₀ hU hRegD X α₁ hα₁ hXD hαa
  have hPair' := hPair S hSL hR hRM ΩD hWide U hU α₀ hα₀ hRegD hα₀Cut
    (Or.inl ⟨hM, hTor, hGrid⟩) εp hεp hεpP hPlaq
    X (fun i x _ => hXc i x) α₁ hα₁ hα₁P hXD
    J hJ ((S.L : ℝ)^3 * γ) (by positivity) hγP hJnorm
  exact retained_second_operators_at_of_pair hG ΩD U X J hθ.le hPair' hAvg

end

end CoreLean.WalkLocal
