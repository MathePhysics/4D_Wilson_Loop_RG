module

public import CoreLean.RetainedLinearisingOperators
public import CoreLean.RetainedConstraintRemainder
public import CoreLean.RetainedLandauOperatorsLayerWide

@[expose] public section

/-! The uniform regular-pair cutoffs needed to apply the linearising-pair theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockHolonomies WalkBridge
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)

/-- The regular chart and all three inputs attached to its actual Hπ. -/
structure RetainedLinearisingSetupAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (α₀ α₁ B θ c₄ : ℝ) : Prop where
  mM : 2 ≤ S.mM
  R : 21 * S.L ≤ S.R
  RM : 4 * S.L^2 ≤ S.R * S.L^S.mM
  reg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD)
  cov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁
  plaq : let εp := 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
    0 ≤ εp ∧ (S.L : ℝ)^2 * εp ≤ c₄ ∧ (S.L : ℝ) * α₁ ≤ c₄ ∧
      ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)
  weighted : let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ
  rightInverse : let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    ∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lieC) →
      retainedLinearisingAverage ΩD V (retainedLinearisingHpi hG ΩD V J ν) = ν
  analytic : AnalyticAt ℂ (fun p : Forms × Forms =>
      (retainedLinearisingHpi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2).toContinuousLinearMap) (X,J)

private theorem retainedLinearisingSetupAt_of_pair (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {α₀ α₁ γ δ Bπ θπ ρ₀ κ γb CT θ c₄ : ℝ} (hm : 2 ≤ S.mM) (hR : 21 * S.L ≤ S.R)
    (hRM : 4 * S.L^2 ≤ S.R * S.L^S.mM) (hθ : 0 ≤ θ) (hθπ : θ ≤ θπ / 2)
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    (hCov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁)
    (hP : let εp := 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
      0 ≤ εp ∧ (S.L : ℝ)^2 * εp ≤ c₄ ∧ (S.L : ℝ) * α₁ ≤ c₄ ∧
        ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2))
    (hPair : RetainedPairOperatorsAt hG ΩD U X J δ ρ₀ θπ Bπ κ γb CT α₁ γ)
    (hQ : let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      ∀ A : Forms, (∀ i x, A i x ∈ G.lieC) → ∀ c : retainedLayerBonds S ΩD,
        Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V A c.val ∈ G.lieC) :
    RetainedLinearisingSetupAt hG ΩD U X J α₀ α₁ (max 1 Bπ) θ c₄ := by
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  have hW : RetainedPairMinimiserBound ΩD V (dirichletHpi hG ΩD V J) θπ Bπ := hPair.2.2.1.1
  have ha (ν : Rows[ΩD]) : AnalyticAt ℂ (fun p : Forms × Forms =>
      dirichletHpi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2 (extendLayerData S ν)) (X,J) :=
    (hPair.1.2.2.2.2.2.1 ν).1
  refine ⟨hm,hR,hRM,hReg,hCov,hP,
    retainedLinearisingHpi_weighted hG ΩD V J hθ hθπ (le_max_right 1 Bπ) hW, ?_,
    retainedLinearisingHpi_analytic_of_values hG ΩD U X J ha⟩
  exact retainedLinearisingHpi_rightInverse hG ΩD V J hQ hPair.2.1.2.1.unit

/-- Choose one uniform cutoff for the original regularity condition and
the actual first Landau layer lift on all admissible large tori. -/
theorem retainedLinearising_select_setup (R : SeqDom) (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) {aBound c₄ : ℝ}
    (haBound : 0 < aBound) (hc₄ : 0 < c₄) :
    ∃ (M₁ R₁ : ℕ) (ϱ a₂ B θ δ : ℝ), 10 ≤ M₁ ∧ 21 * R.L ≤ R₁ ∧
      0 < a₂ ∧ a₂ ≤ aBound ∧ 1 ≤ B ∧ 0 < θ ∧ 0 < δ ∧ θ ≤ δ / 8 ∧
    ∀ (S : SeqDom), S.L = R.L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ),
      0 ≤ α₁ → 0 ≤ γ → RegCovFieldOn S Set.univ U X α₁ →
      (∀ i x, X i x ∈ G.lieC) → (∀ i x, J i x ∈ G.lieC) →
      (∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
    RetainedLinearisingSetupAt hG ΩD U X J α₀ α₁ B θ c₄ := by
  obtain ⟨CQ, -, hE⟩ := retained_pair_operators R G hGc hG hconn hc₄
  obtain ⟨P, hM, hm_sf, hCut, hδ, cPair, θπ, ϱ, Bπ, κ, γb, CT,
    hcPair, hθπ, _, hBπ, _, _, _, _, _, hϱ, hPair⟩ := hE
  obtain ⟨aQ, haQ, hQ⟩ := retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn R.L R.three_le_L
  let θ := min (θπ / 2) (P.rate / 8)
  let a₂ := min (min aBound aQ) (min (P.cutoff N c₄ / 2)
    (min (1 / (320 * (R.L : ℝ))) (min (cPair / (30 * (R.L : ℝ)^3))
      (min (c₄ / (30 * (R.L : ℝ)^5)) (cPair / (R.L : ℝ)^3)))))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hθπ' : θ ≤ θπ / 2 := min_le_left _ _
  have hθδ : θ ≤ P.rate / 8 := min_le_right _ _
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  have ha₂ : 0 < a₂ := by
    dsimp only [a₂]
    exact lt_min (lt_min haBound haQ) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hBounds : a₂ ≤ a₂ := le_rfl
  simp only [a₂, le_min_iff] at hBounds
  obtain ⟨⟨haBound',haQ'⟩,hCut',h320',hPlaq',hε',hγ'⟩ := hBounds
  refine ⟨R.L^P.size.m₁, P.size.R_sf, ϱ, a₂, max 1 Bπ, θ, P.rate,
    hM, P.size.R_sf_ge, ha₂, haBound', le_max_left _ _, hθ, hδ, hθδ, ?_⟩
  intro S hSL hM₁ hR hRM hTor ΩD hWide hGrid U α₀ hα₀ hU hReg X J α₁ γ hα₁ hγ hX hXc hJc hJw hSmall
  have hm₁ : P.size.m₁ ≤ S.mM := by
    by_contra hn
    apply (not_lt_of_ge hM₁)
    rw [hSL]
    exact Nat.pow_lt_pow_right (by have := R.three_le_L; omega : 1 < R.L) (lt_of_not_ge hn)
  have hm : 2 ≤ S.mM := P.size.m_sf_two.trans (hm_sf.trans hm₁)
  have hR' : 21 * S.L ≤ S.R := by
    rw [hSL]
    exact P.size.R_sf_ge.trans hR
  have hLₑ : (S.L : ℝ) = R.L := by exact_mod_cast hSL
  have hRM' : 4 * S.L^2 ≤ S.R * S.L^S.mM := by
    have h := (le_max_left _ _ : 4 * (R.L : ℝ)^2 ≤ _).trans (hϱ.trans hRM)
    rw [← hLₑ] at h
    exact_mod_cast h
  have hA₀ : 0 ≤ (S.L : ℝ)^S.mM * α₀ := by positivity
  have h₀ : (S.L : ℝ)^S.mM * α₀ ≤ a₂ := by linarith only [hSmall,hα₁,hγ]
  have h₁ : α₁ ≤ a₂ := by linarith only [hSmall,hA₀,hγ]
  have h₂ : γ ≤ a₂ := by linarith only [hSmall,hA₀,hα₁]
  have hQsmall : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aQ :=
    ((le_add_of_nonneg_right hγ).trans hSmall).trans haQ'
  have hL₀ : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast Nat.one_le_of_lt S.Lpos
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ)^S.mM * α₀ ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 320 * (R.L : ℝ) by positivity)).1 (h₀.trans h320')
    rw [← hLₑ] at h
    nlinarith only [h]
  let εp := 30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
  have hεp : 0 ≤ εp := by dsimp only [εp]; positivity
  have hεpPair : εp ≤ cPair := by
    have h := (le_div_iff₀ (show 0 < 30 * (R.L : ℝ)^3 by positivity)).1 (h₀.trans hPlaq')
    rw [← hLₑ] at h
    dsimp only [εp]
    nlinarith only [h]
  have hεpc : (S.L : ℝ)^2 * εp ≤ c₄ := by
    have h := (le_div_iff₀ (show 0 < 30 * (R.L : ℝ)^5 by positivity)).1 (h₀.trans hε')
    rw [← hLₑ] at h
    dsimp only [εp]
    nlinarith only [h]
  have hα₁c : (S.L : ℝ) * α₁ ≤ c₄ := by
    have h := (le_div_iff₀ (show 0 < 30 * (R.L : ℝ)^5 by positivity)).1 (h₁.trans hε')
    rw [← hLₑ] at h
    have hL₅ : (S.L : ℝ) ≤ (S.L : ℝ)^5 := le_self_pow₀ hL₁ (by norm_num)
    have hp := mul_le_mul_of_nonneg_right hL₅ hα₁
    nlinarith only [h,hp,mul_nonneg (pow_nonneg hL₀.le 5) hα₁]
  have hγc : (S.L : ℝ)^3 * γ ≤ cPair := by
    rw [hLₑ, mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 3)).1 (h₂.trans hγ')
  have hα₁Pair : α₁ ≤ cPair := (h₁.trans hγ').trans
    (div_le_self hcPair.le (one_le_pow₀ (by rw [← hLₑ]; exact hL₁)))
  have hJn : landauValueNorm (fun _ => 1) (-3) J ≤ (S.L : ℝ)^3 * γ := by
    apply landauValueNorm_le
    intro i x
    refine (by simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat] using hJw i x :
      landauSiteWeight (fun _ => 1) x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖J i x‖ ≤ γ).trans ?_
    exact le_mul_of_one_le_left hγ (one_le_pow₀ hL₁)
  have hReg' := retained_landau_regWide_restrict ΩD U α₀ hReg
  have hCov : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ :=
    ⟨fun j i x _ => hX.value j i x trivial, fun j i k x _ _ => hX.difference j i k x trivial trivial⟩
  have hPlaq := retainedLinearising_plaquettes U α₀ hα₀ hR' h320 hReg
  have hPair' := hPair S hSL hR hRM ΩD hWide U hU α₀ hα₀ hReg' (h₀.trans hCut')
    (Or.inl ⟨hm₁,hTor,hGrid⟩) εp hεp hεpPair hPlaq X (fun i x _ => hXc i x) α₁ hα₁ hα₁Pair hCov
    J hJc ((S.L : ℝ)^3 * γ) (mul_nonneg (pow_nonneg hL₀.le 3) hγ) hγc hJn
  have hQ' := hQ S hSL hR' (CoreLean.SFBounds.hn_of_mM S hm) (retainedFluctuation_wideDom_of_isWide hWide)
    U α₀ hα₀ hU hReg' X α₁ hα₁ hCov (fun i x _ => hXc i x) hQsmall
  exact retainedLinearisingSetupAt_of_pair hG ΩD U X J hm hR' hRM' hθ.le hθπ' hReg' hCov
    ⟨hεp,hεpc,hα₁c,hPlaq⟩ hPair' (fun A hA c => hQ' A hA c.val)

end

end CoreLean.WalkLocal
