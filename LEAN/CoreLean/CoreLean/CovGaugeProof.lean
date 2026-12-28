module

public import CoreLean.CovGaugeI
public import CoreLean.CovGaugeII
public import CoreLean.CovGaugeIII
public import CoreLean.CovGaugeIIIb

@[expose] public section

/-! # `lem:covariant-gauge`: the proof

The statement `CovariantGaugeStatement` (BALABAN_CORE.tex, `lem:covariant-gauge`, with the factor `e^{3·}` of
FINDINGS F567) from its parts: (i) `cube_theta_i`, (ii) `cube_theta_cov`, (iii) `cube_theta_gauge` and, for a gauge
field as in `lem:critical-membership`, `cube_theta_gauge_critical`, at the least of their thresholds.
* `covariant_gauge_statement`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SequenceAverages

variable {N : ℕ} [NeZero N]

/-- **`lem:covariant-gauge`.** -/
theorem covariant_gauge_statement (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    CovariantGaugeStatement hG R₀ P₀ := by
  obtain ⟨c₁, hc₁, hI⟩ := cube_theta_i G hG hGc R₀ P₀ hP₀
  obtain ⟨c₂, hc₂, hII⟩ := cube_theta_cov G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₃, hc₃, hIII⟩ := cube_theta_gauge G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₄, hc₄, hIV⟩ := cube_theta_gauge_critical G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min (min c₁ c₂) (min c₃ c₄), lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄), ?_⟩
  intro S Q hSL hSame hϱ hM h10 n hn α₀ α₁ hα₀ hα₁ hsm k C₁₇ g hC hCε hfac
  -- each part at its own threshold `c_i ⩾ min(c₁, c₂, c₃, c₄) ⩾ M(α'₀ + α'₁)`
  have h₁ : min (min c₁ c₂) (min c₃ c₄) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : min (min c₁ c₂) (min c₃ c₄) ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : min (min c₁ c₂) (min c₃ c₄) ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : min (min c₁ c₂) (min c₃ c₄) ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hs₁ := hsm.trans h₁
  have hs₂ := hsm.trans h₂
  have hs₃ := hsm.trans h₃
  have hs₄ := hsm.trans h₄
  obtain ⟨hi1, hi2, hi3⟩ := hI c₁ hc₁ le_rfl S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hs₁ g C₁₇ hC hCε hfac
  exact ⟨hi1, hi2, hi3,
    fun q U A' v U' A'' hv hq hq' x hx =>
      hII c₂ hc₂ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀ hα₁ hs₂ g q U A' v U' A'' hv hq hq' x hx,
    fun q U A' g' hq hfix hgauge μ x hx =>
      hIII c₃ hc₃ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀ hα₁ hs₃ g q U A' g' hq hfix hgauge μ x hx,
    fun hRMS W hcolW Uf hReg hCrit X hX0 hXΩ α hα hαc hαLc hαBc hadm haV1 hPl hBox hJ q U A' hq hqU hUU μ x hx =>
      hIV c₄ hc₄ le_rfl S Q hSL hSame hϱ hM h10 hRMS n hn k hα₀ hα₁ hs₄ hcolW Uf hReg hCrit X hX0 hXΩ α hα
        (hαc.trans h₄) (hαLc.trans h₄) (hαBc.trans h₄) hadm haV1 hPl hBox hJ g q U A' hq hqU hUU μ x hx⟩

end RetainedSmallField
end CoreLean

end
