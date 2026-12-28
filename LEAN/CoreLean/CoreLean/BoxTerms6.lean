module

public import CoreLean.BoxFunction5
public import CoreLean.BoxTerms5

@[expose] public section

/-! # `lem:box-terms`(iii): the comparison of the terms of two nested boxes

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-terms`(iii): "By Lemma `lem:nested-boxes`, whose hypotheses are open
conditions on `B`, `𝖥̃^{□₀} = 𝖥̃^Z ∘ 𝓡` on a neighbourhood of `B`, where both sides are holomorphic, and
`D𝖥̃^{□₀}(B)[δB] = D𝖥̃^Z(𝓡(B))[D𝓡(B)[δB]]` … Let `E₁ ≔ B^Z − 𝓡(B)` and `E₂ ≔ δB^Z − D𝓡(B)[δB]`. … `E₁` and `E₂`
vanish at these bonds … We write
`𝖳^Z − D𝖥̃^{□₀}(B)[δB] = ∫₀¹ D²𝖥̃^Z(𝓡(B) + sE₁)[E₁, δB^Z] ds + D𝖥̃^Z(𝓡(B))[E₂]`. By Lemma `lem:box-function`(iii) with
`q = 2` and `q = 1`, the right side is at most …"

The statement is that of the proof for general nested boxes `Z ⊂ Z'` and for data `B`, `δB` of `Z'` and `B₁`, `δB₁` of `Z`
which agree on the retained bonds of the top layer of `Z` (`B₁(c) = B(c⁺)`, `δB₁(c) = δB(c⁺)`): `lem:box-terms`(iii) is
its case `Z' = □₀`, `B₁ = B^Z`, `B = B(𝐀)` (`BoxTerms7`). With `𝓡̂ = projL ∘ 𝓡`:
* `𝖥̃^{Z'} = 𝖥̃^Z ∘ 𝓡̂` on the open set of `nested_ii` at `r_Z = min{r_B, c_q𝗆}`, which contains `B` for `‖B‖_∞ ⩽ r₀` and
  `σ(B) ⩽ s₀𝗆`; so `𝖥̃^{Z'}` is holomorphic at `B` and `D𝖥̃^{Z'}(B)[δB] = D𝖥̃^Z(𝓡̂(B))[D𝓡̂(B)[δB]]` (`nestR_deriv`);
* `E₁ = B₁ − 𝓡̂(B)` and `E₂ = δB₁ − D𝓡̂(B)[δB]` vanish at the retained bonds of the top layer (`nestR_deriv`), so that
  `e^{−(δ/2)supportDist}` is at most `e^{−(δ/2)Ma_m/(8a_j)}` for both (`box_supportDist_far`);
* the first part, `D𝖥̃^Z(B₁)[δB₁] − D𝖥̃^Z(𝓡̂(B))[δB₁]`, is bounded by the mean value theorem on the unit disc for
  `t ↦ D𝖥̃^Z(𝓡̂(B) + tE₁)[δB₁]`, whose derivative is `D²𝖥̃^Z(·)[E₁, δB₁]`, with `eq:box-derivatives` for `q = 2` on the
  polydisc `‖·‖_∞ ⩽ c₂₀𝗆` (`‖𝓡̂(B)‖_∞ ⩽ ¼c₂₀𝗆`, `‖B₁‖_∞ ⩽ ½c₂₀𝗆`); the second, `D𝖥̃^Z(𝓡̂(B))[E₂]`, by `q = 1`.
* `box_compare`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The comparison of the terms of two nested boxes** (see the module documentation). -/
theorem box_compare (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₂₀ C₂₀ CM r₀ s₀ C₁ : ℝ, 0 < a ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧ 0 < CM ∧ 0 < r₀ ∧ 0 < s₀ ∧ 0 ≤ C₁ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (_ : j ≤ m) (_ : m ≤ n)
      {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) → (hZZ : Z ⊆ Z') →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (c' : ZoneChart S Q Z' j (hjn.trans hnk))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (B δB : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG)
      (B₁ δB₁ : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG),
      ‖B‖ ≤ r₀ → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ≤ s₀ * min α₀ α₁ →
      ‖B₁‖ ≤ c₂₀ * min α₀ α₁ / 2 →
      (∀ (cb : LBond (zoneT S Q Z j (hjn.trans hnk))) (hsc : cb.scale = j),
        cb ∈ retainedLayerBonds (zoneT S Q Z j (hjn.trans hnk))
          ((zoneT S Q Z j (hjn.trans hnk)).ef '' ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)) →
        B₁ cb = B (topBond Q hZZ (hjn.trans hnk) cb hsc) ∧ δB₁ cb = δB (topBond Q hZZ (hjn.trans hnk) cb hsc)) →
      AnalyticAt ℂ (nearTerm c' T.E X z) B ∧
      ‖fderiv ℂ (nearTerm c T.E X z) B₁ δB₁ - fderiv ℂ (nearTerm c' T.E X z) B δB‖ ≤
        (C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
            ((‖B₁‖ + C₁ * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B) * ‖δB₁‖) +
          C₂₀ / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) *
            (‖δB₁‖ + C₁ * (nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ δB +
              nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B * ‖δB‖)) := by
  classical
  obtain ⟨aII, cq, rB, rD, cD, s₁, s₂, s₃, CM, haII, hcq, hrB, hrD, hcD, hs₁, hs₂, hs₃, hCM, hNII⟩ :=
    nested_ii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aBF, c₂₀, C₂₀, cBF, rBF, haBF, hc₂₀, hC₂₀, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cR, rR, CR, Cr, hcR, hrR, hCR, hCr, hND⟩ := nestR_deriv G hG hGc hconn R₀ P₀ hP₀
  set a := min aII aBF with hadef
  have ha : 0 < a := lt_min haII haBF
  set s₀ := min (min (cR / a) (min cD s₃ / 2)) (min (min (s₁ / (2 * a)) (s₂ * rB / (2 * a)))
    (min (s₂ * cq / 2) (c₂₀ / (4 * (CR + 1))))) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨a, c₂₀, C₂₀, CM, min rR (rD / 2), s₀, max CR Cr, ha, hc₂₀, hC₂₀, hCM, lt_min hrR (by positivity), hs₀,
    le_max_of_le_left hCR, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn m hjm hmn Z Z' hZ hZ' hfarZ hZZ c c' X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁
    hα₀a hα₁a T z hz hMc B δB B₁ δB₁ hBr hσB hB₁ htop
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hma : min α₀ α₁ ≤ a := (min_le_left _ _).trans hα₀a
  set σ := nearSigma Q Z' hj Z n P₀.δ with hσdef
  have hσ0 : ∀ B', 0 ≤ σ B' := fun B' => by rw [hσdef]; unfold nearSigma; positivity
  have hσa : σ B ≤ s₀ * a := hσB.trans (mul_le_mul_of_nonneg_left hma hs₀.le)
  -- `𝓡̂` near `B`
  obtain ⟨hev, hDR, hRtop⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ hZ' hfarZ hZZ c' B δB
    (hBr.trans (min_le_left _ _)) (hσa.trans (by
      have h1 : s₀ ≤ cR / a := (min_le_left _ _).trans (min_le_left _ _)
      have := mul_le_mul_of_nonneg_right h1 ha.le
      rwa [div_mul_cancel₀ _ ha.ne'] at this))
  set R : (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) → (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) :=
    fun B' => projL hG (nestR c' Z (dataL hG _ B')) with hRdef
  obtain ⟨hRanB, hRnB⟩ := hev.self_of_nhds
  have hRB : ‖R B‖ ≤ c₂₀ * min α₀ α₁ / 4 := by
    have h1 : s₀ ≤ c₂₀ / (4 * (CR + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : σ B ≤ c₂₀ / (4 * (CR + 1)) * min α₀ α₁ := hσB.trans (mul_le_mul_of_nonneg_right h1 hmn0.le)
    have h3 : CR * σ B ≤ CR * (c₂₀ / (4 * (CR + 1)) * min α₀ α₁) := mul_le_mul_of_nonneg_left h2 hCR
    have h4 : CR * (c₂₀ / (4 * (CR + 1)) * min α₀ α₁) ≤ c₂₀ * min α₀ α₁ / 4 := by
      rw [show CR * (c₂₀ / (4 * (CR + 1)) * min α₀ α₁) = (CR / (CR + 1)) * (c₂₀ * min α₀ α₁ / 4) by
        field_simp]
      have : CR / (CR + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only
      have h5 : 0 ≤ c₂₀ * min α₀ α₁ / 4 := by positivity
      nlinarith only [this, h5]
    exact hRnB.trans (h3.trans h4)
  -- the box function of `Z`
  obtain ⟨hhol, -, -, hiii, -⟩ := hBF S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZ c hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  set F := nearTerm c T.E X z with hFdef
  set SF := E₀ * Real.exp (-κ * linearSize S j X) with hSFdef
  have hSF : 0 ≤ SF := (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
  have hFan : ∀ p : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, ‖p‖ ≤ c₂₀ * min α₀ α₁ → AnalyticAt ℂ F p :=
    fun p hp => (hhol p (by have := mul_pos hc₂₀ hmn0; linarith only [hp, this])).1
  -- `𝖥̃^{Z'} = 𝖥̃^Z ∘ 𝓡̂` near `B`
  set rZ := min rB (cq * min α₀ α₁) with hrZdef
  have hrZ : 0 < rZ := lt_min hrB (by positivity)
  set V : Set (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) :=
    {B' | ‖B'‖ < rD} ∩ {B' | σ B' < cD * min α₀ α₁} ∩ {B' | σ B' < s₁} ∩ {B' | σ B' < s₂ * rZ} ∩
      {B' | σ B' < s₃ * min α₀ α₁} with hVdef
  have hσc := nearSigma_continuous Q Z' hj Z n P₀.δ
  have hVo : IsOpen V :=
    ((((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hσc continuous_const)).inter
      (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)
  have hBV : B ∈ V := by
    have hs0a : s₀ * a ≤ s₁ / 2 := by
      have h1 : s₀ ≤ s₁ / (2 * a) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_right h1 ha.le
      rwa [show s₁ / (2 * a) * a = s₁ / 2 by field_simp] at this
    have hs0b : s₀ * a ≤ s₂ * rB / 2 := by
      have h1 : s₀ ≤ s₂ * rB / (2 * a) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have := mul_le_mul_of_nonneg_right h1 ha.le
      rwa [show s₂ * rB / (2 * a) * a = s₂ * rB / 2 by field_simp] at this
    have hs0c : s₀ ≤ s₂ * cq / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hs0d : s₀ ≤ min cD s₃ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hcD' : min cD s₃ ≤ cD := min_le_left _ _
    have hs₃' : min cD s₃ ≤ s₃ := min_le_right _ _
    have hmcD := mul_pos (lt_min hcD hs₃) hmn0
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show ‖B‖ < rD
      have := hBr.trans (min_le_right _ _); linarith only [this, hrD]
    · show σ B < cD * min α₀ α₁
      have h1 : s₀ * min α₀ α₁ ≤ min cD s₃ / 2 * min α₀ α₁ := mul_le_mul_of_nonneg_right hs0d hmn0.le
      nlinarith only [hσB, h1, hcD', hmcD, hmn0]
    · show σ B < s₁
      linarith only [hσa, hs0a, hs₁]
    · show σ B < s₂ * rZ
      rw [hrZdef, mul_min_of_nonneg _ _ hs₂.le]
      refine lt_min (by nlinarith only [hσa, hs0b, hs₂, hrB]) ?_
      have h1 : s₀ * min α₀ α₁ ≤ s₂ * cq / 2 * min α₀ α₁ := mul_le_mul_of_nonneg_right hs0c hmn0.le
      have h2 : 0 < s₂ * cq * min α₀ α₁ := by positivity
      nlinarith only [hσB, h1, h2]
    · show σ B < s₃ * min α₀ α₁
      have h1 : s₀ * min α₀ α₁ ≤ min cD s₃ / 2 * min α₀ α₁ := mul_le_mul_of_nonneg_right hs0d hmn0.le
      nlinarith only [hσB, h1, hs₃', hmcD, hmn0]
  have heq : nearTerm c' T.E X z =ᶠ[nhds B] fun B' => F (R B') :=
    Filter.eventually_of_mem (hVo.mem_nhds hBV) fun B' hB' => by
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hB'
      exact hNII S Q hSL hSame hϱ hM hβd hnk hj1 hjn hjm hmn hZ hZ' hfarZ c c' hXl hfarX hα₀ hα₁
        (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz hMc rZ hrZ (min_le_left _ _)
        (min_le_right _ _) B' h1 h2 h3 h4 h5
  have hFR : AnalyticAt ℂ F (R B) := hFan _ (hRB.trans (by have := mul_pos hc₂₀ hmn0; linarith only [this]))
  have hcomp : AnalyticAt ℂ (fun B' => F (R B')) B := hFR.comp_of_eq hRanB rfl
  have hanB : AnalyticAt ℂ (nearTerm c' T.E X z) B := hcomp.congr heq.symm
  refine ⟨hanB, ?_⟩
  -- the chain rule
  have hchain : fderiv ℂ (nearTerm c' T.E X z) B δB = fderiv ℂ F (R B) (fderiv ℂ R B δB) := by
    rw [heq.fderiv_eq]
    have := fderiv_comp (x := B) (g := F) (f := R) hFR.differentiableAt hRanB.differentiableAt
    rw [show (fun B' => F (R B')) = F ∘ R from rfl, this]
    rfl
  -- the two differences
  set E₁ := B₁ - R B with hE₁def
  set E₂ := δB₁ - fderiv ℂ R B δB with hE₂def
  have hE₁t : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      cb.scale = j → E₁ cb = 0 := fun cb hcb hsc => by
    show B₁ cb - R B cb = 0
    rw [(htop cb hsc hcb).1]
    exact sub_eq_zero.2 (hRtop cb hsc hcb).1.symm
  have hE₂t : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      cb.scale = j → E₂ cb = 0 := fun cb hcb hsc => by
    show δB₁ cb - fderiv ℂ R B δB cb = 0
    rw [(htop cb hsc hcb).2]
    exact sub_eq_zero.2 (hRtop cb hsc hcb).2.symm
  have hX : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X :=
    ⟨crd S 0 z, by rw [LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hz.1)]; exact hz.2⟩
  have hδ2 : 0 ≤ P₀.δ / 2 := by have := P₀.δ_pos; positivity
  set D := gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j) with hDdef
  set Cq := C₂₀ / min α₀ α₁ with hCqdef
  have hCq : 0 ≤ Cq := by positivity
  -- the bound of `D𝖥̃^Z(𝓡̂(B))[E₂]`
  have hII : ‖fderiv ℂ F (R B) E₂‖ ≤ Cq * SF * Real.exp (-(P₀.δ / 2) * D) * ‖E₂‖ := by
    have h1 := hiii 1 le_rfl (by norm_num) (R B) (hRB.trans (by have := mul_pos hc₂₀ hmn0; linarith only [this]))
      (fun _ => E₂) 0
    rw [iteratedFDeriv_one_apply, pow_one, Fin.prod_univ_one] at h1
    have h2 := box_supportDist_far Q hM hj1 hjm hj hfarX hX E₂ hE₂t hδ2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCq hSF)
    calc ‖fderiv ℂ F (R B) E₂‖ ≤ Cq * SF * Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j E₂) * ‖E₂‖ := h1
      _ = Cq * SF * (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j E₂) * ‖E₂‖) := by ring
      _ ≤ Cq * SF * (Real.exp (-(P₀.δ / 2) * D) * ‖E₂‖) := h3
      _ = _ := by ring
  -- the bound of `D𝖥̃^Z(B₁)[δB₁] − D𝖥̃^Z(𝓡̂(B))[δB₁]`
  have hE₁n : ‖E₁‖ ≤ ‖B₁‖ + ‖R B‖ := norm_sub_le _ _
  have hpt : ∀ t ∈ closedBall (0 : ℂ) 1, ‖R B + t • E₁‖ ≤ c₂₀ * min α₀ α₁ := fun t ht => by
    rw [mem_closedBall, dist_zero_right] at ht
    have h1 := norm_add_le (R B) (t • E₁)
    rw [norm_smul] at h1
    have h2 : ‖t‖ * ‖E₁‖ ≤ ‖E₁‖ := mul_le_of_le_one_left (norm_nonneg _) ht
    linarith only [h1, h2, hE₁n, hRB, hB₁]
  set φ : ℂ → ℂ := fun t => fderiv ℂ F (R B + t • E₁) δB₁ with hφdef
  have hφd : ∀ t ∈ closedBall (0 : ℂ) 1, HasDerivAt φ (fderiv ℂ (fderiv ℂ F) (R B + t • E₁) E₁ δB₁) t := fun t ht => by
    have han := hFan _ (hpt t ht)
    have h1 : HasFDerivAt (fderiv ℂ F) (fderiv ℂ (fderiv ℂ F) (R B + t • E₁)) (R B + t • E₁) :=
      han.fderiv.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun p => fderiv ℂ F p δB₁)
        ((ContinuousLinearMap.apply ℂ ℂ δB₁).comp (fderiv ℂ (fderiv ℂ F) (R B + t • E₁))) (R B + t • E₁) :=
      (ContinuousLinearMap.apply ℂ ℂ δB₁).hasFDerivAt.comp _ h1
    have h3 : HasDerivAt (fun t : ℂ => R B + t • E₁) E₁ t := by
      simpa using ((hasDerivAt_id t).smul_const E₁).const_add (R B)
    exact h2.comp_hasDerivAt t h3
  have hφb : ∀ t ∈ closedBall (0 : ℂ) 1, ‖deriv φ t‖ ≤ Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * D) * (‖E₁‖ * ‖δB₁‖) :=
    fun t ht => by
      rw [(hφd t ht).deriv]
      have h1 := hiii 2 (by norm_num) (by norm_num) (R B + t • E₁) (hpt t ht) ![E₁, δB₁] 0
      rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have h2 := box_supportDist_far Q hM hj1 hjm hj hfarX hX E₁ hE₁t hδ2
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hCq 2) hSF)
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg δB₁)
      calc ‖fderiv ℂ (fderiv ℂ F) (R B + t • E₁) E₁ δB₁‖
          ≤ Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j E₁) * (‖E₁‖ * ‖δB₁‖) := h1
        _ = Cq ^ 2 * SF * (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j E₁) * ‖E₁‖) * ‖δB₁‖ := by
            ring
        _ ≤ Cq ^ 2 * SF * (Real.exp (-(P₀.δ / 2) * D) * ‖E₁‖) * ‖δB₁‖ := h4
        _ = _ := by ring
  have hI := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ) (fun t ht => (hφd t ht).differentiableAt) hφb
    (convex_closedBall 0 1) (mem_closedBall_self zero_le_one) (by rw [mem_closedBall, dist_zero_right, norm_one])
  rw [sub_zero, norm_one, mul_one] at hI
  have hφ1 : φ 1 = fderiv ℂ F B₁ δB₁ := by
    show fderiv ℂ F (R B + (1 : ℂ) • E₁) δB₁ = _
    rw [one_smul, hE₁def, add_sub_cancel]
  have hφ0 : φ 0 = fderiv ℂ F (R B) δB₁ := by
    show fderiv ℂ F (R B + (0 : ℂ) • E₁) δB₁ = _
    rw [zero_smul, add_zero]
  rw [hφ1, hφ0] at hI
  -- the assembly
  have hsplit : fderiv ℂ F B₁ δB₁ - fderiv ℂ (nearTerm c' T.E X z) B δB =
      (fderiv ℂ F B₁ δB₁ - fderiv ℂ F (R B) δB₁) + fderiv ℂ F (R B) E₂ := by
    rw [hchain, hE₂def, map_sub]; ring
  have hE₂n : ‖E₂‖ ≤ ‖δB₁‖ + max CR Cr * (σ δB + σ B * ‖δB‖) := by
    have h1 := norm_sub_le δB₁ (fderiv ℂ R B δB)
    have h2 : Cr * (σ δB + σ B * ‖δB‖) ≤ max CR Cr * (σ δB + σ B * ‖δB‖) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by have := hσ0 B; have := hσ0 δB; positivity)
    linarith only [h1, hDR, h2]
  have hE₁n' : ‖E₁‖ ≤ ‖B₁‖ + max CR Cr * σ B := by
    have h2 : CR * σ B ≤ max CR Cr * σ B := mul_le_mul_of_nonneg_right (le_max_left _ _) (hσ0 B)
    linarith only [hE₁n, hRnB, h2]
  have hK1 : 0 ≤ Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * D) := by positivity
  have hK2 : 0 ≤ Cq * SF * Real.exp (-(P₀.δ / 2) * D) := by positivity
  have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE₁n' (norm_nonneg δB₁)) hK1
  have hB' := mul_le_mul_of_nonneg_left hE₂n hK2
  rw [hsplit]
  calc ‖(fderiv ℂ F B₁ δB₁ - fderiv ℂ F (R B) δB₁) + fderiv ℂ F (R B) E₂‖
      ≤ ‖fderiv ℂ F B₁ δB₁ - fderiv ℂ F (R B) δB₁‖ + ‖fderiv ℂ F (R B) E₂‖ := norm_add_le _ _
    _ ≤ Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * D) * (‖E₁‖ * ‖δB₁‖) +
        Cq * SF * Real.exp (-(P₀.δ / 2) * D) * ‖E₂‖ := add_le_add hI hII
    _ ≤ _ := by
        have e1 : Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * D) * (‖E₁‖ * ‖δB₁‖) =
            Cq ^ 2 * SF * Real.exp (-(P₀.δ / 2) * D) * (‖E₁‖ * ‖δB₁‖) := rfl
        nlinarith only [hA, hB']

end RetainedSmallField
end CoreLean

end
