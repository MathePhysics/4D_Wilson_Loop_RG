module

public import CoreLean.BoxFunction4
public import CoreLean.BoxDivision1
public import CoreLean.NestedBoxes6
public import CoreLean.NestedBoxes8

@[expose] public section

/-! # `lem:nested-boxes`(ii): the identity at real data

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(ii): "Let `B ∈ 𝒫` be real. The data `e^{iB}` is regular
with the constant `a^v_1`, and `W` is the minimal configuration of `𝖲'_j` on `Z'` for it, a critical configuration in
`𝔘_{Z'}(a^v_0)` …; and `Z ⊂ Ω_j(Z')`. Its restriction to `Z` is small on `Z` in the trivial gauge, with the function
`𝓡(B)`. By Lemma `lem:box-function`(ii) for the sequence `𝖲'_j` with the support `Z'`, `𝖥̃^Z(𝓡(B)) = F^Z(W|_Z)` is the
value of `𝖥` at `(W, J(W))|_X` … The configuration `e^{ia₀𝓗(B)}` is the transform of `W` by `w_B^{−1}`, with values in
`G`, so that this is the value at the pair of `W^{Z'}_j(B)` on `X`, which is `𝖥̃^{Z'}(B)`."

For a term: the configuration `W` of the chart of `Z'` at real data is minimal and critical on the support `Z'`
(`zone_chart_orbit_facts`), hence in `𝔘_{Z'}(a^v_0)` (`baseBounds_of_restrict`); `Z ⊂ Ω_j(Z')` (`top_of_deep`); `W` is
small on `Z` in the trivial gauge with the function `𝓡(B)` (`nestR_real`, `nestR_bound`, and `exp ∘ log = id`), so that
`box_term_critical` (on the support `Z'` of the sequence `zoneT Z'`) and `boxF_eq` give `𝖥̃^Z(𝓡(B)) = 𝐄(X, (W, J(W))|_X, z)`;
and `W = (e^{ia₀𝓗(B)})^{u(B)}` with `u(B)` in `G`, whose pair on `X` lies in the domain of the term
(`field_term_facts`), so that the term is that of `e^{ia₀𝓗(B)}` (`term_gauge_of_bonds`), `𝖥̃^{Z'}(B)`. The bound of
`a_j‖𝓗(B)‖` near `Z` is `C_𝓗σ(B) + ε` (`tau_of_sigma`), with `ε > 0` chosen so that `‖𝓡(B)‖ < r_Z`.
As in the core, the two boxes have their own scales `j ⩽ m ⩽ n`: the set `X` of the term lies at the depth `½Ma_m` in
`Z`, and `Z` at the depth `½Ma_n + 2a_j` in `Z'`, the scale of `σ`.
* `zoneW_small`, `nested_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`W` is small on `Z` in the trivial gauge with the function `𝓡(B)`**, given that `𝓡(B)` is `𝔤`-valued, of the norm
below `r_Z`, and that the data of `W` are within `1` of `id` at the retained bonds. -/
lemma zoneW_small {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    (hj : j ≤ S.k) (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) {rZ : ℝ}
    (hre : ∀ cb, nestR c' Z B cb ∈ G.lie) (hnorm : ‖nestR c' Z B‖ < rZ)
    (hM : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ < 1) :
    SmallInGauge Q Z j hj rZ (zoneW (S := S) c' B) (fun _ => 1) (nestR c' Z B) := by
  classical
  refine ⟨fun _ => G.carrier.one_mem, hre, hnorm, fun cb hcb => ?_⟩
  have e1 : Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj))
      (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) (fun _ => 1) =
      (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) := by
    funext μ x; simp [Config.gauge]
  show layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj))
      (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) (fun _ => 1)) cb = _
  rw [e1]
  have hspec := principalLog_domain_of_norm_lt_one (hM cb hcb)
  have hR : nestR c' Z B cb = (-Complex.I) • principalLog ((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
      Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) := by
    unfold nestR; rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)]
  rw [hR, smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  exact (RetainedGauge.expU_principalLog_eq _ hspec).symm

/-- The restriction to a larger set of bonds has the larger norm. -/
lemma norm_restrictBonds_mono {T : SeqDom} {V : Type*} [NormedAddCommGroup V] {Nb Nb' : Set (LBond T)}
    (u : LBond T → V) (h : Nb ⊆ Nb') : ‖restrictBonds Nb u‖ ≤ ‖restrictBonds Nb' u‖ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
  by_cases hc : c ∈ Nb
  · have := norm_le_pi_norm (restrictBonds Nb' u) c
    unfold restrictBonds at this ⊢
    simp only [hc, h hc, ↓reduceIte] at this ⊢
    exact this
  · unfold restrictBonds
    simp only [hc, ↓reduceIte, norm_zero]
    exact norm_nonneg _

/-- `nearBonds` is monotone in the set. -/
lemma nearBonds_mono (T : SeqDom) {X Y : Set (Tor (ellT T.L T.mT))} (h : X ⊆ Y) (d : ℝ) :
    nearBonds T X d ⊆ nearBonds T Y d := fun _ ⟨x, hx, hd⟩ => ⟨x, h hx, hd⟩

open Classical in
/-- **`𝖥̃^{Z'}(B) = 𝖥̃^Z(𝓡(B))` at real `B`** (see the module documentation). -/
theorem nested_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a cσ Knb rB r₁ cq : ℝ, 0 < a ∧ 0 < cσ ∧ 0 ≤ Knb ∧ 0 < rB ∧ 0 < r₁ ∧ 0 < cq ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (_ : j ≤ m) (_ : m ≤ n)
      {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (c' : ZoneChart S Q Z' j (hjn.trans hnk))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
    ∀ rZ : ℝ, rZ ≤ rB → rZ ≤ cq * min α₀ α₁ →
    ∀ B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
      ‖B‖ < r₁ → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ≤ cq * min α₀ α₁ →
      nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ≤ cσ → Knb * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < rZ →
      nearTerm c' T.E X z B = nearTerm c T.E X z (projL hG (nestR c' Z (dataL hG _ B))) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, -, -, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆f, c₁₅f, ha₆f, hc₁₅f, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aT, cT, rBT, haT, hcT, hrBT, hBTC⟩ := box_term_critical G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cN, Cn, rgN, hcN, hCn, hrgN, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cRe, rgR, hcRe, hrgR, hNR⟩ := nestR_real G hG hGc R₀ P₀ hP₀
  obtain ⟨r₃F, hr₃F, hF⟩ := zone_chart_orbit_facts G hG hGc R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set CH := nearCH0 R₀.L P₀ with hCHdef
  have hCH : 0 ≤ |CH| := abs_nonneg _
  set c₀ := min (min cN cRe) (1 / (Cn + 1)) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (lt_min hcN hcRe) (by positivity)
  refine ⟨min (min a₆ a₆f) (min aT aI), c₀ / (2 * (|CH| + 1)), Cn * (|CH| + 1), min rBT rI,
    min (min rgN rgR) (min r₃F (P₀.C_d * (P₀.aV1' / P₀.C_d'))), min (c₁₅f / (|CH| + 1)) (min cT cI),
    lt_min (lt_min ha₆ ha₆f) (lt_min haT haI), by positivity, by positivity, lt_min hrBT hrI,
    lt_min (lt_min hrgN hrgR) (lt_min hr₃F (by positivity)), lt_min (by positivity) (lt_min hcT hcI), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn m hjm hmn Z Z' hZ hZ' hfarZ c c' X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz rZ hrB hrc B hBl hB1 hBq hσc hσr
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hBC : ‖B‖ < Q.P.C_d * cubeEps S Q := by
    rw [hCdQ]; exact hB1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
  have hBlC : ∀ cb, dataL hG _ B cb ∈ G.lieC := fun cb => (B cb).2
  have hBlR : ∀ cb, dataL hG _ B cb ∈ G.lie := hBl
  -- the depth of `Z` in `Z'`
  have hZZ : Z ⊆ Z' := fun z hz' => by
    by_contra hzn
    have h1 := hfarZ z hz' z hzn
    rw [dist_self] at h1
    have := gridSide_pos S S.mM n
    have := Lattices.sp_pos (k := S.k) S.Lpos j
    linarith
  have hfarZ' : ∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z hz' w hw => by
    have := hfarZ z hz' w hw; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith
  have hZtop := top_of_deep S Q hM hnk hj1 hjn hfarZ'
  -- `τ = C_𝓗σ(B) + ε`
  set σ := nearSigma Q Z' hj Z n P₀.δ B with hσdef
  have hσ0 : 0 ≤ σ := by rw [hσdef]; unfold nearSigma; positivity
  have hgap : 0 < rZ - Cn * (|CH| + 1) * σ := by linarith only [hσr]
  set ε := min (c₀ / 2) (rZ - Cn * (|CH| + 1) * σ) / (2 * (Cn + 1)) with hεdef
  have hε : 0 < ε := by rw [hεdef]; exact div_pos (lt_min (by positivity) hgap) (by positivity)
  set τ := |CH| * σ + ε with hτdef
  have hτ : 0 < τ := by rw [hτdef]; positivity
  have hτc : τ ≤ c₀ := by
    have h1 : |CH| * σ ≤ c₀ / 2 := by
      have := mul_le_mul_of_nonneg_left hσc (by positivity : (0 : ℝ) ≤ |CH| + 1)
      have e : (|CH| + 1) * (c₀ / (2 * (|CH| + 1))) = c₀ / 2 := by field_simp
      nlinarith only [this, e, hσ0]
    have h2 : ε ≤ c₀ / 2 := by
      rw [hεdef, div_le_iff₀ (by positivity)]
      have := min_le_left (c₀ / 2) (rZ - Cn * (|CH| + 1) * σ)
      nlinarith only [this, hCn, hc₀0]
    linarith only [h1, h2]
  have hτr : Cn * τ < rZ := by
    have h1 : Cn * ε < rZ - Cn * (|CH| + 1) * σ := by
      rw [hεdef]
      have h3 := min_le_right (c₀ / 2) (rZ - Cn * (|CH| + 1) * σ)
      have h4 : Cn * (min (c₀ / 2) (rZ - Cn * (|CH| + 1) * σ) / (2 * (Cn + 1))) ≤
          min (c₀ / 2) (rZ - Cn * (|CH| + 1) * σ) / 2 := by
        rw [mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := lt_min (by positivity : (0 : ℝ) < c₀ / 2) hgap
        nlinarith only [this, hCn]
      have := lt_min (by positivity : (0 : ℝ) < c₀ / 2) hgap
      linarith only [h3, h4, this]
    have h2 : Cn * (|CH| * σ) ≤ Cn * (|CH| + 1) * σ := by
      have h5 : |CH| * σ ≤ (|CH| + 1) * σ := mul_le_mul_of_nonneg_right (by linarith only) hσ0
      have := mul_le_mul_of_nonneg_left h5 hCn
      linarith only [this]
    rw [hτdef, mul_add]
    linarith only [h1, h2]
  have hH : ∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) →
      sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖ ≤ τ := fun μ y hy => by
    have h1 := tau_of_sigma G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' hfarZ c' B hBC μ y hy
    have h5 : CH * σ ≤ |CH| * σ := mul_le_mul_of_nonneg_right (le_abs_self CH) hσ0
    rw [hτdef]; linarith only [h1, hε, h5]
  -- the configuration `W` of the chart of `Z'` at the real data
  have hBr₃ : ‖dataL hG _ B‖ ≤ r₃F := by
    rw [hBd]; exact hB1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨αc, hcG, -, -, hmc, hcc, -⟩ := hF S Q hSL hSame hϱ hM hj1 hj hZ' c' (dataL hG _ B) hBlR hBr₃
    (by rw [hBd]; exact hBC)
  have hrgN' : ‖dataL hG _ B‖ ≤ rgN := by rw [hBd]; exact hB1.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrgR' : ‖dataL hG _ B‖ ≤ rgR := by rw [hBd]; exact hB1.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hNBb := hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) (by rw [hBd]; exact hBC) hrgN' hBlC
    τ hτ (hτc.trans ((min_le_left _ _).trans (min_le_left _ _))) hH
  have hRre := hNR S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) (by rw [hBd]; exact hBC) hrgR' hBlR
    τ hτ (hτc.trans ((min_le_left _ _).trans (min_le_right _ _))) hH
  have hRn : ‖nestR c' Z (dataL hG _ B)‖ < rZ := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => (hNBb cb).2) hτr
  have hRM1 : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' (dataL hG _ B) :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ < 1 := fun cb hcb => by
    have h1 := (hNBb cb).1 hcb
    have h2 : Cn / 2 * τ < 1 := by
      have h3 : τ ≤ 1 / (Cn + 1) := hτc.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith only [h3, hCn, hτ]
    linarith only [h1, h2]
  have hsmall := zoneW_small Q hj c' (dataL hG _ B) hRre hRn hRM1
  -- `lem:box-function`(ii) on the support `Z'` of the sequence of `Z'`
  obtain ⟨hcolZ', hRMZ', -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZ'
  have hregW : SupportedRegularField (zoneT S Q Z' j hj) hG ((zoneT S Q Z' j hj).ef ⁻¹' Z')
      (restrictSupport (zoneT S Q Z' j hj) ((zoneT S Q Z' j hj).ef ⁻¹' Z')
        (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj)))) Q.P.aV0 := hmc.2.1
  have hcritW : SupportedCriticalField (zoneT S Q Z' j hj) hG ((zoneT S Q Z' j hj).ef ⁻¹' Z')
      (restrictSupport (zoneT S Q Z' j hj) ((zoneT S Q Z' j hj).ef ⁻¹' Z')
        (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj)))) := hcc
  have hbd := baseBounds_of_restrict (zoneT S Q Z' j hj) ((zoneT S Q Z' j hj).ef ⁻¹' Z')
    (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) le_rfl hregW
  have hlinks : ∀ i x, x ∈ bondsOf ((zoneT S Q Z' j hj).ef ⁻¹' Z') i →
      (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) i x ∈ G.carrier :=
    fun i x hx => hregW.1 ⟨(i, x), hx⟩
  have hbox := hBTC S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZ c hXl hfarX hα₀ hα₁
    (hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _))) (hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _)))
    T z hz (zoneT S Q Z' j hj) rfl rfl rfl ((zoneT S Q Z' j hj).ef ⁻¹' Z')
    (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) hcolZ' hRMZ' hcritW hbd
    hlinks (fun x hx => hZtop hx) (fun x hx => hZZ hx) rZ (fun _ => 1) (nestR c' Z (dataL hG _ B))
    (hrB.trans (min_le_left _ _)) (hrc.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hmn0.le)) hsmall
  -- `F^Z(W|_Z) = 𝖥̃^Z(𝓡(B))`
  have hinvZ : InvReal Q Z j hj rZ (nearTerm c T.E X z) :=
    (hIT S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZ c hXl hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))) T z hz).mono
      (le_min (hrB.trans (min_le_right _ _))
        (hrc.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hmn0.le)))
  rw [boxF_eq hinvZ hsmall, liftLie_eq_projL] at hbox
  -- the term at `W` is the term at `e^{ia₀𝓗(B)}`
  have hXZ0 : X ⊆ Z := fun x hx => by
    by_contra hxn
    have h1 := hfarX x hx x hxn
    rw [dist_self] at h1
    have := gridSide_pos S S.mM m
    linarith
  have hfarX' : ∀ z ∈ X, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z' hz' w hw =>
    hfarZ' z' (hXZ0 hz') w hw
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀f : α₀ ≤ a₆f := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁f : α₁ ≤ a₆f := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmn6 : min α₀ α₁ ≤ a₆ := (min_le_left _ _).trans hα₀6
  -- the field of `𝓗(B)` on `X`: `‖𝓗(B)‖_X ⩽ C_𝓗σ_X(B) ⩽ |C_𝓗|σ(B) ⩽ c₁₅min{α₀, α₁}` (`prop:near-derivatives`(vi))
  obtain ⟨-, hvi, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' c'
  have hXZ : X ⊆ zPlus S Z j := fun x hx => by
    exact ⟨x, hXZ0 hx, by rw [dist_self]; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith⟩
  have hσX : ‖restrictBonds (nearBonds (zoneT S Q Z' j hj) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
      Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖B‖ ≤ σ := by
    rw [hσdef]; unfold nearSigma
    have := norm_restrictBonds_mono B (nearBonds_mono (zoneT S Q Z' j hj) hXZ (gridSide S (S.L ^ S.mM) n / 2))
    linarith only [this]
  have hxH : xNorm hG X j Q.βd (zoneHK c' B) ≤ c₁₅f * min α₀ α₁ := by
    have h1 := hvi hfarX' B hBC
    have h2 : CH * (‖restrictBonds (nearBonds (zoneT S Q Z' j hj) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖B‖) ≤ |CH| * σ := by
      have h0 : 0 ≤ ‖restrictBonds (nearBonds (zoneT S Q Z' j hj) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖B‖ := by positivity
      exact (mul_le_mul_of_nonneg_right (le_abs_self CH) h0).trans (mul_le_mul_of_nonneg_left hσX hCH)
    have h3 : |CH| * σ ≤ c₁₅f * min α₀ α₁ := by
      have h4 : σ ≤ c₁₅f / (|CH| + 1) * min α₀ α₁ :=
        hBq.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmn0.le)
      have h5 : |CH| * σ ≤ (|CH| + 1) * σ := mul_le_mul_of_nonneg_right (by linarith only) hσ0
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ |CH| + 1)
      have e : (|CH| + 1) * (c₁₅f / (|CH| + 1) * min α₀ α₁) = c₁₅f * min α₀ α₁ := by
        field_simp
      linarith only [h5, h6, e]
    linarith only [h1, h2, h3]
  have hp₁ : restrictPair S X (zoneE c' (dataL hG _ B)) (current (aC S) hG (zoneE c' (dataL hG _ B))) ∈
      T.dom.set X := by
    have hxB' : xNormF S X j Q.βd (liftForm hG (zoneHK c' B)) ≤ c₁₅f * min α₀ α₁ := hxH
    have h := (hFT S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀f hα₁f T X hXl z hz (zoneHK c' B)
      (fieldBounds_of_xNormF S hxB')).1
    rw [zoneE_eq c' hBC]
    exact h
  have hterm := term_gauge_of_bonds S T hXl hz (Wf := S.ef ⁻¹' Z') (zoneE c' (dataL hG _ B))
    (zoneW (S := S) c' (dataL hG _ B)) (zoneGauge c' (dataL hG _ B)) hcG hComplex (fun b _ => rfl)
    (interior_of_far S Q hM (hj1.trans hjn) hfarX') hp₁ (zoneE_pair_real c' X hBC hBl)
  unfold nearTerm
  rw [← hterm]
  exact hbox.symm


end RetainedSmallField
end CoreLean

end
