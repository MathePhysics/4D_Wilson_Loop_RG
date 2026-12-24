module

public import CoreLean.NestedBoxes10
public import CoreLean.BoxFunction6

@[expose] public section

/-! # `lem:nested-boxes`(ii) for the action terms: the identity at real data

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(ii) (quoted in `NestedBoxes9`), for the function
`𝖥 = A(h^{(j)}_z, ·)` of `lem:box-function`: `𝖥̃^Z(B) = A(h^{(j)}_z, W^Z_j(B))`, with the set `X' = actSet S j z` at the
depth `½Ma_m` in `Z`. The proof is that of `nested_real` up to `lem:box-function`(ii): `box_action_critical` gives
`𝖥̃^Z(𝓡(B)) = A(h^{(j)}_z, W)`, and `W = (e^{ia₀𝓗(B)})^{u(B)}` (`zoneW`) has the action of `e^{ia₀𝓗(B)}`, `𝖥̃^{Z'}(B)`,
since the action is invariant under every gauge transformation (`actionW_gauge`). No condition on `min{α₀, α₁}` enters.
* `nested_real_action`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`𝖥̃^{Z'}(B) = 𝖥̃^Z(𝓡(B))` at real `B` for the action** (see the module documentation). -/
theorem nested_real_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cσ Knb rB r₁ : ℝ, 0 < cσ ∧ 0 ≤ Knb ∧ 0 < rB ∧ 0 < r₁ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (_ : j ≤ m) (_ : m ≤ n)
      {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (c' : ZoneChart S Q Z' j (hjn.trans hnk))
      (z : Site (SequenceAverages.N0 S)), (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ rZ : ℝ, 0 < rZ → rZ ≤ rB →
    ∀ B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
      ‖B‖ < r₁ → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ≤ cσ →
      Knb * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < rZ →
      actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)) =
        actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (nestR c' Z (dataL hG _ B))))) := by
  classical
  obtain ⟨rBA, hrBA, hBAC⟩ := box_action_critical G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃A, hr₃A, hIA⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cN, Cn, rgN, hcN, hCn, hrgN, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  obtain ⟨cRe, rgR, hcRe, hrgR, hNR⟩ := nestR_real G hG hGc R₀ P₀ hP₀
  obtain ⟨r₃F, hr₃F, hF⟩ := zone_chart_orbit_facts G hG hGc R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set CH := nearCH0 R₀.L P₀ with hCHdef
  have hCH : 0 ≤ |CH| := abs_nonneg _
  set c₀ := min (min cN cRe) (1 / (Cn + 1)) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (lt_min hcN hcRe) (by positivity)
  refine ⟨c₀ / (2 * (|CH| + 1)), Cn * (|CH| + 1), min rBA (min r₃A (P₀.C_d * (P₀.aV1' / P₀.C_d'))),
    min (min rgN rgR) (min r₃F (P₀.C_d * (P₀.aV1' / P₀.C_d'))),
    by positivity, by positivity, lt_min hrBA (lt_min hr₃A (by positivity)),
    lt_min (lt_min hrgN hrgR) (lt_min hr₃F (by positivity)), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn m hjm hmn Z Z' hZ hZ' hfarZ c c' z hfarX rZ hrZ0 hrB B hBl hB1 hσc
    hσr
  have hj : j ≤ S.k := hjn.trans hnk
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
  have hcorner := corner_of_far S z hfarX
  have hbox := hBAC S Q hSL hSame hϱ hM hj1 hj hZ c (hBase S.L j z) hcorner
    (zoneT S Q Z' j hj) rfl rfl rfl ((zoneT S Q Z' j hj).ef ⁻¹' Z')
    (zoneW (S := S) c' (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q Z' j hj))) hcolZ' hRMZ' hcritW hbd
    hlinks (fun x hx => hZtop hx) (fun x hx => hZZ hx) rZ (fun _ => 1) (nestR c' Z (dataL hG _ B))
    (hrB.trans (min_le_left _ _)) hsmall
  have hinvZ : InvReal Q Z j hj rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) :=
    (hIA S Q hSL hSame hϱ hM hj1 hj hZ c (hBase S.L j z) hcorner).mono
      (le_min (hrB.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by rw [hCdQ]; exact hrB.trans ((min_le_right _ _).trans (min_le_right _ _))))
  rw [boxF_eq hinvZ hsmall, liftLie_eq_projL] at hbox
  rw [hbox]
  exact (actionW_gauge (n := SequenceAverages.N0 (zoneT S Q Z' j hj)) (hBase S.L j z)
    (zoneE (S := S) c' (dataL hG _ B)) (zoneGauge c' (dataL hG _ B))).symm

end RetainedSmallField
end CoreLean

end
