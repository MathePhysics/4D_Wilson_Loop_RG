module

public import CoreLean.BoxFunction6
public import CoreLean.BoxDivision2

@[expose] public section

/-! # `lem:box-division` for a term of the second kind

BALABAN_CORE.tex (`959793639893`), `lem:box-division`, for `τ = (j, z)`: "with the function `F_τ ≔ F^Z` of Lemma
`lem:box-function` for its term, multiplied by `−β_j` for a term of the second kind", and the end of its proof: "for a
term of the second kind `φ_j = 1` on its set."

The term of the second kind is `𝐄_τ(U) = −β_jA(φ_jh^{(j)}_z, U)`; since `φ_j = 1` where `h^{(j)}_z ≠ 0`, it is
`−β_jA(h^{(j)}_z, U)` (`actionW_mul_of_one`), the function of `lem:box-function` for the action. The endpoints are
identified as for a term (`box_division_term`), with `box_function_action`(ii) and the invariance `invReal_action`, and
the factor `−β_j` passes through the derivatives and the integrals.
* `actionW_mul_of_one`, `box_division_action`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`A(φh, U) = A(h, U)` if `φ = 1` where `h ≠ 0`.** -/
lemma actionW_mul_of_one {m : ℕ} [NeZero m] (φ h : Site m → ℝ) (hφ : ∀ x, h x ≠ 0 → φ x = 1) (U : Config N m) :
    actionW (fun x => φ x * h x) U = actionW h U := by
  unfold actionW
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases hx : h x = 0
  · simp [hx]
  · show (if μ < ν then ((φ x * h x : ℝ) : ℂ) * actionTerm U μ ν x else 0) = _
    rw [hφ x hx, one_mul]

open Classical in
/-- **`lem:box-division` for a term of the second kind** (see the module documentation). -/
theorem box_division_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c' rB : ℝ, 0 < a ∧ 0 < c' ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ), (∀ x, hBase S.L j z x ≠ 0 → φ x = 1) →
    ∀ (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j (hjn.trans hnk)).L)
      (hk : S'.k = (zoneT S Q Z j (hjn.trans hnk)).k) (hm : S'.mT = (zoneT S Q Z j (hjn.trans hnk)).mT),
      2 * S'.L ≤ S'.R * S'.L ^ S'.mM →
      (∀ x : Site (SequenceAverages.N0 S'), (zoneT S Q Z j (hjn.trans hnk)).ef
        (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ x) ∈ Z →
          S'.ef x ∈ S'.Ω j) →
    ∀ {W : Set (Site (SequenceAverages.N0 S'))}, SupportCollar S' W →
    ∀ (U₀ U₁ : Config N (SequenceAverages.N0 S')),
      RegularOn S' hG W U₀ Q.P.aV0 → CriticalField S' hG U₀ →
      RegularOn S' hG W U₁ Q.P.aV0 → CriticalField S' hG U₁ →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁ :
          Config N (SequenceAverages.N0 S)) =
        (expMul (aC S) H (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀)).gauge u →
    ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ), (∀ y, ∑ i, ζ i y = 1) →
    ∀ rZ : ℝ, rZ ≤ rB → rZ ≤ c' * min α₀ α₁ →
      SmallFamily Q Z j (hjn.trans hnk) rZ (fun x => expMul (aC S) (fldL S ζ H x)
        (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀)) →
      (-(β : ℂ)) * actionW (fun x => φ x * hBase S.L j z x)
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁) -
        (-(β : ℂ)) * actionW (fun x => φ x * hBase S.L j z x)
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀) =
        ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => (-(β : ℂ)) * boxF Q Z j (hjn.trans hnk) rZ
          (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀))) 0 ∧
      ∀ i, (∀ y : Site (SequenceAverages.N0 S), (zoneT S Q Z j (hjn.trans hnk)).ef y ∈ Z → ζ i y = 0) → ∀ t : ℝ,
        deriv (fun r : ℝ => (-(β : ℂ)) * boxF Q Z j (hjn.trans hnk) rZ
          (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀))) 0 = 0 := by
  classical
  obtain ⟨aF, c₁₅, c₂₀, C₂₀, rF, haF, -, hc₂₀, -, hrF, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hAI⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨aF, 2 * c₂₀, min rF (min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d'))), haF, by positivity,
    lt_min hrF (lt_min hr₃ (by positivity)), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c z hfarA α₀ α₁ hα₀ hα₁ hα₀a hα₁a β φ hφ
    S' hL hk hm hRMS hZΩ W hcolU U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hU₁ ι _ ζ hζ rZ hrB hrc hsmall
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hrF' : rZ ≤ rF := hrB.trans (min_le_left _ _)
  obtain ⟨hAn, hgauge, hcrit, -, -⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c z hfarA hα₀ hα₁ hα₀a hα₁a
  have hinv : InvReal Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) :=
    (hAI S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ c (hBase S.L j z) (corner_of_far S z hfarA)).mono
      (le_min (hrB.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by rw [hCdQ]; exact hrB.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hFt : ∀ B, ‖B‖ < rZ → AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B))) B :=
    fun B hB => (hAn B (hB.trans_le hrc)).1
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ
  obtain ⟨hdiv, hvan⟩ := box_division hinv hFt hcol hRM _ H ζ hζ hsmall
  -- the endpoints are small
  have hC0 : expMul (aC S) (fldL S ζ H ((0 : ℝ) • (1 : ι → ℝ)))
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀) =
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀) := by
    rw [zero_smul, map_zero]; exact expMul_zero' _ _
  have hC1 : expMul (aC S) (fldL S ζ H ((1 : ℝ) • (1 : ι → ℝ)))
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀) =
      expMul (aC S) H (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀) := by
    rw [fldL_diag S H ζ hζ, Complex.ofReal_one, one_smul]
  obtain ⟨v₀, B₀, -, hev₀⟩ := hsmall 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨v₁, B₁, -, hev₁⟩ := hsmall 1 ⟨zero_le_one, le_rfl⟩
  have hs₀ := hev₀.self_of_nhds
  have hs₁ := hev₁.self_of_nhds
  beta_reduce at hs₀ hs₁
  rw [hC0] at hs₀
  rw [hC1] at hs₁
  -- the identification by `lem:box-function`(ii) on the support `W` of the old sequence
  have hE : ∀ (U : Config N (SequenceAverages.N0 S')), RegularOn S' hG W U Q.P.aV0 → CriticalField S' hG U →
      ∀ (v : Site (SequenceAverages.N0 S) → Matˣ) (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat),
      SmallInGauge Q Z j (hjn.trans hnk) rZ
        (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) v B →
      boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) =
        actionW (fun x => φ x * hBase S.L j z x)
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) :=
    fun U hreg hcr v B hs => by
      refine Eq.trans ?_ (actionW_mul_of_one φ _ hφ _).symm
      exact hcrit S' hL hk hm W U hcolU hRMS
        ((retained_support_critical_iff S' hG W hcolU hRMS U).1 hcr) hreg.2
        (fun i x _ => hreg.1 i x) hZΩ
        (fun x hx => hcolU.mem hj1 (hZΩ _ (by
          have e : ∀ {a b : ℕ} (h : a = b) (y : Site b), h ▸ (h.symm ▸ y : Site a) = y := by
            intro a b h y; subst h; rfl
          rw [e]; exact hx))) rZ v B hrF' hs
  -- `U_n = C(1)^u`
  have hs₁' := ((hgauge rZ hrF' _ v₁ _ hs₁).2 u hu)
  rw [← hU₁] at hs₁'
  have h1 : boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁) =
      boxF Q Z j (hjn.trans hnk) rZ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
        (expMul (aC S) H (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀)) :=
    hs₁'.2
  rw [← hE U₁ hreg₁ hcrit₁ _ _ hs₁'.1, ← hE U₀ hreg₀ hcrit₀ v₀ (B₀ _) hs₀, h1, ← mul_sub, hdiv, Finset.mul_sum]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, fun i hi t => ?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [deriv_const_mul_field']
  · rw [deriv_const_mul_field']
    exact mul_eq_zero_of_right _ (hvan i hi t)

end RetainedSmallField
end CoreLean

end
