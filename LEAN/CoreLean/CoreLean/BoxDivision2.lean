module

public import CoreLean.NearDataY
public import CoreLean.BoxFunction5
public import CoreLean.BoxDivision1

@[expose] public section

/-! # `lem:box-division` for a term: the identification of the endpoints

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-division`: "The configurations `C(0, 0) = U_{n+1}` and `C(1, 0)`,
the transform of `U_n` by a gauge transformation with values in `G` (the proof of Lemma `lem:direct-division`), are
critical for the old sequence and lie in its set `𝔘(a^v_0)` …, and `Z ⊂ Ω_{j+1} ⊂ Ω_j` with `j ⩽ n`. By Lemma
`lem:box-function`(ii), and by its part (i) and the invariance of the terms and of the action for the gauge
transformation between `C(1, 0)` and `U_n`, the two values are `𝐄_τ(U_n)` and `𝐄_τ(U_{n+1})`."

The old sequence is a sequence `S'` on the lattice of the box's sequence, `U_{n+1}` and `U_n` are critical for it and
regular with the constant `a^v_0` (`RegularField`, `CriticalField`), and `U_n = (e^{ia₀H}U_{n+1})^u` with `u` in `G`.
`U_{n+1} = C(0)` and `C(1) = e^{ia₀H}U_{n+1}` are small by the hypothesis `SmallFamily` at the ends of the diagonal; so
is `U_n = C(1)^u` (`lem:box-function`(i)), with `F^Z(U_n) = F^Z(C(1))`; and `F^Z` is the term at `U_{n+1}` and at `U_n`
(`lem:box-function`(ii), on the support `W` of the old sequence). The identity is then `box_division`.

* `fldL_diag`, `box_division_term`. -/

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
/-- On the diagonal the field of the parameters is `tH`. -/
lemma fldL_diag (S : SeqDom) (H : Form1 N (SequenceAverages.N0 S)) {ι : Type*} [Fintype ι]
    (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ y, ∑ i, ζ i y = 1) (t : ℝ) :
    fldL S ζ H (t • (1 : ι → ℝ)) = (t : ℂ) • H := by
  funext μ y
  rw [fldL_apply]
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, hζ, mul_one]

open Classical in
/-- **`lem:box-division` for a term** (see the module documentation). -/
theorem box_division_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c' rB : ℝ, 0 < a ∧ 0 < c' ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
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
      T.E X (restrictPair S X (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁)
          (current (aC S) hG (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁))) z -
        T.E X (restrictPair S X (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀)
          (current (aC S) hG (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀))) z =
        ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀))) 0 ∧
      ∀ i, (∀ y : Site (SequenceAverages.N0 S), (zoneT S Q Z j (hjn.trans hnk)).ef y ∈ Z → ζ i y = 0) → ∀ t : ℝ,
        deriv (fun r : ℝ => boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
          (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀))) 0 = 0 := by
  classical
  obtain ⟨aF, c₂₀, C₂₀, cF, rF, haF, hc₂₀, -, hcF, hrF, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min aF aI, min (min cF cI) (2 * c₂₀), min rF rI, lt_min haF haI, lt_min (lt_min hcF hcI) (by positivity),
    lt_min hrF hrI, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
    S' hL hk hm hRMS hZΩ W hcolU U₀ U₁ hreg₀ hcrit₀ hreg₁ hcrit₁ H u hu hU₁ ι _ ζ hζ rZ hrB hrc hsmall
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hrcF : rZ ≤ cF * min α₀ α₁ :=
    hrc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hmn0.le)
  have hrcI : rZ ≤ cI * min α₀ α₁ :=
    hrc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hmn0.le)
  have hrc2 : rZ ≤ 2 * c₂₀ * min α₀ α₁ :=
    hrc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmn0.le)
  obtain ⟨hAn, hgauge, hcrit, -, -⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz
  have hinv : InvReal Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) :=
    (hIT S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) T z hz).mono (le_min (hrB.trans (min_le_right _ _)) hrcI)
  have hFt : ∀ B, ‖B‖ < rZ → AnalyticAt ℂ (nearTerm c T.E X z) B := fun B hB =>
    (hAn B (hB.trans_le hrc2)).1
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 (hjn.trans hnk) hZ
  have hdiv := box_division hinv hFt hcol hRM _ H ζ hζ hsmall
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
      boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) =
        T.E X (restrictPair S X (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U)
          (current (aC S) hG (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U))) z :=
    fun U hreg hcr v B hs => hcrit S' hL hk hm W U hcolU hRMS
      ((retained_support_critical_iff S' hG W hcolU hRMS U).1 hcr) hreg.2
      (fun i x _ => hreg.1 i x) hZΩ
        (fun x hx => hcolU.mem hj1 (hZΩ _ (by
          have e : ∀ {a b : ℕ} (h : a = b) (y : Site b), h ▸ (h.symm ▸ y : Site a) = y := by
            intro a b h y; subst h; rfl
          rw [e]; exact hx))) rZ v B (hrB.trans (min_le_left _ _)) hrcF hs
  -- `U_n = C(1)^u`
  have hs₁' := ((hgauge rZ (hrB.trans (min_le_left _ _)) hrcF _ v₁ _ hs₁).2 u hu)
  rw [← hU₁] at hs₁'
  have h1 : boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
      (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₁) =
      boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
        (expMul (aC S) H (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U₀)) := by
    exact hs₁'.2
  rw [← hE U₁ hreg₁ hcrit₁ _ _ hs₁'.1, ← hE U₀ hreg₀ hcrit₀ v₀ (B₀ _) hs₀, h1]
  exact hdiv

end RetainedSmallField
end CoreLean

end
