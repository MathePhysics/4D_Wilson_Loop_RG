module

public import CoreLean.BoxFunction4

@[expose] public section

/-! # `lem:box-function` for a term

BALABAN_CORE.tex (`959793639893`), `lem:box-function`, for `𝖥 = 𝐄(X, ·, z)` a term of a family of regular terms at the
scale `j` with the constants `(α₀, α₁, E₀, κ)`, `X ∈ 𝐃_j` at the depth `½Ma_n` in the union `Z` of cubes: `𝖥̃ = 𝐄̃_X`
(`nearTerm`), `F^Z = boxF` (`BoxFunction1`).

(i) `𝖥̃` is holomorphic on the polydisc of the radius `2r`, `r = c₂₀min{α₀, α₁}`, and, if `C₂₀e^{−½δ₆M} ⩽ min{α₀, α₁}`,
on the larger set of (i) (`prop:near-derivatives`(ii), (iv)); `F^Z(C) = 𝖥̃(B_v)` for every gauge `v` in which `C` is
small, `C^g` is small in the gauge `vg^{−1}`, and `F^Z(C^g) = F^Z(C)` (`boxF_eq`, `smallInGauge_gauge`, `boxF_gauge`,
with the invariance `invReal_term` under the relations of the data on the retained bonds). (ii) `F^Z(U|_Z) = 𝐄(X, (U, J(U))|_X, z)` at a critical `U`
(`box_term_critical`). (iii) The bounds `eq:box-derivatives` with `S_𝖥 = E₀e^{−κd_j(X)}`, `δ₆ = δ/2`
(`prop:near-derivatives`(ii), (iv)).

The radius `r_Z` of the smallness is any number with `r_Z ⩽ r_B` and `r_Z ⩽ c'min{α₀, α₁}`, with numbers `r_B` and `c'`
which depend on `L`, `G`, and `β_d` only (see `box_term_critical`).
* `box_function_term`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:box-function` for a term** (see the module documentation). -/
theorem box_function_term (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₂₀ C₂₀ c' rB : ℝ, 0 < a ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧ 0 < c' ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      -- (i): holomorphy
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nearTerm c T.E X z) B ∧
        ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
      -- (i): the gauge
      (∀ rZ, rZ ≤ rB → rZ ≤ c' * min α₀ α₁ → ∀ (C : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → Matˣ)
        (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat) (hs : SmallInGauge Q Z j (hjn.trans hnk) rZ C v B),
          boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) C = nearTerm c T.E X z (liftLie hG B hs.2.1) ∧
          ∀ g : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, g x ∈ G.carrier) →
            SmallInGauge Q Z j (hjn.trans hnk) rZ (C.gauge g) (fun x => v x * (g x)⁻¹) B ∧
            boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) (C.gauge g) =
              boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) C) ∧
      -- (ii)
      (∀ (S' : SeqDom) (hL : S'.L = (zoneT S Q Z j (hjn.trans hnk)).L)
        (hk : S'.k = (zoneT S Q Z j (hjn.trans hnk)).k) (hm : S'.mT = (zoneT S Q Z j (hjn.trans hnk)).mT)
        (W₁ : Set (Site (SequenceAverages.N0 S'))) (U : Config N (SequenceAverages.N0 S')),
        SupportCollar S' W₁ → 2 * S'.L ≤ S'.R * S'.L ^ S'.mM →
        SupportedCriticalField S' hG W₁ (restrictSupport S' W₁ U) → RetainedBaseFieldBounds hG W₁ U Q.P.aV0 →
        (∀ i x, x ∈ bondsOf W₁ i → U i x ∈ G.carrier) →
        (∀ x : Site (SequenceAverages.N0 S'), (zoneT S Q Z j (hjn.trans hnk)).ef
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ x) ∈ Z →
            S'.ef x ∈ S'.Ω j) →
        (∀ x : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))), (zoneT S Q Z j (hjn.trans hnk)).ef x ∈ Z →
          ((retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm).symm ▸ x :
            Site (SequenceAverages.N0 S')) ∈ W₁) →
      ∀ (rZ : ℝ) (v : Site (SequenceAverages.N0 S) → Matˣ) (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat),
        rZ ≤ rB → rZ ≤ c' * min α₀ α₁ →
        SmallInGauge Q Z j (hjn.trans hnk) rZ
          (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) v B →
        boxF Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z)
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U) =
          T.E X (restrictPair S X
            (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U)
            (current (aC S) hG
              (retained_comparison_lattice_size S' (zoneT S Q Z j (hjn.trans hnk)) hL hk hm ▸ U))) z) ∧
      -- (iii)
      (∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (w : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (nearTerm c T.E X z) B w‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
            (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (w i₀)) * ∏ i, ‖w i‖) ∧
      -- (i) and (iii) under the condition on `M`
      (C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
        (∀ B, ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ <
            2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
          AnalyticAt ℂ (nearTerm c T.E X z) B ∧ ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
        ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
          ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
            c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
          ∀ (w : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
            ‖iteratedFDeriv ℂ m (nearTerm c T.E X z) B w‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
              (E₀ * Real.exp (-κ * linearSize S j X)) *
              Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (w i₀)) * ∏ i, ‖w i‖) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, -, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aT, cT, rB, haT, hcT, hrB, hBTC⟩ := box_term_critical G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min (min a₆ aT) aI, c₂₀, C₂₀, min cT cI, min rB rI, lt_min (lt_min ha₆ haT) haI, hc₂₀, hC₂₀,
    lt_min hcT hcI, lt_min hrB hrI, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀T : α₀ ≤ aT := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁T : α₁ ≤ aT := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  obtain ⟨-, -, hterms⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c
  obtain ⟨-, -, hAn, hDer, -, -, -, hIV⟩ := hterms hXl hfar hα₀ hα₁ hα₀6 hα₁6 T z hz
  have hinv' := hIT S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
    (hα₁a.trans (min_le_right _ _)) T z hz
  refine ⟨hAn, fun rZ hrB' hrZ C v B hs => ?_,
    fun S' hL hk hm W₁ U hW₁ hRM₁ hCrit hBounds hLinks hZΩ hSub rZ v B hrB' hrZ hs =>
    hBTC S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ c hXl hfar hα₀ hα₁ hα₀T hα₁T T z hz S' hL hk hm W₁ U hW₁ hRM₁ hCrit
      hBounds hLinks hZΩ hSub rZ v B (hrB'.trans (min_le_left _ _))
      (hrZ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmn0.le)) hs, hDer, hIV⟩
  have hinvZ : InvReal Q Z j (hjn.trans hnk) rZ (nearTerm c T.E X z) := hinv'.mono
    (le_min (hrB'.trans (min_le_right _ _)) (hrZ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmn0.le)))
  exact ⟨boxF_eq hinvZ hs, fun g hg => ⟨smallInGauge_gauge hs g hg, boxF_gauge hinvZ hs g hg⟩⟩

end RetainedSmallField
end CoreLean

end
