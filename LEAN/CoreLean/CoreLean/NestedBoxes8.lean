module

public import CoreLean.NearDerivatives
public import CoreLean.NearDataPoint
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:nested-boxes`(i): the bound of `𝓗(B)` near `Z` by `σ(B)`

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "By Proposition `prop:near-derivatives`(vi) for the
set `X' = Z^+`, `a_j‖𝓗(B)‖_{∞,Z^+} ⩽ C_𝓗σ(B)`", with `σ(B) ≔ ‖B‖_{∞,N_Z} + e^{−¼δ₂Ma_n/a_j}‖B‖_∞`, `N_Z` the bonds of the
layers of `𝐁_j(Z')` with an end at an `ℓ^∞`-distance of at most `½Ma_n` from `Z^+`.

Here `Z^+` is the set of the points within `2a_j` of `Z` (`zPlus`); a bond whose first end is within `a_j` of `Z` has
both ends in `Z^+` (`WalkFamilies.dist_ef_add_unit`), so that `a_j‖𝓗(B)(b)‖ ⩽ a_j‖𝓗(B)‖_{∞,Z^+} ⩽ xNorm`, and
`prop:near-derivatives`(vi) bounds `xNorm` on `Z^+`, at the depth `½Ma_n` in `Z'`, by `C_𝓗σ(B)` (`nearSigma`).
* `zPlus`, `nearSigma`, `tau_of_sigma`, `top_of_deep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Z^+`**: the points within `2a_j` of `Z`. -/
def zPlus (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ) : Set (Tor (ellT S.L S.mT)) :=
  {p | ∃ z ∈ Z, dist p z ≤ 2 * sp S.L S.k j}

/-- **`σ(B) = ‖B‖_{∞,N_Z} + e^{−(δ/2)·½Ma_n/a_j}‖B‖_∞`**. -/
def nearSigma {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z' : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))) (n : ℕ) (δ : ℝ)
    (B : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) : ℝ :=
  ‖restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
    Real.exp (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖B‖

open Classical in
/-- **`a_j‖𝓗(B)‖ ⩽ C_𝓗σ(B)` at the bonds whose first end is within `a_j` of `Z`** (see the module documentation). -/
theorem tau_of_sigma (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c' : ZoneChart S Q Z' j (hjn.trans hnk)) (B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG),
      ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) →
      sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖ ≤
        nearCH0 R₀.L P₀ * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, -, -, -, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z Z' hZ' hfar c' B hBr μ y hy
  obtain ⟨z, hz, hyz⟩ := hy
  obtain ⟨-, hvi, -⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' c'
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha0 : a0 S ≤ sp S.L S.k j := by
    have e : a0 S = sp S.L S.k 0 := by
      show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
      rw [pow_zero, one_mul]
    rw [e]; exact sp_mono (S := S) (Nat.zero_le j)
  -- `Z^+` lies at the depth `½Ma_n` in `Z'`
  have hfar' : ∀ p ∈ zPlus S Z j, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w := by
    rintro p ⟨z', hz', hpz⟩ w hw
    have h1 := hfar z' hz' w hw
    have h2 := dist_triangle z' p w
    rw [dist_comm z' p] at h2
    linarith only [h1, h2, hpz]
  have hx := hvi hfar' B hBr
  -- the bond `(μ, y)` has both ends in `Z^+`
  have hb : y ∈ bondsOf (fineSet S (zPlus S Z j)) μ := by
    refine ⟨⟨z, hz, hyz.trans (by linarith only [hspj])⟩, ⟨z, hz, ?_⟩⟩
    have h1 := WalkFamilies.dist_ef_add_unit (S := S) y μ
    have h2 := dist_triangle (S.ef (y + unit _ μ)) (S.ef y) z
    linarith only [h1, h2, hyz, ha0]
  have hlift : (liftFormL hG (zoneHK c' B)) μ y = zoneH c' (dataL hG _ B) μ y := by
    obtain ⟨-, -, hAll⟩ := c'.move
    obtain ⟨-, hHl, -⟩ := hAll (dataL hG _ B) (by rw [norm_dataL]; exact hBr) (fun cb => (B cb).2)
    exact lieCProj_coe hG (hHl μ y)
  have h1 : ‖zoneH c' (dataL hG _ B) μ y‖ ≤ sup1On S (zPlus S Z j) (liftFormL hG (zoneHK c' B)) := by
    rw [← hlift]; exact norm_le_sup1On S _ hb
  have h2 : sp S.L S.k j * sup1On S (zPlus S Z j) (liftFormL hG (zoneHK c' B)) ≤
      xNorm hG (zPlus S Z j) j Q.βd (zoneHK c' B) :=
    (le_max_left _ _).trans (le_max_left _ _)
  calc sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖
      ≤ sp S.L S.k j * sup1On S (zPlus S Z j) (liftFormL hG (zoneHK c' B)) :=
        mul_le_mul_of_nonneg_left h1 hspj.le
    _ ≤ xNorm hG (zPlus S Z j) j Q.βd (zoneHK c' B) := h2
    _ ≤ nearCH0 R₀.L P₀ * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B := hx

/-- **A set at the depth `½Ma_n` in `Z'` lies in the top domain `Ω_j(Z')`** (`minimalDomain_deep`, `minDepth_bound`;
as `zone_sc`). -/
theorem top_of_deep {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {n j : ℕ} (hnk : n ≤ S.k) (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z Z' : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) :
    Z ⊆ (zoneT S Q Z' j (hjn.trans hnk)).Ω j := by
  intro z hz
  show z ∈ (if j ≤ j then minimalDomain S Q.P.m₁ Q.mc Z' j else ∅)
  rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
  refine minimalDomain_deep S Q.P.m₁ Q.mc Z' j hj1 z fun w hw => ?_
  have hbound := minDepth_bound S Q.m₁_le hM hj1 (show j ≤ (n - 1) + 1 by omega)
  obtain ⟨-, hG1, -⟩ := gridSide_facts S Q hM (hj1.trans hjn)
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hc := gridSide_pos S Q.mc j
  have hg := gridSide_pos S S.mM (n - 1)
  have h1 := hfar z hz w hw
  have h2 : gridSide S (S.L ^ S.mM) (n - 1) < gridSide S (S.L ^ S.mM) n / 2 := by
    rw [hG1]; nlinarith only [hL3, hg]
  linarith only [hbound, hc, h1, h2]

end RetainedSmallField
end CoreLean

end
