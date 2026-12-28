module

public import CoreLean.NestedBoxes10
public import CoreLean.NestedBoxesAct1

@[expose] public section

/-! # `lem:nested-boxes`(ii) for the action terms

BALABAN_CORE.tex (`959793639893`), `lem:nested-boxes`(ii) for the function `𝖥 = A(h^{(j)}_z, ·)` of `lem:box-function`,
the set `X' = actSet S j z` at the depth `½Ma_m` in `Z`. The proof is that of `nested_ii`: both sides are holomorphic
on the convex open set `𝒫` (`box_function_action`(i) for `Z` at `𝓡̂(B)`, and its extension under the condition on `M`
for `Z'`), and they agree at the real points of `𝒫` (`nested_real_action`), hence on `𝒫` (`real_points_lieC`).
* `nested_ii_action`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:nested-boxes`(ii)**: `𝖥̃^{Z'}(B) = 𝖥̃^Z(𝓡(B))` on the convex open set `𝒫` (see the module documentation). -/
theorem nested_ii_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a rB rD cD s₁ s₂ s₃ CM : ℝ, 0 < a ∧ 0 < rB ∧ 0 < rD ∧ 0 < cD ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < s₃ ∧
    0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (_ : j ≤ m) (_ : m ≤ n)
      {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) (c' : ZoneChart S Q Z' j (hjn.trans hnk))
      (z : Site (SequenceAverages.N0 S)), (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, 0 < rZ → rZ ≤ rB →
    ∀ B : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG,
      ‖B‖ < rD → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < cD * min α₀ α₁ →
      nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₁ → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₂ * rZ →
      nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B < s₃ * min α₀ α₁ →
      actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)) =
        actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (nestR c' Z (dataL hG _ B))))) := by
  classical
  obtain ⟨cσ, Knb, rBR, r₁, hcσ, hKnb, hrBR, hr₁, hNRl⟩ := nested_real_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, rBA, ha₆, -, hc₂₀, hC₂₀, -, hBFA⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cA, rgA, hcA, hrgA, hNA⟩ := nestR_analyticAt G hG hGc R₀ P₀ hP₀
  obtain ⟨cN, Cn, rgN, hcN, hCn, hrgN, hNB⟩ := nestR_bound G hG hGc R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set CH := nearCH0 R₀.L P₀ with hCHdef
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  have hCH1 : 0 < |CH| + 1 := by positivity
  have hrD : 0 < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) :=
    lt_min hr₁ (lt_min (lt_min hrgA hrgN) (div_pos (mul_pos (by linarith) (div_pos haV1' hCd')) two_pos))
  have hcD : 0 < c₂₀ := hc₂₀
  refine ⟨a₆, rBR, min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)), c₂₀,
    min cσ (min cA cN) / (|CH| + 1), 1 / (Knb + 1), c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)), C₂₀,
    ha₆, hrBR, hrD, hcD, by positivity, by positivity, by positivity, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn m hjm hmn Z Z' hZ hZ' hfarZ c c' z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    hMc rZ hrZ hrB B₀ hB₀1 hB₀2 hσ₀1 hσ₀2 hσ₀3
  have hj : j ≤ S.k := hjn.trans hnk
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  -- the set `𝒫`
  set σ := nearSigma Q Z' hj Z n P₀.δ with hσdef
  set D : Set (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) :=
    {B | ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2))} ∩
      {B | σ B < c₂₀ * min α₀ α₁} ∩ {B | σ B < min cσ (min cA cN) / (|CH| + 1)} ∩
      {B | σ B < 1 / (Knb + 1) * rZ} ∩ {B | σ B < c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁}
    with hDdef
  have hσc := nearSigma_continuous Q Z' hj Z n P₀.δ
  have hDo : IsOpen D :=
    ((((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hσc continuous_const)).inter
      (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)).inter (isOpen_lt hσc continuous_const)
  have hσ0 : ∀ B, 0 ≤ σ B := fun B => by rw [hσdef]; unfold nearSigma; positivity
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    obtain ⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩ := hx
    obtain ⟨⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩, hy5⟩ := hy
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hs := nearSigma_convex Q Z' hj Z n P₀.δ x y ha hb
    have k : ∀ (u v w : ℝ), u < w → v < w → a * u + b * v < w := fun u v w hu hv => by
      rcases eq_or_lt_of_le ha with h0 | hapos
      · subst h0; rw [zero_add] at hab; subst hab; linarith only [hv]
      · have e1 := mul_lt_mul_of_pos_left hu hapos
        have e2 := mul_le_mul_of_nonneg_left hv.le hb
        have e3 : a * w + b * w = w := by rw [← add_mul, hab, one_mul]
        linarith only [e1, e2, e3]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt hn (k _ _ _ hx1 hy1)
    · exact lt_of_le_of_lt hs (k _ _ _ hx2 hy2)
    · exact lt_of_le_of_lt hs (k _ _ _ hx3 hy3)
    · exact lt_of_le_of_lt hs (k _ _ _ hx4 hy4)
    · exact lt_of_le_of_lt hs (k _ _ _ hx5 hy5)
  have hB₀D : B₀ ∈ D := ⟨⟨⟨⟨hB₀1, hB₀2⟩, hσ₀1⟩, hσ₀2⟩, hσ₀3⟩
  have hs1 : 0 < min cσ (min cA cN) / (|CH| + 1) := by positivity
  have hs2 : 0 < 1 / (Knb + 1) * rZ := by positivity
  have hs3 : 0 < c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁ := by positivity
  -- the facts at a point of `𝒫`
  have hfarZ' : ∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w := fun z hz' w hw => by
    have := hfarZ z hz' w hw; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith
  have hZZ : Z ⊆ Z' := fun z hz' => by
    by_contra hzn
    have h1 := hfarZ z hz' z hzn
    rw [dist_self] at h1
    have := gridSide_pos S S.mM n
    have := Lattices.sp_pos (k := S.k) S.Lpos j
    linarith
  have hZtop := top_of_deep S Q hM hnk hj1 hjn hfarZ'
  have hXZ0 : actSet S j z ⊆ Z := sub_of_far S hfarX
  have hfarX' : ∀ p ∈ actSet S j z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 ≤ dist p w := fun z' hz' w hw =>
    hfarZ' z' (hXZ0 hz') w hw
  obtain ⟨-, -, -, -, hiv'⟩ := hBFA S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' c' z hfarX' hα₀ hα₁ hα₀a hα₁a
  obtain ⟨hAnZ, -⟩ := hBFA S Q hSL hSame hϱ hM hβd (hmn.trans hnk) hj1 hjm hZ c z hfarX hα₀ hα₁ hα₀a hα₁a
  have hRHS : ∀ B ∈ D, AnalyticAt ℂ (fun B' => actionW (hBase S.L j z)
      (zoneE c (dataL hG _ (projL hG (nestR c' Z (dataL hG _ B')))))) B := by
    intro B hB
    obtain ⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩ := hB
    have hBd : ‖dataL hG _ B‖ = ‖B‖ := norm_dataL hG _ B
    have hBC : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by
      rw [hBd, hCdQ]
      have hB1' : ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) := hB1
      have := hB1'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h0 : 0 < P₀.C_d * (P₀.aV1' / P₀.C_d') := mul_pos (by linarith) (div_pos haV1' hCd')
      linarith only [this, h0]
    set τ := (|CH| + 1) * min (min cσ (min cA cN) / (|CH| + 1))
      (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) with hτdef
    have hτ : 0 < τ := by rw [hτdef]; exact mul_pos hCH1 (lt_min (by positivity) (by positivity))
    have hτA : τ ≤ cA := by
      rw [hτdef]
      have := mul_le_mul_of_nonneg_left (min_le_left (min cσ (min cA cN) / (|CH| + 1))
        (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁)) hCH1.le
      rw [mul_div_cancel₀ _ hCH1.ne'] at this
      exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hτN : τ ≤ cN := by
      rw [hτdef]
      have := mul_le_mul_of_nonneg_left (min_le_left (min cσ (min cA cN) / (|CH| + 1))
        (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁)) hCH1.le
      rw [mul_div_cancel₀ _ hCH1.ne'] at this
      exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hσB : σ B ≤ min (min cσ (min cA cN) / (|CH| + 1)) (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) :=
      le_min hB3.le hB5.le
    have hH : ∀ μ y, (∃ z ∈ Z, dist (S.ef y) z ≤ sp S.L S.k j) →
        sp S.L S.k j * ‖zoneH c' (dataL hG _ B) μ y‖ ≤ τ := fun μ y hy => by
      have h1 := tau_of_sigma G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ' hfarZ c' B
        (by rw [← hBd]; exact hBC) μ y hy
      have h2 : CH * σ B ≤ τ := by
        have h3 : CH * σ B ≤ |CH| * σ B := mul_le_mul_of_nonneg_right (le_abs_self CH) (hσ0 B)
        have h4 : |CH| * σ B ≤ (|CH| + 1) * σ B := mul_le_mul_of_nonneg_right (by linarith) (hσ0 B)
        have h5 := mul_le_mul_of_nonneg_left hσB hCH1.le
        rw [hτdef]; linarith only [h3, h4, h5]
      exact h1.trans h2
    have hrgA' : ‖dataL hG _ B‖ ≤ rgA := by
      rw [hBd]; exact hB1.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hrgN' : ‖dataL hG _ B‖ ≤ rgN := by
      rw [hBd]; exact hB1.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hlC : ∀ cb, dataL hG _ B cb ∈ G.lieC := fun cb => (B cb).2
    -- `𝓡` is holomorphic
    have hRan : AnalyticAt ℂ (fun B' => nestR c' Z (dataL hG _ B')) B := by
      rw [analyticAt_pi_iff]
      intro cb
      exact (hNA S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC hrgA' hlC τ hτ hτA hH
        cb).comp_of_eq ((dataL hG _).analyticAt B) rfl
    -- the norm of `projL 𝓡(B)`
    have hRn : ‖projL hG (nestR c' Z (dataL hG _ B))‖ < 2 * c₂₀ * min α₀ α₁ := by
      have h1 := norm_projL_le hG (nestR c' Z (dataL hG _ B))
      have h2 : ‖nestR c' Z (dataL hG _ B)‖ ≤ Cn * τ :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb =>
          (hNB S Q hSL hSame hϱ hM hj1 hj hZ hZ' hZtop c' (dataL hG _ B) hBC hrgN' hlC τ hτ hτN hH cb).2
      have h3 : τ ≤ (|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁) := by
        rw [hτdef]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hCH1.le
      have h4 : Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) <
          2 * c₂₀ * min α₀ α₁ := by
        have e : Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) =
            (Pn / (Pn + 1)) * (Cn / (Cn + 1)) * (c₂₀ * min α₀ α₁) := by
          field_simp
        rw [e]
        have f1 : Pn / (Pn + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have f2 : Cn / (Cn + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have f3 : 0 ≤ Pn / (Pn + 1) := by positivity
        have f4 : 0 ≤ Cn / (Cn + 1) := by positivity
        have f5 : 0 < c₂₀ * min α₀ α₁ := by positivity
        have f6 : Pn / (Pn + 1) * (Cn / (Cn + 1)) ≤ 1 := by nlinarith only [f1, f2, f3, f4]
        nlinarith only [f6, f5]
      have h5 : Pn * (Cn * τ) ≤ Pn * (Cn * ((|CH| + 1) * (c₂₀ / ((Pn + 1) * (Cn + 1) * (|CH| + 1)) * min α₀ α₁))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCn) hPn
      have h6 : Pn * ‖nestR c' Z (dataL hG _ B)‖ ≤ Pn * (Cn * τ) := mul_le_mul_of_nonneg_left h2 hPn
      linarith only [h1, h4, h5, h6]
    have hP : AnalyticAt ℂ (fun B' => projL hG (nestR c' Z (dataL hG _ B'))) B :=
      ((projL (ι := LBond (zoneT S Q Z j hj)) hG).analyticAt _).comp_of_eq hRan rfl
    exact ((hAnZ _ hRn).1).comp_of_eq hP rfl
  -- the left side is holomorphic on `𝒫` (`prop:near-derivatives`(iv)): `‖B‖_{∞,N_X} ⩽ σ(B)`, `X ⊂ Z ⊂ Z⁺`
  have hXZ : actSet S j z ⊆ zPlus S Z j := fun x hx => by
    exact ⟨x, hXZ0 hx, by rw [dist_self]; have := Lattices.sp_pos (k := S.k) S.Lpos j; linarith⟩
  have hLHS : ∀ B ∈ D, AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B))) B :=
      fun B hB => by
    obtain ⟨⟨⟨⟨hB1, hB2⟩, -⟩, -⟩, -⟩ := hB
    refine ((hiv' hMc).1 B ?_ ?_).1
    · have h1 := norm_restrictBonds_mono B (nearBonds_mono (zoneT S Q Z' j hj) hXZ (gridSide S (S.L ^ S.mM) n / 2))
      have h2 : ‖restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ σ B := by
        rw [hσdef]; unfold nearSigma
        have := Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))
        have := norm_nonneg B
        nlinarith only [this, Real.exp_pos (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))]
      have h4 : 0 < c₂₀ * min α₀ α₁ := mul_pos hc₂₀ hmn0
      have hB2' : σ B < c₂₀ * min α₀ α₁ := hB2
      linarith only [h1, h2, hB2', h4]
    · rw [hCdQ]
      have hB1' : ‖B‖ < min r₁ (min (min rgA rgN) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2)) := hB1
      have := hB1'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      linarith only [this]
  -- the identity at the real points and on `𝒫`
  have key := real_points_lieC G hGc hG (D := D)
    (V := {B | (∀ cb, (B cb : Mat) ∈ G.lie) ∧ B ∈ D}) hDo hDc (fun B hB => hB.2) (fun B hB => hB.1)
    (fun B₁ hB₁ => by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo B₁ hB₁.2
      exact ⟨ε, hε, fun B hB hBn => ⟨hB, hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hBn)⟩⟩)
    ⟨0, fun cb => G.zero_mem_lie, by
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · show ‖(0 : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG)‖ < _
        rw [norm_zero]; exact hrD
      all_goals
        show σ 0 < _
        rw [hσdef]
        unfold nearSigma
        simp only [norm_zero, mul_zero, add_zero]
        rw [show restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j) (gridSide S (S.L ^ S.mM) n / 2))
          (0 : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) = 0 by
            funext cb; unfold restrictBonds; split_ifs <;> rfl, norm_zero]
        first | exact hs1 | exact hs2 | exact hs3 | exact mul_pos hcD hmn0⟩
    (F := fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)) -
      actionW (hBase S.L j z) (zoneE c (dataL hG _ (projL hG (nestR c' Z (dataL hG _ B))))))
    (fun B hB => ((hLHS B hB).sub (hRHS B hB)).differentiableAt.differentiableWithinAt)
    (fun B hB => by
      obtain ⟨hBl, ⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩⟩ := hB
      rw [sub_eq_zero]
      refine hNRl S Q hSL hSame hϱ hM hβd hnk hj1 hjn hjm hmn hZ hZ' hfarZ c c' z hfarX rZ hrZ hrB B hBl
        (hB1.trans_le (min_le_left _ _)) ?_ ?_
      · have h1 : min cσ (min cA cN) / (|CH| + 1) ≤ cσ :=
          (div_le_self (le_min hcσ.le (le_min hcA.le hcN.le)) (by linarith [abs_nonneg CH])).trans
            (min_le_left _ _)
        exact hB3.le.trans h1
      · have h1 : Knb * σ B ≤ Knb * (1 / (Knb + 1) * rZ) := mul_le_mul_of_nonneg_left hB4.le hKnb
        have h2 : Knb * (1 / (Knb + 1) * rZ) < rZ := by
          rw [← mul_assoc, mul_one_div]
          have : Knb / (Knb + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          nlinarith only [this, hrZ]
        exact lt_of_le_of_lt h1 h2)
  exact sub_eq_zero.1 (key B₀ hB₀D)

end RetainedSmallField
end CoreLean

end
