module

public import CoreLean.BGT1
public import CoreLean.LAIIF31
public import CoreLean.LocalisedActionStatement

@[expose] public section

/-! # The background is a representative on the domains of the layers

BALABAN_CORE.tex, `prop:localised-action`, the last paragraph: "Moreover, `C_otc_loc ⩽ 𝗆`, with the number of Lemma
`lem:background-terms`, and the condition `B₃ε₁ ⩽ c_loc` implies `eq:background-admissible` and the hypotheses of Lemma
`lem:background-terms` on `ε₁`; so for `1 ⩽ j ⩽ n + 1` and every `X ∈ 𝐃_j` with `X ⊂ Ω_j` the restriction of
`(U_{n+1}, J(U_{n+1}))` to `X`, with the form `A' = 0`, is a representative of the set `𝔘^c_j(X; α'₀, α'₁)` formed with any
constant `B_r ⩾ 1`, for all `α'₀ ⩾ ½𝗆` and `α'₁ > 0`."
* `step_background_rep`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedGauge RetainedVariational PairConcrete RetainedSmallField

variable {N : ℕ} [NeZero N]

/-- **The background is a representative on the domains of the layers** (see the module documentation), for
`Mc_loc ≤ c_s` and `C_otc_loc ≤ 𝗆`. -/
theorem step_background_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ Cot cs : ℝ, 1 ≤ Cot ∧ 0 < cs ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM), n < 𝒢.S.k →
      2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM → 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb →
      2 * 𝒢.S.L ≤ 𝒢.S.R * 𝒢.S.L ^ 𝒢.S.mM → m₁ ≤ 𝒢.S.mM → 𝒢.S.L * (R₁ * 𝒢.S.L ^ m₁) ≤ 𝒢.S.L ^ 𝒢.S.mM →
      RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U 𝒢.Q.P.aV0 → 0 < cloc → (𝒢.S.L : ℝ) ^ 𝒢.S.mM * cloc ≤ cs → Cot * cloc ≤ mm →
    ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ X, X ⊆ 𝒢.S.Ω j → ∀ (Br : ℝ) (hBr : 1 ≤ Br) (α₀' α₁' : ℝ), mm / 2 ≤ α₀' → 0 < α₁' →
      PairSpaceRep (𝒢.Q.withBr Br hBr) j X α₀' α₁' α₀' (𝒢.bg X) (restrictSupport 𝒢.S (fineSet 𝒢.S X) 𝒢.D.U) 0 := by
  obtain ⟨c₅, B₂, c, hc₅, hB₂, hc, H⟩ := background_terms_rep G hG hGc hconn R₀ hSize hBox
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 1 ((R₀.L : ℝ) ^ 3 * B₂) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hK ▸ le_max_left _ _
  have ha1' := P₀.aV1'_pos
  have ha1 : 0 < P₀.aV1 := ha1'.trans_le P₀.aV1'_le
  have ev : ∀ X t : ℝ, 0 < t → ∀ᶠ c in 𝓝[>] (0 : ℝ), X * c ≤ t := fun X t ht =>
    ((show Continuous fun c : ℝ => X * c by fun_prop).continuousAt.eventually_lt (x₀ := 0) continuousAt_const
      (by simpa using ht)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨cs, e1, e2, e3, e4, e5, e6, hcs⟩ :=
    ((ev (20 * (R₀.L : ℝ) ^ 4) _ hc₅).and ((ev K _ hc).and ((ev ((R₀.L : ℝ) ^ 2 * K) _ hc).and
    ((ev ((R₀.L : ℝ) ^ 2 * (|P₀.B₃| * (2 * K))) _ hc).and ((ev (P₀.C_d' * (2 * K)) _ ha1').and
    ((ev (2 * K) _ ha1).and self_mem_nhdsWithin)))))).exists
  refine ⟨2 * K, cs, by linarith only [hK1], hcs, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 hj hMQ hϱ hRMS hm₁ hRM hreg hcl hMcl hKcl j hj1 hjn X hX Br hBr α₀' α₁' hα₀ hα₁
  have hSN := 𝒢.numbers.P_eq
  have hM3 : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    have h1 : 1 ≤ 𝒢.S.L ^ 𝒢.Q.mc := Nat.one_le_pow _ _ 𝒢.S.Lpos
    have h2 : 2 * (27 + 𝒢.S.L) * 1 ≤ 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc := Nat.mul_le_mul_left _ h1
    omega
  have hPG : 𝒢.Q.P.Good := GridMaps.good_of_same hP₀ 𝒢.L_eq hSN
  have hLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [𝒢.L_eq]
  obtain ⟨-, -, -, -, hV1, hB3, -, hCd, -, hV1', -⟩ := hSN
  have hM1 : (1 : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := one_le_pow₀ (by exact_mod_cast 𝒢.S.Lpos)
  have hcs1 : cloc ≤ cs := (le_mul_of_one_le_left hcl.le hM1).trans hMcl
  have key : ∀ {X t : ℝ}, 0 ≤ X → X * cs ≤ t → X * cloc ≤ t := fun hX h => (mul_le_mul_of_nonneg_left hcs1 hX).trans h
  have hCd0 := P₀.C_d'_pos
  refine H 𝒢.S (𝒢.Q.withBr Br hBr) 𝒢.L_eq hPG hMQ hϱ hRMS hm₁ hRM 𝒢.near 𝒢.D.U hreg
    (𝒢.critical hM3 hRMS) cloc hcl 𝒢.regularOn ?_ ?_ ?_ ?_ ?_ ?_ j hj1 (hjn.trans hj) X hX α₀' α₁' ?_ hα₁
  · have h1 := mul_le_mul_of_nonneg_left hMcl (by positivity : (0 : ℝ) ≤ 20 * (R₀.L : ℝ) ^ 4)
    rw [hLr] at h1 ⊢
    linarith only [h1, e1]
  · rw [hLr, ← hK]; exact key (by positivity) e2
  · rw [hLr, ← hK, ← mul_assoc]; exact key (by positivity) e3
  · show (𝒢.S.L : ℝ) ^ 2 * (𝒢.Q.P.B₃ * (2 * (max 1 ((𝒢.S.L : ℝ) ^ 3 * B₂) * cloc))) ≤ c
    rw [hLr, ← hK, hB3]
    have h1 := key (X := (R₀.L : ℝ) ^ 2 * (|P₀.B₃| * (2 * K))) (by positivity) e4
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self P₀.B₃) (by positivity : 0 ≤ (R₀.L : ℝ) ^ 2 * (2 * (K * cloc)))
    linarith only [h1, h2]
  · show 𝒢.Q.P.C_d' * (2 * (max 1 ((𝒢.S.L : ℝ) ^ 3 * B₂) * cloc)) ≤ 𝒢.Q.P.aV1'
    rw [hLr, ← hK, hCd, hV1']
    have h1 := key (X := P₀.C_d' * (2 * K)) (by positivity) e5
    linarith only [h1]
  · show 2 * (max 1 ((𝒢.S.L : ℝ) ^ 3 * B₂) * cloc) ≤ 𝒢.Q.P.aV1
    rw [hLr, ← hK, hV1]
    have h1 := key (X := 2 * K) (by positivity) e6
    linarith only [h1]
  · rw [hLr, ← hK]; linarith only [hKcl, hα₀]

end RetainedUnit
end CoreLean

end
