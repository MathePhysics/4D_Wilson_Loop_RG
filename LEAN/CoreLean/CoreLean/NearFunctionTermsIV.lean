module

public import CoreLean.NearFunctionTerms

@[expose] public section

/-! # The terms of the near function at data which are small only near their sets

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:near-function`, last sentence: "If moreover `C₂₀e^{−½δ₆M} ⩽ min{α₀, α₁}`, each
of these terms satisfies the conclusions of Proposition `prop:near-derivatives`(iv), for `Z = □₀`, its set, and its
number in the place of `E₀e^{−κd_j(X)}`"; and the proof: "Under the condition on `M`, Proposition
`prop:near-derivatives`(iv) and the preceding paragraph give the last statement of the lemma in the same way."

`nf_terms_iv`: for each term `i` of `Φ_□`, on the data `B''` whose restriction to the bonds near `X_i` is smaller than
`2c₂₀min{α₀, α₁}` and with `‖B''‖ < ½C_dε`, the term is holomorphic and at most its number, and its derivatives of
the orders `m ⩽ 5` (at half the radii) are at most `(C₂₀/min{α₀, α₁})^m` times the number times
`e^{−δ₆·supportDist(X_i, B_{i₀})}`: for the pairs by `prop:near-derivatives`(iv), for the action terms by the second
part of (v) with `F = G_z`, the action term being `−β_jG_z ∘ 𝓗_𝔤` on the polydisc (`zoneE_eq`). -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The terms of `Φ_□` under the condition on `M`** (see the module documentation). -/
theorem nf_terms_iv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c : ZoneChart S Q (cube0 S n k) j hj), 2 ≤ ngR S n j →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (βj : ℝ) (i : NFIdx S hj n k),
      C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      (∀ B, ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (nfXt S i) (gridSide S (S.L ^ S.mM) n / 2)) B‖ <
          2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
        AnalyticAt ℂ (nfW c T.E βj i) B ∧
          ‖nfW c T.E βj i B‖ ≤ nfPhi E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
        ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (nfXt S i) (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
          c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
        ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (nfW c T.E βj i) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
            nfPhi E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖ := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c hR α₀ α₁ E₀ κ hα₀ hα₁ hα₀6 hα₁6 hc32 T βj i hcond
  have hnk : n ≤ S.k := by omega
  have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have hND' := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZc c
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · -- a pair term, `prop:near-derivatives`(iv)
    rw [mem_nfPairs] at hp
    obtain ⟨-, -, hterms⟩ := hND'
    obtain ⟨-, -, -, -, -, -, -, hIV⟩ := hterms hp.1.1 (fun q hq w hw => cube2_far S hnk k q (hp.1.2 hq) w hw)
      hα₀ hα₁ hα₀6 hα₁6 T p.2 ⟨hp.2.1, hp.2.2⟩
    exact hIV hcond
  · -- an action term, `prop:near-derivatives`(v), second part, with `F = G_z`
    obtain ⟨hv, -, -⟩ := hND'
    have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
    have hx0 : 0 ≤ c₁₅ * min α₀ α₁ := by positivity
    obtain ⟨hlt, -, -, -, hIVF⟩ := hv (X' := actSet S j z) (actSet_far S hnk k hjn hR hz)
      (Sb := 1600 * (c₁₅ * min α₀ α₁) ^ 2) hα₀ hα₁ hα₀6 hα₁6 (actF S j z)
      (fun A hA => ⟨actF_analyticAt S j z A, actF_bound S z hx0 hc32 A hA⟩)
    obtain ⟨hAnF, hDerF⟩ := hIVF hcond
    have hr : 0 < Q.P.C_d * cubeEps S Q := lt_trans (by positivity) hlt
    -- the action term is `−β_jG_z ∘ 𝓗_𝔤` on the polydisc
    have hev : ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q →
        nfW c T.E βj (Sum.inr ⟨z, hz⟩) =ᶠ[𝓝 B] fun B' => (-(βj : ℂ)) • actF S j z (zoneHK c B') := by
      intro B hB
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
      show -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c (dataL hG _ B')) = _
      rw [zoneE_eq c (mem_ball_zero_iff.1 hB')]
      rfl
    refine ⟨fun B hB hB' => ?_, fun m hm1 hm5 B hB hB' v i₀ => ?_⟩
    · have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by linarith
      obtain ⟨h1, h2⟩ := hAnF B hB hB'
      refine ⟨((h1.const_smul (c := -(βj : ℂ))).congr (hev B hBr).symm), ?_⟩
      rw [(hev B hBr).self_of_nhds, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by linarith
      have hB2 : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j hj) (actSet S j z)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ < 2 * c₂₀ * min α₀ α₁ := by
        have : 0 < c₂₀ * min α₀ α₁ := by positivity
        exact lt_of_le_of_lt hB (by linarith)
      have hcd : ContDiffAt ℂ m (fun B' => actF S j z (zoneHK c B')) B :=
        (hAnF B hB2 (by linarith)).1.contDiffAt
      have he := ((hev B hBr).iteratedFDeriv ℂ m).self_of_nhds
      rw [he, iteratedFDeriv_const_smul_apply' hcd, smul_apply, norm_smul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs]
      have h := hDerF m hm1 hm5 B hB hB' v i₀
      calc |βj| * ‖iteratedFDeriv ℂ m (fun B' => actF S j z (zoneHK c B')) B v‖
          ≤ |βj| * ((C₂₀ / min α₀ α₁) ^ m * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (actSet S j z) j (v i₀)) *
            ∏ l, ‖v l‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by simp only [nfPhi, nfXt]; ring

end RetainedSmallField
end CoreLean

end
