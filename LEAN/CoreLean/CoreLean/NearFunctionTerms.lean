module

public import CoreLean.NearFunctionDef
public import CoreLean.NearTermCompare
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # The terms of the near function: holomorphy, bounds, and the decay of the derivatives

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(b): "The terms are indexed by the pairs `(X, z)` and by
the points `z ∈ 𝒵_□`, with the sets `X` and `X_z`; by Proposition `prop:near-derivatives`(ii) and the preceding
paragraph they are holomorphic on the polydisc of the radius `2r` and satisfy the bounds of (b), with the rate
`δ₆ ⩾ δ`, `C_Φ/r = K₀`", and "The action terms … `G_z(𝐀) ≔ A(h_z, e^{ia₀𝐀})` … `|G_z| ⩽ 1600(c₁₅min{α₀, α₁})²`,
Proposition `prop:near-derivatives`(v)".

For each term `i` of `Φ_□` with the set `X_i` of the torus (`nfXt`: `X` for a pair `(X, z)`, `X'_z` for an action term):
on the polydisc `‖B''‖ < 2c₂₀min{α₀, α₁}` the term is holomorphic and bounded by its number (`nfPhi`, with
`Φ_z = |β_j|·1600(c₁₅min{α₀, α₁})²`), and its derivatives of the orders `m ⩽ 5` at `‖B''‖ ⩽ c₂₀min{α₀, α₁}` are at most
`(C₂₀/min{α₀, α₁})^m` times the number times `e^{−δ₆·supportDist(X_i, B_{i₀})}`, `δ₆ = δ_P/2`: for the pairs by
`prop:near-derivatives`(ii) (`X ⊂ □^{∼2}` lies at the depth `½Ma_n` in `□₀`, `cube2_far`), for the action terms by (v)
with `F = G_z` on `X'_z` (`actSet_far`, `actF_analyticAt`, `actF_bound`), the action term being `−β_jG_z ∘ 𝓗_𝔤` on the
polydisc (`zoneE_eq`): `nf_terms`.
* `nfXt`, `nf_terms`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sets of the torus of the terms of `Φ_□`. -/
def nfXt (S : SeqDom) {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} :
    NFIdx S hj n k → Set (Tor (ellT S.L S.mT))
  | Sum.inl p => p.1.1
  | Sum.inr z => actSet S j z.1

open Classical in
/-- **The terms of `Φ_□`** (see the module documentation). -/
theorem nf_terms (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c : ZoneChart S Q (cube0 S n k) j hj), 2 ≤ ngR S n j →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj : ℝ) (i : NFIdx S hj n k),
      2 * c₂₀ * min α₀ α₁ < Q.P.C_d * cubeEps S Q ∧
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nfW c T.E βj i) B ∧
        ‖nfW c T.E βj i B‖ ≤ nfPhi E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (nfW c T.E βj i) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
            nfPhi E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖ := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c hR α₀ α₁ E₀ κ hα₀ hα₁ hα₀6 hα₁6 hc32 T βj i
  have hnk : n ≤ S.k := by omega
  have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  have hND' := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZc c
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · -- a pair term, `prop:near-derivatives`(ii)
    rw [mem_nfPairs] at hp
    obtain ⟨-, -, hterms⟩ := hND'
    obtain ⟨-, hlt, hAn, hDer, -⟩ := hterms hp.1.1 (fun q hq w hw => cube2_far S hnk k q (hp.1.2 hq) w hw)
      hα₀ hα₁ hα₀6 hα₁6 T p.2 ⟨hp.2.1, hp.2.2⟩
    exact ⟨hlt, hAn, fun m hm1 hm5 B hB v i₀ => hDer m hm1 hm5 B hB v i₀⟩
  · -- an action term, `prop:near-derivatives`(v) with `F = G_z`
    obtain ⟨hv, -, -⟩ := hND'
    have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
    have hx0 : 0 ≤ c₁₅ * min α₀ α₁ := by positivity
    obtain ⟨hlt, -, hAnF, hDerF, -⟩ := hv (X' := actSet S j z) (actSet_far S hnk k hjn hR hz)
      (Sb := 1600 * (c₁₅ * min α₀ α₁) ^ 2) hα₀ hα₁ hα₀6 hα₁6 (actF S j z)
      (fun A hA => ⟨actF_analyticAt S j z A, actF_bound S z hx0 hc32 A hA⟩)
    -- the action term is `−β_jG_z ∘ 𝓗_𝔤` on the polydisc
    have hev : ∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ →
        nfW c T.E βj (Sum.inr ⟨z, hz⟩) =ᶠ[𝓝 B] fun B' => (-(βj : ℂ)) • actF S j z (zoneHK c B') := by
      intro B hB
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hB.trans hlt))] with B' hB'
      show -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c (dataL hG _ B')) = _
      rw [zoneE_eq c (mem_ball_zero_iff.1 hB')]
      rfl
    refine ⟨hlt, fun B hB => ?_, fun m hm1 hm5 B hB v i₀ => ?_⟩
    · obtain ⟨h1, h2⟩ := hAnF B hB
      refine ⟨((h1.const_smul (c := -(βj : ℂ))).congr (hev B hB).symm), ?_⟩
      rw [(hev B hB).self_of_nhds, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    · have hB' : ‖B‖ < 2 * c₂₀ * min α₀ α₁ := hB.trans_lt (by nlinarith)
      have hcd : ContDiffAt ℂ m (fun B' => actF S j z (zoneHK c B')) B := (hAnF B hB').1.contDiffAt
      have he := ((hev B hB').iteratedFDeriv ℂ m).self_of_nhds
      rw [he, iteratedFDeriv_const_smul_apply' hcd, smul_apply, norm_smul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs]
      have h := hDerF m hm1 hm5 B hB v i₀
      calc |βj| * ‖iteratedFDeriv ℂ m (fun B' => actF S j z (zoneHK c B')) B v‖
          ≤ |βj| * ((C₂₀ / min α₀ α₁) ^ m * (1600 * (c₁₅ * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q (cube0 S n k) j hj) (actSet S j z) j (v i₀)) *
            ∏ l, ‖v l‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = _ := by simp only [nfPhi, nfXt]; ring

end RetainedSmallField
end CoreLean

end
