module

public import CoreLean.CubeField8
public import CoreLean.CubeTerms1
public import CoreLean.CubeAsm1

@[expose] public section

/-! # `lem:cube-terms`: the setting at a representative

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`: "By Lemma `lem:cube-field` with `c_ζ = 25`, the fields `𝐀_t`
and `δ𝐀` satisfy `eq:near-field` with `α₂`. By the first step of its proof the maps `Ad_{Θ(x)}^{±1}` change the operator
norm by a factor of at most `3` … the fields are linear in `𝓗` and holomorphic in `A'`, as `Θ` is (Lemma
`lem:covariant-gauge`(i))."

`cube_terms_setting`: for the gauge `g` of a cube chart (`g.w = c.w`), a representative `(q, U, A')` with the bounds
`eq:cube-gauge` of `𝔥` on `□^{∼4}` and `𝐔^Θ = e^{ia₀𝔥}` on the bonds of `□₀`, and a field `𝓗` with the bounds
`eq:cube-field` on `□^{∼4}`: `Θ` has its values in `G^c` on `□₀` (`cube_theta_Gc`), `Ad_Θ` is bounded by `3` there, and
the two fields `Ad_Θ(ζ_□𝓗)`, `Ad_Θ(ζ̃_□𝓗)` have the bounds `eq:near-field` on `□₀` with the number `C_cu'η`
(`cube_field` with the two functions and their bounds).
* `cube_terms_setting`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bounds `eq:direct-field` of a field hold with a larger number.** -/
theorem FieldBounds.of_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h h' : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U βd h H) (hh : h ≤ h') :
    FieldBounds S X j U βd h' H :=
  ⟨hF.sup.trans hh, hF.grad.trans hh, hF.holder.trans hh⟩

/-- **The setting of `lem:cube-terms` at a representative** (see the module documentation). -/
theorem cube_terms_setting (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ Ccu : ℝ, 0 < c₀ ∧ 0 < Ccu ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), FieldBounds S (cube4 S n k) n (pairConfig S q) Q.βd η H →
      (∀ x ∈ fineSet S (cube0 S n k), cubeTheta g q U A' x ∈ G.complexified) ∧
      (∀ x ∈ fineSet S (cube0 S n k), ∀ Z : Mat, ‖Ad (cubeTheta g q U A' x) Z‖ ≤ 3 * ‖Z‖) ∧
      (∀ (cζ : ℝ) (ζ : Site (SequenceAverages.N0 S) → ℝ), 0 ≤ cζ → CubeZetaHyp S n k cζ ζ →
        FieldBounds S (cube0 S n k) n (fun _ _ => 1) Q.βd (Ccu * (1 + cζ) * η)
          (cubeFieldA S (cubeTheta g q U A') ζ H)) ∧
      FieldBounds S (cube0 S n k) n (fun _ _ => 1) Q.βd (Ccu * η)
        (cubeFieldA S (cubeTheta g q U A') (outerZeta S n k) H) := by
  obtain ⟨ccu, Ccu, cζ, hccu, hCcu, hcζ, hCF⟩ := cube_field G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₁, hc₁, hTG⟩ := cube_theta_Gc G hG hGc hconn hN R₀ P₀ hP₀
  refine ⟨min ccu c₁, Ccu * (1 + cζ), lt_min hccu hc₁, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c α₀ α₁ hα₀ hα₁ hsm C₁₇ g hgw hC₁₇ h16 hdec q U A' hq hh1 hh2
    hgauge H η hH
  obtain ⟨hZ, hCF'⟩ := hCF S Q hSL hSame hϱ hM h10 hM6 n hn hn1
  obtain ⟨hz1, hz2, hz3, hz4, -⟩ := hZ k
  have hsm₁ : (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ ccu := hsm.trans (min_le_left _ _)
  obtain ⟨hK, -⟩ := hCF' hα₀ hα₁ hsm₁ k C₁₇ g hC₁₇ h16 hdec q U A' hq hh1 hh2 hgauge H η hH
    (stepZeta S n k) cζ hcζ.le hz1 hz2
  obtain ⟨-, hB2⟩ := hCF' hα₀ hα₁ hsm₁ k C₁₇ g hC₁₇ h16 hdec q U A' hq hh1 hh2 hgauge H η hH
    (outerZeta S n k) cζ hcζ.le hz3 hz4
  have hη : 0 ≤ η := (mul_nonneg (Lattices.sp_pos (k := S.k) S.Lpos n).le
    (supOn_nonneg fun _ => norm_nonneg _)).trans hH.sup
  refine ⟨fun x _ => hTG c₁ hc₁ le_rfl S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ (hsm.trans (min_le_right _ _))
      g hgw q U A' hq x, fun x hx Z => (hK x hx Z).1, fun cζ' ζ hcζ' hζ => ?_, hB2⟩
  -- `C_cu(1 + c)η ⩽ C_cu(1 + c_ζ)(1 + c)η`
  obtain ⟨-, hBζ⟩ := hCF' hα₀ hα₁ hsm₁ k C₁₇ g hC₁₇ h16 hdec q U A' hq hh1 hh2 hgauge H η hH
    ζ cζ' hcζ' hζ.bounds fun x _ hz p hp => hζ.deep x hz p hp
  have hle : Ccu * (1 + cζ') * η ≤ Ccu * (1 + cζ) * (1 + cζ') * η := by
    have h1 : Ccu * (1 + cζ') ≤ Ccu * (1 + cζ) * (1 + cζ') := by
      have : Ccu * (1 + cζ') * 1 ≤ Ccu * (1 + cζ') * (1 + cζ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right h1 hη
  exact ⟨hBζ.sup.trans hle, hBζ.grad.trans hle, hBζ.holder.trans hle⟩

end RetainedSmallField
end CoreLean

end
