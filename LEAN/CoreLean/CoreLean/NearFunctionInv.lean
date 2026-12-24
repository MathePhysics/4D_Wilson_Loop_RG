module

public import CoreLean.NearFunctionTerms
public import CoreLean.NearComplexInv
public import CoreLean.NearActionInv
public import CoreLean.NearActionCompare

@[expose] public section

/-! # The invariance of the terms of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(a)": "each term of \eqref{eq:near-function} is therefore
invariant, the terms `𝐄̃_{X,z}` by Definition `def:regular-terms`(ii) and the action terms by Lemma `lem:action`(ii). In
the variables `(λ, B'')` with `‖λ‖_∞, ‖B''‖_∞ ⩽ r/32` both sides of `Φ_□(T_vB'') = Φ_□(B'')`, `v = e^{iλ}`, are
holomorphic on a convex set, and they agree at its real points; so they agree on the set, by Lemma `lem:real-points`(i)."

`nf_inv`: there are `a₆`, `c₁₅` and `cᵢ > 0` such that for `α₀, α₁ ⩽ a₆`, `c₁₅min{α₀, α₁} ⩽ 1/32`, every term of `Φ_□`
satisfies `𝔚_i(T_λB) = 𝔚_i(B)` for `‖λ‖, ‖B‖ ⩽ cᵢmin{α₀, α₁}`. The pair terms are those of `prop:near-derivatives`(iii);
for the action terms the real invariance is `action_real_invariance` (the corners of the plaquettes of the support of `h_z`
lie in `□₀`, `corner_mem_cube0`), the relation of the bonds being that of the moved data at the trivial data `1`
(`zoneV0_one`), and the complex invariance follows by `complex_inv_of_real`, the term being holomorphic on the polydisc
of `nf_terms`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The invariance of the terms of the near function** (see the module documentation). -/
theorem nf_inv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ ci : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < ci ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c : ZoneChart S Q (cube0 S n k) j hj), 2 ≤ ngR S n j →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (βj : ℝ) (i : NFIdx S hj n k)
      (lam : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)) → G.lieCSubmodule hG)
      (B : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG),
      ‖lam‖ ≤ ci * min α₀ α₁ → ‖B‖ ≤ ci * min α₀ α₁ →
      ∀ W : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB _ (liftL hG lam) (dataL hG _ B) cb) →
        nfW c T.E βj i W = nfW c T.E βj i B := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hNT⟩ := nf_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆', c₁₅', c₂₀', C₂₀', ha₆', hc₁₅', hc₂₀', hC₂₀', hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₃, hr₃, hAR⟩ := action_real_invariance G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨sG, hsG, hsG1, hTR⟩ := TvB_real G hG hGc
  refine ⟨min (min a₆ a₆') 1, c₁₅, min (min (c₂₀ / 8) (c₂₀' / 32)) (min (r₃ / 24) (sG / 2)),
    lt_min (lt_min ha₆ ha₆') one_pos, hc₁₅,
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c hR α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hc32 T βj i lam B hl hB W hW
  have hnk : n ≤ S.k := by omega
  set mn := min α₀ α₁ with hmn
  set ci := min (min (c₂₀ / 8) (c₂₀' / 32)) (min (r₃ / 24) (sG / 2)) with hci
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₀6' : α₀ ≤ a₆' := hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₁6' : α₁ ≤ a₆' := hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmn1 : mn ≤ 1 := (min_le_left _ _).trans (hα₀a.trans (min_le_right _ _))
  have hci0 : 0 < ci := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hci1 : ci ≤ c₂₀ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hci2 : ci ≤ c₂₀' / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hci3 : ci ≤ r₃ / 24 := (min_le_right _ _).trans (min_le_left _ _)
  have hci4 : ci ≤ sG / 2 := (min_le_right _ _).trans (min_le_right _ _)
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · -- a pair term, `prop:near-derivatives`(iii)
    rw [mem_nfPairs] at hp
    have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
    obtain ⟨-, -, hterms⟩ := hND S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZc c
    obtain ⟨-, -, -, -, -, hCx, -⟩ := hterms hp.1.1 (fun q hq w hw => cube2_far S hnk k q (hp.1.2 hq) w hw)
      hα₀ hα₁ hα₀6' hα₁6' T p.2 ⟨hp.2.1, hp.2.2⟩
    have hb : ci * mn ≤ c₂₀' * mn / 32 := by
      have := mul_le_mul_of_nonneg_right hci2 hmn0.le; linarith
    exact hCx lam B (hl.trans hb) (hB.trans hb) W hW
  · -- an action term
    obtain ⟨hlt, hAn, -⟩ := hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c hR hα₀ hα₁ hα₀6 hα₁6 hc32 T βj
      (Sum.inr ⟨z, hz⟩)
    have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
    set ρ := min (2 * c₂₀ * mn) r₃ with hρ
    -- the real invariance
    have hReal : ∀ B₁ B₂ : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG,
        (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) → ‖B₁‖ < ρ → ‖B₂‖ < ρ →
        ∀ g : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
          (∀ cb, g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
            expU (Complex.I • (B₂ cb : Mat))) →
          nfW c T.E βj (Sum.inr ⟨z, hz⟩) B₂ = nfW c T.E βj (Sum.inr ⟨z, hz⟩) B₁ := by
      intro B₁ B₂ hB₁ hB₂ hB₁n hB₂n g hg hrel
      have hcorner : ∀ x, hBase S.L j z x ≠ 0 → ∀ μ ν : Fin 4, S.ef x ∈ cube0 S n k ∧
          S.ef (x + unit _ μ) ∈ cube0 S n k ∧ S.ef (x + unit _ ν) ∈ cube0 S n k ∧
          S.ef (x + unit _ μ + unit _ ν) ∈ cube0 S n k := fun x hx μ ν => by
        refine ⟨?_, corner_mem_cube0 S hnk k hjn hR hz hx fun κ => (cd_unit_le S μ κ).trans (by norm_num),
          corner_mem_cube0 S hnk k hjn hR hz hx fun κ => (cd_unit_le S ν κ).trans (by norm_num), ?_⟩
        · have h := corner_mem_cube0 S hnk k hjn hR hz hx (d := 0) fun κ => by simp [Blocks.cd]
          rwa [add_zero] at h
        · have h := corner_mem_cube0 S hnk k hjn hR hz hx (d := unit _ μ + unit _ ν) fun κ => cd_unit_add_le S μ ν κ
          rwa [← add_assoc] at h
      have h := hAR S Q hSL hSame hϱ hM hj1 hj hZc c (hBase S.L j z) hcorner B₁ B₂ hB₁ hB₂
        (hB₁n.le.trans (min_le_right _ _)) (hB₂n.le.trans (min_le_right _ _))
        ((hB₁n.trans_le (min_le_left _ _)).trans hlt) ((hB₂n.trans_le (min_le_left _ _)).trans hlt) g hg (by
          funext cb
          rw [zoneV0_one]
          simp only [gaugeLayerData, retainedBackgroundMovedData, Pi.one_apply, mul_one]
          exact hrel cb)
      show -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c (dataL hG _ B₂)) =
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c (dataL hG _ B₁))
      rw [h]
    -- the complex invariance
    set s := 2 * ci * mn with hsd
    have hs0 : 0 < s := by positivity
    have hsG' : s ≤ sG := by
      have h1 : ci * mn ≤ ci := by nlinarith
      linarith
    have hs1536 : 1536 * s ≤ 1 := by linarith
    have hsρ : 6 * s < ρ := lt_min (by nlinarith) (by
      have h1 : ci * mn ≤ ci := by nlinarith
      nlinarith)
    refine complex_inv_of_real hGc hG _ (nfW c T.E βj (Sum.inr ⟨z, hz⟩)) hs0 hs1536 hsρ hsG'
      (fun lam' B' hl' hB' s' hs'0 hs'G hls' hBs' cb => hTR _ lam' B' hl' hB' s' hs'0 hs'G hls' hBs' cb)
      (fun B' hB' => (hAn B' (hB'.trans_le (min_le_left _ _))).1) hReal lam B (by rw [hsd]; linarith)
      (by rw [hsd]; linarith) W hW

end RetainedSmallField
end CoreLean

end
