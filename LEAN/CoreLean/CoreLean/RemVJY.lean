module

public import CoreLean.RemJacY
public import CoreLean.RemVQuadDef
public import CoreLean.RemT2Family

@[expose] public section

/-! # `𝐕_J(Y)` is holomorphic at the quadruples admissible on `Y`

`lem:remainder-local`(ii) for `𝐕_J(Y; Φ, A) = Σ_{c: Y_c = Y}J_c + Σ_{b: Y_b = Y}J_b` at the quadruples of a family
`Quad.move U (v + φw)`: if the set `Y_s` contains the sites within `½Ma_n` of the points of the terms with the union
`Y` (F599) and the quadruple at `w₀` is admissible on `Y_s`, every term is holomorphic in `(w, A)` at `(w₀, A₀)`
(`jacC_Y`, `jacB_Y`), and so is the sum (`VJ_family_analyticAt`; `VJQ_Y`).
* `VJQ_Y`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **`𝐕_J(Y)` at the quadruples of a family is holomorphic in `(w, A)`** at `(w₀, A₀)` if the quadruple at `w₀` is
admissible on a set containing the sites within `½Ma_n` of the points of the terms with the union `Y`. -/
theorem VJQ_Y {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ rd Cd : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < rd ∧ 0 ≤ Cd ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ) (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
          Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ c ∈ cset, Yr (Sum.inl c) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n (cb (hS S) S.mT S.k n c).2) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys) →
      (∀ b ∈ bset, Yr (Sum.inr b) = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n b.2) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys) →
      ∀ (w₀ : W), Admissible hD RW 𝔔 Ys (Quad.move U (v + φ w₀)) →
      ∀ (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      2 * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖) < a7 (hS S) rM →
      2 * detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
        ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖))) ≤ 1 →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖) ^ 2) < rd →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
      ‖VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U (v + φ w₀)) Y A₀‖ ≤
        ((cset.disjSum bset).filter (fun r => Yr r = Y)).card *
          (3 / 2 * (detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
            ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖)))) +
          Cd * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖) ^ 2))) := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HC⟩ := jacC_Y G hG hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, rd, Cd₂, hc₂, hCb₂, hrd, hCd₂, HB⟩ := jacB_Y G hG hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb₁, Cb₂, rd, Cd₂, lt_min hc₁ hc₂, hCb₁, hCb₂, hrd, hCd₂, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v W _ _ φ cset bset hcO hbO g Yr Y Ys
    hballC hballB w₀ hadm A₀ hA1 hdet hA2 hAd
  have h𝔔1 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔2 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔 q hx)
  -- every term: holomorphic, and bounded by the sum of the two bounds
  set B₁ := 3 / 2 * (detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
    ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A₀‖)))) with hB₁
  set B₂ := Cd₂ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖ +
    2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A₀‖) ^ 2)) with hB₂
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hB₁0 : 0 ≤ B₁ := by have := (detK_pos hG).le; positivity
  have hB₂0 : 0 ≤ B₂ := by positivity
  have hterm : ∀ r ∈ (cset.disjSum bset).filter (fun r => Yr r = Y),
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        jacRW hG cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) g r p.2) (w₀, A₀) ∧
      ‖jacRW hG cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) g r A₀‖ ≤ B₁ + B₂ := by
    intro r hr
    obtain ⟨hrR, hrY⟩ := Finset.mem_filter.1 hr
    rcases r with c | b
    · have hc : c ∈ cset := Finset.inl_mem_disjSum.1 hrR
      have hYs : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
          dist ((walkSeq S n mw hmw hC).ef z)
            ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩))) <
            ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
        intro z hz
        have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)) =
            levelPoint S n (cb (hS S) S.mT S.k n c).2 :=
          LayerBump.ef_initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)
        rw [e] at hz
        exact hballC c hc hrY z hz
      have H := HC S hSh hn mw hmw hC hD hlev hML hR8 h22 𝔔 h𝔔1 U v φ cset bset hcO c hc Ys hYs w₀ hadm g A₀ hA1 hdet
      exact ⟨H.1, H.2.trans (le_add_of_nonneg_right hB₂0)⟩
    · have hb : b ∈ bset := Finset.inr_mem_disjSum.1 hrR
      have hYs : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
          dist ((walkSeq S n mw hmw hC).ef z)
            ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb)))) <
            ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
        intro z hz
        have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb))) =
            levelPoint S n b.2 :=
          LayerBump.ef_initialFine (oldSeq S n) (lbOf hn b (hbO b hb))
        rw [e] at hz
        exact hballB b hb hrY z hz
      have H := HB S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW) 𝔔 h𝔔2 U v φ cset bset hcO b (hbO b hb) Ys
        hYs w₀ hadm g A₀ hA2 hAd
      exact ⟨H.1, H.2.trans (le_add_of_nonneg_left hB₁0)⟩
  refine ⟨?_, ?_⟩
  · unfold VJQ
    exact VJ_family_analyticAt (cset.disjSum bset) Yr
      (fun w r A => jacRW hG cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) g r A) Y w₀ A₀
      (fun r hr => (hterm r hr).1)
  · unfold VJQ VJ
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul ((cset.disjSum bset).filter (fun r => Yr r = Y))
      (fun r => ‖jacRW hG cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) g r A₀‖) (B₁ + B₂)
      (fun r hr => (hterm r hr).2)
    rwa [nsmul_eq_mul] at this

end WalkFamilies
end CoreLean
