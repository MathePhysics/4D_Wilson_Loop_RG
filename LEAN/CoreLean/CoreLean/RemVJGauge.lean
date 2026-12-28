module

public import CoreLean.RemJacYGauge
public import CoreLean.RemT2Gauge
public import CoreLean.RemVJY

@[expose] public section

/-! # The invariance of `𝐕_J(Y)`

`lem:remainder-local`(ii), invariance of `𝐕_J(Y; Φ, A) = Σ_{c: Y_c = Y}J_c + Σ_{b: Y_b = Y}J_b` under a gauge
transformation `u` with values in a connected `G` (F601) which keeps the quadruple admissible on `Y_s`: every term with
the union `Y` is invariant (`jacC_Y_gauge`, `jacB_Y_gauge`), so `𝐕_J(Y; Φ^u, A^w) = 𝐕_J(Y; Φ, A)` for `A` with values in
`𝔤^c` and small `gA`, `w = u ∘ ups_n` (`VJ_gauge`; `VJQ_gauge`).
* `VJQ_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **`𝐕_J(Y)` is invariant** under a gauge transformation with values in a connected `G` which keeps the quadruple
admissible on `Y_s`, for `A` with values in `𝔤^c` and small `gA`. -/
theorem VJQ_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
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
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.carrier)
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
      Admissible hD RW 𝔔 Ys (Quad.move U v) → Admissible hD RW 𝔔 Ys ((Quad.move U v).gauge u) →
      ∀ (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * ‖(g : ℂ) • A‖ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      VJQ S n mw hmw hC hG cset bset rM g Yr ((Quad.move U v).gauge u) Y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y A := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HJc⟩ := jacC_Y_gauge G hG hGc hconn hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, hc₂, hCb₂, HJb⟩ := jacB_Y_gauge G hG hGc hconn hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb₁, Cb₂, lt_min hc₁ hc₂, hCb₁, hCb₂, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U v u hu cset bset hcO hbO g Yr Y Ys hYc hYb
    hadm hadmu A hA hA1 hA2
  have h𝔔1 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx => qSmall_mono_c (min_le_left _ _) (h𝔔 q hx)
  have h𝔔2 : ∀ q, 𝔔 q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx => qSmall_mono_c (min_le_right _ _) (h𝔔 q hx)
  unfold VJQ
  refine VJ_gauge (adFEquiv (u ∘ SFCov.ups (hS S) S.mT S.k n)) _ _ _ _ Y A fun r hr => ?_
  obtain ⟨hrR, hrY⟩ := Finset.mem_filter.1 hr
  rcases r with c | b
  · have hc : c ∈ cset := Finset.inl_mem_disjSum.1 hrR
    have hYs : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
      intro z hz
      have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)) =
          levelPoint S n (cb (hS S) S.mT S.k n c).2 := LayerBump.ef_initialFine (oldSeq S n) (lbc hn ⟨c, hcO c hc⟩)
      rw [e] at hz
      exact hYc c hc hrY z hz
    exact HJc S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW := RW) 𝔔 h𝔔1 U v u hu cset bset hcO c hc Ys
      hYs hadm hadmu g A hA hA1
  · have hb : b ∈ bset := Finset.inr_mem_disjSum.1 hrR
    have hYs : ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) ((walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb)))) <
          ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 → z ∈ Ys := by
      intro z hz
      have e : (walkSeq S n mw hmw hC).ef (LayerBump.initialFine (oldSeq S n) (lbOf hn b (hbO b hb))) = levelPoint S n b.2 :=
        LayerBump.ef_initialFine (oldSeq S n) (lbOf hn b (hbO b hb))
      rw [e] at hz
      exact hYb b hb hrY z hz
    exact HJb S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW := RW) 𝔔 h𝔔2 U v u hu cset bset hcO b (hbO b hb) Ys
      hYs hadm hadmu g A hA hA2

end WalkFamilies
end CoreLean
