module

public import CoreLean.RemVJGauge
public import CoreLean.RemVJLocal

@[expose] public section

/-! # `𝐕_J(Y)` at a quadruple which agrees on `Y` with a gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance of the first term: "invariant by Lemma
`lem:remainder-local`(ii)". At a quadruple `Φ'` whose configuration agrees on the sites of the cubes of `Y` with that of
the transform `(Quad.move U v)^u` by `u` with values in `G`, and at `Ad_uA`, `𝐕_J(Y)` takes its value at
`Quad.move U v` and `A`: by the locality of `𝐕_J` (`VJQ_local`) the value at `Φ'` is that at the transform, and by the
invariance (`VJQ_gauge`) that at `Quad.move U v`.
* `VJQ_gauge_loc`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **`𝐕_J(Y)` at a quadruple which agrees on `Y` with a gauge transform** (see the module documentation). -/
theorem VJQ_gauge_loc {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM → 3 * S.L ≤ S.L ^ mw →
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
        (Ys : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) (hYs : Ys = ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c))),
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
      ∀ Φ' : Quad (walkSeq S n mw hmw hC) N, (∀ κ x, x ∈ Ys ∩ walkZone hD RW → x + unit _ κ ∈ Ys ∩ walkZone hD RW → Φ'.U κ x = ((Quad.move U v).gauge u).U κ x) →
      VJQ S n mw hmw hC hG cset bset rM g Yr Φ' Y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        VJQ S n mw hmw hC hG cset bset rM g Yr (Quad.move U v) Y A := by
  obtain ⟨c, Cb₁, Cb₂, hc, hCb₁, hCb₂, H⟩ := VJQ_gauge G hG hGc hconn hN h h28 rM hrM
  refine ⟨c, Cb₁, Cb₂, hc, hCb₁, hCb₂, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 h3L RW 𝔔 h𝔔 U v u hu cset bset hcO hbO g Yr Y Ys hYs
    hYc hYb hadm hadmu A hA hA1 hA2 Φ' hΦ'
  subst hYs
  rw [VJQ_local mw hmw hC hn hlev hD h3L hR8 h22 hG cset bset hcO hbO rM g Yr Y hYc hYb Φ' ((Quad.move U v).gauge u) hΦ'
    _ _ (fun _ _ _ _ => rfl)]
  exact H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 𝔔 h𝔔 U v u hu cset bset hcO hbO g Yr Y _ hYc hYb hadm hadmu A hA
    hA1 hA2

end WalkFamilies
end CoreLean
