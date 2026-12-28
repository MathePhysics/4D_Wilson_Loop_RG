module

public import CoreLean.LAPairPotential

@[expose] public section

/-! # The potential at a pair at two quadruples `q₁` with the same first three terms

`VpairQ_congr_terms`: the potential `eq:potential-pair` at two quadruples `q₁`, `q₁'` (with one critical quadruple, one
family of functions of the third kind, and one transported function) takes the same value when `V_g`, `V_J`, and the
terms of the constituents of the first two kinds with centres in `Y` do, the two kinds of constituents being disjoint.
`VpairQ_congr_q1` is the case of one configuration, where `V_J` agrees by its definition; for two quadruples which agree
near `Y` only, `V_J` agrees by the locality of `lem:remainder-local`(ii).
* `VpairQ_congr_terms`, `VpairQ_congr_terms_A` (the first three terms at two functions `A`, `A'`, the fourth at one
  transported function). -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The potential at a pair at two quadruples `q₁` with the same first three terms** (see the module documentation). -/
theorem VpairQ_congr_terms {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {q₁ q₁' : Quad (TT) N} (qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₁' Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁' Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁' Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A)
    (hcons : ∀ i ∈ K₁₂, Cc i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁' (Kf₁' i) (Y \ Cc i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) (Y \ Cc i) A) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁' qY K₁₂ K₃ Cc Kf₁' Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  unfold VpairQ Vcons
  rw [hVg, hVJ]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi₁, hiY⟩ := Finset.mem_filter.1 hi
    simp only [if_pos hi₁]
    exact hcons i hi₁ hiY
  · refine Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun i hi => ?_
    have hi₃ := (Finset.mem_filter.1 hi).1
    simp only [if_neg (hdisj i hi₃)]

/-- **The potential at a pair at two quadruples `q₁` and two functions `A` with the same first three terms** (see the
module documentation). -/
theorem VpairQ_congr_terms_A {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {q₁ q₁' : Quad (TT) N} (qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₁' Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A A' AT : Form1 N (nn (hS S) S.mT S.k n))
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁' Y A' =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁' Y A' =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A)
    (hcons : ∀ i ∈ K₁₂, Cc i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁' (Kf₁' i) (Y \ Cc i) A' =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) (Y \ Cc i) A) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁' qY K₁₂ K₃ Cc Kf₁' Kf₃ Y A' AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  unfold VpairQ Vcons
  rw [hVg, hVJ]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi₁, hiY⟩ := Finset.mem_filter.1 hi
    simp only [if_pos hi₁]
    exact hcons i hi₁ hiY
  · refine Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun i hi => ?_
    have hi₃ := (Finset.mem_filter.1 hi).1
    simp only [if_neg (hdisj i hi₃)]

end RetainedUnit
end CoreLean
