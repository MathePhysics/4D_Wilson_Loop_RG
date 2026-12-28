module

public import CoreLean.LAFourthTermLoc
public import CoreLean.LAPairPotential

@[expose] public section

/-! # The potential at a pair in its fourth term

BALABAN_CORE.tex, `eq:potential-pair`: the fourth term is formed at the quadruple of the critical pair `q^Y`, with the
functions of the constituents of the third kind and the transported function `A^T`. `VpairQ_congr_qY`: if the terms
`f_{□,Y₀}` agree at two such data for every connected union `Y₀` with `Y₀^{∼2} = Y` and every constituent of the third
kind with its centre in `Y₀`, the potentials agree.
* `VpairQ_congr_qY`. -/

open scoped Classical Matrix.Norms.L2Operator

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

/-- **The potential at a pair at two data of the fourth term** whose terms agree. -/
theorem VpairQ_congr_qY {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q₁ : Quad (TT) N) {qY qY' : Quad (TT) N} {ι : Type*} (K₁₂ K₃ : Finset ι)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    {Kf₃ Kf₃' : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n))
    {AT AT' : Form1 N (nn (hS S) S.mT S.k n)}
    (hcons : ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → ∀ i ∈ K₃, i ∉ K₁₂ → Cc i ⊆ Y₀ →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qY' (Kf₃' i) (Y₀ \ Cc i) AT' =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qY (Kf₃ i) (Y₀ \ Cc i) AT) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY' K₁₂ K₃ Cc Kf₁ Kf₃' Y A AT' =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  unfold VpairQ Vcons
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [if_pos (Finset.mem_filter.1 hi).1]
  · refine Finset.sum_congr rfl fun Y₀ hY₀ => Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hY₀p, hY₀e⟩ := Finset.mem_filter.1 hY₀
    obtain ⟨hi₃, hiY⟩ := Finset.mem_filter.1 hi
    by_cases h₁ : i ∈ K₁₂
    · simp only [if_pos h₁]
    · simp only [if_neg h₁]
      exact hcons Y₀ (Finset.mem_powerset.1 hY₀p) hY₀e i hi₃ h₁ hiY

end RetainedUnit
end CoreLean
