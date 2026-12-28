module

public import CoreLean.LAPairPotential

@[expose] public section

/-! # The four terms of the potential at a pair

BALABAN_CORE.tex, proof of `prop:localised-action`, `eq:potential-pair`:
`𝐕(Y; (𝐔, 𝐉), A) = 𝐕_g(Y; A) + 𝐕_J(Y; A) + Σ'_𝔠 f_{𝔠,Y}(A) + Σ_□ Σ_{Y₀ : Y₀^{∼2} = Y} f_{□,Y₀}(A^T)`. When the
constituents of the first two kinds and those of the third kind are disjoint, `VpairQ` is the sum of the four terms, the
third formed at `q₁` and `A` with the functions `Kf₁`, the fourth at `q^Y` and `A^T` with `Kf₃` (`VpairQ_split`).
* `VpairQ_split`. -/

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

/-- **The potential at a pair is the sum of its four terms** (see the module documentation). -/
theorem VpairQ_split {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q₁ qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (hdisj : Disjoint K₁₂ K₃)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A +
        VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A +
        (∑ k ∈ K₁₂.filter (fun k => Cc k ⊆ Y),
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc k) cset bset rM g q₁ (Kf₁ k) (Y \ Cc k) A) +
        ∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
            (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
          ∑ k ∈ K₃.filter (fun k => Cc k ⊆ Y₀),
            consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc k) cset bset rM g qY (Kf₃ k) (Y₀ \ Cc k) AT := by
  unfold VpairQ Vcons
  rw [← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only []
    rw [if_pos (Finset.mem_filter.1 hk).1]
  · refine Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun k hk => ?_
    simp only []
    rw [if_neg (Finset.disjoint_right.1 hdisj (Finset.mem_filter.1 hk).1)]

end RetainedUnit
end CoreLean
