module

public import CoreLean.LAVcons
public import CoreLean.RemUnions
public import CoreLean.RetainedUnitEnergyLocal

@[expose] public section

/-! # The potential at a pair

BALABAN_CORE.tex, proof of `prop:localised-action`, `eq:potential-pair`: for a representative as in (ii) and
`Y^∼ ⊂ Z`,
`𝐕(Y; (𝐔, 𝐉), A) ≔ 𝐕_g(Y; A) + 𝐕_J(Y; A) + Σ'_𝔠 f_{𝔠,Y}(A) + Σ_□ Σ_{Y₀ : Y₀^{∼2} = Y} f_{□,Y₀}(A^T)`, "where the
first three terms are formed at the quadruple `q₁` of the pair and at `a = A`, and the fourth at the quadruple of the
critical pair `q^Y` and at `a = A^T`". `VpairQ`: this sum, with the gauge-fixing and Jacobian terms `VgQ`, `VJQ` at `q₁`
(with the unions `yUnion`, `rUnion` of `lem:remainder-local`), the terms of the constituents of the first two kinds
(`K₁₂`, with the functions `Kf₁` at the pair of `q₁`) at `q₁` and `A`, and those of the third kind (`K₃`, with the
functions `Kf₃` at the critical pair) at `q^Y` and `A^T`, regrouped as in `Vcons`. `coarseTransport`:
`A^T(b) = Ad_{T(b₋)}A(b)` for the bonds of `T^{(n)}` (`def:domain-pair`(iv) in the reading of `lem:domain-pair`), the
first end `b₋` a site of `T^{(n)}` seen as a site of `T^{(0)}` (`upTo`). `VpairQ_same`: at one quadruple, one function
`A = A^T` and one family of functions, `VpairQ` is `VgQ + VJQ + VconsQ`.
* `coarseTransport`, `VpairQ`, `VpairQ_same`, `VpairQ_congr_q1`. -/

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

/-- **The transported function `A^T(b) = Ad_{T(b₋)}A(b)`** on the bonds of `T^{(n)}`. -/
def coarseTransport (h m k n : ℕ) (Tr : Site (nn h m k 0) → Matˣ) (A : Form1 N (nn h m k n)) :
    Form1 N (nn h m k n) :=
  fun μ y => Ad (Tr (upTo h m k n y)) (A μ y)

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The potential at a pair** `eq:potential-pair` (see the module documentation). -/
def VpairQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q₁ qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A +
    VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A +
    Vcons (lat_piSide_finite (S := TT) hmn).toFinset K₁₂ K₃ Cc (enl2Cells S n mw hmw' hC hmn)
      (fun i σ => if i ∈ K₁₂ then
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) σ A
        else consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qY (Kf₃ i) σ AT) Y

/-- **At one quadruple, one function and one family, the potential at the pair is `VgQ + VJQ + VconsQ`.** -/
theorem VpairQ_same {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q q K₁₂ K₃ Cc Kf Kf Y A A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q Y A +
        VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q Y A +
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q K₁₂ K₃ Cc Kf Y A := by
  unfold VpairQ VconsQ
  simp only [ite_self]

/-- **The potential at a pair at two quadruples `q₁`** with the same configuration, the same gauge-fixing part, and the
same terms of the constituents of the first two kinds inside `Y`, the two kinds of constituents being disjoint. -/
theorem VpairQ_congr_q1 {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n)) (hU : q₁'.U = q₁.U)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁' Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A)
    (hcons : ∀ i ∈ K₁₂, Cc i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁' (Kf₁' i) (Y \ Cc i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) (Y \ Cc i) A) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁' qY K₁₂ K₃ Cc Kf₁' Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  have hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁' Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A := by
    unfold VJQ; rw [hU]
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
