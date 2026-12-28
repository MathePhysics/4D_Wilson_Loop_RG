module

public import CoreLean.LAPairTermsCongr
public import CoreLean.LAPairRepCongr
public import CoreLean.SecondEntry12

@[expose] public section

/-! # The first three terms at the quadruples of two pairs with one restriction to `Y`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the value "depends on this restriction only, not on `Z`". For
the first three terms of `eq:potential-pair` at the quadruples `q₁`, `q₁'` of representatives of two pairs (on `Z` and on
`Z'`) whose restrictions to `Y` agree, the two quadruples agree near `Y` in their configurations only. We pass through
the quadruple `Φ* = (q₁'.U, q₁.K, q₁.ψ, q₁.p)`: it agrees with `q₁` near `Y`, so the first three terms at `Φ*` and at
`q₁` agree by the locality of `lem:remainder-local`(ii) and of the terms of the constituents (`hVg`, `hVJ`, `hcons`,
given here); and it has the configuration of `q₁'`, its second entry agreeing with that of `q₁'` at the interior bonds
of a set `W ⊃ Y`, so the first three terms at `Φ*` and at `q₁'` agree by `lem:second-entry` (`VpairQ_congr_rep`).
* `VpairQ_two_step`. -/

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

/-- **The first three terms at the quadruples of two pairs with one restriction to `Y`** (see the module
documentation). -/
theorem VpairQ_two_step {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (q₁ q₁' : Quad (TT) N) (qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₁' Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    (hOk' : VOk G q₁') (hKs : ∀ μ ν x, q₁.K ν μ x = -q₁.K μ ν x)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW 𝔔 Wa (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N))
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa q₁')
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      q₁'.J μ x = (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N).J μ x)
    (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y → enl (S := TT) q (r + 9) ⊆ W)
    (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (hKf : ∀ i ∈ K₁₂, Cc i ⊆ Y → Kf₁' i = Kf₁ i)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
      (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N) Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) q₁ Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N) Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) q₁ Y A)
    (hcons : ∀ i ∈ K₁₂, Cc i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g
        (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N) (Kf₁ i) (Y \ Cc i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g q₁ (Kf₁ i) (Y \ Cc i) A) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁' qY K₁₂ K₃ Cc Kf₁' Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  have hOkS : VOk G (⟨q₁'.U, q₁.K, q₁.ψ, q₁.p⟩ : Quad (TT) N) := ⟨hOk'.1, hKs⟩
  refine (VpairQ_congr_rep S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g qY hOkS hOk' rfl hadmS
    hadm' hJ K₁₂ K₃ hdisj Cc Kf₁ Kf₁' Kf₃ Y hYW hYWa hKf A AT).trans ?_
  exact VpairQ_congr_terms S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qY K₁₂ K₃ hdisj Cc Kf₁ Kf₁
    Kf₃ Y A AT hVg hVJ hcons

end RetainedUnit
end CoreLean
