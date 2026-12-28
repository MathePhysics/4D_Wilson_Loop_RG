module

public import CoreLean.LAPairPotential
public import CoreLean.LAVconsHolo

@[expose] public section

/-! # The potential at a pair is holomorphic if its terms are

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "All the functions from which the four terms are
formed are holomorphic in these and in `a`". `VpairQ_analyticAt_of_terms`: along a family of the data of
`eq:potential-pair` (the quadruples `q₁`, `q^Y`, the functions `Kf₁`, `Kf₃` of the constituents, the transported function
`A^T`), all depending on a parameter `p`, the potential is holomorphic in `p` as soon as `V_g`, `V_J`, and the terms of the
constituents which enter it at `Y` are.
* `VpairQ_analyticAt_of_terms`. -/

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

/-- **The potential at a pair along a family of its data is holomorphic if its terms are** (see the module
documentation). -/
theorem VpairQ_analyticAt_of_terms {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (q₁ qY : P → Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ Kf₃ : P → ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : P → Form1 N (nn (hS S) S.mT S.k n)) {p₀ : P}
    (hVg : AnalyticAt ℂ (fun p => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
      (q₁ p) Y (A p)) p₀)
    (hVJ : AnalyticAt ℂ (fun p => VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (q₁ p) Y (A p)) p₀)
    (h₁₂ : ∀ i ∈ K₁₂, Cc i ⊆ Y → AnalyticAt ℂ (fun p => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i)
      cset bset rM g (q₁ p) (Kf₁ p i) (Y \ Cc i) (A p)) p₀)
    (h₃ : ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      ∀ i ∈ K₃, Cc i ⊆ Y₀ →
        AnalyticAt ℂ (fun p => if i ∈ K₁₂ then
            consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (q₁ p) (Kf₁ p i) (Y₀ \ Cc i) (A p)
          else consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (qY p) (Kf₃ p i)
            (Y₀ \ Cc i) (AT p)) p₀) :
    AnalyticAt ℂ (fun p => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (q₁ p) (qY p) K₁₂ K₃ Cc
      (Kf₁ p) (Kf₃ p) Y (A p) (AT p)) p₀ := by
  unfold VpairQ
  refine (hVg.add hVJ).add (Vcons_family_analyticAt _ K₁₂ K₃ Cc _ _ Y (fun i hi hC' => ?_) h₃)
  simp only [if_pos hi]
  exact h₁₂ i hi hC'

end RetainedUnit
end CoreLean
