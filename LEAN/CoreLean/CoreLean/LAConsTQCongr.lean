module

public import CoreLean.LAField

@[expose] public section

/-! # The terms of a constituent read its function at the lift of their set only

`consTQ(σ)` is the term of the lift `σ'` of `σ` of the function `f_𝔠 = 𝖪(𝓗°)` of that lift (`cubeTQ`, `liftT`). So two
quadruples and two functions give the same term at `σ` as soon as the functions `f_𝔠` agree at the lift of `σ`
(`cubeTQ_congr_lift`, `consTQ_congr`).
* `cubeTQ_congr_lift`, `consTQ_congr`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The term of a lift reads the function at the lift only.** -/
theorem cubeTQ_congr_lift {β : Type*} [DecidableEq β] {W : Type*} (σ₀ : Finset β) (P : Finset σ₀ → Prop)
    [DecidablePred P] (l : List σ₀) (FQ FQ' : Finset σ₀ → W → (σ₀ → ℂ) → ℂ) (σ : Finset β) (A : W)
    (h : σ ⊆ σ₀ → FQ' (liftF σ₀ σ) A = FQ (liftF σ₀ σ) A) :
    cubeTQ σ₀ P l FQ' σ A = cubeTQ σ₀ P l FQ σ A := by
  unfold cubeTQ liftT
  split_ifs with hσ
  · simp only [h hσ.1]
  · rfl

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The terms of a constituent at two quadruples and two functions** which agree at the field of the lift. -/
theorem consTQ_congr {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {Φ Φ' : Quad (TT) N} {K K' : Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n))
    (h : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ s,
      K' (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF _ σ) cset bset rM g Φ' A s) =
        K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF _ σ) cset bset rM g Φ A s)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ' K' σ A =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ A := by
  unfold consTQ
  exact cubeTQ_congr_lift _ _ _ _ _ σ A fun hσ => funext fun s => h hσ s

end RetainedUnit
end CoreLean
