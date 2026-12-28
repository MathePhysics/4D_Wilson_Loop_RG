module

public import CoreLean.LAField
public import CoreLean.LAIII39
public import CoreLean.LAIIFC22

@[expose] public section

/-! # A property at the fields of the lifts holds at the fields with parameters

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": the properties of
`f_𝔠(s) = 𝖪_𝔠(𝓗°(s))` (holomorphy, continuity in a parameter) are proved in (ii) at the fields `𝓗°` of the lift
`σ' ⊂ σ₀` of `σ = Y ∖ Ĉ`, for all parameters on `σ₀` of the radius `e^{κ₁}`. A property of the fields so proved holds
at the field with a parameter on `σ` of this radius: `σ` is the set of its lift (`finT_liftF`), a parameter on `σ`
extends by `0` to `σ₀` (`liftExt`, `norm_liftExt_lt`), and the field of the lift at the extension is the field at the
parameter (`restrLift_liftExt`). This is the argument of `consGoodAt_of_fieldQ` for an arbitrary property.
* `forall_field_of_fieldQ`. -/

open Set Filter Topology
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

/-- **A property at the fields of the lift holds at the fields with parameters** (see the module documentation). -/
theorem forall_field_of_fieldQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (κ₁ : ℝ)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (Pr : Form1 N (SequenceAverages.N0 (TT)) → Prop)
    {σ : Finset (Tor (ellT (TT).L (TT).mT))} (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hA : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ c, ‖p c‖ < Real.exp κ₁) →
      Pr (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C
        (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g Φ A p)) :
    ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
      Pr ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val) := by
  rw [← GridMaps.finT_liftF (T := TT) hσ]
  generalize liftF (centreSigma0 S n mw hmw' hC hmn C) σ = σ' at hA ⊢
  intro t ht
  have h := hA (liftExt σ' t) (norm_liftExt_lt σ' (Real.exp_pos _) ht)
  unfold fieldQ at h
  rw [restrLift_liftExt] at h
  exact h

end RetainedUnit
end CoreLean

end
