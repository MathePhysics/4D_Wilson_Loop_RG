module

public import CoreLean.LAIII39
public import CoreLean.PairTerms3
public import CoreLean.LAIIFC22

@[expose] public section

/-! # `prop:localised-action`(iii) at a pair: the hypotheses on a constituent from the holomorphy at the lifts

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials", at the restrictions of (ii): the
holomorphy of `f_𝔠(s) = 𝖪_𝔠(𝓗°(s))` is proved in (ii) at the fields `𝓗°` of the lift `σ' ⊂ σ₀` of `σ = Y ∖ Ĉ`
(`consKfP_analyticAt_F12`, `critKf_analyticAt_F3`), for all parameters on `σ₀` of the radius `e^{κ₁}`. `ConsGoodAt` at
`σ` with `C_S = 𝕋` follows: `σ` is the set of its lift (`finT_liftF`), a parameter on `σ` extends by `0` to `σ₀`
(`liftExt`, `norm_liftExt_lt`), and the field of the lift at the extension is the field at the parameter
(`restrLift_liftExt`).
* `consGoodAt_of_fieldQ`. -/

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

/-- **`ConsGoodAt` from the holomorphy at the fields of the lift** (see the module documentation). -/
theorem consGoodAt_of_fieldQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    {σ : Finset (Tor (ellT (TT).L (TT).mT))} (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hA : ∀ p : centreSigma0 S n mw hmw' hC hmn C → ℂ, (∀ c, ‖p c‖ < Real.exp κ₁) →
      AnalyticAt ℂ K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C
        (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g Φ A p)) :
    ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g Φ A κ₁ C K σ := by
  have hu : ∀ X : Form1 N (SequenceAverages.N0 (TT)), formP (S := TT) Set.univ X = X := fun X =>
    funext fun _ => funext fun _ => if_pos (Set.mem_univ _)
  rw [← GridMaps.finT_liftF (T := TT) hσ]
  generalize liftF (centreSigma0 S n mw hmw' hC hmn C) σ = σ' at hA ⊢
  refine ⟨Set.univ, fun X => by rw [hu], fun t ht => ?_⟩
  have h := hA (liftExt σ' t) (norm_liftExt_lt σ' (Real.exp_pos _) ht)
  unfold fieldQ at h
  rw [restrLift_liftExt] at h
  rw [hu, hu]
  exact h

end RetainedUnit
end CoreLean

end
