module

public import CoreLean.LAPairRepCongr

@[expose] public section

/-! # The term of a constituent at two quadruples with one configuration and one second entry

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the background: "The quadruple of `q^Y` and `q_b` therefore have
the same configuration on `Y₀` and the same second entry at its interior bonds". The term `f_{𝔠,σ}` of a constituent
with centre `C` and the cubes `σ` in `Y` is formed from the field `𝓗°` of the parameters in the cubes of `Y` and from
the rows `𝔟`, which read the configuration only: at two quadruples with one configuration whose second entries agree at
the interior bonds of a set `W` containing the cubes of `Y`, both admissible there, the fields agree by
`lem:second-entry` (`paramField_rep_congr`), and so do the terms (`consTQ_congr_rep`, the step of `VpairQ_congr_rep` on the
constituents, for one term).
* `consTQ_congr_rep`. -/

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

/-- **The term of a constituent at two quadruples with one configuration and one second entry** (see the module
documentation). -/
theorem consTQ_congr_rep {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)} {Ok : Quad (TT) N → Prop}
    (hSEH : GridMaps.SEProper 𝔔 Ok ωH KH) (hSE0 : GridMaps.SEProper 𝔔 Ok ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 Ok ωT KT) (hM3 : 3 ≤ (TT).mM)
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {q₁ q₁' : Quad (TT) N} (hOk : Ok q₁) (hOk' : Ok q₁') (hU : q₁'.U = q₁.U)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))} (hadm : WalkFamilies.Admissible hD RW 𝔔 Wa q₁)
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa q₁')
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → q₁'.J μ x = q₁.J μ x)
    (Y C σ : Finset (Tor (ellT (TT).L (TT).mT))) (hCY : C ⊆ Y) (hσY : σ ⊆ Y)
    (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y → enl (S := TT) q (r + 9) ⊆ W)
    (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g q₁' K σ A =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g q₁ K σ A := by
  have hrows : ∀ A, rowsQ S n mw hmw' hC hG cset bset rM g q₁' A = rowsQ S n mw hmw' hC hG cset bset rM g q₁ A :=
    fun A => by unfold rowsQ; rw [hU]
  have hPF : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Yc ⊆ centreYc S n mw hmw' hC Y → σ ⊆ Y → ∀ (t : σ → ℂ)
      (𝔟 : retainedTripleSetRows (ZSigma hD S.mM n Yc σ) → Mat),
      paramField hG S.mM n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) q₁' 𝔟 =
        paramField hG S.mM n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) q₁ 𝔟 := fun Yc σ hYc hσ t 𝔟 =>
    paramField_rep_congr hG hM3 hmn Yc σ hSEH hSE0 hSET a₃ a₅ t hOk hOk' hU
      (fun q r hq hr h => hYW q r hq hr (h.trans (ysigma_sub_centre S n mw hmw' hC hYc hσ))) ((ysigma_sub_centre S n mw hmw' hC hYc hσ).trans hYWa)
      hadm hadm' hJ 𝔟
  refine consTQ_congr S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g σ A fun hσ s => ?_
  have hYc : centreYc S n mw hmw' hC C ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hCY hc, hxc⟩
  have hsub : finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) ⊆ Y := by
    unfold finT
    rw [map_liftF hσ]
    exact hσY
  unfold fieldQ
  rw [hrows, hPF _ _ hYc hsub _ _, hPF _ _ hYc hsub _ _]

end RetainedUnit
end CoreLean
