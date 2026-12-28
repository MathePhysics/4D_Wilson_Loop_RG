module

public import CoreLean.BGA5
public import CoreLean.LAConsTQCongr
public import CoreLean.LAPairPotential
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.LAVgCongr
public import CoreLean.LAFieldRepCongr

@[expose] public section

/-! # The first three terms of the potential at a pair do not depend on the real part or the forms

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "The first three terms of
`eq:potential-pair` are formed from the pair and from `A` on `Y` through the quadruple `q₁`, and they do not depend on
the real part and the forms, by the step on the quadruples and since the terms `𝐄^{(j)}` are functions of the pair".
`VpairQ_congr_rep`: at two quadruples `q₁`, `q₁'` with the same configuration, both admissible on a set `Wa` and with
currents which agree at the interior bonds of a set `W`, both sets containing the sites of the cubes of `Y`, for families
with the property `SEProper` of `lem:second-entry`, and with the same functions of the constituents of the first two kinds
with centres in `Y`, the potentials at the pair agree. The fields with parameters which enter the gauge-fixing part and
the terms of these constituents have their parameters in cubes of `Y` (`VgQ_congr`, `consTQ_congr`), and they agree
there (`paramField_rep_congr`).
* `ysigma_sub_centre`, `VpairQ_congr_rep`. -/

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

section Rep

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Y(σ)` lies in the cubes of `Y`** when the centre and `σ` are cells of `Y`. -/
theorem ysigma_sub_centre {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hYc : Yc ⊆ centreYc S n mw hmw' hC Y) (hσ : σ ⊆ Y) :
    YSigma (S := TT) S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      (TT).ef ⁻¹' centreYc S n mw hmw' hC Y := by
  intro x hx
  rcases hx with hx | hx
  · exact hYc hx
  · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hσ hc, hxc⟩

/-- **The first three terms of the potential at a pair at two quadruples of one pair** (see the module
documentation). -/
theorem VpairQ_congr_rep {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) {q₁ q₁' : Quad (TT) N} (qY : Quad (TT) N) (hOk : Ok q₁) (hOk' : Ok q₁') (hU : q₁'.U = q₁.U)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))} (hadm : WalkFamilies.Admissible hD RW 𝔔 Wa q₁)
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa q₁') (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x → q₁'.J μ x = q₁.J μ x)
    {ι : Type*} (K₁₂ K₃ : Finset ι) (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₁' Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y → enl (S := TT) q (r + 9) ⊆ W)
    (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (hKf : ∀ i ∈ K₁₂, Cc i ⊆ Y → Kf₁' i = Kf₁ i) (A AT : Form1 N (nn (hS S) S.mT S.k n)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁' qY K₁₂ K₃ Cc Kf₁' Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  have hrows : ∀ A, rowsQ S n mw hmw' hC hG cset bset rM g q₁' A = rowsQ S n mw hmw' hC hG cset bset rM g q₁ A :=
    fun A => by unfold rowsQ; rw [hU]
  -- the fields with parameters in cubes of `Y`
  have hPF : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Yc ⊆ centreYc S n mw hmw' hC Y → σ ⊆ Y → ∀ (t : σ → ℂ)
      (𝔟 : retainedTripleSetRows (ZSigma hD S.mM n Yc σ) → Mat),
      paramField hG S.mM n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) q₁' 𝔟 =
        paramField hG S.mM n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) q₁ 𝔟 := fun Yc σ hYc hσ t 𝔟 =>
    paramField_rep_congr hG hM3 hmn Yc σ hSEH hSE0 hSET a₃ a₅ t hOk hOk' hU
      (fun q r hq hr h => hYW q r hq hr (h.trans (ysigma_sub_centre S n mw hmw' hC hYc hσ))) ((ysigma_sub_centre S n mw hmw' hC hYc hσ).trans hYWa)
      hadm hadm' hJ 𝔟
  refine VpairQ_congr_q1 S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qY K₁₂ K₃ hdisj Cc
    Kf₁ Kf₁' Kf₃ Y A AT hU ?_ ?_
  · -- the gauge-fixing part
    refine VgQ_congr S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) hU Y
      (fun k hk σ' hσ' A s => ?_) A
    have hYc : stepYc S n mw hmw' hC k ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨c, hk hc, hxc⟩
    unfold cubeFQ
    rw [hU, hrows, hPF _ _ hYc hσ' _ _, hPF _ _ hYc hσ' _ _]
  · -- the terms of the constituents of the first two kinds
    intro i hi hCi
    refine consTQ_congr S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g (Y \ Cc i) A
      fun hσ s => ?_
    have hYc : centreYc S n mw hmw' hC (Cc i) ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨c, hCi hc, hxc⟩
    have hsub : finT (liftF (centreSigma0 S n mw hmw' hC hmn (Cc i)) (Y \ Cc i)) ⊆ Y := by
      unfold finT
      rw [map_liftF hσ]
      exact Finset.sdiff_subset
    rw [hKf i hi hCi]
    unfold fieldQ
    rw [hrows, hPF _ _ hYc hsub _ _, hPF _ _ hYc hsub _ _]

end Rep

end RetainedUnit
end CoreLean
