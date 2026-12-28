module

public import CoreLean.LAPairQY
public import CoreLean.LAPairK3
public import CoreLean.LAPairTwoStep

@[expose] public section

/-! # The potential at the restriction of the background

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the background: "let the restriction of the background to `Z`,
with the real part `U_{n+1}` and the form `A' = 0`, be a representative of the space. The quadruples `q₁` and `q_b` on
`Y` have the same pair, so that the first three terms of `eq:potential-pair` are those of `eq:potential-background`, the
index sets being the same. [...] the fourth terms agree as well; the cubes of `𝒢_l` with `l ⩽ n` do not contribute to
the fourth term of `eq:potential-background` for `Y^∼ ⊂ Λ`".

`VpairQ_background`: the potential `eq:potential-pair` formed with a quadruple `q₁`, the critical quadruple `q_Y`, the
constituents `K₁₂` and `K₃` of the third kind, the functions `Kf₁`, `Kf₃` and the transported function `A^T` equals
`eq:potential-background` at a quadruple `q_b` with the constituents `K₁₂`, `K₃'` and one family of functions `Kf`, if
* the two sets of the third kind agree on every union `Y₀` with `Y₀^{∼2} = Y` (`hK3`; for `K₃' = consK3` and
  `K₃ = consK3top` by `consK3_top_of_sub`),
* the fourth terms agree term by term (`hcube`; `consTQ_local`, `consTQ_congr_rep` and `critK_bg2`),
* and the first three terms agree through the quadruple `Φ* = (q₁.U, q_b.K, q_b.ψ, q_b.p)` (`VpairQ_two_step`, with the
  locality equalities `hVg`, `hVJ`, `hcons` of `Φ*` and `q_b`, the second entries `hJ`, and the functions `hKf`;
  `consKfP_bg`).
The order: `VpairQ_congr_K3`, `VpairQ_congr_qY`, `VpairQ_two_step`, `VpairQ_same`.
* `VpairQ_background`. -/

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

/-- **The potential at the restriction of the background** (see the module documentation). -/
theorem VpairQ_background {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (q₁ qY qb : Quad (TT) N) {ι : Type*} (K₁₂ K₃ K₃' : Finset ι)
    (hdisj : ∀ i ∈ K₃', i ∉ K₁₂) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₃ Kf : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A AT : Form1 N (nn (hS S) S.mT S.k n))
    -- the constituents of the third kind
    (hK3 : ∀ Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset, enl2Cells S n mw hmw' hC hmn Y₀ = Y →
      K₃.filter (fun k => Cc k ⊆ Y₀) = K₃'.filter (fun k => Cc k ⊆ Y₀))
    -- the fourth terms
    (hcube : ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → ∀ i ∈ K₃', i ∉ K₁₂ → Cc i ⊆ Y₀ →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qY (Kf₃ i) (Y₀ \ Cc i) AT =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qb (Kf i) (Y₀ \ Cc i) A)
    -- the first three terms (`VpairQ_two_step`)
    (hOk' : VOk G q₁) (hKs : ∀ μ ν x, qb.K ν μ x = -qb.K μ ν x)
    {W Wa : Set (Site (SequenceAverages.N0 (TT)))}
    (hadmS : WalkFamilies.Admissible hD RW 𝔔 Wa (⟨q₁.U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N))
    (hadm' : WalkFamilies.Admissible hD RW 𝔔 Wa q₁)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) W μ x →
      q₁.J μ x = (⟨q₁.U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N).J μ x)
    (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y → enl (S := TT) q (r + 9) ⊆ W)
    (hYWa : (TT).ef ⁻¹' centreYc S n mw hmw' hC Y ⊆ Wa)
    (hKf : ∀ i ∈ K₁₂, Cc i ⊆ Y → Kf₁ i = Kf i)
    (hVg : VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
      (⟨q₁.U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A)
    (hVJ : VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (⟨q₁.U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) Y A =
      VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A)
    (hcons : ∀ i ∈ K₁₂, Cc i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g
        (⟨q₁.U, qb.K, qb.ψ, qb.p⟩ : Quad (TT) N) (Kf i) (Y \ Cc i) A =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) cset bset rM g qb (Kf i) (Y \ Cc i) A) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) qb Y A +
        VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) qb Y A +
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qb K₁₂ K₃' Cc Kf Y A := by
  -- the constituents of the third kind
  rw [VpairQ_congr_K3 S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ qY K₁₂ K₃ K₃' Cc Kf₁ Kf₃ Y A AT
    hK3]
  -- the fourth terms at the critical quadruple are those at `q_b`
  rw [VpairQ_congr_qY S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ K₁₂ K₃' Cc Kf₁ Y A
    (qY := qb) (qY' := qY) (Kf₃ := Kf) (Kf₃' := Kf₃) (AT := A) (AT' := AT) hcube]
  -- the first three terms at `q₁` are those at `q_b`
  rw [VpairQ_two_step S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g qb q₁ qb K₁₂ K₃' hdisj Cc
    Kf Kf₁ Kf Y A A hOk' hKs hadmS hadm' hJ hYW hYWa hKf hVg hVJ hcons]
  exact VpairQ_same S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g qb K₁₂ K₃' Cc Kf Y A

end RetainedUnit
end CoreLean
