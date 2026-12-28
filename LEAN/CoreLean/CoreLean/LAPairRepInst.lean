module

public import CoreLean.LAPairCurrent
public import CoreLean.LAPairGeom
public import CoreLean.LAPairRepCongr
public import CoreLean.SecondEntry12

@[expose] public section

/-! # The first three terms of the potential at two representatives of one pair

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair", at the quadruples of
`lem:space-admissible`. A representative `(U, A', K, ψ, p)` of a pair `q` on `Z` gives the quadruple
`q₁ = (𝐔, K, ψ, p″)` of that lemma (`repQuad`), admissible on `Z^-`. Two representatives of one pair give quadruples
with the same configuration `𝐔 = pairConfig q`, whose currents both equal the second entry `𝐉` of the pair at the
interior bonds of `Z` (`q1_current_interior`); for `Y^∼ ⊂ Z` the sites of the cubes of `Y` lie in `Z` and in `Z^-`
(`sites_sub_Zminus`). So the first three terms of `eq:potential-pair` agree (`VpairQ_rep_indep`), the families having the
property `SEProper` of `lem:second-entry` with the condition `VOk` (the configuration in `G^c`, `K` antisymmetric).
* `repQuad`, `VpairQ_rep_indep`. -/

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

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The quadruple `q₁ = (𝐔, K, ψ, p″)` of a representative** (`lem:space-admissible`). -/
def repQuad {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    Quad (TT) N :=
  ⟨RetainedSmallField.pairConfig S q, K, ψ, fun μ x =>
    if RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x then
      p μ x + (Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) K μ x -
          Ds2 (aC S) (RetainedSmallField.pairConfig S q) K μ x) +
        (D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) ψ μ x -
          D0 (aC S) (RetainedSmallField.pairConfig S q) ψ μ x)
    else 0⟩

/-- **The first three terms of the potential at two representatives of one pair** (see the module documentation). -/
theorem VpairQ_rep_indep {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (hqG : ∀ b, q.1 b ∈ G.complexified) {βd γ₀ γ₀' : ℝ} {j j' : ℕ}
    (U U' : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (K K' : Form2 N (SequenceAverages.N0 S)) (ψ ψ' : Form0 N (SequenceAverages.N0 S))
    (p p' : Form1 N (SequenceAverages.N0 S))
    (hdiv : RetainedSmallField.DivergenceFormsOn S hG βd Z (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      j γ₀ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (hdiv' : RetainedSmallField.DivergenceFormsOn S hG βd Z
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) U') j' γ₀' (RetainedSmallField.formValue S Z q.2) K' ψ' p')
    (hskew : ∀ μ ν x, K ν μ x = -K μ ν x) (hskew' : ∀ μ ν x, K' ν μ x = -K' μ ν x)
    (hadm : WalkFamilies.Admissible hD RW 𝔔
      {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q U K ψ p))
    (hadm' : WalkFamilies.Admissible hD RW 𝔔
      {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q U' K' ψ' p'))
    (qY : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (hdisj : ∀ i ∈ K₃, i ∉ K₁₂)
    (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT))) (Kf₁ Kf₃ : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) {s : ℝ} {M : ℕ} (hs : 0 < s) (hM0 : 0 < M)
    (hp : ellT S.L S.mT = M * s) (ha : SequenceAverages.a0 S ≤ s)
    (hYc : RetainedSmallField.IsCubeUnion S s (centreYc S n mw hmw' hC Y))
    (hYZ : RetainedSmallField.tilde S s (centreYc S n mw hmw' hC Y) ⊆ Z)
    (A AT : Form1 N (nn (hS S) S.mT S.k n)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q U' K' ψ' p') qY
        K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q U K ψ p) qY
        K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  have hOk : ∀ (U₁ : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (K₁ : Form2 N (SequenceAverages.N0 S))
      (ψ₁ : Form0 N (SequenceAverages.N0 S)) (p₁ : Form1 N (SequenceAverages.N0 S)),
      (∀ μ ν x, K₁ ν μ x = -K₁ μ ν x) → VOk G (repQuad S n mw hmw' hC q U₁ K₁ ψ₁ p₁) := fun U₁ K₁ ψ₁ p₁ hK =>
    ⟨fun μ x => RetainedSmallField.pairConfig_mem S hqG μ x, hK⟩
  have hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) (RetainedSmallField.fineSet S Z) μ x →
      (repQuad S n mw hmw' hC q U' K' ψ' p').J μ x = (repQuad S n mw hmw' hC q U K ψ p).J μ x := fun μ x hx => by
    have h1 := WalkFamilies.q1_current_interior hG S q U K ψ p hdiv μ x hx
    have h2 := WalkFamilies.q1_current_interior hG S q U' K' ψ' p' hdiv' μ x hx
    exact h2.trans h1.symm
  have hZm := RetainedSmallField.sites_sub_Zminus S hs hM0 hp ha hYc hYZ
  exact VpairQ_congr_rep S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g qY
    (hOk U K ψ p hskew) (hOk U' K' ψ' p' hskew') rfl hadm hadm' hJ K₁₂ K₃ hdisj Cc Kf₁ Kf₁ Kf₃ Y
    (fun _ _ _ _ h x hx => (hZm (h hx)).1) hZm (fun _ _ _ => rfl) A AT

end Inst

end RetainedUnit
end CoreLean
