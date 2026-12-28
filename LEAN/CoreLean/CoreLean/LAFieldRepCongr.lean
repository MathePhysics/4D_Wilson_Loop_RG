module

public import CoreLean.LAFieldCongrLocal
public import CoreLean.LAZGeom
public import CoreLean.LAFieldCongr
public import CoreLean.NearGraph

@[expose] public section

/-! # The field with parameters at two quadruples of one pair

BALABAN_CORE.tex, proof of `prop:localised-action`, "The quadruples and the field": "the operators `H(s)`, `H₀(s)`,
`G̃(s)` and the form `G̃(s)𝐉` take the same values at two admissible quadruples with the same configuration and the
same second entry at the interior bonds; […] hence `𝓗°(q; s; a)` at a quadruple of the kind (b) depends on the pair and
not on its real part or its forms". `paramField_rep_congr`: at two quadruples with the same configuration, both
admissible on a set containing `Y(σ)`, whose currents agree at the interior bonds of a set `W ⊃ Y(σ)`, the fields with
parameters supported in `σ` agree, for families with the property of `lem:second-entry` (`SEProper`): the walks with
nonzero parameters lie in `Y(σ)` (`walkParam_sub_YSigma`), where the operators agree (`opParam_congr_proper`, the bonds
with six plaquettes in a set of a walk being interior, `six_interior`), and the currents agree on the bonds of `Z(σ)`
(`Z_bond_interior`), which is all the solution reads (`paramField_congr_on`).
* `paramField_rep_congr`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The field with parameters at two quadruples of one pair** (see the module documentation). -/
theorem paramField_rep_congr {G : GaugeGroup N} (hG : G.LieInput) (hM3 : 3 ≤ S.mM) {m n : ℕ}
    (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (σ : Finset Torus)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    (hSEH : GridMaps.SEProper 𝔔 Ok ωH KH) (hSE0 : GridMaps.SEProper 𝔔 Ok ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 Ok ωT KT) (a₃ a₅ : ℝ) (t : σ → ℂ) {Φ Φ' : Quad S N} (hOk : Ok Φ) (hOk' : Ok Φ')
    (hU : Φ'.U = Φ.U) {W Wa : Set (Site (SequenceAverages.N0 S))} (hYW : ∀ q r, (toDomainsDirichlet S hM hR hD).InD q →
      r ≤ RW → enl q (r + 9) ⊆ YSigma (S := S) m n Yc σ → enl q (r + 9) ⊆ W)
    (hYWa : YSigma (S := S) m n Yc σ ⊆ Wa) (hadm : Admissible hD RW 𝔔 Wa Φ) (hadm' : Admissible hD RW 𝔔 Wa Φ')
    (hJ : ∀ μ x, IsInteriorBond S W μ x → Φ'.J μ x = Φ.J μ x)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) :
    paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ' 𝔟 =
      paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ 𝔟 := by
  have hgood : ∀ {I : Type} (ω : I → RWalk hD RW) (ι : I),
      walkParam m n Yc (extendParam σ t) (ω ι) ≠ 0 →
        Admissible hD RW 𝔔 (ω ι).X Φ ∧ Admissible hD RW 𝔔 (ω ι).X Φ' ∧ GridMaps.JAgree (ω ι).X Φ Φ' :=
    fun ω ι hι => by
      have hX := walkParam_sub_YSigma hmn (ω ι) hι
      exact ⟨hadm.mono (hX.trans hYWa), hadm'.mono (hX.trans hYWa),
        fun μ x hsix => hJ μ x (six_interior (fun y hy => by
          obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
          exact hYW c.1 c.2 ((ω ι).mem c hc).1 ((ω ι).mem c hc).2 (fun _ hz => hX (Set.mem_iUnion₂.2 ⟨c, hc, hz⟩)) hyc) hsix)⟩
  exact WalkLocal.paramField_congr_on hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) hU
    (fun μ x hx => hJ μ x (Z_bond_interior_cubes hM3 (fun q hq h => hYW q 0 hq (Nat.zero_le _) h) hx))
    (opParam_congr_proper hSEH m n Yc _ hOk hOk' hU fun ι hι => hgood ωH ι hι)
    (opParam_congr_proper hSE0 m n Yc _ hOk hOk' hU fun ι hι => hgood ω0 ι hι)
    (opParam_congr_proper hSET m n Yc _ hOk hOk' hU fun ι hι => hgood ωT ι hι) 𝔟

end WalkFamilies
end CoreLean
