module

public import CoreLean.ParamFieldF
public import CoreLean.GridDG38
public import CoreLean.SecondEntry2

@[expose] public section

/-! # The field with parameters depends on the quadruple through its configuration, its current, and the operators

BALABAN_CORE.tex, proof of `prop:localised-action`, "The quadruples and the field": "the operators `H(s)`, `H₀(s)`,
`G̃(s)` and the form `G̃(s)𝐉` take the same values at two admissible quadruples with the same configuration and the
same second entry at the interior bonds; the maps of the unit lattice are formed from the configuration; hence
`𝓗°(q; s; a)` […] depends on the pair". The definitions read the quadruple `Φ = (𝐔, K, ψ, p)` through `𝐔`, through the
current `retainedTripleSource 𝐔 (K, ψ, p) = D^*_𝐔K + D_𝐔ψ + p`, and through the operators with parameters
(`opParam`) of the three families: `tripleSolCan_congr_source` (the solution at one point reads the source through its
current), `paramTripleOps_congr` (the triple is determined by the values of the operators), and `paramField_congr`.
* `tripleSolCan_congr_source`, `paramTripleOps_congr`, `paramField_congr`, `walkParam_sub_YSigma`,
  `opParam_congr_proper` (from `SEProper` of `lem:second-entry`). -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The solution at one point reads the source through its current.** -/
theorem tripleSolCan_congr_source {G : GaugeGroup N} (hG : G.LieInput) (Z : Set Torus)
    (V : Config N (SequenceAverages.N0 S)) {s s' : Src} (hs : retainedTripleSource V s' = retainedTripleSource V s)
    (op : RetainedTripleSetOperators (S := S) hG Z) (a₃ a₅ : ℝ) (ν : retainedTripleSetRows Z → Mat)
    (f : retainedTripleFineSpace hG Z) :
    tripleSolCan hG Z V s' op a₃ a₅ ν f = tripleSolCan hG Z V s op a₃ a₅ ν f := by
  unfold tripleSolCan tripleFcan tripleFixedMapCan
  rw [hs]

/-- **The triple of the operators with parameters is determined by the values of the operators.** -/
theorem paramTripleOps_congr {G : GaugeGroup N} (hG : G.LieInput) (Zs : Set Torus) (m n : ℕ) (Yc : Set Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (s : Torus → ℂ) {Φ Φ' : Quad S N}
    (hH : opParam m n Yc ωH KH s Φ' = opParam m n Yc ωH KH s Φ)
    (h0 : opParam m n Yc ω0 K0 s Φ' = opParam m n Yc ω0 K0 s Φ)
    (hT : opParam m n Yc ωT KT s Φ' = opParam m n Yc ωT KT s Φ) :
    paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ' = paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ := by
  unfold paramTripleOps
  rw [hH, h0, hT]

/-- **The field with parameters at two quadruples with the same configuration, the same current, and the same
operators.** -/
theorem paramField_congr {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (a₃ a₅ : ℝ) (s : Torus → ℂ) {Φ Φ' : Quad S N}
    (hU : Φ'.U = Φ.U) (hJ : retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p) = retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))
    (hH : opParam m n Yc ωH KH s Φ' = opParam m n Yc ωH KH s Φ)
    (h0 : opParam m n Yc ω0 K0 s Φ' = opParam m n Yc ω0 K0 s Φ)
    (hT : opParam m n Yc ωT KT s Φ' = opParam m n Yc ωT KT s Φ)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) :
    paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ' 𝔟 = paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟 := by
  unfold paramField
  rw [paramTripleOps_congr hG _ m n Yc ωH KH ω0 K0 ωT KT s hH h0 hT, hJ]
  rw [hU] at hJ ⊢
  exact tripleSolCan_congr_source hG _ Φ.U hJ _ a₃ a₅ 𝔟 _

/-- **A walk with a nonzero parameter lies in `Y(σ)`** for the parameters extended by `0` outside `σ`. -/
theorem walkParam_sub_YSigma {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {σ : Finset Torus} {t : σ → ℂ}
    (ω : RWalk hD RW) (h : walkParam (S := S) m n Yc (extendParam σ t) ω ≠ 0) :
    ω.X ⊆ YSigma (S := S) m n Yc σ := by
  refine X_sub_YSigma (piSide_pos (S := S) m n) ω fun c hc => ?_
  have hne := ne_zero_of_walkParam hmn h hc
  by_contra hcσ
  apply hne
  simp only [extendParam, dif_neg hcσ]

/-- **The operators with parameters of a proper family agree at two quadruples** with the same configuration which
are admissible on the sets of the walks with nonzero parameters and whose currents agree there. -/
theorem opParam_congr_proper {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop} {I : Type*}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂} (hK : GridMaps.SEProper 𝔔 Ok ω K) (m n : ℕ) (Yc : Set Torus)
    (s : Torus → ℂ) {Φ Φ' : Quad S N} (hOk : Ok Φ) (hOk' : Ok Φ') (hU : Φ'.U = Φ.U)
    (hgood : ∀ ι, walkParam m n Yc s (ω ι) ≠ 0 →
      Admissible hD RW 𝔔 (ω ι).X Φ ∧ Admissible hD RW 𝔔 (ω ι).X Φ' ∧ GridMaps.JAgree (ω ι).X Φ Φ') :
    opParam m n Yc ω K s Φ' = opParam m n Yc ω K s Φ := by
  funext f
  unfold opParam
  congr 1
  funext ι
  by_cases h : walkParam m n Yc s (ω ι) = 0
  · rw [h, zero_smul, zero_smul]
  · obtain ⟨h1, h2, h3⟩ := hgood ι h
    rw [hK ι Φ Φ' hOk hOk' h1 h2 hU h3]

end WalkFamilies
end CoreLean
