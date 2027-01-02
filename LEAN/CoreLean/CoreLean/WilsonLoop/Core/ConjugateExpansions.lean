module

public import CoreLean.WilsonLoop.Core.RealFieldExpansions
public import CoreLean.WilsonLoop.Core.WalkOperatorsConjugation
import CoreLean.SBW64

/-!
# The real versions of the three families at the configurations of the walks

Core `prop:parameter-field`(i) uses the real versions `½(K(Φ)f + (K(Φ̄)f^*)^*)` of the families of
`H`, `H₀` and `G̃`, and states that they expand these operators at every quadruple which is
admissible on all cubes and whose configuration is as in Core `thm:walks`.  The quadruple need not
be real.  This follows from the expansions of the original families at `Φ` and at the conjugate
`Φ̄`, and from `T(Φ̄)f^* = (T(Φ)f)^*` for the three operators.

## Main statements

* `WalkFamilies.ExpandOperatorsAt.real`: the step at one quadruple.
* `WalkFamilies.exists_expandOperatorsAt_real`: **the expansions at every admissible quadruple whose
  configuration is as in `thm:walks`**.

## References

* Core `prop:parameter-field`(i) and its proof ("Conjugation"), `lem:real-walk-families`,
  `thm:walks`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {ΩD : Set (Tor (ellT S.L S.mT))} {IH I₀ IT : Type*}
  {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    Form1 N (SequenceAverages.N0 S)}
  {K₀ : I₀ → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    Form1 N (SequenceAverages.N0 S)}
  {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}

/-- **The real versions expand the same operators at a quadruple which need not be real** (Core
`prop:parameter-field`(i)), if the families expand them at `Φ` and at `Φ̄`, and the operators
commute with the conjugation of `Φ`. -/
theorem ExpandOperatorsAt.real {Φ : Quad S N} (h : ExpandOperatorsAt hG ΩD KH K₀ KT Φ)
    (h' : ExpandOperatorsAt hG ΩD KH K₀ KT Φ.conj)
    (hop : AreOperatorsEquivariant hG (S.ef ⁻¹' ΩD) Φ)
    (hH₀ : ∀ ν, dirichletH0 hG ΩD Φ.conj.U ((dataConj hG S).star ν) =
      (formConj hG S 1).star (dirichletH0 hG ΩD Φ.U ν)) (β : ℝ) :
    ExpandOperatorsAt hG ΩD (realTerm (dataConj hG S) (formConj hG S β) KH)
      (realTerm (dataConj hG S) (formConj hG S β) K₀)
      (realTerm (sourceConj hG S β) (formConj hG S β) KT) Φ := by
  obtain ⟨hH, hHid, ⟨Inv, h₀, h₀id⟩, hT, hTid⟩ := h
  obtain ⟨hH', -, ⟨Inv', h₀', h₀id'⟩, hT', -⟩ := h'
  -- the adjoint of the forms is an involution, and does not depend on the exponent of the norms
  have hs {A B : Form1 N (SequenceAverages.N0 S)} (e : A = (formConj hG S 1).star B) :
      (formConj hG S β).star A = B := e ▸ (formConj hG S 1).star_star B
  -- the lift `GQ^*`
  let lift (V : Config N (SequenceAverages.N0 S)) :=
    (LinearMap.toContinuousLinearMap (SFBounds.GsD S hG (fun _ ↦ True) (fun W ↦ LogM W.val) V 1
      (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S))).comp
      (LinearMap.toContinuousLinearMap (QseqStar S (fun _ ↦ True) (fun W ↦ LogM W.val) V))
  exact ⟨realTerm_isWalkExpansion_of_conj _ _ hH hH' fun ν ↦ hs (hop.H ν), hHid,
    exists_realTerm_isWalkExpansion_comp (T := lift Φ.U) (T' := lift Φ.conj.U) _ _
      (projD_dataConj hG) (fun ν ↦ hs (hop.lift ν)) (fun ν ↦ hs (hH₀ ν)) h₀ h₀id h₀' h₀id',
    realTerm_isWalkExpansion_of_conj _ _ hT hT' fun f ↦ hs (hop.green f), hTid⟩

/-- **The real versions of the three families expand `H`, `H₀` and `G̃` at every admissible
quadruple whose configuration is as in Core `thm:walks`** (Core `prop:parameter-field`(i)): there is
a number `a`, depending on `L` and `G` only, such that for every radius `a_w ≤ a` and all local
domains which are invariant under the conjugation, families which expand the operators at all these
quadruples have real versions which do. -/
theorem exists_expandOperatorsAt_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 21 * S.L ≤ S.R →
      ∀ {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
        (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
      ∀ {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}, ConjInvariant 𝔔 →
      ∀ (RW : ℕ) (β : ℝ) {aw : ℝ}, aw ≤ a → ∀ {IH I₀ IT : Type*}
        {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form1 N (SequenceAverages.N0 S)}
        {K₀ : I₀ → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
          Form1 N (SequenceAverages.N0 S)}
        {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)},
      (∀ Φ : Quad S N, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G S ΩD aw Φ.U →
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
        ExpandOperatorsAt hG ΩD KH K₀ KT Φ) →
      ∀ Φ : Quad S N, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G S ΩD aw Φ.U →
        (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) →
        ExpandOperatorsAt hG ΩD (realTerm (dataConj hG S) (formConj hG S β) KH)
          (realTerm (dataConj hG S) (formConj hG S β) K₀)
          (realTerm (sourceConj hG S β) (formConj hG S β) KT) Φ := by
  obtain ⟨a, ha, h⟩ := exists_operatorsEquivariant hG hGc hconn L hL
  refine ⟨a, ha, fun S hS hmT hR' hM hR ΩD hD hΩ 𝔔 h𝔔 RW β aw haw IH I₀ IT KH K₀ KT hexp Φ hadm hU
    hK hψ ↦ ?_⟩
  obtain ⟨-, hop, hH₀⟩ := h S hS hmT hR' hΩ Φ (walkConfig_mono haw hU)
  have hK' (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) : Φ.conj.K ν μ x = -Φ.conj.K μ ν x :=
    (congrArg Matrix.conjTranspose (hK μ ν x)).trans (Matrix.conjTranspose_neg _)
  exact (hexp Φ hadm hU hK hψ).real (hexp Φ.conj (hadm.conj h𝔔) hU.conjCfg hK' fun x ↦
    GaugeGroup.conjTranspose_mem_lieC (hψ x)) hop hH₀ β

end CoreLean.WalkFamilies

end
