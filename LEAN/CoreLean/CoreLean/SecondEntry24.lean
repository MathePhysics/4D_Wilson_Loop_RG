module

public import CoreLean.SecondEntry10

@[expose] public section

/-! # `lem:second-entry`, SE24: the terms as functions of the pairs, `lem:second-entry`(iii), first part

For a family with the property (i), the value of a term at a pair `(𝐔, 𝐉)` is its value at any quadruple of the core
(`Ok`), admissible on the set of the walk, with the configuration `𝐔` and with `𝐉 = D^*_𝐔K + D_𝐔ψ + p` at the interior
bonds of the set (`PairRep`, `pairTerm`). By (i) this does not depend on the quadruple (`pairTerm_eq`), and it depends
on `𝐉` only at the interior bonds of the set of the walk (`pairTerm_congr`): the term is a function of the pairs on
the bonds of `X(ω(ι))`.
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity GridMaps LatticePaths

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {Ok : Quad S N → Prop} {E₁ E₂ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁]
  [TopologicalSpace E₂] [AddCommMonoid E₂] [Module ℂ E₂] {I : Type*}

/-- **A quadruple representing the pair `(𝐔, 𝐉)` on the set `Y`**: of the core, admissible on `Y`, with the
configuration `𝐔` and the second entry `𝐉` at the interior bonds of `Y`. -/
def PairRep (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Ok : Quad S N → Prop)
    (Y : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) (Φ : Quad S N) : Prop :=
  Ok Φ ∧ Admissible hD RW 𝔔 Y Φ ∧ Φ.U = U ∧ ∀ μ x, SupportCont.Six (PlaqIn Y) μ x → Φ.J μ x = J μ x

/-- **The term at a pair**: its value at a representing quadruple (`0` if there is none). -/
def pairTerm (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Ok : Quad S N → Prop)
    (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) (ι : I) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) : E₁ →L[ℂ] E₂ :=
  if h : ∃ Φ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J Φ then K ι h.choose else 0

/-- **`lem:second-entry`(iii): the term is a function of the pair.** At every quadruple of the core admissible on the
set of the walk, the term is the value at its pair. -/
theorem pairTerm_eq {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂} (hK : SEProper 𝔔 Ok ω K) (ι : I)
    {Φ : Quad S N} (hO : Ok Φ) (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) :
    pairTerm 𝔔 Ok ω K ι Φ.U Φ.J = K ι Φ := by
  have hex : ∃ Ψ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X Φ.U Φ.J Ψ := ⟨Φ, hO, hΦ, rfl, fun _ _ _ => rfl⟩
  unfold pairTerm
  rw [dif_pos hex]
  obtain ⟨hO', hΦ', hU', hJ'⟩ := hex.choose_spec
  exact hK ι Φ hex.choose hO hO' hΦ hΦ' hU' hJ'

/-- **The value at a pair depends on `𝐉` at the interior bonds of the set of the walk only.** -/
theorem pairTerm_congr {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂} (hK : SEProper 𝔔 Ok ω K) (ι : I)
    (U : Config N (SequenceAverages.N0 S)) {J J' : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, SupportCont.Six (PlaqIn (ω ι).X) μ x → J μ x = J' μ x) :
    pairTerm 𝔔 Ok ω K ι U J = pairTerm 𝔔 Ok ω K ι U J' := by
  have hiff : ∀ Ψ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J Ψ ↔
      PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J' Ψ := fun Ψ =>
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun μ x h => (d μ x h).trans (hJ μ x h)⟩,
      fun ⟨a, b, c, d⟩ => ⟨a, b, c, fun μ x h => (d μ x h).trans (hJ μ x h).symm⟩⟩
  by_cases hex : ∃ Ψ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J Ψ
  · have hex' : ∃ Ψ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J' Ψ :=
      let ⟨Ψ, hΨ⟩ := hex; ⟨Ψ, (hiff Ψ).1 hΨ⟩
    obtain ⟨a, b, c, d⟩ := hex.choose_spec
    obtain ⟨a', b', c', d'⟩ := hex'.choose_spec
    unfold pairTerm
    rw [dif_pos hex, dif_pos hex']
    refine (hK ι hex.choose hex'.choose a a' b b' (c'.trans c.symm) fun μ x h => ?_).symm
    rw [d' μ x h, d μ x h, hJ μ x h]
  · have hex' : ¬ ∃ Ψ, PairRep (hD := hD) (RW := RW) 𝔔 Ok (ω ι).X U J' Ψ :=
      fun ⟨Ψ, hΨ⟩ => hex ⟨Ψ, (hiff Ψ).2 hΨ⟩
    unfold pairTerm
    rw [dif_neg hex, dif_neg hex']

end WalkFamilies
end CoreLean
