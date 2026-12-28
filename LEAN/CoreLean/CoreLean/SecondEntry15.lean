module

public import CoreLean.MW4b1
public import CoreLean.US8h
public import CoreLean.DetBound
public import CoreLean.GridU17
public import CoreLean.SecondEntry13

@[expose] public section

/-! # `lem:second-entry`, SE15: the currents `𝒥_κ`

The operation (3) of the proof of the lemma: `𝒥_κ` is formed from `𝒯_κ(q)𝔰_𝐉`, where `𝔰_𝐉 = (K, ψ, p)` is the source
of the quadruple, here restricted to the region `□̃^{r+4}` of the last cube `(□, r)` of the walk of `𝒯_κ`
(`secondRest`, `jTerm`). The `1`-form `f_𝔰 = D^*_𝐔K + D_𝐔ψ + p` at a bond `(ν, x)` reads `K` at `x` and `x - e_μ`,
`ψ` at `x` and `x + e_ν`, and `p` at `(ν, x)` (`fSource_congr_at`); so the `1`-form of the restricted source is `𝐉` at
the bonds at the sites of `□̃⁰` (`fSource_secondRest`). Since `𝒯_κ` has the property (i) and acts on sources through
their `1`-forms on `□̃⁰` (`seProper_mwKT`, `seReads_mwKT`), and the bonds at `□̃⁰` are interior to the set of the walk
(`JAgree.near`), the terms `𝒥_κ` have the property (i) (`seProper_jTerm`).
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps

variable {N : ℕ} [NeZero N]

section Pointwise

variable {S : SeqDom}

local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The `1`-form of a source at a bond reads the source near the bond.** -/
lemma fSource_congr_at (U : Config N (SequenceAverages.N0 S)) (K K' : Form2 N (SequenceAverages.N0 S))
    (ψ ψ' : Form0 N (SequenceAverages.N0 S)) (p p' : Form1 N (SequenceAverages.N0 S)) (ν : Fin 4)
    (x : Site (SequenceAverages.N0 S))
    (hK : ∀ μ, K μ ν x = K' μ ν x ∧ K μ ν (x - unit _ μ) = K' μ ν (x - unit _ μ))
    (hψ : ψ x = ψ' x) (hψ' : ψ (x + unit _ ν) = ψ' (x + unit _ ν)) (hp : p ν x = p' ν x) :
    fSource U (K, ψ, p) ν x = fSource U (K', ψ', p') ν x := by
  have hf : ∀ (L : Form2 N (SequenceAverages.N0 S)) (φ : Form0 N (SequenceAverages.N0 S))
      (q : Form1 N (SequenceAverages.N0 S)),
      fSource U (L, φ, q) = Ds2 (PairConcrete.aC S) U L + D0 (PairConcrete.aC S) U φ + q := fun L φ q => by
    show Ds2Lin (PairConcrete.aC S) U L + D0L (PairConcrete.aC S) U φ + q = _
    rw [Ds2Lin_eq]
    rfl
  rw [hf, hf]
  show Ds2 (PairConcrete.aC S) U K ν x + Dfw (PairConcrete.aC S) U ν ψ x + p ν x =
    Ds2 (PairConcrete.aC S) U K' ν x + Dfw (PairConcrete.aC S) U ν ψ' x + p' ν x
  have e1 : Ds2 (PairConcrete.aC S) U K ν x = Ds2 (PairConcrete.aC S) U K' ν x := by
    show (∑ μ, if μ ≠ ν then Dbw (PairConcrete.aC S) U μ (K μ ν) x else 0) =
      ∑ μ, if μ ≠ ν then Dbw (PairConcrete.aC S) U μ (K' μ ν) x else 0
    refine Finset.sum_congr rfl fun μ _ => ?_
    have h2 : Dbw (PairConcrete.aC S) U μ (K μ ν) x = Dbw (PairConcrete.aC S) U μ (K' μ ν) x := by
      unfold Dbw
      rw [(hK μ).1, (hK μ).2]
    rw [h2]
  have e2 : Dfw (PairConcrete.aC S) U ν ψ x = Dfw (PairConcrete.aC S) U ν ψ' x := by
    unfold Dfw
    rw [hψ, hψ']
  rw [e1, e2, hp]

/-- **The `1`-form of the restricted source is the second entry** at the bonds whose stencil lies in the set. -/
lemma fSource_secondRest {E : Set (Site (SequenceAverages.N0 S))} (Ψ : Quad S N) (ν : Fin 4)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ E) (hxν : x + unit _ ν ∈ E) (hxμ : ∀ μ, x - unit _ μ ∈ E) :
    fSource Ψ.U (secondRest E Ψ) ν x = Ψ.J ν x := by
  rw [← fSource_second Ψ]
  refine fSource_congr_at Ψ.U _ _ _ _ _ _ ν x (fun μ => ⟨?_, ?_⟩) ?_ ?_ ?_
  · show (if x ∈ E then Ψ.K μ ν x else 0) = Ψ.K μ ν x
    rw [if_pos hx]
  · show (if x - unit _ μ ∈ E then Ψ.K μ ν (x - unit _ μ) else 0) = Ψ.K μ ν (x - unit _ μ)
    rw [if_pos (hxμ μ)]
  · show (if x ∈ E then Ψ.ψ x else 0) = Ψ.ψ x
    rw [if_pos hx]
  · show (if x + unit _ ν ∈ E then Ψ.ψ (x + unit _ ν) else 0) = Ψ.ψ (x + unit _ ν)
    rw [if_pos hxν]
  · show (if x ∈ E then Ψ.p ν x else 0) = Ψ.p ν x
    rw [if_pos hx]

end Pointwise

variable {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond (oldSeq S n) → Mat)

/-- **The currents `𝒥_κ` have the property (i)** when the terms `𝒯_κ` have it and act on sources through their
`1`-forms on the last cube. -/
theorem seProper_jTerm {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {Ok : Quad T N → Prop} {J : Type}
    {ωT : J → RWalk hD RW}
    {KT : J → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
      Form1 N (SequenceAverages.N0 T)) →L[ℂ] Dat}
    (hT : SEProper 𝔔 Ok ωT KT) (hR : SEReads ωT KT) :
    SEProper 𝔔 Ok (fun t => (ωT t).double) (fun t Φ => jTerm mw hmw hC (ωT t) (KT t) Φ) := by
  intro t Φ Φ' hO hO' hΦ hΦ' hU hJ
  simp only [RWalk.double_X] at hΦ hΦ' hJ
  have hlast : enl (ωT t).last.1 ((ωT t).last.2 + 9) ⊆ (ωT t).X := fun y hy =>
    mem_iUnion₂.mpr ⟨(ωT t).last, List.getLast_mem _, hy⟩
  have hJx : ∀ ν x, x ∈ enl (ωT t).last.1 0 → Φ'.J ν x = Φ.J ν x := fun ν x hx =>
    JAgree.near (r := 0) ((enl_mono _ (by omega)).trans hlast) hJ (Or.inl hx)
  have hE : ∀ y : Site (SequenceAverages.N0 T), y ∈ enl (ωT t).last.1 1 →
      y ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) := fun y hy => enl_mono _ (by omega) hy
  have hst : ∀ (ν : Fin 4) x, x ∈ enl (ωT t).last.1 0 →
      x ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) ∧ x + unit _ ν ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) ∧
        ∀ μ, x - unit _ μ ∈ enl (ωT t).last.1 ((ωT t).last.2 + 4) := fun ν x hx =>
    ⟨hE _ (enl_mono _ (by omega) hx), hE _ (enl_of_dinf hx ((dinf_add_unit x ν).trans (by norm_num))),
      fun μ => hE _ (enl_of_dinf hx ((dinf_sub_unit_le x μ).trans (by norm_num)))⟩
  have hread : KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ') =
      KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ) := by
    refine hR t Φ _ _ fun ν x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hst ν x hx
    have e' := fSource_secondRest Φ' ν h1 h2 h3
    rw [hU] at e'
    rw [e', hJx ν x hx, fSource_secondRest Φ ν h1 h2 h3]
  have hV : RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n := by rw [hU]
  show jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n)
      (KT t Φ' (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ')) =
    jop S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
      (KT t Φ (secondRest (enl (ωT t).last.1 ((ωT t).last.2 + 4)) Φ))
  rw [hV, hT t Φ Φ' hO hO' hΦ hΦ' hU hJ, hread]

end WalkFamilies
end CoreLean
