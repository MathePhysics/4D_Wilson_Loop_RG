module

public import CoreLean.WilsonLoop.Core.PairConcreteBridge

/-!
# The operators of a sequence of domains do not read its block size and separation

A sequence of domains (Core `def:sequence`; upstream's `CoreLean.Lattices.SeqDom`) carries, besides
its domains `𝕋 = Ω_0 ⊃ Ω_1 ⊃ ⋯`, a block size `M = L^{m_M}` and a separation `R`: the domains are
unions of cubes of side `M a_j` (`SeqDom.cubes`) and `dist(Ω_j^c, Ω_{j+1}) > R M a_j`
(`SeqDom.sep`, `eq:separation`).  The numbers `M` and `R` are conditions on the domains, not data
of the objects built from them: the averages, the layers and their bonds, and the operators
`G_1`, `H_1`, `(Q G_1 Q^*)^{-1}` of `def:landau-operators` read the domains only.  For instance on
the full torus (`Ω_1 = ⋯ = 𝕋`, Core `def:polarisation`) every block size and every separation are
admissible, and the objects of a step do not depend on them.

This file makes the statement precise.  `SeqDom.Params L k m_𝕋 Ω` is a block size and a
separation for which the sets `Ω` form a sequence; `S.reparam p` is the sequence with the domains
of `S` and the parameters `p`.  Its lattices, layers, bonds of the layers and fine lattice are
those of `S` definitionally, so that a pair of `S` is a pair of `S.reparam p`
(`PairConcrete.Data.reparam`), and the operators of the pair are those of `S`.

## Main definitions

* `CoreLean.Lattices.SeqDom.Params L k mT Ω`: a block size `L^{m_M}`, `m_M ≤ m_𝕋`, and a separation
  `R ≥ 1` for which the sets `Ω` satisfy the conditions of `def:sequence`.
* `CoreLean.Lattices.SeqDom.params S`: the parameters of `S`.
* `CoreLean.Lattices.SeqDom.reparam S p`: the domains of `S` with the parameters `p`.
* `CoreLean.PairConcrete.Data.reparam p d`: a pair of `S` as a pair of `S.reparam p`.

## Main statements

* `CoreLean.Lattices.SeqDom.reparam_params`, `params_reparam`, `reparam_reparam`: `reparam` is
  an action of the parameters on the sequences with given domains.
* `CoreLean.PairConcrete.G1_reparam`, `H1_reparam`, `blockOperator_reparam`: the operators
  `G_1`, `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺` of a pair do not depend on the parameters.

## Implementation notes

The parameters are indexed by the side `L`, the number of scales `k`, the size `m_𝕋` and the
domains, not by the sequence, so that the parameters of two sequences with the same domains have
the same type up to unfolding the projections; this lets `S'.params` serve as parameters of `S` when
`S` and `S'` differ only in their parameters.

The invariance of an operator is an equality whose two sides have types which agree only after
unfolding `reparam` (`Form1 N (N0 (S.reparam p))` and `Form1 N (N0 S)`).  The operators which read
the sequence directly are invariant by `rfl`.  The compound ones are not checked by `rfl` in
reasonable time (the elaborator unfolds the arithmetic of `Module.End` structurally), so their
invariance is derived from that of their parts by `congrArg`, one definition at a time.

Upstream has the special case of a smaller block size with the same product `R M`:
`WalkLocal.retainedBaseReblock` (`RetainedBasePairSetting.lean`), with the invariance of the
operators under it (`RetainedUnit.reblock_*`, `RetainedUnitReblockTransfer.lean`); ours on the fine
lattice is `CoreLean.WilsonLoop.DomainSeq.reblock`, which is upstream's by
`DomainSeq.toSeqDom_reblock` (`Core/SupportBridge.lean`).  Reblocking is a reparametrisation
(`WalkLocal.retainedBaseReblock_eq_reparam`, `Core/GaussianNormalisationReparam.lean`); `reparam`
changes the block size and the separation independently.

## References

* Core, `def:sequence`, `def:landau-operators`, `def:polarisation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace Lattices

namespace SeqDom

open Set

/-- **A block size and a separation for given domains** (Core `def:sequence`): a block size
`M = L^{m_M}`, `m_M ≤ m_𝕋`, and a separation `R ≥ 1` such that the sets `Ω_j`, `1 ≤ j ≤ k`, are
unions of cubes of side `M a_j` and `R M a_j < dist(Ω_j^c, Ω_{j+1})` for `1 ≤ j < k` when both
sets are nonempty: the conditions of `SeqDom` on its parameters `mM`, `R`.  The fields `cubes`
and `sep` mirror `Lattices.SeqDom.cubes` and `Lattices.SeqDom.sep` word for word; `cubes` is
upstream's `WalkLocal.RetainedBaseCells` at the exponent `mM`. -/
structure Params (L k mT : ℕ) (Ω : ℕ → Set (Tor (ellT L mT))) where
  /-- The exponent `m_M` of the block size `M = L^{m_M}`. -/
  mM : ℕ
  /-- The block size is at most the side of the torus: `m_M ≤ m_𝕋`. -/
  mM_le : mM ≤ mT
  /-- The separation `R`. -/
  R : ℕ
  /-- The separation is at least `1`. -/
  one_le_R : 1 ≤ R
  /-- `Ω_j`, `1 ≤ j ≤ k`, is a union of cubes of side `M a_j` (`def:sequence`; as
  `Lattices.SeqDom.cubes`). -/
  cubes : ∀ j, 1 ≤ j → j ≤ k → ∃ C : Set (Tor (ellT L mT)),
    C ⊆ Lat (ellT L mT) ((L ^ mM : ℕ) * sp L k j) ∧ Ω j = ⋃ c ∈ C, cell ((L ^ mM : ℕ) * sp L k j) c
  /-- `R M a_j < dist(Ω_j^c, Ω_{j+1})` for `1 ≤ j < k` when both sets are nonempty
  (`eq:separation`; as `Lattices.SeqDom.sep`). -/
  sep : ∀ j, 1 ≤ j → j < k → (Ω j)ᶜ.Nonempty → (Ω (j + 1)).Nonempty →
    ((R * L ^ mM : ℕ) : ℝ) * sp L k j < setDist (Ω j)ᶜ (Ω (j + 1))

variable (S : SeqDom)

/-- The block size and the separation of a sequence. -/
def params : Params S.L S.k S.mT S.Ω :=
  ⟨S.mM, S.mM_le, S.R, S.one_le_R, S.cubes, S.sep⟩

/-- **The domains of a sequence with other parameters**: the sequence with the domains, the
lattices and the number of scales of `S`, and the block size and the separation `p`. -/
def reparam (p : Params S.L S.k S.mT S.Ω) : SeqDom where
  __ := S
  mM := p.mM
  mM_le := p.mM_le
  R := p.R
  one_le_R := p.one_le_R
  cubes := p.cubes
  sep := p.sep

variable (p : Params S.L S.k S.mT S.Ω)

-- Not `simp`: `L`, `m_𝕋` and `Ω` occur in the types of the points and sets of `S.reparam p`, as
-- for `CoreLean.WilsonLoop.DomainSeq.toSeqDom`.

theorem reparam_L : (S.reparam p).L = S.L := rfl
@[simp] theorem reparam_k : (S.reparam p).k = S.k := rfl
theorem reparam_mT : (S.reparam p).mT = S.mT := rfl
theorem reparam_Ω : (S.reparam p).Ω = S.Ω := rfl
@[simp] theorem reparam_mM : (S.reparam p).mM = p.mM := rfl
@[simp] theorem reparam_R : (S.reparam p).R = p.R := rfl

/-- A sequence with its own parameters is itself. -/
@[simp]
theorem reparam_params : S.reparam S.params = S := rfl

/-- The parameters of `S.reparam p` are `p`. -/
@[simp]
theorem params_reparam : (S.reparam p).params = p := rfl

/-- Reparametrising twice is reparametrising once. -/
@[simp]
theorem reparam_reparam (q : Params S.L S.k S.mT S.Ω) : (S.reparam p).reparam q = S.reparam q :=
  rfl

/-- The lattices `T^{(j)}` of `S.reparam p` are those of `S`. -/
theorem reparam_TL (j : ℕ) : (S.reparam p).TL j = S.TL j := rfl

end SeqDom

end Lattices

open Lattices

/-! ### The pairs and their operators -/

namespace PairConcrete

open SequenceAverages SequenceIndex SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} {S : SeqDom} (p : SeqDom.Params S.L S.k S.mT S.Ω)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A pair of a sequence as a pair of the sequence with other parameters**: the configuration,
the current, the domain and the constants of `d`.  The fine lattice of `S.reparam p` is that of
`S`, so they are data of `S.reparam p` as they stand. -/
def Data.reparam (d : Data S N) : Data (S.reparam p) N where
  inN := d.inN
  log := d.log
  U := d.U
  J := d.J
  aa := d.aa
  ΩD := d.ΩD

variable (d : Data S N)

@[simp] theorem Data.reparam_inN : (d.reparam p).inN = d.inN := rfl
@[simp] theorem Data.reparam_log : (d.reparam p).log = d.log := rfl
@[simp] theorem Data.reparam_aa : (d.reparam p).aa = d.aa := rfl
theorem Data.reparam_U : (d.reparam p).U = d.U := rfl
theorem Data.reparam_J : (d.reparam p).J = d.J := rfl
theorem Data.reparam_ΩD : (d.reparam p).ΩD = d.ΩD := rfl

/-- The pair of a sequence with its own parameters is the pair. -/
@[simp]
theorem Data.reparam_params : d.reparam S.params = d := rfl

/-! The operators read from the sequence directly: invariant by definition. -/

theorem aC_reparam : aC (S.reparam p) = aC S := rfl

theorem Qseq_reparam (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) :
    Qseq (S.reparam p) inN log U = Qseq S inN log U :=
  rfl

theorem QseqStar_reparam (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) :
    QseqStar (S.reparam p) inN log U = QseqStar S inN log U :=
  rfl

theorem C2_reparam (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (SequenceAverages.N0 S)) :
    C2 (S.reparam p) inN log U = C2 S inN log U :=
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

theorem DA_reparam : DA (S.reparam p) hG (d.reparam p) = DA S hG d := rfl

omit [NeZero N] in
theorem DeltaPi_reparam : DeltaPi (S.reparam p) hG (d.reparam p) = DeltaPi S hG d := rfl

omit [NeZero N] in
theorem Pcal_reparam : Pcal (S.reparam p) hG (d.reparam p) = Pcal S hG d := rfl

omit [NeZero N] in
theorem PcalT_reparam : PcalT (S.reparam p) hG (d.reparam p) = PcalT S hG d := rfl

omit [NeZero N] in
theorem constraintMul_reparam : constraintMul (S.reparam p) (d.reparam p) = constraintMul S d :=
  rfl

/-! The compound operators: invariant because their parts are. -/

/-- `G_π = (Δ_𝖺 - Δ'_π)^{-1}` does not read the parameters. -/
theorem Gpi_reparam : Gpi (S.reparam p) hG (d.reparam p) = Gpi S hG d :=
  congrArg₂ (fun A B ↦ cinv (piF1 hG d.ΩD) (A - B)) (DA_reparam p d hG) (DeltaPi_reparam p d hG)

/-- `H = G_π Q^* (Q G_π Q^*)^{-1}` does not read the parameters. -/
theorem Hpi_reparam : Hpi (S.reparam p) hG (d.reparam p) = Hpi S hG d :=
  congrArg (fun A ↦ Hop (piFun hG (LBond S)) A (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)) (Gpi_reparam p d hG)

/-- The form `(A₁, A₂) ↦ 2⟨H 𝖢^{(2)}(A₁, A₂), J⟩` does not read the parameters. -/
theorem beta2_reparam : beta2 (S.reparam p) hG (d.reparam p) = beta2 S hG d :=
  congrArg (fun A ↦ (C2 S d.inN d.log d.U).compr₂ (((pairForm1 (aC S)).flip d.J) ∘ₗ ((2 : ℂ) • A)))
    (Hpi_reparam p d hG)

/-- `Δ^{(2)}` does not read the parameters. -/
theorem Delta2_reparam : Delta2 (S.reparam p) hG (d.reparam p) = Delta2 S hG d :=
  congrArg (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))) (beta2_reparam p d hG)

/-- `Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫` does not read the parameters. -/
theorem Delta2pi_reparam : Delta2pi (S.reparam p) hG (d.reparam p) = Delta2pi S hG d :=
  congrArg (fun A ↦ PcalT S hG d ∘ₗ A ∘ₗ Pcal S hG d) (Delta2_reparam p d hG)

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)^{-1}` does not read the parameters.** -/
theorem G1_reparam : G1 (S.reparam p) hG (d.reparam p) = G1 S hG d :=
  congr (congrArg₂ (fun A B C ↦ cinv (piF1 hG d.ΩD) (A - B - C)) (DA_reparam p d hG)
    (DeltaPi_reparam p d hG)) (Delta2pi_reparam p d hG)

/-- **`H_1 = G_1 Q^* (Q G_1 Q^*)^{-1}` does not read the parameters.** -/
theorem H1_reparam : H1 (S.reparam p) hG (d.reparam p) = H1 S hG d :=
  congrArg (fun A ↦ Hop (piFun hG (LBond S)) A (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)) (G1_reparam p d hG)

/-- **`(Q G_1 Q^*)^{-1}` does not read the parameters.** -/
theorem blockFormInverse_reparam :
    blockFormInverse hG (S.reparam p) (d.reparam p) = blockFormInverse hG S d :=
  congrArg (fun A ↦ cinv (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ A ∘ₗ
    QseqStar S d.inN d.log d.U)) (G1_reparam p d hG)

/-- **`(Q G_1 Q^*)^{-1} - 𝖺` does not read the parameters.** -/
theorem blockOperator_reparam :
    blockOperator hG (S.reparam p) (d.reparam p) = blockOperator hG S d :=
  congrArg (· - constraintMul S d) (blockFormInverse_reparam p d hG)

end PairConcrete

end CoreLean
