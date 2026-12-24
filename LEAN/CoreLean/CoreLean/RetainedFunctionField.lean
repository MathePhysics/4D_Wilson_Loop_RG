module

public import CoreLean.BlockFormBumpCube

@[expose] public section

/-! The function-field lemma on the actual layer bonds, transported bumps,
and multiscale averaging operator. -/

namespace CoreLean.BlockFormDirichlet.LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks BlockHolonomies
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Cφ" => (1280 : ℝ)

/-- The unweighted Hilbert–Schmidt norm on layer-bond data. -/
def functionFieldL2 {S : SeqDom} (ν : LBond S → Mat) : ℝ :=
  Real.sqrt (∑ b, hs2 (ν b))

/-- Conjugation by multiplication with the physical layer spacing. -/
def conjugateLayerError {S : SeqDom} (E : Module.End ℂ (LBond S → Mat))
    (ν : LBond S → Mat) : LBond S → Mat :=
  fun b => (b.ac : ℂ) • E (fun c => ((c.ac⁻¹ : ℝ) : ℂ) • ν c) b

/-- The manuscript coefficient of the scale-raising error. -/
def functionFieldC1 (N : ℕ) (CQ : ℝ) : ℝ :=
  4 * Real.sqrt N * CQ * Cφ

/-- The manuscript coefficient of the same-scale error. -/
def functionFieldC0 (N L : ℕ) (C3 : ℝ) : ℝ :=
  304 * N * Cφ * (C3 + 192) * (L : ℝ)^2

/-- The conclusions of the function-field lemma at a specified gauge field. -/
structure RetainedFunctionFieldClaims (G : GaugeGroup N) (S : SeqDom)
    (U : Config N (SequenceAverages.N0 S)) (εp CQ C3 : ℝ) : Prop where
  field_mem_lie :
    ∀ (ν : LBond S → Mat), (∀ c, ν c ∈ G.lie) → ∀ i x, field S U ν i x ∈ G.lie
  decomposition :
    ∀ ν : LBond S → Mat, Qseq S (fun _ => True) logM U (field S U ν) =
      ν + sameScaleError S U ν + raisingError S U ν
  entries :
    ∀ (b c : LBond S) (Z : Mat),
      (c.scale + 1 = b.scale → raisingEntry S U b c Z = averagedBump S U b c Z) ∧
      (c.scale = b.scale →
        sameScaleEntry S U b c Z + (if c = b then Z else 0) = averagedBump S U b c Z) ∧
      (c.scale ≠ b.scale → c.scale + 1 ≠ b.scale → averagedBump S U b c Z = 0)
  nilpotent : raisingError S U * raisingError S U = 0
  column_card :
    ∀ c : LBond S,
      (raisingColumn S U c).card ≤ 8 ∧
      (Finset.univ.filter fun b => sameScaleEntry S U b c ≠ 0).card ≤ 8
  raising_entry :
    ∀ b c : LBond S, raisingEntry S U b c ≠ 0 →
      b.ac = (S.L : ℝ) * c.ac ∧
      ∀ Z : Mat, ‖raisingEntry S U b c Z‖ ≤ CQ * Cφ * (S.L : ℝ)^(-4 : ℤ) * ‖Z‖
  same_scale_entry :
    ∀ b c : LBond S, sameScaleEntry S U b c ≠ 0 →
      b.ac = c.ac ∧
      ∀ Z : Mat, ‖sameScaleEntry S U b c Z‖ ≤
        19 * Real.sqrt N * (C3 + 192) * Cφ * (S.L : ℝ)^2 * εp * ‖Z‖
  error_norms :
    ∀ ν : LBond S → Mat,
      functionFieldL2 (conjugateLayerError (raisingError S U) ν) ≤
          functionFieldC1 N CQ * functionFieldL2 ν ∧
      functionFieldL2 (sameScaleError S U ν) ≤
          functionFieldC0 N S.L C3 * εp * functionFieldL2 ν

/-- The threshold is fixed before the sequence, plaquette bound, and field. -/
def RetainedFunctionFieldTheorem (G : GaugeGroup N) (L : ℕ) (c4 CQ : ℝ) : Prop :=
  ∃ cf C3 : ℝ, 0 < cf ∧ cf ≤ c4 * (L : ℝ)^(-2 : ℤ) ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ cf →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j)
        (εp * (SequenceAverages.a0 S / sp S.L S.k j)^2)) →
      RetainedFunctionFieldClaims G S U εp CQ C3

end

end CoreLean.BlockFormDirichlet.LayerBump
