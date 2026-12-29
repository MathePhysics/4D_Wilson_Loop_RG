module

public import CoreLean.WilsonLoop.Core.StepWalksUpstream

/-!
# The widths of the walks of a step

The conditions on a step with a given separation `R_w` of the sequence of the walks (`IsSeparatedWalkStep`), and the bounds of the separation and of the
block size which the walks use.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

/-! ### The numbers of the walk families and the steps -/

namespace WalkNumbers

namespace IsSmall

variable {d : WalkNumbers} {c a : ℝ}

end IsSmall

section Domains

variable {N : ℕ} {T : SeqDom}

end Domains

end WalkNumbers

/-- **The conditions of the Core on a step** (`def:step-setting`, `def:parameter-operators`(i),
`def:unit-walks`), for the walks with the block size `M_w = L^{m_w}`: the new sequence `S` has the
size `L`, the scale `n` is below `k` and `Ω_{n+2} = ∅`, the separation is `R ≥ 27`, the block size
`M = L^{m_M}` is at least `(20 + 2R_W)LM_w` with `R_W = 200L` and at least `ϱ`, and the separation
`27M/M_w` of the sequence of the walks is at least `R_w`.  (The Core's `20 M_w a_k < ℓ_𝕋` follows
from the bound on `M` and `m_M ≤ m_𝕋`.) -/
structure IsSeparatedWalkStep (L mw : ℕ) (ϱ : ℝ) (Rw : ℕ) (S : SeqDom) (n : ℕ) : Prop where
  /-- The size of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The scale is below `k`. -/
  lt_k : n < S.k
  /-- `Ω_{n+2} = ∅` (`def:step-setting`). -/
  Ω_eq_empty : S.Ω (n + 2) = ∅
  /-- The separation `R ≥ 27` (`def:step-setting`). -/
  le_R : 27 ≤ S.R
  /-- `M ≥ (20 + 2R_W)LM_w` (`def:parameter-operators`(i)). -/
  walkBlock_le : (20 + 2 * (200 * L)) * L * L ^ mw ≤ L ^ S.mM
  /-- `M ≥ ϱ`. -/
  le_blockSize : ϱ ≤ ((L ^ S.mM : ℕ) : ℝ)
  /-- The separation `27M/M_w` of the sequence of the walks is at least `R_w`. -/
  separation : Rw * L ^ mw ≤ 27 * L ^ S.mM

/-! ### Upstream's hypotheses on the walk sequence of a step -/

namespace IsSeparatedWalkStep

variable {L mw : ℕ} {ϱ : ℝ} {Rw : ℕ} {S : SeqDom} {n : ℕ}

theorem three_le_L (h : IsSeparatedWalkStep L mw ϱ Rw S n) : 3 ≤ L :=
  h.L_eq ▸ S.three_le_L

/-- The block size `M_w = L^{m_w}` of the walks is at most `M/L²`. -/
theorem add_two_le_mM (h : IsSeparatedWalkStep L mw ϱ Rw S n) : mw + 2 ≤ S.mM := by
  have hL := h.three_le_L
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < L)).1 (le_trans ?_ h.walkBlock_le)
  calc L ^ (mw + 2) = L * L * L ^ mw := by ring
    _ ≤ (20 + 2 * (200 * L)) * L * L ^ mw := by gcongr; omega

theorem mw_le_mM (h : IsSeparatedWalkStep L mw ϱ Rw S n) : mw ≤ S.mM :=
  (Nat.le_add_right _ _).trans h.add_two_le_mM

theorem two_le_mT (h : IsSeparatedWalkStep L mw ϱ Rw S n) : 2 ≤ S.mT :=
  ((Nat.le_add_left _ _).trans h.add_two_le_mM).trans S.mM_le

/-- `(20 + 2R_W)L ≤ M/M_w` with `R_W = 200L`. -/
theorem walkBlock_le_pow_sub (h : IsSeparatedWalkStep L mw ϱ Rw S n) :
    (20 + 2 * (200 * L)) * L ≤ L ^ (S.mM - mw) := by
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.walkBlock_le

variable (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **The separation of the walk sequence** (upstream's hypothesis `27(20 + 2R_W)L ≤ R` of the
walks, `R_W = 200L`): the walk sequence `retainedBaseReblock (oldSeq S n) m_w …` has the separation
`R M/M_w ≥ 27(20 + 2R_W)L`. -/
theorem walkBlock_le_walkR (h : IsSeparatedWalkStep L mw ϱ Rw S n) :
    27 * ((20 + 2 * (200 * L)) * L) ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  rw [h.L_eq]
  exact Nat.mul_le_mul h.le_R h.walkBlock_le_pow_sub

/-- **`2L ≤ R M/M_w`** (upstream's hypothesis `2 S.L ≤ R_T` of the walks, e.g. of
`WalkFamilies.gaugeY_Y`): the separation of the walk sequence of a step is at least
`27(20 + 2R_W)L ≥ 2L` (`walkBlock_le_walkR`). -/
theorem two_mul_L_le_walkR (h : IsSeparatedWalkStep L mw ϱ Rw S n) :
    2 * S.L ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  have := h.walkBlock_le_walkR hmw hC
  rw [h.L_eq]
  nlinarith

/-- **`22 M_w < M`** (upstream's hypothesis `22 L^{m_w} < L^{m_M}` of the walks, e.g. of
`WalkFamilies.gaugeY_Y`): `M ≥ (20 + 2R_W)L M_w` with `R_W = 200L`. -/
theorem twentyTwo_mul_pow_lt (h : IsSeparatedWalkStep L mw ϱ Rw S n) : 22 * S.L ^ mw < S.L ^ S.mM := by
  have hL := h.three_le_L
  have h22 : 22 < (20 + 2 * (200 * L)) * L := by nlinarith
  rw [h.L_eq]
  exact (Nat.mul_lt_mul_of_pos_right h22 (pow_pos (by omega) mw)).trans_le h.walkBlock_le

/-- **The separation of the walk sequence is at least `R_w`.** -/
theorem le_walkR (h : IsSeparatedWalkStep L mw ϱ Rw S n) :
    Rw ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).R := by
  change _ ≤ S.R * S.L ^ (S.mM - mw)
  have hL := h.three_le_L
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < L) mw)
  rw [h.L_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel h.mw_le_mM]
  exact h.separation.trans (Nat.mul_le_mul_right _ h.le_R)

end IsSeparatedWalkStep

end CoreLean.WilsonLoop

/-! ### The local domains are monotone in their numbers -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)

variable {ccube cE cGam ccube' cE' cGam' : ℝ}

variable {cP cP' γ γ' : ℝ}

end CoreLean.WalkFamilies

namespace CoreLean.WilsonLoop.WalkNumbers.IsSmall

open Lattices SeqDom SequenceAverages WalkBridge WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (G : GaugeGroup N)
  {d d₀ : WalkNumbers} {c a : ℝ}

end CoreLean.WilsonLoop.WalkNumbers.IsSmall

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ S.mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (retainedBaseReblock (oldSeq S n) mw hmw hC).L ^
    (retainedBaseReblock (oldSeq S n) mw hmw hC).mM}
  {hR : 12 * (retainedBaseReblock (oldSeq S n) mw hmw hC).L ≤
    (retainedBaseReblock (oldSeq S n) mw hmw hC).R}
  {hD : GridDirichlet (retainedBaseReblock (oldSeq S n) mw hmw hC) hM hR Set.univ} {RW : ℕ}
  {𝔔 𝔔' : DomFamily (S := retainedBaseReblock (oldSeq S n) mw hmw hC) (hM := hM) (hR := hR)
    (N := N)} {aw aw' : ℝ}

/-! ### Upstream's families of walk terms as our families -/

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {I : Type}
  {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad (retainedBaseReblock (oldSeq S n) mw hmw hC) N →
    (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (retainedBaseReblock (oldSeq S n) mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}

/-! ### Smaller local domains, a smaller `a_w` and a smaller rate -/

variable {F : DataFamily hD RW N}

/-! ### Larger constants -/

end CoreLean.WilsonLoop
