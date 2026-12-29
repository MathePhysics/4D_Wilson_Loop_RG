module

public import CoreLean.P3B28a
public import CoreLean.P3B4
public import CoreLean.WilsonLoop.Core.BoxPairReal
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The trivial configuration as a base of the background field

The proof of `prop:box-general`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies
`thm:background-field` "on the support `Λ_X` and at this base", the trivial configuration, and gets
a gauge transformation with values in the group.  This file has the first fact for every sequence of
domains and every support; the second is `DomainSeq.exists_moveGauge_one_mem`
(`Core/MoveGaugeBlock.lean`).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isSupportBackgroundBase_one`: the trivial
  configuration is a base of the background field on every support.

## References

* Core, `prop:box-general`(iii), `thm:background-field`, `thm:support`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {G : GaugeGroup N}

/-- **The trivial configuration is a base of the background field** (Core, `thm:background-field`,
`thm:support`, `def:pair-setting`) on every support of a sequence, on the polydiscs of radius
`C_dε`, `C'_dε ≤ a^v_1`: it is minimal for the trivial data. -/
theorem _root_.CoreLean.WilsonLoop.HasSupportMovedMinimiser.isSupportBackgroundBase_one
    [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (h : HasSupportMovedMinimiser K hr hG Kd)
    (hD : D.FitsBlock L K.eM₁ K.R₂) (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e)
    (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) :
    D.IsSupportBackgroundBase hG W.sites K.a₀v 1 1 (Kd.Cd * ε) Kd.B₆ :=
  h D hD heM₁ W hM hR 1 _ ε hε hCd' ((isRegularData_one hr D W.sites).mono hε)
    (isMinimal_one hr D W.sites hG K.a₀v_pos.le) 1 rfl

end DomainSeq

end CoreLean.WilsonLoop
