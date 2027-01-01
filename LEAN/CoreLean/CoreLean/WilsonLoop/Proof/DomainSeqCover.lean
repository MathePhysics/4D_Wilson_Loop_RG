module

public import CoreLean.CoverSetting
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.TorusAgreement

/-!
# Covers of domain sequences on a chain of tori

`CubeSystem.isCover_onTorus` gives the cover of exponent `b - a` for two ordered
members of the chain in [WL] `eq:beta-definition`. The consecutive case
`CubeSystem.isCover_onTorus_succ` has exponent one.

Only the geometry of [WL] `lem:infinite-volume`(ii) enters here. The block exponent
is common to the two sequences, while their domains and separations may differ.
Agreement of the families on small domains is a separate condition.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- On the tori of exponents `C.mT + a` and `C.mT + b`, the larger period is
`L ^ (b - a)` times the smaller one ([WL] `lem:infinite-volume`(ii)). -/
theorem CubeSystem.isCover_onTorus {C : CubeSystem} {a b : ℕ}
    {R R' e : ℕ} [NeZero R] [NeZero R']
    {he : e ≤ C.mT + a} {he' : e ≤ C.mT + b}
    (D : DomainSeq (C.onTorus (C.mT + a) (Nat.le_add_right _ _)).toScales e he R)
    (D' : DomainSeq (C.onTorus (C.mT + b) (Nat.le_add_right _ _)).toScales e he' R')
    (hab : a ≤ b) :
    Cover.IsCover D.toSeqDom D'.toSeqDom (b - a) where
  hL := rfl
  hk := rfl
  hmM := rfl
  hmT := by
    change C.mT + b = C.mT + a + (b - a)
    omega

/-- Consecutive tori in the chain of [WL] `eq:beta-definition` give a cover of exponent one. -/
theorem CubeSystem.isCover_onTorus_succ {C : CubeSystem} {a : ℕ}
    {R R' e : ℕ} [NeZero R] [NeZero R']
    {he : e ≤ C.mT + a} {he' : e ≤ C.mT + (a + 1)}
    (D : DomainSeq (C.onTorus (C.mT + a) (Nat.le_add_right _ _)).toScales e he R)
    (D' : DomainSeq (C.onTorus (C.mT + (a + 1)) (Nat.le_add_right _ _)).toScales e he' R') :
    Cover.IsCover D.toSeqDom D'.toSeqDom 1 := by
  simpa only [Nat.add_sub_cancel_left] using
    C.isCover_onTorus (a := a) (b := a + 1) D D' a.le_succ

end CoreLean.WilsonLoop
