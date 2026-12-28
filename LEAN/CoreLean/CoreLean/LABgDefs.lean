module

public import CoreLean.LALocalI
public import CoreLean.PairTerms3
public import CoreLean.LAStepObjs

@[expose] public section

/-! # The properties of the data and of the constituents at the background of a step

BALABAN_CORE.tex, `prop:localised-action`: the bound of the rows of `𝔟(A)` and the properties of the constituents, for the
objects of a step. (iii) proves them, and (i), the locality in `A`, and (iv) use them. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {hG : G.LieInput}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

omit [NeZero N] in
/-- The local domains at the radius `0` are small. -/
theorem qXT_zero_sub {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ccube cE γ β c : ℝ} {RX : ℕ}
    (hc : ccube ≤ c) (q : Cube S hM hR) :
    QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q := fun Φ hΦ => by
  have h := qXT_sub_qY q 0 hΦ
  unfold QY at h
  rw [ite_eq_left rfl] at h
  exact qSmall_mono_c hc h.1

section
variable {rM : ℝ} {F : WalkNums} {S : SeqDom} {n : ℕ} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S} {U : Config N (SequenceAverages.N0 S)}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

/-- **The rows of the data `𝔟(A)` are at most `c₁₂`** at the background, in the norm of every set `Z`. -/
def StepObjs.RowsLe {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) : Prop :=
  ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1)
    (rowsOf Z (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move (S := TT) U (bgV hG (TT) U)) A)) ≤ c₁₂

/-- **The constituents have the properties `ConsGood`** at the background and at `A`. -/
def StepObjs.TermsGood {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (OD : OldTermData S n)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (κ₁ : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) : Prop :=
  ∀ i ∈ consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ∪ consK3 S n,
    ConsGood S n mw hmw' hC O.hD (trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW))
      (tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb)
      (trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW))
      (tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb) (tωGt O.hD F.hRW F.hRXW)
      (tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb) a₃ a₅ hG hmn O.σ.cset O.σ.bset rM g
      (Quad.move (S := TT) U (bgV hG (TT) U)) A κp κ₁ (consCc S n mw hmw' hC hmn i)
      (consKf (S := S) hG Q OD E β O.cZ U (bgHc Q (Nat.succ_le_of_lt hj) O.gg U)
        (bgΘc Q (Nat.succ_le_of_lt hj) O.gg U) i)
end

end RetainedUnit
end CoreLean

end
