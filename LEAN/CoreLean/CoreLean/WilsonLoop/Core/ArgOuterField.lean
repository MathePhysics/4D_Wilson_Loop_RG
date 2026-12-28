module

public import CoreLean.WilsonLoop.Core.ReadInner
public import CoreLean.WilsonLoop.Core.RangedArgPotential

@[expose] public section

/-!
# The outer field as a field of the arguments

Core, `lem:component-weight`, `prop:boundary-potentials-pairs`. The outer field `σ(r, h)` of the arguments on a set of bonds of the scale `n` (`RepArgs.outerFd`), cut to a
set of bonds on which the boundary field is small, is a field of the arguments (`IsFieldArg`): it has its values in `𝔤^c`, it is holomorphic, and it is transformed by
`Ad_u`. The potentials of a domain `Y` are formed with the part of the outer field in `Y`.

* `RepArgs.cutOuterFd`: the part of the outer field on a set of bonds.
* `isFieldArg_cutOuterFd`.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable (hG hmw hC) in
/-- The part of the outer field `σ(r, h)` on the bonds of `Rc`. -/
def RepArgs.cutOuterFd (g ϑ : ℝ) (Sc Tc Bo Rc : Set (Bd S n)) (i : Fin j) (f : ScaleForms N (SequenceAverages.N0 (TT)))
    (x : RepArgs N (SequenceAverages.N0 (TT)) j) : Fd N S n :=
  WalkFamilies.cut Rc (x.outerFd hG hmw hC g ϑ Sc Tc Bo i f)

variable {g ϑ : ℝ} {Sc Tc Bo Rc : Set (Bd S n)} {i : Fin j} {f : ScaleForms N (SequenceAverages.N0 (TT))}
  {Y D : Finset (Site (SequenceAverages.N0 (TT)))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (TT)))} {An : Finset (Site (SequenceAverages.N0 (TT)))}
  {𝒟 : Set (RepArgs N (SequenceAverages.N0 (TT)) j)}

theorem RepArgs.cutOuterFd_of_mem {b : Bd S n} (h1 : b ∈ Rc) (h2 : b ∈ Bo) (x : RepArgs N (SequenceAverages.N0 (TT)) j) :
    x.cutOuterFd hG hmw hC g ϑ Sc Tc Bo Rc i f b.1 b.2 = x.outerAt hG g ϑ Sc Tc i f b (fineRec hmw hC b) := (ite_eq_left h1).trans (ite_eq_left h2)

theorem RepArgs.cutOuterFd_of_notMem {b : Bd S n} (h : ¬(b ∈ Rc ∧ b ∈ Bo)) (x : RepArgs N (SequenceAverages.N0 (TT)) j) :
    x.cutOuterFd hG hmw hC g ϑ Sc Tc Bo Rc i f b.1 b.2 = 0 := by
  by_cases h1 : b ∈ Rc
  · exact (ite_eq_left h1).trans (ite_eq_right fun h2 => h ⟨h1, h2⟩)
  · exact ite_eq_right h1

/-- **The part of the outer field on a set of bonds is a field of the arguments.** The hypotheses: the outer variable and the boundary field are small at the bonds of the
set, their sites lie in `Y`, and the bonds with a boundary field in the set which is read. -/
theorem isFieldArg_cutOuterFd (hg : 0 < g) (hsm : ∀ x ∈ 𝒟, ∀ b ∈ Rc, b ∈ Bo → x.SmallAt hG g i f (fineRec hmw hC b))
    (hh : ∀ x ∈ 𝒟, ∀ b ∈ Rc, b ∈ Bo → x.h i (fineRec hmw hC b).1 (fineRec hmw hC b).2 ∈ G.lieC) (hY : ∀ b ∈ Rc, b ∈ Bo → (fineRec hmw hC b).2 ∈ Y)
    (hR : ∀ b ∈ Rc, b ∈ Bo → b ∈ Sc → fineRec hmw hC b ∈ Rb i) :
    IsFieldArg (S := S) hG Y D Rb An f 𝒟 (fun x => x.cutOuterFd hG hmw hC g ϑ Sc Tc Bo Rc i f) := by
  refine ⟨fun x hx h1 h2 μ y => ?_, fun x₀ O hO h₀ hz z hz' => AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_,
    fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 => funext fun μ => funext fun y => ?_⟩
  · by_cases h : (μ, y) ∈ Rc ∧ (μ, y) ∈ Bo
    · exact (RepArgs.cutOuterFd_of_mem h.1 h.2 x) ▸ RepArgs.outerAt_mem hg (hsm x hx _ h.1 h.2) (h1.r_mem _) (hh x hx _ h.1 h.2)
    · exact (RepArgs.cutOuterFd_of_notMem h x) ▸ (G.lieCSubmodule hG).zero_mem
  · by_cases h : (μ, y) ∈ Rc ∧ (μ, y) ∈ Bo
    · exact (RepArgs.analyticAt_outerAt hg (hsm _ (hz z hz') _ h.1 h.2)).congr (Filter.Eventually.of_forall fun w => (RepArgs.cutOuterFd_of_mem h.1 h.2 _).symm)
    · exact analyticAt_const.congr (Filter.Eventually.of_forall fun w => (RepArgs.cutOuterFd_of_notMem h _).symm)
  · show _ = Ad _ _
    by_cases h : (μ, y) ∈ Rc ∧ (μ, y) ∈ Bo
    · refine (RepArgs.cutOuterFd_of_mem h.1 h.2 x').trans (Eq.trans ?_ (congrArg (Ad _) (RepArgs.cutOuterFd_of_mem h.1 h.2 x)).symm)
      exact k10.outerAt (k6 _) (hsm x hx _ h.1 h.2).F_mem (k8 (i + 1) (Nat.le_add_left 1 i) i.2 μ _ (hY _ h.1 h.2)) (hY _ h.1 h.2) (hR _ h.1 h.2)
    · refine (RepArgs.cutOuterFd_of_notMem h x').trans (Eq.trans ?_ (congrArg (Ad _) (RepArgs.cutOuterFd_of_notMem h x)).symm)
      exact (map_zero (RelativeAverage.AdL _)).symm

end CoreLean.WilsonLoop

end
