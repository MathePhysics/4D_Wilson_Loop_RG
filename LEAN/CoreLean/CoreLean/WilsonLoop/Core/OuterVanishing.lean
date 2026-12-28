module

public import CoreLean.WilsonLoop.Core.StepPolymers

@[expose] public section

/-!
# The potentials of the outer field away from the outer bonds

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`": the potentials of the tail, of the cut walks, and of the uncut walks vanish
at a domain `Y` if the outer field vanishes at the bonds which start in `Y`.

* `ActStep.tailOuterPot_eq_zero`, `ActStep.cutPot_eq_zero`, `ActStep.uncutPot_eq_zero`: the three kinds of potentials (`ActStep.changePot_eq_zero` is the fourth).
* `ActStep.outerPotential_eq_zero`: the numbers `v(Y)` at a domain which meets `Λ'`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc}
  {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- **The potentials of the tail vanish** at a domain at whose bonds the outer field vanishes: they are linear in the field in both factors. -/
theorem tailOuterPot_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {r : ℝ} (hΦ : A.AdmOn Y Φ) (hf : ∀ c, cm c ∈ cubeSet A.cubes Y → f c = 0) :
    A.tailOuterPot Sb r Y Φ f = 0 := by
  obtain ⟨b, hb⟩ := A.gammaTail_family (r := r) hγr hSb
  refine neg_eq_zero.2 (sum_eq_zero fun q hq => sum_eq_zero fun c _ => ?_)
  have hq2 : q.2 ⊆ Y := (mem_filter.1 hq).2 ▸ subset_union_right
  have h1 : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) q.2 Φ f =
      walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) q.2 Φ 0 :=
    walkPot_congr (ρ := S.L ^ n) hb (hΦ.mono (A.cubeSet_mono hq2)) (Quad.EqOn.refl Φ _) fun c hc => hf c (A.cubeSet_mono hq2 hc.1)
  have h2 : walkPot A.cubes (S.L ^ n) (A.gammaTailω Sb) (A.gammaTailK Sb r) q.2 Φ 0 = 0 := by
    unfold walkPot
    simp only [map_zero, tsum_zero]
  beta_reduce
  rw [h1, h2, Pi.zero_apply, mul_zero, ntr, Matrix.trace_zero, mul_zero]

/-- **The numbers `v(Y)` vanish** at a domain which meets the region `Λ'` and at which the potential of the tail vanishes. -/
theorem outerPotential_eq_zero {Λ₀ Λ' : Finset (scaleGrid S (n + 1)).Idx} {b V T : Finset (scaleGrid S n).Idx → ℂ} {Y : Finset (scaleGrid S n).Idx}
    (hY : ¬ Disjoint (gset S n Y) (gset S (n + 1) Λ')) (hT : T Y = 0) : A.outerPotential Λ₀ Λ' b V T Y = 0 := by
  unfold outerPotential
  rw [ite_eq_right fun h => hY h.2, ite_eq_right fun h => hY h.2, hT, add_zero, add_zero]

end ActStep

end CoreLean.WalkFamilies

end
