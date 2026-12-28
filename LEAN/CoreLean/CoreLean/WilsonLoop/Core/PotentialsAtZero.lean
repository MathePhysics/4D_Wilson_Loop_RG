module

public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.PotentialContinuity
public import CoreLean.LAStepIdentity
public import CoreLean.LAConsZero

@[expose] public section

/-!
# The potentials of the ranged fields at the field zero

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`": the walk data `𝔟(q; A)` vanish at `A = 0`, so that the ranged fields and all the
potentials formed with them vanish at a fluctuation field which is zero on the bonds of the domain.

* `rangedField_zero`: the ranged field at `A = 0`.
* `constituentPot_eq_zero_of_field`: the potentials of constituents; those of the old `𝐑`-terms and of the weight are of this form.
* `reachPot_eq_zero_of_field`: the potentials of the old boundary terms.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ}
  {q : Quad (TT) N}

/-- **The ranged field at the fluctuation field zero** is zero, if the walk data vanish there. -/
theorem rangedField_zero (hb : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q 0 = 0) (X Z : Finset (scaleGrid S n).Idx) (p : (scaleGrid S n).Idx → ℂ) :
    rangedField O q g 0 X Z p = 0 := by
  unfold rangedField rangedFieldOf centreField
  rw [hb]
  exact sub_self _

/-- **The potentials vanish at the fields which vanish on the bonds of the domain.** -/
theorem constituentPot_eq_zero_of_field (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hb : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q 0 = 0) {Y : Finset (scaleGrid S n).Idx} {A : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A μ z = 0) {ι : Type*} (T : Finset ι) (c : ι → StepConstituent N S n) :
    constituentPot O q g A T c Y = 0 := by
  rw [constituentPot_congr_data (A₂ := 0) h3L hR8 hlev q hA T c]
  unfold constituentPot rangedPotential
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun σ _ => ?_
  have h1 : (c i).fn O q g 0 Y = fun _ => 0 := funext fun s =>
    (congrArg (c i).K (rangedField_zero hb _ _ _)).trans ((c i).vanishes 0 fun _ _ _ => rfl)
  exact (congrArg (fun f => _ • term Finset.univ.toList σ f 0) h1).trans ((congrArg (_ • ·) (term_zero _ _ _)).trans (smul_zero _))

/-- **The potentials of the old boundary terms vanish at the fields which vanish on the bonds of the domain.** -/
theorem reachPot_eq_zero_of_field (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hb : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g q 0 = 0) {Y : Finset (scaleGrid S n).Idx} {A : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A μ z = 0) {ι : Type*} (T : Finset ι) (c : ι → ReachConstituent N S n) :
    reachPot O q g A T c Y = 0 := by
  rw [reachPot_congr_data (A₂ := 0) h3L hR8 hlev q hA c]
  unfold reachPot rangedPotential
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun σ _ => ?_
  have h1 : (c i).fn O q g 0 Y = fun _ => 0 := funext fun s =>
    (congrArg (c i).K (rangedField_zero hb _ _ _)).trans ((c i).vanishes 0 fun _ _ _ => rfl)
  exact (congrArg (fun f => _ • term Finset.univ.toList σ f 0) h1).trans ((congrArg (_ • ·) (term_zero _ _ _)).trans (smul_zero _))

end CoreLean.WilsonLoop

end
