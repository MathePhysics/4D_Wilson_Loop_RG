module

public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.BoundaryPotentials
public import CoreLean.LAIVTerm

/-!
# The potentials are continuous functions of the field `A`

`prop:cauchy-potentials`(iv), `prop:r-potentials`(ii), `prop:weighted-potentials`(ii), `prop:boundary-potentials`(iv) (Core,
`BALABAN_CORE.tex`): the potential of `Y` is a continuous function of `A` on the bonds in `Y`. The field with parameters is a
holomorphic function of the parameters and of the rows `𝔟(A)` (`paramField_joint_analyticAt`), the rows are continuous in `A`, and
the term of a jointly continuous family is continuous (`term_continuousAt_of_joint`).

The fields `A` are given by a continuous map `a` from a topological space `P`; for the potentials of an integral `P` is the set of the
real fields below the threshold.

* `continuousAt_rangedField`: the form `𝓗°(s)` is jointly continuous in `A` and `s`.
* `continuous_constituentPot_data`, `continuous_reachPot_data`: the two kinds of potentials.
* `reachPot_congr_data`, `boundaryPot_congr_data`: the potential of `Y` reads `A` at the bonds in `Y`.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

section Continuity

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {P : Type*} [TopologicalSpace P] {a : P → Form1 N (nn (hS S) S.mT S.k n)} {X Y Z : Finset (scaleGrid S n).Idx}

/-- The rows of a set are continuous if all the rows are. -/
theorem continuousAt_rowsOf {y₀ : P} {Z : Set (Tor (ellT (TT).L (TT).mT))} {f : P → LBond (TT) → Mat} (h : ContinuousAt f y₀) :
    ContinuousAt (fun y => rowsOf Z (f y)) y₀ := continuousAt_pi.2 fun c => (continuousAt_pi.1 h) c.val

/-- **The form `𝓗°(s)` is continuous in the field and the parameters.** -/
theorem continuousAt_rangedField {y₀ : P} {p : P → (scaleGrid S n).Idx → ℂ} (h : FieldData O U' v g (a y₀) X Z)
    (hrow : ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) (a y))) y₀)
    (hp : ContinuousAt p y₀) (hpn : ∀ c, ‖p y₀ c‖ < Real.exp κp) :
    ContinuousAt (fun y => rangedField O (Quad.move U' v) g (a y) X Z (p y)) y₀ := by
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  have hin : ContinuousAt (fun y => fun c : gT Z => p y (Function.invFun (gctr S n) c.1)) y₀ :=
    continuousAt_pi.2 fun c => (continuousAt_pi.1 hp) _
  have key : ∀ 𝔟 : P → LBond (TT) → Mat, ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y)) y₀ →
      (∀ c, 𝔟 y₀ c ∈ G.lieC) →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y₀)) ≤ c₁₂ →
      ContinuousAt (fun y => (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X))
        (gT Z) wH fH w0 f0 wT fT a₃ a₅
          (extendParam (S := TT) (gT Z) fun c => p y (Function.invFun (gctr S n) c.1)) (Quad.move U' v)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y))).val) y₀ := fun 𝔟 hc h𝔟 h𝔟s => by
    have h1 := (paramField_joint_analyticAt hG (O.pf _) (gT Z) h.gcells_subset U' v h.lie h.skew hadm
      (fun c => p y₀ (Function.invFun (gctr S n) c.1)) (fun c => hpn _)
      (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y₀)) (fun c => h𝔟 c.val) h𝔟s).continuousAt
    have h2 : ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y)) y₀ := hc
    exact ContinuousAt.comp (x := y₀) (f := fun y => ((fun c : gT Z => p y (Function.invFun (gctr S n) c.1)),
      rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 y))) h1 (hin.prodMk h2)
  exact (key _ hrow (rowsQ_mem _) (h.small' subset_rfl)).sub
    (key (fun _ => 0) continuousAt_const (zero_mem_lieC hG) (h.small_zero _))

/-- A term of the expansion of `s ↦ K(𝓗°(s))` is continuous in the field. -/
theorem continuous_term_ranged (hκ : 0 < κp) {K : Form1 N (SequenceAverages.N0 S) → ℂ} {σ₀ : Finset (scaleGrid S n).Idx}
    (hrow : ∀ y, ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) (a y))) y)
    (hd : ∀ y, FieldData O U' v g (a y) X Z)
    (hK : ∀ y, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ K (rangedField O (Quad.move U' v) g (a y) X Z p)) (σ : Finset {Δ // Δ ∈ σ₀}) :
    Continuous fun y => term (E := ℂ) Finset.univ.toList σ
      (fun s : {Δ // Δ ∈ σ₀} → ℂ => K (rangedField O (Quad.move U' v) g (a y) X Z (extPar s))) 0 := by
  have hs : ∀ s ∈ Metric.ball (0 : {Δ // Δ ∈ σ₀} → ℂ) (Real.exp κp), ∀ Δ, ‖s Δ‖ < Real.exp κp := fun s hs =>
    (pi_norm_lt_iff (Real.exp_pos _)).1 (mem_ball_zero_iff.1 hs)
  refine continuous_iff_continuousAt.2 fun y₀ => term_continuousAt_of_joint _ σ (Real.one_lt_exp_iff.2 hκ) isOpen_univ
    (Set.mem_univ y₀) (fun y _ s hsb => ?_) (fun x hx => ?_) fun i => by rw [Pi.zero_apply, norm_zero]; exact zero_le_one
  · exact AnalyticAt.comp_of_eq (hK y _ (norm_extPar_lt (Real.exp_pos _) (hs s hsb)))
      (analyticAt_rangedField (hd y) (analyticAt_extPar s) (norm_extPar_lt (Real.exp_pos _) (hs s hsb))) rfl
  · have hp := norm_extPar_lt (n := n) (Real.exp_pos κp) (hs x.2 hx.2)
    have h1 : ContinuousAt (fun z : P × ({Δ // Δ ∈ σ₀} → ℂ) => (extPar z.2 : (scaleGrid S n).Idx → ℂ)) x :=
      continuousAt_pi.2 fun Δ => ContinuousAt.comp_of_eq (analyticAt_extPar x.2 Δ).continuousAt continuousAt_snd rfl
    have h2 := continuousAt_rangedField (a := fun z : P × ({Δ // Δ ∈ σ₀} → ℂ) => a z.1) (y₀ := x) (hd x.1)
      (ContinuousAt.comp (x := x) (f := Prod.fst) (hrow x.1) continuousAt_fst) h1 hp
    exact (ContinuousAt.comp_of_eq (hK x.1 _ hp).continuousAt h2 rfl).continuousWithinAt

variable {ι : Type*} {T : Finset ι}

/-- **`prop:cauchy-potentials`(iv), continuity**: the potentials of the constituents of the step are continuous in the field. -/
theorem continuous_constituentPot_data (hκ : 0 < κp) {c : ι → StepConstituent N S n}
    (hrow : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (c i).X)) (gT (Y \ (c i).X)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) (a y))) y)
    (hd : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v g (a y) (c i).X (Y \ (c i).X))
    (hK : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c i).K (rangedField O (Quad.move U' v) g (a y) (c i).X (Y \ (c i).X) p)) :
    Continuous fun y => constituentPot O (Quad.move U' v) g (a y) T c Y := by
  rw [funext fun y => constituentPot_filter (O := O) (g := g) (A := a y) (T := T) (c := c) (Y := Y) (Quad.move U' v)]
  unfold constituentPot rangedPotential
  refine continuous_finsetSum _ fun i hi => continuous_finsetSum _ fun σ _ => Continuous.fun_const_smul ?_ _
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  exact continuous_term_ranged hκ (fun y => hrow y i hiT hiY) (fun y => hd y i hiT hiY) (fun y => hK y i hiT hiY) σ

/-- The potentials of the constituents with long links are continuous in the field. -/
theorem continuous_reachPot_data (hκ : 0 < κp) {c : ι → ReachConstituent N S n}
    (hrow : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → ContinuousAt (fun y => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (c i).X)) (gT (Y \ (c i).X)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v) (a y))) y)
    (hd : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v g (a y) (c i).X (Y \ (c i).X))
    (hK : ∀ y, ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c i).K (rangedField O (Quad.move U' v) g (a y) (c i).X (Y \ (c i).X) p)) :
    Continuous fun y => reachPot O (Quad.move U' v) g (a y) T c Y := by
  rw [funext fun y => reachPot_filter (O := O) (g := g) (A := a y) (T := T) (c := c) (Y := Y) (Quad.move U' v)]
  unfold reachPot rangedPotential
  refine continuous_finsetSum _ fun i hi => continuous_finsetSum _ fun σ _ => Continuous.fun_const_smul ?_ _
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  exact continuous_term_ranged hκ (fun y => hrow y i hiT hiY) (fun y => hd y i hiT hiY) (fun y => hK y i hiT hiY) σ

variable {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}

/-- The potential of `Y` of constituents with long links reads the field at the bonds in `Y`. -/
theorem reachPot_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z)
    (c : ι → ReachConstituent N S n) : reachPot O q g A₁ T c Y = reachPot O q g A₂ T c Y := by
  rw [reachPot_filter (T := T) (A := A₁) q, reachPot_filter (T := T) (A := A₂) q]
  unfold reachPot rangedPotential
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_
  have hX := (Finset.mem_filter.1 hi).2
  refine congrArg (fun F => _ • term (E := ℂ) Finset.univ.toList σ F 0) (funext fun s => ?_)
  refine congrArg (c i).K (rangedField_congr_data h3L hR8 hlev q (fun μ z hz hz' => ?_) _)
  rw [Finset.union_sdiff_of_subset hX] at hz hz'
  exact hA μ z hz hz'

/-- **`prop:boundary-potentials`(iv)**: `𝐕_𝐁(Y; A)` is a function of `A` on the bonds in `Y`. -/
theorem boundaryPot_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z)
    (τ : ι → BoundaryTerm N S n hj.le) : boundaryPot O q g A₁ T τ Y = boundaryPot O q g A₂ T τ Y :=
  reachPot_congr_data h3L hR8 hlev q hA _

end Continuity

end CoreLean.WilsonLoop

end
