module

public import CoreLean.WilsonLoop.Core.ArgsAtBackground
public import CoreLean.WilsonLoop.Core.ArgLayer
public import CoreLean.WilsonLoop.Core.ArgOldTerms
public import CoreLean.WilsonLoop.Core.ArgWeight
public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.PotentialContinuity

@[expose] public section

/-!
# The potentials of the old terms and of the weight at the background

Core, `prop:r-potentials-pairs`, `prop:boundary-potentials-pairs`, `prop:weighted-potentials`: at the arguments `((U, J(U)), 1, h)` of the background `U` the potentials of
the old `𝐑`-terms, of the weight, and of the old boundary and relic terms are those of the exponent of the step, at any field which agrees with that of the arguments on
the bonds of the domain.

* `RepArgs.quad_ofBackground_move`: the quadruple of the background's arguments.
* `finerPot_eq_layerPot`: the potentials of the terms with a domain in the last layer have the form of those of the other `𝐑`-terms.
* `layerPot_ofBackground`, `weightedPot_ofBackground`, `boundaryPot_ofBackground`: the values.
* `OldTerm.fn_ofBackground`: the function of an old boundary or relic term.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput}

/-- **The quadruple of the background's arguments** in the form in which the exponent of a step has it. -/
theorem RepArgs.quad_ofBackground_move {T : SeqDom} {U : Config N (SequenceAverages.N0 T)} {h : Fin j → Form1 N (SequenceAverages.N0 T)} :
    (RepArgs.ofBackground hG (PairConcrete.aC T) U h).quad (T := T) = Quad.move U (bgV hG T U) :=
  RepArgs.quad_ofBackground.trans (move_bgV hG T U).symm

variable {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U₀ : Config N (SequenceAverages.N0 S)} {γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U₀ γ B₀ κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {g : ℝ} {U : Config N (SequenceAverages.N0 S)} {h : Fin j → Form1 N (SequenceAverages.N0 S)} {A A₁ A₂ : Fd N S n} {Y : Finset (scaleGrid S n).Idx}

/-- **The potentials of the terms with a domain in the last layer** are the potentials of the functions `𝐇 ↦ f(e^{ia₀𝐇}V, J(e^{ia₀𝐇}V))`. -/
theorem finerPot_eq_layerPot (q : Quad (TT) N) (V : Config N (SequenceAverages.N0 S)) (T : Finset (FinerIdx hj.le))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) :
    finerPot O q g A V T f hT Y = layerPot O q g A T (fun i => moveFn hG V (f i)) (fun i hi => ⟨(hT i hi).1, fun _ _ hH => (hT i hi).2.moveFn V hH⟩) Y := rfl

/-- The potentials of the terms in several layers read the field on the bonds of the domain. -/
theorem layerPot_congr_data (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z) (T : Finset (FinerIdx hj.le))
    (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ) (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) :
    layerPot O q g A₁ T Φ hT Y = layerPot O q g A₂ T Φ hT Y :=
  constituentPot_congr_data h3L hR8 hlev q hA _ _

/-- **The potentials of the old `𝐑`-terms at the background's arguments**. -/
theorem layerPot_ofBackground (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z) {T : Finset (FinerIdx hj.le)}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) :
    layerPot O (RepArgs.quad (T := TT) (RepArgs.ofBackground hG (PairConcrete.aC S) U h)) g A₁ T
        (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) (RepArgs.ofBackground hG (PairConcrete.aC S) U h))) (f i))
        (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y =
      layerPot O (Quad.move U (bgV hG (TT) U)) g A₂ T (fun i => moveFn hG U (f i)) (fun i hi => ⟨(hT i hi).1, fun _ _ hH => (hT i hi).2.moveFn U hH⟩) Y := by
  refine (layerPot_congr_data h3L hR8 hlev _ hA T _ _).trans ?_
  refine layerPot_congr_quad (RepArgs.quad_ofBackground_move (T := TT)) (funext fun i => ?_) _ _
  have h1 : quadPair (RepArgs.quad (T := TT) (RepArgs.ofBackground hG (PairConcrete.aC S) U h)) = (U, _root_.CoreLean.current (PairConcrete.aC S) hG U) :=
    Prod.ext (RepArgs.config_ofBackground (a := PairConcrete.aC (TT))) ((funext fun μ => funext fun z => RepArgs.quad_J (T := TT) _ μ z).trans
      (RepArgs.current_ofBackground (a := PairConcrete.aC (TT))))
  rw [h1]
  exact pairFn_current U (f i)

/-- **The potential of the weight at the background's arguments**. -/
theorem weightedPot_ofBackground (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z) (w : Site (SequenceAverages.N0 S) → ℝ) :
    weightedPot O (RepArgs.quad (T := TT) (RepArgs.ofBackground hG (PairConcrete.aC S) U h)) g A₁ w Y = weightedPot O (Quad.move U (bgV hG (TT) U)) g A₂ w Y :=
  (weightedPot_congr_data h3L hR8 hlev _ hA w).trans (congrArg (fun q : Quad (TT) N => weightedPot O q g A₂ w Y) (RepArgs.quad_ofBackground_move (T := TT)))

/-- **The potentials of boundary terms at the background's arguments**. -/
theorem boundaryPot_ofBackground {ι : Type*} (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z) (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le) :
    boundaryPot O (RepArgs.quad (T := TT) (RepArgs.ofBackground hG (PairConcrete.aC S) U h)) g A₁ T τ Y = boundaryPot O (Quad.move U (bgV hG (TT) U)) g A₂ T τ Y :=
  (boundaryPot_congr_data h3L hR8 hlev _ hA τ).trans (congrArg (fun q : Quad (TT) N => boundaryPot O q g A₂ T τ Y) (RepArgs.quad_ofBackground_move (T := TT)))

/-- The data of a move over the background's arguments. -/
theorem RepArgs.moveBase_ofBackground {j' : ℕ} (hj' : j' ≤ j) :
    (RepArgs.ofBackground hG (PairConcrete.aC S) U h).moveBase hG hj' = ⟨U, 0, 0, 1, fun i => h (Fin.castLE hj' i)⟩ := by
  have h1 : (RepArgs.ofBackground hG (PairConcrete.aC S) U h).current (PairConcrete.aC S) -
      _root_.CoreLean.current (PairConcrete.aC S) hG ((RepArgs.ofBackground hG (PairConcrete.aC S) U h).config (PairConcrete.aC S)) = 0 := by
    rw [RepArgs.config_ofBackground, RepArgs.current_ofBackground, sub_self]
  exact congrArg (fun D => (⟨U, 0, D, 1, fun i => h (Fin.castLE hj' i)⟩ : MoveBase N (SequenceAverages.N0 S) j')) h1

/-- **The function of an old boundary or relic term at the background's arguments** is, up to a constant, that of the move over the background with the boundary fields `h`. -/
theorem OldTerm.fn_ofBackground {P : Type*} (o : OldTerm N S n P) (hjo : o.j ≤ j) (fl : ScaleForms N (SequenceAverages.N0 S)) (p : P) (Xd : Set (Tor (ellT S.L S.mT))) :
    ∃ z : ℂ, ∀ H, o.fn hG hjo fl p Xd (RepArgs.ofBackground hG (PairConcrete.aC S) U h) H =
      boundaryMoveFn (S := oldSeq S n) hG o.B o.X fl p U 0 0 (bondsSet S Xd) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) 1 (fun i => h (Fin.castLE hjo i)) H - z := by
  refine ⟨if o.relic then (⟨U, 0, 0, 1, fun i => h (Fin.castLE hjo i)⟩ : MoveBase N (SequenceAverages.N0 S) o.j).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) 0 else 0,
    fun H => ?_⟩
  unfold OldTerm.fn
  rw [RepArgs.moveBase_ofBackground hjo]
  rfl

end CoreLean.WilsonLoop

end
