module

public import CoreLean.WilsonLoop.Core.ArgsAtBackground
public import CoreLean.WilsonLoop.Core.LayerArgPotentials
public import CoreLean.WilsonLoop.Core.ArgOuterField

@[expose] public section

/-!
# The potentials of the localised action at the background

Core, `prop:inner-exponent`, `prop:boundary-potentials-pairs`: at the arguments `((U, J(U)), 1, h)` of the background `U = U_{n+1}` the functions `𝐕(Y; q, B + a)` of the
pairs in the layers are the potentials of the background, and these read the fluctuation field on the bonds of `Y` only.

* `RepArgs.layerPair_ofBackground`: the pair of the arguments on a set `X` is the pair of the background.
* `layerArgPot_ofBackground`, `secondArgPot_ofBackground`: the values of the potentials.
* `cutOuterFd_eq_of_mem`: on the bonds near `Y` the part of the outer field is the outer field.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational Contracted Contracted.Grid WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}

omit [NeZero N] in
/-- **The pair of the background's arguments** on a set is the restriction of the background and its current. -/
theorem RepArgs.layerPair_ofBackground [NeZero N] {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {h : Fin j → Form1 N (SequenceAverages.N0 S)}
    (Z : Set (Tor (ellT S.L S.mT))) : (RepArgs.ofBackground hG (PairConcrete.aC S) U h).layerPair Z = currentPair S hG Z U := by
  unfold RepArgs.layerPair
  rw [RepArgs.config_ofBackground, RepArgs.current_ofBackground]
  rfl

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {h : Fin j → Form1 N (SequenceAverages.N0 𝒢.S)} {Y : Set 𝒢.Tr} {a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld} {A B : 𝒢.Fld}

/-- The pair on `Y` of the background's arguments. -/
theorem restrictPairTo_layerPair_ofBackground (hY : 𝒢.YMeets Y) :
    restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y ((RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h).layerPair (tilde 𝒢.S 𝒢.side Y)) = 𝒢.bg Y := by
  rw [RepArgs.layerPair_ofBackground]
  exact restrictPairTo_currentPair hG (subset_union_left) 𝒢.D.U

/-- **The localised action at the background's arguments** is the potential of the background, at a real field which agrees on `Y` with the field of the arguments. -/
theorem layerArgPot_ofBackground (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hY : 𝒢.YMeets Y)
    (h1 : 𝒢.IsRealField 𝒞.g 𝔫.εf (B + a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h))) (h2 : 𝒢.IsRealField 𝒞.g 𝔫.εf A)
    (hag : 𝒢.AgreeOn Y (B + a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h)) A) :
    layerArgPot 𝒱 𝒞 Y a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h) B = (𝒱.Vb 𝒢 𝒞 Y).V A := by
  unfold layerArgPot
  rw [restrictPairTo_layerPair_ofBackground hY]
  exact (((𝒱.clauses 𝒢).2.2.2.2.1 hbs Y hY).2 𝒞 _ h1).trans ((((𝒱.clauses 𝒢).1 𝒞 hargs).2.2 Y hY _ h1).2 A h2 hag).1

/-- **The second family at the background's arguments** is that of the background. -/
theorem secondArgPot_ofBackground (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1) {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (hE : 0 < E₀)
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hargs : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) (hY : 𝒢.YMeets Y)
    (h1 : 𝒢.IsRealField 𝒞.g 𝔫.εf (B + a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h))) (h2 : 𝒢.IsRealField 𝒞.g 𝔫.εf A)
    (hag : 𝒢.AgreeOn Y (B + a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h)) A) :
    secondArgPot 𝒱 𝒞 hE Y a (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) 𝒢.D.U h) B = secondPot 𝒱 𝒞 hE Y A := by
  have hb := ((𝒱.clauses 𝒢).2.2.2.2.1 hbs Y hY).2
  unfold secondArgPot
  rw [restrictPairTo_layerPair_ofBackground hY]
  refine Eq.trans ?_ (((second_family_background 𝒱 𝒞 hE hargs).2.2 Y hY _ h1).2 A h2 hag)
  unfold secondPairPot secondPot
  rw [hb (unitCouplings 𝒞 hE) _ h1, hb (negUnitCouplings 𝒞 hE) _ h1]

section Cut

variable {S : SeqDom} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {g ϑ : ℝ} {Sc Tc Bo Rc : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}

omit [NeZero N] in
/-- On the bonds of `Rc` the part of the outer field is the outer field. -/
theorem cutOuterFd_eq_of_mem [NeZero N] {b : Bd S n} (hb : b ∈ Rc) (x : RepArgs N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) j) :
    x.cutOuterFd hG hmw hC g ϑ Sc Tc Bo Rc i f b.1 b.2 = x.outerFd hG hmw hC g ϑ Sc Tc Bo i f b.1 b.2 := ite_eq_left hb

end Cut

end CoreLean.WilsonLoop

end
