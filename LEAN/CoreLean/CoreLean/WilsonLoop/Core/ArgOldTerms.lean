module

public import CoreLean.WilsonLoop.Core.OldTermFunctions

@[expose] public section

/-!
# The potentials of the old boundary and relic terms at the arguments of a step

Core, `prop:boundary-potentials-pairs`, for the terms of the earlier scales with the functions of `OldTermFunctions`: the potentials are potentials of the arguments
(`IsArgPotential`), which is the form in which the parts of the new boundary term use them.

* `isArgPotential_oldTerms`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g b : ℝ} {Y' : Finset (scaleGrid S n).Idx}
  {A' : RepArgs N (SequenceAverages.N0 S) j → Form1 N (SequenceAverages.N0 S)}
  {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {α κ B₀ Bb η ts cζ : ℝ}

/-- **The potentials of the old boundary and relic terms are potentials of the arguments.** The terms `o i` have the properties of `def:other-terms`(ii), (iii), their
sets lie in the sets of the arguments, and at every argument of `𝒟` they are defined at the forms of the step (`hread`); the rest is the setting of the potentials at
the quadruple of the argument. -/
theorem isArgPotential_oldTerms {P : Type*} {h₀ : ℕ} {c C αm r : ℝ} (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hr : G.IsLogRadius r) (hc : c ≤ 1 / 2)
    (hcr : 2 * c ≤ r) (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D) (hY' : Cubes.IsConn Y')
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {o : ι → OldTerm N S n P} (hjo : ∀ i, (o i).j ≤ j) {p : P} (ho : ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → (o i).IsShaped G ∧ (o i).IsInside (hjo i) Y D Rb An)
    (hread : ∀ x ∈ 𝒟, x.IsBase G → ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → (o i).IsRead hG (hjo i) c αm fl p (τ i).dom (τ i).inner F.β ts (nearFactor S n F d₀) x)
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      BoundarySetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) x.U (A' x) α T
        (fun i => (τ i).withΦ ((o i).fn hG (hjo i) fl p (τ i).dom x) ((o i).formReads x)) near w d₀ Nc κ B₀ Bb η ts cζ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y' \ (τ i).idx.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y' \ (τ i).idx.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    (hκ₂ : 5 * (kappaC + 7) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts)
    (hb : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀) * Real.exp
          (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => boundaryPot O (RepArgs.quad (T := TT) x) g (B + a x) T
      (fun i => (τ i).withΦ ((o i).fn hG (hjo i) fl p (τ i).dom x) ((o i).formReads x)) Y') b :=
  isArgPotential_boundaryPot (V := fun x => x.U) hle hκ hmM hR ha hsub hY' hat (Φ := fun x i => (o i).fn hG (hjo i) fl p (τ i).dom x) (fun x i => (o i).formReads x)
    hs h16
    (fun x₀ W hW h₀ hz z₀ hz₀ i hi hY H hH h hh h1 h2 => OldTerm.fn_analyticAt K hSq hle (ho i hi hY).1 (Real.exp_pos _) hW
      (fun z hz' => hread _ (hz z hz') (h₀.ofCoords z) i hi hY) hz₀ hH hh h1 h2)
    (fun x hx x' hx' k1 k2 _ _ u s hu hs' hre hfl hsA hrel i hi hY H hH h hh h1 h2 h1' h2' => OldTerm.fn_rel K hSq hle hr hc hcr (ho i hi hY).1 (Real.exp_pos _)
      (ho i hi hY).2 k1 k2 (hread x hx k1 i hi hY) (hread x' hx' k2 i hi hY) hu hs' hre hfl hsA hrel hH hh h1 h2 h1' h2')
    hκ₂ hκp hη hb

end CoreLean.WilsonLoop

end
