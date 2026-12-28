module

public import CoreLean.RemVQuadDef

@[expose] public section

/-! # The field with parameters at a constituent and the terms of its expansion

BALABAN_CORE.tex, proof of `prop:localised-action`, "The quadruples and the field": "For a centre `Y_c` and
parameters `s` as in Proposition `prop:parameter-field` we write `𝓗°(q; s; a) ≔ 𝓗_n(s; 𝔟(q; a)) − 𝓗_n(s; 0)`", and
"The expansions and the potentials": "For a constituent `𝔠` and a quadruple `q` at which it is formed, let
`f_𝔠(s) ≔ 𝖪_𝔠` at the pair of `q` and at the field `𝓗°(q; s; a)` with the centre `Y_𝔠`. […] So, with the terms
`eq:parameter-expansion`, `f_𝔠(1, …, 1) = Σ_{Y₀}f_{𝔠,Y₀}` (`eq:constituent-expansion`), the sum over the connected
unions `Y₀ ⊃ Y_𝔠` of cubes of `π_n`."

As for the cubes of the step (`stepCellsW`, `stepYc`, `stepSigma0`, `cubeFQ`, `cubeTQ`), for a finite set `C` of
centres of cubes of `π_n` (the centre of the constituent): `centreYc C` is the union of its cubes, `centreSigma0 C`
the cubes of `π_n` not in it (the cubes of the parameters), `fieldQ` the field `𝓗°` at a quadruple `Φ` and `A`,
formed with the function with parameters of a lift `σ'` (its parameters read through the restriction to `σ'`), and
`consTQ` the term `f_{𝔠,Y₀}` of a function `K` of the field (`𝖪_𝔠` at the pair of `Φ`), `Y₀ = Y_𝔠 ∪ σ`, nonzero only
for the `σ ⊆ σ₀` all of whose cells are joined to the centre inside `Y₀` (`reachCells`).
* `centreCells`, `centreYc`, `centreSigma0`, `fieldQ`, `consFQ`, `consTQ`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **The cells of a centre**: the centres of the cubes of `π_n` in a set `Ys` of such centres. -/
def centreCells (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Ys : Set (Tor (ellT (TT).L (TT).mT))) :
    Finset (Tor (ellT (TT).L (TT).mT)) :=
  (lat_piSide_finite (S := TT) hmn).toFinset.filter (· ∈ Ys)

/-- **The centre `Y_𝔠`**: the union of the cubes of `π_n` about the points of `C`. -/
def centreYc (C : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)) :=
  ⋃ c ∈ C, cell (piSide (S := TT) S.mM n) c

open Classical in
/-- **The cubes `σ₀(𝔠)` of the parameters**: the cubes of `π_n` not in `Y_𝔠`. -/
def centreSigma0 (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT))) :
    Finset (Tor (ellT (TT).L (TT).mT)) :=
  (lat_piSide_finite (S := TT) hmn).toFinset.filter
    (fun c => ¬ cell (piSide (S := TT) S.mM n) c ⊆ centreYc S n mw hmw' hC C)

/-- **The field `𝓗°(Φ; s; A) = 𝓗_n(s; 𝔟(Φ; A)) − 𝓗_n(s; 0)`** with the centre `Y_𝔠`, formed with the function with
parameters of the lift `σ'`. -/
def fieldQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n))
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) : Form1 N (SequenceAverages.N0 (TT)) :=
  (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
      (extendParam (finT σ') (restrLift σ' s)) Φ
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val -
    (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
      (extendParam (finT σ') (restrLift σ' s)) Φ
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat))).val

/-- **`f_𝔠(s)` of a lift**: the function `K` of the constituent (its `𝖪_𝔠` at the pair of `Φ`) at the field
`𝓗°(Φ; s; A)`. -/
def consFQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)) (A : Form1 N (nn (hS S) S.mT S.k n))
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) : ℂ :=
  K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g Φ A s)

open Classical in
/-- **The term `f_{𝔠,Y₀}`** of `eq:constituent-expansion`, `Y₀ = Y_𝔠 ∪ σ`: the term of the lift of `σ` of the
function `f_𝔠` of that lift, if every cell of `σ` is joined to `Y_𝔠` inside `Y₀`, and `0` otherwise. -/
def consTQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  cubeTQ (centreSigma0 S n mw hmw' hC hmn C)
    (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n (C : Set (Tor (ellT (TT).L (TT).mT)))
      (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
    (Finset.univ : Finset (centreSigma0 S n mw hmw' hC hmn C)).toList
    (fun σ' A => consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ' A) σ A

omit [NeZero N] in
open Classical in
/-- **`σ₀(𝔠)` is the set of the parameter cubes of `prop:parameter-field` for the centre `Y_𝔠`**, as `stepSigma0` for the
centres of the cubes of the step. -/
theorem centreSigma0_coe (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT))) :
    ((centreSigma0 S n mw hmw' hC hmn C : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) =
      WalkFamilies.paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := by
  ext c
  simp only [centreSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, WalkFamilies.paramCubes, Set.mem_ofPred_eq]

end RetainedUnit
end CoreLean
