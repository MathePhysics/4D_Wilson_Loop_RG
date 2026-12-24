module

public import CoreLean.RemRowsGauge
public import CoreLean.DA4
public import CoreLean.PhiBox

@[expose] public section

/-! # The invariance of the cube functions

`lem:remainder-local`(ii), invariance: "the action and `a` are invariant (`lem:action`(ii)), `ℋ_n(s; ·)` is covariant
for `‖Ad_u^{±1}‖ ≤ 16` (`prop:parameter-field`(vi))". For a complex gauge transformation `u`:
* `Φ_□` is invariant under `(𝐔, 𝐀) ↦ (𝐔^u, Ad_u𝐀)`: `e^{ia₀Ad_u𝐀}𝐔^u = (e^{ia₀𝐀}𝐔)^u` (`expMul_gauge'`) and the
  weighted action is invariant (`actionW_gauge`) (`phiBox_gauge`);
* the restriction of a form to the bonds with first ends in a set commutes with `Ad_u` (`formP_AdF1`), and
  `rowAd u 0 = 0` (`rowAd_zero`);
* so if the data are covariant and `ℋ` at the data and at `0` is covariant, the centred cube function is invariant
  (`cubeFQ_gauge`).
* `phiBox_gauge`, `formP_AdF1`, `rowAd_zero`, `cubeFQ_gauge`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean

namespace DirectAction

variable {N n : ℕ} [NeZero N] [NeZero n]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Φ_□` is invariant**: `Φ_□(ζ, 𝐔^u, η, Ad_u𝐀) = Φ_□(ζ, 𝐔, η, 𝐀)`. -/
theorem phiBox_gauge (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) (A : Form1 N n) (u : Site n → GLN) :
    phiBox ζ (U.gauge u) η (AdF1 u A) = phiBox ζ U η A := by
  unfold phiBox
  rw [expMul_gauge', actionW_gauge, actionW_gauge]

end DirectAction

namespace WalkFamilies

open Lattices SeqDom

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The restriction to a set commutes with `Ad_u`.** -/
theorem formP_AdF1 (C : Set (Tor (ellT S.L S.mT))) (u : Site (SequenceAverages.N0 S) → GLN)
    (A : Form1 N (SequenceAverages.N0 S)) : formP C (AdF1 u A) = AdF1 u (formP C A) := by
  funext μ x
  simp only [formP, AdF1]
  split_ifs
  · rfl
  · simp [Ad]

/-- **`Φ_□` of a restricted form is invariant.** -/
theorem phiBox_formP_gauge [NeZero (SequenceAverages.N0 S)] (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (U : Config N (SequenceAverages.N0 S)) (a : ℝ) (C : Set (Tor (ellT S.L S.mT)))
    (u : Site (SequenceAverages.N0 S) → GLN) (H : Form1 N (SequenceAverages.N0 S)) :
    DirectAction.phiBox ζ (U.gauge u) a (formP C (AdF1 u H)) = DirectAction.phiBox ζ U a (formP C H) := by
  rw [formP_AdF1, DirectAction.phiBox_gauge]

omit [NeZero N] in
/-- `rowAd u 0 = 0`. -/
theorem rowAd_zero (Z : Set (Tor (ellT S.L S.mT))) (u : Site (SequenceAverages.N0 S) → GLN) :
    rowAd (N := N) Z u 0 = 0 := by
  funext c
  simp [rowAd, Ad]

end WalkFamilies

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`Φ_□` of the restriction to `Y_c(□)` of a form on `T^{(0)}` of the walk sequence is invariant.** -/
theorem phiBox_step_gauge (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (Φ : Quad (TT) N)
    (u : Site (SequenceAverages.N0 (TT)) → GLN) (H : Form1 N (SequenceAverages.N0 (TT))) :
    DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Φ.gauge u).U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (AdF1 (n := SequenceAverages.N0 (TT)) u H)) =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) Φ.U (a0 (oldSeq S n)) (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c) H) :=
  phiBox_formP_gauge (S := oldSeq S n) _ Φ.U _ _ u H

/-- **The centred cube function is invariant** under `(Φ, A) ↦ (Φ^u, A')` where the data are covariant,
`𝔟(Φ^u; A') = Ad_u𝔟(Φ; A)` on the rows of `Z(σ')`, and `ℋ` at the data and at `0` is covariant (at `0` with `rowAd u 0 = 0`). -/
theorem cubeFQ_gauge {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (u : Site (SequenceAverages.N0 (TT)) → GLN)
    (A A' : Form1 N (nn (hS S) S.mT S.k n)) (s : stepSigma0 S n mw hmw' hC hmn k → ℂ)
    (h𝔟 : rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Φ.gauge u) A') =
      rowAd (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) u
        (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A)))
    (hcov𝔟 : (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) (Φ.gauge u) (rowAd (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) u (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A)))).val =
      AdF1 u (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) Φ (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val)
    (hcov0 : (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) (Φ.gauge u)
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat))).val =
      AdF1 u (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) Φ (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat))).val) :
    cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Φ.gauge u) A' s =
      cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A s := by
  unfold cubeFQ
  rw [h𝔟, hcov𝔟, hcov0, phiBox_step_gauge, phiBox_step_gauge]

end Quad

end RetainedUnit
end CoreLean
