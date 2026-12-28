module

public import CoreLean.RemLocalIFinal
public import CoreLean.RemCubeSigma
public import CoreLean.RemVCongr
public import CoreLean.RemJacQuad

@[expose] public section

/-! # The local terms of the remainder at a quadruple

`lem:remainder-local`(ii): the functions `𝐕_g(Y; ·)` and `𝐕_J(Y; ·)` are functions of the quadruples on `Y` and of `A`.
At a quadruple `Φ` of the walk sequence:
* the data `𝔟(Φ; A) = PΛB'(gA)` on the bonds of the layers, `B'` formed with the maps of the unit lattice at
  `V^{(n)} = Mⁿ(Φ.U)` (`rowsQ`);
* the centred cube function of a lift `σ'` of a cube of the step, formed with the function with parameters of `σ'` on
  `Y(σ')` and `Z(σ')`, its parameters read through the restriction to `σ'` (`cubeFQ`; F597);
* the gauge-fixing terms `gaugeYW` and the Jacobian terms `jacRW` at `V^{(n)} = Mⁿ(Φ.U)`;
and `𝐕_g`, `𝐕_J` are formed from these as in (i) (`VgQ`, `VJQ`), with the unions of F599 as data.
* `rowsQ`, `cubeFQ`, `VgQ`, `VJQ`. -/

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

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The data at a quadruple**: `𝔟(Φ; A) = PΛB'(gA)`, `B'` at `V^{(n)} = Mⁿ(Φ.U)` with the frame `(c', b')`. -/
def rowsQ (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ) (Φ : Quad (TT) N)
    (A : Form1 N (nn (hS S) S.mT S.k n)) : LBond (TT) → Mat :=
  rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
    (constraintRowL S n (BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A))))

/-- **The centred cube function of a lift `σ'` at a quadruple**: `Φ_□(ℋ(s|_{σ'}; 𝔟)|_{Y_c(□)}) − Φ_□(ℋ(s|_{σ'}; 0)|_{Y_c(□)})`
with the function with parameters of `σ'`. -/
def cubeFQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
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
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (s : stepSigma0 S n mw hmw' hC hmn k → ℂ) :
    ℂ :=
  DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) Φ.U (a0 (oldSeq S n))
      (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) Φ
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val) -
    DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) Φ.U (a0 (oldSeq S n))
      (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) Φ
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (0 : LBond (TT) → Mat))).val)

open Classical in
/-- **`𝐕_g(Y; Φ, A)`**: the cube terms of the lifts, the gauge-fixing terms at `Mⁿ(Φ.U)`, with the unions `Y_y`. -/
def VgQ {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    (Φ : Quad (TT) N) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  Vg (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
    (fun k => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
        (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
        (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A))
    (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
    Yy (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k Φ.U n) g) Y A

/-- **`𝐕_J(Y; Φ, A)`**: the Jacobian terms at `Mⁿ(Φ.U)` with the unions `Y_r`. -/
def VJQ (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
      Finset (Tor (ellT (TT).L (TT).mT)))
    (Φ : Quad (TT) N) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  VJ (cset.disjSum bset) Yr (jacRW hG cset bset rM (Vq (hS S) S.mT S.k Φ.U n) g) Y A



open Classical in
/-- **`lem:remainder-local`(i) with the local terms at a quadruple**: at the background quadruple, near `A = 0`,
`𝐏^{(n)}(g; A) = Σ_Y(𝐕_g(Y; q, A) + 𝐕_J(Y; q, A))` with `VgQ`, `VJQ` at `q = Quad.move U' v`, if
`V^{ref} = Mⁿ(U)` (`remainder_local_i`, `cube_term_sigma`, `Vg_congr`). -/
theorem remainder_local_iQ {md : ℕ} (hmd : md ≤ S.mM)
    {ΩD : Set (Tor (ellT (oldSeq (reblockOf S md hmd) n).L (oldSeq (reblockOf S md hmd) n).mT))} (hG : G.LieInput) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hnk : n ≤ (oldSeq S n).k)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hcritA : AnalyticAt ℂ (retainedCriticalSolution d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n md hmd σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n ΩD σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n md hmd σ U d (σ.Cmap ((g : ℂ) • A)))
    -- the walk sequence and the families of `prop:parameter-field`
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 < c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (hnn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    -- the background quadruple and the expansions of `prop:parameter-field`(i) there
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v))
    (hexpH : IsWalkExpansion KH (Quad.move U' v)
      (LinearMap.toContinuousLinearMap (hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))))
    (hHid : hpiD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      dirichletHpi (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (Inv : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat))
    (hexp0 : IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD (TT) hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar (TT) (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)))
    (hH0id : ∀ ν, dirichletH0 (S := TT) hG ΩD (Quad.move U' v).U ν = SFBounds.GsD (TT) hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      ((TT).ef ⁻¹' ΩD) (PairConcrete.aC_ne (TT)) (QseqStar (TT) (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG (TT) ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v))).comp
        (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U))))
    (hTid : gtD hG ((TT).ef ⁻¹' ΩD) (Quad.move U' v) =
      retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (hJ : (Quad.move U' v).J = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hsrc : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hcrit : retainedSecondProjectedGreen (S := TT) hG ΩD (Quad.move U' v).U
      (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) (current (PairConcrete.aC (TT)) hG (Quad.move U' v).U) = 0)
    (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) (hγ0 : 0 ≤ γ)
    -- the centred cube functions
    (F : ∀ k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n), Form1 N (nn (hS S) S.mT S.k n) →
      (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ)
    (hF : ∀ k A p, F k A p =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                (constraintRowL S n (Bprime σ ((g : ℂ) • A))))))).val) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (0 : LBond (TT) → Mat))).val))
    -- the unions of the gauge-fixing terms and of the Jacobian terms
    (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    (hYy : ∀ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1)), Yy y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Finset (Tor (ellT (TT).L (TT).mT)))
    (hYr : ∀ q ∈ σ.cset.disjSum σ.bset, Yr q ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    -- the monotonicity of the function with parameters, and the reference configuration
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n) :
    ∃ r > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r →
      fluctRemainder hG S n md hmd σ U d g A =
        ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
          (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y A +
            VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A) := by
  classical
  obtain ⟨r, hr, H⟩ := remainder_local_i S n mw hmw' hC hmd hG σ U d hM6 hnk hh hmT hj hrM hW hcritA hgood g hr₀
    hreal hD hPF hLoc hc₁₂ hκ1 hκ₁ hmn hnn U' v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit ha₃
    ha₄ ha₅ hγ0 F hF Yy hYy Yr hYr
  have hκ₁0 : 0 < κ₁ := by linarith only [hκ1, hκ₁]
  have hE := Real.exp_pos (112 * κ₁)
  obtain ⟨ρ, hρ, hsmall⟩ := rows_small_ball hG S n σ hh hmT hj hrM g (η := c₁₂ / Real.exp (112 * κ₁))
    (div_pos hc₁₂ hE)
  refine ⟨min r ρ, lt_min hr hρ, fun A hA hAr => ?_⟩
  rw [H A hA (hAr.trans_le (min_le_left _ _))]
  refine Finset.sum_congr rfl fun Y _ => ?_
  -- the gauge-fixing and Jacobian terms are those at `Mⁿ(U)`
  have hgau : gaugeY S n σ g = gaugeYW S n σ.cset σ.bset rM (Vq (hS S) S.mT S.k (Quad.move U' v).U n) g := by
    rw [gaugeY_eq_W, hVref]
  have hjac : jacR hG σ g = jacRW hG σ.cset σ.bset rM (Vq (hS S) S.mT S.k (Quad.move U' v).U n) g := by
    rw [jacR_eq_W, hVref]
  -- the cube terms agree on the ball of the radius `ρ`
  have hcube : ∀ (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (A' : Form1 N (nn (hS S) S.mT S.k n)),
      ‖A'‖ < ρ → ∀ σ'' : Finset (Tor (ellT (TT).L (TT).mT)),
      cubeT (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k) σ'' A' =
      cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' σ.cset σ.bset rM g
          (Quad.move U' v) A) σ'' A' := by
    intro k A' hA' σ''
    refine cubeT_eq_cubeTQ _ _ _ _ _ A' (fun σ' _ => ?_) σ''
    have hσ₀ : ((stepSigma0 S n mw hmw' hC hmn k : Finset (Tor (ellT (TT).L (TT).mT))) :
        Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    have hadm' := hadm.mono (Set.subset_univ (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k)
      (stepSigma0 S n mw hmw' hC hmn k : Set (Tor (ellT (TT).L (TT).mT)))))
    obtain ⟨-, -, hsm⟩ := hsmall A' hA'
    have h𝔟s : ∀ σ₁ : Finset (Tor (ellT (TT).L (TT).mT)), σ₁ ⊆ stepSigma0 S n mw hmw' hC hmn k →
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) σ₁)
          (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) σ₁) (rowsAll (S := TT)
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A')))))) ≤ c₁₂ := by
      intro σ₁ _
      have h1 := tripleLayerNorm_rowsOf_le (S := TT) (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) σ₁)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A'))))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (hsm Set.univ).le) hE.le
      rw [mul_div_cancel₀ _ hE.ne'] at h2
      exact h2
    have HS := cube_term_sigma (S := TT) hG (hPF (stepYc S n mw hmw' hC k)) (hMono (stepYc S n mw hmw' hC k)) hκ₁0
      (stepSigma0 S n mw hmw' hC hmn k) hσ₀ U' v hv hskew hadm'
      (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime σ ((g : ℂ) • A')))))
      (fun c => rowsProj_mem hG _ _) h𝔟s
      (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
      (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n))
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList σ'
    have hFk : F k A' = fun p =>
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U' v).U (a0 (oldSeq S n))
          (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
            (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT
              a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
                (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                  (constraintRowL S n (Bprime σ ((g : ℂ) • A'))))))).val) -
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U' v).U (a0 (oldSeq S n))
          (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
            (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT
              a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
                (0 : LBond (TT) → Mat))).val) := by
      funext p
      rw [hF k A' p, hUe]
    have hrows : rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A' =
        rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
          (constraintRowL S n (Bprime σ ((g : ℂ) • A')))) := by
      simp only [rowsQ, ← hVref]
      rfl
    rw [hFk]
    refine HS.trans ?_
    rw [← hrows]
    rfl
  have hnear : ∀ k σ'', (fun A' => cubeT (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k) σ'' A') =ᶠ[𝓝 0]
      (fun A' => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' σ.cset σ.bset rM g
          (Quad.move U' v) A) σ'' A') := fun k σ'' =>
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ) fun A' hA' =>
      hcube k A' (mem_ball_zero_iff.1 hA') σ''
  have hAρ : ‖A‖ < ρ := hAr.trans_le (min_le_right _ _)
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold VgQ
    rw [← hgau]
    exact Vg_congr (g : ℂ) _ _ _ _ _ _ (gaugeY S n σ g) (gaugeY S n σ g) Y A (fun k σ'' => hnear k σ'')
      (fun k σ'' => hcube k A hAρ σ'') (fun _ => Filter.EventuallyEq.rfl) (fun _ => rfl)
  · unfold VJQ
    rw [← hjac]

end Quad

end RetainedUnit
end CoreLean
