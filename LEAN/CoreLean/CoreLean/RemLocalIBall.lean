module

public import CoreLean.RemVQuadDef
public import CoreLean.RemWfunBall
public import CoreLean.RemEfReal
public import CoreLean.RemRowsMemBall
public import CoreLean.RemFluctBall

@[expose] public section

/-! # `lem:remainder-local`(i) on the whole polydisc

"Both sides are holomorphic for `g‖A‖_∞ < r_*` by `eq:fluctuation-remainder`, Lemma `lem:haar-density` and (ii), with
the logarithms taken at their values at zero. Thus (i) follows on the whole polydisc." `𝐏^{(n)}` is holomorphic at
every `𝔤^c`-valued `A₀` with `g‖A₀‖ < r₁` (`fluctRemainder_analyticAt_of`): `‖C(gA₀)‖ < a₇`, the rows `ΛB'(gA₀)` are
`𝔤^c`-valued (`rows_mem_lieC_ball`) with `B_H‖ΛB'‖ ≤ B_H‖B'‖ < a₄`, where `𝖶` is holomorphic (`Wfun_analyticAt_small`),
the gauge-fixing terms are holomorphic, and the sum of the Jacobian terms is `Σ_Y𝐕_J(Y)`. The right side is holomorphic
there by (ii). The two sides agree near `0` (`remainder_local_iQ`), so they agree on the `𝔤^c`-valued forms of the ball
`‖A‖ < r₁/g`, which is convex, by the identity theorem.
* `remainder_local_i_ball`. -/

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

section Ball

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open Classical in
/-- **`lem:remainder-local`(i) on the polydisc `g‖A‖ < r₁`**, at a real setting, where the gauge-fixing terms and the
local terms are holomorphic there. -/
theorem remainder_local_i_ball {md : ℕ} (hmd : md ≤ S.mM)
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
    (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n)
    -- the polydisc
    (hg : 0 < g) {r₁ : ℝ} (hr₁ : 0 < r₁)
    -- the left side: a real setting, the first fixed point and the potential of the chart
    (hGc : IsClosed G.mats) (hσreal : σ.IsReal) {rL : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rL →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ rL / (16 * Lr (hS S)))
    (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ ≤ a7 (hS S) rM)
    (hFA : RetainedFixedOneAnalytic d)
    (hPot : RetainedPotentialProperties (S := (oldSeq (reblockOf S md hmd) n)) hG
      (retainedLinearisingRadius (oldSeq (reblockOf S md hmd) n).L d.c₄ d.κ d.κ' d.B)
      (fun A : lieForms (n := SequenceAverages.N0 (oldSeq (reblockOf S md hmd) n)) hG =>
        retainedPotentialPi (S := (oldSeq (reblockOf S md hmd) n)) hG ΩD U (current (PairConcrete.aC (oldSeq (reblockOf S md hmd) n)) hG U) d.D A.val))
    (hBH : 0 ≤ B_H)
    (hrW : B_H * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁) ^ 2) < a₄)
    -- the gauge-fixing terms and the local terms are holomorphic on the polydisc
    (hGa : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
        AnalyticAt ℂ (gaugeYW S n σ.cset σ.bset rM σ.Vref g y) A₀)
    (hVa : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      ∀ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        AnalyticAt ℂ (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y)
          A₀ ∧
        AnalyticAt ℂ (VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y) A₀) :
    ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖(g : ℂ) • A‖ < r₁ →
      fluctRemainder hG S n md hmd σ U d g A =
        ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
          (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y A +
            VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A) := by
  classical
  obtain ⟨r, hr, H⟩ := remainder_local_iQ S n mw hmw' hC hmd hG σ U d hM6 hnk hh hmT hj hrM hW hcritA hgood g hr₀
    hreal hD hPF hLoc hc₁₂ hκ1 hκ₁ hmn hnn U' v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit ha₃
    ha₄ ha₅ hγ0 F hF Yy hYy Yr hYr hMono hVref
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hK : 0 ≤ 2 * Lr (hS S) ^ 3 * Cul (hS S) rM := by positivity
  have ha7 := a7_pos (h := hS S) hrM
  -- the Jacobian terms are the sum of the `𝐕_J(Y)`
  have hJsum : ∀ A : Form1 N (nn (hS S) S.mT S.k n), ∑ r ∈ σ.cset.disjSum σ.bset, jacR hG σ g r A =
      ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A := by
    intro A
    rw [jacR_eq_W, hVref]
    unfold VJQ VJ
    exact (Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_powerset.2 (hYr r hr)) _).symm
  -- the left side is holomorphic on the polydisc
  have hLa : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      AnalyticAt ℂ (fluctRemainder hG S n md hmd σ U d g) A₀ := by
    intro A₀ hA₀ hA₀r
    have hgA0 := norm_nonneg ((g : ℂ) • A₀)
    have h1K : 0 < 1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM := by linarith only [hK]
    have hlt : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A₀‖ < (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ := mul_lt_mul_of_pos_left hA₀r h1K
    have hr1K : 0 ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ := (mul_pos h1K hr₁).le
    have ha8' : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ = 2 * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁) := by ring
    have hC1 : ‖σ.Cmap ((g : ℂ) • A₀)‖ < a7 (hS S) rM :=
      (norm_Cmap_le σ hh hmT hj hrM _).trans_lt (by linarith only [hlt, hr1K, ha8, ha8'])
    have hgAm : ∀ ν z, ((g : ℂ) • A₀) ν z ∈ G.lieC := fun ν z =>
      (G.lieCSubmodule hG).smul_mem (g : ℂ) ((mem_lieForms hG).1 hA₀ ν z)
    have hmem : ∀ c, constraintRowL S n (ΩD := ΩD) (Bprime σ ((g : ℂ) • A₀)) c ∈ G.lieC := fun c =>
      rows_mem_lieC_ball hG hGc S n σ hh hmT hj hσreal hLog hrM hrMG ha8 hgAm hA₀r c
    have hBq := norm_Bprime_quad σ hh hmT hj hrM ((g : ℂ) • A₀) (by linarith only [hlt, hr1K, ha8, ha8'])
    have hlay := layerNorm_constraintRow_le S n (Ω := ΩD) (Bprime σ ((g : ℂ) • A₀))
    have hsq : ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A₀‖) ^ 2 ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1K.le hgA0) hlt.le 2
    have hX : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A₀‖ + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A₀‖) ^ 2 ≤
        (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁ + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * r₁) ^ 2 :=
      add_le_add hlt.le (mul_le_mul_of_nonneg_left hsq hK)
    have hbs' : B_H * retainedLinearisingLayerNorm (S := oldSeq S n) ΩD (fun _ => 1)
        (constraintRowL S n (Bprime σ ((g : ℂ) • A₀))) < a₄ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hlay.trans hBq).trans hX) hBH) hrW
    have hW' := Wfun_analyticAt_small hG d hFA hPot hmem hbs'
    refine fluctRemainder_analyticAt_of hG S n md hmd σ U d hh hmT hj hrM g A₀ hC1 hW' (fun y hy => ?_) ?_
    · rw [gaugeY_eq_W]
      exact hGa A₀ hA₀ hA₀r y hy
    · have e : (fun A => ∑ r ∈ σ.cset.disjSum σ.bset, jacR hG σ g r A) =
          fun A => ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset, VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A :=
        funext hJsum
      rw [e]
      exact Finset.analyticAt_fun_sum _ fun Y hY => (hVa A₀ hA₀ hA₀r Y hY).2
  -- the right side is holomorphic on the polydisc
  have hRa : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      AnalyticAt ℂ (fun A => ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y A +
          VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A)) A₀ := fun A₀ hA₀ hA₀r =>
    Finset.analyticAt_fun_sum _ fun Y hY => (hVa A₀ hA₀ hA₀r Y hY).1.add (hVa A₀ hA₀ hA₀r Y hY).2
  -- the identity theorem on the `𝔤^c`-valued forms of the polydisc
  obtain ⟨Lf, hLf⟩ : ∃ Lf : Form1 N (nn (hS S) S.mT S.k n) → ℂ, Lf = fluctRemainder hG S n md hmd σ U d g :=
    ⟨_, rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ Rf : Form1 N (nn (hS S) S.mT S.k n) → ℂ, Rf = fun A => ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
      (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y A +
        VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr (Quad.move U' v) Y A) := ⟨_, rfl⟩
  have hLa' : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      AnalyticAt ℂ Lf A₀ := fun A₀ hA₀ hA₀r => hLf ▸ hLa A₀ hA₀ hA₀r
  have hRa' : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), A₀ ∈ lieForms hG → ‖(g : ℂ) • A₀‖ < r₁ →
      AnalyticAt ℂ Rf A₀ := fun A₀ hA₀ hA₀r => hRf ▸ hRa A₀ hA₀ hA₀r
  have H' : ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖A‖ < r → Lf A = Rf A := fun A hA hAr => by
    rw [hLf, hRf]; exact H A hA hAr
  obtain ⟨ι, hι⟩ : ∃ ι : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n),
      ∀ w, ι w = (w : Form1 N (nn (hS S) S.mT S.k n)) := ⟨(lieForms (n := nn (hS S) S.mT S.k n) hG).subtypeL, fun _ => rfl⟩
  have hgn : ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A‖ = g * ‖A‖ := fun A => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
  have hρ : 0 < r₁ / g := div_pos hr₁ hg
  have hU : ∀ w ∈ ball (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) (r₁ / g), ‖(g : ℂ) • ι w‖ < r₁ := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [hgn, hι]
    have e : ‖(w : Form1 N (nn (hS S) S.mT S.k n))‖ = ‖w‖ := rfl
    rw [e]
    calc g * ‖w‖ < g * (r₁ / g) := mul_lt_mul_of_pos_left hw hg
      _ = r₁ := by field_simp
  have hmem : ∀ w : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG), ι w ∈ lieForms hG := fun w => by
    rw [hι]; exact w.2
  have hFa : AnalyticOnNhd ℂ (Lf ∘ ι) (ball (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) (r₁ / g)) :=
    fun w hw => (hLa' (ι w) (hmem w) (hU w hw)).comp (ι.analyticAt w)
  have hGf : AnalyticOnNhd ℂ (Rf ∘ ι) (ball (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) (r₁ / g)) :=
    fun w hw => (hRa' (ι w) (hmem w) (hU w hw)).comp (ι.analyticAt w)
  have hnear : Lf ∘ ι =ᶠ[𝓝 0] Rf ∘ ι := by
    filter_upwards [ball_mem_nhds (0 : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) hr] with w hw
    rw [mem_ball_zero_iff] at hw
    have hw' : ‖ι w‖ < r := by rw [hι]; exact hw
    exact H' (ι w) (hmem w) hw'
  have hEq := hFa.eqOn_of_preconnected_of_eventuallyEq hGf (convex_ball _ _).isPreconnected (mem_ball_self hρ) hnear
  intro A hA hAr
  have hw : (⟨A, hA⟩ : ↥(lieForms (n := nn (hS S) S.mT S.k n) hG)) ∈ ball 0 (r₁ / g) := by
    rw [mem_ball_zero_iff]
    show ‖A‖ < r₁ / g
    rw [hgn] at hAr
    rw [lt_div_iff₀ hg]
    linarith only [hAr]
  have h := hEq hw
  simp only [Function.comp_apply, hι] at h
  rw [hLf, hRf] at h
  exact h

end Ball

end RetainedUnit
end CoreLean
