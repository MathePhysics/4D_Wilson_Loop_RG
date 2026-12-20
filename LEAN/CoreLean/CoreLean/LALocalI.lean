import CoreLean.LAOneCentre
import CoreLean.LAConsGoodBg
import CoreLean.LADirectBgHolo
import CoreLean.LAKCubeHolo
import CoreLean.RemRowsSupport
import CoreLean.RemRowsDecay

/-! # `prop:localised-action`(i): the identity at the background

BALABAN_CORE.tex, `prop:localised-action`(i): "For real `A` with `g‖A‖_∞ < ε^f`, with the functions `B'` and `𝔟` of
Lemma `lem:remainder-local` at the background, and with a minimal configuration `U_n` of the old sequence for the data
with the field `e^{iB'}V^{(n)}` at scale `n`,
`𝐏^{(n)}(g; A) + Σ_{τ ∈ 𝒯}(𝐄_τ(U_n) − 𝐄_τ(U_{n+1})) = Σ_Y 𝐕(Y; A)` (`eq:localised-action`)".

`localised_action_i`: with constants uniform in the setting, for every setting of `remainder_local_i` with the old terms of
`def:old-terms` on the sequence `S` (`Ω_{n+2} = ∅`), the gauges of the good cubes at the background (`BgCube`), the
background `U = U_{n+1}` regular and critical, the constants of the background small against the radii of the old terms,
and a configuration `U_n(A)` which is, for the real `A` near `0`, regular and critical for the old sequence and of the form
`(e^{ia₀𝓗_n}U_{n+1})^u` with the field `𝓗_n = 𝓗(𝔟(A)) − 𝓗(0)` of the critical solution (as `step_minimal_gauge` gives it
for a minimal configuration of the old sequence): there is `r > 0` such that for the real `A` with `‖A‖ < r`,
`𝐏^{(n)}(A) + Σ_{τ ∈ 𝒯}(𝐄_τ(U_n(A)) − 𝐄_τ(U)) = Σ_Y (𝐕_g(Y; A) + 𝐕_J(Y; A) + 𝐕_c(Y; A))`, the sum over the unions `Y` of
cubes of `π_n`, with the constituent part `𝐕_c = VconsQ` of the constituents of `def:constituents` (`consK12`, `consK3`,
their centres `consCc` and functions `consKf`).

Proof (as in the core): `remainder_local_i` gives `𝐏^{(n)} = Σ_Y(𝐕_g + 𝐕_J)`; `old_terms_division_bg` with the identity of the
terms treated directly (`direct_term_bg`) and `old_div_cons` give `Σ_τ(𝐄_τ(U_n) − 𝐄_τ(U)) = Σ_𝔠 𝖪_𝔠(𝓗_n)`;
`param_one_centre` identifies `𝓗_n` with `ℋ_n(1; 𝔟) − ℋ_n(1; 0)` at every centre; `sum_VconsQ` with `consGood_bg` gives
`Σ_Y 𝐕_c = Σ_𝔠 𝖪_𝔠(𝓗_n)`. The field bounds of `𝓗_n` at the size `η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟` come from
`fieldBounds_uniform`, `B_𝔟` bounding the rows, which are small for `A` near `0` (`rows_small_ball`).
* `bgHc`, `bgΘc`, `localised_action_i`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form `𝔥_□` of the gauge of a good cube at the background.** -/
def bgHc {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : RetainedSmallField.PairSetting hG S)
    (hn : n + 1 ≤ S.k) {αb : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 hn) k.1 αb αb (RetainedSmallField.baseSite S m k.1))
    (U : Config N (SequenceAverages.N0 S)) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) :
    Form1 N (SequenceAverages.N0 S) :=
  (gg m k).h (RetainedSmallField.cubeMkPair m k.1 0
      (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U)
      (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) (current (aC S) hG U)))
    (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U) 0

/-- **The gauge transformation `Θ_□` of a good cube at the background.** -/
def bgΘc {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : RetainedSmallField.PairSetting hG S)
    (hn : n + 1 ≤ S.k) {αb : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 hn) k.1 αb αb (RetainedSmallField.baseSite S m k.1))
    (U : Config N (SequenceAverages.N0 S)) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) :
    Site (SequenceAverages.N0 S) → Matˣ :=
  RetainedSmallField.cubeTheta (gg m k) (RetainedSmallField.cubeMkPair m k.1 0
      (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U)
      (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) (current (aC S) hG U)))
    (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U) 0

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`prop:localised-action`(i)** (see the module documentation). -/
theorem localised_action_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedGauge.RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₀ a Cg ρ Cct c₅ B₂ cbt : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧ 0 < Cct ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
(hmw : mw ≤ S.mM) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S mw hmw) n) hG U α₀ a₄ B_H C₆)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hM6 : 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM) (hnk : n ≤ (oldSeq S n).k)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hcritA : AnalyticAt ℂ (retainedCriticalSolution d) 0)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n mw hmw σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n mw hmw σ U d (σ.Cmap ((g : ℂ) • A)))
    -- the walk sequence and the families of `prop:parameter-field`
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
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
    -- the background quadruple and the expansions of `prop:parameter-field`(i) there
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v))
    (hexpH : IsWalkExpansion KH (Quad.move U' v)
      (LinearMap.toContinuousLinearMap (hpiD hG ((TT).ef ⁻¹' Set.univ) (Quad.move U' v))))
    (hHid : hpiD hG ((TT).ef ⁻¹' Set.univ) (Quad.move U' v) =
      dirichletHpi hG Set.univ (Quad.move U' v).U (Quad.move U' v).J)
    (Inv : (LBond (TT) → Mat) →L[ℂ] (LBond (TT) → Mat))
    (hexp0 : IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD (TT) hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        ((TT).ef ⁻¹' Set.univ) (PairConcrete.aC_ne (TT)))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar (TT) (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)))
    (hH0id : ∀ ν, dirichletH0 hG Set.univ (Quad.move U' v).U ν = SFBounds.GsD (TT) hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      ((TT).ef ⁻¹' Set.univ) (PairConcrete.aC_ne (TT)) (QseqStar (TT) (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG (TT) ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (gtD hG ((TT).ef ⁻¹' Set.univ) (Quad.move U' v))).comp
        (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U))))
    (hTid : gtD hG ((TT).ef ⁻¹' Set.univ) (Quad.move U' v) =
      retainedSecondProjectedGreen hG Set.univ (Quad.move U' v).U (Quad.move U' v).J)
    (hJ : (Quad.move U' v).J = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hsrc : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC (TT)) hG (Quad.move U' v).U)
    (hcrit : retainedSecondProjectedGreen hG Set.univ (Quad.move U' v).U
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
    -- the parameter field: monotonicity in the cubes, and the numbers of its bounds
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hC₁₉ : 0 ≤ C₁₉) (hL2T : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr1 : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9T : 9 ≤ (TT).L)
    (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    -- the rows of the constraint field at the background
    (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n) (hcO : ∀ c ∈ σ.cset, c ∈ cO S n)
    (hbO : ∀ b ∈ σ.bset, b ∈ bO S n)
    -- the sequence of the step and the old terms
    (hΩ2 : S.Ω (n + 2) = ∅) (hRS : 27 ≤ S.R) (hLS : 15 ≤ S.L) (hN4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6S : 6 ≤ S.L ^ S.mM)
    (hm₁ : m₁ ≤ S.mM) (hRM₁ : S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hPg : Q.P.Good)
    (hβd : Q.βd ≤ Q.P.βb) (hβd0 : 0 ≤ Q.βd) (hββ : β = Q.βd)
    (OD : RetainedSmallField.OldTermData S n)
    {α₀' α₁' E₀ κ : ℝ} (hα₀ : 0 < α₀') (hα₁ : 0 < α₁') (hα₀a : α₀' ≤ a) (hα₁a : α₁' ≤ a)
    (Tt : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀' α₁' E₀ κ)
    (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (hET : ∀ j, E j = (Tt j).E) (βs : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    -- the background `U = U_{n+1}` and its cubes
    (hreg₀ : RegularField S hG U Q.P.aV0) (hcrit₀ : CriticalField S hG U)
    {αb C₁₇ : ℝ} (hαb : 0 < αb) (hC₁₇ : 0 ≤ C₁₇) (hregα : RegularField S hG U αb)
    (hsm : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1)
    (h20 : 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅)
    (hαc : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt) (hαLc : (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt)
    (hαBc : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt)
    (hadmB : Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1')
    (haV1 : 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1)
    (hαbα : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀' / 2)
    (hsmallB : Cg * (C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀' α₁')
    (hsmallC : Cct * (C₁₇ * (S.L : ℝ) ^ S.mM * αb) < min 1 (min α₀' α₁'))
    (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb
        (RetainedSmallField.baseSite S m k.1))
    (hBg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      1 ≤ (m : ℕ) → RetainedSmallField.BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1
        (cc m k) (gg m k))
    -- the configuration `U_n(A)` of the old sequence
    (Un : Form1 N (nn (hS S) S.mT S.k n) → Config N (SequenceAverages.N0 S))
    (hUn : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      (∀ μ x, (retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
            (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
        retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d 0) μ x ∈ G.lie) ∧
      (∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
        Un A = (expMul (aC S) (retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
          retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d 0) U).gauge u) ∧
      RegularField (oldSeq S n) hG (Un A) Q.P.aV0 ∧
      CriticalField (oldSeq S n) hG (Un A)),
    ∃ r > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r →
      fluctRemainder hG S n mw hmw σ U d g A +
          ∑ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset,
            (RetainedSmallField.OldTerm.value hG OD E βs τ (Un A) -
              RetainedSmallField.OldTerm.value hG OD E βs τ U) =
        ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
          (Vg (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
            (fun k => cubeT (stepSigma0 S n mw hmw' hC hmn k)
              (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
                (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
                (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
              (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k))
            (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
            Yy (gaugeY S n σ g) Y A + VJ (σ.cset.disjSum σ.bset) Yr (jacR hG σ g) Y A +
          VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v)
            (RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
            (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
            (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
              (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) Y A)
 := by
  obtain ⟨c₀₁, a₁, Cg, ρ, hc₀₁, ha₁, hCg, hρ, hOD⟩ :=
    RetainedSmallField.old_terms_division_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct, hc₀₂, ha₂, hCct, hKA⟩ := RetainedSmallField.KCube_analytic_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hDB⟩ :=
    RetainedSmallField.direct_term_bg G hG hGc hconn R₀ P₀ hP₀ hSize hBox
  refine ⟨min c₀₁ c₀₂, min (min a₁ a₂) a₆, Cg, ρ, Cct, c₅, B₂, cbt, lt_min hc₀₁ hc₀₂, lt_min (lt_min ha₁ ha₂) ha₆,
    hCg, hρ, hCct, hc₅, hB₂, hcbt, ?_⟩
  intro S n mw hmw' hC hmw rM σ U α₀ a₄ B_H C₆ d inst0 hM6 hnk hh hmT hj hrM hW hcritA hgood g r₀ hr₀ hreal hM hR hD
    RW IH I0 IT ωH KH ω0 K0 ωT KT κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ a₃ a₅ hPF hLoc hc₁₂ κp hκ1 hκ₁ hmn U' v hUe hv
    hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit ha₃ ha₄ ha₅ hγ0 F hF Yy hYy Yr hYr hMono hC₁₉
    hL2T h27T hθ hr1 hc1 hL9T hRMT hVref hcO hbO hΩ2 hRS hLS hN4 hRMS h10 hM6S hm₁ hRM₁ hML Q hSL hSame hϱ hMQ hPg
    hβd hβd0 hββ OD α₀' α₁' E₀ κ hα₀ hα₁ hα₀a hα₁a Tt E hET βs cZ hreg₀ hcrit₀ αb C₁₇ hαb hC₁₇ hregα hsm h16 h20
    hαc hαLc hαBc hadmB haV1 hαbα hsmallB hsmallC cc gg hBg Un hUn
  classical
  have hn : n + 1 ≤ S.k := Nat.succ_le_of_lt hj
  -- (a) the remainder
  obtain ⟨r₁, hr₁, hRL⟩ := remainder_local_i S n mw hmw' hC hmw hG σ U d hM6 hnk hh hmT hj hrM hW hcritA hgood g hr₀
    hreal hD hPF hLoc hc₁₂ hκ1 hκ₁ hmn U' v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit
    ha₃ ha₄ ha₅ hγ0 F hF Yy hYy Yr hYr
  -- (b) the field with parameters of every centre at the parameters `1`
  obtain ⟨ρ₁, hρ₁, hP1⟩ := param_one_centre S n mw hmw' hC hmw hG σ U d hh hmT hj hrM g hD hPF hc₁₂ hκ1 hκ₁ hmn U'
    v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit ha₃ ha₄ ha₅ hγ0
  -- (c) the size of the fields
  set mα := min α₀' α₁' with hmαd
  have hmα : 0 < mα := lt_min hα₀ hα₁
  set γb := C₁₇ * (S.L : ℝ) ^ S.mM * αb with hγbd
  have hγb : 0 ≤ γb := by have := S.Lpos; positivity
  set ηT := min (min ((ρ * mα - Cg * γb) / (2 * Cg)) ((min 1 mα - Cct * γb) / (3 * Cct))) (c₁₅ * mα / 6) with hηTd
  have hηT : 0 < ηT := lt_min (lt_min (div_pos (by linarith) (by positivity)) (div_pos (by linarith) (by positivity)))
    (by positivity)
  have hηT1 : ηT ≤ (ρ * mα - Cg * γb) / (2 * Cg) := (min_le_left _ _).trans (min_le_left _ _)
  have hηT2 : ηT ≤ (min 1 mα - Cct * γb) / (3 * Cct) := (min_le_left _ _).trans (min_le_right _ _)
  have hηT3 : ηT ≤ c₁₅ * mα / 6 := min_le_right _ _
  have hT1 : Cg * (ηT + γb) < ρ * mα := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Cg)).1 hηT1
    linarith only [this, hsmallB]
  have hT2 : Cct * (ηT + ηT + γb) ≤ min 1 mα := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Cct)).1 hηT2
    linarith only [this, hsmallC]
  have hT3 : ηT < c₁₅ * mα / 3 := by
    have : 0 < c₁₅ * mα := mul_pos hc₁₅ hmα
    linarith only [hηT3, this]
  set Eη := 20 * C₁₉ * (WalkFamilies.walkSeq S n mw hmw' hC).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁)
    with hEηd
  have hEη : 0 ≤ Eη := by positivity
  obtain ⟨ρ₂, hρ₂, hsmall2⟩ := rows_small_ball hG S n σ hh hmT hj hrM g (η := ηT / (Eη + 1)) (by positivity)
  have hκ₁0 : 0 < κ₁ := by linarith only [hκ1, hκ₁]
  set r := min (min r₁ ρ₁) (min ρ₂ r₀) with hrd
  have hr : 0 < r := lt_min (lt_min hr₁ hρ₁) (lt_min hρ₂ hr₀)
  refine ⟨r, hr, fun A hAl hAr => ?_⟩
  have hAr₁ : ‖A‖ < r₁ := hAr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hAρ₁ : ‖A‖ < ρ₁ := hAr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hAρ₂ : ‖A‖ < ρ₂ := hAr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hAr₀ : ‖A‖ < r₀ := hAr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hAlc : A ∈ lieForms hG := fun μ x => GaugeGroup.lie_subset_lieC (hAl μ x)
  -- the field `𝓗_n` and the configuration `U_n`
  obtain ⟨hHnl, ⟨u, hu, hUnA⟩, hreg₁, hcrit₁⟩ := hUn A hAl hAr₀
  set Hn : Form1 N (SequenceAverages.N0 S) := retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
    retainedCriticalSolution (S := oldSeq (reblockOf S mw hmw) n) d 0 with hHnd
  have hHnc : ∀ μ x, Hn μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hHnl μ x)
  -- the rows
  set rows : LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Mat :=
    rowsAll (S := WalkFamilies.walkSeq S n mw hmw' hC) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
      (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) with hrowsd
  have hrowsQ : rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A = rows := by
    unfold rowsQ; rw [← hVref]; rfl
  obtain ⟨h𝔟l, h𝔟s, hcentre⟩ := hP1 A hAρ₁
  set Bb := retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
    (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A))))
    with hBbd
  have hBb0 : 0 ≤ Bb := retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _
  have hBbη : Bb < ηT / (Eη + 1) := (hsmall2 A hAρ₂).2.2
  have hEB : Eη * Bb ≤ ηT := by
    have h1 : Eη * Bb ≤ Eη * (ηT / (Eη + 1)) := mul_le_mul_of_nonneg_left hBbη.le hEη
    have h2 : Eη * (ηT / (Eη + 1)) ≤ ηT := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith only [hEη])]
      have e : ηT * (Eη + 1) = Eη * ηT + ηT := by ring
      rw [e]; linarith only [hηT]
    exact h1.trans h2
  have hBbZ : ∀ (Z : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT)))
      c, c.val.ac * ‖rowsOf Z rows c‖ ≤ Bb := fun Z c =>
    (WalkFamilies.layerNorm_ge Z _ c).trans (WalkFamilies.tripleLayerNorm_rowsOf_le Z _)
  have hlayerZ : ∀ (Z : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L
      (WalkFamilies.walkSeq S n mw hmw' hC).mT))) c, rowsOf Z rows c ≠ 0 →
      c.val.scale = n ∧ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc (layerInitialCenter c.val).1 = n :=
    fun Z c h => by
      rw [← hrowsQ] at h
      exact rowsQ_support S n mw hmw' hC hj hRMS hRMT hG σ.cset σ.bset hcO hbO rM g (Quad.move U' v) A c h
  -- the bounds of `𝓗_n` on a set of sites of scales at least `i` (`fieldBounds_uniform` at the centre `∅`)
  have hUG : ∀ μ x, U μ x ∈ G.carrier := fun μ x => hreg₀.1 μ x
  have hFBH : ∀ (X : Set (Tor (ellT S.L S.mT))) (i : ℕ),
      (∀ x ∈ RetainedSmallField.fineSet (WalkFamilies.walkSeq S n mw hmw' hC) X,
        i ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x ∧
          1 ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x) →
      4 * S.L ^ i < SequenceAverages.N0 S → RetainedSmallField.FieldBounds S X i U Q.βd ηT Hn := by
    intro X i hjX hNX
    have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))),
        (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (WalkFamilies.walkSeq S n mw hmw' hC) X ∧
          b.plus ∈ RetainedSmallField.fineSet (WalkFamilies.walkSeq S n mw hmw' hC) X) →
        γ'.length ≤ (WalkFamilies.walkSeq S n mw hmw' hC).L ^ i →
        ∀ Z : Mat, ‖Ad ((Quad.move U' v).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' _ _ Z => by
      have hW : (Quad.move U' v).U.hol γ' ∈ G.carrier := by
        rw [hUe]; exact WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hUG t
      rw [SmallPlaquettes.norm_Ad_unitary G hW]
      linarith [norm_nonneg Z]
    have hFB := WalkFamilies.fieldBounds_uniform hG (hPF (centreYc S n mw hmw' hC ∅)) hC₁₉ hL2T h27T hθ hr1
      (centreSigma0 S n mw hmw' hC hmn ∅) (centreSigma0_coe S n mw hmw' hC hmn ∅).le U' (fun _ => 1) v hv hskew
      (hadm.mono (Set.subset_univ _)) (fun _ => by rw [norm_one]; exact Real.one_lt_exp_iff.2 hκ₁0)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC ∅) (centreSigma0 S n mw hmw' hC hmn ∅)) rows)
      (fun c => h𝔟l c.val) (h𝔟s _) (hlayerZ _) hBb0 (hBbZ _) hc1 hL9T (hββ ▸ hβd0) hNX hjX hAd
    have hc := hcentre ∅
    rw [show rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC ∅) (centreSigma0 S n mw hmw' hC hmn ∅))
      (0 : LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Mat) = 0 from rfl] at hc
    rw [hc, hUe] at hFB
    have hle : 20 * C₁₉ * (WalkFamilies.walkSeq S n mw hmw' hC).toContSeq.c1 (1 / 2) (θ / 2) *
        Real.exp (112 * κ₁) * Bb ≤ ηT := hEB
    subst hββ
    exact ⟨hFB.sup.trans hle, hFB.grad.trans hle, hFB.holder.trans hle⟩
  -- the scales of the sites of the domains of the terms and of the cubes
  have hLpos := S.Lpos
  have hNle : ∀ i ≤ n, 4 * S.L ^ i < SequenceAverages.N0 S ∧ 4 * (S.L ^ i + 2) < SequenceAverages.N0 S :=
    fun i hi => by
      have h1 : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right hLpos hi
      constructor <;> omega
  have hsitesX : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD →
      ∀ x ∈ RetainedSmallField.fineSet (WalkFamilies.walkSeq S n mw hmw' hC) X,
        j ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x ∧
          1 ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x := fun j X z hτ x hx => by
    obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := hτ
    have h := le_sc_walk S n mw hmw' hC hjn ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
    exact ⟨h, le_trans hj1 h⟩
  have hsites4 : ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), 1 ≤ (m : ℕ) →
      ∀ x ∈ RetainedSmallField.fineSet (WalkFamilies.walkSeq S n mw hmw' hC) (RetainedSmallField.cube4 S m k.1),
        (m : ℕ) ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x ∧
          1 ≤ ((WalkFamilies.walkSeq S n mw hmw' hC).toDomSeq).sc x := fun m k hm1 x hx => by
    have hmn' : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
    have hmk : (m : ℕ) ≤ S.k := by omega
    have h := le_sc_walk S n mw hmw' hC hmn'
      (S.Ω_anti (Nat.le_succ _) (RetainedSmallField.cube4_sub_Omega S hmk k.1 k.2 hx))
    exact ⟨h, le_trans hm1 h⟩
  -- (d) the old terms: `Σ_τ(𝐄_τ(U_n) − 𝐄_τ(U)) = Σ_𝔠 𝖪_𝔠(𝓗_n)`
  have hDBi := fun j X z (hτ : (RetainedSmallField.OldTerm.triple j X z).Mem OD) =>
    hDB S Q hSL hSame hϱ hMQ hPg hRMS hβd0 hm₁ hRM₁ hRS hML hn hΩ2 OD U (Un A) hreg₀ hcrit₀ αb hαb hregα h20 hαc
      hαLc hαBc hadmB haV1 Hn u hu hHnl hUnA hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _))
      hαbα Tt E hET βs j X z hτ ηT hηT hT3.le
      (hFBH X j (hsitesX j X z hτ) (hNle j (by obtain ⟨-, h, -⟩ := hτ; exact h)).1)
      (hNle j (by obtain ⟨-, h, -⟩ := hτ; exact h)).2
  have hEq := hOD S Q hSL hSame hϱ hMQ h10 hβd hM6S hRMS hn hRS hΩ2 hLS hN4 OD U (Un A) hreg₀ hcrit₀ hreg₁ hcrit₁
    Hn u hu hHnl hUnA αb C₁₇ ηT hαb hC₁₇ hηT (hsm.trans (min_le_left _ _)) h16 cc gg hBg
    (fun m k hm1 => hFBH _ _ (hsites4 m k hm1) (hNle m (Nat.lt_succ_iff.1 m.2)).1) hα₀ hα₁
    (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))) (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _)))
    Tt E hET βs cZ hT1 fun j X z hτ _ => (hDBi j X z hτ).1
  have hcons := RetainedSmallField.old_div_cons hn hRS hΩ2 hLS hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U)
    (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset Hn hHnc
  have hOld := hEq.trans hcons
  -- (e) the constituent parts: `Σ_Y 𝐕_c(Y; A) = Σ_𝔠 𝖪_𝔠(𝓗_n)`
  have hT : ∀ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset, τ.Mem OD :=
    fun τ hτ => (Set.Finite.mem_toFinset _).1 hτ
  have h𝔟Q : ∀ c, rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A c ∈ G.lieC := by
    rw [hrowsQ]; exact h𝔟l
  have hβ0 : 0 ≤ β := hββ ▸ hβd0
  have hgoodC := consGood_bg S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g U' v A hPF hc₁₂.le
    hκ1 hκ₁ hv hskew hadm h𝔟Q (by rw [hrowsQ]; exact h𝔟s) hUe hUG hC₁₉ hL2T h27T hθ hr1
    (by rw [hrowsQ]; exact hlayerZ) hBb0 (by rw [hrowsQ]; exact hBbZ) hc1 hL9T hβ0 hN4 Q OD E βs cZ
    (bgHc Q hn gg U) (bgΘc Q hn gg U) hn hRS hΩ2 hLS _ hT hEB hEB
    (fun j X z hτ _ i H₀ hH₀ hF => (hDBi j X z hτ).2 i H₀ ηT hηT.le hT3 hH₀ (hββ ▸ hF))
    (fun x hm1 _ H₀ hH₀ hF => hKA S Q hSL hSame hϱ hMQ h10 hβd hβd0 hM6S U hUG αb C₁₇ hαb hC₁₇
      (hsm.trans (min_le_right _ _)) h16 x.1 (Nat.lt_of_lt_of_le x.1.2 hn) hm1 x.2.1 x.2.2 (cc x.1 x.2) (gg x.1 x.2)
      (hBg x.1 x.2 hm1) H₀ ηT ηT hηT hηT hH₀ (hNle x.1 (Nat.lt_succ_iff.1 x.1.2)).2 (hββ ▸ hF) hn hRS hΩ2 hLS OD
      x.1.2 E βs cZ hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) Tt hET (hT2.trans (min_le_left _ _))
      (hT2.trans (min_le_right _ _)))
  have hCc : ∀ i, consCc S n mw hmw' hC hmn i ⊆ (lat_piSide_finite (S := WalkFamilies.walkSeq S n mw hmw' hC) hmn).toFinset := by
    intro i
    rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i'⟩ | ⟨m, k⟩ <;> exact hatCells_sub S n mw hmw' hC hmn _
  have hV := sum_VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g U' v A hPF hLoc hMono
    hc₁₂.le hκ1 hκ₁ hv hskew hadm h𝔟Q (fun Yc σ' => by rw [hrowsQ]; exact h𝔟s _)
    (RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
    (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) hCc
    (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U)) hgoodC
  rw [hrowsQ] at hV
  have hsum : ∀ K : Finset (RetainedSmallField.ConsIdx S n),
      ∑ i ∈ K, RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U) i
        ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) fun _ => 1) (Quad.move U' v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i))) rows)).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) fun _ => 1) (Quad.move U' v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i))) 0)).val) =
      ∑ i ∈ K, RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U) i Hn :=
    fun K => Finset.sum_congr rfl fun i _ => by rw [hcentre (consCc S n mw hmw' hC hmn i)]
  rw [hsum, hsum] at hV
  rw [hRL A hAlc hAr₁, hOld, ← hV, ← Finset.sum_add_distrib]

end RetainedUnit
end CoreLean
