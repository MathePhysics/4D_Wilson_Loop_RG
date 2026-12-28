module

public import CoreLean.LAConsts
public import CoreLean.LALocalI
public import CoreLean.RemLocalWrap
public import CoreLean.LAStepSizes
public import CoreLean.LAStepBg
public import CoreLean.LAV4
public import CoreLean.LAStepIdentity

@[expose] public section

/-! # `prop:localised-action`(i): the identity as a sum over the domains which meet `Λ`

BALABAN_CORE.tex, `prop:localised-action`(i), `eq:localised-action`: for real `A` with `g‖A‖` small,
`𝐏^{(n)}(g; A) + Σ_{τ ∈ 𝒯}(𝐄_τ(U_n) − 𝐄_τ(U_{n+1})) = Σ_Y 𝐕(Y; A)`, the sum over the `Y ∈ 𝐃_n` which meet `Λ`, with
`𝐕 = 𝐕_g + (𝐕_J + 𝐕_c)`.
* `step_identity` : the identity, from `lem:remainder-local`(i) (`remainder_local`), the old terms (`localised_action_i`),
  and the sum over the domains (`background_sum`). -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The identity (i)** (see the module documentation). The chart `d` enters through its facts (`ChartFacts.fluct_inputs`,
`ChartFacts.min_inputs`), the background quadruple through `StepBg`, the sizes through `StepSizes`. The hypotheses `hrow`
and `hgood` are among the conclusions of (iii). -/
theorem step_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM)
    (R₀ : SeqDom) (hL28 : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ}
    (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₀r Krl cm c₀ a Cg ρ Cct c₅ B₂ cbt c₁₅ : ℝ, 0 < c₀r ∧ 1 ≤ Krl ∧ 0 < cm ∧ 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧ 0 < Cct ∧
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < c₁₅ ∧
    ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hj : n < S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {θ Cs δs : ℝ}
      (hsz : StepSizes S n mw hmw' hC θ m₁ R₁ Cs δs) (hRS : 27 ≤ S.R) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hΩ2 : S.Ω (n + 2) = ∅) (hSL : S.L = R₀.L) {RW RX : ℕ} {ccube cE γ β : ℝ}
      (hQS : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₀r 9 q)
      (hLD : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
      -- the families of `prop:parameter-field`
      {κp κ₁ B δ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
      {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ω0 : I0 → RWalk hD RW}
      {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ωT : IT → RWalk hD RW}
      {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
        Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {c₁₂ C₁₉ a₃ a₅ : ℝ}
      (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
      (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
      (hMono : ∀ Yc, PFMono hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
      (hθ : 0 < θ) (hC₁₉ : 0 ≤ C₁₉) (hc₁₂ : 0 < c₁₂) (ha₃ : 0 < a₃) (ha₅ : 0 < a₅) (hκ₁ : 2 ≤ κ₁)
      (hκp : κp = κ₁ + 1 / 2) {a₄ B_H : ℝ} (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H) (hγ0 : 0 ≤ γ)
      (hγ : γ ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁)
      (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ) (hg : 0 < g)
      -- the background
      (U' : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
      (U : Config N (SequenceAverages.N0 S)) (hBG : StepBg hG (TT) hD RW RX ccube cE γ β KH K0 KT U' v U)
      -- the coordinate setting
      (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT)
      (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n) (hcO : ∀ c ∈ σ.cset, c ∈ cO S n)
      (hbO : ∀ b ∈ σ.bset, b ∈ bO S n) (hσ : σ.IsReal) {rL : ℝ}
      (hLog : ∀ W : Matˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rL → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
      (hrMG : rM ≤ rL / (16 * Lr (hS S)))
      (hVgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
        GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
      -- the chart
      {md : ℕ} (hmd : md ≤ S.mM) {α₀ C₆ a₅' B₅ : ℝ}
      (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD)
      (hd : ChartFacts d a₅' B₅)
      (hW : ChartActionCubic hG d)
      (hcritA : ChartSolutionAnalytic d)
      (hreal : ∃ r₀ > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
        EfF hG S n md hmd σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n ΩD σ U (σ.Cmap ((g : ℂ) • A)) +
          ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n md hmd σ U d (σ.Cmap ((g : ℂ) • A)))
      -- the old terms
      (Q : PairSetting hG S) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hPg : Q.P.Good) (hβd : Q.βd ≤ Q.P.βb) (hβd0 : 0 ≤ Q.βd)
      (hββ : β = Q.βd) (OD : OldTermData S n)
      {α₀' α₁' E₀ κ : ℝ} (hα₀ : 0 < α₀') (hα₁ : 0 < α₁') (hα₀a : α₀' ≤ a) (hα₁a : α₁' ≤ a)
      (Tt : ∀ j : ℕ, OldFamily (S := S) Q j α₀' α₁' E₀ κ) (βs : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      -- the cubes of the background
      {W : Set (Site (SequenceAverages.N0 S))} (hWn : SupportNear S W)
      (hreg₀ : RegularOn S hG W U Q.P.aV0) (hcrit₀ : CriticalField S hG U)
      (hargs : BgArgs OD Tt U)
      {αb C₁₇ : ℝ} (hαb : 0 < αb) (hC₁₇ : 0 ≤ C₁₇) (hregα : RegularOn S hG W U αb)
      (hsm : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1)
      (h20 : 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅)
      (hαc : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt) (hαLc : (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt)
      (hαBc : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt)
      (hadmB : Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1')
      (haV1 : 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1)
      (hαbα : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀' / 2)
      (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
        CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb (baseSite S m k.1))
      (hBg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
        1 ≤ (m : ℕ) → BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (cc m k) (gg m k))
      -- the numbers of the rows
      {η : ℝ} (hη : 0 < η)
      (hηc : ∀ x : ℝ, 0 ≤ x → x < η → Real.exp (112 * κp) * x ≤ c₁₂ ∧ C₁₉ * Real.exp (16 * κp) * x ≤ min a₄ a₅ ∧
        C₁₉ * Real.exp (112 * κp) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
          (C₁₉ * Real.exp (16 * κp) * x) + (C₁₉ * Real.exp (16 * κp) * x) ^ (2 : ℕ)) ≤ a₄ ∧
        C₁₉ * Real.exp (112 * κp) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
          (C₁₉ * Real.exp (16 * κp) * x) + (C₁₉ * Real.exp (16 * κp) * x) ^ (2 : ℕ)) + C₁₉ * Real.exp (16 * κp) * x <
          min a₃ (2 * a₄))
      {ηT : ℝ} (hηT : 0 < ηT) (hT1 : Cg * (ηT + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀' α₁')
      (hT2 : Cct * (ηT + ηT + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1) (hNtm : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀' α₁') (hT3 : ηT < c₁₅ * min α₀' α₁' / 3)
      -- the field
      (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ x, A μ x ∈ G.lie)
      (hAr : ‖(g : ℂ) • A‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁)
      (hAη : retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) < η)
      (hEB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
        retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) ≤ ηT)
      (hrow : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1)
        (rowsOf Z (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A)) ≤ c₁₂)
      (hgood : ∀ i ∈ consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ∪ consK3 S n,
        ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v) A
          κp κ₁ (consCc S n mw hmw' hC hmn i)
          (consKf (S := S) hG Q OD (fun j => (Tt j).E) βs cZ U (bgHc Q (Nat.succ_le_of_lt hj) gg U)
            (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i))
      -- the configuration `U_n` of the old sequence
      (Un : Config N (SequenceAverages.N0 S))
      (hUn : (∀ μ x, (retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
          retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0) μ x ∈ G.lie) ∧
        (∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
          restrictSupport S W Un = restrictSupport S W ((expMul (aC S)
            (retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
              (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG
                (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
            retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0) U).gauge u)) ∧
        RetainedBaseFieldBounds (S := oldSeq S n) hG W Un Q.P.aV0 ∧ CriticalField (oldSeq S n) hG Un)
      -- the field vanishes off the unions which meet `Λ`
      (Λ : Set (Tor (ellT S.L S.mT)))
      (hΛ : ∀ Y, IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y → Y ∩ Λ = ∅ → ∀ μ z, levelPoint S n z ∈ Y → A μ z = 0),
      fluctRemainder hG S n md hmd σ U d g A +
          ∑ τ ∈ (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset,
            (OldTerm.value hG OD (fun j => (Tt j).E) βs τ Un - OldTerm.value hG OD (fun j => (Tt j).E) βs τ U) =
        ∑ᶠ (Y : Set (Tor (ellT S.L S.mT))) (_ : IsLocDomain S n Y ∧ (Y ∩ Λ).Nonempty),
          (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U' v)
              (cellsOf S n hmn Y) A +
            (VJQ S n mw hmw' hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U' v) (cellsOf S n hmn Y) A +
            VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v)
              (consK12 OD (oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset) (consK3 S n)
              (consCc S n mw hmw' hC hmn)
              (consKf (S := S) hG Q OD (fun j => (Tt j).E) βs cZ U (bgHc Q (Nat.succ_le_of_lt hj) gg U)
                (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) (cellsOf S n hmn Y) A)) := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, hc₀r, hcm, -, -, -, -, -, hK1, hRL⟩ :=
    remainder_local G hG hGc hconn hN h h28 rM hrM
  obtain ⟨c₀, a, Cg, ρ, Cct, c₅, B₂, cbt, c₁₅, hc₀, ha, hCg, hρ, hCct, hc₅, hB₂, hcbt, hc₁₅, hLA⟩ :=
    localised_action_i G hG hGc hconn hN R₀ (by omega) P₀ hP₀ hSize hBox
  refine ⟨c₀r, Krl, cm, c₀, a, Cg, ρ, Cct, c₅, B₂, cbt, c₁₅, hc₀r, hK1, hcm, hc₀, ha, hCg, hρ, hCct, hc₅, hB₂, hcbt,
    hc₁₅, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR ΩD hD hWD θ Cs δs hsz hRS h10 hΩ2 hSL RW RX ccube cE γ β hQS hLD κp κ₁ B δ IH I0 IT ωH KH
    ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hLoc hMono hθ hC₁₉ hc₁₂ ha₃ ha₅ hκ₁ hκp a₄ B_H ha₄ hBH hγ0 hγ hmn g hg U' v U hBG σ
    hh hmT hVref hcO hbO hσ rL hLog hrMG hVgood md hmd α₀ C₆ a₅' B₅ d hd hW hcritA hreal Q hSame hϱ hMQ hPg hβd hβd0
    hββ OD α₀' α₁' E₀ κ hα₀ hα₁ hα₀a hα₁a Tt βs cZ W hWn hreg₀ hcrit₀ hargs αb C₁₇ hαb hC₁₇ hregα hsm h16 h20 hαc hαLc hαBc hadmB
    haV1 hαbα cc gg hBg η hη hηc ηT hηT hT1 hT2 hNtm hT3 A hA hAr hAη hEB hrow hgood Un hUn Λ hΛ
  have hκp0 : 0 < κp := by linarith only [hκp, hκ₁]
  have hL28' : 28 ≤ S.L := hSL ▸ hL28
  obtain ⟨Inv, hexp0, hH0id⟩ := hBG.exp0
  obtain ⟨r₀, hr₀, hreal⟩ := hreal
  obtain ⟨-, hB3, hQ3, hLc, -, -, -, hI⟩ := hRL S hSh hj mw hmw' hC hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    hQS hLD hPF hκp0 (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ₁ hκp
    hc₁₂ ha₄ hBH hγ hmn g hg
  -- `lem:remainder-local`(i)
  have e1 := hI hmd σ U d hj.le hh hmT hW hcritA hVgood hr₀ hreal hLoc U' v hBG.conf hBG.lie hBG.skew hBG.adm
    hBG.expH hBG.idH Inv hexp0 hH0id hBG.expT hBG.idT hBG.curr hBG.src hBG.crit ha₃ ha₅ hγ0 _ (fun _ _ _ => rfl) hMono hVref
    hcO hbO hσ hLog hrMG hd.one hd.pot A (fun μ x => G.lie_subset_lieC (hA μ x)) hAr
  -- the old terms
  have e2 := hLA S n mw hmw' hC hmd σ U d hj g hD hPF hLoc hc₁₂.le (κp := κ₁) (by linarith only [hκ₁])
    (by linarith only [hκp]) hmn hsz.lev U' v hBG.conf hBG.lie hBG.skew hBG.adm hBG.expH hBG.idH Inv hexp0 hH0id hBG.expT hBG.idT
    hBG.curr hBG.src hBG.crit hγ0 hMono hC₁₉ (show 2 ≤ S.L by omega) hsz.R27T hθ hsz.r12 hsz.c1nn (show 9 ≤ S.L by omega)
    hsz.RMT hVref hcO hbO hΩ2 hRS (by omega) hsz.N4 hsz.RM2 h10 hsz.M6 hsz.m₁_le hsz.R₁_le hsz.L2M Q hSL hSame hϱ hMQ
    hPg hβd hβd0 hββ OD hα₀ hα₁ hα₀a hα₁a Tt _ (fun _ => rfl) βs cZ hWn hreg₀ hcrit₀ hargs hαb hC₁₇ hregα hsm h16 h20 hαc hαLc
    hαBc hadmB haV1 hαbα cc gg hBg hη hηc hηT hT1 hT2 hNtm hT3 A hAη hEB Un hUn
  rw [e1, e2]
  -- the sum over the domains
  refine background_sum S n mw hmw' hC hj hsz.lev hD hsz.threeL (by omega) (le_trans (by norm_num) hsz.M6) (by omega) hG hPF
    hmn hκp0 hrM σ hh hmT g U' v hVref hcO hBG.lie hBG.skew hBG.adm OD _ (consKf_zero hG Q OD _ βs cZ U _ _) A hrow hgood
    (fun Y hY0 => ?_) Λ hΛ
  -- `𝐕_g` and `𝐕_J` at `Y` depend on `A` in `Y` only, and vanish at `A = 0`
  have hadY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSet S n mw hmw' hC Y) (Quad.move U' v) := GridMaps.admissible_mono hBG.adm (Set.subset_univ _)
  have hr0 : 0 < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ := (norm_nonneg _).trans_lt hAr
  have hz0 : ‖(g : ℂ) • (0 : Form1 N (nn (hS S) S.mT S.k n))‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ := by
    rw [smul_zero, norm_zero]; exact hr0
  obtain ⟨l1, l2⟩ := hLc U' U' v v hBG.lie hBG.lie hBG.skew hBG.skew σ.cset σ.bset hcO hbO Y hadY hadY
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ A 0 hAr hz0 (fun μ z hz _ => hY0 μ z hz)
  constructor
  · rw [l1, (hQ3 U' v hBG.lie hBG.skew σ.cset σ.bset hcO hbO Y hadY).1 0
      (mem_ball_self (div_pos hr0 (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hg.ne'))))]
    simp
  · rw [l2]
    have h1 := (hB3 U' v hBG.lie hBG.skew σ.cset σ.bset hcO hbO Y hadY).2.1 0 hz0
    rw [smul_zero, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1

end RetainedUnit
end CoreLean
