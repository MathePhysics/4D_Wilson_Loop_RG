module

public import CoreLean.LAOneCentre
public import CoreLean.RemRowsSupport
public import CoreLean.RemRowsDecay
public import CoreLean.LAConsGoodBg
public import CoreLean.LADirectBgHolo

@[expose] public section

/-! # `prop:localised-action`(i): the identity at the background

BALABAN_CORE.tex, `prop:localised-action`(i): "For real `A` with `g‖A‖_∞ < ε^f`, with the functions `B'` and `𝔟` of
Lemma `lem:remainder-local` at the background, and with a minimal configuration `U_n` of the old sequence for the data
with the field `e^{iB'}V^{(n)}` at scale `n`,
`𝐏^{(n)}(g; A) + Σ_{τ ∈ 𝒯}(𝐄_τ(U_n) − 𝐄_τ(U_{n+1})) = Σ_Y 𝐕(Y; A)` (`eq:localised-action`)".

`localised_action_i`: the part of the old terms, at one real `A`. With constants uniform in the setting, for the old terms of
`def:old-terms` on the sequence `S` (`Ω_{n+2} = ∅`), the gauges of the good cubes at the background (`BgCube`), the
background `U = U_{n+1}` regular and critical, the constants of the background small against the radii of the old terms,
an `A` whose rows `𝔟(A)` are small (explicit conditions, uniform in the setting), and a configuration `U_n` which is
regular and critical for the old sequence and of the form `(e^{ia₀𝓗_n}U_{n+1})^u` with the field `𝓗_n = 𝓗(𝔟(A)) − 𝓗(0)` of
the critical solution (as `step_abc_gauge` gives it for a minimal configuration of the old sequence):
`Σ_{τ ∈ 𝒯}(𝐄_τ(U_n) − 𝐄_τ(U)) = Σ_Y 𝐕_c(Y; A)`, the sum over the unions `Y` of cubes of `π_n`, with the constituent part
`𝐕_c = VconsQ` of the constituents of `def:constituents` (`consK12`, `consK3`, their centres `consCc` and functions
`consKf`). The part `𝐏^{(n)}(A) = Σ_Y(𝐕_g + 𝐕_J)(Y; A)` is `remainder_local`.

Proof (as in the core): `old_terms_division_bg` with the identity of the terms treated directly (`direct_term_bg`) and
`old_div_cons` give `Σ_τ(𝐄_τ(U_n) − 𝐄_τ(U)) = Σ_𝔠 𝖪_𝔠(𝓗_n)`; `param_one_centre` identifies `𝓗_n` with
`ℋ_n(1; 𝔟) − ℋ_n(1; 0)` at every centre; `sum_VconsQ` with `consGood_bg` gives `Σ_Y 𝐕_c = Σ_𝔠 𝖪_𝔠(𝓗_n)`. The field bounds of
`𝓗_n` at the size `20C₁₉c₁e^{112κ₁}B_𝔟 ≤ η_T` come from `fieldBounds_uniform`, `B_𝔟` the norm of the rows.
* `bgHc`, `bgΘc`, `localised_action_i`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RetainedSmallField (SupportNear RegularOn)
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

/-- **`prop:localised-action`(i), the old terms** (see the module documentation). -/
theorem localised_action_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedGauge.RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₀ a Cg ρ Cct c₅ B₂ cbt c₁₅ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cg ∧ 0 < ρ ∧ 0 < Cct ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < c₁₅ ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {md : ℕ} (hmd : md ≤ S.mM) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    {ΩD : Set (Tor (ellT (oldSeq (reblockOf S md hmd) n).L (oldSeq (reblockOf S md hmd) n).mT))}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmd) n) hG U α₀ a₄ B_H C₆ ΩD)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hj : n < S.k) (g : ℝ)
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
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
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
    (hγ0 : 0 ≤ γ)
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
    (Tt : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀' α₁' E₀ κ)
    (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (hET : ∀ j, E j = (Tt j).E) (βs : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    -- the background `U = U_{n+1}` and its cubes
    {W : Set (Site (SequenceAverages.N0 S))} (hWn : SupportNear S W)
    (hreg₀ : RegularOn S hG W U Q.P.aV0) (hcrit₀ : CriticalField S hG U)
    (hargs : RetainedSmallField.BgArgs OD Tt U)
    {αb C₁₇ : ℝ} (hαb : 0 < αb) (hC₁₇ : 0 ≤ C₁₇) (hregα : RegularOn S hG W U αb)
    (hsm : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1)
    (h20 : 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅)
    (hαc : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt) (hαLc : (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt)
    (hαBc : (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt)
    (hadmB : Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1')
    (haV1 : 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1)
    (hαbα : max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀' / 2)
    (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb
        (RetainedSmallField.baseSite S m k.1))
    (hBg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      1 ≤ (m : ℕ) → RetainedSmallField.BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1
        (cc m k) (gg m k))
    -- the size of the rows (`pf_small_eta`), and the size `η_T` of the field `𝓗_n`
    {η : ℝ} (hη : 0 < η)
    (hηc : ∀ x : ℝ, 0 ≤ x → x < η → Real.exp (112 * κ₁) * x ≤ c₁₂ ∧ C₁₉ * Real.exp (16 * κ₁) * x ≤ min a₄ a₅ ∧
      C₁₉ * Real.exp (112 * κ₁) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κ₁) * x) + (C₁₉ * Real.exp (16 * κ₁) * x) ^ (2 : ℕ)) ≤ a₄ ∧
      C₁₉ * Real.exp (112 * κ₁) * (5 * ((TT).L : ℝ) ^ (4 : ℕ) * ((TT).L : ℝ) ^ (2 * β) * γ *
        (C₁₉ * Real.exp (16 * κ₁) * x) + (C₁₉ * Real.exp (16 * κ₁) * x) ^ (2 : ℕ)) + C₁₉ * Real.exp (16 * κ₁) * x <
        min a₃ (2 * a₄))
    {ηT : ℝ} (hηT : 0 < ηT) (hT1 : Cg * (ηT + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < ρ * min α₀' α₁')
    (hT2 : Cct * (ηT + ηT + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1) (hNtm : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀' α₁') (hT3 : ηT < c₁₅ * min α₀' α₁' / 3)
    -- the field `A` and the configuration `U_n` of the old sequence
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (hAη : retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) < η)
    (hEB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) ≤ ηT)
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
      RetainedBaseFieldBounds (S := oldSeq S n) hG W Un Q.P.aV0 ∧ CriticalField (oldSeq S n) hG Un),
    ∑ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset,
        (RetainedSmallField.OldTerm.value hG OD E βs τ Un - RetainedSmallField.OldTerm.value hG OD E βs τ U) =
      ∑ Y ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset,
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v)
          (RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
          (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
          (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
            (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) Y A := by
  obtain ⟨c₀₁, a₁, Cg, ρ, hc₀₁, ha₁, hCg, hρ, hOD⟩ :=
    RetainedSmallField.old_terms_division_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, Cct, hc₀₂, ha₂, hCct, hKA⟩ := RetainedSmallField.KCube_analytic_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hDB⟩ :=
    RetainedSmallField.direct_term_bg G hG hGc hconn R₀ P₀ hP₀ hSize hBox
  refine ⟨min c₀₁ c₀₂, min (min a₁ a₂) a₆, Cg, ρ, Cct, c₅, B₂, cbt, c₁₅, lt_min hc₀₁ hc₀₂, lt_min (lt_min ha₁ ha₂) ha₆,
    hCg, hρ, hCct, hc₅, hB₂, hcbt, hc₁₅, ?_⟩
  intro S n mw hmw' hC md hmd rM σ U α₀ a₄ B_H C₆ ΩD d inst0 hj g hM hR hD hWD
    RW IH I0 IT ωH KH ω0 K0 ωT KT κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ a₃ a₅ hPF hLoc hc₁₂ κp hκ1 hκ₁ hmn hnn U' v hUe hv
    hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit hγ0 hMono hC₁₉
    hL2T h27T hθ hr1 hc1 hL9T hRMT hVref hcO hbO hΩ2 hRS hLS hN4 hRMS h10 hM6S hm₁ hRM₁ hML Q hSL hSame hϱ hMQ hPg
    hβd hβd0 hββ OD α₀' α₁' E₀ κ hα₀ hα₁ hα₀a hα₁a Tt E hET βs cZ W hWn hreg₀ hcrit₀ hargs αb C₁₇ hαb hC₁₇ hregα hsm h16 h20
    hαc hαLc hαBc hadmB haV1 hαbα cc gg hBg η hη hηc ηT hηT hT1 hT2 hNtm hT3 A hAη hEB Un hUn
  classical
  have hn : n + 1 ≤ S.k := Nat.succ_le_of_lt hj
  -- the field with parameters of every centre at the parameters `1`
  obtain ⟨h𝔟l, h𝔟s, hcentre⟩ := param_one_centre S n mw hmw' hC hmd hG σ U d g hD hPF hκ1 hκ₁ hmn hnn U'
    v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id hexpT hTid hJ hsrc hcrit hγ0 hη hηc A hAη
  have hκ₁0 : 0 < κ₁ := by linarith only [hκ1, hκ₁]
  -- the field `𝓗_n` and the configuration `U_n`
  obtain ⟨hHnl, ⟨u, hu, hUnW⟩, hregn, hcritn⟩ := hUn
  set Hn : Form1 N (SequenceAverages.N0 S) := retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
    retainedCriticalSolution (S := oldSeq (reblockOf S md hmd) n) d 0 with hHnd
  have hHnc : ∀ μ x, Hn μ x ∈ G.lieC := fun μ x => GaugeGroup.lie_subset_lieC (hHnl μ x)
  -- the rows
  set rows : LBond (WalkFamilies.walkSeq S n mw hmw' hC) → Mat :=
    rowsAll (S := WalkFamilies.walkSeq S n mw hmw' hC) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
      (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) with hrowsd
  have hrowsQ : rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A = rows := by
    unfold rowsQ; rw [← hVref]; rfl
  set Bb := retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
    (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ ((g : ℂ) • A))))
    with hBbd
  have hBb0 : 0 ≤ Bb := retainedLinearisingLayerNorm_nonneg _ _ (fun _ => zero_le_one) _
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
  -- the configuration `U⁺ = (e^{ia₀𝓗_n}U)^u`, which agrees with `U_n` on the bonds of the support
  have hcol : SupportCollar S W := hWn.collar (by omega)
  obtain ⟨Up, hUnA⟩ : ∃ Up, Up = (expMul (aC S) Hn U).gauge u := ⟨_, rfl⟩
  have hUpW : ∀ μ x, x ∈ SequenceOperators.bondsOf W μ → Up μ x = Un μ x := fun μ x hx => by
    rw [hUnA]; exact (congrFun hUnW ⟨(μ, x), hx⟩).symm
  have hUpG : LatticeKappa.IsGField G Up := fun μ x => by
    rw [hUnA]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (RetainedSmallField.expMul_mem_carrier' hUG hHnl μ x)) (G.carrier.inv_mem (hu _))
  have hreg₁ : RetainedSmallField.RegularOn (oldSeq S n) hG W Up Q.P.aV0 := 
    ⟨hUpG, RetainedSmallField.retainedBaseFieldBounds_congr hregn hUpW⟩
  have hcrit₁ : CriticalField (oldSeq S n) hG Up :=
    RetainedSmallField.criticalField_congr (RetainedSmallField.supportCollar_oldSeq hcol) hRMS hcritn hUpW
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
    have hFB := WalkFamilies.fieldBounds_uniform hG (hPF (centreYc S n mw hmw' hC ∅)) hC₁₉ hL2T hθ hr1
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
    hDB S Q hSL hSame hϱ hMQ hPg hRMS hβd0 hm₁ hRM₁ hRS hML hn hΩ2 hWn OD U Up hreg₀ hcrit₀ αb hαb hregα h20 hαc
      hαLc hαBc hadmB haV1 Hn u hu hHnl hUnA hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _))
      hαbα Tt E hET βs j X z hτ (hargs j X z hτ) ηT hηT hT3.le
      (hFBH X j (hsitesX j X z hτ) (hNle j (by obtain ⟨-, h, -⟩ := hτ; exact h)).1)
      (hNle j (by obtain ⟨-, h, -⟩ := hτ; exact h)).2
  have hEq := hOD S Q hSL hSame hϱ hMQ h10 hβd hM6S hRMS hn hRS hΩ2 hLS hN4 hcol OD U Up hreg₀ hcrit₀ hreg₁ hcrit₁
    Hn u hu hHnl hUnA αb C₁₇ ηT hαb hC₁₇ hηT (hsm.trans (min_le_left _ _)) h16 cc gg hBg
    (fun m k hm1 => hFBH _ _ (hsites4 m k hm1) (hNle m (Nat.lt_succ_iff.1 m.2)).1) hα₀ hα₁
    (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _))) (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _)))
    Tt E hET βs cZ hT1 fun j X z hτ _ => (hDBi j X z hτ).1
  have hcons := RetainedSmallField.old_div_cons hn hRS hΩ2 hLS hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U)
    (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset Hn hHnc
  have hT : ∀ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset, τ.Mem OD :=
    fun τ hτ => (Set.Finite.mem_toFinset _).1 hτ
  have hOld := (Finset.sum_congr rfl fun τ hτ => congrArg (· - RetainedSmallField.OldTerm.value hG OD E βs τ U)
    (RetainedSmallField.OldTerm.value_congr hG (Nat.le_of_lt hj) OD E βs hcol hUpW (hT τ hτ)).symm).trans
    (hEq.trans hcons)
  -- (e) the constituent parts: `Σ_Y 𝐕_c(Y; A) = Σ_𝔠 𝖪_𝔠(𝓗_n)`
  have h𝔟Q : ∀ c, rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A c ∈ G.lieC := by
    rw [hrowsQ]; exact h𝔟l
  have hβ0 : 0 ≤ β := hββ ▸ hβd0
  have hgoodC := consGood_bg S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g U' v A hPF hc₁₂
    hκ1 hκ₁ hv hskew hadm h𝔟Q (by rw [hrowsQ]; exact h𝔟s) hUe hUG hC₁₉ hL2T h27T hθ hr1
    (by rw [hrowsQ]; exact hlayerZ) hBb0 (by rw [hrowsQ]; exact hBbZ) hc1 hL9T hβ0 hN4 Q OD E βs cZ
    (bgHc Q hn gg U) (bgΘc Q hn gg U) hn hRS hΩ2 hLS _ hT hEB hEB
    (fun j X z hτ _ i H₀ hH₀ hF => (hDBi j X z hτ).2.1 i H₀ ηT hηT.le hT3 hH₀ (hββ ▸ hF))
    (fun x hm1 _ H₀ hH₀ hF => ((hKA S Q hSL hSame hϱ hMQ h10 hβd hβd0 hM6S U hUG αb C₁₇ hαb hC₁₇
      (hsm.trans (min_le_right _ _)) h16 x.1 (Nat.lt_of_lt_of_le x.1.2 hn) hm1 x.2.1 x.2.2 (cc x.1 x.2) (gg x.1 x.2)
      (hBg x.1 x.2 hm1) H₀ ηT ηT hηT hηT hH₀ (hNle x.1 (Nat.lt_succ_iff.1 x.1.2)).2 (hββ ▸ hF) hn hRS hΩ2 hLS OD
      x.1.2 E βs cZ hα₀ hα₁ (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) Tt hET hT2 hNtm)).imp_right fun h => ⟨fun {_} _ Ef βf Tf hE _ => h.1 Ef βf Tf hE, h.2 _⟩)
  have hCc : ∀ i, consCc S n mw hmw' hC hmn i ⊆ (lat_piSide_finite (S := WalkFamilies.walkSeq S n mw hmw' hC) hmn).toFinset := by
    intro i
    rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i'⟩ | ⟨m, k⟩ <;> exact hatCells_sub S n mw hmw' hC hmn _
  have hV := sum_VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g U' v A hPF hLoc hMono
    hc₁₂ hκ1 hκ₁ hv hskew hadm h𝔟Q (fun Yc σ' => by rw [hrowsQ]; exact h𝔟s _)
    (RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
    (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) hCc
    (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U)) (fun i hi => (hgoodC i hi).1)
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
  rw [hOld, ← hV]

end RetainedUnit
end CoreLean
