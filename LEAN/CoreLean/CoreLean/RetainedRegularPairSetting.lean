import CoreLean.RetainedSecondOperators
import CoreLean.WalkDirichletWidePlaquettes
import CoreLean.DivergenceConversion
import CoreLean.RegularSetting
import CoreLean.WalkSmall

/-! The six conditions on a pair in the variational problem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex
  PairConcrete SFBounds WalkBridge SmallFieldBlocks BlockFormDirichlet
  BlockHolonomies LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- (S1), including the two regimes of the retained propagator theorem. -/
def RetainedPairSettingGeometry (G : GaugeGroup N) (ΩD : Set Torus)
    (U : Cfg) (P : RetainedPropagatorCorollaryParameters S.L) (θ ϱ : ℝ) : Prop :=
  S.IsWide ΩD ∧ P.size.R_sf ≤ S.R ∧
  max ϱ (max (4 * (S.L : ℝ)^2) (S.toContSeq.r1 (1 / 2) (θ / 2))) ≤ RM ∧
  16 ≤ ellT S.L S.mT ∧
  ((P.size.m₁ ≤ S.mM ∧
    ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) ∨
    (P.size.m_sf ≤ S.mM ∧ ∃ u : Fine → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      U = (RelativeAverage.oneC (N := N)).gauge u))

/-- (S5), written on the lift of the cube of radius four spacings at
scale j minus two. The lifted form B is the dimensionless form a₀a. -/
def RetainedPairSmallCubeGauges (G : GaugeGroup N) (V : Cfg) (cS : ℝ) : Prop :=
  ∀ y : Bp S, let j := S.toDomSeq.sc y.val
    2 ≤ j → ∀ x : Blocks.Zp, Blocks.dinf (Blocks.proj x) y.val < S.L^j →
    let Q (z : Blocks.Zp) := Blocks.supZ z x ≤ 4 * S.L^(j - 2)
    ∃ (u : Blocks.Zp → Matˣ) (B : Fin 4 → Blocks.Zp → Mat),
      (∀ z, Q z → u z ∈ G.carrier) ∧
      (∀ μ z, Q z → Q (z + Blocks.DomSeq.ez μ) →
        B μ z ∈ G.lieC ∧
        u z * V μ (Blocks.proj z) * (u (z + Blocks.DomSeq.ez μ))⁻¹ = expU (Complex.I • B μ z) ∧
        (S.L : ℝ)^(j - 2) * ‖B μ z‖ ≤ cS) ∧
      (∀ μ ν z, Q z → Q (z + Blocks.DomSeq.ez μ) → Q (z + Blocks.DomSeq.ez ν) →
        Q (z + Blocks.DomSeq.ez μ + Blocks.DomSeq.ez ν) →
        ((S.L : ℝ)^(j - 2))^2 * ‖B ν (z + Blocks.DomSeq.ez μ) - B ν z‖ ≤ cS)

/-- The fields in (S6), with the local Hölder bounds expressed in dimensionless
coordinates and the current and value-source bound in physical units. -/
def RetainedPairDivergenceWitness (G : GaugeGroup N) (V : Cfg) (J : Forms)
    (β γ : ℝ) (K : TwoForms) (ψ : Scalars) (p : Forms) : Prop :=
  (∀ μ ν x, K μ ν x ∈ G.lieC) ∧ (∀ μ ν x, K μ ν x = -K ν μ x) ∧
  (∀ x, ψ x ∈ G.lieC) ∧ (∀ μ x, p μ x ∈ G.lieC) ∧
  J = landauDivergenceCurrent V K ψ p ∧
  (∀ y, Transports.LocalHolder S.toDomSeq V y
    (fun i : Fin 4 × Fin 4 => ((aC S)^2) • K i.1 i.2) β γ) ∧
  (∀ y, Transports.LocalHolder S.toDomSeq V y
    (fun _ : Unit => ((aC S)^2) • ψ) β γ) ∧
  (∀ μ x, vectorBlockSpacing S x ^ 3 * ‖p μ x‖ ≤ γ)

/-- Condition (S6) of the setting. -/
def RetainedPairDivergenceSetting (G : GaugeGroup N) (V : Cfg) (J : Forms)
    (β γ : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ 0 ≤ γ ∧
  ∃ (K : TwoForms) (ψ : Scalars) (p : Forms),
    RetainedPairDivergenceWitness G V J β γ K ψ p

/-- The value-source correction in the divergence conversion, at the fine spacing. -/
def retainedDivergenceCorrection (U V : Cfg) (K : TwoForms) (ψ : Scalars) (p : Forms) : Forms :=
  p + (Ds2 (aC S) U K - Ds2 (aC S) V K) + (D0 (aC S) U ψ - D0 (aC S) V ψ)

/-- The real-gauge and perturbation conditions (S1)–(S5) before specifying
the current. Plaquettes and regularity of the input are required on the
retained regularity region of a proper Dirichlet domain. -/
def RetainedPairBackgroundSetting (G : GaugeGroup N) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ α₀ α₁ εp : ℝ) : Prop :=
  let E := nearD S (S.ef ⁻¹' ΩD)
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  RetainedPairSettingGeometry G ΩD U P θ ϱ ∧
  LatticeKappa.IsGField G U ∧ S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) ∧
  0 ≤ α₀ ∧ (S.L : ℝ)^S.mM * α₀ ≤ P.cutoff N cAvg / 2 ∧
  (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ E) (εp * (a0 S / sp S.L S.k j)^2)) ∧
  0 ≤ α₁ ∧ (∀ μ x, x ∈ E → X μ x ∈ G.lieC) ∧ RegCovFieldOn S E U X α₁ ∧
  0 ≤ εp ∧ εp ≤ cPair ∧ α₁ ≤ cPair ∧ (S.L : ℝ)^2 * εp ≤ cAvg ∧
  (S.L : ℝ) * α₁ ≤ cAvg ∧ Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ c₆ / (S.L : ℝ)^2 ∧
  RetainedPairSmallCubeGauges G V cS

/-- All six conditions for the operators at a pair. -/
def RetainedPairSetting (G : GaugeGroup N) (ΩD : Set Torus)
    (U : Cfg) (X J : Forms) (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ α₀ α₁ εp β γ : ℝ) : Prop :=
  RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp ∧
  RetainedPairDivergenceSetting G (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J β γ

/-- The smallness constant for the wide-class regularity implication. -/
def retainedRegularSettingCutoff (P : RetainedPropagatorCorollaryParameters S.L)
    (N : ℕ) (cPair cAvg c₆ cS : ℝ) : ℝ :=
  min (P.cutoff N cAvg / 2)
    (min cPair (min (cAvg / (S.L : ℝ)^2)
      (min (c₆ / ((Real.sqrt N + 10 * (S.L : ℝ)^2) * (S.L : ℝ)^2)) (cS / 18))))

/-- The regular setting theorem at the retained physical pair.
The data of the real divergence are stored in units (a₀² K,a₀² ψ,a₀³ p). -/
def RetainedRegularSettingTheorem (G : GaugeGroup N) (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ : ℝ) : Prop :=
  ∀ (ΩD : Set Torus) (U : Cfg), RetainedPairSettingGeometry G ΩD U P θ ϱ →
    LatticeKappa.IsGField G U →
  ∀ α₀ : ℝ, 0 ≤ α₀ → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
  ∀ (X : Forms) (α₁ : ℝ), 0 ≤ α₁ →
    (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
    RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
    30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ + α₁ ≤
      retainedRegularSettingCutoff P N cPair cAvg c₆ cS →
    let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
    RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp ∧
    ∀ (β γ : ℝ), 0 < β → β < 1 → 0 ≤ γ →
      ∀ (K : TwoForms) (ψ : Scalars) (p : Forms),
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ μ ν x, K μ ν x = -K ν μ x) →
      (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      Transports.DivSize S.toDomSeq U (((aC S)^2) • K) (((aC S)^2) • ψ) (((aC S)^3) • p) β γ →
      RetainedPairSetting G ΩD U X (landauDivergenceCurrent U K ψ p)
        P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp β (4 * (S.L : ℝ)^3 * γ)

omit [NeZero N] in
private theorem pairScaleGradient (a : ℂ) (ha : a ≠ 0) (V : Cfg) (ψ : Scalars) :
    D0 1 V (a^2 • ψ) = a^3 • D0 a V ψ := by
  funext μ x
  simp only [D0, Dfw, Pi.smul_apply, inv_one, Ad_smul, ← smul_sub, smul_smul, one_mul]
  rw [show a^3 * a⁻¹ = a^2 by field_simp]

omit [NeZero N] in
private theorem pairScaleDivergence (a : ℂ) (ha : a ≠ 0) (V : Cfg) (K : TwoForms) :
    Ds2 1 V (a^2 • K) = a^3 • Ds2 a V K := by
  funext μ x
  simp only [Ds2, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  by_cases h : ν = μ
  · simp [h]
  · simp only [ite_eq_left h, Dbw, inv_one,
      Pi.smul_apply, Ad_smul, ← smul_sub, smul_smul, one_mul]
    rw [show a^3 * a⁻¹ = a^2 by field_simp]

omit [NeZero N] in
private theorem pairDivergence_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (hV : ∀ μ x, V μ x ∈ G.complexified) (K : TwoForms)
    (hK : ∀ μ ν x, K μ ν x ∈ G.lieC) (μ : Fin 4) (x : Fine) :
    Ds2 (aC S) V K μ x ∈ G.lieC := by
  let E := G.lieCSubmodule hG
  change (∑ ν, if ν ≠ μ then Dbw (aC S) V ν (K ν μ) x else 0) ∈ E
  apply E.sum_mem
  intro ν _
  by_cases h : ν = μ
  · simp [h]
  rw [ite_eq_left h]
  have hV' : V.val ⟨x, ν, false⟩ ∈ G.complexified := by
    change (V ν (x - unit _ ν))⁻¹ ∈ G.complexified
    exact G.complexified.inv_mem (hV _ _)
  exact E.smul_mem _ (E.sub_mem (GaugeGroup.Ad_mem_lieC hG hV' (hK _ _ _)) (hK _ _ _))

omit [NeZero N] in
private theorem pairGradient_mem_lieC {G : GaugeGroup N} (hG : G.LieInput)
    (V : Cfg) (hV : ∀ μ x, V μ x ∈ G.complexified) (ψ : Scalars)
    (hψ : ∀ x, ψ x ∈ G.lieC) (μ : Fin 4) (x : Fine) :
    D0 (aC S) V ψ μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (hV _ _) (hψ _)) (hψ _))

set_option maxRecDepth 4096 in
-- Convert the current at unit spacing, then restore the physical units.
/-- The two measures of a divergence-form current, with the same physical
current and the value-source correction of the manuscript. -/
theorem retained_pair_divergence_conversion {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (U : Cfg) (X : Forms) (hU : LatticeKappa.IsGField G U) (hX : ∀ μ x, X μ x ∈ G.lieC)
    {α₁ β γ : ℝ} (hRM : (S.L : ℝ) ≤ S.toDomSeq.RM) (hα : 32 * (S.L : ℝ) * α₁ ≤ 1)
    (hRegA : Transports.RegA S.toDomSeq X α₁)
    (hβ : 0 < β) (hβ' : β < 1)
    (K : TwoForms) (ψ : Scalars) (p : Forms)
    (hK : ∀ μ ν x, K μ ν x ∈ G.lieC) (hKskew : ∀ μ ν x, K μ ν x = -K ν μ x)
    (hψ : ∀ x, ψ x ∈ G.lieC) (hp : ∀ μ x, p μ x ∈ G.lieC)
    (hJ : Transports.DivSize S.toDomSeq U (((aC S)^2) • K) (((aC S)^2) • ψ)
      (((aC S)^3) • p) β γ) :
    let V := AverageHolo.moveC U X
    RetainedPairDivergenceWitness G V (landauDivergenceCurrent U K ψ p) β
      (4 * (S.L : ℝ)^3 * γ) K ψ (retainedDivergenceCorrection U V K ψ p) := by
  let V := AverageHolo.moveC U X
  have hMove : expMul 1 X U = V := by
    funext μ x
    simp [expMul, V, AverageHolo.moveC]
  have hUc (μ : Fin 4) (x : Fine) : U μ x ∈ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn (hU μ x)
  have hVc (μ : Fin 4) (x : Fine) : V μ x ∈ G.complexified :=
    G.complexified.mul_mem (Subgroup.subset_closure ⟨X μ x, hX μ x, rfl⟩) (hUc μ x)
  let Kd : TwoForms := (aC S)^2 • K
  let ψd : Scalars := (aC S)^2 • ψ
  let pd : Forms := (aC S)^3 • p
  have hConv := Transports.divergence_conversion S.toDomSeq hRM X U
    (fun μ x => G.unitary _ (hU μ x)) hα hRegA hβ hβ'.le Kd ψd pd hJ
  rw [hMove] at hConv
  let p' := retainedDivergenceCorrection U V K ψ p
  have hpScale : Transports.ptilde U V Kd ψd pd = (aC S)^3 • p' := by
    funext μ x
    simp only [Transports.ptilde, Kd, ψd, pd, p', retainedDivergenceCorrection,
      pairScaleDivergence _ (aC_ne S), pairScaleGradient _ (aC_ne S), smul_add, smul_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  have hp' (μ : Fin 4) (x : Fine) : p' μ x ∈ G.lieC := by
    let E := G.lieCSubmodule hG
    exact E.add_mem (E.add_mem (hp μ x) (E.sub_mem
      (pairDivergence_mem_lieC hG U hUc K hK μ x) (pairDivergence_mem_lieC hG V hVc K hK μ x)))
      (E.sub_mem (pairGradient_mem_lieC hG U hUc ψ hψ μ x)
        (pairGradient_mem_lieC hG V hVc ψ hψ μ x))
  refine ⟨hK, hKskew, hψ, hp', ?_, hConv.2.1, hConv.2.2.1, ?_⟩
  · funext μ x
    simp only [landauDivergenceCurrent, retainedDivergenceCorrection,
      Pi.add_apply, Pi.sub_apply]
    abel
  · intro μ x
    have hh := hConv.2.2.2 x μ
    have ha : ‖aC S‖ = a0 S :=
      (Complex.norm_real (a0 S)).trans (Real.norm_of_nonneg (a0_pos S).le)
    rw [hpScale] at hh
    simp only [Pi.smul_apply, norm_smul, norm_pow, ha] at hh
    change (S.L : ℝ) ^ (3 * S.toDomSeq.sc x) * (a0 S ^ 3 * ‖p' μ x‖) ≤
      4 * (S.L : ℝ)^3 * γ at hh
    unfold vectorBlockSpacing
    rw [mul_pow, ← pow_mul, mul_comm (S.toDomSeq.sc x)]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

set_option maxRecDepth 5400 in
-- Use the gauge at the projected site and restrict it to the finer cube.
/-- The wide-class gauge and the complex perturbation give the gauges
of (S5) on every determining cube of positive order at least two. -/
theorem retained_pair_small_cube_gauges {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set Torus} (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hR : 21 * S.L ≤ S.R) (U : Cfg) (X : Forms) {α₀ α₁ cS : ℝ}
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hReg : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    (hXc : ∀ μ z, X μ z ∈ G.lieC) (hX : RegCovFieldOn S Set.univ U X α₁)
    (hSmall : 10 * S.L * (S.L : ℝ)^S.mM * α₀ + α₁ ≤ 1 / 32)
    (hBound : 18 * (10 * S.L * (S.L : ℝ)^S.mM * α₀ + α₁) ≤ cS) :
    RetainedPairSmallCubeGauges G (AverageHolo.moveC U X) cS := by
  classical
  intro y j hj x hx
  let x₀ : Fine := Blocks.proj x
  let i := S.toDomSeq.sc x₀
  let a : ℝ := (S.L : ℝ)^(j - 2)
  let t : ℝ := 10 * S.L * (S.L : ℝ)^S.mM * α₀
  let Q (z : Blocks.Zp) := Blocks.supZ z x ≤ 4 * S.L^(j - 2)
  let V := AverageHolo.moveC U X
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha : 1 ≤ a := one_le_pow₀ hL1
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hjpow : S.L^j = S.L^(j - 2) * S.L^2 := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hRadius : 4 * S.L^(j - 2) ≤ S.L^j := by
    rw [hjpow, mul_comm 4]
    apply Nat.mul_le_mul_left
    have hL := S.three_le_L
    nlinarith
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ S.toDomSeq.RM := by
    change 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM ≤ ((S.R * S.L^S.mM : ℕ) : ℝ)
    exact_mod_cast Nat.mul_le_mul_right (S.L^S.mM) hR
  have hNearY (z : Blocks.Zp) (hz : Q z) :
      Blocks.proj (N := SequenceAverages.N0 S) z ∈ S.toDomSeq.Ω (j - 1) := by
    have hdist : (Blocks.dinf (Blocks.proj (N := SequenceAverages.N0 S) z) y.val : ℝ) ≤
        2 * (S.L : ℝ)^j := by
      have hd := (Blocks.dinf_proj_le (N := SequenceAverages.N0 S) z x).trans (hz.trans hRadius)
      have hh := (Blocks.dinf_triangle (Blocks.proj (N := SequenceAverages.N0 S) z) x₀ y.val).trans
        (Nat.add_le_add hd hx.le)
      exact_mod_cast (show Blocks.dinf (Blocks.proj (N := SequenceAverages.N0 S) z) y.val ≤
        2 * S.L^j by omega)
    apply Transports.mem_prev S.toDomSeq (S.toDomSeq.mem_sc y.val)
    refine hdist.trans ?_
    have hpow : (S.L : ℝ)^j = (S.L : ℝ)^(j - 1) * S.L := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ j by omega)]
    rw [show (S.toDomSeq.L : ℝ) = (S.L : ℝ) by rfl, hpow]
    have h₂ : 2 * (S.L : ℝ) ≤ S.toDomSeq.RM := by
      exact (show 2 * (S.L : ℝ) ≤ 21 * (S.L : ℝ) * (S.L : ℝ)^S.mM by
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 (n := S.mM)) hL0.le]).trans hRM
    calc
      _ = (2 * (S.L : ℝ)) * (S.L : ℝ)^(j - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hxΩ : x₀ ∈ S.toDomSeq.Ω (j - 1) := hNearY x (by simp [Q, Blocks.supZ])
  have hji : j - 1 ≤ i := (S.toDomSeq.mem_iff x₀ (j - 1)).1 hxΩ
  have hxD : x₀ ∈ S.ef ⁻¹' ΩD := by
    apply hWide x₀ x₀ (S.Ω_anti (show 1 ≤ j - 1 by omega) (S.mem_toDomSeq_Ω.mp hxΩ))
    rw [dinf_self'' S]
    omega
  have hxNear := mem_nearD_of_mem hxD
  obtain ⟨u, A, hu, hA, hdA, _⟩ :=
    S.toDomSeq.wide_cube hRM hα₀ hReg x (dirichlet_regular_box_of_near hWide hxNear)
  have hBox (z : Blocks.Zp) (hz : Q z) :
      z ∈ Blocks.Box (S.toDomSeq.boxCorner (i + S.mM) x) (10 * S.L^(i + S.mM)) := by
    apply S.toDomSeq.mem_box_of_near x z (r := 4 * S.L^(j - 2))
    · have hp := Nat.pow_le_pow_right S.Lpos (show j - 2 ≤ i + S.mM by omega)
      exact Nat.mul_le_mul_left 4 hp
    · exact fun ν => (Blocks.natAbs_le_supZ z x ν).trans hz
  have ha₀ : a ≤ (S.L : ℝ)^(i - 1) := pow_le_pow_right₀ hL1 (by omega)
  have ha₁ : a ≤ (S.L : ℝ)^(j - 1) := pow_le_pow_right₀ hL1 (by omega)
  have hΩ (z : Blocks.Zp) (hz : Q z) : S.ef (Blocks.proj z) ∈ S.Ω (j - 1) :=
    S.mem_toDomSeq_Ω.mp (hNearY z hz)
  have hAValue (μ : Fin 4) (z : Blocks.Zp) (hz : Q z) (hz' : Q (z + Blocks.DomSeq.ez μ)) :
      a * ‖A μ z‖ ≤ t := by
    have h := (hA μ z (hBox z hz) (hBox _ hz')).2.2
    change ‖A μ z‖ ≤ t / (S.L : ℝ)^(i - 1) at h
    refine (mul_le_mul_of_nonneg_right ha₀ (norm_nonneg _)).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos hL0 _)).mp h
  have hXValue (μ : Fin 4) (z : Blocks.Zp) (hz : Q z) (hz' : Q (z + Blocks.DomSeq.ez μ)) :
      a * ‖X μ (Blocks.proj z)‖ ≤ α₁ := by
    have he : S.ef (Blocks.proj (N := SequenceAverages.N0 S) z + unit _ μ) ∈ S.Ω (j - 1) := by
      simpa only [Blocks.DomSeq.proj_add_ez] using hΩ (z + Blocks.DomSeq.ez μ) hz'
    exact (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _)).trans
      (hX.value (j - 1) μ (Blocks.proj z) trivial (hΩ z hz) he)
  have hIso (z : Blocks.Zp) (hz : Q z) (Z : Mat) : ‖Ad (u z) Z‖ = ‖Z‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu z (hBox z hz))) _
  let B (μ : Fin 4) (z : Blocks.Zp) := psi (Ad (u z) (X μ (Blocks.proj z))) (A μ z)
  refine ⟨u, B, fun z hz => hu z (hBox z hz), ?_, ?_⟩
  · intro μ z hz hz'
    have hAp := hA μ z (hBox z hz) (hBox _ hz')
    have hAn := hAValue μ z hz hz'
    have hXn := hXValue μ z hz hz'
    have hAS : ‖A μ z‖ ≤ t := (le_mul_of_one_le_left (norm_nonneg _) ha).trans hAn
    have hXS : ‖Ad (u z) (X μ (Blocks.proj z))‖ ≤ α₁ := by
      rw [hIso z hz]
      exact (le_mul_of_one_le_left (norm_nonneg _) ha).trans hXn
    refine ⟨psi_mem hG (RelativeAverage.Ad_mem_lieC_of_mem G (hu z (hBox z hz)) (hXc _ _))
      (GaugeGroup.lie_subset_lieC hAp.1) (by linarith [Real.log_two_gt_d9]), ?_, ?_⟩
    · have he : expU (Complex.I • B μ z) =
          expU (Complex.I • Ad (u z) (X μ (Blocks.proj z))) * expU (Complex.I • A μ z) :=
        (LatticeKappa.expU_mul_expU (by linarith [Real.log_two_gt_d9])).symm
      rw [he, ← Ad_smul, ← expU_conj, ← hAp.2.1]
      change u z * (expU (Complex.I • X μ (Blocks.proj z)) * U μ (Blocks.proj z)) *
        (u (z + Blocks.DomSeq.ez μ))⁻¹ = _
      group
    · have hPsi := CubeSmallField.norm_psi_le9 (hXS.trans (by linarith))
        (hAS.trans (by linarith))
      rw [hIso z hz] at hPsi
      have h := mul_le_mul_of_nonneg_left hPsi (zero_le_one.trans ha)
      change a * ‖B μ z‖ ≤ cS
      nlinarith only [h, hAn, hXn, hBound, ht, hα₁]
  · intro μ ν z hz hμ hν hμν
    have hD := hdA μ ν z (hBox z hz) (hBox _ hμ) (hBox _ hν) (hBox _ hμν)
    change ‖A ν (z + Blocks.DomSeq.ez μ) - A ν z‖ ≤ t / (S.L : ℝ)^(2 * (i - 1)) at hD
    have hDD : a^2 * ‖A ν (z + Blocks.DomSeq.ez μ) - A ν z‖ ≤ t := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans ha) ha₀ 2)
        (norm_nonneg _)).trans ?_
      rw [← pow_mul, mul_comm (i - 1), mul_comm]
      exact (le_div_iff₀ (pow_pos hL0 _)).mp hD
    have hDXphysical := hX.difference (j - 1) μ ν (Blocks.proj z)
      trivial trivial (hΩ z hz)
      (by simpa only [Blocks.DomSeq.proj_add_ez] using hΩ _ hμ)
      (by simpa only [Blocks.DomSeq.proj_add_ez] using hΩ _ hν)
      (by simpa only [Blocks.DomSeq.proj_add_ez] using hΩ _ hμν)
    have hDX : a^2 * ‖Ad (U μ (Blocks.proj z)) (X ν (Blocks.proj (z + Blocks.DomSeq.ez μ))) -
        X ν (Blocks.proj z)‖ ≤ α₁ := by
      rw [Blocks.DomSeq.proj_add_ez]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans ha) ha₁ 2)
        (norm_nonneg _)).trans hDXphysical
    have hGauged := CubeSmallField.cube_small_field_i 1 a t α₁ one_pos ha ht hα₁ hSmall
      (u z) (u (z + Blocks.DomSeq.ez μ)) (U μ (Blocks.proj z))
      (G.unitary _ (hu _ (hBox z hz))) (G.unitary _ (hu _ (hBox _ hμ)))
      (A μ z) (X ν (Blocks.proj z)) (X ν (Blocks.proj (z + Blocks.DomSeq.ez μ)))
      (A ν z) (A ν (z + Blocks.DomSeq.ez μ)) (B ν z) (B ν (z + Blocks.DomSeq.ez μ))
      (by simpa using (hA μ z (hBox z hz) (hBox _ hμ)).2.1)
      (by simp [B]) (by simp [B])
      (hXValue ν z hz hν) (hXValue ν _ hμ hμν)
      (hAValue ν z hz hν) (hAValue ν _ hμ hμν) (hAValue μ z hz hμ)
      (by simpa using hDX) (by simpa using hDD)
    exact (by simpa using hGauged.2.2 : a ^ 2 * ‖B ν (z + Blocks.DomSeq.ez μ) - B ν z‖ ≤
      18 * (t + α₁)).trans hBound

set_option maxRecDepth 6000 in
-- Use the original wide-class constant to form the physical plaquette bound.
/-- The regularity of the wide class gives (S1)–(S5). The supplied
divergence sources give (S6) with the factor `4 * L^3`. -/
theorem retained_regular_pair_setting_with_source {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ)
    (hcAvg : 0 < cAvg) :
    ∀ (ΩD : Set Torus) (U : Cfg), RetainedPairSettingGeometry G ΩD U P θ ϱ →
      LatticeKappa.IsGField G U →
    ∀ α₀ : ℝ, 0 ≤ α₀ → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Forms) (α₁ : ℝ), 0 ≤ α₁ →
      (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X μ x ∈ G.lieC) →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      30 * (N : ℝ) * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀ + α₁ ≤
        retainedRegularSettingCutoff P N cPair cAvg c₆ cS →
      let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp ∧
      ∀ (β γ : ℝ), 0 < β → β < 1 → 0 ≤ γ →
        ∀ (K : TwoForms) (ψ : Scalars) (p : Forms),
        (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ μ ν x, K μ ν x = -K ν μ x) →
        (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
        Transports.DivSize S.toDomSeq U (((aC S)^2) • K) (((aC S)^2) • ψ) (((aC S)^3) • p) β γ →
        RetainedPairDivergenceWitness G V (landauDivergenceCurrent U K ψ p) β (4 * (S.L : ℝ)^3 * γ)
          K ψ (retainedDivergenceCorrection U V K ψ p) := by
  classical
  intro ΩD U hGeo hU α₀ hα₀ hReg X α₁ hα₁ hXc hX hBudget εp V
  let M : ℝ := (S.L : ℝ)^S.mM
  let σ := 30 * (N : ℝ) * (S.L : ℝ)^3 * M * α₀ + α₁
  let t := 10 * (S.L : ℝ) * M * α₀
  let D := S.ef ⁻¹' ΩD
  let E := nearD S D
  have hL0 : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL1 : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL3 : 3 ≤ (S.L : ℝ) := by exact_mod_cast S.three_le_L
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hε : 0 ≤ εp := by dsimp only [εp]; positivity
  obtain ⟨hMσ, hεσ, htσ, hασ⟩ := RegularSetting.sigma_bounds hN1 hL3 hM hα₀ hα₁
  have hCuts := hBudget
  change σ ≤ retainedRegularSettingCutoff P N cPair cAvg c₆ cS at hCuts
  simp only [retainedRegularSettingCutoff, le_min_iff] at hCuts
  obtain ⟨hcut₀, hcut₁, hcut₂, hcut₃, hcut₄⟩ := hCuts
  have hCut := (retained_propagator_corollary_cutoff_bounds (N := N) S.Lpos P hcAvg).2.1
  have hσ64 : σ ≤ 1 / (64 * (S.L : ℝ)) := by
    refine hcut₀.trans ?_
    have h := div_le_div_of_nonneg_right (hCut.trans (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [div_div] at h
    simpa only [show 32 * (S.L : ℝ) * 2 = 64 * (S.L : ℝ) by ring] using h
  have hR : 21 * S.L ≤ S.R := P.size.R_sf_ge.trans hGeo.2.1
  have hRM : 21 * (S.L : ℝ) * M ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    dsimp only [M]
    exact_mod_cast Nat.mul_le_mul_right (S.L^S.mM) hR
  have hRMl : (S.L : ℝ) ≤ S.toDomSeq.RM := by
    have hM1 : 1 ≤ M := one_le_pow₀ hL1
    change (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact (by nlinarith [mul_le_mul_of_nonneg_left hM1 hL0.le] :
      (S.L : ℝ) ≤ 21 * (S.L : ℝ) * M).trans hRM
  have hWide : WideDom S D := (retained_landau_wide_domain_conditions ΩD hGeo.1).1
  have h320 : 320 * (S.L : ℝ) * M * α₀ ≤ 1 :=
    RegularSetting.wide_class_condition hN1 hL3 hM hα₀ hα₁ hσ64
  have hεP : εp ≤ cPair := hεσ.trans hcut₁
  have hαP : α₁ ≤ cPair := hασ.trans hcut₁
  have hεA : (S.L : ℝ)^2 * εp ≤ cAvg := by
    have h := (le_div_iff₀ (pow_pos hL0 2)).mp (hεσ.trans hcut₂)
    change (S.L : ℝ)^2 * (30 * Real.sqrt N * (S.L : ℝ)^3 * M * α₀) ≤ cAvg
    nlinarith only [h]
  have hαA : (S.L : ℝ) * α₁ ≤ cAvg := by
    have h := (le_div_iff₀ (pow_pos hL0 2)).mp (hασ.trans hcut₂)
    have hLsq : (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hLsq hα₁).trans (by simpa only [mul_comm] using h)
  have hLast : Real.sqrt N * εp + 10 * (S.L : ℝ)^2 * α₁ ≤ c₆ / (S.L : ℝ)^2 := by
    refine (RegularSetting.s4_last hεσ hασ).trans ?_
    have h := (le_div_iff₀ (show 0 < (Real.sqrt N + 10 * (S.L : ℝ)^2) * (S.L : ℝ)^2
      by positivity)).mp hcut₃
    exact (le_div_iff₀ (pow_pos hL0 2)).2 (by nlinarith only [h])
  have hPlaq : ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ E) (εp * (a0 S / sp S.L S.k j)^2) := by
    intro j _ μ ν x hx
    have hxΩ : PlaqIn (S.toDomSeq.Ω j) μ ν x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    have hxE : PlaqIn E μ ν x := ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩
    have hp := wide_plaquettes_retained hWide hRM hα₀ h320 hReg μ ν hxΩ hxE
    have hScale : a0 S / sp S.L S.k j = ((S.L : ℝ)^j)⁻¹ := by
      change eta S.L S.k / ((S.L : ℝ)^j * eta S.L S.k) = _
      field_simp [(eta_pos (k := S.k) S.Lpos).ne']
    rw [hScale, inv_pow, ← div_eq_mul_inv]
    refine hp.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have hsqrt : 1 ≤ Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
    dsimp only [εp]
    calc
      _ = 1 * (30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) := by ring
      _ ≤ Real.sqrt N * (30 * (S.L : ℝ)^3 * (S.L : ℝ)^S.mM * α₀) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ = _ := by ring
  let Y := truncD S D X
  have hY : RegCovFieldOn S Set.univ U Y α₁ := regCovField_truncD G hU hα₁ hWide hX
  have hYc (μ : Fin 4) (x : Fine) : Y μ x ∈ G.lieC := by
    by_cases hx : x ∈ E
    · dsimp only [Y]
      rw [truncD_of_mem hx]
      exact hXc μ x hx
    · dsimp only [Y]
      rw [truncD_of_not_mem hx]
      exact (G.lieCSubmodule hG).zero_mem
  have htα : t + α₁ ≤ σ := RegularSetting.t_add_le hN1 hL3 hM hα₀
  have hSmall : t + α₁ ≤ 1 / 32 :=
    (htα.trans hσ64).trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hGaugeBound : 18 * (t + α₁) ≤ cS :=
    mul_comm (18 : ℝ) (t + α₁) ▸ (le_div_iff₀ (by norm_num : (0 : ℝ) < 18)).mp (htα.trans hcut₄)
  have hGauges := retained_pair_small_cube_gauges hG hWide hR U Y hα₀ hα₁ hReg hYc hY hSmall hGaugeBound
  have hBackground : RetainedPairBackgroundSetting G ΩD U X P cPair cAvg c₆ cS θ ϱ α₀ α₁ εp :=
    ⟨hGeo, hU, hReg, hα₀, hMσ.trans hcut₀, hPlaq, hα₁, hXc, hX,
      hε, hεP, hαP, hεA, hαA, hLast, hGauges⟩
  refine ⟨hBackground, ?_⟩
  intro β γ hβ hβ' hγ K ψ p hK hKskew hψ hp hJ
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 64 * (S.L : ℝ) by positivity)).mp (hασ.trans hσ64)
    nlinarith only [h]
  have hA : Transports.RegA S.toDomSeq Y α₁ := by
    intro i _ μ x hx hx'
    apply (le_div_iff₀ (pow_pos hL0 i)).2
    rw [mul_comm]
    exact hY.value i μ x trivial (S.mem_toDomSeq_Ω.mp hx) (S.mem_toDomSeq_Ω.mp hx')
  exact retained_pair_divergence_conversion hG hGc hconn U Y hU hYc hRMl hα hA
    hβ hβ' K ψ p hK hKskew hψ hp hJ

theorem retained_regular_pair_setting {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ)
    (hcAvg : 0 < cAvg) :
    RetainedRegularSettingTheorem G P cPair cAvg c₆ cS θ ϱ := by
  intro ΩD U hGeo hU α₀ hα₀ hReg X α₁ hα₁ hXc hX hBudget εp
  obtain ⟨hBg, hSource⟩ := retained_regular_pair_setting_with_source hG hGc hconn
    P cPair cAvg c₆ cS θ ϱ hcAvg ΩD U hGeo hU α₀ hα₀ hReg X α₁ hα₁ hXc hX hBudget
  refine ⟨hBg, ?_⟩
  intro β γ hβ hβ' hγ K ψ p hK hSkew hψ hp hNorm
  exact ⟨hBg, hβ, hβ', by positivity, K, ψ, _, hSource β γ hβ hβ' hγ K ψ p hK hSkew hψ hp hNorm⟩

end

end CoreLean.WalkLocal
