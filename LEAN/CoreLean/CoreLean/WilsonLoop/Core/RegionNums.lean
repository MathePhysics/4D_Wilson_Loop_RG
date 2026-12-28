module

public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Core.DensityStepTerms
public import CoreLean.WilsonLoop.Core.DensityGammaNums
public import CoreLean.WilsonLoop.Core.DensityWalkNums
public import CoreLean.WilsonLoop.Core.StepWeightTerms
public import CoreLean.WilsonLoop.Core.DensityTermIn
public import CoreLean.WilsonLoop.Core.DensityStepRegular

@[expose] public section

/-!
# The numbers of the step in a region

Core, the proof of `lem:step-term` (`BALABAN_CORE.tex`): the numbers `P(X)` of a region are bounded with constants which are chosen after the constants of the density and before `γ`. This file lists these
numbers (`RegionNums`) and the conditions on them (`RegionNums.IsGood`), for the step of the order `n` and for a bound `b` of the changes of `1/g_j²`. The conditions have the form in which the theorems on
the choice of `γ` supply them (`exists_gamma_partsNums`, `exists_gamma_stepParts`, `exists_gamma_uncutTerms`, `exists_walkSize`, `exists_actStep`, `exists_stepRead`).
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- **The numbers of the bounds of `P(X)`**: the radii of the arguments, the constants of the activities and of the walks, the data of the thresholds, and the lengths. -/
structure RegionNums where
  (t₀ ν₁ γ₀ ε θ₀ θ y₀ rr Rr c₀ C₀ ts tsm cA CA Cr cR Crr Kj c₂ β τ η ε' Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ CS δ₀ cζ κ₀ KD f cρ ct ch Cu cu c₃ : ℝ)
  Kb : ℕ → ℝ
  (Dd tt m q mP mU m₂ R₁ : ℕ)
  Dt : ThresholdData

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

/-- **The conditions on the numbers of the step of the order `n` in a region.** -/
structure RegionNums.IsGood [ConnectedSpace G.carrier] (𝒲 : StepWorld Φ) {n : ℕ} (hk : n < C.k) (b : ℝ) (u : RegionNums) : Prop where
  admissible : Φ.s.IsAdmissible u.Dt C
  -- the numbers of the terms of `P(X)`
  parts : PartsNums 𝒲.𝔫 N (Module.finrank ℝ (HS Φ.c.hG)) C.L C.eM u.cA u.CA u.Cr Φ.c.κ 𝒲.E₁ Φ.K₁ Φ.K₂ u.cR u.Crr jacConst.{0, 0} u.Kj
    ((2 * 𝒲.𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝒲.𝔫.mw + 2 * (C.L : ℝ) ^ admExp Φ.c.hG 𝒲.R₀ ((by norm_num : 28 ≤ 49).trans 𝒲.L49)) (admRad Φ.c.hG 𝒲.R₀ ((by norm_num : 28 ≤ 49).trans 𝒲.L49))
    (admDer Φ.c.hG 𝒲.R₀ ((by norm_num : 28 ≤ 49).trans 𝒲.L49)) u.c₂ u.β u.τ u.η u.ε' (Φ.s.g n) (Φ.s.ϑ n) (Φ.s.ϑ n / Φ.s.g n) u.t₀ (2 * u.ν₁ + u.ε) (u.γ₀ + u.ε) u.θ (2 * Φ.c.boundaryFieldRadius (n + 1)) u.y₀
    ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) u.Rr (C.R (n + 1))
  τ_nonneg : 0 ≤ u.τ
  y₀_eq : u.y₀ = (1 + u.θ) * (Φ.K₂ * (Φ.s.ϑ n / Φ.s.g n) + 5 * ((Φ.s.g n)⁻¹ * (2 * Φ.c.boundaryFieldRadius (n + 1))))
  K₂_pos : 0 < Φ.K₂
  ϑ_eq : Φ.c.historyTests.ϑ n = ENNReal.ofReal (Φ.s.ϑ n)
  stepParts : StepPartsHold G 𝒲.R₀ 𝒲.𝔫.rM u.mP u.Dt 𝒲.F C.eM 𝒲.𝔫.mw 𝒲.𝔫.γ u.κp u.c₁₂ u.C₁₉ Φ.K₂ u.κ₀ u.KD u.f u.cρ b Φ.c.B₀ u.ct u.τ u.cζ u.c₂ u.Dt.γ u.Dt.γ_pos
  uncut : UncutTermsHold.{0, 0} Φ.c.hG Φ.c.minimiser Φ.c.eMc u.Cu u.cu u.Dt 𝒲.𝔫.F C.eM 𝒲.𝔫.mw 𝒲.𝔫.γ 𝒲.𝔫.CD Φ.c.κ Φ.K₂ u.Crr u.cR u.β u.ch u.c₂ u.Dt.γ u.Dt.γ_pos
  field_eq : Φ.c.boundaryFieldRadius (n + 1) = Φ.s.bdFieldRadius C.k u.ch (n + 1)
  -- the walks of the activities
  act : ∀ (S : SeqDom), S.L = C.L → S.mM = C.eM → ∀ hj : n + 1 ≤ S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw) (ΩD : Set (Tor (ellT S.L S.mT))) [Fact (S.IsWide ΩD)],
      (∀ hM hR, GridDirichlet (walkSeq S n 𝒲.𝔫.mw hmw hC) hM hR ΩD) → ActStep Φ.c.hG 𝒲.𝔫.rM 𝒲.𝔫.F hj hmw hC ΩD 𝒲.𝔫.γ 𝒲.𝔫.CD
  γr_nonneg : 0 ≤ 𝒲.𝔫.F.γr
  cGam'_pos : 0 < 𝒲.𝔫.F.cGam'
  cGam'_le : 𝒲.𝔫.F.cGam' ≤ 𝒲.𝔫.F.cGam
  cGam_le : 𝒲.𝔫.F.cGam ≤ 𝒲.𝔫.F.cE
  cE_le : 𝒲.𝔫.F.cE ≤ 𝒲.𝔫.F.ccube
  ccube_le : 𝒲.𝔫.F.ccube ≤ 1 / 48
  cGam_jac : 𝒲.𝔫.F.cGam ≤ jacFactorConst.{0, 0} Φ.c.hG 𝒲.R₀ ((by norm_num : 28 ≤ 49).trans 𝒲.L49)
  γ_pos : 0 < 𝒲.𝔫.γ
  β_pos : 0 < 𝒲.𝔫.F.β
  β_le : 𝒲.𝔫.F.β ≤ Φ.Q₀.βd
  βd_lt : Φ.Q₀.βd < 1
  RX_ge : 32 * C.L ≤ 𝒲.𝔫.F.RX + 9
  κM : 2 ^ 17 * (4 * Φ.c.κ + 1) ≤ 𝒲.𝔫.F.δI * (C.L : ℝ) ^ C.eM
  κ_kappaL : kappaL ≤ Φ.c.κ
  E₁_ge : 1 ≤ 𝒲.E₁
  C₁₀_pos : 0 < 𝒲.𝔫.C₁₀
  Kj_ge : 8 * ((C.L : ℝ) ^ (C.eM + 1)) ^ 4 * (jacConst.{0, 0} * Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.hG)) ≤ u.Kj
  -- the walks of the potentials `V₀`
  objs : ∀ (S : SeqDom), S.L = C.L → S.mM = C.eM → ∀ hj : n < S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → (∀ j, n + 1 < j → S.Ω j = ∅) →
    ∀ (hmw' : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw) (ΩD : Set (Tor (ellT (walkSeq S n 𝒲.𝔫.mw hmw' hC).L (walkSeq S n 𝒲.𝔫.mw hmw' hC).mT))) [Fact (S.IsWide ΩD)],
      (∀ hM hR, GridDirichlet (walkSeq S n 𝒲.𝔫.mw hmw' hC) hM hR ΩD) → ∀ (Q : PairSetting Φ.c.hG S), Q.P.SameNumbers 𝒲.P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd = Φ.Q₀.βd →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n 𝒲.𝔫.mw 𝒲.F.RW ΩD W → (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds (S := S) Φ.c.hG W U u.αb → CriticalField S Φ.c.hG U →
      retainedSecondProjectedGreen (S := walkSeq S n 𝒲.𝔫.mw hmw' hC) Φ.c.hG ΩD U (current (PairConcrete.aC (walkSeq S n 𝒲.𝔫.mw hmw' hC)) Φ.c.hG U)
        (current (PairConcrete.aC (walkSeq S n 𝒲.𝔫.mw hmw' hC)) Φ.c.hG U) = 0 →
      Nonempty (StepObjs Φ.c.hG 𝒲.𝔫.rM 𝒲.F hj hmw' hC ΩD Q U 𝒲.𝔫.γ u.Bv u.κp u.c₁₂ u.C₁₉ u.a₃ u.a₅ u.αb u.C₁₇)
  sizes : ∀ (S : SeqDom), S.L = C.L → S.mM = C.eM → n < S.k → 27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT →
    ∀ (hmw' : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw), StepSizes S n 𝒲.𝔫.mw hmw' hC (𝒲.F.δ / 4) u.m₂ u.R₁ u.CS u.δ₀
  omega_le : ∀ S : SeqDom, S.L = C.L → S.mM = C.eM → 27 ≤ S.R → (C.L : ℝ) ^ 12 * layerOmega S 𝒲.𝔫.mw 𝒲.F ≤ 1 / 2
  zeta : ∀ (S : SeqDom), S.L = C.L → S.mM = C.eM → n < S.k → ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n u.cζ (StepCubes.stepZeta S n k)
  /-- The operators are chosen with the numbers of those of the new `𝐑`-terms (`StepRNumbers.objs`). -/
  objs_eq : u.Bv = 𝒲.rn.Bv ∧ u.κp = 𝒲.rn.κp ∧ u.c₁₂ = 𝒲.rn.c₁₂ ∧ u.C₁₉ = 𝒲.rn.C₁₉ ∧ u.a₃ = 𝒲.rn.a₃ ∧ u.a₅ = 𝒲.rn.a₅ ∧ u.αb = 𝒲.cloc ∧ u.C₁₇ = 𝒲.rn.C₁₇
  F_β : 𝒲.F.β = Φ.Q₀.βd
  κp_ge : 2 ^ 10 * Φ.c.κ ≤ u.κp
  κ_ge : 5 * (kappaC + 7) ≤ Φ.c.κ
  -- the block sizes
  M_ge : 8 ≤ C.M
  M₂_le : (C.L + 9) * C.M₂ ≤ C.M
  mw_ge : 3 ≤ 𝒲.𝔫.mw
  mw_lt : 𝒲.𝔫.mw < C.eM
  block_act : (24 + 2 * 𝒲.𝔫.F.RW) * C.L ^ 𝒲.𝔫.mw * C.L ≤ C.L ^ C.eM
  block_walk : (24 + 2 * 𝒲.F.RW) * C.L ^ 𝒲.𝔫.mw * C.L ≤ C.L ^ C.eM
  exp_adm : 6 * C.L * (21 * C.L) * C.L ^ admExp Φ.c.hG 𝒲.R₀ ((by norm_num : 28 ≤ 49).trans 𝒲.L49) ≤ C.L ^ 𝒲.𝔫.mw
  exp_parts : 6 * C.L * (21 * C.L) * C.L ^ u.mP ≤ C.L ^ 𝒲.𝔫.mw
  levels : ∀ S : SeqDom, S.L = C.L → S.mT = C.mT → S.k = C.k → 8 * hS S + 8 ≤ nn (hS S) S.mT S.k n
  size_ge : ∀ S : SeqDom, S.L = C.L → S.mM = C.eM → S.mT = C.mT → S.k = C.k → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT
  -- the lengths
  diam_le : ∀ T : SeqDom, T.L = C.L → T.mM = 𝒲.𝔫.mw → u.rr + diamC T 𝒲.𝔫.F.RW ≤ u.tt
  tt_ge : 1 ≤ u.tt
  tt_le : u.tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L)
  m_le : 2 * (u.m + 2) ≤ C.R (n + 1)
  Dd_le : u.Dd + 1 ≤ C.M * C.R (n + 1) * C.L
  Dd_ge : u.cR * C.R (n + 1) ≤ 𝒲.𝔫.F.δI / 8 * u.Dd
  rr_ge : Real.exp (-(𝒲.𝔫.F.δI / 16 * u.rr)) ≤ u.Crr * Real.exp (-(u.cR * C.R (n + 1)))
  q_le : u.q + 2 ≤ C.M * C.R (n + 1) * C.L
  q_le_m : u.q + 1 ≤ u.m * (C.M * C.L)
  q_ge : Real.exp (-(𝒲.𝔫.F.δI / 16 * u.q)) ≤ u.Crr * Real.exp (-(u.cR * C.R (n + 1)))
  Crr_ge : Real.exp (-(𝒲.𝔫.F.δI / 16 * (-1))) ≤ u.Crr
  -- the radii of the arguments
  θ₀_nonneg : 0 ≤ u.θ₀
  θ₀_lt : u.θ₀ < u.θ
  ε_pos : 0 < u.ε
  rotation_le : ∀ m, 1 ≤ m → n ≤ m → m ≤ n + 1 → Φ.c.rotationRadius m ≤ u.θ₀
  τr_le : ∀ l ≤ n + 1, Φ.τr l ≤ u.t₀
  ρ₁_le : ∀ l ≤ n + 1, Φ.ρ.ρ₁ l ≤ u.ν₁
  ρ₀_le : ∀ l ≤ n + 1, Φ.ρ.ρ₀ l / Φ.ρ.CJ ≤ u.γ₀
  ν₁_lt : u.ν₁ < 1 / 1024
  t₀_le : u.t₀ ≤ u.γ₀
  /-- The arguments are read by the new regular terms and by the second family (`exists_stepRead`). -/
  reads : StepReadHolds 𝒲.P₀ C.eM Φ.c.ᾱ₀ Φ.c.ᾱ₁ u.c₃
  read_le : u.t₀ + (2 * u.ν₁ + u.ε) + (u.γ₀ + u.ε) ≤ u.c₃
  -- the moves of the old terms
  move : ∀ S : SeqDom, S.L = C.L → StepMoveNums Φ.c n u.c₀ u.C₀ u.tsm (nearFactor S n 𝒲.F (4 * Label.reach C n)) Φ.θmv
  moveConst : MoveConst G (hS 𝒲.R₀) u.c₀ u.C₀
  c₀_le : u.c₀ ≤ 1 / 2
  c₀_log : 2 * u.c₀ ≤ Φ.c.r
  Da_le : (Φ.Da + 3) * C.L ^ n ≤ 3 * Label.reach C n
  tsm_le : u.tsm ≤ Φ.ρ.ρ₂ n
  radii_valid : ∀ i ≤ n, ∀ l, (l = 7 / 8 ∨ l = 1) → (⟨Φ.c.rotationRadius, l, Φ.c.boundaryFieldRadius⟩ : BoundaryRadii).IsValid i
  t₀_move : (C.L : ℝ) ^ 2 * u.t₀ ≤ u.c₀
  ν₁_move : 2 * u.ν₁ < u.c₀
  ts_nonneg : 0 ≤ u.ts
  ts_lt : u.ts < u.tsm
  ts_ge : u.ct * Φ.s.α₀ n ≤ u.ts
  -- the constants of the density
  Kb_nonneg : ∀ m, 0 ≤ u.Kb m
  Kb_le : ∀ i, u.Kb i ≤ 2 * Φ.c.B₀ * relicCount C Φ.s.ĝ i
  Kb_gt : ∀ r : ℕ × Finset (Site C.size), r.1 ≤ n → Φ.c.B₀ * Φ.Sp.relicNumber r < u.Kb r.1
  ϱ_le : ∀ i ≤ n, 0 ≤ Φ.c.ϱ i ∧ Φ.c.ϱ i ≤ Φ.s.ĝ i ^ u.κ₀
  depth_le : Φ.c.collection.depthConstant u.Dt C u.f u.cρ ≤ u.KD
  coll₀ : ∀ i ≤ n, Φ.c.collection.ρ₀ i = Φ.s.α₀ i / u.f
  coll₁ : ∀ i ≤ n, Φ.c.collection.ρ₁ i = Φ.s.α₁ i / u.f
  coll₂ : ∀ i ≤ n, Φ.c.collection.ρ₂ i = u.cρ * Φ.c.collection.ρ₀ i
  -- the bound of the new boundary terms
  bP_nonneg : 0 ≤ Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * u.β
  bP_le : Real.exp (2 * Φ.c.κ) * stepE₀ 𝒲.𝔫.F (Module.finrank ℝ (JacReal.VR Φ.c.hG)) C.L C.eM Φ.c.κ + 6 * u.β ≤ 𝒲.pn.bP

end CoreLean.WilsonLoop

end
