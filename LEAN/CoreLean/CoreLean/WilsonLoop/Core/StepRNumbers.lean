module

public import CoreLean.LAStepGridRep
public import CoreLean.WilsonLoop.Core.CreatedGamma
public import CoreLean.WilsonLoop.Core.DensityWalkNums
public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.StepRadiiOf
public import CoreLean.WilsonLoop.Core.StepSource
public import CoreLean.WilsonLoop.Core.StepWalksCorr

@[expose] public section

/-!
# The numbers of the new `𝐑`-terms of a step

Core, `prop:step-r-family`, `lem:step-r-constants`: the numbers of the walks, of the source, and of the old `𝐑`-terms with which the new terms of a step on the torus are formed, with all the conditions on
them.

* `StepObjsAt`: the operators of the walks exist for given numbers.
* `CreatedStage.HasNums`: the conclusion of `lem:step-r-constants` for one system of parameters.
* `StepRNumbers`: the numbers and their conditions.
-/

open Set Finset Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

/-- **The operators of the walks exist** for the numbers `F`, the block sizes `M_w = L^{mw}`, `M = L^{mM}`, and the numbers of the bounds, at every critical field with the bound `α_b` which satisfies the
Landau condition. -/
def StepObjsAt {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (rM : ℝ) (F : WalkNums) (mw mM : ℕ) (γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ) : Prop :=
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → S.mM = mM → ∀ hj : n < S.k, 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → (∀ j, n + 1 < j → S.Ω j = ∅) →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (walkSeq S n mw hmw' hC) hM hR ΩD) → ∀ (Q : PairSetting hG S), Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd = F.β →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw F.RW ΩD W → (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) → RetainedBaseFieldBounds (S := S) hG W U αb → CriticalField S hG U →
      retainedSecondProjectedGreen (S := walkSeq S n mw hmw' hC) hG ΩD U (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U)
        (current (PairConcrete.aC (walkSeq S n mw hmw' hC)) hG U) = 0 →
      Nonempty (StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)

/-- **The conclusion of `lem:step-r-constants`** (`CreatedStage.exists_gamma`) for the constants `K` and one system of parameters. -/
def _root_.CoreLean.WalkFamilies.CreatedStage.HasNums (K : CreatedStage) (s : StepNumbers) (C : CubeSystem) {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞), n < C.k → K.Fits X (s.ϑ n) (s.g n) →
  ∀ {a₀ a₁ : ℝ}, a₀ = K.fR / 2 * s.α₀ (n + 1) → a₁ = K.fR / 2 * s.α₁ (n + 1) →
    5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g| ≤ K.rs ∧ X.SpaceRadii K.Br a₀ a₁ ∧
    ∀ {Λ : ℝ}, 0 < Λ → ∀ {m : MoveNums}, m = createdMoves 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) K.Br a₀ a₁ (K.c * (s.α₀ n / K.f)) Λ →
      Real.exp m.tA - 1 ≤ K.r₀ ∧ 4 * max a₁ a₀ < 𝒢.S.L * m.tJ ∧
      ∀ {T : Finset (FinerIdx 𝒢.step.lt_k.le)} {Ns : ℕ} {ϱ : Fin (n + 1) → ℝ}, 1 ≤ Ns → (Ns : ℝ) ≤ K.a + K.b * WilsonLoop.logInv (s.ĝ n) →
        (∀ i ∈ T, n < (i.1 : ℕ) + Ns) → (T.Nonempty → ∃ i ∈ T, Λ ≤ K.CΛ / (K.c * (s.α₀ i.1 / K.f))) → (∀ j, 0 ≤ ϱ j) → (∀ i ∈ T, ϱ i.1 ≤ s.ĝ i.1 ^ K.κ₀) →
        ∃ ν' : X.CreatedNums K.F K.κp K.c₁₂ K.C₁₉ T m (K.CB * (5 / 3 * (3 / 5 * (𝔫.εf / 𝒞.g)) * |𝒞.g|)) (3 / 5 * (𝔫.εf / 𝒞.g)) ϱ,
          ν'.α = 2 * max a₀ a₁ / 𝒢.S.L ∧ ν'.b₀ = 2 * a₀ ∧ ν'.b₁ = 2 * a₁ ∧ ν'.κr = 5 / 4 * κ ∧
          2 ^ 13 * PolymerGrid.C7 * epsHm 𝔫.cA E₀ ν'.εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (3 / 5 * (𝔫.εf / 𝒞.g)) 0 * (ν'.εW / ν'.εV') ≤
            1 / 2 * s.ĝ (n + 1) ^ K.κ₀

/-- For small `γ` the numbers exist for every admissible system. -/
theorem _root_.CoreLean.WalkFamilies.CreatedStage.exists_gamma_hasNums (K : CreatedStage) (D : ThresholdData) (hp₀ : 0 ≤ D.p₀) (hq : D.p₀ + 2 < D.q₀) (hq₁ : D.q₁ = D.q₀) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C →
      ∀ {G : GaugeGroup N} (hG : G.LieInput), K.HasNums s C hG := by
  obtain ⟨γ₅, h0, h1, H⟩ := K.exists_gamma D hp₀ hq hq₁
  exact ⟨γ₅, h0, h1, fun γ hγ hle s C hs G hG => H γ hγ hle hs⟩

/-- **The numbers of the new `𝐑`-terms of the steps of a frame**, with their conditions. -/
structure StepRNumbers {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (Φ : StepFrame C G) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants Φ.c.hG R₀.L) (hP₀ : P₀.Good) (𝔫 : FluctNums) (F : WalkNums) (E₁ cloc r₀R c₅ cdl Crm : ℝ) (mB RB : ℕ) (αR : ℕ → ℝ) where
  h28 : 28 ≤ R₀.L
  rM_pos : 0 < 𝔫.rM
  γ_pos : 0 < 𝔫.γ
  /-- The walks. -/
  RW_ge : 30 ≤ F.RW
  RW_le : F.RW ≤ 𝔫.F.RW
  RX_ge : 32 * R₀.L ≤ F.RX
  RW_ne : F.RW ≠ F.RX
  e_eq : F.e = F.m' + 2
  β_eq : Φ.Q₀.βd = F.β
  ccube_le : F.ccube ≤ 1 / 256
  cGam_le : 𝔫.F.cGam' ≤ F.cE
  one_le_mw : 1 ≤ 𝔫.mw
  RWM : (20 + 2 * F.RW) * C.L * C.L ^ 𝔫.mw ≤ C.L ^ C.eM
  omega_le : (C.L : ℝ) ^ 4 * layerOmega Φ.D₀.toSeqDom 𝔫.mw F ≤ 1 / 2
  walk_low : (StepGrid.exists_walksCorr Φ.c.hG G.isClosed_mats hconn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose ≤ F.m'
  walk_mw : (StepGrid.exists_walksCorr Φ.c.hG G.isClosed_mats hconn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose ≤ 𝔫.mw
  walk_c : F.ccube ≤ (StepGrid.exists_walksCorr Φ.c.hG G.isClosed_mats hconn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose_spec.choose
  sizes : ∃ (m₁ R₁ : ℕ) (CS δ₀ : ℝ), ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → S.mM = C.eM → n < S.k → 27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT →
    ∀ (hmw' : 𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝔫.mw), StepSizes S n 𝔫.mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀
  /-- The operators. -/
  Bv : ℝ
  κp : ℝ
  c₁₂ : ℝ
  C₁₉ : ℝ
  a₃ : ℝ
  a₅ : ℝ
  C₁₇ : ℝ
  C₁₉_nonneg : 0 ≤ C₁₉
  objs : StepObjsAt Φ.c.hG R₀ P₀ 𝔫.rM F 𝔫.mw C.eM 𝔫.γ Bv κp c₁₂ C₁₉ a₃ a₅ cloc C₁₇
  /-- The source. -/
  source_c : F.ccube ≤ (WalkFamilies.FluctStep.exists_stepSource G Φ.c.hG G.isClosed_mats R₀ h28 𝔫.rM rM_pos).choose
  /-- The constants of `lem:step-r-constants`. -/
  K : CreatedStage
  hasNums : K.HasNums Φ.s C Φ.c.hG
  F_eq : K.F = F
  L_eq : K.L = C.L
  mM_eq : K.mM = C.eM
  κ_eq : K.κ = Φ.c.κ
  κp_eq : K.κp = κp
  E₀_eq : K.E₀ = E₁
  ᾱ₀_eq : K.α₀ = Φ.c.ᾱ₀
  ᾱ₁_eq : K.α₁ = Φ.c.ᾱ₁
  cA_eq : K.cA = 𝔫.cA
  CA_eq : K.CA = 𝔫.CA
  C₁₀_eq : K.C₁₀ = 𝔫.C₁₀
  q_eq : K.q = 𝔫.q
  csp_eq : K.csp = 𝔫.csp
  cG_eq : K.cG = 𝔫.F.cGam'
  γF_eq : K.γF = 𝔫.γ
  C₁₈_eq : K.C₁₈ = 𝔫.C₁₈
  fR_eq : K.fR = Φ.c.fR
  Br_eq : K.Br = Φ.Q₀.Br
  C₁₉_eq : K.C₁₉ = C₁₉
  c₁₂_eq : K.c₁₂ = c₁₂
  CB_eq : K.CB = (WalkFamilies.FluctStep.exists_stepSource G Φ.c.hG G.isClosed_mats R₀ h28 𝔫.rM rM_pos).choose_spec.choose
  rs_eq : K.rs = (WalkFamilies.FluctStep.exists_stepSource G Φ.c.hG G.isClosed_mats R₀ h28 𝔫.rM rM_pos).choose_spec.choose_spec.choose
  r₀_le : K.r₀ ≤ r₀R
  /-- The radii of the density are those of the system of parameters. -/
  α₀_eq : ∀ j ≤ C.k, Φ.c.α₀ j = Φ.s.α₀ j
  α₁_eq : ∀ j ≤ C.k, Φ.c.α₁ j = Φ.s.α₁ j
  /-- The bounds of the old terms, and the number of the scales which have not been collected. -/
  ϱ_eq : ∀ j ≤ C.k, 1 ≤ j → Φ.c.ϱ j = Φ.s.ĝ j ^ K.κ₀
  depth_le : ∀ n < C.k, ∃ Ns : ℕ, 1 ≤ Ns ∧ (Ns : ℝ) ≤ K.a + K.b * logInv (Φ.s.ĝ n) ∧ ∀ j ≤ n, 1 ≤ j → n < j + Φ.c.collection.depth C j → n < j + Ns
  r_dvd : ∀ n (hk : n < C.k), ∀ j (hj : j ≤ n), 1 ≤ j → (C.r j (hj.trans hk.le)).side ∣ (C.r (n + 1) hk).side
  /-- The coordinates at the trivial pair. -/
  ρ₀_pos : ∀ i, 0 < Φ.ρ.ρ₀ i
  c_pos : 0 < Φ.ρ.c
  c_le : Φ.ρ.c ≤ 1
  weights_le : ∀ j < C.k, 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * Φ.ρ.CJ / (Φ.ρ.c * min (Φ.ρ.ρ₀ j) (Φ.ρ.ρ₀ (j + 1))) ≤ K.CΛ / (K.c * (Φ.s.α₀ j / K.f))
  /-- The radii of the spaces. -/
  space_sum : Φ.Q₀.Br * Φ.c.ᾱ₀ + Φ.c.ᾱ₁ ≤ gamF 𝔫.CA C.L ((C.L : ℝ) ^ C.eM) 𝔫.F.cGam' 𝔫.γ 𝔫.csp
  space_five : 5 * 𝔫.C₁₈ * (C.L : ℝ) ^ C.eM * Φ.c.ᾱ₀ ≤ Φ.c.ᾱ₁
  rep_le₀ : (C.L : ℝ) ^ 3 * Φ.c.ᾱ₀ ≤ (rep_dev_lieC G Φ.c.hG G.isClosed_mats R₀ P₀ hP₀).choose
  rep_le₁ : (C.L : ℝ) ^ 2 * Φ.c.ᾱ₁ ≤ (rep_dev_lieC G Φ.c.hG G.isClosed_mats R₀ P₀ hP₀).choose
  sets : ∀ n < C.k, SetsInSpaces N Φ.D₀.toSeqDom n mB RB c₅ cdl Crm Φ.ρ αR (Φ.c.fR / 4 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 4 * Φ.c.α₁ (n + 1)) (K.c * (Φ.s.α₀ n / K.f) / 2)

end CoreLean.WilsonLoop

end
