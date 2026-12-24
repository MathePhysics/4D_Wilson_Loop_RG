module

public import CoreLean.RetainedDivergenceOperators
public import CoreLean.RetainedPairMovedPlaquettes
public import CoreLean.RetainedLandauOperatorsComplexAverage

@[expose] public section

/-! Uniform choices for the retained divergence-form pair operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators WalkBridge
  BlockFormDirichlet BlockHolonomies SmallFieldBlocks SFBounds MultiscaleAverages
  PairConcrete CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "D[" ΩD "]" => S.ef ⁻¹' ΩD
local notation "V[" ΩD "," U "," X "]" => AverageHolo.moveC U (truncD S (D[ΩD]) X)
local notation "F[" hG "," ΩD "," V "]" =>
  GsD S hG (fun _ => True) logM V 1 (D[ΩD]) (aC_ne S)

/-- Background data on the physical disc at parameter one. These hold
before choosing a Hölder exponent or introducing the current. -/
structure RetainedDivergenceOperatorChartAt (hG : G.LieInput)
    {L : ℕ} (P : RetainedPropagatorCorollaryParameters L)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) (α₀ α₁ a θ CQ κ γb CT₀ CP CT : ℝ) : Prop where
  wide : S.IsWide ΩD
  wideFine : WideDom S (D[ΩD])
  radius : 21 * S.L ≤ S.R
  exponent : 2 ≤ S.mM
  torus : 16 ≤ ellT S.L S.mT
  size : 8 * (S.L : ℝ)^2 ≤ RM
  sizeNat : 4 * S.L ≤ S.R * S.L ^ S.mM
  separation : S.toContSeq.r1 (1 / 2) (P.rate / 2) ≤ RM
  separationLayer : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM
  logRadius : 32 * Real.log S.L / P.rate ≤ RM
  theta : let δ := min (P.rate / 8) 1
    θ ≤ min (P.rate / 16) (min (δ / 2) (γb * δ / (24 * κ * S.toContSeq.c1 (1 / 2) (δ / 2))))
  schurSlack : CT₀ * α₁ ≤ γb / 8
  small : (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a
  smallPerturbation : 32 * (S.L : ℝ) * α₁ ≤ 1
  regularPerturbation : RegA S.toDomSeq (truncD S (D[ΩD]) X) α₁
  complex : ∀ i x, V[ΩD,U,X] i x ∈ G.complexified
  transports : ∀ y : Bp S, VectorBlockTransports S V[ΩD,U,X] y 2
  plaquettes : ∀ j, 0 < j → j ≤ S.k → LatticePaths.PlaqBound V[ΩD,U,X] (S.toDomSeq.Ω j)
    ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2)
  scalarAverage : ∀ f : Scalars, piF0 hG (D[ΩD]) f = f →
    piB S hG (D[ΩD]) (Qpseq S (fun _ => True) logM V[ΩD,U,X] f) =
      Qpseq S (fun _ => True) logM V[ΩD,U,X] f
  vectorAverage : ∀ v : Forms, piF1 hG (D[ΩD]) v = v → ∀ c : retainedLayerBonds S ΩD,
    Qseq S (fun _ => True) logM V[ΩD,U,X] v c.val ∈ G.lieC
  propagator : ∀ β : ℝ, 0 < β → β < 1 →
    RetainedPropagatorConclusion hG ΩD U X P.rate β β (P.coefficient N)
      (P.B_G_holder β) (P.B_G_mixed β 0) (P.B_G_mixed β β)
  globalGreen : RetainedGlobalGreenClaims hG ΩD V[ΩD,U,X] P.rate
    (retainedGlobalBoundConstant S P.rate (P.coefficient N))
  average : RetainedAverageWeighted S hG V[ΩD,U,X] P.rate CQ
  averageAnalytic : RetainedPairAverageAnalytic ΩD U X
  quadraticProbe : RetainedPairQuadraticProbe V[ΩD,U,X] CQ
  reference : RetainedPairReferenceBlock hG ΩD U V[ΩD,U,X] F[hG,ΩD,U] F[hG,ΩD,V[ΩD,U,X]]
    P.rate κ γb CT₀ α₁
  projectionValue : ∀ J : Forms, let d : Data S N :=
      ⟨fun _ => True, logM, V[ΩD,U,X], J, 1, D[ΩD]⟩
    ∀ w : Bp S → ℝ, landauWeightOfRate (P.rate / 8) w → ∀ A : Forms, piF1 hG (D[ΩD]) A = A →
      landauValueNorm w (-1) (dirichletPcal hG d A) ≤ CP * landauFieldNorm V[ΩD,U,X] w A
  projectionResponse : ∀ J : Forms, let d : Data S N :=
      ⟨fun _ => True, logM, V[ΩD,U,X], J, 1, D[ΩD]⟩
    ∀ w : Bp S → ℝ, landauWeightOfRate (P.rate / 8) w → ∀ f : Forms,
      landauFieldNorm V[ΩD,U,X] w (F[hG,ΩD,V[ΩD,U,X]] (dirichletPcalT hG d f)) ≤
        CT * landauValueNorm w (-3) f

/-- The common chart threshold is chosen before the Hölder exponent. -/
def RetainedDivergenceOperatorUniformChart (hG : G.LieInput)
    (L : ℕ) (cAvg c₆ cS a : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κ γb CT₀ CP CT : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κ ∧ 0 < γb ∧ γb ≤ 1 ∧ 0 ≤ CT₀ ∧ 0 ≤ CP ∧ 0 ≤ CT ∧
    (0 ≤ P.coefficient N) ∧
    (∀ β : ℝ, 0 < β → β < 1 → 0 ≤ P.B_G_holder β ∧ 0 ≤ P.B_G_mixed β 0) ∧
    ∀ (S : SeqDom) (hL : S.L = L) (ΩD : Set (Tor (ellT S.L S.mT)))
      (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)) (α₀ α₁ εp : ℝ),
      let P' : RetainedPropagatorCorollaryParameters S.L := hL.symm ▸ P
      RetainedPairBackgroundSetting G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
      (10 * S.L ^ S.mM < S.L ^ S.mT ∨
        (P'.size.m_sf ≤ S.mM ∧ ∃ u : Site (SequenceAverages.N0 S) → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κ γb CT₀ CP CT

/-- The positive constants used after fixing the Hölder exponent.
All sequence dependence is through the lattice ratio. -/
structure RetainedDivergenceOperatorConstants (S : SeqDom) (N : ℕ)
    (r β B₀ Bβ B'₀ θ CQ γb CP CT : ℝ) where
  E : ℝ := retainedAverageWeightLoss S r
  EL : ℝ := retainedHolderNeighbourConstant S r
  Bg : ℝ := retainedGlobalBoundConstant S r B₀
  Bh : ℝ := retainedGlobalMixedHolderConstant S r B₀ B'₀
  Bph : ℝ := retainedGlobalSourceHolderConstant S r B₀ Bβ
  Theta : ℝ := EL^3 * (1 + Bg) * (1 + 8 * EL * (1 + Bg))
  Cpsi : ℝ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
  CK : ℝ := Theta * (Bg + Bh) * (30 + 80 * (S.L : ℝ)^2 * EL * Cpsi + 2 * 400)
  Cv : ℝ := 10 * Theta + Cpsi * Theta + 3 * 400 * Theta / 2
  Cg : ℝ := 80 * (S.L : ℝ)^2 * EL * (Bg + Bh)
  pair : RetainedPairEstimateConstants S N r CQ θ γb Bg CK CP CT (3 * Cg) := {}
  CSchur : ℝ := retainedPairSchurConstant S N r CQ
  m : ℝ := pair.Bb * E^2
  n : ℝ := 1 + (4 * Bph + 16 * EL * Bg^2) * Real.sqrt N
  qQ : ℝ := retainedAverageEntryConstant (N := N) S r CQ
  Bsol : ℝ := retainedSolutionHolderConstant S.L N r β qQ Bg
  B : ℝ := retainedDivergenceGreenBoundConstant S.L N EL qQ Bg Bh Bsol
  BR : ℝ := (1 + 4 * EL * Bg) * 80 * (S.L : ℝ)^2 * EL
  Bd : ℝ := retainedDivergenceBoundConstant N pair.Bb B CQ E BR

private theorem uniform_divergence_vertex_scale {δ : ℝ}
    (hLog : 32 * Real.log S.L / δ ≤ RM) :
    32 * δ⁻¹ * Real.log S.L ≤ RM := by
  convert hLog using 1
  rw [div_eq_mul_inv]
  ring

private theorem uniform_divergence_holder_loss_ge_one {δ : ℝ} (hδ : 0 ≤ δ) :
    1 ≤ retainedHolderNeighbourConstant S δ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  unfold retainedHolderNeighbourConstant
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (Real.one_le_exp (by positivity))

omit [NeZero N] in
private theorem uniform_divergence_constants_nonneg {r β B₀ Bβ B'₀ θ CQ γb CP CT : ℝ}
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hCQ : 0 ≤ CQ) (hγb : 0 < γb) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT) :
    let C : RetainedDivergenceOperatorConstants S N r β B₀ Bβ B'₀ θ CQ γb CP CT := {}
    0 ≤ C.Bg ∧ 0 ≤ C.Bh ∧ 0 ≤ C.Bph ∧ 0 ≤ C.CK ∧ 0 ≤ C.Cg ∧ 0 ≤ C.pair.C1 ∧
      0 ≤ C.pair.Bb ∧ 0 ≤ C.CSchur ∧ 0 ≤ C.Cv ∧ 0 ≤ C.m ∧ 0 ≤ C.n := by
  intro C
  have hBg : 0 ≤ C.Bg := by dsimp only [C, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hBh : 0 ≤ C.Bh := by
    change 0 ≤ retainedGlobalMixedHolderConstant S r B₀ B'₀
    dsimp only [retainedGlobalMixedHolderConstant, retainedGlobalBoundConstant, Summation.ContSeq.c1]
    positivity
  have hBph : 0 ≤ C.Bph := by
    dsimp only [C, retainedGlobalSourceHolderConstant, retainedHolderNeighbourConstant, Summation.ContSeq.c1]
    positivity
  have hEL : 0 ≤ C.EL := by dsimp only [C, retainedHolderNeighbourConstant]; positivity
  have hΘ : 0 ≤ C.Theta := by change 0 ≤ C.EL^3 * (1 + C.Bg) * (1 + 8 * C.EL * (1 + C.Bg)); positivity
  have hΨ : 0 ≤ C.Cpsi := by
    change 0 ≤ (1 + 4 * C.EL * C.Bg) * (5 + 6 * C.EL * C.Bg * 400 + 6 * C.Bph * 400)
    positivity
  have hCK : 0 ≤ C.CK := by
    change 0 ≤ C.Theta * (C.Bg + C.Bh) * (30 + 80 * (S.L : ℝ)^2 * C.EL * C.Cpsi + 2 * 400)
    positivity
  have hCg : 0 ≤ C.Cg := by change 0 ≤ 80 * (S.L : ℝ)^2 * C.EL * (C.Bg + C.Bh); positivity
  have hInv : 0 ≤ C.pair.BInv := by
    change 0 ≤ 4 * S.toContSeq.c1 (1 / 2) θ * ((2 / γb) * Real.sqrt N)
    unfold Summation.ContSeq.c1
    positivity
  have hBb : 0 ≤ C.pair.Bb := hInv.trans (le_max_left _ _)
  have hE : 0 ≤ C.E := by dsimp only [C, retainedAverageWeightLoss]; positivity
  have hC1 : 0 ≤ C.pair.C1 := by
    change 0 ≤ C.CK + (C.Bg + CP * CT) * (32 * (N : ℝ) * CQ *
      (4 * C.E * (3 * C.Cg) * C.pair.BInv)) * C.E^2
    positivity
  have hCS : 0 ≤ C.CSchur := by
    dsimp only [C, retainedPairSchurConstant, retainedAverageEntryConstant, retainedAverageWeightLoss,
      Summation.ContSeq.c1]
    positivity
  refine ⟨hBg, hBh, hBph, hCK, hCg, hC1, hBb, hCS, ?_, ?_, ?_⟩
  · change 0 ≤ 10 * C.Theta + C.Cpsi * C.Theta + 3 * 400 * C.Theta / 2
    positivity
  · change 0 ≤ C.pair.Bb * C.E^2
    positivity
  · change 0 ≤ 1 + (4 * C.Bph + 16 * C.EL * C.Bg^2) * Real.sqrt N
    positivity

/-- Assemble the actual pair operators using the canonical divergence
estimate and the weighted Green response on the current. -/
private theorem retained_divergence_pair_operators_at_chart (hG : G.LieInput)
    {L : ℕ} (P : RetainedPropagatorCorollaryParameters L) (ΩD : Set Torus) (U : Cfg) (X : Forms)
    (K : Tensors) (ψ : Scalars) (p : Forms)
    {α₀ α₁ a β γ θ CQ κ γb CT₀ CP CT : ℝ}
    (hChart : RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κ γb CT₀ CP CT)
    (hr : 0 < P.rate) (hβ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hγb : 0 < γb) (hγb₁ : γb ≤ 1) (hCQ : 0 ≤ CQ) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT)
    (hB₀ : 0 ≤ P.coefficient N) (hBβ : 0 ≤ P.B_G_holder β) (hB'₀ : 0 ≤ P.B_G_mixed β 0)
    (hγ : 0 ≤ γ) :
    let V := V[ΩD,U,X]
    let J := landauDivergenceCurrent V K ψ p
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D[ΩD]⟩
    let C : RetainedDivergenceOperatorConstants S N P.rate β (P.coefficient N)
      (P.B_G_holder β) (P.B_G_mixed β 0) θ CQ γb CP CT := {}
    C.pair.C1 * γ ≤ 1 / 2 → C.CSchur * (2 * C.pair.C1 * C.Bg * γ) ≤ γb / 8 →
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    (∀ w : Bp S → ℝ, landauWeightOfRate (P.rate / 8) w → ∀ v : Forms,
      piF1 hG (D[ΩD]) v = v → landauFieldNorm V w (F[hG,ΩD,V] (dirichletDeltaPi S hG d v)) ≤
        C.CK * γ * landauFieldNorm V w v) →
    (∀ w : Bp S → ℝ, landauWeightOfRate (P.rate / 8) w →
      RetainedDivergenceSourcesClaims hG ΩD V w β C.EL C.Bg C.Bh C.Bph) →
    RetainedPairOperatorsAt hG ΩD U X J P.rate C.Bg θ C.pair.Bb κ γb CT₀ α₁ γ := by
  intro V J d C hSmall hSchur hWitness hFirst hSrc
  obtain ⟨hBg, hBh, _, hCK, hCg, _, _, _, _, _, _⟩ :=
    uniform_divergence_constants_nonneg (S := S) (N := N) (r := P.rate) (β := β) (θ := θ)
      hB₀ hBβ hB'₀ hCQ hγb hCP hCT
  have hEL := uniform_divergence_holder_loss_ge_one (S := S) hr.le
  have hF := retained_pair_green_field_norm hG hChart.globalGreen
  have hCurrent : landauFieldNorm V (fun _ => 1) (F[hG,ΩD,V] J) ≤ (3 * C.Cg) * γ := by
    have hw : landauWeightOfRate (S := S) (P.rate / 8) (fun _ => 1) :=
      retainedLinearisingWeight_one _ (by positivity)
    have hSrcSize := retained_divergence_operator_current_bound V J β γ K ψ p hWitness
    have h := retained_divergence_operator_uncorrected_bound hG ΩD V _ hw.1 hEL hBg hBh
      (hSrc _ hw) (hF _ hw) K ψ p
    exact h.trans ((mul_le_mul_of_nonneg_left hSrcSize hCg).trans_eq (by ring))
  have hBlock : CT₀ * α₁ + C.CSchur * (2 * C.pair.C1 * C.Bg * γ) ≤ γb / 4 := by
    linarith only [hChart.schurSlack, hSchur]
  have hProp := hChart.propagator β hβ hβ₁
  exact retained_pair_operators_of_current_response hG ΩD U X J hr hBg hθ hκ hγb hγb₁ hCQ
    hCK hCP hCT hγ hChart.sizeNat hChart.separationLayer (mul_nonneg (by norm_num) hCg)
    hChart.theta hSmall hBlock hProp.invertible hProp.analytic hChart.averageAnalytic
    hChart.average hChart.quadraticProbe hChart.reference hFirst hF hCurrent
    (hChart.projectionValue J) (hChart.projectionResponse J)

/-- The five conclusions for one physical chart at the chosen Hölder exponent. -/
theorem retained_divergence_operators_at_uniform_chart (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hSL : S.L = L) (P : RetainedPropagatorCorollaryParameters L)
    (ΩD : Set Torus) (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    {α₀ α₁ a β γ θ CQ κ γb CT₀ CP CT cS q : ℝ}
    (hChart : RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κ γb CT₀ CP CT)
    (hDiv : RetainedLandauDivergenceCanonicalAt hG L a)
    (hr : 0 < P.rate) (hβ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) (hθRate : θ ≤ P.rate / 16)
    (hκ : 1 ≤ κ) (hγb : 0 < γb) (hγb₁ : γb ≤ 1) (hCQ : 3 ≤ CQ) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT)
    (hB₀ : 0 ≤ P.coefficient N) (hBβ : 0 ≤ P.B_G_holder β) (hB'₀ : 0 ≤ P.B_G_mixed β 0)
    (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hU : LatticeKappa.IsGField G U)
    (hRegU : S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD))
    (hX : ∀ μ x, x ∈ nearD S (D[ΩD]) → X μ x ∈ G.lieC)
    (hRegX : RegCovFieldOn S (nearD S (D[ΩD])) U X α₁)
    (hSmallGauge : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    let V := V[ΩD,U,X]
    let J := landauDivergenceCurrent V K ψ p
    let C : RetainedDivergenceOperatorConstants S N P.rate β (P.coefficient N)
      (P.B_G_holder β) (P.B_G_mixed β 0) θ CQ γb CP CT := {}
    C.pair.C1 * γ ≤ 1 / 2 → C.CSchur * (2 * C.pair.C1 * C.Bg * γ) ≤ γb / 8 →
    C.Cv * γ ≤ q → C.m * γ ≤ q → C.n * (C.m * γ) * CP ≤ q → C.Cg * (2 * q) ≤ 1 / 2 →
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    RetainedPairSmallCubeGauges G V cS →
    RetainedDivergenceOperatorsAt hG ΩD U X K ψ p P.rate C.Bg θ C.Bd κ γb CT₀ α₁ β γ CQ := by
  intro V J C hSmall hSchur hCv hm hn hQs hWitness hGauge
  have hCQ₀ : 0 ≤ CQ := by linarith only [hCQ]
  obtain ⟨hBg, hBh, hBph, _, _, _, hBb, _, _, _, _⟩ :=
    uniform_divergence_constants_nonneg (S := S) (N := N) (r := P.rate) (β := β) (θ := θ)
      hB₀ hBβ hB'₀ hCQ₀ hγb hCP hCT
  have hRM₄ : 4 * (S.L : ℝ)^2 ≤ RM :=
    (show 4 * (S.L : ℝ)^2 ≤ 8 * (S.L : ℝ)^2 by nlinarith only [sq_nonneg (S.L : ℝ)]).trans hChart.size
  have hRM₂ : (S.L : ℝ)^2 ≤ RM :=
    (show (S.L : ℝ)^2 ≤ 4 * (S.L : ℝ)^2 by nlinarith only [sq_nonneg (S.L : ℝ)]).trans hRM₄
  have hLReal : (L : ℝ) = (S.L : ℝ) := by exact_mod_cast hSL.symm
  have hRMlandau : max (S.toContSeq.r1 (1 / 2) (P.rate / 2))
      (max (32 * P.rate⁻¹ * Real.log L) ((L : ℝ)^2)) ≤ RM := by
    rw [hLReal]
    exact max_le hChart.separation (max_le (uniform_divergence_vertex_scale hChart.logRadius) hRM₂)
  have hα : 32 * (L : ℝ) * α₁ ≤ 1 := by rw [← hSL]; exact hChart.smallPerturbation
  have hAnti (i j : Fin 4) (x : Fine) : K j i x = -K i j x := hWitness.2.1 j i x
  obtain ⟨hK, hψ, hp⟩ := retained_divergence_operator_current_components V J β γ K ψ p hWitness
  have hProp := hChart.propagator β hβ hβ₁
  have hVertex := hDiv hβ hβ₁ hr hB₀ hBβ hB'₀ S hSL hChart.radius hChart.exponent hRMlandau
    ΩD hChart.wideFine U α₀ hα₀ hU hRegU X hX α₁ hα₁ hα hRegX hChart.small hProp hChart.plaquettes
    K ψ p γ hγ hAnti hWitness.1 hWitness.2.2.1 hWitness.2.2.2.1 hK hψ hp
  have hSources := retained_divergence_sources_of_moved_chart hG ΩD U X hU hChart.wideFine hChart.radius
    hChart.exponent hChart.smallPerturbation hChart.regularPerturbation hr hβ hβ₁ hB₀ hBβ hB'₀
    hChart.logRadius hChart.separation hChart.size hChart.complex hChart.plaquettes hProp.bounds
  rw [hLReal] at hVertex
  have hPair := retained_divergence_pair_operators_at_chart hG P ΩD U X K ψ p hChart hr hβ hβ₁ hθ hκ
    hγb hγb₁ hCQ₀ hCP hCT hB₀ hBβ hB'₀ hγ hSmall hSchur hWitness
    hVertex.1 (fun w hw => (hSources w hw).1)
  obtain ⟨hSol, hSchauder⟩ := retained_divergence_solution_of_chart hG hGc hconn ΩD U V
    hr hβ hβ₁ hB₀ hCQ hChart.wide (max_le hRM₄ (max_le hChart.separation hChart.logRadius))
    hChart.torus hProp.bounds hChart.complex hSmallGauge hGauge hChart.transports hChart.average
  have hRate : θ / 2 ≤ P.rate / 8 := by linarith only [hθRate, hr]
  exact retained_divergence_operators_of_physical_bounds hG ΩD hChart.wide U X K ψ p
    hθ.le hRate hBg hBh hBph hγ hCQ₀ hBb hSol hq hq₁ hRM₄
    (uniform_divergence_holder_loss_ge_one hr.le) hCv hm hn hQs hPair hWitness hChart.complex
    hChart.globalGreen hChart.average hChart.scalarAverage hChart.vectorAverage
    (fun w hw => (hSources w hw).1) (fun w hw => (hSources w hw).2) (hChart.projectionValue J)
    hVertex.2.2 hSchauder

omit [NeZero N] in
private theorem uniform_divergence_constants_eq {T : SeqDom} (hL : S.L = T.L)
    (r β B₀ Bβ B'₀ θ CQ γb CP CT : ℝ) :
    let A : RetainedDivergenceOperatorConstants S N r β B₀ Bβ B'₀ θ CQ γb CP CT := {}
    let B : RetainedDivergenceOperatorConstants T N r β B₀ Bβ B'₀ θ CQ γb CP CT := {}
    A.pair.C1 = B.pair.C1 ∧ A.CSchur = B.CSchur ∧ A.Bg = B.Bg ∧
    A.Cv = B.Cv ∧ A.m = B.m ∧ A.n = B.n ∧ A.Cg = B.Cg ∧ A.Bd = B.Bd := by
  intro A B
  have hc (α t : ℝ) : S.toContSeq.c1 α t = T.toContSeq.c1 α t := by
    simp only [Summation.ContSeq.c1, show S.toContSeq.L = S.L from rfl,
      show T.toContSeq.L = T.L from rfl, hL]
  have hE : A.E = B.E := by
    change retainedAverageWeightLoss S r = retainedAverageWeightLoss T r
    simp only [retainedAverageWeightLoss, hL]
  have hEL : A.EL = B.EL := by
    change retainedHolderNeighbourConstant S r = retainedHolderNeighbourConstant T r
    simp only [retainedHolderNeighbourConstant, hL]
  have hBg : A.Bg = B.Bg := by
    change retainedGlobalBoundConstant S r B₀ = retainedGlobalBoundConstant T r B₀
    simp only [retainedGlobalBoundConstant, hL, hc]
  have hBh : A.Bh = B.Bh := by
    change retainedGlobalMixedHolderConstant S r B₀ B'₀ = retainedGlobalMixedHolderConstant T r B₀ B'₀
    simp only [retainedGlobalMixedHolderConstant, retainedGlobalBoundConstant, hL, hc]
  have hBph : A.Bph = B.Bph := by
    change retainedGlobalSourceHolderConstant S r B₀ Bβ = retainedGlobalSourceHolderConstant T r B₀ Bβ
    simp only [retainedGlobalSourceHolderConstant, retainedGlobalBoundConstant, retainedHolderNeighbourConstant, hL, hc]
  have hTheta : A.Theta = B.Theta := by
    change A.EL^3 * (1 + A.Bg) * (1 + 8 * A.EL * (1 + A.Bg)) = _
    rw [hEL, hBg]
  have hCpsi : A.Cpsi = B.Cpsi := by
    change (1 + 4 * A.EL * A.Bg) * (5 + 6 * A.EL * A.Bg * 400 + 6 * A.Bph * 400) = _
    rw [hEL, hBg, hBph]
  have hCK : A.CK = B.CK := by
    change A.Theta * (A.Bg + A.Bh) * (30 + 80 * (S.L : ℝ)^2 * A.EL * A.Cpsi + 2 * 400) = _
    rw [hTheta, hBg, hBh, hL, hEL, hCpsi]
  have hCv : A.Cv = B.Cv := by
    change 10 * A.Theta + A.Cpsi * A.Theta + 3 * 400 * A.Theta / 2 = _
    rw [hTheta, hCpsi]
  have hCg : A.Cg = B.Cg := by
    change 80 * (S.L : ℝ)^2 * A.EL * (A.Bg + A.Bh) = _
    rw [hL, hEL, hBg, hBh]
  have hInv : A.pair.BInv = B.pair.BInv := by
    change 4 * S.toContSeq.c1 (1 / 2) θ * ((2 / γb) * Real.sqrt N) = _
    rw [hc]
  have hCH : A.pair.CH = B.pair.CH := by
    change 32 * (N : ℝ) * CQ * A.E * A.pair.BInv * A.Bg = _
    rw [hE, hInv, hBg]
  have hCm : A.pair.Cm = B.pair.Cm := by
    change 4 * A.E * (3 * A.Cg) * A.pair.BInv = _
    rw [hInv, hE, hCg]
  have hCD : A.pair.CD = B.pair.CD := by
    change 32 * (N : ℝ) * CQ * A.pair.Cm = _
    rw [hCm]
  have hC1 : A.pair.C1 = B.pair.C1 := by
    change A.CK + (A.Bg + CP * CT) * A.pair.CD * A.E^2 = _
    rw [hCD, hE, hCK, hBg]
  have hBb : A.pair.Bb = B.pair.Bb := by
    change max A.pair.BInv (max A.pair.CH (max (2 * A.pair.Cm)
      (max A.pair.CD (2 * A.pair.C1 * A.Bg)))) = _
    rw [hInv, hCH, hCm, hCD, hC1, hBg]
  have hCSchur : A.CSchur = B.CSchur := by
    change retainedPairSchurConstant S N r CQ = retainedPairSchurConstant T N r CQ
    simp only [retainedPairSchurConstant, retainedAverageEntryConstant, retainedAverageWeightLoss, hL, hc]
  have hm : A.m = B.m := by change A.pair.Bb * A.E^2 = _; rw [hBb, hE]
  have hn : A.n = B.n := by
    change 1 + (4 * A.Bph + 16 * A.EL * A.Bg^2) * Real.sqrt N = _
    rw [hBph, hEL, hBg]
  have hqQ : A.qQ = B.qQ := by
    change 32 * (N : ℝ) * CQ * A.E^2 = 32 * (N : ℝ) * CQ * B.E^2
    rw [hE]
  have hBsol : A.Bsol = B.Bsol := by
    change retainedSolutionHolderConstant S.L N r β A.qQ A.Bg = _
    rw [hL, hqQ, hBg]
  have hB : A.B = B.B := by
    change retainedDivergenceGreenBoundConstant S.L N A.EL A.qQ A.Bg A.Bh A.Bsol = _
    rw [hL, hEL, hqQ, hBg, hBh, hBsol]
  have hBR : A.BR = B.BR := by
    change (1 + 4 * A.EL * A.Bg) * 80 * (S.L : ℝ)^2 * A.EL = _
    rw [hEL, hBg, hL]
  have hBd : A.Bd = B.Bd := by
    change retainedDivergenceBoundConstant N A.pair.Bb A.B CQ A.E A.BR = _
    rw [hBb, hB, hE, hBR]
  exact ⟨hC1, hCSchur, hBg, hCv, hm, hn, hCg, hBd⟩

omit [NeZero N] in
theorem uniform_divergence_rate_cast {L L' : ℕ} (h : L = L')
    (P : RetainedPropagatorCorollaryParameters L') :
    let P' : RetainedPropagatorCorollaryParameters L := h.symm ▸ P
    P'.rate = P.rate ∧ P'.coefficient N = P.coefficient N := by
  subst L
  exact ⟨rfl, rfl⟩

/-- Common numerical choices with the background chart available at each entry. -/
def RetainedDivergenceOperatorsWithChart {G : GaugeGroup N} (hG : G.LieInput)
    (L : ℕ) (cAvg c₆ cS a : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κ γb CT CP CR : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κ ∧ 0 < γb ∧ 0 ≤ CT ∧ 0 ≤ P.coefficient N ∧
    ∀ β : ℝ, 0 < β → β < 1 →
    ∃ cDiv Bd : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 1 ≤ Bd ∧
    ∀ (T : SeqDom) (hL : T.L = L),
    ∀ (ΩD : Set (Tor (ellT T.L T.mT))) (U : Config N (SequenceAverages.N0 T))
      (X : Form1 N (SequenceAverages.N0 T)) (K : Form2 N (SequenceAverages.N0 T))
      (ψ : Form0 N (SequenceAverages.N0 T)) (p : Form1 N (SequenceAverages.N0 T))
      (α₀ α₁ εp γ : ℝ),
      let P' : RetainedPropagatorCorollaryParameters T.L := hL.symm ▸ P
      let V := AverageHolo.moveC U (truncD T (T.ef ⁻¹' ΩD) X)
      0 ≤ γ → γ ≤ cDiv →
      RetainedPairBackgroundSetting (S := T) G ΩD U X P' cPair cAvg c₆ cS θ ϱ α₀ α₁ εp →
      (10 * T.L ^ T.mM < T.L ^ T.mT ∨
        (P'.size.m_sf ≤ T.mM ∧ ∃ u : Site (SequenceAverages.N0 T) → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedPairDivergenceWitness (S := T) G V (landauDivergenceCurrent (S := T) V K ψ p)
        β γ K ψ p →
      RetainedDivergenceOperatorChartAt hG P ΩD U X α₀ α₁ a θ CQ κ γb CT CP CR ∧
      RetainedDivergenceOperatorsAt (S := T) hG ΩD U X K ψ p P'.rate
        (retainedGlobalBoundConstant T P'.rate (P'.coefficient N)) θ Bd κ γb CT α₁ β γ CQ

/-- The uniform divergence operators and their current-independent physical chart. -/
theorem retained_divergence_operators_with_chart (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (T : SeqDom) {cAvg c₆ cS a : ℝ}
    (hSmallGauge : cS ≤ retainedVectorSchauderGaugeCutoff N)
    (hChart : RetainedDivergenceOperatorUniformChart hG T.L cAvg c₆ cS a)
    (hDiv : RetainedLandauDivergenceCanonicalAt hG T.L a) :
    RetainedDivergenceOperatorsWithChart hG T.L cAvg c₆ cS a := by
  obtain ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT₀, CP, CT, hcPair, hθ, hr, hθr, hCQ,
    hκ, hγb, hγb₁, hCT₀, hCP, hCT, hB₀, hBCoeff, hSetup⟩ := hChart
  refine ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT₀, CP, CT, hcPair, hθ, hr, hθr, hCQ, hκ, hγb, hCT₀, hB₀, ?_⟩
  intro β hβ hβ₁
  obtain ⟨hBβ, hB'₀⟩ := hBCoeff β hβ hβ₁
  have hCQ₀ : 0 ≤ CQ := by linarith only [hCQ]
  let C : RetainedDivergenceOperatorConstants T N P.rate β (P.coefficient N)
    (P.B_G_holder β) (P.B_G_mixed β 0) θ CQ γb CP CT := {}
  obtain ⟨hBg, _, _, _, hCg, hC1, _, hCSchur, hCv, hm, hn⟩ :=
    uniform_divergence_constants_nonneg (S := T) (N := N) (r := P.rate) (β := β) (θ := θ)
      hB₀ hBβ hB'₀ hCQ₀ hγb hCP hCT
  obtain ⟨cDiv, q, hcDiv, hcPair', hq, hq₁, hSmall, hTiny⟩ :=
    retained_divergence_select_current_cutoff hcPair hγb hCg hC1 hCSchur hBg hCv hm hn hCP
  have hBd : 1 ≤ C.Bd := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨cDiv, C.Bd, hcDiv, hcPair', hBd, ?_⟩
  intro S hSL ΩD U X K ψ p α₀ α₁ εp γ P' V hγ hγc hBackground hWalk hWitness
  let C' : RetainedDivergenceOperatorConstants S N P.rate β (P.coefficient N)
    (P.B_G_holder β) (P.B_G_mixed β 0) θ CQ γb CP CT := {}
  obtain ⟨hC1', hCS', hBg', hCv', hm', hn', hCg', hBd'⟩ :=
    uniform_divergence_constants_eq (N := N) hSL P.rate β (P.coefficient N)
      (P.B_G_holder β) (P.B_G_mixed β 0) θ CQ γb CP CT
  obtain ⟨hFirst, hSchur, hVertex, hQuad, hQuadπ⟩ := hTiny γ hγ hγc
  have hFirst' : C'.pair.C1 * γ ≤ 1 / 2 := by rw [hC1']; exact hFirst
  have hSchur' : C'.CSchur * (2 * C'.pair.C1 * C'.Bg * γ) ≤ γb / 8 := by
    rw [hCS', hC1', hBg']; exact hSchur
  have hVertex' : C'.Cv * γ ≤ q := by rw [hCv']; exact hVertex
  have hQuad' : C'.m * γ ≤ q := by rw [hm']; exact hQuad
  have hQuadπ' : C'.n * (C'.m * γ) * CP ≤ q := by rw [hn', hm']; exact hQuadπ
  have hSmall' : C'.Cg * (2 * q) ≤ 1 / 2 := by rw [hCg']; exact hSmall
  have hData := hSetup S hSL ΩD U X α₀ α₁ εp hBackground hWalk
  obtain ⟨_, hU, hRegU, hα₀, _, _, hα₁, hX, hRegX, _, _, _, _, _, _, hGauge⟩ := hBackground
  have hResult := retained_divergence_operators_at_uniform_chart hG hGc hconn hSL P ΩD U X K ψ p
    hData hDiv hr hβ hβ₁ hθ hθr hκ hγb hγb₁ hCQ hCP hCT hB₀ hBβ hB'₀ hγ hq hq₁
    hα₀ hα₁ hU hRegU hX hRegX hSmallGauge
    hFirst' hSchur' hVertex' hQuad' hQuadπ' hSmall' hWitness hGauge
  obtain ⟨hRate', hCoefficient'⟩ := uniform_divergence_rate_cast (N := N) hSL P
  refine ⟨hData,?_⟩
  change RetainedDivergenceOperatorsAt hG ΩD U X K ψ p P'.rate
    (retainedGlobalBoundConstant S P'.rate (P'.coefficient N)) θ C.Bd κ γb CT₀ α₁ β γ CQ
  rw [hRate', hCoefficient']
  exact hBd' ▸ hResult


/-- The divergence-operator statement with its original public type. -/
theorem retained_divergence_operators_of_uniform_chart (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (T : SeqDom) {cAvg c₆ cS a : ℝ}
    (hSmallGauge : cS ≤ retainedVectorSchauderGaugeCutoff N)
    (hChart : RetainedDivergenceOperatorUniformChart hG T.L cAvg c₆ cS a)
    (hDiv : RetainedLandauDivergenceCanonicalAt hG T.L a) :
    RetainedDivergenceOperatorsTheorem hG T.L cAvg c₆ cS := by
  obtain ⟨P,cPair,θ,ϱ,CQ,κ,γb,CT,_,_,hcPair,hθ,hr,hθr,hCQ,hκ,hγb,hCT,_,h⟩ :=
    retained_divergence_operators_with_chart hG hGc hconn T hSmallGauge hChart hDiv
  refine ⟨P,cPair,θ,ϱ,CQ,κ,γb,CT,hcPair,hθ,hr,hθr,hCQ,hκ,hγb,hCT,?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv,Bd,hcDiv,hcPair',hBd,hOps⟩ := h β hβ hβ₁
  refine ⟨cDiv,Bd,hcDiv,hcPair',zero_lt_one.trans_le hBd,?_⟩
  intro S hSL ΩD U X K ψ p α₀ α₁ εp γ P' V hγ hγc hBackground hWalk hWitness
  exact (hOps S hSL ΩD U X K ψ p α₀ α₁ εp γ hγ hγc hBackground hWalk hWitness).2

end

end CoreLean.WalkLocal
