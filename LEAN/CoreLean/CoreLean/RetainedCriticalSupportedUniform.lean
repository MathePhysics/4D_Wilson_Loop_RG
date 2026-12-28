module

public import CoreLean.RetainedSupportedPlaquetteFields
public import CoreLean.RetainedCriticalSupportedReferenceWithResidual
public import CoreLean.RetainedCriticalSupportedReferenceAt
public import CoreLean.RetainedCriticalSupportedRadii
public import CoreLean.RetainedCriticalSupportedZeroUniform

@[expose] public section

/-! Uniform nonlinear critical reconstruction on the selected physical grid. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  WalkLocal WalkBridge RetainedGauge PairConcrete BlockFormDirichlet SFBounds
  SmallFieldBlocks LayerBump Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "n[" T "," V "," A "]" => landauFieldNorm (S := T) V (fun _ => 1) A
local notation "v[" T "," A "]" => landauValueNorm (S := T) (fun _ => 1) (-1) A

/-- The common-grid reference retains the actual critical maps together
with the operator and current bounds used by the supported background. -/
structure RetainedCriticalSupportedBackgroundAt (hG : G.LieInput) {L : ℕ}
    (P : RetainedPropagatorCorollaryParameters L) (Ω : Set (Torus[S])) (U : Cfg[S])
    (α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t : ℝ) : Prop where
  group : LatticeKappa.IsGField G U
  rows : LayerConstraintRowPlaquettes S U α
  nearby : RetainedCriticalNearbyChartAt S G U t
  geometry : 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) ∧
    S.toContSeq.r1 (1/2) (θ/2) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ)
  green : RetainedGlobalGreenClaims hG Ω U P.rate (retainedGlobalBoundConstant S P.rate (P.coefficient N))
  nested : RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U)
  operators : ∃ κRef γb CT₀ CQ : ℝ,
    let p := truncD S (S.ef ⁻¹' Ω) (current (aC S) hG U)
    RetainedDivergenceOperatorsAt hG Ω U 0 0 0 p P.rate
      (retainedGlobalBoundConstant S P.rate (P.coefficient N)) θ Bd κRef γb CT₀ 0 β ((S.L : ℝ)^3*α) CQ
  reconstructions : ∃ (D : Forms[S] → retainedLayerBonds S Ω → Mat)
      (F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
    RetainedSupportedBackgroundFixedChart hG Ω U Bd (θ/2) c₄ κ κ' a₄ D F₀ ∧
      RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α' a₅ B₅ ∧
      RetainedSupportedFirstSolutionAnalyticAt hG Ω U D F₁ Bd a₄

/-- **The facts of `thm:critical` at one chart `d` on the domain `Ω`** (`def:critical-solutions` with the Dirichlet
conditions of `thm:support`): the real critical reconstructions, the algebra of the operators at the background, the
functional and `𝖵_π`, and the analyticity of the two solutions and of the first fixed point. -/
structure RetainedCriticalSupportedFacts {hG : G.LieInput} {U : Cfg[S]} {Ω : Set (Torus[S])} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ Ω) (a₅ B₅ : ℝ) : Prop where
  lift : d.B = B_H
  conf : RetainedPlaquetteCriticalSupportedConclusion hG Ω U d.D d.F₀ d.F₁ α₀ a₅ B₅
  algebra : RetainedCriticalSupportedOperatorAlgebra hG Ω U
  func : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U)
    (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D
  pot : RetainedPotentialProperties hG (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)
    (fun A : lieForms (n := SequenceAverages.N0 S) hG =>
      retainedPotentialPi hG Ω U (current (aC S) hG U) d.D A.val)
  sol : ∀ b : retainedLayerBonds S Ω → Mat, (∀ c, b c ∈ G.lieC) →
    d.B*retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ →
      AnalyticAt ℂ (retainedCriticalSolution d) b ∧ AnalyticAt ℂ (retainedCriticalSolutionOne d) b
  one : ∀ A : lieForms (n := SequenceAverages.N0 S) hG, n[S,U,A.val] ≤ a₄ → AnalyticAt ℂ d.F₁ A ∧
    ∀ᶠ B in 𝓝 A, retainedDivergenceFixedMapOne hG Ω U (current (aC S) hG U) d.D B
      (retainedLieProjection hG (d.F₁ B)) = d.F₁ B
  averageReal : ∀ A : Forms[S], (∀ i x, A i x ∈ G.lie) →
    ∀ c, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c ∈ G.lie
  average : ∀ A : Forms[S], piF1 hG (S.ef ⁻¹' Ω) A = A →
    ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val ∈ G.lieC

theorem RetainedCriticalSupportedBackgroundAt.reconstruct (hG : G.LieInput) {L : ℕ}
    {P : RetainedPropagatorCorollaryParameters L} {Ω : Set (Torus[S])} {U : Cfg[S]}
    {α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t : ℝ}
    (h : RetainedCriticalSupportedBackgroundAt hG P Ω U α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t) :
    ∃ (D : Forms[S] → retainedLayerBonds S Ω → Mat)
        (F₀ F₁ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]),
      RetainedSupportedBackgroundFixedChart hG Ω U Bd (θ/2) c₄ κ κ' a₄ D F₀ ∧
      RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α' a₅ B₅ := by
  obtain ⟨D,F₀,F₁,hFixed,hReal,_⟩ := h.reconstructions
  exact ⟨D,F₀,F₁,hFixed,hReal⟩

private theorem supported_background_nested_data (hG : G.LieInput) {L : ℕ}
    (P : RetainedPropagatorCorollaryParameters L) (Ω : Set (Torus[S])) (U : Cfg[S])
    (hGreen : RetainedCriticalSupportedGreenData hG Ω U)
    {α₀ a θ CQ κRef γb CT₀ CP CT : ℝ}
    (hChart : RetainedDivergenceOperatorChartAt hG P Ω U 0 α₀ 0 a θ CQ κRef γb CT₀ CP CT) :
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) := by
  have hV := retained_critical_supported_moved_zero Ω U
  refine ⟨hGreen.units,hGreen.piFine,hGreen.secondFine,hGreen.zeroLayer,hGreen.piLayer,hGreen.secondLayer,?_,?_⟩
  · intro f hf
    have h := hChart.scalarAverage f hf
    change piB S hG (S.ef ⁻¹' Ω)
        (Qpseq S (fun _ => True) (fun V : Matˣ => LogM (V : Mat))
          (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) 0)) f) =
      Qpseq S (fun _ => True) (fun V : Matˣ => LogM (V : Mat)) (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) 0)) f at h
    rwa [hV] at h
  · intro A hA c
    have h := hChart.vectorAverage A hA c
    change Qseq S (fun _ => True) (fun V : Matˣ => LogM (V : Mat))
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) 0)) A c.val ∈ G.lieC at h
    rwa [hV] at h

omit [NeZero N] in
private theorem supported_uniform_plaquettes (T : SeqDom) (hG : G.LieInput)
    (W Z : Set (Fine[T])) (hSub : W ⊆ Z) (U : Cfg[T]) (α : ℝ)
    (hBase : RetainedBaseFieldBounds (S := T) hG Z U α) :
    ∀ j ≤ T.k, BlockHolonomies.PlaqBoundHS (retainedBaseGaugeExtension (S := T) Z U)
      (W ∩ T.toDomSeq.Ω j) (α*(a0 T/sp T.L T.k j)^2) := by
  intro j hj μ ν x hx
  have hz : LatticePaths.PlaqIn Z μ ν x := ⟨hSub hx.1.1,hSub hx.2.1.1,hSub hx.2.2.1.1,hSub hx.2.2.2.1⟩
  rw [retained_plaquette_extension_agree T Z U hz]
  exact (hBase j hj).1 μ ν x ⟨⟨hz.1,hx.1.2⟩,⟨hz.2.1,hx.2.1.2⟩,⟨hz.2.2.1,hx.2.2.1.2⟩,⟨hz.2.2.2,hx.2.2.2.2⟩⟩
/-- The physical support and torus use the same chart, nonlinear radii,
and actual fixed-point operators on the selected grid. -/
private theorem retained_critical_supported_common_grid (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    {β : ℝ} (hb : 0 < β) (hb₁ : β < 1) :

    ∃ (P : RetainedPropagatorCorollaryParameters R.L) (m₁ R₁ : ℕ)
      (ρ c cBox BBox a₄ B_H C₆ a₅ B₅ rReal θ c₄ κ κ' t : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21*R.L ≤ R₁ ∧ P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧
    0 < c ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < rReal ∧
    RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
    0 < P.rate ∧ 0 < θ ∧ θ ≤ P.rate/16 ∧ 1 ≤ B_H ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < t ∧
    (∀ (S : SeqDom), S.L = R.L → S.mM = m₁ →
      ρ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10*S.L^m₁ < S.L^S.mT →
      ∀ (Ω : Set (Torus[S])), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
        (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
      ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
      ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
        (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
        RetainedBaseFieldBounds (S := S) hG Z U α →
      let V := retainedBaseGaugeExtension (S := S) Z U
      let α' := retainedPlaquetteCoefficient R.L R₁ BBox*α
      ((((R.L : ℝ)^m₁+1)*α' ≤ a₅ →
        RetainedPlaquetteCriticalSupportedAt hG Ω V α' a₄ B_H C₆ a₅ B₅ ∧
        (Ω = Set.univ → RetainedCriticalConfigurationsAt hG V α' a₄ B_H C₆ a₅ B₅) ∧
        RetainedCriticalSupportedBackgroundAt hG P Ω V α α' β θ B_H c₄ κ κ' a₄ a₅ B₅ t ∧
        (∃ d : RetainedCriticalSolutionData hG V α' a₄ B_H C₆ Ω, RetainedCriticalSupportedFacts d a₅ B₅) ∧
        S.toDomSeq.RegWide G S.mM V α' (dirichletRegularSites S Ω) true)) ∧
      (SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) V) →
        RetainedSupportedZeroSliceAt hG Ω V a₄ rReal)) := by
  obtain ⟨P,m₁,R₁,ρBase,cBase,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,c_ap,C_ap,
    hmMin,hm₁,hR₁,hPM,hPR,hcBase,hcBox,hBBox,hRate,hθ,hθRate,hCQ,hκRef,hγb,hCT₀,hBd,hc₄,
    hκ,hκ',ha₃',ha₃'r,ha₄,ha₄r,hC₄,hC₆,hc_ap,hC_ap,hBox,hRef⟩ :=
    retained_critical_supported_reference_with_residual R hG hGc hconn mMin hb hb₁
  let L := R.L
  let h := hS R
  have hh : 1 ≤ h := by have := R.three_le_L; dsimp only [h,hS]; omega
  obtain ⟨aGood,haGood,hGood⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L R.three_le_L
  obtain ⟨aReal,haReal,hReal⟩ := retained_landau_moved_real_geometry G hGc hG L R.three_le_L
  obtain ⟨eC,tC,ε,heC,htC,hε,htCε,hChart⟩ := retained_critical_supported_charts G hG hGc hconn L R.three_le_L
  obtain ⟨eN,tN,heN,htN,htLog,hNear⟩ := retained_critical_supported_nearby_chart G hG hGc L R.three_le_L
  obtain ⟨cStat,hcStat,hStat⟩ := retained_critical_supported_chart_stationarity G hG hGc hconn L R.three_le_L
  obtain ⟨cCrit,hcCrit,hCrit⟩ := retained_critical_supported_of_principal_ambient_minimum hG hGc hconn L R.three_le_L
  let Bg := retainedGlobalBoundConstant R P.rate (P.coefficient N)
  obtain ⟨ηN,B₅,hηN,hB₅,hNorm⟩ := retained_critical_supported_linear_norm_estimates hG hGc hconn
    L R.three_le_L (B := Bg) (zero_le_one.trans hC₆)
  have hLp : 0 < (L : ℝ) := by exact_mod_cast R.Lpos
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.one_le_of_lt R.Lpos)
  obtain ⟨ηP,hηP,hBudget⟩ := retained_critical_supported_move_budget L N R.Lpos (NeZero.pos N)
    (lt_min hcStat hcCrit) (C := 1) le_rfl
  let η := min ηN (min ηP (ε/2))
  let t := min tC tN
  let βN := min c_ap ((2 : ℝ)⁻¹^14/(L : ℝ))
  let r := retainedLinearisingRadius L c₄ κ κ' Bd
  let C₅ := (1+κ')*(1+Bd)*(2*κ+18*κ'+72*L/c₄)
  let q := 2*retainedAverageWeightLoss R P.rate
  have hη : 0 < η := lt_min hηN (lt_min hηP (half_pos hε))
  have ht : 0 < t := lt_min htC htN
  have htε : t ≤ ε := (min_le_left _ _).trans htCε
  have hβN : 0 < βN := lt_min hc_ap (by positivity)
  have hr : 0 < r := ha₃'.trans_le ha₃'r
  have hr₄ : 2*a₄ < r := by linarith only [ha₄,ha₄r,ha₃'r]
  have hq : 0 ≤ q := by dsimp only [q,retainedAverageWeightLoss]; positivity
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  obtain ⟨a,ρ,a₅,hRad⟩ := critical_radii_choose (B := 2*Bd) (C := C₆) (K := (L : ℝ)^3)
    (q := q) (C₅ := C₅) (r := r) (t := t) (a₄ := a₄) (β := min (a₄/4) βN) (η := η)
    (by linarith only [hBd]) hC₆ (one_le_pow₀ hLone) hq hC₅ hr ht ha₄
    (lt_min (div_pos ha₄ (by norm_num)) hβN) hη
  let Creg := (1+(R₁ : ℝ)/5)*BBox*(L : ℝ)^3
  let Wcoef := (L : ℝ)^m₁*Creg
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  let c := min cBase (min (min eC eN/(L : ℝ)^2)
    (min (min aGood aReal/(1+Wcoef)) (min η (a₄/(C₆*Cpf)))))
  have hCreg : 0 ≤ Creg := by dsimp only [Creg]; positivity
  have hWcoef : 0 ≤ Wcoef := by dsimp only [Wcoef]; positivity
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have hc : 0 < c := by
    dsimp only [c]
    exact lt_min hcBase (lt_min (div_pos (lt_min heC heN) (pow_pos hLp 2))
      (lt_min (div_pos (lt_min haGood haReal) (by positivity))
        (lt_min hη (div_pos ha₄ (mul_pos (zero_lt_one.trans_le hC₆) (zero_lt_one.trans_le hCpf))))))
  refine ⟨P,m₁,R₁,ρBase,c,cBox,BBox,a₄,Bd,C₆,a₅,B₅,t/2,θ,c₄,κ,κ',t,hmMin,hm₁,hR₁,hPM,hPR,hc,hcBox,hBBox,
    ha₄,zero_lt_one.trans_le hBd,hC₆,hRad.a5_pos,hB₅,half_pos ht,hBox,hRate,hθ,hθRate,hBd,hc₄,hκ,hκ',ht,?_⟩
  intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α'
  have hm : m₁ ≤ S.mM := hMS.symm.le
  let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
  have hTL : T.L = L := hSL
  have hTS : T = S := retainedBaseReblock_same S hMS.symm hm (retained_base_cells hm)
  let p := truncD T (T.ef ⁻¹' Ω) (current (aC T) hG V)
  let α₀ := (1+(R₁ : ℝ)/5)*BBox*(S.L : ℝ)^3*α
  let γ := (T.L : ℝ)^3*α
  obtain ⟨hR,hReg,hGridT,hp,hpLie,hγ,hCorr,hF,hPacket⟩ :=
    hRef S hSL hm hSep hTor hLarge Ω hWide hGrid Z hZ U α hα
      (hαc.trans (min_le_left _ _)) hU hB
  obtain ⟨aChart,CP,CT,r₃,C₂,C₃,C_Q,C_Q',hC₂,hC₃,hκeq,hκ'eq,hDChart,hOps,hRem⟩ := hPacket
  have hC : SupportCollar T (T.ef ⁻¹' Ω) := hCollar
  have hZ' : RetainedBaseNeighbourhood T m₁ R₁ Ω Z := hZ
  have hBase : RetainedBaseFieldBounds (S := T) hG Z U α := hB
  have hV : LatticeKappa.IsGField G V := retained_plaquette_extension_gauge T Z U hU
  have hV₀ := retained_critical_supported_moved_zero (S := T) Ω V
  have hα₀ : 0 ≤ α₀ := by dsimp only [α₀]; positivity
  have hα₀eq : α₀ = Creg*α := by dsimp only [α₀,Creg]; rw [hSL]
  have hReg₁ : T.toDomSeq.RegWide G T.mM V α₀ (dirichletRegularSites T Ω) := by
    intro j hj x z hx hz
    obtain ⟨v,A,hv,hA,hD,_⟩ := hReg j hj x z hx hz
    exact ⟨v,A,hv,hA,hD,fun h => by cases h⟩
  have hTsize : 2 ≤ T.mM := hm₁
  have hn := hn_of_mM T hTsize
  have hRM : 4*T.L ≤ T.R*T.L^T.mM := hDChart.sizeNat
  have hWF := hDChart.wideFine
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM :=
    (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 4)).trans hRM
  have hZeroReg : RegCovFieldOn T (nearD T (T.ef ⁻¹' Ω)) V (0 : Forms[T]) 0 := by
    constructor <;> intros <;> simp [Ad]
  have hWideCut : (T.L : ℝ)^T.mM*α₀ ≤ min aGood aReal := by
    have hcut : α ≤ min aGood aReal/(1+Wcoef) :=
      (hαc.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh := (le_div_iff₀ (show 0 < 1+Wcoef by positivity)).1 hcut
    rw [hα₀eq,hTL,show T.mM = m₁ from rfl,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : Wcoef ≤ 1+Wcoef) hα).trans
      (by rwa [mul_comm] at hh)
  have hSmallG := hWideCut.trans (min_le_left _ _)
  have hSmallR := hWideCut.trans (min_le_right _ _)
  have hGoodAt := (hGood T hTL hDChart.radius hn hWF V α₀ hα₀ hV hReg₁
    0 0 le_rfl hZeroReg (by simpa only [add_zero] using hSmallG)).1
  have hRealAt := hReal T hTL hDChart.radius hn hWF V α₀ hα₀ hV hReg₁
    0 0 le_rfl hZeroReg (by simpa only [add_zero] using hSmallR)
  have hVM : LatticeKappa.IsGField G (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) 0)) := hV₀.symm ▸ hV
  have hRealV := hRealAt hVM
  simp only [hV₀] at hGoodAt hRealV
  obtain ⟨hWreal,hQR,hC₂At⟩ := hRealV
  have h₂ (b : LBond T) := (hC₂At b (hGoodAt b)).1
  have hh₂ (A A' : Forms[T]) (hA : ∀ i x, A i x ∈ G.lie) (hA' : ∀ i x, A' i x ∈ G.lie) (b : LBond T) :=
    (hC₂At b (hGoodAt b)).2 A A' hA hA'
  have hProp := (hDChart.propagator β hb hb₁).positive
  have hQcomplex (A : Forms[T]) (hA : piF1 hG (T.ef ⁻¹' Ω) A = A) (b : retainedLayerBonds T Ω) :
      Qseq T (fun _ => True) (fun W => LogM (W : Mat)) V A b.val ∈ G.lieC := by
    have h := hDChart.vectorAverage A hA b
    change Qseq T (fun _ => True) (fun W => LogM (W : Mat))
      (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) 0)) A b.val ∈ G.lieC at h
    rwa [hV₀] at h
  have hAvg : RetainedAverageWeighted T hG V P.rate CQ := by
    have h := hDChart.average
    change RetainedAverageWeighted T hG (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) 0)) P.rate CQ at h
    rwa [hV₀] at h
  have hGreen : RetainedGlobalGreenClaims (S := T) hG Ω V P.rate
      (retainedGlobalBoundConstant T P.rate (P.coefficient N)) := by
    have h := hDChart.globalGreen
    change RetainedGlobalGreenClaims (S := T) hG Ω (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) 0)) P.rate
      (retainedGlobalBoundConstant T P.rate (P.coefficient N)) at h
    rwa [hV₀] at h
  try simp only [hV₀] at hProp
  have hGreenData := retained_critical_supported_green_data (S := T) hG Ω V p hDChart.wide hTsize hRM₂ hp hOps
  have hAlg := retained_critical_supported_operator_algebra (S := T) hG hGc hconn Ω V hDChart.wide hRM₂ hn
    hV hProp hWreal hGoodAt hQR h₂ hh₂ hGreenData
  have hUc (μ : Fin 4) (x : Fine[T]) : V μ x ∈ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn (hV μ x)
  have hCutE : (T.L : ℝ)^2*α ≤ min eC eN := by
    have hcut : α ≤ min eC eN/(L : ℝ)^2 := ((hαc.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 hcut
  have hRows := retained_plaquette_constraint_rows (S := T) hG Ω Z hZ' hWF hRM U α hBase
  have hLocal := retained_plaquette_admissibility_region (S := T) hG Ω Z hZ' hWF (by exact_mod_cast hRM₂) U α hBase
  let W : Set (Fine[T]) := T.ef ⁻¹' Ω
  have hSub : W ⊆ Z := retained_plaquette_neighbourhood_contains_support T m₁ R₁ Ω Z hZ'
  have hP (j : ℕ) (hj : j ≤ T.k) :
      BlockHolonomies.PlaqBoundHS V (W ∩ T.toDomSeq.Ω j) (α*(a0 T/sp T.L T.k j)^2) :=
    supported_uniform_plaquettes T hG W Z hSub U α hBase j hj
  have hP' (j : ℕ) (hj : j ≤ T.k) :
      BlockHolonomies.PlaqBoundHS V (T.toDomSeq.Ω j ∩ W) (α*(a0 T/sp T.L T.k j)^2) := by
    intro μ ν x hx
    exact hP j hj μ ν x ⟨⟨hx.1.2,hx.1.1⟩,⟨hx.2.1.2,hx.2.1.1⟩,
      ⟨hx.2.2.1.2,hx.2.2.1.1⟩,⟨hx.2.2.2.2,hx.2.2.2.1⟩⟩
  obtain ⟨hSupChart,hRemainder⟩ := hChart T hTL hRM₂ (fun i _ => hn i) Ω V α hC hα
    (hCutE.trans (min_le_left _ _)) hV hP' hRows hQR
  obtain ⟨hN,hData⟩ := hNear T hTL hRM₂ hn W hC V α hα
    (hCutE.trans (min_le_right _ _)) hV hLocal hP hRows
  have hChartT : RetainedCriticalNearbyChartAt T G V t :=
    ⟨fun A hA hv => hN.representative A hA (hv.trans_le (min_le_right _ _)),
      fun A hA hv => hN.inverse A hA (hv.trans_le (min_le_right _ _))⟩
  have hαη : α ≤ η := ((hαc.trans (min_le_right _ _)).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hηP' : η ≤ ηP := (min_le_right _ _).trans (min_le_left _ _)
  have hηN' : η ≤ ηN := min_le_left _ _
  obtain ⟨hαp,hηp,hBudgetC,_,_,_⟩ := hBudget α η hα hη.le (hαη.trans hηP') hηP'
  have hηp' : (T.L : ℝ)^2*η ≤ 1/512 := by rw [hTL]; exact hηp
  have hβp : Real.sqrt N*α+10*((T.L : ℝ)^2*η) ≤ min cStat cCrit := by rw [hTL]; exact hBudgetC
  have hηε : η < ε := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hβs : (T.L : ℝ)*βN ≤ (2 : ℝ)⁻¹^14 := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ hLp).1 (min_le_right _ _)
  have hα'a : α' ≤ a₄/C₆ := by
    have hc' : α ≤ a₄/(C₆*Cpf) := (hαc.trans (min_le_right _ _)).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hAll := (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hC₆) (zero_lt_one.trans_le hCpf))).1 hc'
    apply (le_div_iff₀ (zero_lt_one.trans_le hC₆)).2
    change (Cpf*α)*C₆ ≤ a₄
    linarith only [hAll]
  have hα' : α ≤ α' := le_mul_of_one_le_left hα hCpf
  have hrT : 2*a₄ < retainedLinearisingRadius T.L c₄ κ κ' Bd := by rw [hTL]; exact hr₄
  have hC₅eq : (1+κ')*(1+Bd)*(2*κ+18*κ'+72*T.L/c₄) = C₅ := by rw [hTL]
  have hrEq : retainedLinearisingRadius T.L c₄ κ κ' Bd = r := by rw [hTL]
  have hQeq : retainedAverageWeightLoss T P.rate = retainedAverageWeightLoss R P.rate := by
    simp only [retainedAverageWeightLoss, hTL, L]
  have hBg : retainedGlobalBoundConstant T P.rate (P.coefficient N) = Bg := by
    simp only [Bg,retainedGlobalBoundConstant,Summation.ContSeq.c1,hTL,L,
      show T.toContSeq.L = T.L from rfl,show R.toContSeq.L = R.L from rfl]
  have hRadT : CriticalRadii (2*Bd) C₆ ((T.L : ℝ)^3) (2*retainedAverageWeightLoss T P.rate)
      ((1+κ')*(1+Bd)*(2*κ+18*κ'+72*T.L/c₄)) (retainedLinearisingRadius T.L c₄ κ κ' Bd)
      t a₄ (min (a₄/4) βN) η a ρ a₅ := by
    rw [hC₅eq,hrEq,hQeq,hTL]
    exact hRad
  have hZeroAt (hCritical : SupportedCriticalField T hG W (restrictSupport T W V)) :
      RetainedSupportedZeroSliceAt (S := T) hG Ω V a₄ (t/2) :=
    retained_supported_zero_slice_of_reference_packet (S := T) hG hGc Ω V p hV hUc hAlg hDChart.wide hC
      hTsize hRM₂ hp hBd ha₄ hθ hθRate hRate.le hc₄ hκ hκ' hC₂ hC₃ hκeq hκ'eq hRem hOps hF hγ
      hQR hQcomplex ht (fun A hA hv => hRemainder A hA (hv.trans_le (min_le_left _ _))) hrT hCritical
  have hAt (hSmall : ((L : ℝ)^m₁+1)*α' ≤ a₅) :
      RetainedPlaquetteCriticalSupportedAt (S := T) hG Ω V α' a₄ Bd C₆ a₅ B₅ ∧
        (Ω = Set.univ → RetainedCriticalConfigurationsAt (S := T) hG V α' a₄ Bd C₆ a₅ B₅) ∧
        RetainedCriticalSupportedBackgroundAt (S := T) hG P Ω V α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t ∧
        (∃ d : RetainedCriticalSolutionData (S := T) hG V α' a₄ Bd C₆ Ω, RetainedCriticalSupportedFacts d a₅ B₅) ∧
        T.toDomSeq.RegWide G T.mM V α' (dirichletRegularSites T Ω) true := by
    have hα₅' : α ≤ a₅ := by
      have hLpow : 0 ≤ (L : ℝ)^m₁ := by positivity
      have h := le_mul_of_one_le_left (hα.trans hα') (show 1 ≤ (L : ℝ)^m₁+1 by linarith only [hLpow])
      exact hα'.trans (h.trans hSmall)
    have hSat (A : Forms[T]) (hA : n[T,V,A] ≤ η) (hAr : IsSupportedRealForm T G W A)
        (hCritA : SupportedCriticalField T hG W (restrictSupport T W (AverageHolo.moveC V (aC T • A)))) :
        StationaryInSupportedDataFibre T G W
          (restrictSupport T W (constraintChartMove T (supportedConfigValue T W (restrictSupport T W V)) A)) :=
      hStat T hTL hRM W hC V hV A α η ε hα hη.le hαp hηp' (hβp.trans (min_le_left _ _))
        hP' hA hηε hAr hSupChart hCritA
    have hCr (A : Forms[T]) (hAr : ∀ i x, A i x ∈ G.lie) (hAt : v[T,A] < t) (hA : n[T,V,A] ≤ η)
        (hMin : let V' := constraintChartMove T V A
          IsLocalMinOn (fun F : Cfg[T] => (action F).re) (DataFibre T G (layerData T V')) V') :
        SupportedCriticalField T hG W (restrictSupport T W (AverageHolo.moveC V (aC T • A))) := by
      have hAv : v[T,A] < tN := hAt.trans_le (min_le_right _ _)
      have hu := (hN.representative A hAr hAv).1
      exact hCrit T hTL hRM W hC V A α η hV hAr hα hη.le hA hP' hαp hηp'
        (hβp.trans (min_le_right _ _)) hu hMin
    have hThree (A : Forms[T]) (b : retainedLayerBonds T Ω → Mat)
        (hbs : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅)
        (_ : piF1 hG W A = A) (hAr : ∀ i x, A i x ∈ G.lie)
        (hK : retainedFunctionalGauge hG Ω V A = 0)
        (hCritA : SupportedCriticalField T hG W (restrictSupport T W (AverageHolo.moveC V (aC T • A))))
        (hA : n[T,V,A] ≤ C₆*((T.L : ℝ)^3*α+retainedLinearisingLayerNorm Ω (fun _ => 1) b)) :
        n[T,V,A]+landauValueNorm (fun _ => 1) (-3) (piF1 hG W (Ds2 (aC T) V (D1 (aC T) V A)))+
          landauValueNorm (fun _ => 1) (-3) (piF1 hG W (fun μ => Lap (aC T) V (A μ))) ≤
            B₅*(α'+retainedLinearisingLayerNorm Ω (fun _ => 1) b) := by
      let nb := retainedLinearisingLayerNorm Ω (fun _ => 1) b
      have hnb : 0 ≤ nb := retainedLinearisingLayerNorm_nonneg Ω _ (fun _ => zero_le_one) b
      have hEst := (hRadT.estimates α nb hα hα₅' hnb hbs).2.2.2.2
      have hSum : (T.L : ℝ)^3*α+nb ≤ (T.L : ℝ)^3*(α+nb) := by
        rw [mul_add]
        exact add_le_add le_rfl (le_mul_of_one_le_left hnb (one_le_pow₀ (by rw [hTL]; exact hLone)))
      have hρSmall := ((mul_le_mul_of_nonneg_left hSum (zero_le_one.trans hC₆)).trans_eq
        (show C₆*((T.L : ℝ)^3*(α+nb)) = C₆*(T.L : ℝ)^3*(α+nb) by ring)).trans
        (hEst.trans ((min_le_right _ _).trans hηN'))
      rw [hBg] at hGreen
      exact hNorm T hTL hRM hDChart.size Ω Z hDChart.wide hC m₁ R₁ hZ' U A α α' nb P.rate hα
        hα' (hαη.trans hηN') hnb hRate.le hU hBase hGreen hAr hK hCritA hA hρSmall
    obtain ⟨hα'sm,D,F₀,F₁,hLin,hPair,hLift,hFixed,hConclusion,hFixedChart,hFirst,hFunc,hPot,hOne⟩ :=
      retained_critical_supported_at_of_reference_with_reconstructions (S := T) hG hGc Ω V p hV hUc hAlg hDChart.wide hC hTsize hRM hn hp
        hα hα'a hBd hC₆ ha₄ hθ hθRate hRate.le hc₄ hκ hκ' hC₂ hC₃ hκeq hκ'eq hRem hOps hF hγ hAvg hQR hQcomplex
        ht ((min_le_right _ _ : t ≤ tN).trans htLog) hβN.le (min_le_left _ _) hβs hChartT hCorr hSupChart
        (fun A hA hv => hRemainder A hA (hv.trans_le (min_le_left _ _)))
        (fun A A' hA hA' hEq => (hData A A' (hA.trans_le (min_le_right _ _)) (hA'.trans_le (min_le_right _ _))).1 hEq)
        hrT htε hα₅' hRadT hSat hCr hThree
    have hSupported : RetainedPlaquetteCriticalSupportedAt (S := T) hG Ω V α' a₄ Bd C₆ a₅ B₅ := by
      unfold RetainedPlaquetteCriticalSupportedAt
      dsimp only
      exact ⟨hα'sm,hLift,D,F₀,F₁,hFixed,hConclusion⟩
    have hTorus : Ω = Set.univ → RetainedCriticalConfigurationsAt (S := T) hG V α' a₄ Bd C₆ a₅ B₅ := by
      intro hΩ
      subst Ω
      let d : RetainedCriticalSolutionData (S := T) hG V α' a₄ Bd C₆ :=
        ⟨Bd,θ/2,c₄,κ,κ',D,F₀,F₁,hα'sm,hrT,hPair,hLin,hLift,hFixed⟩
      exact retained_critical_torus_of_supported (S := T) hG V hUc hRM₂ d hConclusion
    have hNested := supported_background_nested_data (S := T) hG P Ω V hGreenData hDChart
    have hBackground : RetainedCriticalSupportedBackgroundAt (S := T) hG P Ω V α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t :=
      ⟨hV,hRows,hChartT,⟨hDChart.size,hDChart.separationLayer⟩,hGreen,hNested,
        ⟨κRef,γb,CT₀,CQ,hOps⟩,⟨D,F₀,F₁,hFixedChart,hConclusion,hFirst⟩⟩
    have hFacts : ∃ d : RetainedCriticalSolutionData (S := T) hG V α' a₄ Bd C₆ Ω, RetainedCriticalSupportedFacts d a₅ B₅ :=
      ⟨⟨Bd,θ/2,c₄,κ,κ',D,F₀,F₁,hα'sm,hrT,hPair,hLin,hLift,hFixed⟩,
        ⟨rfl,hConclusion,hAlg,hFunc,hPot,fun b hb hbn => ⟨hFixedChart.analytic b hb hbn,hFirst b hb hbn⟩,hOne,hQR,
          hQcomplex⟩⟩
    have hαC : α₀ ≤ α' := by
      dsimp only [α₀,α']
      rw [hSL]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hα
    exact ⟨hSupported,hTorus,hBackground,hFacts,
      retained_plaquette_fields_regWide_mono T T.mM V (dirichletRegularSites T Ω) hαC hReg⟩
  exact retained_critical_supported_same_grid S hMS.symm hm
    (P := fun T eTor eFine =>
      let ΩT : Set (Torus[T]) := eTor.symm ▸ Ω
      let VT : Cfg[T] := eFine.symm ▸ V
      ((((L : ℝ)^m₁+1)*α' ≤ a₅ → RetainedPlaquetteCriticalSupportedAt hG ΩT VT α' a₄ Bd C₆ a₅ B₅ ∧
          (ΩT = Set.univ → RetainedCriticalConfigurationsAt hG VT α' a₄ Bd C₆ a₅ B₅) ∧
          RetainedCriticalSupportedBackgroundAt hG P ΩT VT α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t ∧
          (∃ d : RetainedCriticalSolutionData hG VT α' a₄ Bd C₆ ΩT, RetainedCriticalSupportedFacts d a₅ B₅) ∧
          T.toDomSeq.RegWide G T.mM VT α' (dirichletRegularSites T ΩT) true)) ∧
      (SupportedCriticalField T hG (T.ef ⁻¹' ΩT) (restrictSupport T (T.ef ⁻¹' ΩT) VT) →
        RetainedSupportedZeroSliceAt hG ΩT VT a₄ (t/2)))
    ⟨hAt,hZeroAt⟩

/-- The uniform critical reconstruction on the common supported grid. -/
theorem retained_critical_supported_uniform (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) :
    RetainedPlaquetteCriticalProvider hG R.L mMin := by
  obtain ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,rReal,θ,c₄,κ,κ',t,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,_,hBox,_,_,_,_,_,_,_,_,hAt⟩ :=
      retained_critical_supported_common_grid R hG hGc hconn mMin (β := 1/2) (by norm_num) (by norm_num)
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hBox,?_⟩
  intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α' hSmall
  have h := (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall
  exact ⟨h.1,h.2.1⟩

/-- The strict zero slice uses the same selected grid as the supported
critical reconstruction. -/
theorem retained_critical_supported_uniform_with_zero_slice (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) :
    RetainedPlaquetteCriticalProviderWith hG R.L mMin (fun m₁ R₁ =>
      ∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) := by
  obtain ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,rReal,θ,c₄,κ,κ',t,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hrReal,hBox,_,_,_,_,_,_,_,_,hAt⟩ :=
      retained_critical_supported_common_grid R hG hGc hconn mMin (β := 1/2) (by norm_num) (by norm_num)
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hBox,⟨ρ,c,a₄,rReal,hc,ha₄,hrReal,?_⟩,?_⟩
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB
    exact (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).2
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α' hSmall
    have h := (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall
    exact ⟨h.1,h.2.1⟩

/-- The critical background data are available on a fixed normalized
grid with all numerical parameters chosen in advance. -/
def RetainedSupportedCriticalBackgroundOnGrid (hG : G.LieInput) (L m₁ R₁ : ℕ) (β : ℝ := 1/2) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L)
    (ρ c BBox θ Bd c₄ κ κ' a₄ a₅ B₅ t : ℝ),
    P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧ 0 < c ∧ 0 ≤ BBox ∧
    0 < P.rate ∧ 0 < θ ∧ θ ≤ P.rate/16 ∧ 1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧
    0 < a₄ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < t ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
      ρ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10*S.L^m₁ < S.L^S.mT →
    ∀ (Ω : Set (Torus[S])), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let V := retainedBaseGaugeExtension (S := S) Z U
    let α' := retainedPlaquetteCoefficient L R₁ BBox*α
    ((L : ℝ)^m₁+1)*α' ≤ a₅ →
      RetainedCriticalSupportedBackgroundAt hG P Ω V α α' β θ Bd c₄ κ κ' a₄ a₅ B₅ t

/-- The strict zero slice and the background packet at the prescribed
Hölder exponent use the same critical grid and normalized reference. -/
theorem retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent
    (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    RetainedPlaquetteCriticalProviderWith hG R.L mMin (fun m₁ R₁ =>
      (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) ∧
      RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := β)) := by
  obtain ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,rReal,θ,c₄,κ,κ',t,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hrReal,hBox,hRate,hθ,hθRate,hBd,hc₄,hκ,hκ',ht,hAt⟩ :=
      retained_critical_supported_common_grid R hG hGc hconn mMin hβ hβ₁
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hBox,⟨⟨ρ,c,a₄,rReal,hc,ha₄,hrReal,?_⟩,?_⟩,?_⟩
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB
    exact (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).2
  · refine ⟨P,ρ,c,BBox,θ,B_H,c₄,κ,κ',a₄,a₅,B₅,t,hmP,hRP,hc,hBBox,hRate,hθ,hθRate,hBd,hc₄,hκ,hκ',ha₄,ha₅,hB₅,ht,?_⟩
    intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α' hSmall
    exact ((hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall).2.2.1
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α' hSmall
    have h := (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall
    exact ⟨h.1,h.2.1⟩

/-- **The facts of the chart on the domains of the common grid**, with the constants chosen in advance. -/
def RetainedSupportedChartFactsOnGrid (hG : G.LieInput) (L m₁ R₁ : ℕ) : Prop :=
  ∃ (ρ c Cpf a₄ B_H C₆ a₅ B₅ : ℝ),
    0 < c ∧ 1 ≤ Cpf ∧ 0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
      ρ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10*S.L^m₁ < S.L^S.mT →
    ∀ (Ω : Set (Torus[S])), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let V := retainedBaseGaugeExtension (S := S) Z U
    ((L : ℝ)^m₁+1)*(Cpf*α) ≤ a₅ →
      (∃ d : RetainedCriticalSolutionData hG V (Cpf*α) a₄ B_H C₆ Ω, RetainedCriticalSupportedFacts d a₅ B₅) ∧
      S.toDomSeq.RegWide G S.mM V (Cpf*α) (dirichletRegularSites S Ω) true

/-- The critical charts of the supports with the facts of the chart on the same grid. -/
theorem retained_critical_supported_uniform_with_chart_facts (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) :
    RetainedPlaquetteCriticalProviderWith hG R.L mMin (fun m₁ R₁ => RetainedSupportedChartFactsOnGrid hG R.L m₁ R₁) := by
  obtain ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,rReal,θ,c₄,κ,κ',t,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,_,hBox,_,_,_,_,_,_,_,_,hAt⟩ :=
      retained_critical_supported_common_grid R hG hGc hconn mMin (β := 1/2) (by norm_num) (by norm_num)
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,a₄,B_H,C₆,a₅,B₅,hmMin,hm₁,hR₁,hmP,hRP,hc,hcBox,hBBox,
    ha₄,hBH,hC₆,ha₅,hB₅,hBox,⟨ρ,c,retainedPlaquetteCoefficient R.L R₁ BBox,a₄,B_H,C₆,a₅,B₅,hc,le_max_left _ _,ha₄,hBH,
      hC₆,ha₅,hB₅,?_⟩,?_⟩
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V hSmall
    exact ((hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall).2.2.2
  · intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V α' hSmall
    have h := (hAt S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB).1 hSmall
    exact ⟨h.1,h.2.1⟩

/-- The original half-exponent entry for the common critical grid. -/
theorem retained_critical_supported_uniform_with_zero_slice_and_background (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ) :
    RetainedPlaquetteCriticalProviderWith hG R.L mMin (fun m₁ R₁ =>
      (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) ∧
      RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁) :=
  retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent
    R hG hGc hconn mMin (β := 1/2) (by norm_num) (by norm_num)

end

end CoreLean.RetainedVariational
