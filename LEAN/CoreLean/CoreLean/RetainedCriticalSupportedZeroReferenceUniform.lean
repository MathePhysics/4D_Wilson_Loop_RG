module

public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.RetainedLandauOperatorsMovedPlaquettes
public import CoreLean.RetainedCriticalSupportedZeroUniform
public import CoreLean.RetainedCriticalSupportedReferenceWithResidual
public import CoreLean.RetainedCriticalSupportedCharts

@[expose] public section

/-! The uniform real zero-slice theorem from the supported reference operators. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  WalkLocal WalkBridge PairConcrete BlockFormDirichlet LayerBump SFBounds SmallFieldBlocks RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

omit [NeZero N] in
private theorem zero_reference_critical_transport {S T : SeqDom} (e : S = T)
    (hG : G.LieInput) (Ω : Set (Torus[S])) (U : Cfg[S])
    (h : SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) U)) :
    let Ω' := cast (congrArg (fun Q : SeqDom => Set (Torus[Q])) e) Ω
    let U' := cast (congrArg (fun Q : SeqDom => Cfg[Q]) e) U
    SupportedCriticalField T hG (T.ef ⁻¹' Ω') (restrictSupport T (T.ef ⁻¹' Ω') U') := by
  cases e
  exact h


/-- The zero-data comparison needs only the actual supported reference
packet and its real remainder chart. -/
theorem retained_supported_zero_slice_uniform (R : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (mMin : ℕ) :
    ∃ (m₁ R₁ Rzero : ℕ) (ρ cZero cBox BBox a₄ rReal : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < cZero ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < a₄ ∧ 0 < rReal ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρ cZero a₄ rReal ∧
      RetainedSupportedZeroSliceTheorem hG R.L m₁ R₁ Rzero cZero a₄ rReal := by
  let β : ℝ := 1/2
  have hb : 0 < β := by dsimp only [β]; norm_num
  have hb₁ : β < 1 := by dsimp only [β]; norm_num
  obtain ⟨P,m₁,R₁,ρBase,cBase,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,c_ap,C_ap,
    hmMin,hm₁,hR₁,hPM,hPR,hcBase,hcBox,hBBox,hRate,hθ,hθRate,hCQ,hκRef,hγb,hCT₀,hBd,hc₄,
    hκ,hκ',ha₃',ha₃'r,ha₄,ha₄r,hC₄,hC₆,hc_ap,hC_ap,hBox,hRef⟩ :=
    retained_critical_supported_reference_with_residual R hG hGc hconn mMin hb hb₁
  let L := R.L
  obtain ⟨aGood,haGood,hGood⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L R.three_le_L
  obtain ⟨aReal,haReal,hReal⟩ := retained_landau_moved_real_geometry G hGc hG L R.three_le_L
  obtain ⟨eC,tC,ε,heC,htC,hε,htCε,hChart⟩ := retained_critical_supported_charts G hG hGc hconn L R.three_le_L
  let Creg := (1+(R₁ : ℝ)/5)*BBox*(L : ℝ)^3
  let Wcoef := (L : ℝ)^m₁*Creg
  have hLp : 0 < (L : ℝ) := by exact_mod_cast R.Lpos
  have hCreg : 0 ≤ Creg := by dsimp only [Creg]; positivity
  have hWcoef : 0 ≤ Wcoef := by dsimp only [Wcoef]; positivity
  let c := min cBase (min (eC/(L : ℝ)^2) (min aGood aReal/(1+Wcoef)))
  have hc : 0 < c :=
    lt_min hcBase (lt_min (div_pos heC (pow_pos hLp 2)) (div_pos (lt_min haGood haReal) (by positivity)))
  have hr₄ : 2*a₄ < retainedLinearisingRadius L c₄ κ κ' Bd := by linarith only [ha₄,ha₄r,ha₃'r]
  have hOn : RetainedSupportedZeroSliceOnDomain hG L m₁ R₁ ρBase c a₄ (tC/2) := by
    intro S hSL hMS hSep hTor hLarge Ω hWide hCollar hGrid Z hZ U α hα hαc hU hB V hCritical
    have hm : m₁ ≤ S.mM := hMS.symm.le
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    have hTL : T.L = L := hSL
    have hTS : T = S := retainedBaseReblock_same S hMS.symm hm (retained_base_cells hm)
    let p := truncD T (T.ef ⁻¹' Ω) (current (aC T) hG V)
    let α₀ := (1+(R₁ : ℝ)/5)*BBox*(S.L : ℝ)^3*α
    obtain ⟨hR,hReg,hGridT,hp,hpLie,hγ,_,hF,hPacket⟩ :=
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
    have hRM := hDChart.sizeNat
    have hWF := hDChart.wideFine
    have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM :=
      (by omega : 2*T.L ≤ 4*T.L).trans (show 4*T.L ≤ T.R*T.L^T.mM from hRM)
    have hZeroReg : RegCovFieldOn T (nearD T (T.ef ⁻¹' Ω)) V (0 : Forms[T]) 0 := by
      constructor <;> intros <;> simp [Ad]
    have hWideCut : (T.L : ℝ)^T.mM*α₀ ≤ min aGood aReal := by
      have hcut : α ≤ min aGood aReal/(1+Wcoef) :=
        (hαc.trans (min_le_right _ _)).trans (min_le_right _ _)
      have hh := (le_div_iff₀ (show 0 < 1+Wcoef by positivity)).1 hcut
      rw [hα₀eq,hTL,show T.mM = m₁ from rfl,←mul_assoc]
      have hmul := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : Wcoef ≤ 1+Wcoef) hα
      exact hmul.trans (by rw [mul_comm]; exact hh)
    have hGoodAt := (hGood T hTL hDChart.radius hn hWF V α₀ hα₀ hV hReg₁
      0 0 le_rfl hZeroReg (by simpa only [add_zero] using hWideCut.trans (min_le_left _ _))).1
    have hRealAt := hReal T hTL hDChart.radius hn hWF V α₀ hα₀ hV hReg₁
      0 0 le_rfl hZeroReg (by simpa only [add_zero] using hWideCut.trans (min_le_right _ _))
    simp only [hV₀] at hGoodAt hRealAt
    obtain ⟨hWreal,hQR,hC₂At⟩ := hRealAt hV
    have h₂ (b : LBond T) := (hC₂At b (hGoodAt b)).1
    have hh₂ (A A' : Forms[T]) (hA : ∀ i x, A i x ∈ G.lie) (hA' : ∀ i x, A' i x ∈ G.lie) (b : LBond T) :=
      (hC₂At b (hGoodAt b)).2 A A' hA hA'
    have hProp := (hDChart.propagator β hb hb₁).positive
    have hQcomplex (A : Forms[T]) (hA : piF1 hG (T.ef ⁻¹' Ω) A = A) (c : retainedLayerBonds T Ω) :
        Qseq T (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
          V A c.val ∈ G.lieC := by
      have h := hDChart.vectorAverage A hA c
      change Qseq T (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (AverageHolo.moveC V (truncD T (T.ef ⁻¹' Ω) 0)) A c.val ∈ G.lieC at h
      rwa [hV₀] at h
    have hGreenData := retained_critical_supported_green_data (S := T) hG Ω V p hDChart.wide hTsize hRM₂ hp hOps
    have hAlg := retained_critical_supported_operator_algebra (S := T) hG hGc hconn Ω V hDChart.wide hRM₂ hn
      hV hProp hWreal hGoodAt hQR h₂ hh₂ hGreenData
    have hUc (μ : Fin 4) (x : Fine[T]) : V μ x ∈ G.complexified :=
      AverageHolo.carrier_le_complexified G hGc hconn (hV μ x)
    have hCutE : (T.L : ℝ)^2*α ≤ eC := by
      have hcut : α ≤ eC/(L : ℝ)^2 := (hαc.trans (min_le_right _ _)).trans (min_le_left _ _)
      rw [hTL,mul_comm]
      exact (le_div_iff₀ (pow_pos hLp 2)).1 hcut
    have hRows := retained_plaquette_constraint_rows (S := T) hG Ω Z hZ' hWF hRM U α hBase
    let W := T.ef ⁻¹' Ω
    have hSub : W ⊆ Z := retained_plaquette_neighbourhood_contains_support T m₁ R₁ Ω Z hZ'
    have hP (j : ℕ) (hj : j ≤ T.k) :
        BlockHolonomies.PlaqBoundHS V (T.toDomSeq.Ω j ∩ W) (α*(a0 T/sp T.L T.k j)^2) := by
      intro μ ν x hx
      have hz : LatticePaths.PlaqIn Z μ ν x := ⟨hSub hx.1.2,hSub hx.2.1.2,hSub hx.2.2.1.2,hSub hx.2.2.2.2⟩
      change hs ((plaq (retainedBaseGaugeExtension (S := T) Z U) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
      rw [retained_plaquette_extension_agree T Z U hz]
      exact (hBase j hj).1 μ ν x ⟨⟨hz.1,hx.1.1⟩,⟨hz.2.1,hx.2.1.1⟩,⟨hz.2.2.1,hx.2.2.1.1⟩,⟨hz.2.2.2,hx.2.2.2.1⟩⟩
    obtain ⟨_, hRemainder⟩ := hChart T hTL hRM₂ (fun i _ => hn i) Ω V α hC hα hCutE hV hP hRows hQR
    have hrT : 2*a₄ < retainedLinearisingRadius T.L c₄ κ κ' Bd := by rw [hTL]; exact hr₄
    have hCritT : SupportedCriticalField T hG (T.ef ⁻¹' Ω) (restrictSupport T (T.ef ⁻¹' Ω) V) :=
      zero_reference_critical_transport hTS.symm hG Ω V hCritical
    have h := retained_supported_zero_slice_of_reference_packet (S := T) hG hGc Ω V p hV hUc hAlg hDChart.wide hC
      hTsize hRM₂ hp hBd ha₄ hθ hθRate hRate.le hc₄ hκ hκ' hC₂ hC₃ hκeq hκ'eq hRem hOps hF hγ
      hQR hQcomplex htC hRemainder hrT hCritT
    exact retained_critical_supported_same_grid S hMS.symm hm (P := fun Q eTor eFine =>
      RetainedSupportedZeroSliceAt (S := Q) hG (cast (congrArg Set eTor.symm) Ω)
        (cast (congrArg (Config N) eFine.symm) V) a₄ (tC/2)) h
  obtain ⟨Rzero,hZero⟩ := retained_supported_zero_slice_on_grid hG L m₁ R₁ R.three_le_L hm₁ ρBase c a₄ (tC/2) hOn
  exact ⟨m₁,R₁,Rzero,ρBase,c,cBox,BBox,a₄,tC/2,hmMin,hm₁,hR₁,hc,hcBox,hBBox,ha₄,half_pos htC,hBox,hOn,hZero⟩

end

end CoreLean.RetainedVariational