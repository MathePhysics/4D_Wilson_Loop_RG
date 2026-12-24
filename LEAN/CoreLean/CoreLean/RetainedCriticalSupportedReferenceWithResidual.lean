module

public import CoreLean.RetainedCriticalSupportedReference
public import CoreLean.RetainedCriticalSupportedResidual

@[expose] public section

/-! Common constants for a supported reference and its full-depth Landau correction. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal WalkBridge
  PairConcrete BlockFormDirichlet SFBounds SmallFieldBlocks RetainedGauge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

/-- Applying the reference construction at its own block size can be
read on the original grid. The torus and fine-site casts are identities. -/
theorem retained_critical_supported_same_grid (S : SeqDom) {m : ℕ} (h : m = S.mM)
    (hm : m ≤ S.mM)
    {P : (T : SeqDom) → Torus[T] = Torus[S] → SequenceAverages.N0 T = SequenceAverages.N0 S → Prop}
    (hP : P (retainedBaseReblock S m hm (retained_base_cells hm)) rfl rfl) : P S rfl rfl := by
  have hAll : ∀ eTor eFine, P (retainedBaseReblock S m hm (retained_base_cells hm)) eTor eFine :=
    fun _ _ => hP
  rw [retainedBaseReblock_same S h hm (retained_base_cells hm)] at hAll
  exact hAll rfl rfl

/-- The operators at the true supported reference and the Landau
correction use the same continuation and base grid. -/
theorem retained_critical_supported_reference_with_residual (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (mMin : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ (P : RetainedPropagatorCorollaryParameters R.L) (m₁ R₁ : ℕ)
      (ρ c cBox BBox θ CQ κRef γb CT₀ Bd c₄ κ κ' a₃' a₄ C₄ C₆ c_ap C_ap : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ P.size.m₁ ≤ m₁ ∧ P.size.R_sf = R₁ ∧
    0 < c ∧ 0 < cBox ∧ 0 ≤ BBox ∧ 0 < P.rate ∧ 0 < θ ∧
    θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧ 1 ≤ κRef ∧ 0 < γb ∧ 0 ≤ CT₀ ∧
    1 ≤ Bd ∧ 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₃' ∧
    a₃' ≤ retainedLinearisingRadius R.L c₄ κ κ' Bd ∧
    0 < a₄ ∧ a₄ ≤ a₃' / 4 ∧ 0 ≤ C₄ ∧ 1 ≤ C₆ ∧ 0 < c_ap ∧ 0 ≤ C_ap ∧
    RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
    ∀ (S : SeqDom), S.L = R.L → ∀ hm : m₁ ≤ S.mM,
      ρ ≤ RM[S] → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ (Ω : Set (Torus[S])), S.IsWide Ω →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ (Z : Set (Fine[S])), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG Z U α →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let V := retainedBaseGaugeExtension (S := S) Z U
    let α₀ := (1 + (R₁ : ℝ) / 5) * BBox * (S.L : ℝ)^3 * α
    let p := truncD T (T.ef ⁻¹' Ω) (current (aC T) hG V)
    let γ := (T.L : ℝ)^3 * α
    R₁ ≤ T.R ∧ T.toDomSeq.RegWide G m₁ V α₀ (dirichletRegularSites T Ω) true ∧
    (∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R), GridDirichlet T hM hR Ω) ∧
    (∀ i x, x ∈ nearD T (T.ef ⁻¹' Ω) → current (aC T) hG V i x = p i x) ∧
    (∀ i x, p i x ∈ G.lie) ∧ γ ≤ a₄ / C₆ ∧
    (0 < T.k → RetainedLandauCorrectionWithResidualAt T hG Ω V T.k c_ap C_ap
      (admissibilityRemainder (T.truncate T.k) V) (RetainedGauge.Admissible (T.truncate T.k) .mean V)) ∧
    RetainedDivergenceFixedPointsAt (S := T) hG Ω V 0 0 0 p β γ Bd (θ / 2) c₄ κ κ' a₃' a₄ C₄ C₆ ∧
    ∃ a CP CT r₃ C₂ C₃ C_Q C_Q' : ℝ,
      0 ≤ C₂ ∧ 0 ≤ C₃ ∧ κ = (C₂ + 1) * (T.L : ℝ)^2 ∧
      κ' = (C₃ + 1) * (T.L : ℝ) * retainedAverageWeightLoss T P.rate ∧
      RetainedDivergenceOperatorChartAt (S := T) hG P Ω V 0 α₀ 0 a θ CQ κRef γb CT₀ CP CT ∧
      RetainedDivergenceOperatorsAt (S := T) hG Ω V 0 0 0 p P.rate
        (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κRef γb CT₀ 0 β γ CQ ∧
      RetainedConstraintRemainderAt (S := T) Ω V P.rate c₄ r₃ C₂ C₃ C_Q C_Q' := by
  obtain ⟨mW,rLand,aW,cRef,c_ap,C_ap,hmW,_,haW,hcRef,hc_ap,hC_ap,hLand⟩ :=
    retained_critical_supported_residual_uniform R hG hGc hconn
  obtain ⟨P,m₁,R₁,ρBase,cBase,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,
    hmMin,hm₁,hR₁,hPM,hPR,hcBase,hcBox,hBBox,hRate,hθ,hθRate,hCQ,hκRef,hγb,hCT₀,hBd,hc₄,hκ,hκ',ha₃',ha₃'r,
    ha₄,ha₄r,hC₄,hC₆,hGauge,hReference⟩ :=
    retained_critical_supported_reference_uniform R hG hGc hconn (max mMin mW) hβ hβ₁
  let Creg := (1 + (R₁ : ℝ) / 5) * BBox * (R.L : ℝ)^3
  let Wcoef := (R.L : ℝ)^m₁ * Creg
  let ρ := max ρBase (max (R.toContSeq.r1 (1 / 2) (rLand / 2)) (32 * Real.log R.L / rLand))
  let c := min cBase (min (cRef / (R.L : ℝ)^2) (aW / (1 + Wcoef)))
  have hLp : 0 < (R.L : ℝ) := by exact_mod_cast R.Lpos
  have hCreg : 0 ≤ Creg := by dsimp only [Creg]; positivity
  have hWcoef : 0 ≤ Wcoef := by dsimp only [Wcoef]; positivity
  have hc : 0 < c := lt_min hcBase (lt_min (div_pos hcRef (by positivity)) (div_pos haW (by positivity)))
  refine ⟨P,m₁,R₁,ρ,c,cBox,BBox,θ,CQ,κRef,γb,CT₀,Bd,c₄,κ,κ',a₃',a₄,C₄,C₆,c_ap,C_ap,
    (le_max_left _ _).trans hmMin,hm₁,hR₁,hPM,hPR,hc,hcBox,hBBox,hRate,hθ,hθRate,hCQ,hκRef,hγb,hCT₀,hBd,hc₄,
    hκ,hκ',ha₃',ha₃'r,ha₄,ha₄r,hC₄,hC₆,hc_ap,hC_ap,hGauge,?_⟩
  intro S hSL hm hSep hTorus hTorusLarge Ω hWide hGrid Z hZ U α hα hαc hU hB T V α₀ p γ
  have hρBase : ρBase ≤ RM[S] := (le_max_left _ _).trans hSep
  obtain ⟨hR,hReg,hGridT,hp,hpLie,hγ,hF,hOps⟩ :=
    hReference S hSL hm hρBase hTorus hTorusLarge Ω hWide hGrid Z hZ U α hα
      (hαc.trans (min_le_left _ _)) hU hB
  have hTL : T.L = R.L := hSL
  have hTRM : RM[T] = RM[S] := by
    exact_mod_cast retained_plaquette_reblock_product S hm (retained_base_cells hm)
  have hLandSum : T.toContSeq.r1 (1 / 2) (rLand / 2) ≤ RM[T] := by
    rw [hTRM]
    simpa only [Summation.ContSeq.r1, show T.toContSeq.L = T.L from rfl,
      show R.toContSeq.L = R.L from rfl,hTL] using
      ((le_max_left _ _).trans ((le_max_right _ _).trans hSep) :
        R.toContSeq.r1 (1 / 2) (rLand / 2) ≤ RM[S])
  have hLandLog : 32 * Real.log T.L / rLand ≤ RM[T] := by
    calc
      _ = 32 * Real.log R.L / rLand := by rw [hTL]
      _ ≤ RM[S] := (le_max_right _ _).trans ((le_max_right _ _).trans hSep)
      _ = _ := hTRM.symm
  have h21 : 21 * T.L ≤ T.R := by
    rw [hTL]; exact hR₁.trans hR
  have hRefCut : (T.L : ℝ)^2 * α ≤ cRef := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (R.L : ℝ)^2)).1
      ((hαc.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hα₀ : α₀ = Creg * α := by
    dsimp only [α₀,Creg]
    rw [hSL]
  have hWideCut : (T.L : ℝ)^T.mM * α₀ ≤ aW := by
    have hs : (1 + Wcoef) * α ≤ aW := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 1 + Wcoef)).1
        ((hαc.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hα₀,hTL,show T.mM = m₁ from rfl,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : Wcoef ≤ 1 + Wcoef) hα).trans hs
  have hRegular : T.toDomSeq.RegWide G T.mM V α₀ (dirichletRegularSites T Ω) := by
    intro j hj x n hx hN
    obtain ⟨u,A,hu,hA,hD,_⟩ := hReg j hj x n hx hN
    exact ⟨u,A,hu,hA,hD,fun h => by cases h⟩
  have hLandAt := hLand T hTL ((le_max_right _ _).trans hmMin) h21 hTorusLarge hLandSum hLandLog
    m₁ R₁ Ω Z hWide hZ hGridT U α α₀ hα hRefCut (hα₀.symm ▸ mul_nonneg hCreg hα) hWideCut hU hB hRegular
  exact ⟨hR,hReg,hGridT,hp,hpLie,hγ,hLandAt,hF,hOps⟩

end

end CoreLean.RetainedVariational
