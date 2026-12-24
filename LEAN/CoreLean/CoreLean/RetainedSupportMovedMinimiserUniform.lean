module

public import CoreLean.RetainedSupportMovedRealJoin
public import CoreLean.RetainedSupportMovedContinuation
public import CoreLean.RetainedSupportInner
public import CoreLean.RetainedBackgroundMovedDataRegular
public import CoreLean.RetainedSupportedInnerAssembly
public import CoreLean.RetainedBackgroundUniformBudgets

@[expose] public section

/-! Uniform supported background reconstruction and its continuation identity. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  WalkLocal PairConcrete BlockFormDirichlet SequenceOperators RetainedAxialRepresentative RelativeAverage
  BlockHolonomies LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))
local notation "Rows[" T "]" => (LBond T → Mat)
local notation "Layer[" T "," Ω "]" => (retainedLayerBonds T Ω → Mat)
local notation "Lie[" T "," hG "]" => lieForms (n := SequenceAverages.N0 T) hG

/-- The moved configuration on a support agrees with the physical
point-32 background at every continuation where its chart holds. -/
def RetainedSupportMovedBackgroundContinuationAt (hG : G.LieInput)
    (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω)
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S])
    (ε aV0 C_d C_d' : ℝ) : Prop :=
  let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
  ∀ U' : Cfg[S], restrictSupport S W U' = restrictSupport S W U →
    ∀ {α₀ a₄ B_H C₆ Ccf B₆ B₆' δ β : ℝ}
      (d : RetainedCriticalSolutionData hG U' α₀ a₄ B_H C₆),
      RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ β →
      ∀ B : Rows[S], ‖B‖ < C_d*ε → (∀ c, B c ∈ G.lieC) →
        restrictSupport S W (constraintChartMove S U (A B)) =
          restrictSupport S W (constraintChartMove S U' (retainedBackgroundSolution d V₀ B))

/-- The supported moved minimiser uses the actual inner Dirichlet
reconstruction. The constants precede the choice of sequence and support. -/
def RetainedSupportMovedMinimiserUniformTheorem (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ)
    (aV0 aV1 B₃ C_d C_d' βb δMax : ℝ) : Prop :=
  ∃ aV1' Cmm B₆ B₆' δ ϱ : ℝ,
    0 < aV1' ∧ aV1' ≤ aV1 ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧ B₆ ≤ Cmm ∧ 0 < δ ∧ δ ≤ δMax ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L*R₂*S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω := retainedSupportInner S m₁ R₁ W
    let Wf := S.ef ⁻¹' W
    ∀ (ε : ℝ), 0 ≤ ε → C_d'*ε ≤ aV1' →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedRegularField T hG Wf U₀ (B₃*ε) → SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Forms[T] → Layer[T,Ω]) (F₀ : Lie[T,hG] → Forms[T]),
        RetainedSupportMovedMinimiserAt (S := T) hG Wf Ω hΩ U V₀ D F₀ (C_d*ε) aV0 Cmm ∧
        RetainedSupportedInnerBackgroundAt (S := T) hG Ω U V₀ D F₀ (C_d*ε) δ βb B₆ B₆' ∧
        RetainedSupportMovedBackgroundContinuationAt (S := T) hG Wf Ω hΩ U V₀ D F₀ ε aV0 C_d C_d'

/-- Properties of the chosen inner chart which persist at smaller radii. -/
abbrev RetainedSupportInnerChartProperty (hG : G.LieInput) :=
  ∀ (T : SeqDom) (Ω : Set (Torus[T])), Cfg[T] → (LBond T → Matˣ) →
    (Forms[T] → Layer[T,Ω]) → (Lie[T,hG] → Forms[T]) → ℝ → Prop

/-- The supported moved minimiser uses the actual inner Dirichlet
reconstruction. The constants precede the choice of sequence and support. -/
def RetainedSupportMovedMinimiserUniformTheoremWith (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ)
    (aV0 aV1 _B₃ C_d C_d' βb δMax : ℝ) (Q : RetainedSupportInnerChartProperty hG) : Prop :=
  ∃ aV1' Cmm B₆ B₆' δ ϱ : ℝ,
    0 < aV1' ∧ aV1' ≤ aV1 ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧ B₆ ≤ Cmm ∧ 0 < δ ∧ δ ≤ δMax ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L*R₂*S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω := retainedSupportInner S m₁ R₁ W
    let Wf := S.ef ⁻¹' W
    ∀ (ε : ℝ), 0 ≤ ε → C_d'*ε ≤ aV1' →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Forms[T] → Layer[T,Ω]) (F₀ : Lie[T,hG] → Forms[T]),
        RetainedSupportMovedMinimiserAt (S := T) hG Wf Ω hΩ U V₀ D F₀ (C_d*ε) aV0 Cmm ∧
        RetainedSupportedInnerBackgroundAt (S := T) hG Ω U V₀ D F₀ (C_d*ε) δ βb B₆ B₆' ∧
        RetainedSupportMovedBackgroundContinuationAt (S := T) hG Wf Ω hΩ U V₀ D F₀ ε aV0 C_d C_d' ∧
        Q T Ω U V₀ D F₀ (C_d*ε)

/-- The point-32 chart is a holomorphic continuation of the supported
move because its real minima restrict to the same axial orbit. -/
theorem retained_support_moved_background_continuation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (W : Set (Fine[S])) (hW : SupportCollar S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω)
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S])
    {ε aV0 C_d C_d' Cmm : ℝ} (haV0 : 0 ≤ aV0)
    (hChart : AxialTransportData G S .mean U)
    (hChartMin : ∀ B : Rows[S], ‖B‖ < C_d*ε → (∀ c, B c ∈ G.lie) →
      ∀ X : SupportedConfig S W N, SupportedMinimalField S hG W aV0 (retainedBackgroundMovedData V₀ B) X →
      AxialTransportData G S .mean (supportedConfigValue S W X))
    (hOrbit : ∀ B : Rows[S], ‖B‖ < C_d*ε → (∀ c, B c ∈ G.lie) → ∃ α : ℝ,
      RetainedSupportedMinimalOrbitAt hG S W (retainedBackgroundMovedData V₀ B) aV0 α)
    (hMove : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ (C_d*ε) aV0 Cmm) :
    RetainedSupportMovedBackgroundContinuationAt hG W Ω hΩ U V₀ D F₀ ε aV0 C_d C_d' := by
  intro U' hU' α₀ a₄ B_H C₆ Ccf B₆ B₆' δ β d hBack
  by_cases hr : 0 < C_d*ε
  · let φ := retainedBackgroundSolution d V₀
    let V (B : Rows[S]) := AverageHolo.moveC U' (aC S • φ B)
    let w (B : Rows[S]) := principalAdmissibleTransformation S .mean U' (V B)
    let C (B : Rows[S]) := (V B).gauge (w B)
    refine retained_support_moved_continuation_eq hG hGc W Ω hΩ U V₀ D F₀ C (α := aV0) hr ?_ ?_ ?_ ?_
    · intro b B hB hLie
      exact hMove.analyticAt_link b.val.1 b.val.2 B hB hLie
    · intro b B hB hLie
      obtain ⟨hφ,_,_,_,hw,_,_,_,_,_,_⟩ := hBack.2.2 B hLie hB.le
      have hV : AnalyticAt ℂ (fun E => (V E b.val.1 b.val.2 : Mat)) B :=
        (moveC_analyticAt U' (aC S • φ B) b.val.1 b.val.2).comp_of_eq (hφ.fun_const_smul (c := aC S)) rfl
      change AnalyticAt ℂ (fun E => ((V E).gauge (w E) b.val.1 b.val.2 : Mat)) B
      simp only [Config.gauge,Units.val_mul]
      exact ((hw b.val.2).fun_mul hV).fun_mul (inv_analyticAt (hw (b.val.2+unit _ b.val.1)))
    · intro B hB hLie
      have hL (c : LBond S) : B c ∈ G.lieC := G.lie_subset_lieC (hLie c)
      obtain ⟨_,_,_,_,_,_,hAx,_,hMin,_⟩ := hMove.2.2 B hB hL
      obtain ⟨_,_,_,_,_,_,_,hAx',_,hReal',_⟩ := hBack.2.2 B hL hB.le
      let V₁ := retainedBackgroundMovedData V₀ B
      have hMin' : MinimalField S hG aV0 V₁ (C B) := (hReal' hLie).2.2.2.1
      have hMem : C B ∈ DataFibre S G V₁ ∩ {V | RegularField S hG V aV0} := ⟨hMin'.1,hMin'.2.1⟩
      have hSupport := (retained_support_regular_action S hG W hW hRM V₁ haV0 (C B) hMem).2.2.2.mp hMin'
      have hAx'' := retained_support_axial_congr W hW hRM U' U (C B) (C B) hU' rfl hAx'
      exact ⟨(hMin hLie).2.2.2,hAx,hSupport,hAx''⟩
    · intro B hB hLie U₁ U₂ V hMin₁ hAx₁ hMin₂ hAx₂
      obtain ⟨_,h⟩ := hOrbit B hB hLie
      exact h.axial_minimum_unique W hW hRM U U₁ U₂ hChart (hChartMin B hB hLie _ hMin₁) hMin₁ hMin₂ hAx₁ hAx₂
  · intro B hB _
    exact (hr ((norm_nonneg B).trans_lt hB)).elim

/-- The supported form of the continuation identity uses transport data
only for the actual real minima on the prescribed moved fibres. -/
theorem retained_support_moved_supported_background_continuation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (W : Set (Fine[S])) (hW : SupportCollar S W) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (Ω Ω' : Set (Torus[S])) (hΩ : S.IsWide Ω) (hΩ' : S.IsWide Ω')
    (U U' : Cfg[S]) (hU' : restrictSupport S W U' = restrictSupport S W U)
    (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω]) (D' : Forms[S] → Layer[S,Ω'])
    (F₀ F₀' : Lie[S,hG] → Forms[S]) {r aV0 Cmm Cmm' : ℝ}
    (hChart : AxialTransportData G S .mean U)
    (hChartMin : ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      ∀ X : SupportedConfig S W N, SupportedMinimalField S hG W aV0 (retainedBackgroundMovedData V₀ B) X →
        AxialTransportData G S .mean (supportedConfigValue S W X))
    (hOrbit : ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∃ α : ℝ,
      RetainedSupportedMinimalOrbitAt hG S W (retainedBackgroundMovedData V₀ B) aV0 α)
    (hMove : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 Cmm)
    (hMove' : RetainedSupportMovedMinimiserAt hG W Ω' hΩ' U' V₀ D' F₀' r aV0 Cmm') :
    let A := retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀
    let A' := retainedSupportMovedForm hG W Ω' hΩ' U' V₀ D' F₀'
    ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lieC) →
      restrictSupport S W (constraintChartMove S U (A B)) =
        restrictSupport S W (constraintChartMove S U' (A' B)) := by
  intro A A'
  by_cases hr : 0 < r
  · let C (B : Rows[S]) := constraintChartMove S U' (A' B)
    refine retained_support_moved_continuation_eq hG hGc W Ω hΩ U V₀ D F₀ C (α := aV0) hr ?_ ?_ ?_ ?_
    · intro b B hB hLie
      exact hMove.analyticAt_link b.val.1 b.val.2 B hB hLie
    · intro b B hB hLie
      exact hMove'.analyticAt_link b.val.1 b.val.2 B hB hLie
    · intro B hB hLie
      have hL (c : LBond S) : B c ∈ G.lieC := G.lie_subset_lieC (hLie c)
      obtain ⟨_,_,_,_,_,_,hAx,_,hMin,_⟩ := hMove.2.2 B hB hL
      obtain ⟨_,_,_,_,_,_,hAx',_,hMin',_⟩ := hMove'.2.2 B hB hL
      have hAx'' := retained_support_axial_congr W hW hRM U' U (C B) (C B) hU' rfl hAx'
      exact ⟨(hMin hLie).2.2.2,hAx,(hMin' hLie).2.2.2,hAx''⟩
    · intro B hB hLie U₁ U₂ V h₁ hAx₁ h₂ hAx₂
      obtain ⟨_,h⟩ := hOrbit B hB hLie
      exact h.axial_minimum_unique W hW hRM U U₁ U₂ hChart (hChartMin B hB hLie _ h₁) h₁ h₂ hAx₁ hAx₂
  · intro B hB _
    exact (hr ((norm_nonneg B).trans_lt hB)).elim

/-- Actual real data regularly move by the chosen pair of data scales. -/
def RetainedSupportMovedDataRegularAtScales (G : GaugeGroup N) (L : ℕ) (C_d C_d' : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    ∀ (S : SeqDom), S.L = L → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ r →
      SupportedRegularData S (S.ef ⁻¹' W) V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ C_d*ε → (∀ c, B c ∈ G.lie) →
      (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
      SupportedRegularData S (S.ef ⁻¹' W) (retainedBackgroundMovedData V₀ B) (C_d'*ε)

/-- The prescribed real moved data remain regular on the physical
support with the same constants as the regional plaquette estimate. -/
theorem retained_background_moved_supported_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 5 ≤ C ∧
    ∀ (S : SeqDom), S.L = L → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ r →
      SupportedRegularData S (S.ef ⁻¹' W) V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
    ∀ (B : Rows[S]), ‖B‖ ≤ ε → (∀ c, B c ∈ G.lie) →
      (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
      SupportedRegularData S (S.ef ⁻¹' W) (retainedBackgroundMovedData V₀ B) (C*ε) := by
  obtain ⟨r,C,hr,hC,hOn⟩ := retained_background_moved_data_regular_on G hGc L
  refine ⟨r,C,hr,hC,?_⟩
  intro T hTL hRM W hW V₀ ε hε hεr hReg hV₀ B hB hBL
  have hRegOn : RegularDataOn T W V₀ ε := by
    intro j i k x hp hCorners
    apply hReg j i k x hp
    intro a b
    let z := dataCorner T j i k x a b
    let y := SFCov.ups (hS T) T.mT T.k j z
    have hy : T.ef y = levelPoint T j z := levelPoint_ups T hp.1 z
    exact ⟨y,(by change T.ef y ∈ W; rw [hy]; exact hCorners a b),hy⟩
  obtain ⟨hG,hMoved⟩ := hOn T hTL hRM W hW V₀ ε hε hεr hRegOn hV₀ B hB hBL
  refine ⟨hG,?_⟩
  intro j i k x hp hCorners
  apply hMoved j i k x hp
  intro a b
  obtain ⟨y,hy,he⟩ := hCorners a b
  exact he ▸ hy

/-- The canonical layer data on small supported row charts are real
group data, including the scale-zero rows of the continuation. -/
theorem retained_supported_background_layer_data_group (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), S.L = L →
    (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c → LatticeKappa.IsGField G U →
      LayerConstraintRowPlaquettes S U α → ∀ d, layerData S U d ∈ G.carrier := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨ρ,hρ,hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let c := ρ/(L : ℝ)^2
  let t := ρ/(2*(L : ℝ))
  have ht : 0 < t := div_pos hρ (by positivity)
  refine ⟨c,div_pos hρ (pow_pos hLp 2),?_⟩
  intro T hTL hSize hRM U α hα hαc hU hP d
  have hT : hS T = h := by simp only [hS,hTL,h]
  have hA : (T.L : ℝ)^2*α ≤ ρ := by
    rw [hTL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 hαc
  have hTt : (T.L : ℝ)*t ≤ ρ := by
    rw [hTL]
    have h : (L : ℝ)*t = ρ/2 := by dsimp [t]; field_simp
    rw [h]; exact half_le_self hρ.le
  obtain ⟨b,hb,hLevels⟩ := hChart T hT (fun l _ => hSize l) hRM U α t hα hA hU ht.le hTt 0
    (fun _ _ => by simpa only [Pi.zero_apply,norm_zero,mul_zero] using ht) d (hP d)
  exact layerData_mem_of_chart T G hGc U hU d b _ _ _ hb hLevels

/-- The row-local real factor theorem makes the principal constraint real
on the real moved-data chart of the continuation. -/
theorem retained_supported_principal_constraint_real (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (S : SeqDom), S.L = L →
      (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ c → LatticeKappa.IsGField G U →
      LayerConstraintRowPlaquettes S U α → (∀ d, layerData S U d ∈ G.carrier) →
    ∀ B : Rows[S], ‖B‖ ≤ r → (∀ d, B d ∈ G.lie) →
      retainedBackgroundConstraint (layerData S U) B =
        constraintField S .mean (retainedBackgroundMovedData (layerData S U) B) (layerData S U) →
      ∀ d, retainedBackgroundConstraint (layerData S U) B d ∈ G.lie := by
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨c,rG,hc,_,_,hLog,hFactors⟩ := retained_layerConstraintFactors_of_row_plaquettes G hGc h hh
  let r := min 1 (c/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hc)
  refine ⟨c,r,hc,hr,?_⟩
  intro T hTL hSize hRM U α hα hαc hU hP hBase B hB hBL hSeries d
  let V₀ := layerData T U
  let V := retainedBackgroundMovedData V₀ B
  have hT : hS T = h := by simp only [hS,hTL,h]
  have hVR (e : LBond T) : V e ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (hBL e)) (hBase e)
  have hNear (e : LBond T) : ‖((V e*(V₀ e)⁻¹ : Matˣ) : Mat)-1‖ ≤ 2*r := by
    have he : V e*(V₀ e)⁻¹ = expU (Complex.I•B e) := by
      change expU (Complex.I•B e)*V₀ e*(V₀ e)⁻¹ = expU (Complex.I•B e)
      group
    have hN : ‖Complex.I•B e‖ ≤ r := by
      rw [norm_smul,Complex.norm_I,one_mul]
      exact (norm_le_pi_norm B e).trans hB
    rw [he,expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans
      ((exp_sub_one_le_two_mul' (norm_nonneg _) (hN.trans (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_left hN (by norm_num)))
  have hrC : 2*r ≤ c := by
    have h := min_le_right (1 : ℝ) (c/2)
    linarith only [h]
  obtain ⟨hSmall,hEach⟩ := hFactors T hT hSize hRM U V α (2*r) hα hαc (by positivity) hrC hU hP hVR
    (fun e _ _ => hNear e)
  obtain ⟨hV₀,hEndpoints⟩ := hEach d
  have hF p (hp : p ∈ ({d.val.2.1,T.bend d.scale d.val.2.1 d.val.2.2} : Finset (Torus[T]))) :
      constraintFactor T .mean V V₀ d.scale p ∈ G.carrier ∧
      ‖(constraintFactor T .mean V V₀ d.scale p : Mat)-1‖ ≤ 48*Real.pi*T.L*(2*r) := by
    have h : p = d.val.2.1 ∨ p = T.bend d.scale d.val.2.1 d.val.2.2 := by simpa using hp
    rcases h with rfl | rfl
    · exact ⟨(hEndpoints false).1,(hEndpoints false).2.1⟩
    · exact ⟨(hEndpoints true).1,(hEndpoints true).2.1⟩
  let Q := constraintDataQuotient T V V₀ d
  have hQ : Q ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hEndpoints false).1) (hVR d))
      (hEndpoints true).1) (G.carrier.inv_mem hV₀)
  have hQN := (constraintField_bound_of_endpointFactors T G V V₀ d (by positivity : 0 ≤ 2*r)
    (hVR d) hV₀ (hNear d) hF hSmall (fun W hW s hN hs => (hLog W hW s hN hs).2)).1
  have hLie := (hLog Q hQ rG hQN le_rfl).1
  have hd : (d.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.ac_pos.ne'
  have hscale : (Complex.I*(d.ac : ℂ))⁻¹ = (((d.ac)⁻¹ : ℝ) : ℂ)*(1/Complex.I) := by
    rw [Complex.ofReal_inv]
    field_simp [hd,Complex.I_ne_zero]
  rw [hSeries]
  change (Complex.I*(d.ac : ℂ))⁻¹ • LogM (Q : Mat) ∈ G.lie
  rw [hscale,← smul_smul]
  exact G.smul_mem_lie hLie (d.ac)⁻¹

/-- The canonical supported principal-data chart has uniform radius and
norm constant and takes real data to the same Lie-valued row chart. -/
theorem retained_supported_background_principal_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a ε₀ r Ccf : ℝ, 0 < a ∧ 0 < ε₀ ∧ 0 < r ∧ 0 < Ccf ∧
    ∀ (S : SeqDom), S.L = L →
      (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) → 2*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (U : Cfg[S]) (α ε : ℝ), 0 ≤ α → α ≤ a → 0 ≤ ε → ε ≤ ε₀ →
      LatticeKappa.IsGField G U → LayerConstraintRowPlaquettes S U α →
      RegularDataOn S W (layerData S U) ε →
      (∀ d, layerData S U d ∈ G.carrier) ∧
      RetainedBackgroundConstraintAt (layerData S U) r Ccf ∧
      ∀ B : Rows[S], ‖B‖ ≤ r → (∀ d, B d ∈ G.lie) →
        ∀ d, retainedBackgroundConstraint (layerData S U) B d ∈ G.lie := by
  obtain ⟨aLayer,haLayer,hLayer⟩ := retained_supported_background_layer_data_group G hGc L hL
  obtain ⟨aReal,rReal,haReal,hrReal,hReal⟩ := retained_supported_principal_constraint_real G hGc L hL
  obtain ⟨ε₀,rCf,Ccf,hε₀,hrCf,hCcf,hCf⟩ := retained_background_constraint_on G L hL
  let a := min aLayer aReal
  let r := min rCf rReal
  refine ⟨a,ε₀,r,Ccf,lt_min haLayer haReal,hε₀,lt_min hrCf hrReal,hCcf,?_⟩
  intro S hSL hSize hRM W hW U α ε hα hαa hε hε₀' hU hP hData
  have hV := hLayer S hSL hSize hRM U α hα (hαa.trans (min_le_left _ _)) hU hP
  obtain ⟨hChart,hSeries⟩ := hCf S hSL hRM W hW (layerData S U) ε hε hε₀' hData hV
  refine ⟨hV,⟨hChart.1,fun B hB => hChart.2.1 B (hB.trans (min_le_left _ _)),hChart.2.2⟩,?_⟩
  intro B hB hBL
  exact hReal S hSL hSize hRM U α hα (hαa.trans (min_le_right _ _)) hU hP hV
    B (hB.trans (min_le_right _ _)) hBL (hSeries B (hB.trans (min_le_left _ _)))

/-- The normalized real critical reconstruction supplies the real
principal-data phase, relative constraint, and the actual zero source. -/
theorem retained_support_moved_inner_real_from_critical (hG : G.LieInput)
    (Ω : Set (Torus[S])) (W : Set (Fine[S])) (hW : SupportCollar S W)
    (hΩW : SupportCollar S (S.ef ⁻¹' Ω)) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω])
    (F₀ F₁ : Lie[S,hG] → Forms[S]) {r r₀ Ccf α a₅ B₅ : ℝ}
    (hr : r ≤ r₀) (hCcf : 0 ≤ Ccf) (hSmall : Ccf*r ≤ a₅)
    (hChart : RetainedBackgroundConstraintAt V₀ r₀ Ccf)
    (hData : ∀ B : Rows[S], ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) → ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hBase : SupportedCriticalField S hG W (restrictSupport S W U))
    (hCritical : RetainedPlaquetteCriticalSupportedConclusion hG Ω U D F₀ F₁ α a₅ B₅) :
    let J := current (aC S) hG U
    let φ := retainedSupportedComparisonSolution hG Ω U V₀ D F₀
    retainedSecondProjectedGreen hG Ω U J J = 0 ∧
    RetainedSupportedInnerRealPhase hG Ω U V₀ D F₀ r ∧
    ∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) →
      retainedLinearisingConstraint Ω U (φ B) = retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B) := by
  intro J φ
  have hU := (retained_support_critical_iff S hG W hW hRM U).2 hBase
  have hUΩ := (retained_support_critical_iff S hG (S.ef ⁻¹' Ω) hΩW hRM U).1 hU
  have hJ := (hCritical.2.2 hUΩ).2.1
  refine ⟨hJ,?_,?_⟩
  · refine retained_supported_inner_real_phase_of_critical_reconstruction hG Ω U V₀ D F₀
      hΩW hRM hr hCcf hSmall hChart hData ?_
    intro b hb hb₅
    obtain ⟨_,hP,hLie,hGauge,_,hC,_⟩ := hCritical.1 b hb hb₅
    exact ⟨hP,hLie,hGauge,hC⟩
  · intro B hB hBL
    let b := retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B)
    have hBr := hB.trans_le hr
    have hb : ∀ c, b c ∈ G.lie := fun c => hData B hBr hBL c.val
    have hb₅ : retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₅ :=
      (retained_supported_principal_row_norm Ω V₀ hCcf hChart B hBr.le).trans
        ((mul_le_mul_of_nonneg_left hB.le hCcf).trans hSmall)
    exact (hCritical.1 b hb hb₅).2.2.2.2.1

/-- The common radius of the actual supported fixed chart, its real phase
and its selected constraint rows. -/
structure RetainedSupportMovedInnerCharts (hG : G.LieInput) (W : Set (Fine[S]))
    (Ω : Set (Torus[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]) (r t δ β B₆ B₆' : ℝ) : Prop where
  nested : RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U)
  nearby : RetainedCriticalNearbyChartAt S G U t
  inner : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ β B₆ B₆'
  phase : RetainedSupportedInnerRealPhase hG Ω U V₀ D F₀ r
  rows : RetainedSupportedInnerRowsAt hG W Ω U V₀ D F₀ r

private theorem support_moved_real_shrink (hG : G.LieInput) (W : Set (Fine[S])) (Ω : Set (Torus[S]))
    (hΩ : S.IsWide Ω) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]) {r r' aV0 : ℝ} (hr : r' ≤ r)
    (h : RetainedSupportMovedRealAt hG W Ω hΩ U V₀ D F₀ r aV0) :
    RetainedSupportMovedRealAt hG W Ω hΩ U V₀ D F₀ r' aV0 :=
  fun B hB hBL => h B (hB.trans_le hr) hBL

private theorem support_inner_background_shrink (hG : G.LieInput) (Ω : Set (Torus[S]))
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S])
    {r r' δ β B₆ B₆' : ℝ} (hr : r' ≤ r)
    (h : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ β B₆ B₆') :
    RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r' δ β B₆ B₆' :=
  ⟨h.1,fun B hBL hB => h.2 B hBL (hB.trans hr)⟩

private theorem support_moved_empty_open_ball (hG : G.LieInput) (W : Set (Fine[S]))
    (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]) {r aV0 Cmm : ℝ}
    (hr : ¬ 0 < r) (h₀ : retainedSupportedComparisonSolution hG Ω U V₀ D F₀ 0 = 0) :
    RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 Cmm := by
  have hz := retained_support_moved_form_zero hG W Ω hΩ U V₀ D F₀ h₀
  refine ⟨hz,?_,fun B hB _ => (hr ((norm_nonneg B).trans_lt hB)).elim⟩
  change principalAdmissibleTransformation S .mean U
    (AverageHolo.moveC U (aC S • retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ 0)) = _
  rw [hz,smul_zero,moveC_zero,principalAdmissibleTransformation_self]

/-- The complex estimates and prescribed rows use uniform constants
at the same physical linearising map and second fixed point. -/
theorem retained_support_moved_inner_charts_uniform_on_continuation (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧
    ∀ {α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ t Ccf : ℝ},
    0 ≤ α → α ≤ a → 0 < aG → 0 ≤ B → B ≤ B' → 0 < θ →
    0 < a₄ → 0 < a₅ → 0 ≤ C₇ → 0 < r₀ → 0 < r₁ → 0 ≤ Ccf →
    0 < retainedLinearisingRadius L c₄ κ κ' B →
    0 < retainedLinearisingRadius L c₄' κ₁ κ₁' B' →
    ∃ r δ B₆ B₆' : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ aG/8 ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ (S : SeqDom), S.L = L → (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (Ω : Set (Torus[S])) (W Z : Set (Fine[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]),
    S.IsWide Ω → LatticeKappa.IsGField G U → CriticalCurrentSupport S Z U →
    retainedLayerBonds S Ω ⊆ retainedLayerBonds S (S.ef '' W) →
    retainedLayerBonds S Ω ⊆ retainedLayerBonds S (S.ef '' Z) →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c) →
    (∀ x : Fine[S], S.ef x ∈ Ω → x ∈ Z ∧ ∀ i : Fin 4, x+unit _ i ∈ Z ∧ x-unit _ i ∈ Z) →
    (∀ x : Fine[S], S.ef x ∈ Ω → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ Z) →
    27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
    ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ γmax →
    (∀ j ≤ S.k, PlaqBoundHS U (Z ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2)) →
    RetainedGlobalGreenClaims hG Ω U aG BG →
    (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    LayerConstraintRowPlaquettes S U α → (∀ c, layerData S U c ∈ G.carrier) →
    RetainedBackgroundConstraintAt (layerData S U) r₀ Ccf →
    (∀ B : Rows[S], ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint (layerData S U) B c ∈ G.lie) →
    RetainedSupportedBackgroundFixedChart hG Ω U B θ₀ c₄ κ κ' a₄ D F₀ →
    RetainedTripleSetOperatorBounds hG Ω U
      (retainedSupportedTripleOperators hG Ω U (current (aC S) hG U)) β B' θ →
    RetainedSupportedTripleAt hG Ω U β B' θ γ c₄' κ₁ κ₁' a₅ C₇ →
    (let J := current (aC S) hG U; retainedSecondProjectedGreen hG Ω U J J = 0) →
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) →
    RetainedCriticalNearbyChartAt S G U t →
    RetainedSupportedInnerRealPhase hG Ω U (layerData S U) D F₀ r₁ →
    (∀ B : Rows[S], ‖B‖ < r₁ → (∀ c, B c ∈ G.lie) →
      retainedLinearisingConstraint Ω U (retainedSupportedComparisonSolution hG Ω U (layerData S U) D F₀ B) =
        retainedLayerRestrictL Ω (retainedBackgroundConstraint (layerData S U) B)) →
    RetainedSupportMovedInnerCharts hG W Ω U V₀ D F₀ r t δ β B₆ B₆' := by
  obtain ⟨aInner,haInner,hInner⟩ := retained_supported_inner_background_uniform hG hGc hconn L hL
  obtain ⟨εR,rData,hεR,hrData,hRow⟩ := retained_supported_inner_rows hG hGc L hL
  let a := min aInner (εR/(L : ℝ)^2)
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨a,lt_min haInner (div_pos hεR (pow_pos hLp 2)),?_⟩
  intro α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ t Ccf
    hα hαa haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  obtain ⟨rC,δ,B₆,B₆',hrC,hδ,hδG,hB₆,hB₆',hAt⟩ := hInner
    (BG := BG) (β := β) (θ₀ := θ₀) (γmax := γmax) hα (hαa.trans (min_le_left _ _))
    haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  let r := min rC (min rData (min r₁ (min r₀ (εR/(B₆+1)))))
  have hr : 0 < r := lt_min hrC (lt_min hrData (lt_min hr₁ (lt_min hr₀ (by positivity))))
  have hrC' : r ≤ rC := min_le_left _ _
  have hrData' : r ≤ rData := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁' : r ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀' : r ≤ r₀ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hSmall : B₆*r < εR := by
    have hR : r ≤ εR/(B₆+1) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h := (le_div_iff₀ (by positivity : 0 < B₆+1)).1 hR
    linarith only [h,hr]
  refine ⟨r,δ,B₆,B₆',hr,hδ,hδG,hB₆,hB₆',?_⟩
  intro S hSL hSize Ω W Z U V₀ D F₀ hΩ hU hZS hRows hRowsZ hV₀ hStep hStencil hRM hRM₂ γ hγ hγmax
    hP hGreen hBlock hRowP hBaseData hChart hData hFix hOps hTriple hJ hNested hNearby hReal hConstraint
  have hRMₛ : 2*S.L ≤ S.R*S.L^S.mM := by
    exact_mod_cast (show 2*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) from
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 27) (Nat.cast_nonneg _)).trans hRM)
  let V := layerData S U
  have hI := hAt S hSL Ω Z U V D F₀ hΩ hU hZS hRowsZ hStep hStencil hRM hRM₂ hγ hγmax
    hP hGreen hChart hData hFix hOps hTriple hJ hReal
  have hIs : RetainedSupportedInnerBackgroundAt hG Ω U V D F₀ r δ β B₆ B₆' :=
    ⟨hI.1,fun B hBL hB => hI.2 B hBL (hB.trans hrC')⟩
  have hRead (c : LBond S) (hc : c ∈ retainedLayerBonds S Ω) : V₀ c = V c := hV₀ c (hRows hc)
  have hEq := retained_supported_inner_solution_congr_base hG Ω hΩ hRMₛ U V₀ V hRead D F₀
  have hIV := (retained_supported_inner_background_congr_base hG Ω hΩ hRMₛ U V₀ V hRead D F₀ r δ β B₆ B₆').2 hIs
  have hR : RetainedSupportedInnerRealPhase hG Ω U V₀ D F₀ r := by
    unfold RetainedSupportedInnerRealPhase
    rw [hEq]
    exact fun B hB => hReal B (hB.trans_le hr₁')
  have hαR : (S.L : ℝ)^2*α ≤ εR := by
    rw [hSL,mul_comm]
    exact (le_div_iff₀ (pow_pos hLp 2)).1 (hαa.trans (min_le_right _ _))
  have hChart' : RetainedBackgroundConstraintAt V r Ccf :=
    ⟨hChart.1,fun B hB => hChart.2.1 B (hB.trans hr₀'),hChart.2.2⟩
  refine ⟨hNested,hNearby,hIV,hR,hRow S hSL hSize hRMₛ W Ω U V₀ hΩ hRows hV₀
    α hα hαR hU hBlock hRowP hBaseData D F₀ hrData' hChart' ?_⟩
  intro B hB hBL
  let A := retainedSupportedComparisonSolution hG Ω U V₀ D F₀ B
  have hAB := hIV.2 B (fun c => G.lie_subset_lieC (hBL c)) hB.le
  have hPAB : piF1 hG (S.ef ⁻¹' Ω) A = A := hAB.2.1
  have hQAB : retainedLinearisingConstraint Ω U A =
      retainedLayerRestrictL Ω (retainedBackgroundConstraint V₀ B) := by
    dsimp only [A]
    rw [hEq,hConstraint B (hB.trans_le hr₁') hBL]
    funext c
    apply retained_principal_constraint_local _ _ _ _ c.val
    · intro e he
      change expU (Complex.I•B e)*V e = expU (Complex.I•B e)*V₀ e
      rw [hRead e (retained_support_constraint_reads_inside Ω hΩ hRMₛ c.val e c.property he)]
    · intro e he
      exact (hRead e (retained_support_constraint_reads_inside Ω hΩ hRMₛ c.val e c.property he)).symm
  have hCurl : 0 ≤ landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U (D1 (aC S) U A)) :=
    landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-3) _
  have hLap : 0 ≤ landauValueNorm (fun _ => 1) (-3) (fun i => Lap (aC S) U (A i)) :=
    landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-3) _
  have hN : landauFieldNorm U (fun _ => 1) A ≤ B₆*‖B‖ := by
    have h := hAB.2.2.2.1
    change landauFieldNorm U (fun _ => 1) A+_+_ ≤ _ at h
    linarith only [hCurl,hLap,h]
  have hVal : landauValueNorm (fun _ => 1) (-1) A ≤ landauFieldNorm U (fun _ => 1) A :=
    le_max_left _ _
  exact ⟨hPAB,hQAB,((hVal.trans hN).trans (mul_le_mul_of_nonneg_left hB.le hB₆)).trans_lt hSmall⟩

/-- The canonical supported chart when the physical support also
contains every stencil read by its inner domain. -/
theorem retained_support_moved_inner_charts_uniform (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧
    ∀ {α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ t Ccf : ℝ},
    0 ≤ α → α ≤ a → 0 < aG → 0 ≤ B → B ≤ B' → 0 < θ →
    0 < a₄ → 0 < a₅ → 0 ≤ C₇ → 0 < r₀ → 0 < r₁ → 0 ≤ Ccf →
    0 < retainedLinearisingRadius L c₄ κ κ' B →
    0 < retainedLinearisingRadius L c₄' κ₁ κ₁' B' →
    ∃ r δ B₆ B₆' : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ aG/8 ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ (S : SeqDom), S.L = L → (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) →
    ∀ (Ω : Set (Torus[S])) (W : Set (Fine[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
      (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S]),
    S.IsWide Ω → LatticeKappa.IsGField G U → CriticalCurrentSupport S W U →
    retainedLayerBonds S Ω ⊆ retainedLayerBonds S (S.ef '' W) →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), V₀ c = layerData S U c) →
    (∀ x : Fine[S], S.ef x ∈ Ω → x ∈ W ∧ ∀ i : Fin 4, x+unit _ i ∈ W ∧ x-unit _ i ∈ W) →
    (∀ x : Fine[S], S.ef x ∈ Ω → ∀ z, Blocks.d1 x z ≤ 2 → z ∈ W) →
    27*(S.L : ℝ) ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 8*(S.L : ℝ)^2 ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) →
    ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ γmax →
    (∀ j ≤ S.k, PlaqBoundHS U (W ∩ S.toDomSeq.Ω j) (α*(a0 S/sp S.L S.k j)^2)) →
    RetainedGlobalGreenClaims hG Ω U aG BG →
    (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    LayerConstraintRowPlaquettes S U α → (∀ c, layerData S U c ∈ G.carrier) →
    RetainedBackgroundConstraintAt (layerData S U) r₀ Ccf →
    (∀ B : Rows[S], ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint (layerData S U) B c ∈ G.lie) →
    RetainedSupportedBackgroundFixedChart hG Ω U B θ₀ c₄ κ κ' a₄ D F₀ →
    RetainedTripleSetOperatorBounds hG Ω U
      (retainedSupportedTripleOperators hG Ω U (current (aC S) hG U)) β B' θ →
    RetainedSupportedTripleAt hG Ω U β B' θ γ c₄' κ₁ κ₁' a₅ C₇ →
    (let J := current (aC S) hG U; retainedSecondProjectedGreen hG Ω U J J = 0) →
    RetainedNestedDirichletPairData hG Ω U (current (aC S) hG U) →
    RetainedCriticalNearbyChartAt S G U t →
    RetainedSupportedInnerRealPhase hG Ω U (layerData S U) D F₀ r₁ →
    (∀ B : Rows[S], ‖B‖ < r₁ → (∀ c, B c ∈ G.lie) →
      retainedLinearisingConstraint Ω U (retainedSupportedComparisonSolution hG Ω U (layerData S U) D F₀ B) =
        retainedLayerRestrictL Ω (retainedBackgroundConstraint (layerData S U) B)) →
    RetainedSupportMovedInnerCharts hG W Ω U V₀ D F₀ r t δ β B₆ B₆' := by
  obtain ⟨a,ha,hUniform⟩ := retained_support_moved_inner_charts_uniform_on_continuation hG hGc hconn L hL
  refine ⟨a,ha,?_⟩
  intro α aG BG β B B' θ₀ θ γmax c₄ κ κ' c₄' κ₁ κ₁' a₄ a₅ C₇ r₀ r₁ t Ccf
    hα hαa haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  obtain ⟨r,δ,B₆,B₆',hr,hδ,hδG,h₆,h₆',hAt⟩ :=
    hUniform (BG := BG) (β := β) (θ₀ := θ₀) (γmax := γmax) (t := t)
      hα hαa haG hB hBB' hθ ha₄ ha₅ hC₇ hr₀ hr₁ hCcf hLin hLin'
  refine ⟨r,δ,B₆,B₆',hr,hδ,hδG,h₆,h₆',?_⟩
  intro S hSL hSize Ω W U V₀ D F₀ hΩ hU hWS hRows
  exact hAt S hSL hSize Ω W W U V₀ D F₀ hΩ hU hWS hRows hRows

/-- The background theorem at a genuine continuation, on either the
full or inner wide Dirichlet domain, with the same actual fixed maps. -/
theorem retained_support_moved_background_uniform_continued (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {r₀ t aV0 B₆ : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t) (haV0 : 0 < aV0) (hB₆ : 0 ≤ B₆) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧
    ∀ (S : SeqDom), S.L = L → (∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l) →
      5*S.L ≤ S.R*S.L^S.mM →
    ∀ (W : Set (Fine[S])) (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω),
      SupportCollar S W → S.ef ⁻¹' Ω ⊆ W →
    ∀ (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω])
      (F₀ : Lie[S,hG] → Forms[S]) (δ βb B₆' : ℝ),
      LatticeKappa.IsGField G U → SupportedRegularField S hG W (restrictSupport S W U) r →
      RetainedSupportMovedInnerCharts hG W Ω U V₀ D F₀ r₀ t δ βb B₆ B₆' →
      (∀ B : Rows[S], ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∃ α : ℝ,
        RetainedSupportedMinimalOrbitAt hG S W (retainedBackgroundMovedData V₀ B) aV0 α) →
      RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆' ∧
        RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 (B₆+50) := by
  obtain ⟨cGauge,cLayer,hGauge,hLayer,hMove⟩ := retained_support_moved_minimiser_of_inner_orbit_continued hG hGc L hL
  obtain ⟨r,hr,hr' ,hrG,hrL,hSizeR,hJoin⟩ :=
    retained_support_moved_real_join_continued hG hGc hconn L hL hr₀ ht hB₆ haV0 hGauge hLayer
  refine ⟨r,hr,hr',?_⟩
  intro S hSL hSize hRM W Ω hΩ hW hΩW U V₀ D F₀ δ βb B₆' hU hReg d hOrbit
  obtain ⟨hIn,hReal⟩ := hJoin S hSL hRM W Ω hΩ hW U V₀ D F₀ δ βb B₆' hU hReg
    d.nearby d.inner d.phase d.rows
  refine ⟨hIn,hMove S hSL hSize hRM W hW Ω hΩ hΩW U V₀ r aV0 r δ βb B₆ B₆'
    hr.le (by rwa [hSL]) hrL hU hReg hr hB₆ hSizeR D F₀ d.nested hIn hReal ?_⟩
  intro B hB hBL V Q hD hR hC
  obtain ⟨_,h⟩ := hOrbit B hB hBL
  exact h.minimum_of_critical Q hD hR hC

/-- On the full domain the prescribed move is entirely the inner
solution, so the comparison uses its actual single-row derivatives. -/
theorem retained_support_full_comparison_background (hG : G.LieInput) (W : Set (Fine[S]))
    (Ω : Set (Torus[S])) (hΩ : S.IsWide Ω) (hFull : S.ef '' W ⊆ Ω)
    (U : Cfg[S]) (V₀ : LBond S → Matˣ) (D : Forms[S] → Layer[S,Ω]) (F₀ : Lie[S,hG] → Forms[S])
    {r δ βb B₆ B₆' aV0 Cmm : ℝ} (hr : 0 < r)
    (hInner : RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F₀ r δ βb B₆ B₆')
    (hMove : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V₀ D F₀ r aV0 Cmm) :
    RetainedComparisonBackgroundAt hG W Ω U V₀ D F₀ aV0 (r/2) δ βb B₆ B₆' := by
  let φ := retainedSupportedComparisonSolution hG Ω U V₀ D F₀
  have hEq := retained_support_moved_form_full_domain hG W Ω hΩ hFull U V₀ D F₀
  refine ⟨hInner.1,?_⟩
  intro B hBL hB
  have hB' : ‖B‖ < r := hB.trans_lt (half_lt_self hr)
  have h := hInner.2 B hBL hB'.le
  refine ⟨h.1,?_,?_⟩
  · intro c b hb
    classical
    let E := Pi.single (M := fun _ : LBond S => Mat) c b
    have hOff (d : LBond S) (hd : d ≠ c) : E d = 0 := by simp only [E,Pi.single_eq_of_ne hd]
    have hE (d : LBond S) : E d ∈ G.lieC := by
      by_cases hd : d = c
      · subst d
        simpa only [E,Pi.single_eq_same] using hb
      · rw [hOff d hd]
        exact (G.lieCSubmodule hG).zero_mem
    change RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖E‖ (fderiv ℂ φ B E)
    exact h.2.2.2.2 c E hE hOff
  · intro hBR
    obtain ⟨_,_,_,_,_,_,hAx,_,hMin,_⟩ := hMove.2.2 B hB' hBL
    have hM := (hMin hBR).2.2.2
    change InAxialGauge S .mean U (constraintChartMove S U (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B)) at hAx
    change SupportedMinimalField S hG W aV0 (retainedBackgroundMovedData V₀ B)
      (restrictSupport S W (constraintChartMove S U (retainedSupportMovedForm hG W Ω hΩ U V₀ D F₀ B))) at hM
    rw [hEq] at hM hAx
    exact ⟨hM,hAx⟩

/-- The same moved-minimiser assembly retains a property of its actual
chosen inner chart. -/
theorem retained_support_moved_minimiser_uniform_of_charts_with (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L m₁ R₁ R₂ : ℕ}
    (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (hR₂ : 5*L ≤ R₂)
    (Q : RetainedSupportInnerChartProperty hG)
    (hQmono : ∀ T Ω U V₀ D F₀ {r r' : ℝ}, r' ≤ r → Q T Ω U V₀ D F₀ r → Q T Ω U V₀ D F₀ r')
    {aV0 aV1 B₃ C_d C_d' βb δMax : ℝ}
    (haV0 : 0 < aV0) (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃) (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d')
    {r₀ t δ B₆ B₆' εCharts ϱ : ℝ}
    (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hδMax : δ ≤ δMax)
    (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆') (hεCharts : 0 < εCharts)
    (hOrbit : ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₂ ≤ S.R →
      10*S.L^S.mM < S.L^S.mT → ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε))
    (hCharts : ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L*R₂*S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
      let Ω := retainedSupportInner S m₁ R₁ W
      let Wf := S.ef ⁻¹' W
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ εCharts →
      ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
        (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
        SupportedRegularField T hG Wf U₀ (B₃*ε) → SupportedMinimalField T hG Wf aV0 V₀ U₀ →
        ∃ (D : Forms[T] → Layer[T,Ω]) (F₀ : Lie[T,hG] → Forms[T]),
          T.IsWide Ω ∧ RetainedSupportMovedInnerCharts (S := T) hG Wf Ω (supportedConfigValue T Wf U₀)
            V₀ D F₀ r₀ t δ βb B₆ B₆' ∧
          Q T Ω (supportedConfigValue T Wf U₀) V₀ D F₀ r₀) :
    RetainedSupportMovedMinimiserUniformTheoremWith hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax Q := by
  obtain ⟨g,l,hg,hl,hMove⟩ := retained_support_moved_minimiser_of_inner_orbit hG hGc L hL
  obtain ⟨r,hr,hr₀',hrG,hrL,hrSize,hJoin⟩ :=
    retained_support_moved_real_join hG hGc hconn L hL hr₀ ht hB₆ haV0 hg hl
  obtain ⟨rData,C,hData,hC,hDataMove⟩ := retained_background_moved_supported_regular G hGc L
  let h := (L-1)/2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cAx,hcAx,hAxial⟩ := retained_support_axial_chart G hG hGc h hh
  have hLp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCd : 0 < C_d := zero_lt_one.trans_le hC_d
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 5).trans_le hC
  have hB₃' : 0 < B₃ := zero_lt_one.trans_le hB₃
  let cap₀ := min εCharts (min (r/(B₃+C_d)) (min (rData/C_d) (aV1/(C*C_d))))
  let cap := min cap₀ (cAx/((L : ℝ)^2*B₃*C*C_d))
  have hcap₀ : 0 < cap₀ := lt_min hεCharts (lt_min (div_pos hr (add_pos hB₃' hCd))
    (lt_min (div_pos hData hCd) (div_pos haV1 (mul_pos hC₀ hCd))))
  have hcap : 0 < cap := lt_min hcap₀ (div_pos hcAx (by positivity))
  let aV1' := min aV1 (C_d'*cap)
  refine ⟨aV1',B₆+50,B₆,B₆',δ,ϱ,lt_min haV1 (mul_pos hC_d' hcap),min_le_left _ _,
    hB₆,hB₆',le_add_of_nonneg_right (by norm_num),hδ,hδMax,?_⟩
  intro S hSL hm hMesh hR hSep hTorus W hW T Ω Wf ε hε hεCut V₀ U₀ hV₀ hVData hMin U
  have hεCap : ε ≤ cap :=
    le_of_mul_le_mul_left ((hεCut.trans (min_le_right _ _))) hC_d'
  have hεCap₀ : ε ≤ cap₀ := hεCap.trans (min_le_left _ _)
  have hεCharts' : ε ≤ εCharts := hεCap₀.trans (min_le_left _ _)
  have hεr := (le_div_iff₀ (add_pos hB₃' hCd)).1
    (hεCap₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hBε : B₃*ε ≤ r := by nlinarith only [hεr,mul_nonneg hCd.le hε]
  have hCdε : C_d*ε ≤ r := by nlinarith only [hεr,mul_nonneg hB₃'.le hε]
  have hEdata : C_d*ε ≤ rData := by
    have h := (le_div_iff₀ hCd).1 (hεCap₀.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    simpa only [mul_comm] using h
  have hEorb : C*(C_d*ε) ≤ aV1 := by
    have h := (le_div_iff₀ (mul_pos hC₀ hCd)).1 (hεCap₀.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [h]
  have hTL : T.L = L := hSL
  have hAxE : (T.L : ℝ)^2*(B₃*(C*(C_d*ε))) ≤ cAx := by
    have hR : ε ≤ cAx/((L : ℝ)^2*B₃*C*C_d) := hεCap.trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < (L : ℝ)^2*B₃*C*C_d)).1 hR
    rw [hTL]
    linarith only [h]
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hMesh
  have hRM₅ : 5*T.L ≤ T.R*T.L^T.mM := by
    have h := ((hTL.symm ▸ hR₂).trans hTR : 5*T.L ≤ T.R)
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hRM₂ : 2*T.L ≤ T.R*T.L^T.mM := (Nat.mul_le_mul_right T.L (by decide : 2 ≤ 5)).trans hRM₅
  have hWT : RetainedSupportWideCollar T m₁ R₂ W := hW
  have hLarge : 10*T.L^T.mM < T.L^T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hTorus
  have hCdEnlarge : ε ≤ C*(C_d*ε) :=
    (le_mul_of_one_le_left hε hC_d).trans
      (le_mul_of_one_le_left (mul_nonneg hCd.le hε) (by linarith only [hC]))
  have hBaseOrbit := hOrbit T hTL rfl hTR hLarge W hWT V₀ ε hε (hCdEnlarge.trans hEorb) hV₀ hVData
  have hCritical : SupportedCriticalField T hG Wf U₀ := by
    obtain ⟨X,_,_,_,h⟩ := hBaseOrbit
    exact h U₀ hMin
  have hReg : SupportedRegularField T hG Wf U₀ (B₃*ε) :=
    hBaseOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn)
      U₀ hMin.1 hMin.2.1 hCritical
  obtain ⟨D,F₀,hΩ,d,hExtra⟩ := hCharts S hSL hm hMesh hR hSep hTorus W hW ε hε hεCharts'
    V₀ U₀ hV₀ hVData hReg hMin
  have hΩW : T.ef ⁻¹' Ω ⊆ Wf := fun _ hx => retained_support_inner_subset S m₁ R₁ W hx
  have hWideW : T.IsWide W := by
    rcases hΩ with hEq | hWide
    · left
      exact Set.eq_univ_of_univ_subset fun _ hx => (retained_support_inner_subset S m₁ R₁ W) (hEq.symm ▸ hx)
    · right
      exact fun z hz => (retained_support_inner_subset S m₁ R₁ W) (hWide z hz)
  have hCollar : SupportCollar T Wf := by
    intro x y hy hx
    exact retained_support_wide_contains T hWideW (T.ef x) y hy
      (hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos T.Lpos 1).le))
  have hSize := CoreLean.SFBounds.hn_of_mM T (show 2 ≤ T.mM from hm₁)
  have hRegR := retained_supported_regularField_mono hG T Wf U₀ hBε hReg
  obtain ⟨hIn,hReal⟩ := hJoin T hTL hRM₅ Wf Ω hΩ hCollar U₀ V₀ D F₀ δ βb B₆'
    hRegR d.nearby d.inner d.phase d.rows
  have hMovOrbit (B : Rows[T]) (hB : ‖B‖ < C_d*ε) (hBL : ∀ c, B c ∈ G.lie) :
      RetainedSupportedMinimalOrbitAt hG T Wf (retainedBackgroundMovedData V₀ B) aV0 (B₃*(C*(C_d*ε))) := by
    have hεCd : ε ≤ C_d*ε := le_mul_of_one_le_left hε hC_d
    have hReg' : SupportedRegularData T Wf V₀ (C_d*ε) :=
      fun j i k x hp hx => (hVData j i k x hp hx).trans hεCd
    obtain ⟨hV,hRegB⟩ := hDataMove T hTL hRM₂ W hWideW V₀ (C_d*ε)
      (mul_nonneg hCd.le hε) hEdata hReg' hV₀ B hB.le hBL
    exact hOrbit T hTL rfl hTR hLarge W hWT _ _ (by positivity) hEorb hV hRegB
  have hReal' := support_moved_real_shrink (S := T) hG Wf Ω hΩ U V₀ D F₀ hCdε hReal
  have hIn' := support_inner_background_shrink (S := T) hG Ω U V₀ D F₀ hCdε hIn
  have hGrow : (B₆+50)*(C_d*ε) ≤ min (g/4) l :=
    (mul_le_mul_of_nonneg_left hCdε (by positivity)).trans hrSize
  have hMove' := hMove T hTL hSize hRM₅ Wf hCollar Ω hΩ hΩW U₀ V₀ r aV0 (C_d*ε)
    δ βb B₆ B₆' hr.le (by rwa [hTL]) hrL hRegR
  have hMinCert (B : Rows[T]) (hB : ‖B‖ < C_d*ε) (hBL : ∀ c, B c ∈ G.lie)
      (Q : SupportedConfig T Wf N) (hD : Q ∈ SupportedDataFibre T Wf (retainedBackgroundMovedData V₀ B))
      (hR : SupportedRegularField T hG Wf Q aV0) (hC : SupportedCriticalField T hG Wf Q) :
      SupportedMinimalField T hG Wf aV0 (retainedBackgroundMovedData V₀ B) Q :=
    (hMovOrbit B hB hBL).minimum_of_critical Q hD hR hC
  have hTS : hS T = h := by simp only [hS,hTL,h]
  have hAx₀ : (T.L : ℝ)^2*(B₃*ε) ≤ cAx := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCdEnlarge hB₃'.le) (sq_nonneg (T.L : ℝ))).trans hAxE
  have hAx : AxialTransportData G T .mean U :=
    hAxial T hTS hRM₂ Wf hCollar U₀ (B₃*ε) (mul_nonneg hB₃'.le hε) hAx₀ hReg
  have hAxMin (B : Rows[T]) (hB : ‖B‖ < C_d*ε) (hBL : ∀ c, B c ∈ G.lie)
      (X : SupportedConfig T Wf N) (hX : SupportedMinimalField T hG Wf aV0 (retainedBackgroundMovedData V₀ B) X) :
      AxialTransportData G T .mean (supportedConfigValue T Wf X) := by
    obtain ⟨X₀,hReg₀,_,hRep,hCrit⟩ := hMovOrbit B hB hBL
    obtain ⟨u,hu,hFix,hEq⟩ := (hRep X).mp ⟨hX.1,hX.2.1,hCrit X hX⟩
    have hChart₀ := hAxial T hTS hRM₂ Wf hCollar X₀ _ (by positivity) hAxE hReg₀
    rw [hEq,supportedConfigValue_gauge_of_fixes_determining T Wf hCollar hRM₂ X₀ u hFix]
    exact hChart₀.gauge u hu
  have hOut : RetainedSupportMovedMinimiserAt (S := T) hG Wf Ω hΩ U V₀ D F₀ (C_d*ε) aV0 (B₆+50) := by
    by_cases hpos : 0 < C_d*ε
    · exact hMove' hpos hB₆ hGrow D F₀ d.nested hIn' hReal' hMinCert
    · exact support_moved_empty_open_ball (S := T) hG Wf Ω hΩ U V₀ D F₀ hpos hIn.1
  exact ⟨hΩ,D,F₀,hOut,hIn',
    retained_support_moved_background_continuation (S := T) hG hGc Wf hCollar hRM₂ Ω hΩ
      U V₀ D F₀ haV0.le hAx hAxMin (fun B hB hBL => ⟨_,hMovOrbit B hB hBL⟩) hOut,
    hQmono T Ω U V₀ D F₀ (hCdε.trans hr₀') hExtra⟩

/-- Assemble the uniform supported background from the normalized
physical inner charts and the supported minimal orbit. -/
theorem retained_support_moved_minimiser_uniform_of_charts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {L m₁ R₁ R₂ : ℕ}
    (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (hR₂ : 5*L ≤ R₂)
    {aV0 aV1 B₃ C_d C_d' βb δMax : ℝ}
    (haV0 : 0 < aV0) (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃) (hC_d : 1 ≤ C_d) (hC_d' : 0 < C_d')
    {r₀ t δ B₆ B₆' εCharts ϱ : ℝ}
    (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hδMax : δ ≤ δMax)
    (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆') (hεCharts : 0 < εCharts)
    (hOrbit : ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₂ ≤ S.R →
      10*S.L^S.mM < S.L^S.mT → ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      ∀ (V : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 → (∀ c, V c ∈ G.carrier) →
        SupportedRegularData S (S.ef ⁻¹' W) V ε →
          RetainedSupportedMinimalOrbitAt hG S (S.ef ⁻¹' W) V aV0 (B₃*ε))
    (hCharts : ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L*R₂*S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R*S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
      ∀ W : Set (Torus[S]), RetainedSupportWideCollar S m₁ R₂ W →
      let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
      let Ω := retainedSupportInner S m₁ R₁ W
      let Wf := S.ef ⁻¹' W
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ εCharts →
      ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
        (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
        SupportedRegularField T hG Wf U₀ (B₃*ε) → SupportedMinimalField T hG Wf aV0 V₀ U₀ →
        ∃ (D : Forms[T] → Layer[T,Ω]) (F₀ : Lie[T,hG] → Forms[T]),
          T.IsWide Ω ∧ RetainedSupportMovedInnerCharts (S := T) hG Wf Ω (supportedConfigValue T Wf U₀)
            V₀ D F₀ r₀ t δ βb B₆ B₆') :
    RetainedSupportMovedMinimiserUniformTheorem hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax := by
  obtain ⟨aV1',Cmm,B₆,B₆',δ,ϱ,haV1',hCap,hB₆,hB₆',hCmm,hδ,hδMax,hAt⟩ :=
    retained_support_moved_minimiser_uniform_of_charts_with hG hGc hconn hL hm₁ hR₂
      (fun _ _ _ _ _ _ _ => True) (by intros; trivial)
      haV0 haV1 hB₃ hC_d hC_d' hr₀ ht hδ hδMax hB₆ hB₆' hεCharts hOrbit (by
        intro S hSL hm hMesh hR hSep hTor W hW T Ω Wf ε hε hε' V₀ U₀ hV₀ hVData hReg hMin
        obtain ⟨D,F₀,hΩ,hChart⟩ := hCharts S hSL hm hMesh hR hSep hTor W hW ε hε hε'
          V₀ U₀ hV₀ hVData hReg hMin
        exact ⟨D,F₀,hΩ,hChart,True.intro⟩)
  refine ⟨aV1',Cmm,B₆,B₆',δ,ϱ,haV1',hCap,hB₆,hB₆',hCmm,hδ,hδMax,?_⟩
  intro S hSL hm hMesh hR hSep hTor W hW T Ω Wf ε hε hε' V₀ U₀ hV₀ hVData hReg hMin U
  obtain ⟨hΩ,D,F₀,hMove,hInner,hContinuation,_⟩ :=
    hAt S hSL hm hMesh hR hSep hTor W hW ε hε hε' V₀ U₀ hV₀ hVData hMin
  exact ⟨hΩ,D,F₀,hMove,hInner,hContinuation⟩

end

end CoreLean.RetainedVariational
