module

public import CoreLean.RetainedSupportContinuedBackgroundOfGrid
public import CoreLean.RetainedSupportCutoffs
public import CoreLean.RetainedSupportGaugeCriticalScale
public import CoreLean.RetainedSupportInnerBackgroundOfGrid
public import CoreLean.RetainedSupportMovedClosedChart

@[expose] public section

/-! The variational problem on a physical support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The physical support theorem on the selected grid, using the same
data scales for the supplied continuation and the inner-domain construction. -/
structure RetainedVariationalProblemOnSupportAt (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ βb : ℝ) : Prop where
  core : RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃
  rawGaugeCritical : RetainedSupportGaugeCriticalAtRawScale hG L m₁ R₁ R₂ ρ
  background : ∃ C_d C_d' δMax Ccf : ℝ, 1 ≤ C_d ∧ 1 + 4 * C_d ≤ C_d' ∧ 0 < δMax ∧ 0 < Ccf ∧
    RetainedSupportMovedDataRegularAtScales G L C_d C_d' ∧
    RetainedSupportContinuedBackgroundAtScales hG L m₁ R₁ R₂ aV0 aV1 C_d C_d' βb ∧
    RetainedSupportMovedMinimiserUniformTheoremWith hG L m₁ R₁ R₂ aV0 aV1 B₃ C_d C_d' βb δMax
      (RetainedSupportInnerPrincipalReconstruction hG Ccf) ∧
    RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 C_d C_d' βb δMax
      (RetainedSupportInnerPrincipalReconstruction hG Ccf)

/-- The actual supported orbit, covering and both background constructions
use the one selected operator grid and the same data scales. -/
theorem retained_support (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {βd : ℝ} (hβd : 0 < βd) (hβd' : βd < 1) (mMin : ℕ := 0) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R₁ ≤ R₂ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedVariationalProblemOnSupportAt hG R.L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ ((1 + βd) / 2) := by
  let βb := (1 + βd) / 2
  have hβb : 0 < βb := by dsimp only [βb]; linarith only [hβd]
  have hβb' : βb < 1 := by dsimp only [βb]; linarith only [hβd']
  obtain ⟨mReg, hReg⟩ := retained_supported_critical_regular_at_least R hG hGc hconn
  let m := max mMin mReg
  obtain ⟨m₁, R₁, ρ, cBox, BBox, hm, hm₂, hR₁, _, hcBox, hBBox, hBox, ⟨hZero, hBackground⟩, hP36⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn m
      (fun m₁ R₁ =>
        (∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
          RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) ∧
        RetainedSupportedCriticalBackgroundOnGrid hG R.L m₁ R₁ (β := βb))
      (fun q _ => retained_critical_supported_uniform_with_zero_slice_and_background_at_exponent R hG hGc hconn q hβb hβb')
  obtain ⟨ρZero,cZero,aZero,rReal,hcZero,haZero,hrReal,hZeroAt⟩ := hZero
  obtain ⟨Rzero,hZeroUniform⟩ := retained_supported_zero_slice_on_grid hG R.L m₁ R₁
    R.three_le_L hm₂ ρZero cZero aZero rReal hZeroAt
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hSelection⟩ := retained_supported_minimal_orbit_from_plaquette_fields_with_selection
    R hG hGc hconn m₁ R₁ hm₂ hR₁ ρ cBox BBox hcBox (fun _ _ _ => ⟨cBox,BBox,hcBox,hBBox,hBox⟩)
    (hReg m₁ R₁ ((le_max_right _ _).trans hm)) hP36 Rzero cZero aZero rReal hcZero haZero hrReal hZeroUniform
  have hBgGrid :=
    retained_supported_moved_background_on_critical_grid_with_reconstruction_at_exponent R hG hGc hconn hm₂ hR₁ hBackground
  obtain ⟨a,ε₀,ha,hε₀,hCharts⟩ :=
    retained_support_continued_charts_of_moved_background_grid hG R.L m₁ R₁ hBgGrid
  obtain ⟨R₂,aV0,aV1,B₃,hR₁₂,hGeometry,haV0,haV1,hB₃,hBase,hData,hAllowance,hCore,hFinish⟩ :=
    retained_support_at_selected_background_caps hG hGc hconn R.L m₁ R₁ R.three_le_L hm₂ ρ cBox BBox hP36
      hSelection (βb := βb) a ε₀ ha hε₀
  have hR₂ : 5 * R.L ≤ R₂ := (by omega : 5 * R.L ≤ R₁).trans hR₁₂
  have hContinued := hFinish (hCharts R₂ hR₁₂ hR₂ aV0 aV1 B₃ hBase hData)
  obtain ⟨C_d,C_d',hCd,hCd',hMovedData,hContinuedAt⟩ := hContinued.continuedBackground
  obtain ⟨Ccf,hCcf,hInnerCharts⟩ :=
    retained_support_inner_principal_reconstruction_of_grid hG R.L m₁ R₁ R.three_le_L hR₁ hBgGrid
  obtain ⟨δMax,hδMax,hInner⟩ :=
    retained_support_moved_minimiser_from_background_grid_with hG hGc hconn (C_d := C_d) (C_d' := C_d')
      R.three_le_L hm₂ hR₁₂ hGeometry (RetainedSupportInnerPrincipalReconstruction hG Ccf)
      (retained_support_inner_principal_reconstruction_mono hG Ccf)
      haV0 haV1 hB₃ hCd (by linarith only [hCd,hCd'])
      (fun S hSL hSM hSR hWalk W hW V ε hε hε₁ hV hData =>
        (hCore.minimalOrbit S hSL hSM hSR hWalk W hW V hV ε hε hε₁ hData).orbit hG S W)
      hInnerCharts
  have hCd₀ : 0 < C_d := zero_lt_one.trans_le hCd
  have hCd'₀ : 0 < C_d' := by linarith only [hCd,hCd']
  have hR₂₂ : 2 * R.L ≤ R₂ := by omega
  have hClosed := retained_support_moved_closed_chart hG hR₂₂ hCd₀ hCd'₀
    (RetainedSupportInnerPrincipalReconstruction hG Ccf) hMovedData hInner
  have hRaw := retained_support_gauge_critical_at_raw_scale hG R.L m₁ R₁ R₂ R.Lpos
    ρ cBox BBox hcBox hCore.continuedLandauCritical
  exact ⟨m₁,R₁,R₂,ρ,cBox,BBox,aV0,aV1,B₃,(le_max_left _ _).trans hm,hm₂,hR₁,hR₁₂,hGeometry,
    haV0,haV1,hB₃,hAllowance,hCore,hRaw,⟨C_d,C_d',δMax,Ccf,hCd,hCd',hδMax,hCcf,hMovedData,hContinuedAt,hInner,hClosed⟩⟩

/-- The full-domain conclusions are available separately at the same grid
and cutoffs as the inner-domain theorem. -/
theorem retained_support_with_continuation (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {βd : ℝ} (hβd : 0 < βd) (hβd' : βd < 1) (mMin : ℕ := 0) :
    ∃ (m₁ R₁ R₂ : ℕ) (ρ cBox BBox aV0 aV1 B₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ R₁ ≤ R₂ ∧ R.L * (20 + 5 * R₁) + 6 ≤ R₂ ∧
      0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 2 * B₃ * aV1 ≤ aV0 ∧
      RetainedSupportTheoremWithContinuation hG R.L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ ((1 + βd) / 2) := by
  obtain ⟨m₁,R₁,R₂,ρ,cBox,BBox,aV0,aV1,B₃,hm,hm₂,hR₁,hR₁₂,hGeom,haV0,haV1,hB₃,hAllow,h⟩ :=
    retained_support R hG hGc hconn hβd hβd' mMin
  obtain ⟨C_d,C_d',_,_,hCd,hCd',_,_,hMoved,hContinued,_,_⟩ := h.background
  exact ⟨m₁,R₁,R₂,ρ,cBox,BBox,aV0,aV1,B₃,hm,hm₂,hR₁,hR₁₂,hGeom,haV0,haV1,hB₃,hAllow,
    ⟨h.core,⟨C_d,C_d',hCd,hCd',hMoved,hContinued⟩⟩⟩

end

end CoreLean.RetainedVariational

