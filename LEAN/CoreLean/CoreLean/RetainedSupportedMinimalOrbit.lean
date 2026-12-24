module

public import CoreLean.RetainedPlaquetteFieldsUniform
public import CoreLean.RetainedSupportedPlaquetteFields
public import CoreLean.RetainedCriticalSupportedZeroUniform
public import CoreLean.RetainedSupportedOrbitProvider
public import CoreLean.RetainedSupportedOrbitComparisonProvider
public import CoreLean.RetainedSupportedMinimalOrbitTorus

@[expose] public section

/-! The real supported minimiser from the common point-36 charts. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

private theorem supported_minimiser_collar_mono (S : SeqDom) (m₁ : ℕ) {r R : ℕ} (hr : r ≤ R)
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m₁ R W) :
    RetainedSupportWideCollar S m₁ r W := by
  intro x hx y hy
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ R by exact_mod_cast hr) (by positivity : 0 ≤ (S.L : ℝ)^m₁))
    (Lattices.sp_pos (k := S.k) S.Lpos 1).le
  exact h.trans_lt (hW x hx y hy)

/-- The supported physical charts give the support and torus minimiser
theorems on their common grid, including all covering conclusions. -/
theorem retained_supported_minimal_orbit_from_plaquette_fields_with_selection (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (m₁ R₁ : ℕ) (hm₁ : 2 ≤ m₁) (hR₁ : 21 * R.L ≤ R₁)
    (ϱs cBox BBox : ℝ) (hcBox : 0 < cBox)
    (hBox : RetainedBoxGaugeTheorem hG R.L m₁ R₁)
    (hRegular : RetainedSupportedCriticalRegularTheorem hG R.L m₁ R₁)
    (hP36 : RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox)
    (Rzero : ℕ) (cZero aZero rReal : ℝ) (hcZero : 0 < cZero) (haZero : 0 < aZero) (hrReal : 0 < rReal)
    (hZero : RetainedSupportedZeroSliceTheorem hG R.L m₁ R₁ Rzero cZero aZero rReal) :
    ∃ c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ,
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedSupportedOrbitSelection hG R.L m₁ R₁ := by
  let L := R.L
  have hL := R.three_le_L
  have hh : 1 ≤ hS R := by unfold hS; omega
  obtain ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hFields⟩ := hP36
  obtain ⟨c₄, _, _, hc₄, _, _, _⟩ := retained_nearby_critical_of_critical_solution_data G hGc hG hconn L hL
  obtain ⟨cb, CJ, hcb, _, hCJ, _⟩ := retained_critical_current hG hGc L hL
  obtain ⟨_, _, C, _, _, _, _, _, _, _, _⟩ := constraintRemainderRowBounds_of_level_data (N := N) (hS R) hh
  let C₃ := max 1 C
  have hC₃ : 0 < C₃ := zero_lt_one.trans_le (le_max_left _ _)
  let Cpf := retainedPlaquetteCoefficient L R₁ BBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  obtain ⟨Rstep, cStep, Kstep, hcStep, hKstep, hStep⟩ :=
    retained_supported_orbit_step_provider hG hGc hconn L m₁ R₁ hL hm₁ ϱs cBox BBox hcBox
      ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hFields⟩
  obtain ⟨Rcomp, cComp, hcComp, hCompare⟩ :=
    retained_supported_orbit_comparison_provider hG hGc hconn L m₁ R₁ hL hm₁ ϱs cBox BBox hcBox
      ⟨c₅, B₂, a₄, B_H, C₆, a₅, B₅, hc₅, hB₂, ha₄, hBH, hC₆, ha₅, hB₅, hFields⟩
      Rzero cZero aZero rReal hcZero haZero hrReal hZero
  let Rmin := max Rstep Rcomp
  let cCompare := min cStep cComp
  have hAssembly := retained_supported_minimal_orbit_of_physical_providers_on_grid_with_selection hG hGc hconn
    L m₁ R₁ hL R.L_odd hm₁ hR₁ (ρs := ϱs) (B_H := B_H) (B₂ := B₂)
    hc₄ hcBox hCpf hc₅ ha₅ hcb hCJ hB₅ hC₃ ha₄ hBox hRegular
    Rmin cStep cStep cCompare Kstep hcStep hcStep (lt_min hcStep hcComp) hKstep
  obtain ⟨hSupported, hSelection⟩ := hAssembly
    (fun S hSL hSm hRs hWalk W hW α δ aV0 hα _ hδ _ haV0 ha _ hSize =>
      hStep S hSL hSm ((le_max_left _ _).trans hRs) hWalk W
        (supported_minimiser_collar_mono S m₁ (le_max_left _ _) W hW)
        α δ aV0 hα hδ haV0 (ha.trans (min_le_left _ _)) hSize)
    (fun S hSL hSm hRs hWalk W hW V _ aV0 haV0 ha =>
      hCompare S hSL hSm ((le_max_right _ _).trans hRs) hWalk W
        (supported_minimiser_collar_mono S m₁ (le_max_right _ _) W hW) V aV0 haV0
        (ha.trans (min_le_right _ _)))
  exact ⟨c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃, hSupported, retained_supported_minimal_orbit_to_torus hG (by omega) hSupported, hSelection⟩


theorem retained_supported_minimal_orbit_from_plaquette_fields (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (m₁ R₁ : ℕ) (hm₁ : 2 ≤ m₁) (hR₁ : 21 * R.L ≤ R₁)
    (ϱs cBox BBox : ℝ) (hcBox : 0 < cBox)
    (hBox : RetainedBoxGaugeTheorem hG R.L m₁ R₁)
    (hRegular : RetainedSupportedCriticalRegularTheorem hG R.L m₁ R₁)
    (hP36 : RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox)
    (Rzero : ℕ) (cZero aZero rReal : ℝ) (hcZero : 0 < cZero) (haZero : 0 < aZero) (hrReal : 0 < rReal)
    (hZero : RetainedSupportedZeroSliceTheorem hG R.L m₁ R₁ Rzero cZero aZero rReal) :
    ∃ c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ,
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI := by
  obtain ⟨c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃, hSupported, hTorus, _⟩ :=
    retained_supported_minimal_orbit_from_plaquette_fields_with_selection R hG hGc hconn m₁ R₁ hm₁ hR₁
      ϱs cBox BBox hcBox hBox hRegular hP36 Rzero cZero aZero rReal hcZero haZero hrReal hZero
  exact ⟨c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃, hSupported, hTorus⟩

/-- The selected physical grid supplies both the supported and torus
minimiser once its exact plaquette fields and zero slice are selected together. -/
theorem retained_supported_minimal_orbit_from_common_grid (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (m₁ R₁ : ℕ) (hm₁ : 2 ≤ m₁) (hR₁ : 21 * R.L ≤ R₁)
    (ϱs cBox BBox : ℝ) (hcBox : 0 < cBox) (hBBox : 0 ≤ BBox)
    (hBox : RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox)
    (hRegular : RetainedSupportedCriticalRegularTheorem hG R.L m₁ R₁)
    (hP36 : RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox)
    (ρZero cZero aZero rReal : ℝ) (hcZero : 0 < cZero) (haZero : 0 < aZero) (hrReal : 0 < rReal)
    (hZero : RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal) :
    ∃ c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ,
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI := by
  obtain ⟨Rzero, hSlice⟩ := retained_supported_zero_slice_on_grid hG R.L m₁ R₁
    R.three_le_L hm₁ ρZero cZero aZero rReal hZero
  exact retained_supported_minimal_orbit_from_plaquette_fields R hG hGc hconn m₁ R₁ hm₁ hR₁ ϱs cBox BBox hcBox
    (fun _ _ _ => ⟨cBox, BBox, hcBox, hBBox, hBox⟩) hRegular hP36 Rzero cZero aZero rReal
    hcZero haZero hrReal hSlice


/-- The common physical critical provider selects the grid only once.
The supported and torus minimiser theorems use its actual Landau and zero-slice data. -/
theorem retained_supported_minimal_orbit_of_critical_provider (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ)
    (hCritical : ∀ m ≥ mMin, RetainedPlaquetteCriticalProviderWith hG R.L m
      (fun m₁ R₁ => ∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal)) :
    ∃ (m₁ R₁ : ℕ) (ϱs cBox BBox c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox ∧
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI := by
  obtain ⟨mReg, hRegular⟩ := retained_supported_critical_regular_at_least R hG hGc hconn
  let m := max mMin mReg
  obtain ⟨m₁, R₁, ϱs, cBox, BBox, hm₁, hm₂, hR₁, _, hcBox, hBBox, hBox, hZero, hP36⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn m
      (fun m₁ R₁ => ∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal)
      (fun l hl => hCritical l ((le_max_left _ _).trans hl))
  obtain ⟨ρZero, cZero, aZero, rReal, hcZero, haZero, hrReal, hOn⟩ := hZero
  obtain ⟨c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃, hSupported, hTorus⟩ :=
    retained_supported_minimal_orbit_from_common_grid R hG hGc hconn m₁ R₁ hm₂ hR₁ ϱs cBox BBox hcBox hBBox
      hBox (hRegular m₁ R₁ ((le_max_right _ _).trans hm₁)) hP36 ρZero cZero aZero rReal hcZero haZero hrReal hOn
  exact ⟨m₁, R₁, ϱs, cBox, BBox, c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    (le_max_left _ _).trans hm₁, hm₂, hR₁, hcBox, hBBox, hBox, hP36, hSupported, hTorus⟩


/-- The physical supported minimiser, together with its torus counterpart
at the common constants of the reference and Landau estimates. -/
theorem retained_supported_minimal_orbit_with_selection (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ := 0) :
    ∃ (m₁ R₁ : ℕ) (ϱs cBox BBox c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox ∧
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedSupportedOrbitSelection hG R.L m₁ R₁ := by
  obtain ⟨mReg, hRegular⟩ := retained_supported_critical_regular_at_least R hG hGc hconn
  let m := max mMin mReg
  obtain ⟨m₁, R₁, ϱs, cBox, BBox, hm₁, hm₂, hR₁, _, hcBox, hBBox, hBox, hP36,
    Rzero, cZero, aZero, rReal, hcZero, haZero, hrReal, hZero⟩ :=
    retained_plaquette_fields_with_zero_slice R hG hGc hconn m
  obtain ⟨c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃, hSupported, hTorus, hSelection⟩ :=
    retained_supported_minimal_orbit_from_plaquette_fields_with_selection R hG hGc hconn m₁ R₁ hm₂ hR₁ ϱs cBox BBox hcBox
      (fun _ _ _ => ⟨cBox, BBox, hcBox, hBBox, hBox⟩) (hRegular m₁ R₁ ((le_max_right _ _).trans hm₁))
      hP36 Rzero cZero aZero rReal hcZero haZero hrReal hZero
  exact ⟨m₁, R₁, ϱs, cBox, BBox, c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    (le_max_left _ _).trans hm₁, hm₂, hR₁, hcBox, hBBox, hBox, hP36, hSupported, hTorus, hSelection⟩


theorem retained_supported_minimal_orbit (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (mMin : ℕ := 0) :
    ∃ (m₁ R₁ : ℕ) (ϱs cBox BBox c₄ Cpf c₅ a₅ cb CJ B₅ C₃ : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ϱs cBox BBox ∧
      RetainedSupportedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI ∧
      RetainedMinimalOrbitTheorem hG R.L m₁ R₁ ϱs c₄ cBox Cpf c₅ a₅ cb CJ B₅ C₃ InteriorSchauder.CI := by
  obtain ⟨m₁, R₁, ϱs, cBox, BBox, c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    hm₁, hm₂, hR₁, hcBox, hBBox, hBox, hP36, hSupported, hTorus, _⟩ :=
    retained_supported_minimal_orbit_with_selection R hG hGc hconn mMin
  exact ⟨m₁, R₁, ϱs, cBox, BBox, c₄, Cpf, c₅, a₅, cb, CJ, B₅, C₃,
    hm₁, hm₂, hR₁, hcBox, hBBox, hBox, hP36, hSupported, hTorus⟩


end

end CoreLean.RetainedVariational