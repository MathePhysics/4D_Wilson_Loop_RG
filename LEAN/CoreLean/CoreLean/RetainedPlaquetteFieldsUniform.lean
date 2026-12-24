module

public import CoreLean.RetainedCriticalSupportedUniform

@[expose] public section

/-! Uniform Landau and critical plaquette fields on the torus and on supports. -/

namespace CoreLean.RetainedVariational

open Lattices WalkLocal
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The plaquette-fields lemma for both the torus and a continued support,
with a common box grid chosen above a prescribed lower bound. -/
theorem retained_plaquette_fields (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (mMin : ℕ) :
    ∃ (m₁ R₁ : ℕ) (ρ cBox BBox : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < ρ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ρ cBox BBox :=
  retained_plaquette_fields_of_critical_provider R hG hGc hconn mMin
    (fun m _ => retained_critical_supported_uniform R hG hGc hconn m)

/-- The plaquette fields and the strict supported action comparison use
the same selected box grid. -/
theorem retained_plaquette_fields_with_zero_slice (R : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (mMin : ℕ) :
    ∃ (m₁ R₁ : ℕ) (ρ cBox BBox : ℝ),
      mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * R.L ≤ R₁ ∧ 0 < ρ ∧ 0 < cBox ∧ 0 ≤ BBox ∧
      RetainedBaseBoxGaugeAt hG R.L m₁ R₁ cBox BBox ∧
      RetainedPlaquetteFieldsTheorem hG R.L m₁ R₁ ρ cBox BBox ∧
      ∃ (Rzero : ℕ) (cZero aZero rReal : ℝ), 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
        RetainedSupportedZeroSliceTheorem hG R.L m₁ R₁ Rzero cZero aZero rReal := by
  let onGrid (m₁ R₁ : ℕ) : Prop :=
    ∃ ρZero cZero aZero rReal : ℝ, 0 < cZero ∧ 0 < aZero ∧ 0 < rReal ∧
      RetainedSupportedZeroSliceOnDomain hG R.L m₁ R₁ ρZero cZero aZero rReal
  obtain ⟨m₁,R₁,ρ,cBox,BBox,hmMin,hm₁,hR₁,hρ,hcBox,hBBox,hBox,hOn,hFields⟩ :=
    retained_plaquette_fields_of_critical_provider_with R hG hGc hconn mMin onGrid
      (fun m _ => retained_critical_supported_uniform_with_zero_slice R hG hGc hconn m)
  obtain ⟨ρZero,cZero,aZero,rReal,hcZero,haZero,hrReal,hZero⟩ := hOn
  obtain ⟨Rzero,hZeroUniform⟩ :=
    retained_supported_zero_slice_on_grid hG R.L m₁ R₁ R.three_le_L hm₁ ρZero cZero aZero rReal hZero
  exact ⟨m₁,R₁,ρ,cBox,BBox,hmMin,hm₁,hR₁,hρ,hcBox,hBBox,hBox,hFields,Rzero,cZero,aZero,rReal,
    hcZero,haZero,hrReal,hZeroUniform⟩

end CoreLean.RetainedVariational
