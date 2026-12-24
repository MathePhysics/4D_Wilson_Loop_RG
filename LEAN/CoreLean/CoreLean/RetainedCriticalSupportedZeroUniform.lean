module

public import CoreLean.RetainedCriticalSupportedZeroReference
public import CoreLean.RetainedSupportedCriticalCurrent

@[expose] public section

/-! Uniform zero-slice comparison on the inner domain of a supported orbit. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages WalkLocal RetainedGauge SupportCont
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The zero slice supplied by the actual pointwise reference packet on
its selected grid and Dirichlet domain. -/
def RetainedSupportedZeroSliceOnDomain (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρ c a₄ rReal : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 16 ≤ ellT S.L S.mT → 10 * S.L ^ m₁ < S.L ^ S.mT →
    ∀ Ω : Set (Torus[S]), S.IsWide Ω → SupportCollar S (S.ef ⁻¹' Ω) →
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x) →
    ∀ Z : Set (Fine[S]), RetainedBaseNeighbourhood S m₁ R₁ Ω Z →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, SupportCont.BondOf Z i x → U i x ∈ G.carrier) →
      RetainedBaseFieldBounds hG Z U α →
      let V := retainedBaseGaugeExtension Z U
      SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω) V) →
      RetainedSupportedZeroSliceAt hG Ω V a₄ rReal

/-- The inner support has the grid, local continuation, and stationarity
required by the uniform zero-slice comparison. -/
theorem retained_supported_zero_slice_on_grid (hG : G.LieInput)
    (L m₁ R₁ : ℕ) (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁) (ρ c a₄ rReal : ℝ)
    (hOn : RetainedSupportedZeroSliceOnDomain hG L m₁ R₁ ρ c a₄ rReal) :
    ∃ Rzero : ℕ, RetainedSupportedZeroSliceTheorem hG L m₁ R₁ Rzero c a₄ rReal := by
  obtain ⟨r, hr⟩ := exists_nat_ge ρ
  let Rzero := max r (L * (20 + 5 * R₁) + 6)
  refine ⟨Rzero, ?_⟩
  intro S hSL hSm hRS hWalk W hW U α hα hαc hReg hCritical
  let Z := S.ef ⁻¹' W
  let Ω := retainedSupportInner S m₁ R₁ W
  have hRgeom : S.L * (20 + 5 * R₁) + 6 ≤ Rzero := by rw [hSL]; exact le_max_right _ _
  have hRprod : Rzero ≤ S.R * S.L ^ S.mM :=
    hRS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h := Nat.mul_le_mul_left S.L (show 2 ≤ 20 + 5 * R₁ by omega)
    rw [Nat.mul_comm S.L 2] at h
    exact h.trans (((Nat.le_add_right _ _).trans hRgeom).trans hRprod)
  have hρ : ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    hr.trans (by exact_mod_cast (le_max_left r _).trans hRprod)
  have hTor : (16 : ℝ) ≤ ellT S.L S.mT := by
    have hPos : 0 < S.L ^ S.mM := pow_pos S.Lpos _
    have h := (show 8 ≤ S.L ^ S.mT by omega)
    have h' : (8 : ℝ) ≤ (S.L : ℝ)^S.mT := by exact_mod_cast h
    unfold ellT
    linarith only [h']
  have hWalk' : 10 * S.L ^ m₁ < S.L ^ S.mT := by rwa [← hSm]
  have hLpow : (4 : ℝ) < (S.L : ℝ)^m₁ := by
    have hL' : (3 : ℝ) ≤ S.L := by rw [hSL]; exact_mod_cast hL
    have h := (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hL' 2).trans
      (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hm₁)
    norm_num at h
    linarith only [h]
  have hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m₁ * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h := mul_le_mul_of_nonneg_right
      (show (S.L : ℝ) * (20 + 5 * (R₁ : ℝ)) ≤ S.R by
        have he := hRgeom.trans hRS
        exact_mod_cast (show S.L * (20 + 5 * R₁) ≤ S.R by omega))
      (show 0 ≤ (S.L : ℝ)^m₁ by positivity)
    rw [Nat.cast_mul, hSm, Nat.cast_pow]
    convert h using 1
    ring
  have hWide : S.IsWide Ω := retained_support_inner_wide S m₁ R₁ Rzero (by omega) hRgeom W hW
  have hΩCollar : SupportCollar S (S.ef ⁻¹' Ω) := fun x y hy hx =>
    retained_nested_wide_margin Ω hWide y hy _ hx
  have hWCollar : SupportCollar S Z := retained_support_test_collar S m₁ Rzero hW (by omega)
  have hNbd := retained_support_inner_neighbourhood_of_spacing S m₁ R₁ Rzero
    (mul_lt_mul_of_pos_right hLpow (a0_pos S)) hRgeom hSep W hW
  have heM : sM S 0 = (S.L : ℝ)^m₁ * a0 S := by
    change ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0 = _
    rw [hSm, Nat.cast_pow, show sp S.L S.k 0 = a0 S by simp [sp, a0]]
  have hGrid : ∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧ Ω = ⋃ x ∈ C, cell (sM S 0) x := by
    rw [heM]
    exact retained_support_inner_grid S m₁ R₁ W
  let F := supportedConfigValue S Z U
  have hF := supportedConfigValue_isGField S G Z U hReg.1
  have hCritF : CriticalField S hG F := by
    apply (retained_support_critical_iff S hG Z hWCollar hRM F).mpr
    simpa only [F, support_config_restrict] using hCritical
  have hCritΩ := (retained_support_critical_iff S hG (S.ef ⁻¹' Ω) hΩCollar hRM F).mp hCritF
  have hCanon : retainedBaseGaugeExtension Z F = F := by
    funext i x
    by_cases hx : x ∈ Z ∧ x + unit _ i ∈ Z
    · exact ite_eq_left hx
    · have hb : (i, x) ∉ supportBondSet S Z := hx
      simp only [retainedBaseGaugeExtension, F, supportedConfigValue, ite_eq_right hx, dite_eq_right hb]
  have h := hOn S hSL hSm hρ hTor hWalk' Ω hWide hΩCollar hGrid Z hNbd F α hα.le hαc
    (fun i x _ => hF i x) hReg.2
  rw [hCanon] at h
  exact h hCritΩ

end

end CoreLean.RetainedVariational