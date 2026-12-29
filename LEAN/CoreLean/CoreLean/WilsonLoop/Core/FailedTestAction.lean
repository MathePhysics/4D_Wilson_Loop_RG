module

public import CoreLean.WilsonLoop.Core.ComponentConfigurations
public import CoreLean.WilsonLoop.Core.DeviationTestAction

/-!
# The action of the configurations of a component at the failed tests

A failed test of the plaquettes or of the deviation at a cube `□'` of `𝗌_{n+1}` in a component `𝒳` of
the new region of large fields costs a multiple of `ϑ_n²`: every configuration of the set `𝒦_𝒳`
of `def:component-factor` has this action near `□'`, up to the summands of the gauge fixing near
`□'` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:component-configurations`(iii) and the
part "the failed tests of the plaquettes and of the deviation" of the proof of
`lem:step-component-factor`).

## Main statements

* `CoreLean.WilsonLoop.Label.sub_le_regionAction_add_of_mem_componentConfigs`: a lower bound of the
  action of a background on the torus near a failed test holds, with a small loss, for every
  configuration of `𝒦_𝒳`.  It is used for the tests of the plaquettes (`FailedPlaquetteTest`) and for
  those of the deviation (`FailedDeviationTest`).

## References

* Core, `lem:component-configurations`, `lem:plaquette-test-action`, `lem:deviation-test-action`,
  `lem:step-component-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- The radius `⌊¾ M R_{n+1} a_{n+1}⌋` about a cube of `𝗌_{n+1}` within which the action at a failed
test is counted. -/
def failedTestRadius (C : CubeSystem) (n : ℕ) : ℕ :=
  3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) / 4

/-- The points within `¾ M R_{n+1} a_{n+1}` of a cube of `𝗌_{n+1}`. -/
def failedTestNbhd (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  siteNbhd ((C.s (n + 1) hk).unionSites {c}) (failedTestRadius C n)

theorem four_mul_failedTestRadius_le :
    4 * failedTestRadius C n ≤ 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) :=
  Nat.mul_div_le _ _

theorem failedTestNbhd_subset_deviationHull (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    failedTestNbhd hk c ⊆ deviationHull hk c := by
  refine siteNbhd_mono subset_rfl ?_
  have h1 := four_mul_failedTestRadius_le (C := C) (n := n)
  have e : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by ring
  rw [e]
  omega

/-- The points within `4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of `□'` have a distance of
`¼ M R_{n+1} a_{n+1}` from the points outside the neighbourhood of `□'`. -/
theorem mem_failedTestNbhd_of_dinf_le {hk : n < C.k} {c : (C.s (n + 1) hk).Idx} (hR : 50 ≤ C.R (n + 1))
    {x y z : Site C.size} (hz : z ∈ (C.s (n + 1) hk).sites c)
    (hyz : dinf y z ≤ 4 * (C.m (n + 1) hk).side + (C.pi (n + 1) hk).side)
    (hxy : 4 * dinf x y ≤ C.M * C.R (n + 1) * C.L ^ (n + 1)) : x ∈ failedTestNbhd hk c := by
  refine mem_siteNbhd.2 ⟨z, by rwa [unionSites_singleton], ?_⟩
  have h1 := dinf_triangle x y z
  have hM : 9 * C.M₂ ≤ C.M := by
    have h2 : C.L ^ (C.eM₂ + 2) ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos C.eM₂_add_two_le
    have h3 : 3 ^ 2 ≤ C.L ^ 2 := Nat.pow_le_pow_left C.three_le_L 2
    calc 9 * C.M₂ ≤ C.L ^ 2 * C.L ^ C.eM₂ := Nat.mul_le_mul_right _ h3
      _ = C.L ^ (C.eM₂ + 2) := by ring
      _ ≤ _ := h2
  have h4 : 9 * (C.m (n + 1) hk).side ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    rw [CubeSystem.m_side]
    calc 9 * (C.M₂ * C.R (n + 1) * C.L ^ (n + 1)) = 9 * C.M₂ * (C.R (n + 1) * C.L ^ (n + 1)) := by ring
      _ ≤ C.M * (C.R (n + 1) * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hM
      _ = _ := by ring
  have h5 : 50 * (C.pi (n + 1) hk).side ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := by
    rw [C.pi_side]
    calc 50 * (C.M * C.L ^ (n + 1)) ≤ C.R (n + 1) * (C.M * C.L ^ (n + 1)) := Nat.mul_le_mul_right _ hR
      _ = _ := by ring
  unfold failedTestRadius
  omega

/-- `□'^{∼4}` lies in the neighbourhood of `□'`. -/
theorem cubeSupport_subset_failedTestNbhd {hk : n < C.k} (c : (C.s (n + 1) hk).Idx)
    (hR : 50 ≤ C.R (n + 1)) : cubeSupport C (n + 1) hk c 4 ⊆ failedTestNbhd hk c := by
  intro x hx
  have hd : x ∈ deviationDomain hk c := subset_unionSites_meeting _ hx
  obtain ⟨z, hz, hxz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hd
  exact mem_failedTestNbhd_of_dinf_le hR hz hxz (by rw [dinf_self]; exact Nat.zero_le _)

/-- **The neighbourhood `N` of `lem:deviation-test-action` lies in that of `□'`** for a radius
`r_𝖰 + 3 ≤ ¼ L M R_{n+1}`. -/
theorem deviationNbhd_subset_failedTestNbhd {hk : n < C.k} (c : (C.s (n + 1) hk).Idx)
    (hR : 50 ≤ C.R (n + 1)) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales e he R) {ρ : ℝ}
    (hρ : 4 * (ρ + 3) ≤ (C.L * C.M * C.R (n + 1) : ℕ)) :
    D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ ⊆
      failedTestNbhd hk c := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := D.exists_d1_le_of_mem_deviationNbhd hx
  obtain ⟨z, hz, hyz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hy
  refine mem_failedTestNbhd_of_dinf_le hR hz hyz ?_
  have h1 : (dinf x y : ℝ) ≤ d1 x y := by exact_mod_cast dinf_le_d1 x y
  have h2 : (0 : ℝ) ≤ (C.L : ℝ) ^ n := by positivity
  have h3 := mul_le_mul_of_nonneg_right hρ h2
  have h4 : (4 * dinf x y : ℝ) ≤ (C.L * C.M * C.R (n + 1) : ℕ) * (C.L : ℝ) ^ n := by
    linarith only [h1, hxy, h3]
  have h5 : 4 * dinf x y ≤ C.L * C.M * C.R (n + 1) * C.L ^ n := by exact_mod_cast h4
  exact h5.trans_eq (by ring)

namespace Label

variable [NeZero N] [CompactSpace G.carrier] {κ : DensityConstants C G} {hk : n < C.k}
  {ℓ : Label C (n + 1)} {c : (C.s (n + 1) hk).Idx} {a : ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k}
  {V : Data G C.toScales} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **The action at a failed test** (Core, `lem:component-configurations`(iii)): let `U₁` be the background, on the torus, of data `V₁` which are regular with the constant
`a₁` and equal `V_n` near `□'`.  If `U₁` satisfies the lower bound `m` of
`lem:plaquette-test-action` or `lem:deviation-test-action` with the plaquettes and the points of the gauge fixing in a set `T`
which lies within `¾ M R_{n+1} a_{n+1}` of `□'`, then every configuration of `𝒦_X` satisfies it there
with the loss of `abs_regionAction_sub_le_of_mem_componentConfigs`. -/
theorem sub_le_regionAction_add_of_mem_componentConfigs {c₀ Cα δ a₁ : ℝ}
    (H : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ)
    (hK : κ.minimiser.IsMinimalOrbit κ.hr κ.hG) (h𝔱 : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG)
    (ha : 0 ≤ a) (haa : a ≤ a₁) (hac : a₁ ≤ c₀)
    {D₁ : DomainSeq C.toScales C.eM C.eM_le_mT 27} (hfit : κ.minimiser.Fits D₁)
    (hD₁ : deviationHull hk c ⊆ D₁.Ω n) (hD₁' : Disjoint (deviationHull hk c) (D₁.Ω (n + 1)))
    {V₁ : Data G C.toScales} (hV₁ : IsRegularData κ.hr D₁ univ V₁ a₁)
    (hVV₁ : ∀ b ∈ C.bondsWithin n hk.le (deviationHull hk c), V₁ n b.1 b.2 = V n b.1 b.2)
    {U₁ : SupportField G (univ : Finset (Site C.size))}
    (hU₁ : IsMinimal κ.hr D₁ univ κ.hG κ.a₀v V₁ U₁) (hax₁ : D₁.IsAxialGaugeOn univ κ.𝔱 κ.hr V₁ U₁)
    (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a V)
    (hLR : 96 ≤ C.L * C.R (n + 1)) {T : Finset (Site C.size)} (hT : T ⊆ failedTestNbhd hk c)
    {m g : ℝ} (hm : m ≤ regionAction 1 (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig + g) :
    m - 2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * a₁ ^ 2 *
        Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ)) ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig + g := by
  have hsub : plaquettesBasedIn T ⊆ plaquettesBasedIn (failedTestNbhd hk c) := fun p hp ↦
    mem_filter.2 ⟨(mem_filter.1 hp).1, hT (mem_filter.1 hp).2⟩
  have h1 := (abs_le.1 (abs_regionAction_sub_le_of_mem_componentConfigs H hK h𝔱 ha haa hac hfit hD₁ hD₁'
    hV₁ hVV₁ hU₁ hax₁ hHX hHn hHn' hU hLR four_mul_failedTestRadius_le hsub)).1
  have h2 : regionAction (fun _ ↦ 1) (plaquettesBasedIn T) U.toConfig ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig :=
    regionAction_le_of_subset hsub (fun _ _ ↦ zero_le_one) U.isGaugeField_toConfig
  have h3 : regionAction 1 (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig =
      regionAction (fun _ ↦ 1) (plaquettesBasedIn T) (U₁.extend V₁.background).toConfig := rfl
  linarith only [h1, h2, hm, h3]

end Label

end CoreLean.WilsonLoop

end

end
