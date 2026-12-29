module

public import CoreLean.WilsonLoop.Core.FailedTestBackground

/-!
# The action of a component at a failed test of the deviation

Every configuration of the set `𝒦_X` of a component, together with the summands of the gauge fixing
near the cube, has at a failed test of the deviation an action of nearly `γ₀ ϑ_n²/(8N)`, at every
value of the fields outside the component (Core, `lem:component-configurations`(iii), and the proof
of `lem:step-component-factor`).

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsDeviationActionBound`: the conclusion of
  `lem:deviation-test-action` at given numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isDeviationActionBound`: such numbers exist.
* `CoreLean.WilsonLoop.Label.mul_sq_sub_le_regionAction_add_gaugeFixingFunction`: the action at a
  failed test of the deviation.

## Implementation notes

* The background of `lem:deviation-test-action` is that of the extension of `V_n` from the cubes
  near the test (`exists_deviationTestSetting`), not that of the term
  (`continuum_limit/FINDINGS.md`, F649).

## References

* Core, `lem:deviation-test-action`, `lem:component-configurations`, `lem:step-component-factor`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

/-- The radius `r_𝖰` of `lem:deviation-test-action` (`eq:deviation-radius`). -/
def testRadius (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) (γ₀ C₄ a : ℝ)
    {C : CubeSystem} (H : HistoryTests C G) (n : ℕ) : ℝ :=
  deviationRadius N Q.δ₂ C₄ γ₀ (deviationBondCount L C.M (C.R (n + 1))) (deviationBStar N L K.B₃ a)
    (H.ϑ n).toReal

/-- **The conclusion of `lem:deviation-test-action`** at the numbers `γ₀`, `C₄`, for data regular
with the constant `2a` and the block size `L^{eM}`:
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n²/(8N)` in the setting of the lemma. -/
def IsDeviationActionBound (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Q : LocalisedBackgroundConstants) (γ₀ C₄ a : ℝ) (eM : ℕ) : Prop :=
  ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
    {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
    {U' : SupportField G (univ : Finset (Site C.size))}, C.eM = eM →
    H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' →
    γ₀ / (8 * N) * (H.ϑ n).toReal ^ 2 ≤
      regionAction 1 (plaquettesBasedIn (D.deviationNbhd n hk.le
        (C.bondsMeeting n hk.le (deviationDomain hk c)) (K.testRadius Q γ₀ C₄ a H n)))
        (U'.extend V'.background).toConfig +
      H.𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ hk P Q' (D.deviationNbhd n hk.le
        (C.bondsMeeting n hk.le (deviationDomain hk c)) (K.testRadius Q γ₀ C₄ a H n))) Vn

/-- **The numbers of `lem:deviation-test-action` exist**
(`exists_mul_sq_le_regionAction_add_gaugeFixingFunction`). -/
theorem exists_isDeviationActionBound [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ γ₀ > 0, ∃ Mc : ℕ, ∀ (βb : ℝ) (Kd : BackgroundFieldNumbers) (Mc' : ℕ),
      Kd.IsTorusBackgroundField hG L βb Mc' → ∀ (K : MinimiserConstants G r L)
      (Q : LocalisedBackgroundConstants), Q.δ₂ ≤ Kd.δ₂ →
      ∃ C₄, 0 ≤ C₄ ∧ ∀ eM : ℕ, Mc ≤ L ^ eM → Mc' ≤ L ^ eM → ∃ T : DeviationThresholds,
      ∀ a, DeviationActionConstants K Q T a → K.IsDeviationActionBound hr hG Q γ₀ C₄ a eM := by
  obtain ⟨γ₀, hγ₀, Mc, h⟩ := exists_mul_sq_le_regionAction_add_gaugeFixingFunction hr hG hL
  refine ⟨γ₀, hγ₀, Mc, fun βb Kd Mc' hKd K Q hQ ↦ ?_⟩
  obtain ⟨C₄, hC₄, h⟩ := h βb Kd Mc' hKd K Q hQ
  refine ⟨C₄, hC₄, fun eM h1 h2 ↦ ?_⟩
  obtain ⟨T, hT⟩ := h eM h1 h2
  exact ⟨T, fun a ha _ _ _ _ _ _ _ _ _ _ _ _ _ heM hS ↦ hT a ha heM hS⟩

end MinimiserConstants

namespace Label

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- The summands of the gauge fixing at points in the two layers of cubes about `□'` read the field
there. -/
theorem gaugeFixingFunction_eq_of_eqOn_failedTestBox (𝔱 : TransportRule G C.toScales)
    {c : (C.s (n + 1) hk).Idx} {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn ((C.cells n hk.le).pointsIn (failedTestBox hk c)) V V')
    {P₀ : Finset (C.cells (n + 1) hk).Idx}
    (hP₀ : ∀ y ∈ P₀, (C.cells (n + 1) hk).centre y ∈ failedTestBox hk c) :
    𝔱.gaugeFixingFunction n hk P₀ V = 𝔱.gaugeFixingFunction n hk P₀ V' := by
  refine 𝔱.gaugeFixingFunction_congr _ fun z hz ↦ 𝔱.transport_congr n hk V V' z fun b hb ↦ h b ?_
  have hy := hP₀ _ (Scales.mem_offCentrePoints.1 hz).1
  have hbl : ∀ x : Site (C.cellNum n), parent (C.cells n hk.le) (C.cells (n + 1) hk) x =
      parent (C.cells n hk.le) (C.cells (n + 1) hk) z →
      (C.cells n hk.le).centre x ∈ failedTestBox hk c := fun x hx ↦ by
    rw [failedTestBox, mem_unionSites] at hy ⊢
    rwa [← parent_cubeOf (C.cells_side_dvd_r hk),
      cubeOf_centre_eq_parent (Scales.cells_side_dvd_cells _ hk n.le_succ) x, hx,
      ← cubeOf_centre_eq_parent (C.cells_side_dvd_r hk)]
  obtain ⟨h2, h3⟩ := mem_bondsIn.1 hb
  exact mem_bondsIn.2 ⟨mem_pointsIn.2 (hbl _ (mem_children.1 h2)),
    mem_pointsIn.2 (hbl _ (mem_children.1 h3))⟩

variable {κ : DensityConstants C G} {ℓ : Label C (n + 1)} {a₀ : ℝ}
  {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} {V : Data G C.toScales} {X : Finset (C.pi (n + 1) hk).Idx}

/-- **The action at a failed test of the deviation** (Core, `lem:component-configurations`(iii) for
`□' ∈ 𝖰`): let the deviation test of `□' ∈ 𝖰` fail at `V_n`, let the plaquettes of `V_n` in the two
layers of cubes of `𝗋_{n+1}` about `□'` be at most `η`, with `30 LMR_{n+1} √N η ≤ a`, and let the cutoff
of the axial gauge not vanish there.  Then every configuration of `𝒦_X` has within
`¾ M R_{n+1} a_{n+1}` of `□'`, with the summands of the gauge fixing there, an action of at least
`γ₀ ϑ_n²/(8N) - C_𝒦 (LMR_{n+1})⁴ (2a)² e^{-δLMR_{n+1}}`.  No condition is made on the fields away
from `□'`. -/
theorem mul_sq_sub_le_regionAction_add_gaugeFixingFunction [ConnectedSpace G.carrier] {c₀ Cα δ : ℝ}
    (hcmp : κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ)
    {Q : LocalisedBackgroundConstants} {γ₀ C₄ a : ℝ}
    (hbd : κ.minimiser.IsDeviationActionBound κ.hr κ.hG Q γ₀ C₄ a C.eM)
    (hS : κ.historyTests.MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc)
    (hQ : κ.minimiser.IsLocalisedBackgroundConstants κ.hr κ.hG κ.eMc Q)
    (h𝔱 : κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG) {ℓ' : Label C n}
    {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hD₃ : Q' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ'.D₃ hk P)) (hc : c ∈ Q')
    (hdev : 2 * κ.ϑ n < κ.historyTests.deviation n hk c (V n))
    (htop : κ.cubeTest.test (n + 1) hk c (stepAverage C.toScales κ.hr n hk (V n)) ≠ ⊤)
    (hε : 0 < (κ.ε n).toReal)
    (hax : ∀ y ∈ ℓ'.gaugePointsOff hk P (ℓ'.newΩ hk P Q'),
      (C.cells (n + 1) hk).centre y ∈ failedTestBox hk c →
        κ.𝔱.axialCutoff n hk (κ.ε n).toReal {y} (V n) ≠ 0)
    (hR : 50 ≤ C.R (n + 1)) (hLR : 96 ≤ C.L * C.R (n + 1))
    (hsum : summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ)) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : C.PlaqSmallOn n hk.le (failedTestBox hk c) η (V n))
    (ha : 30 * (C.L * C.M * C.R (n + 1) : ℕ) * (Real.sqrt N * η) ≤ a) (ha₀ : 0 ≤ a₀)
    (ha₀a : a₀ ≤ 2 * a) (hac : 2 * a ≤ c₀)
    (hεa : 4 * (κ.ε n).toReal ≤
      100 * (C.L : ℝ) ^ 2 * κ.minimiser.B₃ * deviationEps C.L κ.minimiser.B₃ a)
    (hcube : Q.K₃ * Q.ρ (κ.minimiser.B₃ * deviationEps C.L κ.minimiser.B₃ a)
      ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤ (κ.ϑ n).toReal)
    (hrad : 4 * (κ.minimiser.testRadius Q γ₀ C₄ a κ.historyTests n + 3) ≤
      (C.L * C.M * C.R (n + 1) : ℕ))
    (hHX : deviationHull hk c ⊆ (C.pi (n + 1) hk).unionSites X)
    (hHn : deviationHull hk c ⊆ ℓ.Ω n) (hHn' : Disjoint (deviationHull hk c) (ℓ.Ω (n + 1)))
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ a₀ V) :
    γ₀ / (8 * N) * (κ.ϑ n).toReal ^ 2 -
        2592 * Cα * (κ.minimiser.B₃ + Cα) * ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * (2 * a) ^ 2 *
          Real.exp (-δ * (C.L * C.M * C.R (n + 1) : ℕ)) ≤
      regionAction (fun _ ↦ 1) (plaquettesBasedIn (failedTestNbhd hk c)) U.toConfig +
        κ.𝔱.gaugeFixingFunction n hk (gaugePointsIn ℓ' hk P Q' (failedTestNbhd hk c)) (V n) := by
  have hca := hcmp.2.1
  obtain ⟨V', hV', hset⟩ := exists_deviationTestSetting hS hQ h𝔱 hD₃ hc hdev htop hε hax hR hsum hη
    hsmall ha (hac.trans hca) hεa hcube
  have hNT := deviationNbhd_subset_failedTestNbhd c hR
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT 27 n hk.le) hrad
  have hHT := deviationHull_subset_failedTestBox hk c
  have h1 := hbd rfl hset
  refine (sub_le_regionAction_add_of_mem_componentConfigs hcmp hS.isMinimalOrbit h𝔱 ha₀ ha₀a hac
    hset.fits (hset.hull_subset n le_rfl) (hset.disjoint_hull (n + 1) n.lt_succ_self)
    hset.isRegularData (fun b hb ↦ ?_) hset.isMinimal hset.isAxialGaugeOn hHX hHn hHn' hU hLR hNT
    h1).trans (add_le_add_right ?_ _)
  · obtain ⟨h2, h3⟩ := Scales.mem_bondsWithin.1 hb
    rw [Data.ofLayer_same]
    exact hV' b (mem_bondsIn.2 ⟨mem_pointsIn.2 (hHT h2), mem_pointsIn.2 (hHT h3)⟩)
  · refine (κ.𝔱.gaugeFixingFunction_mono n hk (P' := gaugePointsIn ℓ' hk P Q' (failedTestNbhd hk c))
      (fun y hy ↦ ?_) _).trans_eq
      (gaugeFixingFunction_eq_of_eqOn_failedTestBox κ.𝔱 hV' fun y hy ↦ ?_)
    · obtain ⟨h2, h3⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h2, hNT h3⟩
    · exact hHT (failedTestNbhd_subset_deviationHull hk c (mem_filter.1 hy).2)

end Label

end CoreLean.WilsonLoop

end

end
