import CoreLean.RetainedComparisonCritical
import CoreLean.RetainedMinimalOrbitGauge
import CoreLean.WilsonLoop.Core.LevelLiftDerivative

/-!
# The moved minimiser of the chain is a gauge transform of the minimiser of each level

Core `lem:minimal-sums`(ii) (Supplement `S-lem:level-lift`(i), its second assertion): the
minimiser `U_{n+1}(e^{iB})` of the torus for the data `e^{iB}` of the layer `n + 1` is, for `B`
near `0`, the transform by a gauge transformation with values in `G` of the minimiser
`U_{j+1}(e^{iB'})` of the level `j + 1 ≤ n + 1` at the lift `B' = B'_{j+1}(B)`.

The proof is the Core's.  A regular critical configuration of the torus sequence of the order
`n + 1` is a regular critical configuration of the torus sequence of the order `j + 1`
(`prop:comparison`(i): the kernel of the averages of the smaller sequence lies in that of the
larger one; upstream's `retained_comparison_restrict_critical` and
`retained_comparison_restrict_regular`), for its averages of the order `j + 1` as data, which are
`e^{iB'}` by the definition of the lift (`eventually_expField_levelLift`).  Its axial
representative (`lem:axial-representative`, `RetainedVariational.exists_axialCriticalField_gauge`)
is a regular critical configuration of the data `e^{iB'}` in the axial gauge, hence the background
field of those data (`thm:minimiser`(ii) with `thm:background-field`(iii):
`RetainedVariational.exists_eq_of_axialCriticalField`), and so is `U_{j+1}(e^{iB'})`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.criticalField_of_Ω_subset`,
  `CoreLean.WilsonLoop.DomainSeq.regularField_of_Ω_subset`: a critical (a regular) configuration
  of a sequence of domains is one of every sequence with the same scales and smaller domains
  (Core `prop:comparison`(i)).
* `CoreLean.WilsonLoop.DomainSeq.layerData_torus_eq_toLayer_expLayer_iff`: on the torus sequence
  of the order `p`, the data of a configuration are `e^{iB}` on the layer `p` if and only if its
  average of the order `p` is `e^{iB}`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_expField_levelLift`:
  `e^{iB'_{j+1}(B)} = M^{j+1}(U_{n+1}(e^{iB}))` near `B = 0`.
* `CoreLean.WilsonLoop.eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`: **Core
  `lem:minimal-sums`(ii)**.

## Implementation notes

* **The lift.**  The lift `B'_{j+1}` is defined from the moved minimiser (`levelLift`), so that
  the data of `U_{n+1}(e^{iB})` at the level `j + 1` are `e^{iB'}` by definition, and the passage
  from the source's Landau-gauge lift (Core `lem:problem-covariance`) is not needed.
* **The constants.**  The uniqueness of the background field holds with upstream's number
  `a^v_0` above a block size depending on `L` and `G` only; the constant `ε` of the regularity of
  the data is chosen for each setting so small that `B₃ ε` is below `a^v_0`, the constant `c₂` of
  the averages and the constant of the axial charts.

## References

* Core `lem:minimal-sums`(ii), `prop:comparison`(i), `thm:minimiser`(ii),
  `thm:background-field`(iii), `lem:axial-representative`, `def:sequence`.
* Supplement `S-lem:level-lift`(i).
-/

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SequenceIndex RetainedGauge RetainedVariational _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-! ### Nested sequences of domains -/

variable [NeZero N] {G : GaugeGroup N} {D D' : DomainSeq S e he R}

/-- **A critical configuration of a sequence of domains is critical for every sequence with the
same scales and smaller domains** (Core `prop:comparison`(i), the criticality: the kernel of the
averages of the smaller sequence lies in that of the larger one; upstream's
`retained_comparison_restrict_critical` on the support of all the fine sites). -/
theorem criticalField_of_Ω_subset (hG : G.LieInput) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) {U : Config N S.size}
    (hU : CriticalField D.toSeqDom hG (U.cast D.size_eq_N0)) :
    CriticalField D'.toSeqDom hG (U.cast D'.size_eq_N0) := by
  have hcol : SupportCollar D.toSeqDom univ := fun _ _ _ _ ↦ mem_univ _
  have hcol' : SupportCollar D'.toSeqDom univ := fun _ _ _ _ ↦ mem_univ _
  exact (retained_support_critical_iff (S := D'.toSeqDom) hG _ hcol' hRM _).2
    (retained_comparison_restrict_critical D.toSeqDom D'.toSeqDom hG rfl rfl rfl _ _ _ hcol hcol'
      hRM hRM (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx)
      ((retained_support_critical_iff (S := D.toSeqDom) hG _ hcol hRM _).1 hU))

/-- **A regular configuration of a sequence of domains is regular, with the same constant, for
every sequence with the same scales and smaller domains** (Core `prop:comparison`(i), the
regularity; upstream's `retained_comparison_restrict_regular` on the support of all the fine
sites). -/
theorem regularField_of_Ω_subset (hG : G.LieInput) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {α : ℝ}
    (hα : 0 ≤ α) {U : Config N S.size}
    (hU : RegularField D.toSeqDom hG (U.cast D.size_eq_N0) α) :
    RegularField D'.toSeqDom hG (U.cast D'.size_eq_N0) α := by
  have hB := ((supportedRegularField_restrictSupport_univ_iff (S := D.toSeqDom) hG hα _).2 hU).2
  rw [supportedConfigValue_restrictSupport_univ] at hB
  exact (supportedRegularField_restrictSupport_univ_iff (S := D'.toSeqDom) hG hα _).1
    (retained_comparison_restrict_regular D.toSeqDom D'.toSeqDom hG rfl rfl rfl univ univ _ α hB
      (fun i x _ ↦ hU.1 i x) (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx) fun _ _ ↦ mem_univ _)

/-! ### The torus sequences -/

omit [NeZero N] [NeZero R] in
/-- The domains of the torus sequences grow with the order. -/
theorem torus_Ω_subset_torus_Ω {p q : ℕ} {hp : p ≤ S.k} {hq : q ≤ S.k} (h : p ≤ q) (j : ℕ) :
    (torus S e he R p hp).Ω j ⊆ (torus S e he R q hq).Ω j := by
  simp only [torus_Ω]
  split_ifs <;> first | exact Finset.Subset.rfl | exact Finset.empty_subset _ | omega

omit [NeZero N] [NeZero R] in
/-- **The torus sequence of the order `p` has the single layer `p`**: its layer `Γ_i` is empty for
`i ≠ p`. -/
theorem layerBonds_torus_of_ne {p : ℕ} {hp : p ≤ S.k} {i : ℕ} (hi : i ≤ S.k) (h : i ≠ p) :
    (torus S e he R p hp).layerBonds i hi = ∅ := by
  ext b
  simp only [mem_layerBonds, torus_Ω, Finset.notMem_empty, iff_false]
  split_ifs <;> simp_all; omega

omit [NeZero N] [NeZero R] in
/-- Every bond of `T^{(p)}` is a bond of the layer `Γ_p` of the torus sequence of the order `p`. -/
theorem mem_layerBonds_torus_self {p : ℕ} {hp : p ≤ S.k} (b : Fin 4 × Site (S.cellNum p)) :
    b ∈ (torus S e he R p hp).layerBonds p hp := by
  simp [mem_layerBonds]

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

omit [NeZero N] in
/-- **The data of a configuration on the torus sequence of the order `p` are `e^{iB}` if and only
if its average of the order `p` is `e^{iB}`** (Core `def:regular-fields`(ii) on the torus
sequence, whose only layer is `Γ_p`, `layerBonds_torus_of_ne`): on the domain of the averages read
by the constraints, upstream's data `layerData` of the configuration are the data `e^{iB}` of the
layer `p` (`Data.expLayer`) if and only if `M^p(U) = e^{iB}` (`expField` at the base `1`). -/
theorem layerData_torus_eq_toLayer_expLayer_iff (hG : G.LieInput) {p : ℕ} {hp : p ≤ S.k}
    {U : GField G S.size} (hU : U ∈ layerAvgDomain hr (torus S e he R p hp) Finset.univ)
    (B : Fin 4 × Site (S.cellNum p) → LieSpace hG) :
    layerData (torus S e he R p hp).toSeqDom (U.cast (torus S e he R p hp).size_eq_N0).toConfig =
        (Data.expLayer hG p B).toLayer (torus S e he R p hp) ↔
      fieldAverage S hr p hp U = expField hG 1 B := by
  rw [layerData_eq_toLayer_iff hr hU]
  constructor
  · intro h
    funext μ x
    simpa [Data.expLayer] using h p hp (μ, x) (mem_layerBonds_torus_self _)
  · intro h i hi b hb
    obtain rfl | hip := eq_or_ne i p
    · simp [h, Data.expLayer]
    · simp [layerBonds_torus_of_ne hi hip] at hb

end DomainSeq

/-! ### The data of the moved minimiser at the levels -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **`e^{iB'_{j+1}(B)} = M^{j+1}(U_{n+1}(e^{iB}))` near `B = 0`** (the definition of the lift,
Supplement `S-lem:level-lift`, inverted by `lem:logarithm`(ii)): in the regime, on every torus of
the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, the data `e^{iB'}` of
the lift `B' = B'_{j+1}(B)` (`levelLift`) are the averages of the order `j + 1` of the moved
minimiser, which lie in the ball of the logarithm near `B = 0` (`analyticAt_levelMinimiser`,
`analyticAt_fieldAverage_apply`, `expField_logField`). -/
theorem eventually_expField_levelLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        ∀ᶠ B in 𝓝 0, expField G.lieInput_of_compactSpace 1 (P.levelLift n m j B) =
          fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
            (P.chainMinimiserField n m B) := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser] with P hU n m h j
  have h1 := P.chainMinimiserField_zero h
  have hnear (μ : Fin 4) (x : Site ((P.chainScales n m).cellNum (j + 1))) :
      ∀ᶠ B in 𝓝 0, ‖((fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
        (P.succ_le_chainScales_k m j) (P.chainMinimiserField n m B) μ x :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ P.r := by
    refine (((analyticAt_fieldAverage_apply _ P.isLogRadius (fun σ w ↦ hU n m h n le_rfl σ w) h1
      _ μ x).continuousAt.sub continuousAt_const).norm.eventually (Iic_mem_nhds ?_))
    change ‖((fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
      (P.chainMinimiserField n m 0) μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r
    rw [h1, fieldAverage_one]
    simpa using P.isLogRadius.pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with B hB
  rw [ZeroCouplingSetting.levelLift_eq_logField,
    expField_logField _ P.isLogRadius fun μ x ↦ by simpa using hB μ x]

/-! ### `lem:minimal-sums`(ii) -/

/-- **`U_{n+1}(e^{iB})` is a gauge transform of `U_{j+1}(e^{iB'_{j+1}(B)})`** (Core
`lem:minimal-sums`(ii); Supplement `S-lem:level-lift`(i), its second assertion): in the regime, on
every torus of the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, for the
real fields `B` of `T^{(n+1)}` near `0` there is a gauge transformation `u` of the fine lattice
with values in `G` such that the moved minimiser `U_{n+1}(e^{iB})` (`chainMinimiser`) is the
transform by `u` of the moved minimiser `U_{j+1}(e^{iB'})` of the level (`levelMinimiser`) at the
lift `B' = B'_{j+1}(B)` (`levelLift`).

The proof is the source's: `U_{n+1}(e^{iB})` is a regular critical configuration of the torus
sequence of the order `n + 1`; it is one of the torus sequence of the order `j + 1`
(`prop:comparison`(i): `DomainSeq.criticalField_of_Ω_subset`, `DomainSeq.regularField_of_Ω_subset`),
with the data `e^{iB'}` (the definition of the lift: `eventually_expField_levelLift`,
`DomainSeq.layerData_torus_eq_toLayer_expLayer_iff`); its axial representative by a gauge
transformation with values in `G` (`lem:axial-representative`:
`RetainedVariational.exists_axialCriticalField_gauge`, with the axial charts of
`retained_minimal_orbit_gauge_chart`) is a regular critical configuration of the data `e^{iB'}`
in the axial gauge, and so is `U_{j+1}(e^{iB'})`
(`DomainSeq.IsStepSetting.axialCriticalField_stepBackground`); the two are equal
(`thm:minimiser`(ii), `thm:background-field`(iii):
`RetainedVariational.exists_eq_of_axialCriticalField`).  The source states it for the lift
`B_{j+1}` of `e^{ia₀ℋ_{n+1}(B)}`; the lift `B'_{j+1}` here is that of the moved minimiser, for
which the passage through Core `lem:problem-covariance` is not needed. -/
theorem eventually_exists_chainMinimiser_eq_gauge_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        ∀ᶠ B in 𝓝 (0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          ∃ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ x, u x ∈ G.carrier) ∧
              P.chainMinimiser n m B =
                (P.levelMinimiser n m j j.is_le (P.levelLift n m j B)).gauge u := by
  -- the uniqueness of the background field, above a block size `M_c`
  obtain ⟨Mc, aV0, ρ, haV0, hρ, huniq⟩ := exists_eq_of_axialCriticalField
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ h ↦ h⟩,
    eventually_expField_levelLift, analyticAt_levelLift] with P hMc hexp hlift n m hm j
  have hMc' : Mc ≤ L ^ P.e := le_of_max_le_left hMc
  have hLe : L ≤ L ^ P.e := le_of_max_le_right hMc
  have hL3 := P.three_le_L
  have h27 := P.twentySeven_le_R
  -- the torus sequences of the orders `n + 1` and `j + 1`
  set Dn := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  set Dj := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R ((j : ℕ) + 1)
    (Nat.succ_le_succ j.is_le)
  have hΩ : ∀ i, Dj.Ω i ⊆ Dn.Ω i :=
    DomainSeq.torus_Ω_subset_torus_Ω (Nat.succ_le_succ j.is_le)
  -- `2 L ≤ R L^e`
  have hRM : 2 * L ≤ P.R * L ^ P.e := by nlinarith
  -- the axial charts of the torus sequence of the order `j + 1`
  obtain ⟨c, hc, hchart⟩ := retained_minimal_orbit_gauge_chart G.lieInput_of_compactSpace
    G.isClosed_mats G.isConnected_carrier (SequenceAverages.hS Dj.toSeqDom)
    (by change 1 ≤ (L - 1) / 2; omega)
  -- the constant `ε` of the regularity of the data, with `B₃ ε` below `a^v_0`, `c₂` and `c / L²`
  have hB₃ := P.K.one_le_B₃
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  set α₀ := min (min aV0 (regAvgSmallConst G P.r L)) (c / (L : ℝ) ^ 2)
  have hα₀ : 0 < α₀ := lt_min (lt_min haV0 (regAvgSmallConst_pos G P.isLogRadius.pos (by omega)))
    (div_pos hc hL0)
  set ε := min α₀ P.K.a₁v / (4 * P.K.B₃)
  have h4 : 4 * P.K.B₃ * ε = min α₀ P.K.a₁v := mul_div_cancel₀ _ (by positivity)
  have hε : 0 < ε := div_pos (lt_min hα₀ P.K.a₁v_pos) (by positivity)
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := h4 ▸ min_le_right _ _
  have hα : P.K.B₃ * ε ≤ α₀ := by nlinarith [min_le_left α₀ P.K.a₁v]
  have hαnn : 0 ≤ P.K.B₃ * ε := by positivity
  have hεa : ε ≤ P.K.a₁v := by nlinarith
  -- the data `e^{iB}` and `e^{iB'}` are in the setting of a step for `B` near `0`
  have ht : Tendsto (P.levelLift n m j) (𝓝 0) (𝓝 0) := by
    simpa only [P.levelLift_zero hm j] using (hlift n m hm j).continuousAt.tendsto
  have hrow : ∀ᶠ B in 𝓝 0,
      ‖Dj.layerRows G.lieInput_of_compactSpace ((j : ℕ) + 1) (P.levelLift n m j B)‖ ≤ ρ := by
    refine ht.eventually (p := fun B' ↦
      ‖Dj.layerRows G.lieInput_of_compactSpace ((j : ℕ) + 1) B'‖ ≤ ρ) ?_
    filter_upwards [(Dj.layerRows G.lieInput_of_compactSpace ((j : ℕ) + 1)).continuous.tendsto' 0 0
      (map_zero _) |>.eventually (Metric.closedBall_mem_nhds 0 hρ)] with B hB
    simpa using hB
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm le_rfl hLe hε h₄,
    ht.eventually (P.eventually_isStepSetting_levelStepPoint hm j.is_le hLe hε h₄), hrow,
    hexp n m hm j] with B hsn hsj hrow hexpB
  have hsn : Dn.IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v P.K.a₁v P.K.B₃ L n
      (Data.expLayer G.lieInput_of_compactSpace (n + 1) B) ε := hsn
  have hsj : Dj.IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v P.K.a₁v P.K.B₃ L j
      (Data.expLayer G.lieInput_of_compactSpace ((j : ℕ) + 1) (P.levelLift n m j B)) ε := hsj
  have hc₂ : P.K.B₃ * ε ≤ regAvgSmallConst G P.r L :=
    hα.trans ((min_le_left _ _).trans (min_le_right _ _))
  -- `U_{n+1}(e^{iB})` is regular and critical for the torus sequence of the order `j + 1`
  have hYr : RegularField Dj.toSeqDom G.lieInput_of_compactSpace
      ((P.chainMinimiser n m B).cast Dj.size_eq_N0) (P.K.B₃ * ε) :=
    DomainSeq.regularField_of_Ω_subset _ hΩ hαnn
      (hsn.regularField_stepBackground le_rfl (by linarith) hεa _)
  have hYc : CriticalField Dj.toSeqDom G.lieInput_of_compactSpace
      ((P.chainMinimiser n m B).cast Dj.size_eq_N0) :=
    DomainSeq.criticalField_of_Ω_subset _ hΩ hRM (hsn.criticalField_stepBackground le_rfl hεa _)
  -- its data there are `e^{iB'}`, `B' = B'_{j+1}(B)`
  have hdom : P.chainMinimiserField n m B ∈ layerAvgDomain P.isLogRadius Dj Finset.univ := by
    have h := (restrict_univ_mem_regularFields_iff (D := Dj) G.lieInput_of_compactSpace
      hαnn (P.chainMinimiserField n m B)).2 hYr
    have h' := Dj.containsLayerBlocks_univ.extend_mem_layerAvgDomain P.isLogRadius hRM
      G.lieInput_of_compactSpace hαnn hc₂ h (P.chainMinimiserField n m B)
    rwa [SupportField.extend_restrict] at h'
  have hdata := (DomainSeq.layerData_torus_eq_toLayer_expLayer_iff P.isLogRadius _ hdom _).2
    hexpB.symm
  rw [GField.toConfig_cast, DomainSeq.toLayer_expLayer] at hdata
  -- its axial representative, by a gauge transformation with values in `G`
  have hChart := hchart Dj.toSeqDom rfl (by change 2 * L ≤ P.R * L ^ P.e; exact hRM)
    (P.K.B₃ * ε) hαnn (by
      change (L : ℝ) ^ 2 * (P.K.B₃ * ε) ≤ c
      have := hα.trans (min_le_right _ _)
      rwa [le_div_iff₀ hL0, mul_comm] at this)
  obtain ⟨g, hg, hgA⟩ := exists_axialCriticalField_gauge G.lieInput_of_compactSpace
    (AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier)
    (by change L ≤ P.R * L ^ P.e; omega) hChart (regular_oneC _ _ _ hαnn) ⟨hYr.1, hdata⟩ hYr hYc
  -- it is the background field of the data `e^{iB'}`, and so is `U_{j+1}(e^{iB'})`
  have hαaV0 : P.K.B₃ * ε ≤ aV0 := hα.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hU := hsj.axialCriticalField_stepBackground le_rfl (by linarith) hεa hc₂
  rw [DomainSeq.toLayer_expLayer] at hU
  have heq := huniq Dj.toSeqDom rfl hMc' h27 _ (fun c ↦ DomainSeq.lieRows_mem_lie _ c) hrow
    _ _ (hgA.mono hαaV0) (hU.mono hαaV0)
  replace heq : _ = (P.levelMinimiser n m j j.is_le (P.levelLift n m j B)).cast Dj.size_eq_N0 :=
    heq
  -- the conclusion, with `u = g⁻¹`
  refine ⟨fun x ↦ (g (x.cast Dj.size_eq_N0))⁻¹, fun x ↦ G.carrier.inv_mem (hg _), ?_⟩
  have key : (P.chainMinimiser n m B).cast Dj.size_eq_N0 =
      ((P.levelMinimiser n m j j.is_le (P.levelLift n m j B)).gauge
        fun x ↦ (g (x.cast Dj.size_eq_N0))⁻¹).cast Dj.size_eq_N0 := by
    rw [Config.cast_gauge, ← heq]
    simp only [Site.cast_cast_symm, RelativeAverage.gauge_gauge_inv]
  simpa only [Config.cast_cast, Config.cast_rfl] using congrArg (Config.cast Dj.size_eq_N0.symm) key

end CoreLean.WilsonLoop
