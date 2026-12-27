module

public import CoreLean.WilsonLoop.Core.HistoryFactorContinuity
public import CoreLean.WilsonLoop.Core.OldTestsCubes
public import CoreLean.WilsonLoop.Core.StepOuterWeightContinuity
public import CoreLean.WilsonLoop.Core.TrivialStepTerm

/-!
# The new term of the trivial term is continuous on a region

The value of the trivial term at the trivial field ([WL] `sec:reference-gas`,
`eq:flat-value-ratio`) is read through the continuity of its integrand there.  The step of a term
without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of `(𝕋, ∅, 𝕋)`
(`Core/TrivialStepTerm.lean`).  Its continuity is carried on a region
(`HistoryTests.StepIdentitySetting.fibreReach`) rather than at the trivial field alone: the step
integrates the old term over the fluctuations of the fibre of the new block field, which leave every
small neighbourhood of the trivial field.  The Core states the value of the new term at the trivial
field only.

## Main definitions

* `HistoryTests.StepIdentitySetting.fibreReach`: the block fields of the order `n + 1` which lie off
  the frontier of the set `𝒲` of the step, and inside it only where the fluctuations land in a
  given region almost surely.

## Main statements

* `DomainSeq.Support.sites_eq_univ`, `DomainSeq.mem_layerPlaquettes_of_eq_univ`,
  `Label.stepSeq_Ω_eq_univ`, `HistoryTests.dataPlaqField_stepNewData_univ`,
  `HistoryTests.StepIdentitySetting.W_sites_eq_univ`: at `Ω_{n+1} = 𝕋` the support of the step is
  the torus, every positive plaquette of `T^{(n+1)}` is a plaquette of the data, and the layer
  `n + 1` of the new data is the block field.
* `Scales.PlaqSmallOn.eventually_nhds`, `Label.isRegularData_top_of_plaqSmallOn`: plaquettes
  strictly below a bound stay below it nearby, and the data of the label of `ℓ₀` are regular when
  the plaquettes of the top layer are small.
* `HistoryTests.StepIdentitySetting.mem_fibreReach_univ_iff`: at `Ω_{n+1} = 𝕋` the region is read
  off the block field itself.
* `HistoryTests.StepIdentitySetting.newDataConstant_lt_a₁v`: the constant `ε'` of the new data lies
  strictly below `a^v_1`.
* `HistoryTests.StepIdentitySetting.plaqSmallOn_of_restrict_mem_regularSet_univ`: at
  `Ω_{n+1} = 𝕋`, a block field whose data lie in `𝒲` has all its plaquettes within `ε'` of `1`;
  `continuousAt_test_of_restrict_mem_regularSet_univ`: the plaquette tests of the order `n + 1` are
  continuous there.
* `HistoryTests.StepIdentitySetting.continuousOn_regionTest_univ`,
  `HistoryTests.StepIdentitySetting.continuousOn_stepOuterWeight_univ`: at `Ω_{n+1} = 𝕋` the test
  function `χ_{n+1}(𝕋)` and the outer weight `χ_{n+1}(𝕋) e^{E₀} z^{(n)}` are continuous on `𝒲`.
* `HistoryTests.StepIdentitySetting.continuousAt_regionInnerIntegral_univ`,
  `HistoryTests.StepIdentitySetting.norm_regionInnerIntegral_univ_le`: at `Λ_{n+1} = 𝕋` the
  integral over the fluctuation is continuous in `W` where its factors are, almost everywhere, and
  bounded.
* `HistoryTests.StepIdentitySetting.continuousAt_fluctFactor_univ` (`sorry`): the factors of the
  integrand over `A` are continuous in `W` where `χ_{n+1}(𝕋)` and the tests of `A` do not vanish.
* `CoreTerm.fibreReducedIntegrand_eq_div`: without large fields `Φ` is the integrand divided by
  `χ_n(Ω_n)`.
* `CoreTerm.integrand_newStepTerm_univ_eventuallyEq_zero`: off the closure of `𝒲` the new term of
  `(𝕋, ∅, 𝕋)` vanishes near the block field.
* `CoreTerm.data_newStepTerm_univ_blockEquiv_symm_succ`, `CoreTerm.data_newStepTerm_univ_of_le`:
  the data of the new term of `(𝕋, ∅, 𝕋)` are its block field on the top layer and fixed below.
* `CoreTerm.continuousAt_integrand_newStepTerm_univ_of_mem_interior`: in the interior of
  `𝒲` the new term is continuous.
* `CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`: on `𝒲` the factor `F`
  of a history of the new term is continuous.
* `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`,
  `Density.continuousAt_integrand_term_mulFactor_step_univ`: the new term of `(𝕋, ∅, 𝕋)`, times the
  factor `F`, is continuous on the region `fibreReach` of a region on which the old term is.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `thm:step-density`, `thm:minimiser`, `thm:step-identity`, `def:regular-data`, `def:support`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The step at `Ω_{n+1} = 𝕋` -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **The domains before a domain which is the torus are the torus**: the domains decrease
(`Ω_anti`). -/
theorem Ω_eq_univ_of_le {i j : ℕ} (hij : i ≤ j) (h : D.Ω j = univ) : D.Ω i = univ :=
  univ_subset_iff.1 (h ▸ D.Ω_anti hij)

/-- **A support of a sequence with `Ω₁ = 𝕋` is the torus** (Core, `def:support`: a support
contains `Ω₁`, `Support.Ω_one_subset`). -/
theorem Support.sites_eq_univ {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (W : D.Support eM₁ heM₁ R₂) (h : D.Ω 1 = univ) : W.sites = univ :=
  univ_subset_iff.1 (h ▸ W.Ω_one_subset)

/-- **The plaquettes of the data of a layer which fills the torus** (Core, `def:regular-data`): if
`Ω_j = 𝕋` and `Ω_{j+1} = ∅`, the plaquettes of the data of the layer `Γ_j` are all the positive
plaquettes of `T^{(j)}`. -/
theorem mem_layerPlaquettes_of_eq_univ {j : ℕ} {hj : j ≤ S.k} (h : D.Ω j = univ)
    (h' : D.Ω (j + 1) = ∅) {p : Site (S.cellNum j) × Fin 4 × Fin 4} :
    p ∈ D.layerPlaquettes j hj ↔ p.2.1 < p.2.2 := by
  simp [mem_layerPlaquettes, h, h', plaqCornerSites]

end DomainSeq

omit [CompactSpace G.carrier] in
/-- **Plaquettes strictly below a bound stay below it nearby** (Core, `def:regular-fields`(i)): if
the plaquettes of `V₀` in `Z` are at most `ε₀ < ε`, those of the fields near `V₀` are at most `ε`
(`ContinuousAt.eventually_plaqDev_le`). -/
theorem Scales.PlaqSmallOn.eventually_nhds {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {Z : Finset (Site S.size)} {ε₀ ε : ℝ} {V₀ : GField G (S.cellNum j)}
    (h : S.PlaqSmallOn j hj Z ε₀ V₀) (hε : ε₀ < ε) :
    ∀ᶠ V in 𝓝 V₀, S.PlaqSmallOn j hj Z ε V :=
  continuousAt_id.eventually_plaqDev_le (finite_toSet _) fun p hp ↦ (h p hp).trans_lt hε

namespace Label

/-- **The data of the label of `ℓ₀` are regular when the plaquettes of the top layer are small**
(Core, `def:regular-data`): the label `Label.top` of the order `n` has `Ω_j = 𝕋` for `j ≤ n`, so
its only layer with plaquettes of the data is `Γ_n`, whose plaquettes are all the positive
plaquettes of `T^{(n)}`, read on the datum `V_n` itself; if they are at most `ε`, the data are
regular with the constant `ε` on every set `W`. -/
theorem isRegularData_top_of_plaqSmallOn {n : ℕ} {hn : n ≤ C.k} {r : ℝ} (hr : G.IsLogRadius r)
    (W : Finset (Site C.size)) {V : Data G C.toScales} {ε : ℝ}
    (h : C.PlaqSmallOn n hn univ ε (V n)) :
    IsRegularData hr (top C n hn).toDomainSeq W V ε := by
  intro j hj p hp _
  obtain ⟨hlt, ⟨x, hxc, hx⟩, hout⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hx' : x ∈ (top C n hn).Ω j := hx
  have hout' : ∀ y ∈ DomainSeq.plaqCornerSites j hj p, y ∉ (top C n hn).Ω (j + 1) := hout
  rw [top_Ω] at hx' hout'
  have hjn : j = n := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt
    · exact hout' x hxc (by simp only [show j + 1 ≤ n by omega, ↓reduceIte]; exact mem_univ x)
    · simp only [show ¬j ≤ n by omega, ↓reduceIte] at hx'
      exact notMem_empty x hx'
  subst hjn
  have hD : dataPlaqField hr (top C j hn).toDomainSeq V j hj = V j := by
    cases j with
    | zero => rfl
    | succ i =>
      funext μ y
      have hc : (C.cells (i + 1) hj).centre y ∈ (top C (i + 1) hn).toDomainSeq.Ω (i + 1) := by
        change _ ∈ (top C (i + 1) hn).Ω (i + 1)
        simp only [top_Ω, le_refl, ↓reduceIte]
        exact mem_univ _
      simp only [dataPlaqField, hc, true_or, ite_true]
  rw [hD]
  exact h p (mem_plaquettesIn.2 ⟨hlt, fun z _ ↦ mem_filter.2 ⟨mem_univ _, mem_univ _⟩⟩)

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  {Ω : ℓ.newRegions hk}

/-- **At `Ω_{n+1} = 𝕋` the domains of the sequence of the step up to the order `n + 1` are the
torus** (`stepSeq_Ω_succ`, `DomainSeq.Ω_eq_univ_of_le`). -/
theorem stepSeq_Ω_eq_univ (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {j : ℕ}
    (hj : j ≤ n + 1) : (ℓ.stepSeq hLR Ω).Ω j = univ :=
  DomainSeq.Ω_eq_univ_of_le hj (by rw [stepSeq_Ω_succ, hΩ, CubeGrid.unionSites_univ])

end Label

namespace HistoryTests

variable {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}

/-- **At `Ω_{n+1} = 𝕋` the layer `n + 1` of the new data is the block field** (Core, the proof of
`thm:step-identity`, `def:regular-data`): every bond of `T^{(n+1)}` meets `Ω_{n+1} = 𝕋`, so that the
field `dataPlaqField` of the layer `n + 1` is the field of that layer, and the set `𝖼(Ω_{n+1})` on
which it is the field `W` is every bond. -/
theorem dataPlaqField_stepNewData_univ (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ)
    (V : Data G C.toScales) (W : GField G (C.cellNum (n + 1))) (Vo : GField G (C.cellNum n)) :
    dataPlaqField H.cubeTest.hr (ℓ.stepSeq hLR Ω)
      (H.stepNewData ℓ hLR Ω V (GField.restrict (ℓ.stepCoordinateSets hLR Ω).coarse W) Vo)
      (n + 1) hk = W := by
  funext μ y
  simp only [dataPlaqField, Label.stepSeq_Ω_eq_univ hLR hΩ le_rfl, mem_univ, true_or, ite_true,
    stepNewData, Data.withStep_succ, stepNewField]
  rw [GField.glue_of_mem]
  · rfl
  · rw [Label.coarse_stepCoordinateSets, hΩ, CubeGrid.unionSites_univ, Scales.bondsMeeting_univ]
    exact mem_univ _

end HistoryTests

/-! ### The region which the fluctuations reach -/

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The block fields whose fluctuations land in a region** (Core, `thm:step-identity`,
`lem:step-term`; [WL] `sec:reference-gas`), for a region `Ω_{n+1}` of the step and a set `U` of
fields of the order `n`: the block fields `V` of the order `n + 1` such that at every field
`V^{out}_n` and every field `W` on `𝖼(Ω_{n+1})` with `(W, M(V^{out}_n)) = V` (`stepNewField`),
either `W` lies off the closure of the set `𝒲` of the step (`regularSet`), or it lies in its
interior and the field `V_n(A; W)` of the step (`stepField`, `eq:step-field`) lies in `U` for
almost every fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` of the integral over `A`.

These are the block fields at which the new term is continuous once the old one is continuous on
`U` (`CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`).  Off the closure of `𝒲` the new
term vanishes near `W` (`stepTermIntegrand_of_notMem_regularSet`).  In the interior of `𝒲` the
factor `𝟏_{W ∈ 𝒲}` is `1` near `W`, and the integral over `A` of the old term at `V_n(A; W)` is
continuous at `W` by dominated convergence, since `V_n(A; W)` is continuous in `W` on `𝒲`
(`continuousOn_stepField`) and the old term is continuous at almost every point of the fibre.  So
the fields left out are those on the frontier of `𝒲`, a closed set, and those whose fibre meets the
complement of `U` in a set of positive measure. -/
def fibreReach (Ω : ℓ.newRegions hk) (U : Set (GField G (C.cellNum n))) :
    Set (GField G (C.cellNum (n + 1))) :=
  {V | ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse →
      G.carrier), H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout) = V →
    w ∉ closure (T.regularSet Ω Vout) ∨ w ∈ interior (T.regularSet Ω Vout) ∧
      ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
        H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) ∈ U}

/-- **The block fields whose fluctuations land in a region grow with the region** (Core,
`thm:step-identity`, `lem:step-term`; `fibreReach`). -/
theorem fibreReach_mono (Ω : ℓ.newRegions hk) {U U' : Set (GField G (C.cellNum n))}
    (h : U ⊆ U') : T.fibreReach Ω U ⊆ T.fibreReach Ω U' :=
  fun _ hV Vout w hw ↦ (hV Vout w hw).imp_right fun h' ↦ ⟨h'.1, h'.2.mono fun _ hA ↦ h hA⟩

/-- **At `Ω_{n+1} = 𝕋` the region is read off the block field** (Core, `thm:step-identity`;
`stepNewField_eq_iff_of_univ`): a block field `V` lies in `fibreReach` when, at every field
`V^{out}_n`, its restriction `W` to `𝖼(Ω_{n+1})` lies off the closure of `𝒲`, or in its interior
with almost every fluctuation landing in `U`. -/
theorem mem_fibreReach_univ_iff {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ)
    {U : Set (GField G (C.cellNum n))} {V : GField G (C.cellNum (n + 1))} :
    V ∈ T.fibreReach Ω U ↔ ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
      GField.restrict _ V ∉ closure (T.regularSet Ω Vout) ∨
        GField.restrict _ V ∈ interior (T.regularSet Ω Vout) ∧
          ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
            H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A (GField.restrict _ V)
              (T.outField Ω Vout) ∈ U := by
  refine ⟨fun h Vout ↦ h Vout _ ((T.stepNewField_eq_iff_of_univ hΩ).2 rfl), fun h Vout w hw ↦ ?_⟩
  obtain rfl := (T.stepNewField_eq_iff_of_univ hΩ).1 hw
  exact h Vout

include T in
/-- **The constant of the new data lies strictly below `a^v_1`** (Core, `def:step-setting`(iii):
`4 B₃ ε₁ ≤ a^v_1`; the proofs of `lem:old-tests`(ii), (iii)): in the setting of `thm:step-identity`
the constant `ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data has `4 B₃ ε' ≤ a^v_1`
(`MinimiserConstants.IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`), with `B₃ ≥ 1` and
`a^v_1 > 0`, so `ε' ≤ a^v_1 / 4 < a^v_1`.  This is the margin with which the plaquette tests of the
cubes are continuous on the set `𝒲` of the step (`MinimiserSetting.continuousAt_test`). -/
theorem newDataConstant_lt_a₁v : H.newDataConstant T.ε < H.cubeTest.a₁v := by
  have hP := T.oldTestsParams default
  have h4 := T.isOldTestsConstants.isC₈Choice.four_mul_B₃_mul_newDataConstant_le
    T.minimiserSetting.L_eq T.hyp.numbers hP
  have h0 := hP.newDataConstant_nonneg T.hyp.numbers
  rw [T.minimiserSetting.a₁v_eq]
  nlinarith [K.one_le_B₃, K.a₁v_pos]

/-- **The support of the step at `Ω_{n+1} = 𝕋` is the torus** (Core, `def:support`): it contains
`Ω₁ = 𝕋` (`Label.stepSeq_Ω_eq_univ`, `DomainSeq.Support.sites_eq_univ`). -/
theorem W_sites_eq_univ {Ω : ℓ.newRegions hk} (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) :
    (T.W Ω).sites = univ :=
  (T.W Ω).sites_eq_univ (Label.stepSeq_Ω_eq_univ _ hΩ (by omega))

/-- **On the set `𝒲` of the step at `Ω_{n+1} = 𝕋` the plaquettes of the block field are at most
`ε'`** (Core, `thm:step-identity`: the integral is restricted to new data regular on `W_s` with the
constant `ε'` of `lem:old-tests`; `def:regular-data`): at `Ω_{n+1} = 𝕋` the layer `n + 1` of the
new data is the block field `V` on every bond of `T^{(n+1)}` (`dataPlaqField_stepNewData_univ`),
its plaquettes of the data are all the positive plaquettes
(`DomainSeq.mem_layerPlaquettes_of_eq_univ`), and the support `W_s` is the torus
(`W_sites_eq_univ`), so that every plaquette of `V`, in any set `Z` of sites, is at most `ε'`. -/
theorem plaqSmallOn_of_restrict_mem_regularSet_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    {Vout : ℓ.stepOutBonds Ω → G.carrier}
    (hV : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈ T.regularSet Ω Vout)
    (Z : Finset (Site C.size)) :
    C.PlaqSmallOn (n + 1) hk Z (H.newDataConstant T.ε) V := by
  intro p hp
  have h := hV (n + 1) hk p ((DomainSeq.mem_layerPlaquettes_of_eq_univ
    (Label.stepSeq_Ω_eq_univ _ hΩ le_rfl) (Label.stepSeq_Ω_add_two Ω)).2 (mem_plaquettesIn.1 hp).1)
    (by rw [T.W_sites_eq_univ hΩ]; exact subset_univ _)
  rwa [dataPlaqField_stepNewData_univ hΩ] at h

/-- **The plaquette tests of the cubes are continuous on the set `𝒲` of the step at
`Ω_{n+1} = 𝕋`** (Core, `def:cube-minimiser`(ii), `thm:minimiser`, `thm:step-identity`; the proof of
`lem:step-term`): the data of a cube `□'` of `𝗌_{n+1}` at the block field `V` are regular with the
constant `ε'` (`plaqSmallOn_of_restrict_mem_regularSet_univ`,
`isRegularData_cubeData_of_plaqSmallOn`), and `ε' < a^v_1` (`newDataConstant_lt_a₁v`), at which
the test is continuous (`MinimiserSetting.continuousAt_test`).  So the factors `χ̄(f_□'/ε_{n+1})`
of the new tests do not jump on `𝒲`. -/
theorem continuousAt_test_of_restrict_mem_regularSet_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    {Vout : ℓ.stepOutBonds Ω → G.carrier}
    (hV : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈ T.regularSet Ω Vout)
    (c : (C.s (n + 1) hk).Idx) :
    ContinuousAt (H.cubeTest.test (n + 1) hk c) V :=
  T.minimiserSetting.continuousAt_test c
    (H.isRegularData_cubeData_of_plaqSmallOn
      ((T.oldTestsParams default).newDataConstant_nonneg T.hyp.numbers)
      (T.plaqSmallOn_of_restrict_mem_regularSet_univ hΩ hV (cubeSupport C (n + 1) hk c 4)))
    T.newDataConstant_lt_a₁v

/-- **The test function of the step is continuous on `𝒲` at `Ω_{n+1} = 𝕋`** (Core,
`def:soft-test`, [WL] `eq:test-function`; `def:step-operation`; the proof of `lem:step-term`):
`W ↦ χ_{n+1}(𝕋)(W, M(V^{out}_n))` is continuous on `𝒲`, since its plaquette tests are there
(`continuousAt_test_of_restrict_mem_regularSet_univ`, `HistoryTests.continuousAt_regionTest`), with
`κ_s > 0` and `ε_{n+1} ≠ 0`. -/
theorem continuousOn_regionTest_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    ContinuousOn (fun w ↦ H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))) (T.regularSet Ω Vout) := fun w hw ↦ by
  have hres : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = w :=
    GField.restrict_glue _ _
  refine (H.continuousAt_regionTest T.hyp.numbers.κs_pos T.hyp.numbers.ε_succ_ne_zero
    fun c _ ↦ ?_).continuousWithinAt
  exact ContinuousAt.comp (f := fun w ↦ H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))
    (T.continuousAt_test_of_restrict_mem_regularSet_univ hΩ (hres ▸ hw) c)
    (GField.continuous_glue_left _ _).continuousAt

/-- **The outer weight of the step is continuous on `𝒲` at `Ω_{n+1} = 𝕋`** (Core,
`def:step-weights`(iii), `eq:step-constant`, the proof of `lem:step-term`): the test function is
(`continuousOn_regionTest_univ`), and so is the factor `z^{(n)}` of the central bonds at the
reference field (`HistoryTests.continuousOn_stepOuterWeight`). -/
theorem continuousOn_stepOuterWeight_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    ContinuousOn (fun w ↦ H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout))
      (T.regularSet Ω Vout) :=
  H.continuousOn_stepOuterWeight (T.isStepReferenceFamily Ω Vout) T.g
    (T.continuousOn_regionTest_univ hΩ Vout)

/-- **The integral over the fluctuation at `Λ_{n+1} = 𝕋` is continuous in `W`** (Core,
`def:step-operation`, the proof of `lem:step-term`): for a bounded strongly measurable `Φ`, if at
almost every fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` at which the tests
`χ^{(n)}_t(𝕋)` do not vanish the factors `F(A; W)` of the integrand over `A` (`fluctFactor`) are
continuous in `W` at `W₀`, and `𝒲` is a neighbourhood of `W₀`, then
`W ↦ ∫ χ^{(n)}_t(𝕋)(A) 𝟏_{domain}(A) F(A; W) dA` is continuous at `W₀`.  At `Λ_{n+1} = 𝕋` the
inner variable is the whole fluctuation
(`BoundaryChangeStep.regionInnerIntegral_univ_eq_integral`), the tests `χ^{(n)}_t(𝕋)` do not read
`W`, and dominated convergence applies with the bound of `F` on `𝒲` (`exists_norm_fluctFactor_le`)
on the compact domain. -/
theorem continuousAt_regionInnerIntegral_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : ℓ.newRegions hk} {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w₀ : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw₀ : T.regularSet Ω Vout ∈ 𝓝 w₀)
    {t : ℝ≥0∞}
    (hc : ∀ᵐ A ∂(volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))),
      fluctPassProduct hk t (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) ≠ 0 →
        ContinuousAt (fun w ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) w₀)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    ContinuousAt (fun w ↦ (T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionInnerIntegral univ t
      ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
        T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout) w₀ := by
  obtain ⟨c, hcb⟩ := T.exists_norm_fluctFactor_le hΦb Ω
  set D := fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g (H.stepRadius O n)
  have hD : MeasurableSet D := measurableSet_fluctDomain _ _
  set F := fun w A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)
  -- the tests of the fluctuation, which do not read `W`
  set χ : (ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) → ℝ := fun A ↦ fluctPassProduct hk t
    (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
    (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ)
  have hχm : Measurable χ := measurable_fluctPassProduct (fun b ↦
    ((continuous_fluctMagnitude_apply T.g b).comp
      (continuous_pi fun b' ↦ Scales.continuous_fluctOnBonds_apply b')).measurable) t _
  have hrw : (fun w ↦ (T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionInnerIntegral univ t
      (D.indicator (F w)) Aout) = fun w ↦ ∫ A, χ A • D.indicator (F w) A :=
    funext fun w ↦ (T.fibreStep _ w Vout).regionInnerIntegral_univ_eq_integral t _ Aout
  change ContinuousAt (fun w ↦ (T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionInnerIntegral univ
    t (D.indicator (F w)) Aout) w₀
  rw [hrw]
  refine continuousAt_of_dominated (bound := D.indicator fun _ ↦ c) ?_ ?_ ?_ ?_
  · filter_upwards [hw₀] with w hw
    exact hχm.aestronglyMeasurable.smul
      (T.stronglyMeasurable_indicator_fluctFactor hΦ Ω Vout hw).aestronglyMeasurable
  · filter_upwards [hw₀] with w hw
    refine Eventually.of_forall fun A ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (fluctPassProduct_mem_Icc ..).1]
    by_cases hA : A ∈ D
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
      exact (mul_le_of_le_one_left (norm_nonneg _) (fluctPassProduct_mem_Icc ..).2).trans
        (hcb Vout w hw A hA)
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, norm_zero, mul_zero]
  · exact (integrableOn_const (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top.ne
      ).integrable_indicator hD
  · filter_upwards [(ae_restrict_iff' hD).1 hc] with A hA
    by_cases hAD : A ∈ D
    · simp only [Set.indicator_of_mem hAD]
      by_cases hχ : χ A = 0
      · simp only [hχ, zero_smul]
        exact continuousAt_const
      · exact continuousAt_const.smul (hA hAD hχ)
    · simp only [Set.indicator_of_notMem hAD, smul_zero]
      exact continuousAt_const

/-- **The integral over the fluctuation at `Λ_{n+1} = 𝕋` is bounded** (Core, `def:step-operation`):
if the factors `F(A; W)` of the integrand over `A` are at most `c` on the domain
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, then `|∫ χ^{(n)}_t(𝕋)(A) 𝟏_{domain}(A) F(A; W) dA|` is at most `c`
times the volume of the domain: the tests lie in `[0, 1]`. -/
theorem norm_regionInnerIntegral_univ_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : ℓ.newRegions hk} {Φ : GField G (C.cellNum n) → E} {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {c : ℝ}
    (hc : ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      ‖T.fluctFactor Ω Φ A w (T.outField Ω Vout)‖ ≤ c) (t : ℝ≥0∞)
    (Aout : (Label.StepChoice.ofCascade Ω ∅ univ).outerBonds univ → LieSpace H.cubeTest.hG) :
    ‖(T.fibreStep (.ofCascade Ω ∅ univ) w Vout).regionInnerIntegral univ t
        ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
          T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout‖ ≤
      volume.real (fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g
        (H.stepRadius O n)) * c := by
  set D := fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g (H.stepRadius O n)
  have hD : MeasurableSet D := measurableSet_fluctDomain _ _
  rw [BoundaryChangeStep.regionInnerIntegral_univ_eq_integral]
  change ‖∫ A, _ • D.indicator (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A‖ ≤ _
  calc _ ≤ ∫ A, D.indicator (fun _ ↦ c) A :=
        norm_integral_le_of_norm_le ((integrableOn_const
          (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top.ne).integrable_indicator hD)
          (Eventually.of_forall fun A ↦ ?_)
    _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul]
  rw [norm_smul, Real.norm_of_nonneg (fluctPassProduct_mem_Icc ..).1]
  by_cases hA : A ∈ D
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
    exact (mul_le_of_le_one_left (norm_nonneg _) (fluctPassProduct_mem_Icc ..).2).trans (hc A hA)
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, norm_zero, mul_zero]

/-- **At `Ω_{n+1} = 𝕋` the factors of the integrand over `A` are continuous in `W`** (Core, the
proof of `lem:step-term`, "continuous functions of the data where they are defined";
`def:step-operation`, `lem:old-tests`(i)), at a field `W₀` in the interior of `𝒲` at which
`χ_{n+1}(𝕋) ≠ 0`, and a fluctuation `A` of the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n` at which the
tests `χ^{(n)}(𝕋)` with the threshold `ϑ_n` do not vanish, under the hypotheses of
`prop:boundary-change`: for functions `Φ` and `Ψ` of the order `n` which agree where
`χ_n(Ω_n) = 1` (as the function `Φ` read by the step and the integrand of the old term), if `Ψ` is
continuous at the field `V_n(A; W₀)` of `eq:step-field`, then `W ↦ F(A; W)` (`fluctFactor`) is
continuous at `W₀`.

`sorry`.  Near `W₀` the field `W` lies in `𝒲` and `χ_{n+1}(𝕋) ≠ 0` there
(`continuousOn_regionTest_univ`), so that the tests of the step pass at `V_n(A; W)`
(`innerOuterFluct_mem_fluctDomain_and_stepTestsPass`; at `𝕋`, `ζ(∅) > 0`, `stepZeta_univ_pos`),
`χ_n(Ω_n) = χ_n(∅) = 1` there by `lem:old-tests`(i)
(`OldTestsConstants.Holds.labelTest_eq_regionTest_sdiff`), and
`F(A; W) = ζ(∅) e^{-g_n^{-2} 𝐆(V_n(A; W))} (𝒥/𝒥|_{A=0})(A; W) Ψ(V_n(A; W))`.  The field
`V_n(A; W)` is continuous in `W` on `𝒲` (`HistoryTests.continuousOn_stepField`), and so is the
Jacobian `𝒥` at the reference field `V^{ref}_W` (`continuousOn_fluctJacobian`,
`IsReferenceFamily`); the weight of the gauge fixing reads the mean transports of `V_n(A; W)`,
continuous where the tests of the step pass
(`Scales.continuousOn_meanTrans_fieldAverage_cubeOf`). -/
theorem continuousAt_fluctFactor_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ Ψ : GField G (C.cellNum n) → E}
    (hΦΨ : ∀ V, H.labelTest ℓ V = 1 → Φ V = Ψ V) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w₀ : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw₀ : T.regularSet Ω Vout ∈ 𝓝 w₀)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w₀ (T.outField Ω Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hAϑ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.stepFluct (.ofCascade Ω ∅ univ) A))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) univ) ≠ 0)
    (hΨ : ContinuousAt Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w₀ (T.outField Ω Vout))) :
    ContinuousAt (fun w ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) w₀ := by
  sorry

end HistoryTests.StepIdentitySetting

/-! ### The continuity of the new term of `(𝕋, ∅, 𝕋)` -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **Off the closure of `𝒲` the new term of `(𝕋, ∅, 𝕋)` vanishes near the block field** (Core,
`def:step-operation`, the factor `𝟏_{W ∈ 𝒲}`; `lem:step-term`): if the restriction `W` of a block
field lies off the closure of the set `𝒲` of the step, so do the restrictions of the block fields
near it, at which the integrand of the new term vanishes
(`StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet`).  At `Ω_{n+1} = 𝕋` there is no field
`V^{out}_n` (`Label.stepOutBonds_univ`), and without large fields the fields of the components
are a point, so that the condition is on `W` alone. -/
theorem integrand_newStepTerm_univ_eventuallyEq_zero (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : ∀ Vout, GField.restrict _ W ∉
      closure ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout)) :
    (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      =ᶠ[𝓝 W] 0 := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hU : IsOpen (GField.restrict _ ⁻¹'
      (closure ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) default))ᶜ) :=
    isClosed_closure.isOpen_compl.preimage (GField.continuous_restrict _)
  filter_upwards [hU.mem_nhds (hW default)] with V hV
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _), Pi.zero_apply]
  have hZ := Z_newStepTerm_univ c f T hT t' hΛ
  have hf := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
  have hy := DensityTerm.toBlock_blockEquiv_symm hZ hf V
  generalize ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv hZ hf).symm V = y
    at hy ⊢
  change t.stepTermField c f T (Label.univRegion hΛ) ∅ univ at y
  dsimp only [CoreTerm.stepTermIntegrand]
  obtain rfl : stepTermFibre y = φ := Subsingleton.elim _ _
  rw [stepTermW_eq_restrict_of_toBlock_eq hΛ hy, Subsingleton.elim (stepTermVout y) default]
  exact StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet fun h ↦ hV (subset_closure h)

/-- **Without large fields `Φ` is the integrand divided by `χ_n(Ω_n)`** (Core, the proof of
`lem:step-term`, "The integrand as a function of `V_n`"): every bond is a Haar bond, so that the
field of the term over a block field `V` at the fields `φ` of the components (a point) is the
field of the block coordinate over `V`, and `Φ(V) = F(V)/χ_n(Ω_n)(V)`. -/
theorem fibreReducedIntegrand_eq_div (hΛ : t.label.NoLargeFields) (φ : f.Fields)
    (V : GField G (C.cellNum n)) :
    f.fibreReducedIntegrand c φ V =
      t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V) /
        (c.historyTests.labelTest t.label V : ℂ) := by
  have h := Label.noLargeFields_iff_Z_eq_empty.1 hΛ
  have hV : GField.glue t.haarBonds (GField.restrict t.haarBonds V) (f.rest φ) = V :=
    GField.glue_restrict_of_mem_extensions fun b hb ↦
      absurd (by simp [Label.haarBonds_eq_univ_of_Z_eq_empty h]) hb
  have hx : (t.blockEquiv h ⟨f⟩).symm V = f.fibrePoint φ (GField.restrict t.haarBonds V) :=
    (DensityTerm.blockEquiv_symm_eq_iff h _).2 (by rw [toBlock_fibrePoint, hV])
  rw [DensityTerm.ComponentForm.fibreReducedIntegrand, CoreTerm.reducedIntegrand,
    CoreTerm.testFunction, hx, toBlock_fibrePoint, hV]

/-- **In the interior of `𝒲` the step carries the continuity of a term without large fields**
(Core, `lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`): if the integrand of a term
without large fields is continuous, in its block coordinate, at every field of a set `U`, then the
new term of `(𝕋, ∅, 𝕋)` is continuous in its block coordinate at every block field whose restriction
`W` lies in the interior of `𝒲` and whose fluctuations land in `U` almost surely (`fibreReach`),
under the hypotheses with which the step carries a factor (`StepFactorHyp`).  The Core states no
continuity of the new term, only its value at the trivial field.

Near `W` the factor `𝟏_{W ∈ 𝒲}` is `1`, and the new integrand is the outer weight
`χ_{n+1}(𝕋) e^{E₀} z^{(n)}` times the integral over the fluctuation (`regionOuterFactor_univ`).
The outer weight is continuous on `𝒲` (`StepIdentitySetting.continuousOn_stepOuterWeight_univ`).
Where `χ_{n+1}(𝕋)` vanishes at `W`, the outer weight tends to `0` and the integral is bounded
(`StepIdentitySetting.norm_regionInnerIntegral_univ_le`).  Elsewhere the integral is continuous by
dominated convergence (`StepIdentitySetting.continuousAt_regionInnerIntegral_univ`): at almost
every fluctuation `A` the field `V_n(A; W)` lands in `U` (`fibreReach`), and where the tests of
the fluctuation do not vanish the factors `F(A; W)` are continuous in `W`
(`StepIdentitySetting.continuousAt_fluctFactor_univ`), since there `Φ` is the old integrand
(`fibreReducedIntegrand_eq_div`, `lem:old-tests`(i)). -/
theorem continuousAt_integrand_newStepTerm_univ_of_mem_interior (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) W)
    (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U)
    (hint : ∀ Vout, GField.restrict _ W ∈
      interior ((T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout)) :
    ContinuousAt (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      W := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hΩ := Label.coe_univRegion (hk := hk) hΛ
  obtain ⟨B, hB, hN⟩ := hF.boundaryChange
  set S := T.componentFibre hT f φ
  let Ω : t.label.newRegions hk := Label.univRegion hΛ
  set Vo : t.label.stepOutBonds Ω → G.carrier := default
  set D := fluctDomain (β := t.label.regionUnitBonds Ω)
    c.historyTests.cubeTest.hG S.g (c.historyTests.stepRadius O n)
  -- the function under the operation: the outer weight times the integral over the fluctuation
  set N : ((t.label.stepCoordinateSets S.hLR Ω).coarse → G.carrier) → ℂ :=
    fun w ↦ c.historyTests.stepOuterWeight t.label S.hLR Ω
        (S.W Ω).sites S.V S.g w (S.outField Ω Vo) •
      (S.fibreStep (.ofCascade Ω ∅ univ) w Vo).regionInnerIntegral univ
        (c.historyTests.ϑ n) (D.indicator fun A ↦ S.fluctFactor Ω
          (f.fibreReducedIntegrand c φ) A w (S.outField Ω Vo)) default
  have hw₀ := mem_interior_iff_mem_nhds.1 (hint default)
  -- near `W` the new integrand is `N` at the restriction of the block field
  have heq : (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V)) =ᶠ[𝓝 W]
      fun V ↦ N (GField.restrict _ V) := by
    have hU : IsOpen (GField.restrict _ ⁻¹' interior (S.regularSet Ω default)) :=
      isOpen_interior.preimage (GField.continuous_restrict _)
    filter_upwards [hU.mem_nhds (hint default)] with V hV
    rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
    have := (Label.StepChoice.ofCascade Ω ∅ univ).isEmpty_outerBonds_univ
    have hZ := Z_newStepTerm_univ c f T hT t' hΛ
    have hf := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
    have hy := DensityTerm.toBlock_blockEquiv_symm hZ hf V
    generalize ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv hZ hf).symm V =
      y at hy ⊢
    change t.stepTermField c f T (Label.univRegion hΛ) ∅ univ at y
    dsimp only [CoreTerm.stepTermIntegrand]
    obtain rfl : stepTermFibre y = φ := Subsingleton.elim _ _
    rw [stepTermW_eq_restrict_of_toBlock_eq hΛ hy, Subsingleton.elim (stepTermVout y) default,
      StepIdentitySetting.stepTermIntegrand_of_mem (interior_subset hV)
        (BoundaryChangeStep.mem_outerPreDomain_univ _ hΩ rfl _),
      BoundaryChangeStep.regionOuterFactor_univ _ hΩ rfl, mul_one,
      Subsingleton.elim (stepTermAout y) default]
    rfl
  refine ContinuousAt.congr ?_ heq.symm
  refine ContinuousAt.comp (g := N) ?_ (GField.continuous_restrict _).continuousAt
  -- the outer weight is continuous on `𝒲`
  have hO := (S.continuousOn_stepOuterWeight_univ hΩ default).continuousAt hw₀
  by_cases hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites
      Ω) (c.historyTests.stepNewField t.label S.hLR Ω
        (GField.restrict _ W) (S.outField Ω default)) = 0
  · -- `χ_{n+1}(𝕋) = 0` at `W`: the outer weight tends to `0`, the integral is bounded
    have h0 : c.historyTests.stepOuterWeight t.label S.hLR Ω
        (S.W Ω).sites S.V S.g (GField.restrict _ W)
        (S.outField Ω default) = 0 := by
      rw [HistoryTests.stepOuterWeight, hχ, zero_mul, zero_mul]
    obtain ⟨M, hM⟩ := hF.bounded
    obtain ⟨b, hb⟩ := S.exists_norm_fluctFactor_le (Φ := f.fibreReducedIntegrand c φ)
      ⟨M, fun V ↦ hM _⟩ Ω
    have hO0 : Tendsto (fun w ↦ c.historyTests.stepOuterWeight t.label S.hLR Ω (S.W Ω).sites S.V
        S.g w (S.outField Ω Vo)) (𝓝 (GField.restrict _ W)) (𝓝 0) := h0 ▸ hO.tendsto
    have hN0 : N (GField.restrict _ W) = 0 := by
      dsimp only [N]
      rw [h0, zero_smul]
    change Tendsto N _ (𝓝 (N _))
    rw [hN0]
    refine hO0.zero_smul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (a := volume.real D * b) ?_)
    filter_upwards [hw₀] with w hw
    exact S.norm_regionInnerIntegral_univ_le (hb default w hw) _ _
  -- `χ_{n+1}(𝕋) ≠ 0` at `W`: the integral is continuous by dominated convergence, at the
  -- fluctuations which land in `U`, where `Φ` is the old integrand once `χ_n(Ω_n) = 1`
  obtain ⟨M, hM⟩ := hF.bounded
  have hΦΨ (V : GField G (C.cellNum n)) (hV : c.historyTests.labelTest t.label V = 1) :
      f.fibreReducedIntegrand c φ V =
        t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V) := by
    rw [fibreReducedIntegrand_eq_div hΛ, hV, Complex.ofReal_one, div_one]
  have hfib := ((S.mem_fibreReach_univ_iff hΩ).1 hW default).resolve_left
    fun h ↦ h (interior_subset_closure (hint default))
  refine hO.smul (S.continuousAt_regionInnerIntegral_univ
    (f.measurable_fibreReducedIntegrand_right c φ).stronglyMeasurable ⟨M, fun V ↦ hM _⟩ hw₀ ?_
    default)
  filter_upwards [hfib.2, ae_restrict_mem (measurableSet_fluctDomain _ _)] with A hAU hAD hAϑ
  exact S.continuousAt_fluctFactor_univ hΩ hB hN (hF.boundaryHull_subset _) hF.ϑ_le hΦΨ hw₀ hχ
    hAD hAϑ (hc _ hAU)

variable (c f T hT t') in
/-- **The top layer of the data of the new term of `(𝕋, ∅, 𝕋)` is its block field** (Core,
`def:step-operation`, the proof of `thm:step-identity`): the data of the new term carry
`(W, M(V^{out}_n))` on the layer `n + 1`, which is the block field. -/
theorem data_newStepTerm_univ_blockEquiv_symm_succ (hΛ : t.label.NoLargeFields)
    (V : GField G (C.cellNum (n + 1))) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V) (n + 1) = V := by
  have hy := DensityTerm.toBlock_blockEquiv_symm (Z_newStepTerm_univ c f T hT t' hΛ)
    (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ) V
  exact Data.withStep_succ.trans hy

/-- **The lower layers of the data of the new term of `(𝕋, ∅, 𝕋)` are fixed** (Core,
`def:step-operation`): without large fields the fibre of the component form is a point, and at
`Ω_{n+1} = 𝕋` so is the field `V^{out}_n`, so that the data of the new term on the layers `i ≤ n`
are the same at all its fields. -/
theorem stepTermData_univ_of_le (hΛ : t.label.NoLargeFields) {i : ℕ} (hi : i ≤ n)
    (y y' : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ) :
    t.stepTermData c f T (Label.univRegion hΛ) ∅ univ y i =
      t.stepTermData c f T (Label.univRegion hΛ) ∅ univ y' i := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty (Label.noLargeFields_iff_Z_eq_empty.1 hΛ)
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have h1 : stepTermFibre y = stepTermFibre y' := Subsingleton.elim _ _
  have h2 : stepTermVout y = stepTermVout y' := Subsingleton.elim _ _
  simp only [stepTermData, stepNewData, Data.withStep_of_ne_succ (show i ≠ n + 1 by omega),
    stepTermOutField, h1, h2]

variable (c f T hT t') in
/-- **The lower layers of the data of the new term of `(𝕋, ∅, 𝕋)` are fixed**
(`stepTermData_univ_of_le`). -/
theorem data_newStepTerm_univ_of_le (hΛ : t.label.NoLargeFields) {i : ℕ} (hi : i ≤ n)
    (y y' : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data y i =
      (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data y' i :=
  stepTermData_univ_of_le hΛ hi y y'

/-- **On `𝒲` the factor of a history of the new term is continuous** (Core, `thm:step-density`,
the factor `F_{n+1}`; [WL] `eq:history-factor`; the proof of `lem:step-term`): the factor
`exp(c A(φ_{n+1}, U_{n+1}))` of the new term of `(𝕋, ∅, 𝕋)` (`historyFactor`) is continuous in its
block coordinate at every block field whose restriction `W` lies in `𝒲`.  The Core states no
continuity of the factor, only its value at the trivial field.

The new label is that of `ℓ₀` (`label_newStepTerm_univ`), whose data are regular as soon as the
plaquettes of the block field are small (`Label.isRegularData_top_of_plaqSmallOn`).  On `𝒲` they
are at most `ε' < a^v_1` (`StepIdentitySetting.plaqSmallOn_of_restrict_mem_regularSet_univ`,
`newDataConstant_lt_a₁v`), so the data are regular with `a^v_1` near `W`
(`Scales.PlaqSmallOn.eventually_nhds`).  The data move continuously with the block field
(`data_newStepTerm_univ_blockEquiv_symm_succ`, `data_newStepTerm_univ_of_le`), and the factor is a
continuous function of regular data (`continuousOn_historyFactor_comp`, from `thm:minimiser`(ii) and
the gauge invariance of the action). -/
theorem continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet
    (hΛ : t.label.NoLargeFields) (a : ℝ) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : ∀ Vout, GField.restrict _ W ∈
      (T.componentFibre hT f φ).regularSet (Label.univRegion hΛ) Vout) :
    ContinuousAt (fun V ↦ (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).historyFactor a
      (((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
        (Z_newStepTerm_univ c f T hT t' hΛ)
        (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V))
      W := by
  set g := fun V ↦ ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).blockEquiv
    (Z_newStepTerm_univ c f T hT t' hΛ)
    (nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ)).symm V
  have hd (i : ℕ) (hi : i ≤ n + 1) : Continuous fun V ↦
      (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g V) i := by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp only [data_newStepTerm_univ_of_le c f T hT t' hΛ (Nat.lt_succ_iff.1 hi) _ (g W)]
      exact continuous_const
    · simp only [g, data_newStepTerm_univ_blockEquiv_symm_succ]
      exact continuous_id
  have hB (V : GField G (C.cellNum (n + 1))) :
      ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g V)).background =
        ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).data (g W)).background := by
    simp only [Data.background, data_newStepTerm_univ_of_le c f T hT t' hΛ (Nat.zero_le n) (g V)
      (g W)]
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  refine (continuousOn_historyFactor_comp
    (hasAxialBackground_newStepTerm t c f T hT (Label.univRegion hΛ) ∅ t' univ) T.minimiserSetting
    n.succ_pos hd hB a).continuousAt ?_
  have hsmall := (T.componentFibre hT f φ).plaqSmallOn_of_restrict_mem_regularSet_univ
    (Label.coe_univRegion hΛ) (hW default) univ
  filter_upwards [hsmall.eventually_nhds (T.componentFibre hT f φ).newDataConstant_lt_a₁v]
    with V hV
  show IsRegularData _ _ _ _ _
  rw [label_newStepTerm_univ hΛ]
  refine Label.isRegularData_top_of_plaqSmallOn _ _ ?_
  rwa [data_newStepTerm_univ_blockEquiv_symm_succ]

/-- **The step carries the continuity of a term without large fields to the region which its
fluctuations reach** (Core, `lem:step-term`, `def:step-operation`, `thm:step-density`; [WL]
`sec:reference-gas`): if the integrand of a term without large fields is continuous, in its block
coordinate, at every field of a set `U`, then the new term of `(𝕋, ∅, 𝕋)`, times the factor `F` of
a history with any coefficient `a` (`mulFactor`), is continuous in its block coordinate at every
block field of `fibreReach (𝕋) U`, under the hypotheses with which the step carries a factor
(`StepFactorHyp`).  The source states the value of the new term at the trivial field only; the
continuity on a region is the form in which it is carried from one order to the next.

The two cases of `fibreReach`: off the closure of `𝒲` the new term vanishes near the block field
(`integrand_newStepTerm_univ_eventuallyEq_zero`), and with it the product with the factor; in the
interior of `𝒲` the new term (`continuousAt_integrand_newStepTerm_univ_of_mem_interior`) and the
factor (`continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`) are continuous.  The factor
alone is not asked for off `𝒲`, where the background need not be continuous. -/
theorem continuousAt_integrand_mulFactor_newStepTerm_univ (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) W)
    (a : ℝ) (φ : f.Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ (T.componentFibre hT f φ).fibreReach (Label.univRegion hΛ) U)
    (hf : Nonempty ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).ComponentForm) :
    ContinuousAt (fun V ↦ ((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
      a).integrand ((((t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).mulFactor
        a).blockEquiv (Z_newStepTerm_univ c f T hT t' hΛ) hf).symm V))
      W := by
  have := Label.isEmpty_stepOutBonds_univRegion (hk := hk) hΛ
  have hf' := nonempty_componentForm_newStepTerm_univ c f T hT t' hΛ
  have hZ := Z_newStepTerm_univ c f T hT t' hΛ
  simp only [blockEquiv_mulFactor_symm_apply
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ) a hZ hf hf', integrand_mulFactor]
  rcases ((T.componentFibre hT f φ).mem_fibreReach_univ_iff (Label.coe_univRegion hΛ)).1 hW
    default with h | h
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [integrand_newStepTerm_univ_eventuallyEq_zero hΛ hF φ
      (Unique.forall_iff.2 h)] with V hV
    rw [hV, Pi.zero_apply, zero_mul]
  · exact (continuousAt_integrand_newStepTerm_univ_of_mem_interior hΛ hF hc φ hW
      (Unique.forall_iff.2 h.1)).mul
      (continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet hΛ a φ
        (Unique.forall_iff.2 (interior_subset h.1)))

end CoreTerm

/-! ### The term of `F T ϱ` -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields is continuous on
the region which the fluctuations reach** (Core, `lem:step-term`, `thm:step-density`; [WL]
`sec:reference-gas`; `CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ`), if the old term
is continuous on `U`. -/
theorem continuousAt_integrand_term_mulFactor_step_univ (σ : ϱ.StepData c hk) (a : ℝ)
    {i : ϱ.Index} (hΛ : (ϱ.term i).label.NoLargeFields)
    (hF : (ϱ.term i).StepFactorHyp c (σ.setting i)) {U : Set (GField G (C.cellNum n))}
    (hc : ∀ W ∈ U, ContinuousAt (fun V ↦ (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm V)) W)
    (φ : (σ.componentForm i).Fields) {W : GField G (C.cellNum (n + 1))}
    (hW : W ∈ ((σ.setting i).componentFibre (σ.hasReferenceFamilies i) (σ.componentForm i)
      φ).fibreReach (Label.univRegion hΛ) U)
    (hf : Nonempty (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).ComponentForm) :
    ContinuousAt (fun V ↦ (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand
      (((((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).blockEquiv
        (Label.Z_eq_empty_of_eq_top (label_term_mulFactor_step_univ σ a hΛ)) hf).symm V)) W :=
  CoreTerm.continuousAt_integrand_mulFactor_newStepTerm_univ hΛ hF hc a φ hW hf

end Density

end WilsonLoop

end CoreLean
