module

public import CoreLean.WilsonLoop.Core.HistoryFactorContinuity
public import CoreLean.WilsonLoop.Core.OldTestsCubes
public import CoreLean.WilsonLoop.Core.StepOuterWeightContinuity
public import CoreLean.WilsonLoop.Core.TrivialStepTerm
public import CoreLean.WilsonLoop.Core.TrivialTermPositive
/-!
# The step of the trivial term at `Ω_{n+1} = 𝕋` is continuous on `𝒲`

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
* `HistoryTests.StepIdentitySetting.continuousAt_regionInnerIntegral_univ`: at `Λ_{n+1} = 𝕋` the
  integral over the fluctuation is continuous in `W` where its factors are, almost everywhere.

The continuity of these factors is in `Core/TrivialStepFactorContinuity.lean`, and that of the new
term in `Core/TrivialStepTermContinuity.lean`.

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

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
