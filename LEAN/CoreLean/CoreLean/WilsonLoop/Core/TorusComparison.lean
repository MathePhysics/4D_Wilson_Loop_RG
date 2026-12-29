module

public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.SeqDomComparison
public import CoreLean.WilsonLoop.Core.TorusProblemBridge
public import CoreLean.WilsonLoop.Core.RegularFieldsAntitone

/-!
# A critical configuration is minimal for its averages — `prop:comparison`(i) on the torus

Core `prop:comparison`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`): if a field `U` is critical
for a sequence of domains `{Ω_j}` and `{Ω'_j}` is a second sequence with `Ω'_j ⊆ Ω_j`, then `U` is
a minimal configuration of the second sequence for its own averages `V'_0 = M^j(U)` on the layers
of the second sequence, as soon as these data are regular.  With `thm:minimiser`(ii) (the critical
and the minimal configurations form one orbit of `𝒢_𝐁`), the minimal configuration of the
averages is `U` up to a transformation of `𝒢_𝐁` of the second sequence.  This file states both on
the torus (the support `W = 𝕋`), for our notions of `Core/Variational.lean` and
`Core/CriticalFields.lean`, and specialises them to the torus sequences
`𝕋 = Ω_1 = ⋯ = Ω_p` of two orders `j ≤ p`: **the minimal configuration of the averages of the
order `j` of a critical configuration of the order `p` lies in the orbit of that configuration**
(`IsCritical.restrict_stepBackgroundField_torus_mem_orbit`), in particular for the minimal
configuration `U_p(V)` itself (`restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.criticalField_of_Ω_subset`,
  `CoreLean.WilsonLoop.DomainSeq.regularField_of_Ω_subset`: a critical (a regular) configuration
  in upstream's sense of a sequence of domains is one of every sequence with the same scales and
  smaller domains (with `DomainSeq.regularFields_subset_of_Ω_subset` for `𝔘_W(α)`).
* `CoreLean.WilsonLoop.DomainSeq.restrict_univ_mem_orbit_detGauges_iff`: the `𝒢_𝐁`-orbits of
  the fields of the torus are those of the gauge fields.
* `CoreLean.WilsonLoop.isCritical_restrict_univ_iff_criticalField`: a field of the torus is
  critical in `𝔘(α) ∩ 𝔙(V)` iff it lies there and is upstream's `CriticalField`.
* `CoreLean.WilsonLoop.IsCritical.of_Ω_subset`: **`prop:comparison`(i), the criticality.**
* `CoreLean.WilsonLoop.CriticalOrbit.isMinimal_of_isCritical`: under `thm:minimiser`(i), (ii),
  for regular data the critical fields are minimal (`MinimalOrbit.isMinimal_of_isCritical`).
* `CoreLean.WilsonLoop.IsCritical.isMinimal_of_Ω_subset`: **`prop:comparison`(i)** on the torus.
* `CoreLean.WilsonLoop.DomainSeq.isRegularData_torus_ofLayer_fieldAverage`: the averages of the
  order `j` of a field of `𝔘(α)`, `α ≤ c₂`, are data of the torus sequence of the order `j`
  regular with the constant `2α` (`prop:regular-averages`(ii)).
* `CoreLean.WilsonLoop.IsCritical.restrict_stepBackgroundField_mem_orbit`: under
  `thm:minimiser`, a critical configuration of the torus is in the `𝒢_𝐁`-orbit of the minimal
  configuration in the axial gauge (`thm:minimiser`(ii)).
* `CoreLean.WilsonLoop.IsCritical.restrict_stepBackgroundField_torus_mem_orbit`,
  `CoreLean.WilsonLoop.restrict_stepBackgroundField_torus_fieldAverage_mem_orbit`: the minimal
  configuration of the averages of the order `j` is in the `𝒢_𝐁`-orbit of the configuration.

## Implementation notes

* **The torus.**  The Core states `prop:comparison` for a second sequence with a support `W`
  (and a first one with a support `W₁ ⊇ W`); here both problems are posed on the torus, the case
  used by the torus settings of the steps.  The criticality transfers through upstream's
  `retained_comparison_restrict_critical` (`CriticalField.of_Ω_subset`,
  `Core/SeqDomComparison.lean`), which upstream states on supports `W ⊆ W₁`.  The version on a
  support is `IsRestrictionComparison.isMinimal` (`Core/MinimiserComparison.lean`), for block
  sizes and separations beyond a bound.  The two sequences share the scales and may differ in the
  block size `L^e` and the separation `R`.
* **The data of the second sequence.**  The Core takes `V'_0 = M^j(U)` on the layers of the second
  sequence; `IsCritical.of_Ω_subset` takes any data `V'` with `U ∈ 𝔙'(V')`, and on the torus
  sequence of the order `j` the data are `Data.ofLayer j (M^j U)`
  (`DomainSeq.restrict_univ_mem_fieldsWithData_torus_ofLayer`).
* **The regularity of the averages** is a hypothesis of `prop:comparison`; on the torus sequences
  it follows from `prop:regular-averages`(ii), and the minimal configuration `U_p(V)` of data
  regular with `ε` is in `𝔘(B₃ ε)`, so its averages are regular with `2 B₃ ε`.

## References

* Core `prop:comparison`(i), `thm:minimiser`(i), (ii), `def:minimal`, `def:regular-fields`,
  `def:regular-data`, `prop:regular-averages`(ii).
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SequenceIndex RetainedGauge RetainedVariational SupportField

/-! ### Nested sequences of domains -/

section Nested

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}

namespace DomainSeq

variable [NeZero N] [NeZero R] [NeZero R']

/-- **A critical configuration of a sequence of domains is critical for every sequence with the
same scales and smaller domains** (Core, `prop:comparison`(i), the criticality: the kernel of the
averages of the smaller sequence lies in that of the larger one; upstream's
`retained_comparison_restrict_critical` on the support of all the fine sites).  The block sizes
and the separations of the two sequences may differ. -/
theorem criticalField_of_Ω_subset (hG : G.LieInput) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') {U : Config N S.size}
    (hU : CriticalField D.toSeqDom hG (U.cast D.size_eq_N0)) :
    CriticalField D'.toSeqDom hG (U.cast D'.size_eq_N0) :=
  CriticalField.of_Ω_subset (S := D.toSeqDom) (T := D'.toSeqDom) hG rfl rfl rfl hRM hRM'
    (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx) hU

/-- **A regular configuration of a sequence of domains is regular, with the same constant, for
every sequence with the same scales and smaller domains** (Core, `prop:comparison`(i), the
regularity; upstream's `retained_comparison_restrict_regular` on the support of all the fine
sites).  The block sizes and the separations of the two sequences may differ. -/
theorem regularField_of_Ω_subset (hG : G.LieInput) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {α : ℝ}
    (hα : 0 ≤ α) {U : Config N S.size}
    (hU : RegularField D.toSeqDom hG (U.cast D.size_eq_N0) α) :
    RegularField D'.toSeqDom hG (U.cast D'.size_eq_N0) α :=
  RegularField.of_Ω_subset (S := D.toSeqDom) (T := D'.toSeqDom) hG rfl rfl rfl
    (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx) hα hU

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- The domains of the torus sequences grow with the order. -/
theorem torus_Ω_subset_torus_Ω {p q : ℕ} {hp : p ≤ S.k} {hq : q ≤ S.k} (h : p ≤ q) (j : ℕ) :
    (torus S e he R p hp).Ω j ⊆ (torus S e he R q hq).Ω j := by
  simp only [torus_Ω]
  split_ifs <;> first | exact Finset.Subset.rfl | exact Finset.empty_subset _ | omega

end DomainSeq

end Nested

/-- **The `𝒢_𝐁`-orbits of the fields of the torus** are those of the gauge fields: the restriction
of `U'` to the torus lies in the orbit of that of `U` iff `U' = u • U` for some `u ∈ 𝒢_𝐁`. -/
theorem DomainSeq.restrict_univ_mem_orbit_detGauges_iff {G : GaugeGroup N} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {U U' : GField G S.size} :
    restrict Finset.univ U' ∈ MulAction.orbit (D.detGauges G) (restrict Finset.univ U) ↔
      ∃ u ∈ D.detGauges G, U' = u • U := by
  rw [DomainSeq.mem_orbit_detGauges_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  have h' := congrArg (SupportField.extend (1 : GField G S.size))
    (h.trans (SupportField.restrict_gauge Finset.univ U u).symm)
  rwa [extend_restrict_univ, extend_restrict_univ, ← GField.smul_eq_gauge] at h'

/-! ### `prop:comparison`(i) on the torus -/

section Comparison

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {α : ℝ}
  {V V' : Data G S} {U : GField G S.size}

/-- **The critical fields of the torus**: a field of the torus is critical in `𝔘(α) ∩ 𝔙(V)`
(Core `def:minimal`(i)) iff it lies in this set and its configuration is upstream's
`CriticalField`, with no condition on the sequence or on `α` (`IsCritical.criticalField_cast` is
the direction from left to right). -/
theorem isCritical_restrict_univ_iff_criticalField :
    IsCritical hr D Finset.univ hG α V (restrict Finset.univ U) ↔
      restrict Finset.univ U ∈ constraintSet hr D Finset.univ hG α V ∧
        CriticalField D.toSeqDom hG (U.toConfig.cast D.size_eq_N0) := by
  rw [isCritical_iff, toSupported_restrict, DomainSeq.image_cast_univ,
    supportedCriticalField_restrictSupport_univ_iff]

/-- **`prop:comparison`(i), the criticality, on the torus** (Core): a field critical in
`𝔘(α) ∩ 𝔙(V)` for a sequence `D` is critical in `𝔘'(α) ∩ 𝔙'(V')` for every sequence `D'` with the
same scales and smaller domains, `Ω'_j ⊆ Ω_j` (and its own block size and separation), and every
data `V'` of `D'` which it has (in the Core, its averages `V'_0 = M^j(U)` on the layers of `D'`).
The forms of the kernel of the averages of `D'` lie in that of `D`
(`DomainSeq.criticalField_of_Ω_subset`), and the bounds of `D'` are read on fewer plaquettes and
bonds (`DomainSeq.regularFields_subset_of_Ω_subset`).  The Core states it for a second sequence
with a support; that version is `IsRestrictionComparison.isMinimal`
(`Core/MinimiserComparison.lean`). -/
theorem IsCritical.of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (h : IsCritical hr D Finset.univ hG α V (restrict Finset.univ U))
    (hV' : restrict Finset.univ U ∈ fieldsWithData hr D' Finset.univ V') :
    IsCritical hr D' Finset.univ hG α V' (restrict Finset.univ U) :=
  isCritical_restrict_univ_iff_criticalField.2
    ⟨⟨DomainSeq.regularFields_subset_of_Ω_subset D D' hΩ _ hG α h.1.1, hV'⟩,
      DomainSeq.criticalField_of_Ω_subset hG hΩ hRM hRM' h.criticalField_cast⟩

omit [NeZero N] [NeZero R'] in
/-- **The critical fields are minimal** (Core `thm:minimiser`(ii): the critical configurations in
`𝔘_W(a^v_0) ∩ 𝔙_W(V)` form the orbit under `𝒢_𝐁` of the minimal configuration of (i)): under
`CriticalOrbit`, for data regular with a constant `0 ≤ ε₁ ≤ a^v_1`, a critical field is minimal,
being the transform by an element of `𝒢_𝐁` of a minimal field, and `𝒢_𝐁` preserving the minimal
fields (`IsMinimal.gauge_of_mem_detGauges`).  The statement (i′) of `MinimalOrbit` is not needed;
the converse, `MinimalOrbit.isCritical_of_isMinimal`, uses it. -/
theorem CriticalOrbit.isMinimal_of_isCritical {W : Finset (Site S.size)} {a₀v a₁v B₃ ε₁ : ℝ}
    (H : CriticalOrbit hr D W hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) {U : SupportField G W} (hU : IsCritical hr D W hG a₀v V U) :
    IsMinimal hr D W hG a₀v V U := by
  obtain ⟨U₀, -, hmin₀, horb⟩ := H V ε₁ hε₁₀ hε₁ hV
  have hU₀ : U ∈ MulAction.orbit (D.detGauges G) U₀ := horb ▸ hU
  obtain ⟨u, hu, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 hU₀
  exact hmin₀.gauge_of_mem_detGauges hRM hWL hu

omit [NeZero N] [NeZero R'] in
/-- **The critical fields are minimal** under `MinimalOrbit`
(`CriticalOrbit.isMinimal_of_isCritical` through `MinimalOrbit.criticalOrbit`). -/
theorem MinimalOrbit.isMinimal_of_isCritical {W : Finset (Site S.size)} {a₀v a₁v B₃ ε₁ : ℝ}
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hV : IsRegularData hr D W V ε₁) {U : SupportField G W} (hU : IsCritical hr D W hG a₀v V U) :
    IsMinimal hr D W hG a₀v V U :=
  H.criticalOrbit.isMinimal_of_isCritical hRM hWL hε₁₀ hε₁ hV hU

/-- **`prop:comparison`(i) on the torus** (Core): a field critical in `𝔘(a^v_0) ∩ 𝔙(V)` for a
sequence `D` is a minimal configuration of every sequence `D'` with the same scales and smaller
domains for its data `V'` there (its averages on the layers of `D'`), when these are regular with a
constant `0 ≤ ε₁ ≤ a^v_1` and `thm:minimiser`(i), (ii) holds for `D'` (`CriticalOrbit`). -/
theorem IsCritical.isMinimal_of_Ω_subset {a₀v a₁v B₃ ε₁ : ℝ} (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (H : CriticalOrbit hr D' Finset.univ hG a₀v a₁v B₃)
    (h : IsCritical hr D Finset.univ hG a₀v V (restrict Finset.univ U))
    (hV' : restrict Finset.univ U ∈ fieldsWithData hr D' Finset.univ V') (hε₁₀ : 0 ≤ ε₁)
    (hε₁ : ε₁ ≤ a₁v) (hreg : IsRegularData hr D' Finset.univ V' ε₁) :
    IsMinimal hr D' Finset.univ hG a₀v V' (restrict Finset.univ U) :=
  H.isMinimal_of_isCritical hRM' D'.containsLayerBlocks_univ hε₁₀ hε₁ hreg
    (h.of_Ω_subset hΩ hRM hRM' hV')

end Comparison

/-! ### The averages of a field as data of a torus sequence -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **A field of the torus has its averages as data of the torus sequence**: the restriction of
`U` lies in `𝔙(V)` of the torus sequence of the order `j` for the data `V = Data.ofLayer j (M^j U)`
on its only layer `Γ_j = T^{(j)}` (`torus_mem_fieldsWithData_univ_iff`). -/
theorem restrict_univ_mem_fieldsWithData_torus_ofLayer {j : ℕ} (hj : j ≤ S.k)
    (U : GField G S.size) :
    restrict Finset.univ U ∈ fieldsWithData hr (torus S e he R j hj) Finset.univ
      (Data.ofLayer j (fieldAverage S hr j hj U)) := by
  rw [torus_mem_fieldsWithData_univ_iff, extend_restrict_univ, Data.ofLayer_same]

variable [NeZero N] {hr} in
/-- **The averages of a regular field are regular data** (Core `def:regular-data`; the corollary
for the fields of `𝔘(α)` of `prop:regular-averages`(ii), which is
`plaqDev_fieldAverage_le_two_mul_of_cells`): if `U ∈ 𝔘(α)` for the torus sequence of the order
`j`, `0 ≤ α ≤ c₂`, then its averages `M^j U` are data of the torus sequence of the order `j`
regular with the constant `2α`: the plaquettes of `U` are at most `α (a₀/a_j)²`, `Ω_j` being the
torus, and those of `M^j U` at most `2α`. -/
theorem isRegularData_torus_ofLayer_fieldAverage {hG : G.LieInput} {j : ℕ} (hj : j ≤ S.k)
    {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : restrict Finset.univ U ∈ regularFields (torus S e he R j hj) Finset.univ hG α) :
    IsRegularData hr (torus S e he R j hj) Finset.univ
      (Data.ofLayer j (fieldAverage S hr j hj U)) (2 * α) := by
  rw [torus_isRegularData_univ_iff, Data.ofLayer_same]
  have hU' := hU.1 j hj
  rw [torus_Ω_of_le le_rfl, Finset.inter_univ, extend_restrict_univ] at hU'
  intro q _
  refine plaqDev_fieldAverage_le_two_mul_of_cells S hr hj CubeGrid.isUnion_univ le_rfl hα hc
    (fun x ν ρ hx ↦ plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hU' hx) q
    (Finset.subset_univ _)

end DomainSeq

/-! ### The minimal configuration of the averages of a critical configuration -/

section Orbit

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {hG : G.LieInput}
  {𝔱 𝔱' : TransportRule G S} {a₀v a₁v B₃ : ℝ} {p j : ℕ} {hp : p ≤ S.k} {hj : j ≤ S.k}

omit [NeZero N] in
/-- **A critical configuration is in the orbit of the minimiser** (Core, `thm:minimiser`(ii)):
under `MinimalOrbit` on the torus, for data regular with a constant `0 ≤ ε₁ ≤ a^v_1`, the minimal
configuration in the axial gauge of a rule `𝔱` (`stepBackgroundField`) lies in the `𝒢_𝐁`-orbit of
every field critical in `𝔘(a^v_0) ∩ 𝔙(V)`. -/
theorem IsCritical.restrict_stepBackgroundField_mem_orbit {D : DomainSeq S e he R}
    (hRM : 2 * S.L ≤ R * S.L ^ e) (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) {V : Data G S}
    {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D Finset.univ V ε₁)
    {U : GField G S.size} (hU : IsCritical hr D Finset.univ hG a₀v V (restrict Finset.univ U))
    (𝔱 : TransportRule G S) :
    restrict Finset.univ (stepBackgroundField hr D Finset.univ hG 𝔱 a₀v a₁v V) ∈
      MulAction.orbit (D.detGauges G) (restrict Finset.univ U) := by
  have hmin := isMinimal_axialMinimiser (𝔱 := 𝔱) hRM D.containsLayerBlocks_univ
    D.containsΩOneBonds_univ H (hε₁₀.trans hε₁) (hV.mono hε₁)
  rw [stepBackgroundField, restrict_extend]
  exact MulAction.mem_orbit_symm.1 ((H.isCritical_iff_mem_orbit hε₁₀ hε₁ hV hmin _).1 hU)

/-- **A critical configuration of the torus sequence of the order `p` is, up to `𝒢_𝐁`, the minimal
configuration of its averages of every order `j ≤ p`** (Core `prop:comparison`(i) with
`thm:minimiser`(ii); the argument of the Core in the proof of `prop:r-local-terms`(i)): let `U` be
critical in `𝔘(a^v_0) ∩ 𝔙(V)` for the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` and lie in `𝔘(α)` with
`0 ≤ α ≤ c₂` and `2α ≤ a^v_1`.  Then the minimal configuration `U_j(M^j U)` in the axial gauge of
a rule `𝔱` (`stepBackgroundField`) of the torus sequence of the order `j` for the data `M^j U`
lies in the orbit of `U` under the group `𝒢_𝐁` of that sequence, when `thm:minimiser` holds for it
(`MinimalOrbit`).  `U` is critical for the sequence of the order `j` with the data `M^j U`
(`IsCritical.of_Ω_subset`), these data are regular with the constant `2α`
(`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), and the critical fields form the orbit of
the minimal one (`IsCritical.restrict_stepBackgroundField_mem_orbit`). -/
theorem IsCritical.restrict_stepBackgroundField_torus_mem_orbit (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr (DomainSeq.torus S e he R j hj) Finset.univ hG a₀v a₁v B₃)
    (hjp : j ≤ p) {U : GField G S.size} {V : Data G S} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (h2α : 2 * α ≤ a₁v)
    (hU : restrict Finset.univ U ∈ regularFields (DomainSeq.torus S e he R p hp) Finset.univ hG α)
    (hcrit : IsCritical hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v V
      (restrict Finset.univ U)) :
    restrict Finset.univ (stepBackgroundField hr (DomainSeq.torus S e he R j hj) Finset.univ hG 𝔱
        a₀v a₁v (Data.ofLayer j (fieldAverage S hr j hj U))) ∈
      MulAction.orbit ((DomainSeq.torus S e he R j hj).detGauges G) (restrict Finset.univ U) := by
  have hΩ := DomainSeq.torus_Ω_subset_torus_Ω (S := S) (e := e) (he := he) (R := R) (hp := hj)
    (hq := hp) hjp
  have hreg := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := hr) hj hα hc
    (DomainSeq.regularFields_subset_of_Ω_subset _ _ hΩ _ hG α hU)
  exact IsCritical.restrict_stepBackgroundField_mem_orbit hRM H (by positivity) h2α hreg
    (hcrit.of_Ω_subset hΩ hRM hRM
      (DomainSeq.restrict_univ_mem_fieldsWithData_torus_ofLayer hr hj U)) 𝔱

/-- **The minimal configuration of the averages of `U_p(V)` is a `𝒢_𝐁`-transform of `U_p(V)`**
(Core `prop:comparison`(i) with `thm:minimiser`(ii), the argument of the Core in the proof of
`prop:r-local-terms`(i)): for data `V` of the torus sequence of the order `p` regular with a
constant `0 ≤ ε ≤ a^v_1`, `2 B₃ ε ≤ a^v_1`, `B₃ ε ≤ c₂`, `B₃ ≥ 0`, and every order `j ≤ p`, the
minimal configuration `U_j(M^j U_p(V))` of the torus sequence of the order `j` for the averages of
the minimal configuration `U_p(V)` lies in the orbit of `U_p(V)` under the group `𝒢_𝐁` of that
sequence, when `thm:minimiser` holds for both sequences (`MinimalOrbit`).  `U_p(V)` is minimal,
hence critical, and in `𝔘(B₃ ε)` (`thm:minimiser`(i)), and
`IsCritical.restrict_stepBackgroundField_torus_mem_orbit` applies with `α = B₃ ε`.  The axial gauges
of the two minimisers may be those of two rules `𝔱`, `𝔱'`. -/
theorem restrict_stepBackgroundField_torus_fieldAverage_mem_orbit (hRM : 2 * S.L ≤ R * S.L ^ e)
    (Hp : MinimalOrbit hr (DomainSeq.torus S e he R p hp) Finset.univ hG a₀v a₁v B₃)
    (Hj : MinimalOrbit hr (DomainSeq.torus S e he R j hj) Finset.univ hG a₀v a₁v B₃)
    (hjp : j ≤ p) (hB₃ : 0 ≤ B₃) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ a₁v)
    (h2 : 2 * (B₃ * ε) ≤ a₁v) (hc : B₃ * ε ≤ regAvgSmallConst G r S.L)
    (hV : IsRegularData hr (DomainSeq.torus S e he R p hp) Finset.univ V ε) :
    restrict Finset.univ (stepBackgroundField hr (DomainSeq.torus S e he R j hj) Finset.univ hG 𝔱'
        a₀v a₁v (Data.ofLayer j (fieldAverage S hr j hj
          (stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG 𝔱 a₀v a₁v V)))) ∈
      MulAction.orbit ((DomainSeq.torus S e he R j hj).detGauges G)
        (restrict Finset.univ
          (stepBackgroundField hr (DomainSeq.torus S e he R p hp) Finset.univ hG 𝔱 a₀v a₁v V)) := by
  have hWL := (DomainSeq.torus S e he R p hp).containsLayerBlocks_univ
  have hW := (DomainSeq.torus S e he R p hp).containsΩOneBonds_univ
  have hmin := isMinimal_axialMinimiser (𝔱 := 𝔱) hRM hWL hW Hp (hε.trans hεa) (hV.mono hεa)
  have hU := axialMinimiser_mem_regularFields (𝔱 := 𝔱) hRM hWL hW Hp hε hεa hV
  rw [← restrict_extend V.background (axialMinimiser hr _ _ hG 𝔱 a₀v a₁v V)] at hmin hU
  exact IsCritical.restrict_stepBackgroundField_torus_mem_orbit hRM Hj hjp (mul_nonneg hB₃ hε) hc h2
    hU (Hp.isCritical_of_isMinimal hε hεa hV hmin)

end Orbit

end CoreLean.WilsonLoop
