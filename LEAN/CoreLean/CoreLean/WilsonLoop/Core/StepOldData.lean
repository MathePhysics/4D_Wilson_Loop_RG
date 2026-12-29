module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.StepOldBackgroundAction

/-!
# The data of the old sequence of a step — the remark after `def:step-setting`

In the setting of a step of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`) the *old* sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n` (`DomainSeq.truncate`) has the data
`V_o` which equal `V` on the layers `j < n` and the average `V^{(n)} = M^n(U_{n+1})` of the minimal
configuration `U_{n+1}` of the new sequence on the layer `n`.  The remark after `def:step-setting`
states:

* `U_{n+1}` has the data `V_o` and is critical for the old sequence: a `1`-form with vanishing
  averages of the order `n` has vanishing averages of the order `n + 1`;
* the data `V_o` are regular with the constant `2 B₃ ε₁`: a plaquette of the layer `n` with no
  corner in `Ω_{n+1}` is a plaquette of the data `V` of the new sequence, and one with a corner in
  `Ω_{n+1}` has its corners in `Ω_n` (`lem:layer-bonds`(i)), where the plaquettes of `U_{n+1}` are
  at most `B₃ ε₁ (a₀/a_n)²`, so that `prop:regular-averages`(ii) bounds those of `M^n(U_{n+1})`;
* hence `U_{n+1}` is a minimal configuration of the old sequence for `V_o`, and it has the action
  of the minimal configuration `U_n(V_o)` (`thm:minimiser`(ii)).

This file states these facts for any field `U` with the data `V` of a sequence `D`, the truncation
of `D` after the order `n`, and the data `Function.update V n (M^n U)`, and draws the consequence
at a step.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.plaqCornerSites_subset_Ω_of_mem_Ω_succ`: a plaquette of
  `T^{(n)}` with a corner in `Ω_{n+1}` has its corners in `Ω_n` (`lem:layer-bonds`(i)).
* `CoreLean.WilsonLoop.DomainSeq.restrict_univ_mem_fieldsWithData_truncate_update`: a field with
  the data `V` has the data `Function.update V n (M^n U)` of the truncated sequence.
* `CoreLean.WilsonLoop.IsCritical.truncate_update`: a critical field of `D` is critical for its
  truncation and these data.
* `CoreLean.WilsonLoop.DomainSeq.isRegularData_truncate_update`: these data are regular for the
  truncation with the constant `max ε (2α)`, if `V` is regular with `ε` and the plaquettes of `U`
  in `Ω_n` are at most `α (a₀/a_n)²`, `α ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isCritical_truncate_update`,
  `isRegularData_truncate_update`, `isMinimal_truncate_update`: in the setting of a step, a minimal
  configuration of the new sequence is critical and minimal for the old sequence and the data `V_o`
  with its average on the layer `n`, which are regular.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.action_orderBackground_update_eq`: at a step,
  `A(U_n(V_o)) = A(U_{n+1})`.

## References

* Core, `def:step-setting` and the remark after it, `lem:layer-bonds`(i),
  `prop:regular-averages`(ii), `prop:comparison`(i), `thm:minimiser`(ii), `def:regular-data`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DomainSeq

/-! ### The corners of a plaquette next to `Ω_{n+1}` -/

section Corners

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **A plaquette of `T^{(n)}` with a corner in `Ω_{n+1}` has its corners in `Ω_n`** (Core,
`lem:layer-bonds`(i), for a sequence of domains with `2L ≤ RM`): the corners touch the corner in
`Ω_{n+1}` on `T^{(n)}`, so their cells of `T^{(n+1)}` touch a cell of `Ω_{n+1}`
(`CubeGrid.Touch.parent`), and they lie in `Ω_n` (`DomainSeq.mem_Ω_of_touch`). -/
theorem plaqCornerSites_subset_Ω_of_mem_Ω_succ (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ}
    (hn : n + 1 ≤ S.k) {y : Site (S.cellNum n)} {μ ν : Fin 4} (hμν : μ ≠ ν) {z : Site S.size}
    (hz : z ∈ plaqCornerSites n (by omega) (y, μ, ν)) (hzΩ : z ∈ D.Ω (n + 1)) :
    plaqCornerSites n (by omega) (y, μ, ν) ⊆ D.Ω n := by
  intro x hx
  obtain ⟨u₀, -, rfl⟩ := exists_centre_eq_of_mem_plaqCornerSites hz
  obtain ⟨u, -, rfl⟩ := exists_centre_eq_of_mem_plaqCornerSites hx
  have hdvd := S.cells_side_dvd_cells (by omega) hn n.le_succ
  refine D.mem_Ω_of_touch hRM hn
    (((D.isUnion_cells hn).centre_mem_iff_centre_parent_mem hdvd u₀).1 hzΩ) ?_
  convert CubeGrid.Touch.parent hdvd (touch_of_mem_plaqCornerSites hμν hx hz) using 1
  exact CubeGrid.cubeOf_centre_eq_parent hdvd u

end Corners

/-! ### The layers of the truncated sequence -/

section Truncate

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) {n j : ℕ}

/-- The layers `j < n` of the truncation after the order `n` are those of the sequence. -/
theorem truncate_layerBonds_of_lt (hjn : j < n) (hj : j ≤ S.k) :
    (D.truncate n).layerBonds j hj = D.layerBonds j hj := by
  ext b
  simp only [mem_layerBonds, truncate_Ω_of_le hjn.le, truncate_Ω_of_le (Nat.succ_le_of_lt hjn)]

/-- The plaquettes of the data of the layers `j < n` of the truncation after the order `n` are
those of the sequence. -/
theorem truncate_layerPlaquettes_of_lt (hjn : j < n) (hj : j ≤ S.k) :
    (D.truncate n).layerPlaquettes j hj = D.layerPlaquettes j hj := by
  ext p
  simp only [mem_layerPlaquettes, truncate_Ω_of_le hjn.le,
    truncate_Ω_of_le (Nat.succ_le_of_lt hjn)]

/-- The data on the plaquettes of the layers `j ≤ n` of the truncation after the order `n` are
those of the sequence: they read `Ω_j` only. -/
theorem dataPlaqField_truncate_of_le [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (V : Data G S) (hjn : j ≤ n) (hj : j ≤ S.k) :
    dataPlaqField hr (D.truncate n) V j hj = dataPlaqField hr D V j hj := by
  cases j with
  | zero => rfl
  | succ i => simp only [dataPlaqField, truncate_Ω_of_le hjn]

end Truncate

/-! ### The data of the truncated sequence -/

section Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {n : ℕ} (hn : n ≤ S.k) {V : Data G S}
  {U : GField G S.size}

include hn

/-- **The data with the averages of a field on the layer `n` agree with its data on the layers**
(Core, the remark after `def:step-setting`, "outside `𝖻(𝒪)` this field is given by `V`"): if `U`
has the data `V`, then `Function.update V n (M^n U)` and `V` agree on the bonds of the layers of
`D`. -/
theorem eqOnLayers_update_fieldAverage
    (hU : SupportField.restrict univ U ∈ fieldsWithData hr D univ V) :
    Data.EqOnLayers D univ (Function.update V n (fieldAverage S hr n hn U)) V := by
  refine ⟨fun j hj b hb _ _ ↦ ?_⟩
  rcases eq_or_ne j n with rfl | hjn
  · rw [Function.update_self]
    simpa only [SupportField.extend_restrict_univ] using hU j hj b hb (mem_univ _) (mem_univ _)
  · rw [Function.update_of_ne hjn]

/-- **A field has the data of the old sequence with its averages on the layer `n`** (Core, the
remark after `def:step-setting`, "`U_{n+1}` has the averages `V^{(n)}` at scale `n`"): if `U` has
the data `V` of `D`, it has the data `Function.update V n (M^n U)` of the truncation of `D` after
the order `n`, whose layers below `n` are those of `D`. -/
theorem restrict_univ_mem_fieldsWithData_truncate_update
    (hU : SupportField.restrict univ U ∈ fieldsWithData hr D univ V) :
    SupportField.restrict univ U ∈
      fieldsWithData hr (D.truncate n) univ (Function.update V n (fieldAverage S hr n hn U)) := by
  intro j hj b hb _ _
  rw [SupportField.extend_restrict_univ]
  rcases lt_trichotomy j n with hjn | rfl | hjn
  · rw [Function.update_of_ne hjn.ne]
    rw [D.truncate_layerBonds_of_lt hjn] at hb
    simpa only [SupportField.extend_restrict_univ] using hU j hj b hb (mem_univ _) (mem_univ _)
  · rw [Function.update_self]
  · obtain ⟨hb, -⟩ := (D.truncate n).mem_layerBonds.1 hb
    simp [truncate_Ω_of_lt hjn] at hb

variable [NeZero N]

/-- **The data of the old sequence are regular** (Core, the remark after `def:step-setting`, "The
data of the old sequence with `V_n = V^{(n)}` on `𝖻(𝒪)` is regular with the constant `2B₃ε₁`"):
let `D` be a sequence of domains with `2L ≤ RM`, `V` data regular on the torus with the constant
`ε`, and `U` a field with the data `V` whose plaquettes with corners in `Ω_n` are at most
`α (a₀/a_n)²`, `0 ≤ α ≤ c₂` (`regAvgSmallConst`).  Then the data `Function.update V n (M^n U)` of
the truncation of `D` after the order `n` are regular on the torus with the constant
`max ε (2α)`.

A plaquette of the data of the truncation with no corner in `Ω_{n+1}` is one of `D`, with the same
data (`Data.EqOnLayers.isRegularData_iff`, `eqOnLayers_update_fieldAverage`), so at most `ε`.  One
with a corner in `Ω_{n+1}` lies in the layer `n` and has its corners in `Ω_n`
(`plaqCornerSites_subset_Ω_of_mem_Ω_succ`), where the data are `M^n U`, at most `2α`
(`prop:regular-averages`(ii), `plaqDev_fieldAverage_le_two_mul_of_cells`).  The Core's constant is
`2 B₃ ε₁` for `α = B₃ ε₁`, which tacitly takes `ε ≤ 2α`; here the two bounds are kept apart. -/
theorem isRegularData_truncate_update (hRM : 2 * S.L ≤ R * S.L ^ e) {ε : ℝ}
    (hV : IsRegularData hr D univ V ε)
    (hUV : SupportField.restrict univ U ∈ fieldsWithData hr D univ V) {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G r S.L) (hU : D.HasSmallPlaquettes n U α) :
    IsRegularData hr (D.truncate n) univ (Function.update V n (fieldAverage S hr n hn U))
      (max ε (2 * α)) := by
  have hV' := ((D.eqOnLayers_update_fieldAverage hn hUV).isRegularData_iff hRM
    D.hasCollar_univ).2 hV
  intro j hj p hp _
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, hno⟩ := (D.truncate n).mem_layerPlaquettes.1 hp
  have hjn : j ≤ n := by
    by_contra h
    simp [truncate_Ω_of_lt (Nat.lt_of_not_le h)] at hzΩ
  rw [truncate_Ω_of_le hjn] at hzΩ
  rw [D.dataPlaqField_truncate_of_le hr _ hjn]
  by_cases hpD : p ∈ D.layerPlaquettes j hj
  · exact (hV' j hj p hpD (subset_univ _)).trans (le_max_left _ _)
  -- the plaquette has a corner in `Ω_{j+1}`, so that `j = n`
  obtain ⟨x, hx, hxΩ⟩ : ∃ x ∈ plaqCornerSites j hj p, x ∈ D.Ω (j + 1) := by
    by_contra h
    push Not at h
    exact hpD (D.mem_layerPlaquettes.2 ⟨hlt, ⟨z, hz, hzΩ⟩, h⟩)
  obtain rfl : j = n := by
    by_contra h
    exact absurd hxΩ (by simpa [truncate_Ω_of_le (show j + 1 ≤ n by omega)] using hno x hx)
  have hk : j + 1 ≤ S.k := by
    by_contra h
    simp [D.Ω_eq_empty (j + 1) (by omega)] at hxΩ
  obtain ⟨y, μ, ν⟩ := p
  have hsub := D.plaqCornerSites_subset_Ω_of_mem_Ω_succ hRM hk hlt.ne hx hxΩ
  rw [plaqDev_dataPlaqField_of_subset hr D _ hj hsub, Function.update_self]
  exact (plaqDev_fieldAverage_le_two_mul_of_cells S hr hj (D.isUnion_cells hj) le_rfl hα hc hU _
    hsub).trans (le_max_right _ _)

end Data

end DomainSeq

/-! ### Criticality for the old sequence -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput}

/-- **A critical field is critical for the old sequence** (Core, the remark after
`def:step-setting`, "`U_{n+1}` … is critical for the old sequence, since a `1`-form with vanishing
averages of the order `n` has vanishing averages of the order `n + 1`"; `prop:comparison`(i)): a
field critical in `𝔘(α) ∩ 𝔙(V)` for `D` is critical in `𝔘(α) ∩ 𝔙(V_o)` for the truncation of `D`
after the order `n`, `V_o = Function.update V n (M^n U)` (`IsCritical.of_Ω_subset`,
`DomainSeq.restrict_univ_mem_fieldsWithData_truncate_update`). -/
theorem IsCritical.truncate_update (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ} (hn : n ≤ S.k)
    {α : ℝ} {V : Data G S} {U : GField G S.size}
    (h : IsCritical hr D univ hG α V (SupportField.restrict univ U)) :
    IsCritical hr (D.truncate n) univ hG α (Function.update V n (fieldAverage S hr n hn U))
      (SupportField.restrict univ U) :=
  h.of_Ω_subset (D.truncate_Ω_subset n) hRM hRM
    (D.restrict_univ_mem_fieldsWithData_truncate_update hn h.1.2)

/-! ### The action of the old minimal configuration at a step -/

namespace DomainSeq

variable {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

omit [NeZero N] in
/-- In the setting of a step with `ε₁ ≤ a^v_1`, `2 max(B₃, 0) ε₁ ≤ a^v_1`, from
`4 B₃ ε₁ ≤ a^v_1`. -/
theorem IsStepSetting.two_mul_max_mul_le (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hε₁ : ε₁ ≤ a₁v) : 2 * (max B₃ 0 * ε₁) ≤ a₁v := by
  have h₀ := hset.nonneg
  rcases le_total 0 B₃ with hB | hB
  · rw [max_eq_left hB]
    nlinarith [hset.four_mul_le]
  · rw [max_eq_right hB]
    linarith

omit [NeZero N] in
/-- **A minimal configuration of a step lies in `𝔘(max(B₃, 0) ε₁)`** (Core, `thm:minimiser`(i)):
in the setting of a step with `ε₁ ≤ a^v_1`, a minimal configuration `U` of the sequence for the
data `V` lies in `𝔘(B₃ ε₁) ⊆ 𝔘(max(B₃, 0) ε₁)` (`MinimalOrbit.mem_regularFields_of_isMinimal`). -/
theorem IsStepSetting.mem_regularFields_max_of_isMinimal
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hε₁ : ε₁ ≤ a₁v) {U : GField G S.size}
    (hU : IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U)) :
    SupportField.restrict univ U ∈ regularFields D univ hG (max B₃ 0 * ε₁) :=
  regularFields_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hset.nonneg)
    (hset.minimalOrbit.mem_regularFields_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)

/-- **A minimal configuration of a step is critical for the old sequence** (Core, the remark after
`def:step-setting`, "`U_{n+1}` … is critical for the old sequence"): in the setting of a step of
the order `n` with `2L ≤ RM` and `ε₁ ≤ a^v_1`, a minimal configuration `U` of the new sequence for
the data `V` is critical in `𝔘(α) ∩ 𝔙(V_o)`, `α = max(B₃, 0) ε₁`, for the old sequence
`D.truncate n` and the data `V_o` with `M^n(U)` on the layer `n` (`thm:minimiser`(ii),
`IsCritical.truncate_update`). -/
theorem IsStepSetting.isCritical_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hε₁ : ε₁ ≤ a₁v) {U : GField G S.size}
    (hU : IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U)) :
    IsCritical hr (D.truncate n) univ hG (max B₃ 0 * ε₁)
      (Function.update V n (fieldAverage S hr n hn U)) (SupportField.restrict univ U) :=
  IsCritical.truncate_update hRM hn <| IsCritical.of_mem_regularFields
    (hset.minimalOrbit.isCritical_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)
    (hset.mem_regularFields_max_of_isMinimal hε₁ hU)

/-- **The data of the old sequence of a step are regular** (Core, the remark after
`def:step-setting`, "The data of the old sequence … is regular with the constant `2B₃ε₁`"): in
the setting of a step of the order `n` with `2L ≤ RM`, `ε₁ ≤ a^v_1` and `α = max(B₃, 0) ε₁ ≤ c₂`
(`regAvgSmallConst`), for a minimal configuration `U` of the new sequence for the data `V`, the
data `V_o` with `M^n(U)` on the layer `n` are regular for the old sequence `D.truncate n` with the
constant `max(ε₁, 2α)` (`DomainSeq.isRegularData_truncate_update`). -/
theorem IsStepSetting.isRegularData_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hε₁ : ε₁ ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L)
    {U : GField G S.size} (hU : IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U)) :
    IsRegularData hr (D.truncate n) univ (Function.update V n (fieldAverage S hr n hn U))
      (max ε₁ (2 * (max B₃ 0 * ε₁))) :=
  D.isRegularData_truncate_update hn hRM hset.isRegularData hU.1.2 hset.max_mul_nonneg hc
    (DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hset.max_mul_nonneg
      (hset.mem_regularFields_max_of_isMinimal hε₁ hU) hn)

/-- **A minimal configuration of a step is minimal for the old sequence** (Core, the remark after
`def:step-setting`, "Hence `U_{n+1}` is the minimal configuration of the old sequence for this
data"): in the setting of a step of the order `n` with `2L ≤ RM` and `ε₁ ≤ a^v_1`, where
`thm:minimiser` holds for the old sequence `D.truncate n` (`MinimalOrbit`), a minimal
configuration `U` of the new sequence for the data `V` is minimal in `𝔘(a^v_0) ∩ 𝔙(V_o)` for the
old sequence, `V_o` the data with `M^n(U)` on the layer `n`, if `α = max(B₃, 0) ε₁` is at most
`a^v_0` and `c₂`: `U` is critical for the old sequence (`isCritical_truncate_update`), `V_o` are
regular with `max(ε₁, 2α) ≤ a^v_1` (`isRegularData_truncate_update`, `two_mul_max_mul_le`), and a
critical configuration is minimal (`MinimalOrbit.isMinimal_of_isCritical`). -/
theorem IsStepSetting.isMinimal_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (hε₁ : ε₁ ≤ a₁v)
    (hα : max B₃ 0 * ε₁ ≤ a₀v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L)
    {U : GField G S.size} (hU : IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U)) :
    IsMinimal hr (D.truncate n) univ hG a₀v (Function.update V n (fieldAverage S hr n hn U))
      (SupportField.restrict univ U) :=
  hold.isMinimal_of_isCritical hRM (D.truncate n).containsLayerBlocks_univ
    (hset.nonneg.trans (le_max_left _ _)) (max_le hε₁ (hset.two_mul_max_mul_le hε₁))
    (hset.isRegularData_truncate_update hRM hn hε₁ hc hU)
    ((hset.isCritical_truncate_update hRM hn hε₁ hU).mono hα)

/-- **`A(U_n(V_o)) = A(U_{n+1})`** (Core, the remark after `def:step-setting`, "Hence `U_{n+1}` is
the minimal configuration of the old sequence for this data"): in the setting of a step with
`L ≤ M_c`, `ε₁ ≤ a^v_1` and `max(B₃, 0) ε₁ ≤ c₂` (`regAvgSmallConst`, the threshold of
`prop:regular-averages`(ii)), where `thm:minimiser` holds for the old sequence (`D.truncate n`),
the minimal configuration `U_n(V_o)` of the old sequence in the axial gauge of a rule `𝔱'`
(`orderBackground`), for the data `V_o` with `M^n(U_{n+1})` on the layer `n`, has the action of
the minimal configuration `U_{n+1}` of the new sequence in the axial gauge of a rule `𝔱`.

`U_{n+1}` is critical for the new sequence (`thm:minimiser`(ii)), hence for the old one and `V_o`
(`IsCritical.truncate_update`); `V_o` are regular with the constant
`max(ε₁, 2 max(B₃, 0) ε₁) ≤ a^v_1` (`IsStepSetting.isRegularData_truncate_update`); and a
critical configuration has the action of the minimal one
(`action_orderBackground_eq_of_isCritical`). -/
theorem IsStepSetting.action_orderBackground_update_eq
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃)
    (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L) (hn : n ≤ S.k)
    (𝔱 𝔱' : TransportRule G S) :
    (CoreLean.action (D.orderBackground hr hG 𝔱' a₀v a₁v n (Function.update V n
        (fieldAverage S hr n hn (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V)))).toConfig).re =
      (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re := by
  have hRM := hset.two_mul_L_le hLMc
  have hmin := hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱
  exact action_orderBackground_eq_of_isCritical hRM hold
    (max_le hε₁ (hset.two_mul_max_mul_le hε₁))
    (hset.isRegularData_truncate_update hRM hn hε₁ hc hmin)
    -- criticality in `𝔘(a^v_0)`, which `action_orderBackground_eq_of_isCritical` takes, not in
    -- `𝔘(max(B₃, 0) ε₁)` as `isCritical_truncate_update` gives: passing from one to the other
    -- would need `max(B₃, 0) ε₁ ≤ a^v_0`, which is not a hypothesis here
    ((hset.minimalOrbit.isCritical_of_isMinimal hset.nonneg hε₁ hset.isRegularData
      hmin).truncate_update hRM hn) 𝔱'

end DomainSeq

end CoreLean.WilsonLoop
