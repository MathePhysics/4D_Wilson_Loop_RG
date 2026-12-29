module

public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportedFibreBridge
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# `prop:comparison`(i) on supports: the criticality and the minimality of a restriction

Core `prop:comparison`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the variational
problems of two sequences of domains `D`, `D'` with the same scales and `Ω'_j ⊂ Ω_j`, on a set `W₁`
for the first and a smaller set `W ⊂ W₁` for the second: the restriction to `W` of a field critical
on `W₁` for `D` is critical on `W` for `D'`, for its averages on the layers of `D'` (the kernel of
the averages of `D'` lies in that of `D`), and it is then minimal by `thm:minimiser`(ii) for `D'`.
The proof of `prop:chain-identities`(i) applies it with the new sequence of the chain as the
first, the outer part of the cut sequence as the second, and the restriction of `U_{n,Λ}` to
`𝒴 ∩ W`.  Upstream proves the criticality for its sequences on supports
(`RetainedVariational.retained_comparison_restrict_critical`); `TorusComparison.lean` states it for
the torus problems (`IsCritical.of_Ω_subset`), and this file on sets with the collar of
`def:support`.

## Main statements

* `CoreLean.WilsonLoop.SupportField.restrict_congr_of_subset`: the restrictions of two fields to
  a set agree on its subsets.
* `CoreLean.WilsonLoop.Data.background_averages`: the averages of a field have the field as their
  datum of the order `0`.
* `CoreLean.WilsonLoop.restrict_mem_fieldsWithData_averages`: the restriction of a field lies in
  `𝔙_W` of its averages.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData`: the
  restriction of a field with the data `V` to a smaller support has the data `V`; and
  `…_of_forall_mem_Ω_iff`, for a second sequence whose domains agree with the first on that support.
* `CoreLean.WilsonLoop.dataPlaqField_apply_congr_of_iff`: the data on the plaquettes of the layers
  read the domains at the ends of the bonds only.
* `CoreLean.WilsonLoop.IsRegularData.of_forall_mem_Ω_iff`: regularity passes to a sequence whose
  domains agree with the first on a smaller set.
* `CoreLean.WilsonLoop.IsCritical.restrict_of_Ω_subset`: `prop:comparison`(i), the criticality, on
  sets with the collar.
* `CoreLean.WilsonLoop.CriticalOrbit.isMinimal_restrict_of_Ω_subset`: the restriction is minimal
  when `thm:minimiser`(i), (ii) holds for the second sequence on `W`;
  `CoreLean.WilsonLoop.MinimalOrbit.isMinimal_restrict_extend_of_Ω_subset`: the same for the
  restriction of a minimal field, and `MinimalOrbit.isMinimal_restrict_extend` for one sequence
  (`lem:support`).

## References

* Core, `prop:comparison`(i), `thm:minimiser`(ii), `def:support`, `def:minimal`,
  `def:regular-fields`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SequenceIndex RetainedGauge RetainedVariational SupportField

/-! ### The averages of a field as its data -/

/-- **The restriction to a smaller set reads the field on the larger one**: two fields with the
same restriction to `D` have the same restriction to every `D' ⊆ D`. -/
theorem SupportField.restrict_congr_of_subset {G : GaugeGroup N} {n : ℕ} [NeZero n]
    {D D' : Finset (Site n)} (hD : D' ⊆ D) {V V' : GField G n} (h : restrict D V = restrict D V') :
    restrict D' V = restrict D' V' :=
  funext fun b ↦ congrFun h ⟨b.1, bondsIn_mono hD b.2⟩

section Averages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}

/-- **The datum of the order `0` of the averages of a field is the field**: `M^0 = id`. -/
@[simp]
theorem Data.background_averages (U : GField G S.size) : (Data.averages hr U).background = U := by
  funext μ x
  rw [Data.background, GField.cast_apply_eq, Data.averages_apply_of_le hr U (Nat.zero_le _)]
  exact (GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (Nat.zero_le _)) U μ _).trans
    (congrArg (U μ) (by simp))

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **A field has its averages as data on every set** (Core, `def:regular-fields`(ii),
`def:support`(ii)): the restriction of `U` to `W`, continued by the datum `M^0(U) = U`, has the
averages `M^j(U)` at the bonds of the layers. -/
theorem restrict_mem_fieldsWithData_averages (U : GField G S.size) :
    restrict W U ∈ fieldsWithData hr D W (Data.averages hr U) := by
  intro j hj b _ _ _
  rw [Data.background_averages, extend_restrict, Data.averages_apply_of_le hr U hj]

end Averages

section Restrict

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {V : Data G S} {Y W : Finset (Site S.size)}

/-- **The restriction to a smaller support keeps the data** (Core, `def:support`(ii),
`lem:support`), for a second sequence `D'` whose domains agree with those of `D` on `Y`: if
`Y ⊆ W` contains the blocks of the bonds of the layers of `D'` with both ends in `Y`
(`DomainSeq.ContainsLayerBlocks`), the restriction to `Y` of a field of `𝔙_W(V)` of `D`, continued
by the datum, lies in `𝔙_Y(V)` of `D'`: these bonds are bonds of the layers of `D`
(`DomainSeq.mem_layerBonds_congr`), and the averages at them read the field on the
bonds of `Y` only. -/
theorem DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff
    (hY : D'.ContainsLayerBlocks Y) (hYW : Y ⊆ W) (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j)
    {U : SupportField G W} (hU : U ∈ fieldsWithData hr D W V) :
    restrict Y (U.extend V.background) ∈ fieldsWithData hr D' Y V := by
  intro j hj b hb h₁ h₂
  have hb' : b ∈ D.layerBonds j hj := (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ by
    rcases hx with rfl | rfl
    exacts [hΩ i _ h₁, hΩ i _ h₂]).1 hb
  rw [← hU j hj b hb' (hYW h₁) (hYW h₂)]
  refine fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' ↦ ?_
  have hxY : (μ, x) ∈ bondsIn Y := mem_bondsIn.2 ⟨hY j hj b hb h₁ h₂ hx, hY j hj b hb h₁ h₂ hx'⟩
  rw [extend_congr _ (U.extend V.background) _ hxY, extend_restrict]

/-- **The restriction to a smaller support keeps the data** (Core, `def:support`(ii),
`lem:support`): if `Y ⊆ W` contains the blocks of the bonds of the layers with both ends in `Y`
(`DomainSeq.ContainsLayerBlocks`), the restriction to `Y` of a field of `𝔙_W(V)`, continued by the
datum, lies in `𝔙_Y(V)`: the averages at these bonds read the field on the bonds of `Y` only. -/
theorem DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData
    (hY : D.ContainsLayerBlocks Y) (hYW : Y ⊆ W) {U : SupportField G W}
    (hU : U ∈ fieldsWithData hr D W V) :
    restrict Y (U.extend V.background) ∈ fieldsWithData hr D Y V :=
  hY.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff hr hYW (fun _ _ _ ↦ Iff.rfl) hU

omit hr in
/-- **Regularity passes to a sequence with the same domains on a smaller set** (Core,
`def:regular-data`): if the domains of `D'` agree with those of `D` on `Y ⊆ W`, data regular on
`W` for `D` are regular on `Y` for `D'` with the same constant: the plaquettes of the data of `D'`
with their corners in `Y` are those of `D`, and the data on them (`dataPlaqField`) read the
domains at their corners only. -/
theorem IsRegularData.of_forall_mem_Ω_iff {r : ℝ} {hr : G.IsLogRadius r} {ε₁ : ℝ}
    (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j) (hYW : Y ⊆ W)
    (h : IsRegularData hr D W V ε₁) : IsRegularData hr D' Y V ε₁ :=
  fun j _ _ hp hpY ↦ h.plaqDev_le_of_eqOn_plaqCells hp (hpY.trans hYW)
    (fun x hx ↦ hΩ j x (hpY hx)) (fun x hx ↦ (hΩ (j + 1) x (hpY hx)).2) fun _ _ _ _ _ ↦ rfl

end Restrict

/-! ### The restriction to a smaller set of a smaller sequence -/

section Comparison

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {α : ℝ}
  {V V' : Data G S} {W₁ W : Finset (Site S.size)} {U : GField G S.size}

/-- **`prop:comparison`(i), the criticality, on sets with the collar** (Core): let `D'` have the
same scales as `D` and smaller domains, `Ω'_j ⊂ Ω_j`, both with `2L ≤ RM`, and let `W ⊂ W₁` have
the collar of `def:support` for `D'` and `D` (`DomainSeq.HasCollar`).  If the restriction of `U`
to `W₁` is critical in `𝔘_{W₁}(α) ∩ 𝔙_{W₁}(V)` for `D`, its restriction to `W` is critical in
`𝔘'_W(α) ∩ 𝔙'_W(V')` for `D'`, for every data `V'` of `D'` which it has (in the Core, its
averages on the layers of `D'`, `restrict_mem_fieldsWithData_averages`): the forms of the kernel
of the averages of `D'` lie in that of `D` (upstream's `retained_comparison_restrict_critical`),
and the bounds of `D'` on `W` are read on fewer plaquettes and bonds
(`restrict_mem_regularFields_of_subset`, `regularFields_subset_of_Ω_subset`). -/
theorem IsCritical.restrict_of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (h : IsCritical hr D W₁ hG α V (restrict W₁ U))
    (hV' : restrict W U ∈ fieldsWithData hr D' W V') :
    IsCritical hr D' W hG α V' (restrict W U) := by
  refine ⟨⟨regularFields_subset_of_Ω_subset hΩ (restrict_mem_regularFields_of_subset hWW h.1.1),
    hV'⟩, ?_⟩
  have hc := h.2
  rw [toSupported_restrict] at hc ⊢
  exact retained_comparison_restrict_critical D.toSeqDom D'.toSeqDom hG rfl rfl rfl _ _ _
    (DomainSeq.supportCollar_iff.2 hW₁) (DomainSeq.supportCollar_iff.2 hW) hRM hRM'
    (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx) hc

/-- **`prop:comparison`(i) on sets with the collar: the restriction is minimal** (Core, with
`thm:minimiser`(ii) for the second sequence): in the setting of `IsCritical.restrict_of_Ω_subset`,
if `W` contains the blocks of the bonds of the layers of `D'` which it reads, the data `V'` are
regular on `W` with a constant `0 ≤ ε₁ ≤ a^v_1`, and the critical fields of `D'` on `W` form the
orbit of a minimal one (`CriticalOrbit`), then the restriction of `U` to `W` is minimal in
`𝔘'_W(a^v_0) ∩ 𝔙'_W(V')` (`CriticalOrbit.isMinimal_of_isCritical`). -/
theorem CriticalOrbit.isMinimal_restrict_of_Ω_subset {a₀v a₁v B₃ ε₁ : ℝ}
    (H : CriticalOrbit hr D' W hG a₀v a₁v B₃) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (hWL : D'.ContainsLayerBlocks W)
    (h : IsCritical hr D W₁ hG a₀v V (restrict W₁ U))
    (hV' : restrict W U ∈ fieldsWithData hr D' W V') (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hreg : IsRegularData hr D' W V' ε₁) :
    IsMinimal hr D' W hG a₀v V' (restrict W U) :=
  H.isMinimal_of_isCritical hRM' hWL hε₁₀ hε₁ hreg
    (h.restrict_of_Ω_subset hΩ hRM hRM' hW₁ hW hWW hV')

/-- **`prop:comparison`(i) for a minimal field: its restriction is minimal** (Core, with
`thm:minimiser`(ii) for both sequences; `lem:support` when `D' = D`): in the setting of
`IsCritical.restrict_of_Ω_subset`, under `thm:minimiser` for `D` on `W₁` (`MinimalOrbit`) and for
`D'` on `W` (`CriticalOrbit`), with data `V` regular on `W₁` for `D` and `V'` regular on `W` for
`D'` with a constant `0 ≤ ε₁ ≤ a^v_1`, the restriction to `W` of a minimal field `X` on `W₁` for
`V`, continued by the datum, is minimal on `W` for `V'` if it has the data `V'` there: `X` is
critical by `thm:minimiser`(ii) for `D`, so is its restriction for `D'`, and a critical field is
minimal by `thm:minimiser`(ii) for `D'` (`CriticalOrbit.isMinimal_restrict_of_Ω_subset`). -/
theorem MinimalOrbit.isMinimal_restrict_extend_of_Ω_subset {a₀v a₁v B₃ ε₁ : ℝ}
    (H₁ : MinimalOrbit hr D W₁ hG a₀v a₁v B₃) (H : CriticalOrbit hr D' W hG a₀v a₁v B₃)
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e')
    (hW₁ : D.HasCollar W₁) (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (hWL : D'.ContainsLayerBlocks W)
    (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hreg₁ : IsRegularData hr D W₁ V ε₁)
    (hreg : IsRegularData hr D' W V' ε₁) {X : SupportField G W₁}
    (hX : IsMinimal hr D W₁ hG a₀v V X)
    (hV' : restrict W (X.extend V.background) ∈ fieldsWithData hr D' W V') :
    IsMinimal hr D' W hG a₀v V' (restrict W (X.extend V.background)) := by
  refine H.isMinimal_restrict_of_Ω_subset (V := V) hΩ hRM hRM' hW₁ hW hWW hWL ?_ hV' hε₁₀ hε₁ hreg
  rw [SupportField.restrict_extend]
  exact H₁.isCritical_of_isMinimal hε₁₀ hε₁ hreg₁ hX

/-- **The restriction of a minimal configuration to a smaller support is minimal** (Core,
`lem:support`, `prop:comparison`(i) for one sequence): for `W ⊆ W₁` with the collar of
`def:support`, `W` containing the blocks of the bonds of the layers which it reads, data `V` regular
on `W₁` with a constant `ε₁ ≤ a^v_1`, and `thm:minimiser` on `W₁` (`MinimalOrbit`) and on `W`
(`CriticalOrbit`), the restriction to `W` of a minimal configuration on `W₁` for `V`, continued by
the datum, is minimal on `W` for `V` (`MinimalOrbit.isMinimal_restrict_extend_of_Ω_subset`). -/
theorem MinimalOrbit.isMinimal_restrict_extend {a₀v a₁v B₃ ε₁ : ℝ}
    (H₁ : MinimalOrbit hr D W₁ hG a₀v a₁v B₃) (H : CriticalOrbit hr D W hG a₀v a₁v B₃)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW₁ : D.HasCollar W₁) (hW : D.HasCollar W) (hWW : W ⊆ W₁)
    (hWL : D.ContainsLayerBlocks W) (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hreg : IsRegularData hr D W₁ V ε₁) {X : SupportField G W₁}
    (hX : IsMinimal hr D W₁ hG a₀v V X) :
    IsMinimal hr D W hG a₀v V (SupportField.restrict W (X.extend V.background)) :=
  H₁.isMinimal_restrict_extend_of_Ω_subset H (fun _ ↦ subset_rfl) hRM hRM hW₁ hW hWW hWL hε₁₀ hε₁
    hreg (hreg.of_forall_mem_Ω_iff (fun _ _ _ ↦ Iff.rfl) hWW) hX
    (hWL.restrict_extend_mem_fieldsWithData hr hWW hX.1.2)

end Comparison

end CoreLean.WilsonLoop
