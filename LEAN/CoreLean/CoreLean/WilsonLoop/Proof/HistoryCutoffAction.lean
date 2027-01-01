module

public import CoreLean.WilsonLoop.Core.BoundaryActionBound
public import CoreLean.WilsonLoop.Proof.InnerRegularLayers
public import CoreLean.WilsonLoop.Proof.TrivialRegularSum

/-!
# The first family of regular terms with the cut-off functions of a label

[WL] `prop:large-field-weight` (the upper bound before `eq:term-majorant`) bounds the first family
of regular terms of a term ([WL] `eq:regular-part`) by Core `eq:theorem-two` with
`Ω = Λ_j^{∼-1}` and `φ = φ_j` at every scale `j`.  The cut-off function `φ_j` of a label vanishes
outside `Λ_j` (`Label.IsCutoff`), while `eq:theorem-two` asks `φ = 0` outside `(Λ_j^{∼-1})^∼`,
which may be smaller than `Λ_j` (`CubeSystem.IsRegionCutoff`, the implementation notes of
`Core/RegularValues.lean`).  Here the excess is split off: `φ_j = φ'_j + ψ_j` with
`φ'_j = 1_{(Λ_j^{∼-1})^∼} φ_j`, a cut-off function of `Λ_j^{∼-1}` in the sense of
`eq:theorem-two`, and `ψ_j` supported in the collar `Λ_j ∖ Λ_j^{∼-1}`.  For a nested label the
collar lies in `Ω_j ∖ Ω_{j+1}` (`Label.IsNested.Λ_sdiff_innerΛ_subset`, the role of [WL]
`lem:regions`(ii)), whose plaquettes are of the size of the layer `j`, so that
`|A(ψ_j, U)| ≤ 6 (√N L² ε)² N_j(Λ_j ∖ V)` for the part `ψ_j = φ_j - 1_V φ_j` outside any
`V ⊇ Λ_j^{∼-1}`, with the number `N_j(Λ_j ∖ V) ≤ #Γ_j` of the points of `Γ_j` whose cells meet
`Λ_j ∖ V`.

## Main statements

* `IsCutoffBetween.indicator`: a cut-off function between `S` and `T`, cut at a set `V ⊇ S`, is
  one between `S` and `V`.
* `Label.IsNested.Λ_sdiff_innerΛ_subset`: the collar `Λ_j ∖ Λ_j^{∼-1}` lies in `Ω_j ∖ Ω_{j+1}`.
* `Label.LayerPlaquettesLE.norm_weightedAction_le_layerCellCount`: the action with a weight
  `|ψ| ≤ 1` supported in `A ∩ (Ω_j ∖ Ω_{j+1})` is at most `6 (√N L² ε)² N_j(A)`;
  `Label.LayerPlaquettesLE.norm_weightedAction_le_card_layer`: at most `6 (√N L² ε)² #Γ_j`.
* `Label.LayerPlaquettesLE.norm_weightedAction_sub_indicator_le_layerCellCount`: the action of
  the part of `φ_j` outside `V ⊇ Λ_j^{∼-1}` is at most `6 (√N L² ε)² N_j(Λ_j ∖ V)`.
* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le_add`: Core `eq:theorem-two` summed
  over the scales, with any cut-off functions `φ'_j` of `Λ_j^{∼-1}`, and the actions of
  `φ_j - φ'_j` as the correction.
* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isRegionCutoff`: no correction
  when every `φ_j` is a cut-off function of `Λ_j^{∼-1}`.
* `DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isNested`: the bound
  `(E₁ (1 - L^{-β'})⁻¹ + 6 b (√N L² ε)²) ∑_{j=1}^n #Γ_j` with the actual cut-off functions.

## Implementation notes

[WL] `prop:large-field-weight` applies `eq:theorem-two` with `φ = φ_j` directly; this needs
`φ_j = 0` outside `(Λ_j^{∼-1})^∼`, which `Label.IsCutoff` does not give.  The correction
`6 b (√N L² ε)² ∑_j #Γ_j` accounts for it, with `|β_j| ≤ b`.  This bound by the full layers adds
`6 b (√N L² ε)²` to the coefficient `E₁ (1 - L^{-β'})⁻¹` of `∑_j #Γ_j` in `eq:theorem-two`, so it
does not by itself show that the correction is paid by the numbers `𝖤(X)` of the components.
The sharper count `N_j(Λ_j ∖ V)` with `V = (Λ_j^{∼-1})^∼` charges only the cells of `Γ_j` which
meet the collar outside `(Λ_j^{∼-1})^∼`, to be counted together with the points of the layers
which `eq:theorem-two` counts.

## References

* [WL] `eq:regular-part`, `lem:regions`, `prop:large-field-weight`.
* Core `thm:inductive`(iii), `eq:theorem-two`, `def:density`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- **A cut-off function cut at a set containing the inner set**: if `φ` is a cut-off function
between `S` and `T` and `S ⊆ V`, then `1_V φ` is a cut-off function between `S` and `V`. -/
theorem IsCutoffBetween.indicator {ι : Type*} {S T V : Finset ι} {φ : ι → ℝ}
    (h : IsCutoffBetween S T φ) (hSV : S ⊆ V) :
    IsCutoffBetween S V ((V : Set ι).indicator φ) where
  nonneg x := Set.indicator_nonneg (fun x _ ↦ h.nonneg x) x
  le_one x := by
    by_cases hx : x ∈ (V : Set ι)
    · rw [Set.indicator_of_mem hx]
      exact h.le_one x
    · rw [Set.indicator_of_notMem hx]
      exact zero_le_one
  eq_one x hx := by
    rw [Set.indicator_of_mem (mem_coe.2 (hSV hx))]
    exact h.eq_one x hx
  eq_zero x hx := Set.indicator_of_notMem (mem_coe.not.2 hx) φ

variable {N n : ℕ} {C : CubeSystem} {ℓ : Label C n}

namespace Label

/-- **The cut-off function `φ_j` cut at `(Λ_j^{∼-1})^∼`** is a cut-off function of `Λ_j^{∼-1}` in
the sense of Core `eq:theorem-two`. -/
theorem IsCutoff.isRegionCutoff_indicator {j : ℕ} {hj : j ≤ C.k} {φ : Site C.size → ℝ}
    (h : ℓ.IsCutoff j hj φ) :
    C.IsRegionCutoff j hj (ℓ.innerΛ j hj)
      (Set.indicator ↑((C.r j hj).enlargeSites 1 (ℓ.innerΛ j hj)) φ) :=
  (isCutoff_iff_isCutoffBetween.1 h).indicator (CubeGrid.subset_enlargeSites _ _ _)

/-- **The collar `Λ_j ∖ Λ_j^{∼-1}` of a nested label lies in `Ω_j ∖ Ω_{j+1}`** for `j ≤ n`: the
sites of the collar have the scale `j` ([WL] `prop:large-field-weight`, by `lem:regions`(ii)
there; here by the nesting `Ω_{j+1} ⊂ Λ_j^{∼-1}`). -/
theorem IsNested.Λ_sdiff_innerΛ_subset (h : ℓ.IsNested) {j : ℕ} (hj : j ≤ n) (hjk : j ≤ C.k) :
    ℓ.Λ j \ ℓ.innerΛ j hjk ⊆ ℓ.Ω j \ ℓ.Ω (j + 1) := fun x hx ↦ by
  obtain ⟨hΛ, hi⟩ := mem_sdiff.1 hx
  exact mem_sdiff.2 ⟨ℓ.Λ_subset_Ω j hΛ, fun hΩ ↦ hi (h.Ω_succ_subset_innerΛ hj hjk hΩ)⟩

end Label

variable {G : GaugeGroup N} {P : Type*} {T : TermAction N C P} {D : DensityCouplings N C} {a : ℂ}
  {hG : G.LieInput} {E β : ℝ}

/-- **Core `eq:theorem-two` at one scale with the actual cut-off function**: for a cut-off
function `φ'` of `Λ_j^{∼-1}` in the sense of `eq:theorem-two`, the sum of the first family at the
scale `j` minus its counterterm with `φ_j` is at most the right side of `eq:theorem-two` at
`Ω = Λ_j^{∼-1}` plus `|β_j| |A(φ_j - φ', U)|`. -/
theorem DensityCouplings.HasRegularValues.norm_sub_le_add {U : Config N C.size}
    (hv : D.HasRegularValues ℓ a hG E β U) {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j) (hjn : j ≤ n)
    {φ φ' : Site C.size → ℝ} (hφ' : C.IsRegionCutoff j hj (ℓ.innerΛ j hj) φ') :
    ‖(∑ z ∈ (C.cells j hj).pointsIn (ℓ.innerΛ j hj),
          ((D.E j hj).sumIn a hG (ℓ.Λ j) U z - (D.E j hj).sumIn a hG (ℓ.Λ j) 1 z)) -
        (D.β j : ℂ) * weightedAction φ U‖ ≤
      E * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          ((C.L : ℝ) ^ (-(β * ((i : ℕ) - j : ℝ))) *
              ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) (ℓ.innerΛ j hj) +
            ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
              ((C.r j hj).enlargeSites 1 (ℓ.innerΛ j hj) \ ℓ.innerΛ j hj)) +
        |D.β j| * ‖weightedAction (φ - φ') U‖ := by
  have he : ∀ s : ℂ, s - (D.β j : ℂ) * weightedAction φ U =
      (s - D.β j * weightedAction φ' U) - D.β j * weightedAction (φ - φ') U := fun s ↦ by
    rw [weightedAction_sub]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (hv j hj hj₁ hjn _ φ' (.inl rfl) hφ') ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Core `eq:theorem-two` summed over the scales with any cut-off functions of
`Λ_j^{∼-1}`** ([WL] `prop:large-field-weight`, the upper bound before `eq:term-majorant`): for a
nested label and cut-off functions `φ'_j` of `Λ_j^{∼-1}` in the sense of `eq:theorem-two`, the
function `φ'_j` at the index `j - 1` of `Fin n` (the indexing of `TermAction.firstRegularPart`),
`|first family| ≤ E₁ (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j + ∑_{j=1}^n |β_j| |A(φ_j - φ'_j, U)|`. -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le_add {U : Config N C.size}
    (hv : D.HasRegularValues ℓ a hG E β U) (hn : ℓ.IsNested) (hE : 0 ≤ E) (hβ : 0 < β)
    {φ' : Fin n → Site C.size → ℝ}
    (hφ' : ∀ j : Fin n, C.IsRegionCutoff (j + 1) (ℓ.succ_le_k j)
      (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) (φ' j)) :
    ‖T.firstRegularPart D ℓ a hG U‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β))) *
          ∑ j : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k j) univ : ℝ) +
        ∑ j : Fin n, |D.β (j + 1)| * ‖weightedAction (T.cutoff (j + 1) - φ' j) U‖ := by
  refine (norm_sum_le _ _).trans <| (sum_le_sum fun j _ ↦ hv.norm_sub_le_add (ℓ.succ_le_k j)
    (Nat.succ_pos _) j.isLt (hφ' j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, mul_assoc]
  gcongr
  exact hn.sum_innerΛ_layers_le hβ

/-- **Core `eq:theorem-two` summed over the scales without correction** ([WL]
`prop:large-field-weight` as written): when every cut-off function `φ_j` is one of `Λ_j^{∼-1}` in
the sense of `eq:theorem-two`, the first family is at most `E₁ (1 - L^{-β'})⁻¹ ∑_{j=1}^n #Γ_j`. -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isRegionCutoff
    {U : Config N C.size} (hv : D.HasRegularValues ℓ a hG E β U) (hn : ℓ.IsNested) (hE : 0 ≤ E)
    (hβ : 0 < β)
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → C.IsRegionCutoff j hj (ℓ.innerΛ j hj) (T.cutoff j)) :
    ‖T.firstRegularPart D ℓ a hG U‖ ≤
      E * (1 / (1 - (C.L : ℝ) ^ (-β))) *
        ∑ j : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k j) univ : ℝ) := by
  refine (hv.norm_firstRegularPart_le_add (T := T) hn hE hβ
    fun j ↦ hφ _ _ (Nat.succ_pos _) j.isLt).trans_eq ?_
  have h0 : weightedAction (0 : Site C.size → ℝ) U = 0 := by
    simpa using weightedAction_sub (0 : Site C.size → ℝ) 0 U
  simp [h0]

variable [NeZero N]

/-- **The action with a weight supported in `A ∩ (Ω_j ∖ Ω_{j+1})`, by the cells meeting `A`**: for
`1 ≤ j`, a weight `|ψ| ≤ 1` which vanishes outside `A` and outside `Ω_j ∖ Ω_{j+1}`, and plaquettes
of the layers bounded by `ε` (`Label.LayerPlaquettesLE`) with `√N L² ε ≤ 1/2`,
`|A(ψ, U)| ≤ 6 (√N L² ε)² N_j(A)`, with the number `N_j(A)` of the points of `Γ_j` whose cells meet
`A` (`DomainSeq.layerCellCount`).  The plaquettes based in `Ω_j ∖ Ω_{j+1}` are at most
`√N L² ε / L^{2j}`, and the `L^{4j} N_j(A)` sites of the cells of `Γ_j` which meet `A` cover the
support (Core `sec:regular-values`, "The counterterm by base points", for a single layer).  The
set `A` need not be a union of cells. -/
theorem Label.LayerPlaquettesLE.norm_weightedAction_le_layerCellCount {U : GField G C.size}
    {ε : ℝ} (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2) {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j)
    {A : Finset (Site C.size)} {ψ : Site C.size → ℝ} (hψ : ∀ x, |ψ x| ≤ 1)
    (hA : ∀ x, ψ x ≠ 0 → x ∈ A) (hsupp : ∀ x, ψ x ≠ 0 → x ∈ ℓ.Ω j \ ℓ.Ω (j + 1)) :
    ‖weightedAction ψ U.toConfig‖ ≤
      6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 * ℓ.toDomainSeq.layerCellCount hj A := by
  classical
  set a := Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)
  have hL : 0 < (C.L : ℝ) := by exact_mod_cast C.L_pos
  have hLj : 0 < ((C.L : ℝ) ^ j) ^ 2 := by positivity
  have ht : a / ((C.L : ℝ) ^ j) ^ 2 ≤ 1 / 2 := by
    rcases le_or_gt 0 a with ha | ha
    · exact (div_le_self ha (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast C.L_pos)))).trans hsmall
    · exact (div_neg_of_neg_of_pos ha hLj).le.trans (by norm_num)
  -- The plaquettes based in `Ω_j ∖ Ω_{j+1}` are at most `a / L^{2j}`.
  have h1 : ‖weightedAction ψ U.toConfig‖ ≤
      ∑ x ∈ univ.filter fun x ↦ ψ x ≠ 0, 6 * (a / ((C.L : ℝ) ^ j) ^ 2) ^ 2 :=
    norm_weightedAction_le_sum_sq hψ (fun _ _ ↦ ht) fun x hx μ ν hμν ↦ by
      have hx' := hsupp x hx
      have hU' := hU.norm_plaq_sub_one_le (ℓ.toDomainSeq.Ω_anti hj₁ (mem_sdiff.1 hx').1) hμν.ne
      rwa [← ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.1 hx'] at hU'
  -- The support lies in the `N_j(A)` cells of the layer which meet `A`, of `L^{4j}` sites each.
  have h2 : #(univ.filter fun x ↦ ψ x ≠ 0) ≤
      ℓ.toDomainSeq.layerCellCount hj A * (C.L ^ j) ^ 4 := by
    rw [DomainSeq.layerCellCount, ← Scales.cells_side j hj, ← CubeGrid.card_unionSites]
    refine card_le_card fun x hx ↦ CubeGrid.mem_unionSites.2 (mem_inter.2 ⟨?_, ?_⟩)
    · exact ℓ.toDomainSeq.cubeOf_mem_layer_iff_mem_sdiff.2 (hsupp x (mem_filter.1 hx).2)
    · exact CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hA x (mem_filter.1 hx).2, rfl⟩
  refine h1.trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc _ ≤ (ℓ.toDomainSeq.layerCellCount hj A * ((C.L : ℝ) ^ j) ^ 4 : ℝ) *
        (6 * (a / ((C.L : ℝ) ^ j) ^ 2) ^ 2) := by
        gcongr
        exact_mod_cast h2
    _ = _ := by
        field_simp

/-- **The action with a weight supported in `Ω_j ∖ Ω_{j+1}`**: for `1 ≤ j`, a weight `|ψ| ≤ 1`
which vanishes outside `Ω_j ∖ Ω_{j+1}`, and plaquettes of the layers bounded by `ε`
(`Label.LayerPlaquettesLE`) with `√N L² ε ≤ 1/2`, `|A(ψ, U)| ≤ 6 (√N L² ε)² #Γ_j`
(`Label.LayerPlaquettesLE.norm_weightedAction_le_layerCellCount` with all sites as the set). -/
theorem Label.LayerPlaquettesLE.norm_weightedAction_le_card_layer {U : GField G C.size} {ε : ℝ}
    (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε) (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    {j : ℕ} (hj : j ≤ C.k) (hj₁ : 1 ≤ j) {ψ : Site C.size → ℝ} (hψ : ∀ x, |ψ x| ≤ 1)
    (hsupp : ∀ x, ψ x ≠ 0 → x ∈ ℓ.Ω j \ ℓ.Ω (j + 1)) :
    ‖weightedAction ψ U.toConfig‖ ≤
      6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 * #(ℓ.toDomainSeq.layer j hj) := by
  refine (hU.norm_weightedAction_le_layerCellCount hsmall hj hj₁ (A := univ) hψ
    (fun x _ ↦ mem_univ x) hsupp).trans ?_
  gcongr
  exact_mod_cast DomainSeq.layerCellCount_le_card _ _

/-- **The part of a cut-off function `φ_j` outside a set `V ⊇ Λ_j^{∼-1}`, by the cells meeting
`Λ_j ∖ V`**: for a nested label, `1 ≤ j ≤ n` and the plaquettes of the layers bounded by `ε` with
`√N L² ε ≤ 1/2`, `|A(φ_j - 1_V φ_j, U)| ≤ 6 (√N L² ε)² N_j(Λ_j ∖ V)`, with the number
`N_j(Λ_j ∖ V)` of the points of `Γ_j` whose cells meet `Λ_j ∖ V` ([WL] `prop:large-field-weight`,
the cut-off functions in Core `eq:theorem-two`).  The weight `φ_j - 1_V φ_j = 1_{V^c} φ_j` is
supported in `Λ_j ∖ V`, which lies in the collar `Λ_j ∖ Λ_j^{∼-1} ⊆ Ω_j ∖ Ω_{j+1}`. -/
theorem Label.LayerPlaquettesLE.norm_weightedAction_sub_indicator_le_layerCellCount
    {U : GField G C.size} {ε : ℝ} (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2) (hn : ℓ.IsNested) {j : ℕ}
    (hj : j ≤ C.k) (hj₁ : 1 ≤ j) (hjn : j ≤ n) {φ : Site C.size → ℝ} (hφ : ℓ.IsCutoff j hj φ)
    {V : Finset (Site C.size)} (hV : ℓ.innerΛ j hj ⊆ V) :
    ‖weightedAction (φ - (V : Set (Site C.size)).indicator φ) U.toConfig‖ ≤
      6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 *
        ℓ.toDomainSeq.layerCellCount hj (ℓ.Λ j \ V) := by
  rw [← Set.indicator_compl]
  -- The weight `1_{V^c} φ_j` is supported in `Λ_j ∖ V`.
  have hA : ∀ x, (V : Set (Site C.size))ᶜ.indicator φ x ≠ 0 → x ∈ ℓ.Λ j \ V := fun x hx ↦ by
    obtain ⟨hxV, hφx⟩ := Set.indicator_apply_ne_zero.1 hx
    refine mem_sdiff.2 ⟨?_, hxV⟩
    by_contra hΛ
    exact hφx (hφ.eq_zero x hΛ)
  refine hU.norm_weightedAction_le_layerCellCount hsmall hj hj₁ (fun x ↦ ?_) hA fun x hx ↦
    hn.Λ_sdiff_innerΛ_subset hjn hj (sdiff_subset_sdiff le_rfl hV (hA x hx))
  by_cases hx : x ∈ (V : Set (Site C.size))ᶜ
  · rw [Set.indicator_of_mem hx, abs_of_nonneg (hφ.nonneg x)]
    exact hφ.le_one x
  · rw [Set.indicator_of_notMem hx, abs_zero]
    exact zero_le_one

/-- **The part of a cut-off function `φ_j` outside a set `V ⊇ Λ_j^{∼-1}`** is supported in the
collar, so its action is that of a weight in the layer `j`: for a nested label, `1 ≤ j ≤ n` and
the plaquettes of the layers bounded by `ε` with `√N L² ε ≤ 1/2`,
`|A(φ_j - 1_V φ_j, U)| ≤ 6 (√N L² ε)² #Γ_j` ([WL] `prop:large-field-weight`, the cut-off
functions in Core `eq:theorem-two`; the sharper
`Label.LayerPlaquettesLE.norm_weightedAction_sub_indicator_le_layerCellCount` counts only the
cells which meet `Λ_j ∖ V`). -/
theorem Label.LayerPlaquettesLE.norm_weightedAction_sub_indicator_le {U : GField G C.size}
    {ε : ℝ} (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2) (hn : ℓ.IsNested) {j : ℕ}
    (hj : j ≤ C.k) (hj₁ : 1 ≤ j) (hjn : j ≤ n) {φ : Site C.size → ℝ} (hφ : ℓ.IsCutoff j hj φ)
    {V : Finset (Site C.size)} (hV : ℓ.innerΛ j hj ⊆ V) :
    ‖weightedAction (φ - (V : Set (Site C.size)).indicator φ) U.toConfig‖ ≤
      6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2 * #(ℓ.toDomainSeq.layer j hj) := by
  refine (hU.norm_weightedAction_sub_indicator_le_layerCellCount hsmall hn hj hj₁ hjn hφ
    hV).trans ?_
  gcongr
  exact_mod_cast DomainSeq.layerCellCount_le_card _ _

/-- **The first family of regular terms of a nested label with its cut-off functions** ([WL]
`prop:large-field-weight`, the upper bound before `eq:term-majorant`; Core `eq:theorem-two`):
with `|β_j| ≤ b` and the plaquettes of the layers bounded by `ε` with `√N L² ε ≤ 1/2`,
`|first family| ≤ (E₁ (1 - L^{-β'})⁻¹ + 6 b (√N L² ε)²) ∑_{j=1}^n #Γ_j`.  The second summand
pays the part of `φ_j` in the collar outside `(Λ_j^{∼-1})^∼`, where [WL] applies
`eq:theorem-two` to `φ_j` although `φ_j` need not vanish there. -/
theorem DensityCouplings.HasRegularValues.norm_firstRegularPart_le_of_isNested
    {U : GField G C.size} {ε b : ℝ} (hn : ℓ.IsNested) (hφ : ℓ.AreCutoffs T.cutoff) (hE : 0 ≤ E)
    (hβ : 0 < β) (hb : 0 ≤ b)
    (hsmall : Real.sqrt N * ((C.L : ℝ) ^ 2 * ε) ≤ 1 / 2)
    (hU : ℓ.LayerPlaquettesLE U fun _ ↦ ε) (hβb : ∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ b)
    (hv : D.HasRegularValues ℓ a hG E β U.toConfig) :
    ‖T.firstRegularPart D ℓ a hG U.toConfig‖ ≤
      (E * (1 / (1 - (C.L : ℝ) ^ (-β))) +
        b * (6 * (Real.sqrt N * ((C.L : ℝ) ^ 2 * ε)) ^ 2)) *
      ∑ j : Fin n, (ℓ.toDomainSeq.layerCount (ℓ.succ_le_k j) univ : ℝ) := by
  refine (hv.norm_firstRegularPart_le_add hn hE hβ (φ' := fun j ↦
    (((C.r (j + 1) (ℓ.succ_le_k j)).enlargeSites 1 (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)) :
      Finset (Site C.size)) : Set (Site C.size)).indicator (T.cutoff (j + 1)))
    fun j ↦ (hφ _ _ (Nat.succ_pos _) j.isLt).isRegionCutoff_indicator).trans ?_
  rw [add_mul, mul_sum (s := univ) (a := b * _)]
  refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
  rw [DomainSeq.layerCount_univ, mul_assoc]
  exact mul_le_mul (hβb _ (Nat.succ_pos _) j.isLt)
    (hU.norm_weightedAction_sub_indicator_le hsmall hn _ (Nat.succ_pos _) j.isLt
      (hφ _ _ (Nat.succ_pos _) j.isLt) (CubeGrid.subset_enlargeSites _ _ _))
    (norm_nonneg _) hb

end CoreLean.WilsonLoop
