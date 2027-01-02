module

public import CoreLean.WilsonLoop.Proof.DressedLoopTail
public import CoreLean.WilsonLoop.Proof.GroupSum

/-!
# The size of a dressed loop on a term with large fields — [WL] `lem:term-bound`

[WL] (the proof of `lem:term-bound`, "The other terms") bounds the dressed loop on a term `ℓ ≠ ℓ₀`
with large-field regions in three parts:

* "a family consists of a family of regular groups and of a family of attached ones, and the sum
  over the families is at most the product of the two sums": the regular sum is at most
  `exp (Σ_W e^{θ(W)} ‖Y_W‖)` over the regular groups (`eq:family-sum`), bounded through
  `eq:insertion-bound` and `eq:cross-bound`;
* "by `eq:carry-product` the attached sum contributes at most `C_fam Σ_X P(X)` to the exponent";
* the local scalar terms cost at most `C_□ Λ_* M R_n τ̂_n²` per block, with `C_□` a fixed
  multiple of `C_lt`. By `eq:attached-condition` they add at most `Σ_X P(X)` to the exponent.

These estimates use only `DressedLoopForm.IsDressedCore`. The bound `eq:carry-product` and the
cost of the local terms per cube of side `M R_n` are assumed there. Insertion covariance and
the gauge conditions on the insertion domains are unnecessary.

## Main statements

* `DressedLoopForm.norm_familyTerm_le_mul_attachedFamilyWeight`: the term of a family is at most
  the product of the weights of its regular members and the weight of its attached part.
* `DressedLoopForm.IsDressedCore.ordinaryInsertionWeight_le`: at a traversal, the ordinary
  groups satisfy `eq:insertion-bound` with the constants of `ℓ₀`
  (`prop:old-regions`(ii)), from `lem:tail-to-sum` and the clause of the wrapping species.
* `DressedLoopForm.IsDressedCore.summable_and_tsum_regular_le_ordinary`: the regular sum
  is bounded as on `ℓ₀`.
* `DressedLoopForm.IsDressedCore.norm_leadingWord_add_familySum_le_exp_mul_exp`: **the sum over the
  families is at most the product of the two sums**,
  `≤ exp (Σ_{W regular} e^{θ(W)} ‖Y_W‖) · e^{C_fam V}`.
* `DressedLoopForm.IsDressedCore.re_exponent_le`: the real part of the exponent `𝓔_k` is at most
  `Σ_{j ≤ k} ε_j + Σ_{1 ≤ n ≤ k} C_□ Λ_* M R_n τ̂_n² #_n(Z_n)`, and
  `DressedLoopForm.IsDressedCore.re_exponent_le_add_mul_historyVolume`: at most
  `Σ_{j ≤ k} ε_j + w V` under the condition `C_□ Λ_* M R_n τ̂_n² ≤ w L⁴ (M R_n)⁴` of
  `eq:attached-condition` (`DressedLoopConstants.AttachedCondition`, with `w = 1` in [WL]).
* `DressedLoopForm.IsDressedCore.norm_value_le_of_tsum_regularWeight_le`: **the class-level form of
  [WL] `eq:term-bound`**, `|𝒲_k| ≤ |κ| e^{Σ_j ε_j + R} e^{(C_fam + η) V}`, for a bound `R` of the
  regular groups, with `e^{(C_fam + η) V} = ∏_{X ∈ Z(ℓ)} e^{(C_fam + η) P(X)}`.

## Implementation notes

* The total history volume `V` is the history volume of the whole torus,
  `Label.historyVolume univ`, which is that of the region of large fields at the step
  (`Label.historyVolume_Z`), hence the sum of the history volumes `P(X)` of its components `X`
  (`Label.sum_historyVolume_largeComponents`, `Proof/HistoryWeight.lean`): `e^{C_w V}` is the
  product `∏_{X ∈ Z(ℓ)} e^{C_w P(X)}` of `eq:term-bound` (`StoppingTerms.historyWeight_eq_exp`).
* The regular groups are those which are not attached (`DressedLoopForm.attached`,
  `DressedLoopForm.regularWeight`); on them [WL] reads the bound "as on `ℓ₀`"
  (`prop:old-regions`(ii)).  Those which are not cross groups (the ordinary groups) are of the
  deviation or the wrapping species, and the clauses of these species give the deviation and the
  wrapping terms of `eq:insertion-bound` without the terms of the large-field regions
  (`ordinaryInsertionBound`); the cross groups add `Σ_j 2^{k-j+1} A^×_j`.

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:family-sum`, `eq:carry-product`,
  `eq:attached-condition`, `eq:attached-weight`, `eq:scalar-bounds`, `prop:old-regions`.
* Supplement `S-prop:attached`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

variable {k : ℕ} {t : CoreTerm C G k} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {π : ∀ c, UnitaryRep G (d c)} {γ : κ → List (Bond C.size)}

namespace DressedLoopForm

variable {F : DressedLoopForm t γ (d := d)} {a : ℂ} {hG : G.LieInput} {x : t.Field}

variable [Fintype κ]

open scoped Classical in
/-- **The term of a family splits into its regular and its attached part** ([WL], the proof of
`lem:term-bound`: "a family consists of a family of regular groups and of a family of attached
ones"): `|Q_k(𝔅) w_k(𝔅)| ≤ Π_{W ∈ 𝔅 regular} e^{θ(W)} ‖Y_W‖ · Π_{D ∈ 𝔅 attached} e^{θ(D)} ‖Y_D‖`,
the attached members of a family forming a family of attached groups. -/
theorem norm_familyTerm_le_mul_attachedFamilyWeight
    (hQ : ∀ 𝔅, F.IsFamily 𝔅 → ‖F.interaction 𝔅‖ ≤ ∏ W ∈ 𝔅, Real.exp (F.θ W))
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    ‖F.familyTerm π a hG x 𝔅‖ ≤ (∏ W ∈ 𝔅.filter (· ∉ F.attached), F.regularWeight a hG x W) *
      F.attachedFamilyWeight a hG x (𝔅.filter (· ∈ F.attached)) := by
  by_cases h : F.IsFamily 𝔅
  · refine (F.norm_familyTerm_le hQ a hG x 𝔅).trans_eq ?_
    rw [← prod_filter_not_mul_prod_filter (p := (· ∈ F.attached))]
    congr 1
    · refine prod_congr rfl fun W hW ↦ (Set.indicator_of_mem (h.1 (mem_filter.1 hW).1) _).trans ?_
      rw [regularWeight, Set.indicator_of_mem
        (show W ∈ F.regularGroups from
          ⟨h.1 (mem_filter.1 hW).1, (mem_filter.1 hW).2⟩)]
    · rw [attachedFamilyWeight, Set.indicator_of_mem
        (show 𝔅.filter (· ∈ F.attached) ∈
            {𝔅 : Finset _ | (𝔅 : Set _) ⊆ F.attached ∧ F.IsFamily 𝔅} from
          ⟨fun W hW ↦ (mem_filter.1 hW).2, h.mono (filter_subset _ _)⟩)]
      exact prod_congr rfl fun W hW ↦ Set.indicator_of_mem (h.1 (mem_filter.1 hW).1) _
  · rw [familyTerm, dite_eq_right h, norm_zero]
    exact mul_nonneg (prod_nonneg fun W _ ↦ regularWeight_nonneg x W)
      (F.attachedFamilyWeight_nonneg a hG x _)

variable {c : DressedLoopConstants Λ} {b : DressedLoopBounds}

namespace IsDressedCore

/-- **The ordinary groups with the constants of `ℓ₀`** ([WL] `prop:old-regions`(ii), with
`eq:insertion-bound`): at a field of the support and a traversal `𝔫` of the step, the part of
`ν^{(k)}_𝔫` over the regular groups which are not cross groups is at most the deviation and the
wrapping terms of `eq:insertion-bound`, without the terms of the large-field regions.  The groups
are of the deviation or of the wrapping species, whose sums are bounded by these two terms
(`lem:tail-to-sum`, `IsDressedCore.tsum_deviationGroups_le`, and the clause of the wrapping
species). -/
theorem ordinaryInsertionWeight_le (h : F.IsDressedCore π c b a hG) (hΛ : 0 < Λ)
    (hx : t.integrand x ≠ 0) (𝔫 : κ × ℕ) :
    F.ordinaryInsertionWeight a hG x 𝔫 ≤
      ordinaryInsertionBound c b t.label γ (t.backgroundField x) 𝔫 := by
  obtain ⟨hds, hd⟩ := h.tsum_deviationGroups_le hΛ hx 𝔫
  have hws := h.summable_wrappingWeight x hx 𝔫
  refine le_trans ?_ (add_le_add hd (h.tsum_wrappingWeight_le x hx 𝔫))
  rw [← hds.tsum_add hws]
  have hpt : ∀ W, (F.ordinaryBoundGroups 𝔫).indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W ≤
      (F.deviationGroups 𝔫).indicator
        (fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖) W +
      (F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W := by
    intro W
    have h₁ : 0 ≤ (F.deviationGroups 𝔫).indicator
        (fun W ↦ Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖) W :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    have h₂ : 0 ≤ (F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W :=
      Set.indicator_nonneg (fun _ _ ↦ by unfold wrappingWeight; positivity) _
    by_cases hW : W ∈ F.ordinaryBoundGroups 𝔫
    · rw [Set.indicator_of_mem hW]
      have hle : Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ ≤
          Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖ := by
        gcongr
        linarith [W.sizeWeight_nonneg c.ν_pos.le hΛ.le]
      rcases F.isDeviationSpecies_or_isWrappingSpecies hW.1 hW.2.1 hW.2.2.1 with hs | hs
      · rw [Set.indicator_of_mem (show W ∈ F.deviationGroups 𝔫 from ⟨hs, hW.2.2.2⟩)]
        linarith
      · rw [Set.indicator_of_mem (show W ∈ F.wrappingGroups 𝔫 from ⟨hs, hW.2.2.2⟩)]
        unfold wrappingWeight
        linarith
    · rw [Set.indicator_of_notMem hW]
      linarith
  exact Summable.tsum_le_tsum hpt ((hds.add hws).of_nonneg_of_le
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) hpt) (hds.add hws)

/-- **The regular groups with the constants of `ℓ₀`** ([WL], the proof of `lem:term-bound`, "The
other terms": "the regular sum is bounded as on `ℓ₀` by `prop:old-regions`(ii)"): at a field of the
support, `Σ_{W regular} e^{θ(W)} ‖Y_W‖` converges and is at most the sum over the traversals of the
step of the right sides of `eq:insertion-bound` with the constants of `ℓ₀`, plus
`Σ_{1 ≤ j ≤ k} 2^{k-j+1} A^×_j`. -/
theorem summable_and_tsum_regular_le_ordinary (h : F.IsDressedCore π c b a hG) (hΛ : 0 < Λ)
    (hx : t.integrand x ≠ 0) :
    Summable (F.regularWeight a hG x) ∧ ∑' W, F.regularWeight a hG x W ≤
      ∑ 𝔫 ∈ loopTraversals γ (C.L ^ k),
          ordinaryInsertionBound c b t.label γ (t.backgroundField x) 𝔫 +
        ∑ j ∈ Icc 1 k, b.crossGrowth j * b.crossBound j := by
  have hnn : ∀ W, 0 ≤ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ :=
    fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have h₁ := summable_and_tsum_indicator_le_sum_indicator (s := loopTraversals γ (C.L ^ k))
    (A := {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross}) (u := F.ordinaryBoundGroups)
    (fun _ _ _ _ ↦ hnn _) (fun W hW ↦ ?_) fun 𝔫 _ ↦
      (h.summable_insertionWeight x hx 𝔫).of_nonneg_of_le
        (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hnn _) _)
        (Set.indicator_le_indicator_of_subset (F.ordinaryBoundGroups_subset_boundGroups 𝔫)
          fun _ ↦ hnn _)
  · have h₂ := h.summable_and_tsum_regular_le_add_of_not_isCross_le hx h₁.1
      (h₁.2.trans (sum_le_sum fun 𝔫 _ ↦ h.ordinaryInsertionWeight_le hΛ hx 𝔫))
    exact ⟨h₂.1, h₂.2.trans (add_le_add le_rfl (h.summable_and_tsum_cross_le hx).2)⟩
  · obtain ⟨𝔫, h𝔫⟩ := W.2.traversalsAt_nonempty (C.L ^ k)
    exact ⟨𝔫, W.2.traversalsAt_subset_loopTraversals _ h𝔫, hW.1, hW.2.1, hW.2.2, h𝔫⟩

/-- **The sum over the families is at most the product of the two sums** ([WL], the proof of
`lem:term-bound`, "The other terms", with `eq:family-sum` and `eq:carry-product`): at a field of
the support, `|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ exp (Σ_{W regular} e^{θ(W)} ‖Y_W‖) ·
e^{C_fam V}`, with the total history volume `V` of the label. -/
theorem norm_leadingWord_add_familySum_le_exp_mul_exp (h : F.IsDressedCore π c b a hG)
    (hx : t.integrand x ≠ 0) :
    ‖t.leadingWord π γ x + F.familySum π a hG x‖ ≤
      Real.exp (∑' W, F.regularWeight a hG x W) *
        Real.exp (c.Cfam * t.label.historyVolume univ) := by
  classical
  have hsplit := summable_and_norm_tsum_le_exp_tsum_mul_tsum F.attached
    (regularWeight_nonneg x) (h.summable_and_tsum_regular_le hx).1
    (F.attachedFamilyWeight_nonneg a hG x) (h.summable_attachedFamilyWeight x hx)
    (norm_familyTerm_le_mul_attachedFamilyWeight (π := π)
      fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1)
  rw [F.leadingWord_add_familySum_eq_tsum a hG x hsplit.1.of_norm]
  exact hsplit.2.trans (mul_le_mul_of_nonneg_left (h.tsum_attachedFamilyWeight_le x hx)
    (Real.exp_pos _).le)

/-- **The real part of the exponent** ([WL] `eq:scalar-bounds` and the proof of `lem:term-bound`):
`Re 𝓔_k ≤ Σ_{j ≤ k} ε_j + Σ_{1 ≤ n ≤ k} C_□ Λ_* M R_n τ̂_n² #_n(Z_n)`. The coefficient of
`M R_n τ̂_n²` is `Cblock = C_□ Λ_*` when the input bound is `τ̂_n²`. For the run,
`b.localBound n = C_lt τ̂_n²` already includes `C_lt`, so `c.Cblock * b.localBound n`
accounts for `C_□ Λ_* τ̂_n²` (see `DressedLoopConstants.Cblock`). -/
theorem re_exponent_le (h : F.IsDressedCore π c b a hG) :
    F.exponent.re ≤ b.constBound + ∑ j : Fin k, c.Cblock * (C.M * C.R (j + 1)) *
      b.localBound (j + 1 : ℕ) * C.rCubeCount (j + 1) (t.label.Z (j + 1)) := by
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add h.norm_constant_le
    ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_))))
  exact (norm_tsum_le_tsum_norm (h.summable_localTerm j)).trans (h.tsum_localTerm_le_rCubeCount j)

/-- **The local terms cost at most `w V`** under the condition
`C_□ Λ_* M R_n τ̂_n² ≤ w L⁴ (M R_n)⁴` at the steps `n ≤ k` ([WL] `eq:attached-condition`, with
`w = 1`): `Re 𝓔_k ≤ Σ_{j ≤ k} ε_j + w V`, each cube of side `M R_n` containing `(M R_n)⁴` points
of the scale `n`, which the total history volume `V` weights by `L⁴`
(`Label.attachedExponent_le_mul_historyVolume`). -/
theorem re_exponent_le_add_mul_historyVolume (h : F.IsDressedCore π c b a hG) {w : ℝ} (hw : 0 ≤ w)
    (hcond : c.AttachedCondition C b.localBound w k) :
    F.exponent.re ≤ b.constBound + w * t.label.historyVolume univ := by
  have e : ∑ j : Fin k, c.Cblock * (C.M * C.R (j + 1)) * b.localBound (j + 1 : ℕ) *
        (C.rCubeCount (j + 1) (t.label.Z (j + 1)) : ℝ) =
      t.label.attachedExponent (fun n ↦ c.Cblock * (C.M * C.R n) * b.localBound n) univ := by
    rw [Label.attachedExponent, sum_range_succ', Fin.sum_univ_eq_sum_range
      (fun n ↦ c.Cblock * (C.M * C.R (n + 1)) * b.localBound (n + 1) *
        (C.rCubeCount (n + 1) (t.label.Z (n + 1)) : ℝ))]
    simp [Label.Z_zero]
  calc F.exponent.re ≤ _ := h.re_exponent_le
    _ ≤ b.constBound + w * t.label.historyVolume univ := by
      rw [e]
      gcongr
      exact Label.attachedExponent_le_mul_historyVolume hw hcond univ

/-- **The class-level form of [WL] `eq:term-bound`** on any term. At a field of the support,
assume `Σ_{W regular} e^{θ(W)} ‖Y_W‖ ≤ R` and, for `η ≥ 0`, the condition
`C_□ Λ_* M R_n τ̂_n² ≤ η L⁴ (M R_n)⁴` at the steps `n ≤ k` (`eq:attached-condition`). Then

`|𝒲_k| ≤ |κ| e^{Σ_{j ≤ k} ε_j + R} e^{(C_fam + η) V}`,

with the total history volume `V`, the sum of the history volumes `P(X)` of the components `X` of
the region of large fields at the step, so that the last factor is
`∏_{X ∈ Z(ℓ)} e^{(C_fam + η) P(X)}`.
[WL] has `η = 1`, so that `C_fam + η = C_w` (`eq:attached-weight`), and bounds the regular groups
"as on `ℓ₀`" (`prop:old-regions`(ii), `IsDressedCore.summable_and_tsum_regular_le_ordinary`). -/
theorem norm_value_le_of_tsum_regularWeight_le (h : F.IsDressedCore π c b a hG)
    {x : t.Field} (hx : t.integrand x ≠ 0) (κ₀ : ℂ) {R η : ℝ}
    (hR : ∑' W, F.regularWeight a hG x W ≤ R) (hη : 0 ≤ η)
    (hA : c.AttachedCondition C b.localBound η k) :
    ‖F.value π a hG κ₀ x‖ ≤ ‖κ₀‖ * Real.exp (b.constBound + R) *
      Real.exp ((c.Cfam + η) * t.label.historyVolume univ) := by
  rw [value, norm_mul, norm_mul, Complex.norm_exp]
  calc ‖κ₀‖ * Real.exp F.exponent.re * ‖t.leadingWord π γ x + F.familySum π a hG x‖
      ≤ ‖κ₀‖ * Real.exp (b.constBound + η * t.label.historyVolume univ) *
          (Real.exp R * Real.exp (c.Cfam * t.label.historyVolume univ)) := by
        gcongr
        · exact h.re_exponent_le_add_mul_historyVolume hη hA
        · exact (h.norm_leadingWord_add_familySum_le_exp_mul_exp hx).trans (by gcongr)
    _ = _ := by
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end IsDressedCore

/-! ### The bounds for the full class of [WL] `def:dressed-loop` -/

namespace IsDressed

variable (h : F.IsDressed π c b a hG)
include h

/-- [WL] `prop:old-regions`(ii) for ordinary insertions of the full class. -/
theorem ordinaryInsertionWeight_le :
    type_of% (@h.toIsDressedCore.ordinaryInsertionWeight_le (x := x)) :=
  h.toIsDressedCore.ordinaryInsertionWeight_le

/-- [WL] `lem:term-bound` for the full class with the ordinary insertion bounds. -/
theorem summable_and_tsum_regular_le_ordinary :
    type_of% (@h.toIsDressedCore.summable_and_tsum_regular_le_ordinary (x := x)) :=
  h.toIsDressedCore.summable_and_tsum_regular_le_ordinary

/-- [WL] `eq:family-sum` and `eq:carry-product` for the full class. -/
theorem norm_leadingWord_add_familySum_le_exp_mul_exp :
    type_of% (@h.toIsDressedCore.norm_leadingWord_add_familySum_le_exp_mul_exp (x := x)) :=
  h.toIsDressedCore.norm_leadingWord_add_familySum_le_exp_mul_exp

/-- [WL] `eq:scalar-bounds` for the real part of the exponent in the full class. -/
theorem re_exponent_le :
    type_of% (@h.toIsDressedCore.re_exponent_le) :=
  h.toIsDressedCore.re_exponent_le

/-- [WL] `eq:attached-condition` and the history volume bound for the full class. -/
theorem re_exponent_le_add_mul_historyVolume :
    type_of% (@h.toIsDressedCore.re_exponent_le_add_mul_historyVolume) :=
  h.toIsDressedCore.re_exponent_le_add_mul_historyVolume

/-- [WL] `eq:term-bound` for the full class with regular sum at most `R`. -/
theorem norm_value_le_of_tsum_regularWeight_le
    (hx : t.integrand x ≠ 0) (κ₀ : ℂ) {R : ℝ} (hR : ∑' W, F.regularWeight a hG x W ≤ R) {w : ℝ}
    (hw : 0 ≤ w) (hcond : c.AttachedCondition C b.localBound w k) :
    ‖F.value π a hG κ₀ x‖ ≤ ‖κ₀‖ * Real.exp (b.constBound + R) *
      Real.exp ((c.Cfam + w) * t.label.historyVolume univ) :=
  h.toIsDressedCore.norm_value_le_of_tsum_regularWeight_le hx κ₀ hR hw hcond

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
