module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.StageCoordinateSets
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.Core.ConstraintLocality

/-!
# The action along the stages of the operation `𝐑`

In a small and old component `X` the stages of the operation `𝐑` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:preparatory`) pass from the `m`-th sequence of
domains to the `(m+1)`-th, which differs from it in the domain of the scale `j + 1 = h + m + 1`
alone, grown by `D_j` (`def:successive-sequences`).  `lem:stage-action` says that the action does
not increase along the stages: a minimal configuration of the `m`-th sequence is a competitor for
the `(m+1)`-th, whose data are those of the `m`-th on the common bonds and their averages on the
new bonds `𝖼(D_j)`.

The argument is one about two sequences of domains of which the second grows from the first at one
scale (`DomainSeq.IsGrowthAt`), and this file proves it in that generality:

* **the regularity**: every domain of the index `i` of the second lies in the domain of the index
  `i - 1` of the first, so that `𝔘_W(α)` of the first lies in `𝔘_W(L³ α)` of the second
  (`DomainSeq.IsGrowthAt.regularFields_subset`);
* **the data**: a bond of a layer of the second sequence is a bond of the same layer of the first,
  or a new bond of the layer `j + 1`, whose blocks `𝖡¹_c` carry bonds of the layer `j` of the first
  only; so a field with the data of the first has, at the new bonds, the averages of these data
  (`DomainSeq.IsGrowthAt.fieldsWithData_subset`);
* **the action**: a minimal field of the second sequence has an action at most that of a field of
  `𝔘_W(B₃ε₁) ∩ 𝔙_W(V)` for the first, when `L³ B₃ ε₁ ≤ a^v_0`
  (`DomainSeq.IsGrowthAt.action_le`).

The stages then supply the growth (`Label.IsSmallOld.isGrowthAt_stageSeq`, and for the localised
sequences `DomainSeq.IsGrowthAt.localisedSeq`) and identify the new bonds of the localised
sequences with bonds of `𝖼(D_j)` (`Label.IsSmallOld.mem_stageCoarseBonds_of_mem_layerBonds`), which
gives `lem:stage-action` (`Label.IsSmallOld.action_le_of_stage`).  At the data `V^{(m)}` of the
stages the hypotheses on the data hold (`Label.IsSmallOld.stageLocalData_stageData_succ`,
`Label.IsSmallOld.stepAverage_stageLocalData`): this is the form
`Label.IsSmallOld.action_le_of_stageData` which `lem:stage-test-action` and
`prop:operation-failures` apply on the support `X`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsGrowthAt`: the sequence `D'` is `D` with its domain of the
  index `j + 1` enlarged.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsGrowthAt.regularFields_subset`,
  `CoreLean.WilsonLoop.DomainSeq.IsGrowthAt.fieldsWithData_subset`: the constraint set of the first
  sequence in that of the second.
* `CoreLean.WilsonLoop.DomainSeq.IsGrowthAt.action_le`: `lem:stage-action` for two sequences.
* `CoreLean.WilsonLoop.Label.IsSmallOld.action_le_of_stage`: `lem:stage-action`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.action_le_of_stageData`: `lem:stage-action` at the data of
  the stages, `A_X(U^{(m+1)}) ≤ A_X(U^{(m)})`.

## Implementation notes

* **Minimal configurations.**  A minimal configuration for regular data is, in the Core, a field of
  `𝔘_Y(B₃ ε₁) ∩ 𝔙_Y(V)` which is minimal in `𝔘_Y(a^v_0) ∩ 𝔙_Y(V)` (`thm:minimiser`(i),
  `thm:support`).  The statements here take these properties as hypotheses, and not the regularity
  of the data from which `thm:minimiser` produces them; so they need neither `ε₁ ≤ a^v_1` nor the
  regularity of the data.
* **The support.**  Of the support `Y` the statements use only that it contains the blocks of the
  bonds of the layers of both sequences which it reads (`DomainSeq.ContainsLayerBlocks`), and of
  the second sequence `2L ≤ R M`, so that the blocks of a bond meeting its domain of an index lie in
  the domain of the index below.

## References

* Core, `lem:stage-action` and its proof, `def:successive-sequences`, `def:preparatory-tests`,
  `def:regular-fields`, `def:minimal`, `thm:minimiser`, `thm:support`, `lem:average`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The spacing grows by at most the factor `L` from the index `i - 1` to `i`: `a_i = L a_{i-1}` for
`i ≥ 1` (`Scales.spacing_succ`), and `a_0 ≤ L a_0`. -/
theorem Scales.spacing_le_mul_spacing_sub_one (S : Scales) (i : ℕ) :
    S.spacing i ≤ S.L * S.spacing (i - 1) := by
  rcases i with _ | i
  · exact le_mul_of_one_le_left (S.spacing_pos 0).le (Nat.one_le_cast.2 S.L_pos)
  · exact (S.spacing_succ i).le

namespace DomainSeq

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **`D'` grows from `D` at the index `j + 1`** (Core, `def:successive-sequences`: the
`(m+1)`-th sequence is the `m`-th with its domain of the scale `h + m + 1` enlarged by `D_{h+m}`):
the two sequences have the same domains but that of the index `j + 1`, which is larger for `D'`. -/
structure IsGrowthAt (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (j : ℕ) : Prop where
  /-- The domains of the indices other than `j + 1` agree. -/
  Ω_eq_of_ne : ∀ i, i ≠ j + 1 → D'.Ω i = D.Ω i
  /-- The domain of the index `j + 1` grows. -/
  Ω_subset : D.Ω (j + 1) ⊆ D'.Ω (j + 1)

namespace IsGrowthAt

variable {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {j : ℕ} (h : D.IsGrowthAt D' j)
include h

/-- **Every domain of the second sequence lies in the domain of the first one index below**
(Core, the proof of `lem:stage-action`, "The regularity"). -/
theorem Ω_subset_sub_one (i : ℕ) : D'.Ω i ⊆ D.Ω (i - 1) := by
  by_cases hi : i = j + 1
  · subst hi
    rw [Nat.add_sub_cancel, ← h.Ω_eq_of_ne j (by omega)]
    exact D'.Ω_succ_subset j
  · rw [h.Ω_eq_of_ne i hi]
    exact D.Ω_anti (Nat.sub_le i 1)

/-- The layers of the second sequence but that of the index `j + 1` lie in those of the first: the
layer of the index `j` loses the bonds which meet the new domain, and the others do not change. -/
theorem layerBonds_subset {i : ℕ} (hi : i ≤ S.k) (hij : i ≠ j + 1) :
    D'.layerBonds i hi ⊆ D.layerBonds i hi := by
  intro b hb
  rw [mem_layerBonds] at hb ⊢
  have hΩ : D.Ω (i + 1) ⊆ D'.Ω (i + 1) := by
    by_cases hi' : i + 1 = j + 1
    · rw [hi']; exact h.Ω_subset
    · rw [h.Ω_eq_of_ne _ hi']
  rw [← h.Ω_eq_of_ne i hij]
  exact ⟨hb.1, fun h' ↦ hb.2.1 (hΩ h'), fun h' ↦ hb.2.2 (hΩ h')⟩

/-- The layers of the indices other than `j` and `j + 1` agree. -/
theorem layerBonds_eq {i : ℕ} (hi : i ≤ S.k) (hij : i ≠ j) (hij' : i ≠ j + 1) :
    D'.layerBonds i hi = D.layerBonds i hi := by
  rw [layerBonds_eq_sdiff, layerBonds_eq_sdiff, h.Ω_eq_of_ne i hij',
    h.Ω_eq_of_ne (i + 1) (by omega)]

/-- The layer of the index `j + 1` grows: it gains the bonds which meet the new part of the
domain. -/
theorem layerBonds_succ_subset (hj : j + 1 ≤ S.k) :
    D.layerBonds (j + 1) hj ⊆ D'.layerBonds (j + 1) hj := by
  rw [layerBonds_eq_sdiff, layerBonds_eq_sdiff, h.Ω_eq_of_ne (j + 1 + 1) (by omega)]
  exact sdiff_subset_sdiff (Scales.bondsMeeting_mono h.Ω_subset) subset_rfl

/-- A bond of the layer `j + 1` of the second sequence which is not one of the first does not meet
the domain `Ω_{j+1}` of the first. -/
theorem notMem_bondsMeeting (hj : j + 1 ≤ S.k) {c : Fin 4 × Site (S.cellNum (j + 1))}
    (hc : c ∈ D'.layerBonds (j + 1) hj) (hc' : c ∉ D.layerBonds (j + 1) hj) :
    c ∉ S.bondsMeeting (j + 1) hj (D.Ω (j + 1)) := by
  rw [layerBonds_eq_sdiff, mem_sdiff] at hc hc'
  rw [← h.Ω_eq_of_ne (j + 1 + 1) (by omega)] at hc'
  exact fun h' ↦ hc' ⟨h', hc.2⟩

/-- **The blocks of a new bond carry bonds of the layer `j` of the first sequence** (Core, the proof
of `lem:stage-action`, "The averages"): for a bond `c` of the layer `j + 1` of the second sequence
which is not one of the first, the bonds of `T^{(j)}` with both ends in the blocks of `c` are bonds
of the layer `j` of the first, if `2L ≤ R' M'`.  The blocks lie in `Ω'_j = Ω_j`
(`bondCells_subset_Ω_pred_of_mem_bondsMeeting`), and they do not meet `Ω_{j+1}`, a union of cells of
`T^{(j+1)}` which `c` does not meet. -/
theorem mem_layerBonds_of_mem_bondsWithin (hRM : 2 * S.L ≤ R' * S.L ^ e') (hj : j + 1 ≤ S.k)
    {c : Fin 4 × Site (S.cellNum (j + 1))} (hc : c ∈ D'.layerBonds (j + 1) hj)
    (hc' : c ∉ D.layerBonds (j + 1) hj) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ S.bondsWithin j (by omega) (S.bondCells hj c)) : b ∈ D.layerBonds j (by omega) := by
  have hcΩ := h.notMem_bondsMeeting hj hc hc'
  have hcells : S.bondCells hj c ⊆ D.Ω j := by
    have := D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hj
      (by rw [layerBonds_eq_sdiff] at hc; exact (mem_sdiff.1 hc).1)
    rwa [Nat.add_sub_cancel, h.Ω_eq_of_ne j (by omega)] at this
  have hdisj : ∀ x ∈ S.bondCells hj c, x ∉ D.Ω (j + 1) := by
    intro x hx hxΩ
    refine hcΩ (Scales.mem_bondsMeeting.2 ?_)
    have hcx := ((D.isUnion_cells hj).mem_iff_centre x).1 hxΩ
    rcases Scales.mem_bondCells.1 hx with hx' | hx' <;> rw [hx'] at hcx
    exacts [Or.inl hcx, Or.inr hcx]
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  exact D.mem_layerBonds.2 ⟨Or.inl (hcells h₁), hdisj _ h₁, hdisj _ h₂⟩

end IsGrowthAt

end DomainSeq

/-! ### The regular fields -/

section Regular

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {W : Finset (Site S.size)}
  {hG : G.LieInput} {α : ℝ}

/-- **`𝔘_W(α)` of a sequence lies in `𝔘_W(L³ α)` of a sequence whose domains lie one index lower**
(Core, the proof of `lem:stage-action`, "The regularity"): a plaquette or a bond of the domain of
the index `i` of `D'` is one of the domain of the index `i - 1` of `D`, where the bounds of
`def:regular-fields`(i) are `α (a₀/a_{i-1})² ≤ L² α (a₀/a_i)²` and
`α a_{i-1}^{-3} ≤ L³ α a_i^{-3}`.  It is `regularFields_subset_of_Ω_subset` one index
lower. -/
theorem DomainSeq.regularFields_subset_of_Ω_subset_sub_one (hΩ : ∀ i, D'.Ω i ⊆ D.Ω (i - 1))
    (hα : 0 ≤ α) :
    regularFields D W hG α ⊆ regularFields D' W hG (S.L ^ 3 * α) := by
  have hL : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  -- `1/a_{i-1} ≤ L/a_i`
  have key : ∀ i, (S.spacing (i - 1))⁻¹ ≤ S.L * (S.spacing i)⁻¹ := fun i ↦ by
    have h₁ := S.spacing_pos i
    have h₂ := S.spacing_pos (i - 1)
    rw [← div_eq_mul_inv, le_div_iff₀ h₁, ← div_eq_inv_mul, div_le_iff₀ h₂]
    exact S.spacing_le_mul_spacing_sub_one i
  refine fun U hU ↦ ⟨fun i hi p hp ↦ ?_, fun i hi b hb hbi ↦ ?_⟩
  · have hp' : p ∈ plaquettesIn (W ∩ D.Ω (i - 1)) :=
      mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1,
        (mem_plaquettesIn.1 hp).2.trans (inter_subset_inter_left (hΩ i))⟩
    refine (hU.1 (i - 1) (by omega) p hp').trans ?_
    have h₀ := S.spacing_pos 0
    have hk : S.spacing 0 / S.spacing (i - 1) ≤ S.L * (S.spacing 0 / S.spacing i) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (key i) h₀.le
    calc α * (S.spacing 0 / S.spacing (i - 1)) ^ 2
        ≤ α * (S.L * (S.spacing 0 / S.spacing i)) ^ 2 := by
          have : 0 ≤ S.spacing 0 / S.spacing (i - 1) := div_nonneg h₀.le (S.spacing_pos _).le
          gcongr
      _ = S.L ^ 2 * α * (S.spacing 0 / S.spacing i) ^ 2 := by ring
      _ ≤ S.L ^ 3 * α * (S.spacing 0 / S.spacing i) ^ 2 := by
        gcongr
        norm_num
  · refine (hU.2 (i - 1) (by omega) b hb (bondsIn_mono (hΩ i) hbi)).trans ?_
    calc α / S.spacing (i - 1) ^ 3 = α * ((S.spacing (i - 1))⁻¹) ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ α * (S.L * (S.spacing i)⁻¹) ^ 3 := by
          have := (inv_pos.2 (S.spacing_pos (i - 1))).le
          gcongr
          exact key i
      _ = S.L ^ 3 * α / S.spacing i ^ 3 := by rw [mul_pow, inv_pow]; ring

/-- **`𝔘_W(α)` of a sequence lies in `𝔘_W(L³ α)` of a sequence grown from it at one index** (Core,
the proof of `lem:stage-action`, "The regularity"). -/
theorem DomainSeq.IsGrowthAt.regularFields_subset {j : ℕ} (h : D.IsGrowthAt D' j) (hα : 0 ≤ α) :
    regularFields D W hG α ⊆ regularFields D' W hG (S.L ^ 3 * α) :=
  regularFields_subset_of_Ω_subset_sub_one h.Ω_subset_sub_one hα

end Regular

/-! ### The data -/

section Data

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W : Finset (Site S.size)} {j : ℕ}

/-- **A field with the data of a sequence has the data of a sequence grown from it at one index**
(Core, the proof of `lem:stage-action`, "The averages"), for data `V'` of the second sequence which
equal the data `V` of the first on the bonds of the layers of both and are the averages
`M(V_j)` of the data of the layer `j` on the new bonds of the layer `j + 1`, on a set `W` which
contains the blocks of the bonds of the layers of both sequences that it reads, and if `2L ≤ R' M'`.
At a new bond `c`, `M^{j+1}(U)(c) = M(M^j(U))(c)` reads `M^j(U)` on the bonds within the blocks of
`c` (`lem:average`(ii)), which are bonds of the layer `j` of the first sequence
(`IsGrowthAt.mem_layerBonds_of_mem_bondsWithin`), where `M^j(U) = V_j`. -/
theorem DomainSeq.IsGrowthAt.fieldsWithData_subset (h : D.IsGrowthAt D' j)
    (hRM : 2 * S.L ≤ R' * S.L ^ e') (hj : j + 1 ≤ S.k) (hW : D.ContainsLayerBlocks W)
    (hW' : D'.ContainsLayerBlocks W) {V V' : Data G S}
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ D'.layerBonds i hi →
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V' i b.1 b.2 = V i b.1 b.2)
    (havg : ∀ c ∈ D'.layerBonds (j + 1) hj, c ∉ D.layerBonds (j + 1) hj →
      (S.cells (j + 1) hj).centre c.2 ∈ W → (S.cells (j + 1) hj).centre (c.2 + unit _ c.1) ∈ W →
        V' (j + 1) c.1 c.2 = stepAverage S hr j hj (V j) c.1 c.2) :
    fieldsWithData hr D W V ⊆ fieldsWithData hr D' W V' := by
  intro U hU i hi b hb h₁ h₂
  by_cases hbD : b ∈ D.layerBonds i hi
  · rw [hW.fieldAverage_extend_eq hr subset_rfl U _ V.background hbD h₁ h₂,
      hU i hi b hbD h₁ h₂, hV i hi b hbD hb h₁ h₂]
  obtain rfl : i = j + 1 := by
    by_contra hij
    exact hbD (h.layerBonds_subset hi hij hb)
  have hcells := hW' (j + 1) hi b hb h₁ h₂
  rw [havg b hb hbD h₁ h₂, fieldAverage_succ_eq_stepAverage]
  refine stepAverage_apply_congr_of_mem_bondsWithin hr hi (S.isUnion_bondCells hi b)
    (fun b' hb' ↦ ?_) (Scales.mem_bondsWithin.2
      ⟨S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b⟩)
  have hb'D := h.mem_layerBonds_of_mem_bondsWithin hRM hi hb hbD hb'
  obtain ⟨h₁', h₂'⟩ := Scales.mem_bondsWithin.1 hb'
  rw [hW.fieldAverage_extend_eq hr subset_rfl U _ V.background hb'D (hcells h₁') (hcells h₂')]
  exact hU j (by omega) b' hb'D (hcells h₁') (hcells h₂')

end Data

/-! ### The action -/

section Action

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
  {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W : Finset (Site S.size)} {j : ℕ} {hG : G.LieInput}

/-- **The action does not increase from a sequence to a sequence grown from it at one index**
(Core, `lem:stage-action` for two sequences): let `V'` be data of the second sequence which equal
the data `V` of the first on the bonds of the layers of both and are the averages `M(V_j)` on the
new bonds of the layer `j + 1`; let `U ∈ 𝔘_W(α) ∩ 𝔙_W(V)` for the first sequence and `U'` minimal
in `𝔘_W(a^v_0) ∩ 𝔙_W(V')` for the second.  If `L³ α ≤ a^v_0`, then `A_W(U') ≤ A_W(U)`: `U` is a
competitor for `U'` (`IsGrowthAt.regularFields_subset`, `IsGrowthAt.fieldsWithData_subset`).  For a
minimal configuration `U` for `V` (`thm:minimiser`(i)), `α = B₃ ε₁`. -/
theorem DomainSeq.IsGrowthAt.action_le (h : D.IsGrowthAt D' j) (hRM : 2 * S.L ≤ R' * S.L ^ e')
    (hj : j + 1 ≤ S.k) (hW : D.ContainsLayerBlocks W) (hW' : D'.ContainsLayerBlocks W)
    {V V' : Data G S}
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ D'.layerBonds i hi →
      (S.cells i hi).centre b.2 ∈ W → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
        V' i b.1 b.2 = V i b.1 b.2)
    (havg : ∀ c ∈ D'.layerBonds (j + 1) hj, c ∉ D.layerBonds (j + 1) hj →
      (S.cells (j + 1) hj).centre c.2 ∈ W → (S.cells (j + 1) hj).centre (c.2 + unit _ c.1) ∈ W →
        V' (j + 1) c.1 c.2 = stepAverage S hr j hj (V j) c.1 c.2)
    {α a₀v : ℝ} (hα : 0 ≤ α) (hαa : S.L ^ 3 * α ≤ a₀v) {U U' : SupportField G W}
    (hU : U ∈ regularFields D W hG α) (hUV : U ∈ fieldsWithData hr D W V)
    (hU' : IsMinimal hr D' W hG a₀v V' U') :
    U'.action ≤ U.action :=
  isMinOn_iff.1 hU'.2 U ⟨regularFields_mono hαa (h.regularFields_subset hα hU),
    h.fieldsWithData_subset hRM hj hW hW' hV havg hUV⟩

end Action

/-! ### The stages -/

namespace DomainSeq.IsGrowthAt

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {j : ℕ}

/-- **Localisation keeps the growth** (Core, `def:localised-sequence`): the sequences localised to a
set `Y` of two sequences of which the second grows from the first at one index are again so, the
localisation intersecting every domain with the domain of the minimal sequence of `Y`. -/
theorem localisedSeq (h : D.IsGrowthAt D' j) {eMc : ℕ} (M₁ : ℕ) (Y : Finset (Site S.size))
    {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {heMc_le' : eMc ≤ e'} {hR : 27 ≤ R} {hR' : 27 ≤ R'}
    {p : ℕ} {hp : p ≤ S.k} :
    (D.localisedSeq eMc M₁ Y heMc heMc_le hR p hp).IsGrowthAt
      (D'.localisedSeq eMc M₁ Y heMc heMc_le' hR' p hp) j where
  Ω_eq_of_ne i hi := by rw [localisedSeq_Ω, localisedSeq_Ω, h.Ω_eq_of_ne i hi]
  Ω_subset := by
    rw [localisedSeq_Ω, localisedSeq_Ω]
    exact inter_subset_inter h.Ω_subset subset_rfl

end DomainSeq.IsGrowthAt

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
  {G : GaugeGroup N} (𝔫 : StageNumbers C G)

/-- **The `(m+1)`-th sequence grows from the `m`-th at the scale `h + m + 1`** (Core,
`def:successive-sequences`(i) and the remark after it): `Ω^{(m+1)}_{j+1} = Ω''_{j+1} ⊇ Ω_{j+1} =
Ω^{(m)}_{j+1}`, `j = h + m`, and the other domains agree. -/
theorem isGrowthAt_stageSeq (m : ℕ) :
    (hX.stageSeq hL m).IsGrowthAt (hX.stageSeq hL (m + 1)) (P.oldOrder n + m) where
  Ω_eq_of_ne i hi := stageΩ_succ_of_ne hi
  Ω_subset := by
    rw [stageSeq_Ω, stageSeq_Ω, stageΩ_of_gt (by omega), stageΩ_succ_self]
    exact hX.Ω_subset_reducedΩ _

/-- **The `m`-th sequence localised to a set `Y`** (Core, `def:successive-sequences`(iii),
`def:localised-sequence`): `{Ω^{(m)}_i ∩ Ω_i(Y)}_{i ≤ n}`, with the block size `M_c` and the
distance `M₁` of the numbers `𝔫`.  For `Y = X` it is the sequence `stageLocalSeq` of
`U^{(m)}_{n,X}`. -/
def stageLocalSeqOn (Y : Finset (Site C.size)) (m : ℕ) :
    DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27 :=
  (hX.stageSeq hL m).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y 𝔫.cubeTest.heMc 𝔫.eMc_le_eM
    le_rfl n ℓ.ord_le

/-- At `Y = X` the localised sequence is that of `U^{(m)}_{n,X}`. -/
@[simp]
theorem stageLocalSeqOn_unionSites (m : ℕ) :
    hX.stageLocalSeqOn hL 𝔫 ((C.pi n ℓ.ord_le).unionSites X) m = hX.stageLocalSeq hL 𝔫 m :=
  rfl

/-- The `(m+1)`-th sequence localised to `Y` grows from the `m`-th at the scale `h + m + 1`. -/
theorem isGrowthAt_stageLocalSeqOn (Y : Finset (Site C.size)) (m : ℕ) :
    (hX.stageLocalSeqOn hL 𝔫 Y m).IsGrowthAt (hX.stageLocalSeqOn hL 𝔫 Y (m + 1))
      (P.oldOrder n + m) :=
  (hX.isGrowthAt_stageSeq hL m).localisedSeq _ _

/-- **The new bonds of a stage are those of `𝖼(D_j)`** (Core, the proof of `lem:stage-action`, "The
averages": "the other bonds are those of `𝖼(D_j)`, in the layer `j + 1`"): a bond of the layer
`j + 1 = h + m + 1` of the `(m+1)`-th sequence localised to a set `Y ⊇ X` which is not one of the
`m`-th meets `D_j` and does not meet `Ω_{j+1}`.  It meets `Ω''_{j+1} ∩ Ω_{j+1}(Y)` and not
`Ω_{j+1} ∩ Ω_{j+1}(Y)`, so it meets `D_j`; then it lies within `W_j^{∼9} ⊂ Ω_{j+1}(X) ⊂ Ω_{j+1}(Y)`
(`bondsMeeting_oldNbhd_subset_bondsWithin`, `lem:preparatory-geometry`(iv)), so that an end in
`Ω_{j+1}` would be one in `Ω_{j+1} ∩ Ω_{j+1}(Y)`. -/
theorem mem_stageCoarseBonds_of_mem_layerBonds {m : ℕ} (hm : P.oldOrder n + m < n)
    {Y : Finset (Site C.size)} (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ (hX.stageLocalSeqOn hL 𝔫 Y (m + 1)).layerBonds _ (hm.trans_le ℓ.ord_le))
    (hc' : c ∉ (hX.stageLocalSeqOn hL 𝔫 Y m).layerBonds _ (hm.trans_le ℓ.ord_le)) :
    c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm := by
  have hj : P.oldOrder n + m + 1 ≤ C.k := hm.trans_le ℓ.ord_le
  have hcm := (hX.isGrowthAt_stageLocalSeqOn hL 𝔫 Y m).notMem_bondsMeeting hj hc hc'
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hc
  have hΩ' : (hX.stageLocalSeqOn hL 𝔫 Y (m + 1)).Ω (P.oldOrder n + m + 1) =
      (ℓ.Ω (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m)) ∩
        minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y (P.oldOrder n + m + 1) := by
    rw [stageLocalSeqOn, DomainSeq.localisedSeq_Ω_of_le hm, hX.stageSeq_succ_Ω_eq_union hL m]
  have hΩ : (hX.stageLocalSeqOn hL 𝔫 Y m).Ω (P.oldOrder n + m + 1) =
      ℓ.Ω (P.oldOrder n + m + 1) ∩
        minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y (P.oldOrder n + m + 1) := by
    rw [stageLocalSeqOn, DomainSeq.localisedSeq_Ω_of_le hm, stageSeq_Ω, stageΩ_of_gt (by omega)]
  rw [hΩ'] at hc
  rw [hΩ] at hcm
  -- the bond meets `D_j`
  have hD : c ∈ C.bondsMeeting _ hj (ℓ.stageDomain P X (P.oldOrder n + m)) := by
    rcases Scales.mem_bondsMeeting.1 hc.1 with hx | hx <;>
    · obtain ⟨hx, hxY⟩ := mem_inter.1 hx
      rcases mem_union.1 hx with hx | hx
      · exact absurd (Scales.mem_bondsMeeting.2 (by first
          | exact Or.inl (mem_inter.2 ⟨hx, hxY⟩) | exact Or.inr (mem_inter.2 ⟨hx, hxY⟩))) hcm
      · exact Scales.mem_bondsMeeting.2 (by first | exact Or.inl hx | exact Or.inr hx)
  refine mem_stageCoarseBonds.2 ⟨hD, fun hcΩ ↦ hcm ?_⟩
  -- the bond lies within `W_j^{∼9} ⊂ Ω_{j+1}(Y)`
  have hW := Label.bondsMeeting_oldNbhd_subset_bondsWithin (ℓ := ℓ) (X := X) hj le_rfl 8
    (Scales.bondsMeeting_mono (hX.stageDomain_subset_oldNbhd _) hD)
  have hmin : ℓ.oldNbhd X (P.oldOrder n + m) 9 ⊆
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ Y (P.oldOrder n + m + 1) :=
    (hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le (Nat.le_add_right _ _)
      hm le_rfl).trans (minimalDomain_mono hXY _)
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hW
  rcases Scales.mem_bondsMeeting.1 hcΩ with hx | hx
  · exact Scales.mem_bondsMeeting.2 (Or.inl (mem_inter.2 ⟨hx, hmin h₁⟩))
  · exact Scales.mem_bondsMeeting.2 (Or.inr (mem_inter.2 ⟨hx, hmin h₂⟩))

section Action

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The action along the stages** (Core, `lem:stage-action`): let `X` be small and old,
`j = h + m < n`, `Y ⊇ X`, and `W` a set, the common support `Y ∩ W⁺` in the Core, which contains the
blocks of the bonds of the layers of the `m`-th and the `(m+1)`-th sequences localised to `Y` which
it reads.  Let `V'` be data of the localised `(m+1)`-th sequence and `V` data of the localised
`m`-th sequence which equal `V'` on the bonds of the layers of both in `Y` and have the averages
`M(V_j)(c) = V'(c)` at the bonds `c ∈ 𝖼(D_j)`; let `U ∈ 𝔘_Y(α) ∩ 𝔙_Y(V)` for the `m`-th sequence and
`U'` minimal in `𝔘_Y(a^v_0) ∩ 𝔙_Y(V')` for the `(m+1)`-th.  If `L³ α ≤ a^v_0`, then
`A_Y(U) ≥ A_Y(U')`.

For minimal configurations `U`, `U'` on `Y` for data regular with the constant `ε₁ ≤ a^v_1`
(`thm:minimiser`(i), `thm:support`), `U ∈ 𝔘_Y(B₃ ε₁)`, and `α = B₃ ε₁` with `L³ B₃ ε₁ ≤ a^v_0` is
the Core's condition.  The proof is `DomainSeq.IsGrowthAt.action_le`, the new bonds of the localised
sequences being bonds of `𝖼(D_j)` (`mem_stageCoarseBonds_of_mem_layerBonds`). -/
theorem action_le_of_stage {m : ℕ} (hm : P.oldOrder n + m < n) {Y W : Finset (Site C.size)}
    (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    (hY : (hX.stageLocalSeqOn hL 𝔫 Y m).ContainsLayerBlocks W)
    (hY' : (hX.stageLocalSeqOn hL 𝔫 Y (m + 1)).ContainsLayerBlocks W) {V V' : Data G C.toScales}
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeqOn hL 𝔫 Y m).layerBonds i hi,
      b ∈ (hX.stageLocalSeqOn hL 𝔫 Y (m + 1)).layerBonds i hi →
        (C.cells i hi).centre b.2 ∈ W → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ W →
          V i b.1 b.2 = V' i b.1 b.2)
    (havg : ∀ c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
      stepAverage C.toScales hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le) (V (P.oldOrder n + m))
        c.1 c.2 = V' (P.oldOrder n + m + 1) c.1 c.2)
    {α a₀v : ℝ} (hα : 0 ≤ α) (hαa : C.L ^ 3 * α ≤ a₀v) {U U' : SupportField G W}
    (hU : U ∈ regularFields (hX.stageLocalSeqOn hL 𝔫 Y m) W hG α)
    (hUV : U ∈ fieldsWithData hr (hX.stageLocalSeqOn hL 𝔫 Y m) W V)
    (hU' : IsMinimal hr (hX.stageLocalSeqOn hL 𝔫 Y (m + 1)) W hG a₀v V' U') :
    U'.action ≤ U.action :=
  (hX.isGrowthAt_stageLocalSeqOn hL 𝔫 Y m).action_le 𝔫.two_mul_L_le_mul_pow_eMc
    (hm.trans_le ℓ.ord_le) hY hY' (fun i hi b hb hb' h₁ h₂ ↦ (hV i hi b hb hb' h₁ h₂).symm)
    (fun c hc hc' _ _ ↦
      (havg c (hX.mem_stageCoarseBonds_of_mem_layerBonds hL 𝔫 hm hXY hc hc')).symm)
    hα hαa hU hUV hU'

end Action

/-! ### The data of the successive sequences -/

section StageData

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- **`V^{(m)}` and `V^{(m+1)}` agree on the bonds of both determining sets** (Core,
`def:successive-sequences`(ii), (iii), the hypothesis of `lem:stage-action` for the data of the
stages): at a bond of the layers of both the `m`-th and the `(m+1)`-th sequence localised to `X`,
the data of `U^{(m)}_{n,X}` and of `U^{(m+1)}_{n,X}` agree, for `h + m + 1 < n`.  On a bond of the
layers of both unlocalised sequences they are `V^{(m)} = V^{(m+1)}` (the bonds of `𝖼(D_j)` are not
bonds of the `m`-th); on a bond of neither, the averages of the straight extension of the field of
the scale `n`, which the stage does not change; and a bond of the layers of both localised sequences
is not a bond of one unlocalised sequence only, `D_j` lying in `Ω_{j+1}(X)`.

The last stage `j = h + m = n - 1` is excluded: there the stage changes the data `V_n` of the top
scale on `𝖼(D_{n-1})`, and the data of the localised sequences off their layers are averages of
the straight extension of `V_n` (`stageLocalData`), so that their agreement would need the locality
of these averages (`D_{n-1}` lying far from the complement of `X`).  `lem:stage-test-action` uses
the stages `m < N - 1` only, and the general `action_le_of_stage` covers every stage. -/
theorem stageLocalData_stageData_succ {m : ℕ} (hm : P.oldOrder n + m + 1 < n)
    (V : Data G C.toScales) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hb' : b ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerBonds i hi) :
    hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageData P X hr V (m + 1)) i b.1 b.2 =
      hX.stageLocalData hL 𝔫 m (ℓ.stageData P X hr V m) i b.1 b.2 := by
  have hj : P.oldOrder n + m < n := by omega
  have hg := hX.isGrowthAt_stageSeq hL m
  have hD := hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le
    (Nat.le_add_right _ m) hj
  rw [stageData_succ hj]
  by_cases h₁ : b ∈ (hX.stageSeq hL m).layerBonds i hi
  · have h₂ : b ∈ (hX.stageSeq hL (m + 1)).layerBonds i hi := by
      by_contra h₂
      by_cases hij : i = P.oldOrder n + m
      · subst hij
        -- `b` meets `D_j`, which lies in the domain of the scale `j + 1` of the localised
        -- `(m+1)`-th sequence
        have hΩj : (hX.stageSeq hL (m + 1)).Ω (P.oldOrder n + m) =
            (hX.stageSeq hL m).Ω (P.oldOrder n + m) := hg.Ω_eq_of_ne _ (by omega)
        have hΩ₁ : (hX.stageSeq hL m).Ω (P.oldOrder n + m + 1) = ℓ.Ω (P.oldOrder n + m + 1) :=
          stageΩ_of_gt (by omega)
        have hloc : (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) =
            (ℓ.Ω (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m)) ∩
              minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
                ((C.pi n ℓ.ord_le).unionSites X) (P.oldOrder n + m + 1) := by
          rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hj, hX.stageSeq_succ_Ω_eq_union hL m]
        rw [DomainSeq.mem_layerBonds] at h₁ h₂ hb'
        rw [hΩj, hX.stageSeq_succ_Ω_eq_union hL m] at h₂
        rw [hΩ₁] at h₁
        rw [hloc] at hb'
        have key : ∀ x, x ∉ ℓ.Ω (P.oldOrder n + m + 1) →
            x ∈ ℓ.Ω (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m) →
            x ∈ (ℓ.Ω (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m)) ∩
              minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
                ((C.pi n ℓ.ord_le).unionSites X) (P.oldOrder n + m + 1) := fun x hx hx' ↦ by
          rcases mem_union.1 hx' with hx' | hx'
          exacts [absurd hx' hx, mem_inter.2 ⟨mem_union_right _ hx', hD hx'⟩]
        refine h₂ ⟨h₁.1, fun h ↦ hb'.2.1 (key _ h₁.2.1 h), fun h ↦ hb'.2.2 (key _ h₁.2.2 h)⟩
      · rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hij'
        · exact h₂ (hg.layerBonds_succ_subset hi h₁)
        · exact h₂ (hg.layerBonds_eq hi hij hij' ▸ h₁)
    rw [hX.stageLocalData_of_mem hL 𝔫 hi h₂, hX.stageLocalData_of_mem hL 𝔫 hi h₁]
    rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hij
    · refine stageNext_of_notMem _ fun hc ↦ ?_
      rw [hX.stageCoarseBonds_eq hL hj] at hc
      exact (mem_sdiff.1 hc).2 h₁
    · rw [stageNext_of_ne _ hij]
  · have h₂ : b ∉ (hX.stageSeq hL (m + 1)).layerBonds i hi := by
      intro h₂
      rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hij
      · -- `b ∈ 𝖼(D_j)` does not meet `Ω_{j+1}`, which it meets as a bond of the localised layer
        have hc : b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hj := by
          rw [hX.stageCoarseBonds_eq hL hj]
          exact mem_sdiff.2 ⟨h₂, h₁⟩
        rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb
        have hΩ : (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) ⊆ ℓ.Ω (P.oldOrder n + m + 1) :=
          (DomainSeq.localisedSeq_Ω_subset _).trans_eq (stageΩ_of_gt (by omega))
        exact (mem_stageCoarseBonds.1 hc).2 (Scales.bondsMeeting_mono hΩ hb.1)
      · exact h₁ (hg.layerBonds_subset hi hij h₂)
    rw [hX.stageLocalData_of_notMem hL 𝔫 hi h₂, hX.stageLocalData_of_notMem hL 𝔫 hi h₁,
      stageNext_of_ne _ (by omega : n ≠ P.oldOrder n + m + 1)]

/-- **`V^{(m+1)}` is the average of `V^{(m)}` on `𝖼(D_j)`** (Core, `def:successive-sequences`(ii),
(iii), the hypothesis of `lem:stage-action` for the data of the stages): at a bond `c ∈ 𝖼(D_j)`,
`j = h + m`, the datum of `U^{(m+1)}_{n,X}` is the average `M` of the data of `U^{(m)}_{n,X}` of the
scale `j`, for every `W = V^{(m)}`.  The datum is `V^{(m+1)}(c) = M(V^{(m)}_j)(c)`, and the average
reads the bonds within the blocks of `c`, bonds of the layer `j` of the `m`-th sequence
(`DomainSeq.IsGrowthAt.mem_layerBonds_of_mem_bondsWithin`), where the data of `U^{(m)}_{n,X}` are
`V^{(m)}`. -/
theorem stepAverage_stageLocalData_stageNext {m : ℕ} (hm : P.oldOrder n + m < n)
    (W : Data G C.toScales) {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) :
    stepAverage C.toScales hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (hX.stageLocalData hL 𝔫 m W (P.oldOrder n + m)) c.1 c.2 =
      hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageNext P X hr (P.oldOrder n + m) hm W)
        (P.oldOrder n + m + 1) c.1 c.2 := by
  have hj : P.oldOrder n + m + 1 ≤ C.k := hm.trans_le ℓ.ord_le
  rw [hX.stageCoarseBonds_eq hL hm, mem_sdiff] at hc
  rw [hX.stageLocalData_of_mem hL 𝔫 hj hc.1, stageNext_of_mem]
  · refine stepAverage_apply_congr_of_mem_bondsWithin hr hj (C.isUnion_bondCells hj c)
      (fun b hb ↦ hX.stageLocalData_of_mem hL 𝔫 _ ((hX.isGrowthAt_stageSeq hL m)
        |>.mem_layerBonds_of_mem_bondsWithin C.two_mul_L_le_mul_pow_eM hj hc.1 hc.2 hb))
      (Scales.mem_bondsWithin.2
        ⟨C.centre_mem_bondCells_left hj c, C.centre_mem_bondCells_right hj c⟩)
  · rw [hX.stageCoarseBonds_eq hL hm]
    exact mem_sdiff.2 hc

/-- The same for the data `V^{(m)}` of the stages of the data `V` of the label. -/
theorem stepAverage_stageLocalData {m : ℕ} (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n + m + 1))}
    (hc : c ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm) :
    stepAverage C.toScales hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (hX.stageLocalData hL 𝔫 m (ℓ.stageData P X hr V m) (P.oldOrder n + m)) c.1 c.2 =
      hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageData P X hr V (m + 1)) (P.oldOrder n + m + 1)
        c.1 c.2 := by
  rw [stageData_succ hm]
  exact hX.stepAverage_stageLocalData_stageNext hL 𝔫 hr hm _ hc

variable {hG : G.LieInput}

/-- **The action along the stages, at the data of the stages** (Core, `lem:stage-action` on the
support `X ∩ W⁺`, as `lem:stage-test-action` applies it): for `h + m + 1 < n`, a field
`U ∈ 𝔘_X(α) ∩ 𝔙_X` of the data of `U^{(m)}_{n,X}` (`stageLocalData` of `V^{(m)}`) for the `m`-th
sequence localised to `X`, and a field `U'` minimal in `𝔘_X(a^v_0) ∩ 𝔙_X` of the data of
`U^{(m+1)}_{n,X}` for the `(m+1)`-th, with `L³ α ≤ a^v_0`: `A_X(U') ≤ A_X(U)`
(`action_le_of_stage`, with `stageLocalData_stageData_succ` and `stepAverage_stageLocalData`).

The last stage `h + m + 1 = n` is excluded, as in `stageLocalData_stageData_succ`: it is not needed
by `lem:stage-test-action`, and the general `action_le_of_stage` covers every stage at data which
satisfy its hypotheses. -/
theorem action_le_of_stageData {m : ℕ} (hm : P.oldOrder n + m + 1 < n)
    (V : Data G C.toScales) {α a₀v : ℝ} (hα : 0 ≤ α) (hαa : C.L ^ 3 * α ≤ a₀v)
    {U U' : SupportField G (ℓ.componentSupport X)}
    (hU : U ∈ regularFields (hX.stageLocalSeq hL 𝔫 m) _ hG α)
    (hUV : U ∈ fieldsWithData hr (hX.stageLocalSeq hL 𝔫 m) _
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P X hr V m)))
    (hU' : IsMinimal hr (hX.stageLocalSeq hL 𝔫 (m + 1)) _ hG a₀v
      (hX.stageLocalData hL 𝔫 (m + 1) (ℓ.stageData P X hr V (m + 1))) U') :
    U'.action ≤ U.action :=
  hX.action_le_of_stage hL 𝔫 (by omega) subset_rfl (hX.containsLayerBlocks_componentSupport hL 𝔫 m)
    (hX.containsLayerBlocks_componentSupport hL 𝔫 (m + 1))
    (fun _ hi _ hb hb' _ _ ↦ (hX.stageLocalData_stageData_succ hL 𝔫 hr hm V hi hb hb').symm)
    (fun _ hc ↦ hX.stepAverage_stageLocalData hL 𝔫 hr (by omega) V hc) hα hαa hU hUV hU'

end StageData

end Label.IsSmallOld

end WilsonLoop

end CoreLean
