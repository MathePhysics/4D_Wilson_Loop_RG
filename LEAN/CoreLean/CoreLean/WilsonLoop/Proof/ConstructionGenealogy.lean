module

public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.ConstructionSequence
public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Proof.GenealogyBirth

/-!
# The genealogy of the terms of a construction — Core `lem:step-gluing`, `lem:operation-gluing`

A sequence `ϱ_0, …, ϱ_n` of densities of the construction (`StepFrame.Run`; Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:inductive`) is a genealogy of terms
(`TermGenealogy`): the index of a term determines the term of the density before from which it is
formed, and the marks of the step or of the operation.  The numbers of the choices are those of the
proof of Core `prop:summed-factors`: a step has at most `2 · 2^{K_𝗌}` choices of its marks per cube
of `𝗋_{n+1}` in the new region of large fields, with the number `K_𝗌` of the cubes of `𝗌_{n+1}` in
it, and an operation has at most `385` at a component on which it may act, no treatment or the
second class with one of the `384` orientations.

## Main definitions

* `StepFrame.Run.genealogy`: the genealogy of the terms of a sequence.
* `StepFrame.creditedFactor`: the number `V_n(X; t)` of a component of a term.
* `StepFrame.Run.HasPaidFactors`: the inequalities `eq:summed-step` and `eq:summed-operation` for
  these numbers, an input from the Core which is not proved.

## Main statements

* `StepFrame.IsStepTermOf.exists_label_eq`, `StepFrame.IsOperationTermOf.exists_label_eq`: the
  labels of the new terms.
* `Label.StepTermIndex.card_filter_newΛ_le`: the number of the marks of a step with a given region.
* `CubeSystem.paysHistoryVolume_of_R_le`, `TermGenealogy.paysChoices_of_R_le`: for small couplings
  the gains `ℓ_n^{4r+1}` pay for the history volume and for the choices.
* `StepFrame.Run.HasPaidFactors.tsum_prod_le_one`: `∑_t ∏_X V_n(X; t) e^{B P_n(X)} ≤ 1`.

## References

* Core, `lem:step-gluing`, `lem:operation-gluing`, `def:local-density`, `prop:summed-factors`; [WL]
  `prop:large-field-weight`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The labels after a step -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- The region of large fields of a new label is the union of the cubes outside `Λ_{n+1}`. -/
theorem step_Z_succ (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).Z (n + 1) = (C.r (n + 1) hk).unionSites σ.newΛᶜ := by
  rw [Z, step_Λ_succ, unionSites_compl]

/-- The number of the cubes of `𝗌_{n+1}` in a cube of `𝗋_{n+1}` (`K_𝗌` in the proof of Core
`prop:summed-factors`). -/
def _root_.CoreLean.WilsonLoop.CubeSystem.sPerR (C : CubeSystem) : ℕ :=
  (C.M / (C.L * C.M₂)) ^ 4

theorem _root_.CoreLean.WilsonLoop.CubeSystem.r_side_div_s_side (C : CubeSystem) {j : ℕ}
    (hj : j ≤ C.k) : ((C.r j hj).side / (C.s j hj).side) ^ 4 = C.sPerR := by
  have h : 0 < C.R j * C.L ^ j := by
    have := (C.r j hj).side_pos
    rw [C.r_side, mul_assoc] at this
    exact Nat.pos_of_mul_pos_left this
  rw [C.r_side, C.s_side, CubeSystem.sPerR, mul_assoc, mul_assoc (C.L * C.M₂),
    Nat.mul_div_mul_right _ _ h]

/-- The region `Λ_{n+1}` of an index lies in `Ω_{n+1}`. -/
theorem StepTermIndex.newΛ_subset_region (p : ℓ.StepTermIndex hk) :
    p.newΛ ⊆ (p.region : Finset (C.r (n + 1) hk).Idx) := by
  simpa using p.choice.newΛ_subset_region

/-- The cubes of `𝖱` lie outside `Λ_{n+1}`: the cascade starts outside `𝖱'^∼`. -/
theorem StepTermIndex.R_subset_refine_compl_newΛ (p : ℓ.StepTermIndex hk) :
    p.R ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) p.newΛᶜ := by
  intro c hc
  rw [mem_refine, mem_compl]
  intro h
  have hs := p.choice.newΛ_subset_cascadeStart
  rw [newΛ_choice, R_choice] at hs
  exact disjoint_left.1 CubeSystem.disjoint_cascadeStart_enlarge_meet (hs h)
    (subset_enlarge _ (cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩)))

/-- **The number of the marks of a step with a given region of large fields** (Core, the proof of
`prop:summed-factors`, "A step"): the marks are trivial in `Λ_{n+1}`, so that `Ω_{n+1}` and `𝖱` are
determined by their cubes outside `Λ_{n+1}`. -/
theorem StepTermIndex.card_filter_newΛ_le (Λ : Finset (C.r (n + 1) hk).Idx) :
    #{p : ℓ.StepTermIndex hk | p.newΛ = Λ} ≤ (2 * 2 ^ C.sPerR) ^ #Λᶜ := by
  classical
  have hcard : #(Λᶜ.powerset ×ˢ (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λᶜ).powerset) =
      (2 * 2 ^ C.sPerR) ^ #Λᶜ := by
    rw [card_product, card_powerset, card_powerset, card_refine (C.s_side_dvd_r hk),
      C.r_side_div_s_side hk, mul_pow, ← pow_mul, mul_comm C.sPerR]
  rw [← hcard]
  refine card_le_card_of_injOn (fun p ↦ ((p.region : Finset (C.r (n + 1) hk).Idx) \ Λ, p.R))
    (fun p hp ↦ ?_) fun p hp p' hp' h ↦ ?_
  · obtain rfl := (mem_filter.1 hp).2
    exact mem_product.2 ⟨mem_powerset.2 fun c hc ↦ mem_compl.2 (mem_sdiff.1 hc).2,
      mem_powerset.2 p.R_subset_refine_compl_newΛ⟩
  · have hΛ := (mem_filter.1 hp).2
    have hΛ' := (mem_filter.1 hp').2
    refine StepTermIndex.ext ?_ (congrArg Prod.snd h) (hΛ.trans hΛ'.symm)
    calc (p.region : Finset (C.r (n + 1) hk).Idx)
      _ = (p.region : Finset (C.r (n + 1) hk).Idx) \ Λ ∪ Λ :=
        (sdiff_union_of_subset (hΛ ▸ p.newΛ_subset_region)).symm
      _ = (p'.region : Finset (C.r (n + 1) hk).Idx) \ Λ ∪ Λ :=
        congrArg (· ∪ Λ) (congrArg Prod.fst h)
      _ = p'.region := sdiff_union_of_subset (hΛ' ▸ p'.newΛ_subset_region)

/-- A component of the region of a new label is a union of cubes of `𝗋_{n+1}`. -/
theorem isUnion_of_mem_largeComponents_step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    {X : Finset (C.pi (n + 1) (ℓ.step σ hLR).ord_le).Idx}
    (hX : X ∈ (ℓ.step σ hLR).largeComponents) :
    (C.r (n + 1) hk).IsUnion ((C.pi (n + 1) (ℓ.step σ hLR).ord_le).unionSites X) := by
  rw [← unionSites_compCubes hX]
  exact isUnion_unionSites _

end Label

/-! ### The gains for small couplings -/

section Pays

variable {C : CubeSystem} {ℓ : ℕ → ℝ} {r B : ℝ}

private theorem mul_rpow_pow_four {x : ℝ} (hx : 0 < x) (r : ℝ) :
    x * (x ^ r) ^ 4 = x ^ (4 * r + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm 4 r, Real.rpow_mul hx.le,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_comm]

/-- **The gain `ℓ_n^{4r+1}` pays for the history volume** if `ℓ_n` is large ([WL], the proof of
`prop:large-field-weight`), for `R_{n+1} ≤ L ℓ_n^r`. -/
theorem CubeSystem.paysHistoryVolume_of_R_le (hB : 0 ≤ B) (h₁ : ∀ n < C.k, 1 ≤ ℓ n)
    (hR : ∀ n < C.k, (C.R (n + 1) : ℝ) ≤ C.L * ℓ n ^ r)
    (hℓ : ∀ n < C.k, B * (C.L ^ 4 * (C.M * C.L) ^ 4) ≤ ℓ n) :
    C.PaysHistoryVolume (fun n ↦ ℓ n ^ (4 * r + 1)) B := by
  intro n hn
  have h₀ : 0 < ℓ n := one_pos.trans_le (h₁ n hn)
  calc B * (C.L ^ 4 * (C.M * C.R (n + 1)) ^ 4)
      ≤ B * (C.L ^ 4 * (C.M * (C.L * ℓ n ^ r)) ^ 4) := by
        gcongr
        exact hR n hn
    _ = B * (C.L ^ 4 * (C.M * C.L) ^ 4) * (ℓ n ^ r) ^ 4 := by ring
    _ ≤ ℓ n * (ℓ n ^ r) ^ 4 := by
        gcongr
        exact hℓ n hn
    _ = ℓ n ^ (4 * r + 1) := mul_rpow_pow_four h₀ r

/-- **The gain `ℓ_n^{4r+1}` pays for the choices of the regions and of the marks** if `ℓ_n` is large
(Core, the proof of `prop:summed-factors`), for `R_{n+1} ≤ L ℓ_n^r` and at most `2^K` choices of the
marks per cube. -/
theorem TermGenealogy.paysChoices_of_R_le (𝒯 : TermGenealogy C) (hr : 0 ≤ r)
    (h₁ : ∀ n < C.k, 1 ≤ ℓ n) (hR : ∀ n < C.k, (C.R (n + 1) : ℝ) ≤ C.L * ℓ n ^ r) {K : ℕ}
    (hK : ∀ n, 𝒯.stepChoices n ≤ 2 ^ K)
    (hℓ : ∀ n < C.k, ((C.L * C.L) ^ 4 + K : ℝ) ≤ ℓ n) :
    𝒯.PaysChoices fun n ↦ ℓ n ^ (4 * r + 1) := by
  intro n hn
  have h₀ : 0 < ℓ n := one_pos.trans_le (h₁ n hn)
  have hle : ((C.L * C.R (n + 1)) ^ 4 + K : ℝ) ≤ ℓ n ^ (4 * r + 1) :=
    calc ((C.L * C.R (n + 1)) ^ 4 + K : ℝ)
        ≤ (C.L * (C.L * ℓ n ^ r)) ^ 4 + K * (ℓ n ^ r) ^ 4 := by
          gcongr
          · exact hR n hn
          · exact le_mul_of_one_le_right K.cast_nonneg
              (one_le_pow₀ (Real.one_le_rpow (h₁ n hn) hr))
      _ = ((C.L * C.L) ^ 4 + K) * (ℓ n ^ r) ^ 4 := by ring
      _ ≤ ℓ n * (ℓ n ^ r) ^ 4 := by
          gcongr
          exact hℓ n hn
      _ = ℓ n ^ (4 * r + 1) := mul_rpow_pow_four h₀ r
  have hpow : ((2 ^ (C.L * C.R (n + 1)) ^ 4 * 𝒯.stepChoices n : ℕ) : ℝ) ≤
      Real.exp (ℓ n ^ (4 * r + 1)) := by
    calc ((2 ^ (C.L * C.R (n + 1)) ^ 4 * 𝒯.stepChoices n : ℕ) : ℝ)
        ≤ ((2 ^ ((C.L * C.R (n + 1)) ^ 4 + K) : ℕ) : ℝ) := by
          rw [pow_add]
          exact Nat.cast_le.2 (Nat.mul_le_mul_left _ (hK n))
      _ ≤ Real.exp 1 ^ ((C.L * C.R (n + 1)) ^ 4 + K) := by
          push_cast
          gcongr
          linarith only [Real.add_one_le_exp 1]
      _ ≤ Real.exp (ℓ n ^ (4 * r + 1)) := by
          rw [← Real.exp_nat_mul, mul_one]
          gcongr
          exact_mod_cast hle
  rw [decay, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Real.exp_neg]
  exact ENNReal.ofReal_le_one.2 (mul_inv_le_one_of_le₀ hpow (Real.exp_pos _).le)

end Pays

/-! ### The terms of a step and of an operation -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

omit [NeZero N] in
/-- The components on which the operation may act are small and old. -/
theorem IndexedDensity.oldComponents_subset {n : ℕ} {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn)
    (P : ROperationParams) (i : ϱ.density.Index) :
    ϱ.oldComponents P i ⊆ (ϱ.density.term i).label.smallOldComponents P.toOperationParams := by
  classical
  exact filter_subset _ _

namespace StepFrame

variable {Φ : StepFrame C G} {n : ℕ}

/-- **The label of the new term of a step** (Core `lem:step-term`). -/
theorem IsStepTermOf.exists_label_eq {hk : n < C.k} {K : StepConsts G} {D : DensityCouplings N C}
    {a : ℝ} {t : FormedTerm C G n} {p : t.1.label.StepTermIndex hk} {u : FormedTerm C G (n + 1)}
    (h : Φ.IsStepTermOf hk K D a t p u) : ∃ hLR, u.1.label = t.1.label.step p.choice hLR := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d.T.hLR, rfl⟩

/-- **The label of the new term of an operation** (Core `thm:r-operation`(i)). -/
theorem IsOperationTermOf.exists_label_eq {hL : 28 ≤ C.L} {K : StepConsts G}
    {op : ℕ → ROperationParams} {s : LumpedNumbers} {D₀ : DensityCouplings N C}
    {t : FormedTerm C G n} {r : Finset (C.pi n t.1.label.ord_le).Idx → SignedPerm (Fin 4)}
    {ρ : t.1.label.RChoice} {u : FormedTerm C G n} (h : Φ.IsOperationTermOf hL K op s D₀ t r ρ u) :
    ∃ hLR, u.1.label = t.1.label.rLabel ρ hLR := by
  obtain ⟨D, w, F, hF, 𝒜, S, hS, -, -, -, rfl⟩ := h
  exact ⟨C.lt_L_mul_R_of_le_L hL n, rfl⟩

namespace IsStepOf

variable {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le}
  {ϱ' : IndexedDensity C G (n + 1) hk} (h : Φ.IsStepOf hk K a ϱ ϱ')

/-- The old term and the marks of the step from which a new term is formed. -/
def origin (i' : ϱ'.density.Index) : Σ i, (ϱ.density.term i).label.StepTermIndex hk :=
  h.exists_index.choose i'

theorem exists_label_eq (i' : ϱ'.density.Index) :
    ∃ hLR, (ϱ'.density.term i').label =
      (ϱ.density.term (h.origin i').1).label.step (h.origin i').2.choice hLR :=
  (h.exists_index.choose_spec.1 i').exists_label_eq

/-- **A new term is determined by the old term and the marks** (Core `lem:step-gluing`). -/
theorem injective_origin : Function.Injective h.origin := fun i' j' hij ↦
  ϱ'.injective_index <| by
    rw [h.exists_index.choose_spec.2.1 i', h.exists_index.choose_spec.2.1 j']
    exact congrArg (fun p : Σ i, (ϱ.density.term i).label.StepTermIndex hk ↦
      ϱ.indexing.stepIndex Density.StepMarks.historyMark p.1 p.2) hij

/-- **Every pair of an old term and marks of a step has a new term** (Core `lem:step-gluing`: the
terms after the step are indexed by the index of the old term and the marks of the step). -/
theorem surjective_origin : Function.Surjective h.origin :=
  h.exists_index.choose_spec.2.2.1

/-- **The index with the marks of a pair is the index of a new term** (Core `lem:step-gluing`), the
form of `IsOperationOf.exists_term`. -/
theorem exists_term (p : Σ i, (ϱ.density.term i).label.StepTermIndex hk) :
    ∃ i', h.origin i' = p ∧
      ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark p.1 p.2 := by
  obtain ⟨i', rfl⟩ := h.surjective_origin p
  exact ⟨i', rfl, h.exists_index.choose_spec.2.1 i'⟩

/-- **The number of the new terms with a given old term and a given region of large fields** (Core,
the proof of `prop:summed-factors`, "A step"). -/
theorem encard_le (i : ϱ.density.Index) (S : Finset (Site C.size)) :
    {i' | (h.origin i').1 = i ∧ (ϱ'.density.term i').label.Z (n + 1) = S}.encard ≤
      ((2 * 2 ^ C.sPerR) ^ C.rCubeCount (n + 1) S : ℕ) := by
  classical
  rcases Set.eq_empty_or_nonempty
    {i' | (h.origin i').1 = i ∧ (ϱ'.density.term i').label.Z (n + 1) = S} with h₀ | ⟨j', -, hj'⟩
  · simp [h₀]
  have hZ (i' : ϱ'.density.Index) : (ϱ'.density.term i').label.Z (n + 1) =
      (C.r (n + 1) hk).unionSites (h.origin i').2.newΛᶜ := by
    obtain ⟨hLR, hl⟩ := h.exists_label_eq i'
    rw [hl, Label.step_Z_succ, Label.StepTermIndex.newΛ_choice]
  obtain ⟨Λ, hS⟩ : ∃ Λ, S = (C.r (n + 1) hk).unionSites Λᶜ := ⟨_, hj'.symm.trans (hZ j')⟩
  obtain ⟨T, hT, hcard⟩ : ∃ T : Finset ((ϱ.density.term i).label.StepTermIndex hk),
      (∀ p : (ϱ.density.term i).label.StepTermIndex hk, p ∈ T ↔ p.newΛ = Λ) ∧
        #T ≤ (2 * 2 ^ C.sPerR) ^ #Λᶜ :=
    ⟨univ.filter fun p : (ϱ.density.term i).label.StepTermIndex hk ↦ p.newΛ = Λ,
      fun p ↦ by simp only [mem_filter, mem_univ, true_and],
      Label.StepTermIndex.card_filter_newΛ_le Λ⟩
  have hmem (p : Σ i, (ϱ.density.term i).label.StepTermIndex hk) (hp : p.1 = i)
      (hΛ : p.2.newΛ = Λ) : p ∈ Sigma.mk i '' (T : Set _) := by
    obtain ⟨i, p⟩ := p
    obtain rfl := hp
    exact ⟨p, (hT p).2 hΛ, rfl⟩
  rw [hS, CubeSystem.rCubeCount_of_le hk, inner_unionSites]
  refine (Set.encard_le_encard_of_injOn (t := Sigma.mk i '' (T : Set _)) (f := h.origin) ?_
    h.injective_origin.injOn).trans ((Set.encard_image_le _ _).trans ?_)
  · rintro i' ⟨hi, hi'⟩
    exact hmem _ hi (compl_injective (unionSites_injective ((hZ i').symm.trans hi')))
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 hcard

end IsStepOf

namespace IsOperationOf

variable {hn : n ≤ C.k} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams}
  {s : LumpedNumbers} {ϱ ϱ' : IndexedDensity C G n hn} (h : Φ.IsOperationOf hL K op s ϱ ϱ')

/-- The fresh term and the choice of the operation from which a new term is formed. -/
def origin (i' : ϱ'.density.Index) :
    Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) ×
      (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams (ϱ.oldComponents (op n) i) :=
  (h.exists_part i').choose

/-- No component of the first class remains in a term. -/
theorem first_origin (i' : ϱ'.density.Index) : (h.origin i').2.2.choice.first = ∅ :=
  (h.exists_part i').choose_spec.1

theorem index_eq (i' : ϱ'.density.Index) : ϱ'.index i' = operationIndex ϱ (op n) (h.origin i') :=
  (h.exists_part i').choose_spec.2.1

theorem exists_label_eq (i' : ϱ'.density.Index) :
    ∃ hLR, (ϱ'.density.term i').label =
      (ϱ.density.term (h.origin i').1).label.rLabel (h.origin i').2.2.choice hLR :=
  (h.exists_part i').choose_spec.2.2.exists_label_eq

/-- An operation does not change the last region of a term. -/
theorem label_Z_last (i' : ϱ'.density.Index) :
    (ϱ'.density.term i').label.Z n = (ϱ.density.term (h.origin i').1).label.Z n := by
  obtain ⟨hLR, hl⟩ := h.exists_label_eq i'
  rw [hl, Label.rLabel_Z_self, Label.RChoice.firstRegion, h.first_origin]
  simp

/-- An operation does not enlarge the regions of a term. -/
theorem label_Z_subset (i' : ϱ'.density.Index) (m : ℕ) :
    (ϱ'.density.term i').label.Z m ⊆ (ϱ.density.term (h.origin i').1).label.Z m := by
  obtain ⟨hLR, hl⟩ := h.exists_label_eq i'
  rw [hl]
  exact Label.rLabel_Z_subset _ _ m

/-- The answer of a component to a choice without a first class: no treatment, or the second class
with its orientation. -/
def answer {P : ROperationParams} {i : ϱ.density.Index}
    (p : (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) ×
      (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i))
    (X : ϱ.oldComponents P i) : Option (SignedPerm (Fin 4)) :=
  open Classical in if X.1 ∈ p.2.choice.treated then some (p.1 X) else none

omit [NeZero N] in
/-- **The index of a part without a first class is determined by the answers** (Core
`lem:operation-gluing`). -/
theorem operationIndex_congr_answer {P : ROperationParams} {i : ϱ.density.Index}
    {p p' : (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) ×
      (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)}
    (hp : p.2.choice.first = ∅) (hp' : p'.2.choice.first = ∅) (hpp' : answer p = answer p') :
    operationIndex ϱ P ⟨i, p⟩ = operationIndex ϱ P ⟨i, p'⟩ := by
  have hS := ϱ.oldComponents_subset P i
  funext q
  simp only [operationIndex, hp, hp', notMem_empty, false_and, exists_false, ite_false, sdiff_empty]
  refine Label.operationIndex_congr hS hS rfl (fun _ _ ↦ Iff.rfl) fun X hX _ ↦ ?_
  have hans := congrFun hpp' ⟨X, hX⟩
  rw [Label.operationAnswers_eq_iff]
  simp only [hp, hp', notMem_empty, true_and, Label.Orientations.extend_of_mem _ hX]
  unfold answer at hans
  by_cases h₁ : X ∈ p.2.choice.treated <;> by_cases h₂ : X ∈ p'.2.choice.treated <;>
    simp_all

/-- **The number of the new terms with a given fresh term** (Core, the proof of
`prop:summed-factors`, "An operation"): at most `1 + 384` at every component on which the operation
may act. -/
theorem encard_le (i : ϱ.density.Index) :
    {i' | (h.origin i').1 = i}.encard ≤ (385 ^ #(ϱ.oldComponents (op n) i) : ℕ) := by
  classical
  have H (i' : ϱ'.density.Index) (hi' : i' ∈ {i' | (h.origin i').1 = i}) :
      ∃ p : (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) ×
        (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams
          (ϱ.oldComponents (op n) i),
        p.2.choice.first = ∅ ∧ ϱ'.index i' = operationIndex ϱ (op n) ⟨i, p⟩ := by
    obtain rfl := hi'
    exact ⟨_, h.first_origin i', h.index_eq i'⟩
  have : Nonempty ((ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) ×
      (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams
        (ϱ.oldComponents (op n) i)) :=
    ⟨(fun _ ↦ 1, .ofSubset (ϱ.oldComponents_subset (op n) i) (empty_subset _) (empty_subset _))⟩
  choose! p hp hindex using H
  calc _ ≤ (Set.univ : Set (ϱ.oldComponents (op n) i → Option (SignedPerm (Fin 4)))).encard :=
        Set.encard_le_encard_of_injOn (f := fun i' ↦ answer (p i')) (fun _ _ ↦ Set.mem_univ _)
          fun i' hi' j' hj' hij ↦ ϱ'.injective_index <| by
            rw [hindex i' hi', hindex j' hj',
              operationIndex_congr_answer (hp i' hi') (hp j' hj') hij]
    _ = _ := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_option,
          card_signedPerm, Fintype.card_coe]

end IsOperationOf

/-! ### The genealogy of a sequence -/

/-- A set of points over a proposition has at most as many points as a set which contains its points
over one proof. -/
theorem _root_.Set.encard_psigma_le {p : Prop} {A : p → Type*} (h : p) {S : Set (Σ' h, A h)}
    {T : Set (A h)} (hST : ∀ a, ⟨h, a⟩ ∈ S → a ∈ T) : S.encard ≤ T.encard :=
  Set.encard_le_encard_of_injOn (f := fun a ↦ a.2) (fun a ha ↦ hST a.2 ha)
    fun _ _ _ _ hab ↦ PSigma.ext rfl (heq_of_eq hab)

namespace Run

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G}
  {hn : n ≤ C.k}

/-- **The genealogy of the terms of a sequence of densities of the construction** (Core
`thm:inductive`): the terms `After j` are those of `ϱ_j`, `j ≤ n`, and `Fresh j` those of
`F_{j+1} T ϱ_j`, `j < n`. -/
def genealogy (𝓡 : Φ.Run op hL s₀ K n hn) : TermGenealogy C where
  After j := Σ' h : j ≤ n, (𝓡.after j h).density.Index
  Fresh j := Σ' h : j < n, (𝓡.fresh j h).density.Index
  label i := ((𝓡.after _ i.1).density.term i.2).label
  freshLabel j := ((𝓡.fresh _ j.1).density.term j.2).label
  stepParent j := ⟨j.1.le, ((𝓡.isStepOf _ j.1).origin j.2).1⟩
  opParent i := ⟨i.1, ((𝓡.isOperationOf _ i.1).origin i.2).1⟩
  old {j} i := (𝓡.fresh _ i.1).oldComponents (op (j + 1)) i.2
  stepChoices _ := 2 * 2 ^ C.sPerR
  opChoices := 385
  old_subset i _ hX := (Label.mem_smallOldComponents.1
    ((𝓡.fresh _ i.1).oldComponents_subset _ i.2 hX)).mem_largeComponents
  subsingleton_zero := ⟨by
    rintro ⟨h, i⟩ ⟨_, i'⟩
    have : Subsingleton (𝓡.after 0 h).density.Index := by
      rw [𝓡.zero]
      exact inferInstanceAs (Subsingleton PUnit)
    rw [Subsingleton.elim i i']⟩
  isUnion_component := by
    rintro j ⟨h, i⟩
    obtain ⟨hLR, hl⟩ := (𝓡.isStepOf j h).exists_label_eq i
    dsimp only
    rw [hl]
    exact fun X hX ↦ Label.isUnion_of_mem_largeComponents_step _ hLR hX
  freshLabel_Z := by
    rintro j ⟨h, i⟩ m hm
    obtain ⟨hLR, hl⟩ := (𝓡.isStepOf j h).exists_label_eq i
    dsimp only
    rw [hl, Label.step_Z_of_ne _ _ (by omega)]
  label_Z_last i := (𝓡.isOperationOf _ i.1).label_Z_last i.2
  label_Z_subset i m := (𝓡.isOperationOf _ i.1).label_Z_subset i.2 m
  encard_step_le := by
    rintro j ⟨h, i⟩ S
    by_cases hj : j < n
    · refine (Set.encard_psigma_le hj fun i' hi' ↦ ?_).trans ((𝓡.isStepOf j hj).encard_le i S)
      exact ⟨by simpa using hi'.1, hi'.2⟩
    · have : IsEmpty (Σ' h : j < n, (𝓡.fresh j h).density.Index) := ⟨fun i ↦ hj i.1⟩
      simp [Set.eq_empty_of_isEmpty]
  encard_op_le := by
    rintro j ⟨h, i⟩
    refine (Set.encard_psigma_le h fun i' hi' ↦ ?_).trans ((𝓡.isOperationOf j h).encard_le i)
    simpa using Set.mem_ofPred.1 hi'
  opChoices_pos := by norm_num

variable (𝓡 : Φ.Run op hL s₀ K n hn) {D : ThresholdData} {B : ℝ}

/-- **The payment for the histories of a construction** (Core `prop:summed-factors`,
`eq:summed-factors`; [WL] `eq:history-payment` and the proof of `prop:large-field-weight`, "The sum
over the histories").  For numbers `V(X; t)` of the components of the terms of a construction which
satisfy the inequalities of a step and of an operation (`TermGenealogy.IsPaid`; Core
`eq:summed-step`, `eq:summed-operation`) with the gain `2 ℓ_n^{4r+1}` of a cube, the numbers
`V^ω = V e^{B P}`, with the history volumes `P` of the components
(`TermGenealogy.historyVolume`), satisfy

`∑_t ∏_X V^ω(X; t) ≤ 1`,

the sum over the terms of the order `j` with a given region of large fields.  The coupling is small
depending only on `L`, `M`, `M₂` and `B`. -/
theorem tsum_prod_mul_exp_historyVolume_le_one (hs : Φ.s.IsAdmissible D C) (hB : 0 ≤ B)
    (hγ₁ : 1 ≤ logInv D.γ) (hγB : B * (C.L ^ 4 * (C.M * C.L) ^ 4) ≤ logInv D.γ)
    (hγ : (C.L * C.L) ^ 4 + (1 + C.sPerR) ≤ logInv D.γ)
    {V : ∀ {j} (i : 𝓡.genealogy.After j),
      Finset (C.pi j (𝓡.genealogy.label i).ord_le).Idx → ℝ≥0∞}
    {V' : ∀ {j} (i : 𝓡.genealogy.Fresh j),
      Finset (C.pi (j + 1) (𝓡.genealogy.freshLabel i).ord_le).Idx → ℝ≥0∞}
    (hV : 𝓡.genealogy.IsPaid (fun j ↦ logInv (Φ.s.ĝ j) ^ (4 * D.r + 1)) 2 V V')
    (j : ℕ) (U : Finset (Site C.size)) :
    ∑' i : {i : 𝓡.genealogy.After j // (𝓡.genealogy.label i).Z j = U},
      ∏ X ∈ (𝓡.genealogy.label i.1).largeComponents,
        V i.1 X * ENNReal.ofReal (Real.exp (B * 𝓡.genealogy.historyVolume i.1 X)) ≤ 1 := by
  have hℓ (m : ℕ) (hm : m < C.k) : logInv D.γ ≤ logInv (Φ.s.ĝ m) := hs.logInv_ge hm.le
  have hr : 0 ≤ D.r := by linarith only [D.two_le_r]
  have hR (m : ℕ) (hm : m < C.k) : (C.R (m + 1) : ℝ) ≤ C.L * logInv (Φ.s.ĝ m) ^ D.r := by
    have h₁ : 1 ≤ logInv (Φ.s.ĝ (m + 1)) := hγ₁.trans (hs.logInv_ge hm)
    refine (hs.R_le hm h₁).trans ?_
    gcongr
    exact hs.logInv_le m.le_succ hm
  have hV' : 𝓡.genealogy.IsPaid (fun j ↦ logInv (Φ.s.ĝ j) ^ (4 * D.r + 1)) (1 + 1) V V' := by
    rwa [one_add_one_eq_two]
  have hpaid := (hV'.mul_exp_historyVolume (CubeSystem.paysHistoryVolume_of_R_le hB
    (fun m hm ↦ hγ₁.trans (hℓ m hm)) hR fun m hm ↦ hγB.trans (hℓ m hm))).tsum_prod_le_one
    (TermGenealogy.paysChoices_of_R_le _ hr (fun m hm ↦ hγ₁.trans (hℓ m hm)) hR
      (K := 1 + C.sPerR) (fun m ↦ (pow_add 2 1 _).ge) fun m hm ↦ by
        push_cast
        exact hγ.trans (hℓ m hm)) j U
  simpa only [TermGenealogy.decay, neg_neg] using hpaid

/-! ### The history volumes of the last density -/

/-- The ancestor regions of a term of the last density, including its history through relics
([WL] `lem:matched-decomposition`, Supplement `S-def:matched-terms`(iii)). -/
def descentRegions (i : 𝓡.last.density.Index) : RegionHistory C n :=
  𝓡.genealogy.descentRegions (n := n) ⟨le_rfl, i⟩

/-- **The history volume `P_n(X)` of a component of a term of the last density** ([WL]
`eq:history-quantities`), continuing through the components of the second class
(`TermGenealogy.historyVolume`). -/
def historyVolume (i : 𝓡.last.density.Index) (X : Finset (C.pi n hn).Idx) : ℕ :=
  𝓡.genealogy.historyVolume (n := n) ⟨le_rfl, i⟩ X

/-- The continued volume of [WL] `eq:history-quantities` is the volume of the ancestor regions. -/
theorem historyVolume_eq (i : 𝓡.last.density.Index)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ (𝓡.last.density.term i).label.largeComponents) :
    𝓡.historyVolume i X = (𝓡.descentRegions i).historyVolume ((C.pi n hn).unionSites X) :=
  (𝓡.genealogy.historyVolume_descentRegions (n := n) ⟨le_rfl, i⟩ hX).symm

/-- The volume read from the label is at most the history volume. -/
theorem historyVolume_label_le_historyVolume (i : 𝓡.last.density.Index)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ (𝓡.last.density.term i).label.largeComponents) :
    (𝓡.last.density.term i).label.historyVolume ((C.pi n hn).unionSites X) ≤
      𝓡.historyVolume i X :=
  𝓡.genealogy.historyVolume_label_le_historyVolume (n := n) ⟨le_rfl, i⟩ X hX

/-! ### The numbers of the components -/

variable (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData)

open Classical in
/-- **The number `V_n(X; t)` of a component** of a term of a density (Core `prop:summed-factors`):
its relative factor times the exponential of its credit for its clock, and `0` for a set `X` which
is not a component. The products of these numbers over the components of a term are those of
`StepFrame.HasSummedFactors` (`prod_creditedFactor`, `hasSummedFactors_iff`). -/
def _root_.CoreLean.WilsonLoop.StepFrame.creditedFactor {m : ℕ} {hm : m ≤ C.k}
    (ϱ : IndexedDensity C G m hm) (clk : Clocks ϱ) (i : ϱ.density.Index)
    (X : Finset (C.pi m hm).Idx) : ℝ≥0∞ :=
  if hX : X ∈ (ϱ.density.term i).label.largeComponents then
    Φ.factor op K heM₁ E₁ β' (ϱ.formed i) ⟨X, hX⟩ *
      ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hm X (sInf {b | clk i X b})))
  else 0

section CreditedFactor

variable {m : ℕ} {hm : m ≤ C.k} (ϱ : IndexedDensity C G m hm) (clk : Clocks ϱ)
  (i : ϱ.density.Index)

theorem _root_.CoreLean.WilsonLoop.StepFrame.creditedFactor_of_mem {X : Finset (C.pi m hm).Idx}
    (hX : X ∈ (ϱ.density.term i).label.largeComponents) :
    creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 ϱ clk i X =
      Φ.factor op K heM₁ E₁ β' (ϱ.formed i) ⟨X, hX⟩ *
        ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hm X (sInf {b | clk i X b}))) :=
  dite_eq_left hX

/-- The product of the numbers of the components of a term. -/
theorem _root_.CoreLean.WilsonLoop.StepFrame.prod_creditedFactor :
    ∏ X ∈ (ϱ.density.term i).label.largeComponents,
        creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 ϱ clk i X =
      ∏ X : (ϱ.density.term i).label.largeComponents,
        Φ.factor op K heM₁ E₁ β' (ϱ.formed i) X *
          ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hm X (sInf {b | clk i X b}))) := by
  rw [← prod_coe_sort]
  exact prod_congr rfl fun X _ ↦ creditedFactor_of_mem heM₁ E₁ β' 𝔠 ϱ clk i X.2

/-- **The bound of the Core for the sum over the histories** (`prop:summed-factors`,
`eq:summed-factors`) in terms of the numbers `V_n(X; t)`. -/
theorem _root_.CoreLean.WilsonLoop.StepFrame.hasSummedFactors_iff :
    Φ.HasSummedFactors op K heM₁ E₁ β' 𝔠 ϱ clk ↔ ∀ U : Finset (C.r m hm).Idx,
      ∑' i : {i // (ϱ.density.term i).label.Z m = (C.r m hm).unionSites U},
        ∏ X ∈ (ϱ.density.term i.1).label.largeComponents,
          creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 ϱ clk i.1 X ≤ 1 := by
  simp only [HasSummedFactors, prod_creditedFactor]

end CreditedFactor

/-- **The factors of a construction satisfy the inequalities of a step and of an operation** (Core
`eq:summed-step`, `eq:summed-operation`, proved there with `lem:step-relative-factor` and
`prop:large-field-factors`), with the gain `m ℓ_n^{4r+1}` of every cube of `𝗋_{n+1}` at the step to
the order `n + 1`, for the numbers `V_n(X; t)` formed with the credits `𝔠`.

The proof of the Core gives them under two conditions: the couplings are small, `γ ≤ γ₀(C_𝖲, m)`,
for every `C_𝖲` beyond a threshold; and `200 s_n ≤ ℓ_𝕋` for the side `s_n` of the cubes of `𝗋_n`
and that of the torus, which follows from the hypothesis `516 M R_i L^i ≤ size` of the theorem on
the construction. Then `m` more in `C_𝖲` gives `m` more in the gain, and [WL] uses them with
`C_𝖲 + 2`.  This is a hypothesis on a sequence: it does not follow from
`StepFrame.Run.HasFactors`, which has the conclusion `eq:summed-factors` only, for one `C_𝖲`. -/
def HasPaidFactors (m : ℝ) : Prop :=
  𝓡.genealogy.IsPaid (fun j ↦ logInv (Φ.s.ĝ j) ^ 𝔠.e) m
    (fun i ↦ creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 (𝓡.after _ i.1) (𝓡.clocks _ i.1) i.2)
    (fun {j} i ↦ creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 (𝓡.fresh _ i.1)
      (Φ.IsFreshClock K (Φ.stepFactor (𝓡.fresh j i.1)) (𝓡.clocks j i.1.le) (𝓡.fresh j i.1)) i.2)

variable {heM₁ E₁ β' 𝔠}

/-- **The payment for the histories with the numbers `V^ω`** ([WL] `prop:large-field-weight`,
`eq:history-payment`): `∑_t ∏_X V_n(X; t) e^{B P_n(X)} ≤ 1`, the sum over the terms of the last
density, after its operation, with a given region of large fields, and with the history volumes of
[WL] (`StepFrame.Run.historyVolume`). -/
theorem HasPaidFactors.tsum_prod_le_one (h : 𝓡.HasPaidFactors heM₁ E₁ β' 𝔠 2)
    (he : 𝔠.e = 4 * D.r + 1) (hs : Φ.s.IsAdmissible D C) (hB : 0 ≤ B) (hγ₁ : 1 ≤ logInv D.γ)
    (hγB : B * (C.L ^ 4 * (C.M * C.L) ^ 4) ≤ logInv D.γ)
    (hγ : (C.L * C.L) ^ 4 + (1 + C.sPerR) ≤ logInv D.γ) (U : Finset (Site C.size)) :
    ∑' i : {i : 𝓡.last.density.Index // (𝓡.last.density.term i).label.Z n = U},
      ∏ X ∈ (𝓡.last.density.term i.1).label.largeComponents,
        creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl) i.1 X *
          ENNReal.ofReal (Real.exp (B * 𝓡.historyVolume i.1 X)) ≤ 1 := by
  rw [HasPaidFactors, he] at h
  have hle := 𝓡.tsum_prod_mul_exp_historyVolume_le_one hs hB hγ₁ hγB hγ h n U
  rw [← (Equiv.subtypeEquiv (p := fun i ↦ (𝓡.last.density.term i).label.Z n = U)
    (q := fun i : 𝓡.genealogy.After n ↦ (𝓡.genealogy.label i).Z n = U)
    ⟨fun i ↦ ⟨le_rfl, i⟩, fun i ↦ i.2, fun _ ↦ rfl, fun _ ↦ rfl⟩ fun _ ↦ Iff.rfl).tsum_eq] at hle
  exact hle

/-- **The payment with the volumes read from the labels**, which are at most the history volumes
(`HasPaidFactors.tsum_prod_le_one`). -/
theorem HasPaidFactors.tsum_prod_label_le_one (h : 𝓡.HasPaidFactors heM₁ E₁ β' 𝔠 2)
    (he : 𝔠.e = 4 * D.r + 1) (hs : Φ.s.IsAdmissible D C) (hB : 0 ≤ B) (hγ₁ : 1 ≤ logInv D.γ)
    (hγB : B * (C.L ^ 4 * (C.M * C.L) ^ 4) ≤ logInv D.γ)
    (hγ : (C.L * C.L) ^ 4 + (1 + C.sPerR) ≤ logInv D.γ) (U : Finset (Site C.size)) :
    ∑' i : {i : 𝓡.last.density.Index // (𝓡.last.density.term i).label.Z n = U},
      ∏ X ∈ (𝓡.last.density.term i.1).label.largeComponents,
        creditedFactor (op := op) (K := K) heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl) i.1 X *
          ENNReal.ofReal (Real.exp (B * (𝓡.last.density.term i.1).label.historyVolume
            ((C.pi n hn).unionSites X))) ≤ 1 := by
  refine (tsum_le_tsum fun i ↦ prod_le_prod fun X hX ↦ ?_).trans
    (h.tsum_prod_le_one 𝓡 he hs hB hγ₁ hγB hγ U)
  gcongr
  exact 𝓡.historyVolume_label_le_historyVolume i.1 hX

end Run

end StepFrame

end WilsonLoop

end CoreLean
