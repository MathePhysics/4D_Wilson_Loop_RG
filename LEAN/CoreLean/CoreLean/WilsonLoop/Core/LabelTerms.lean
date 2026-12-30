module

public import CoreLean.WilsonLoop.Core.LumpedTerm

/-!
# The terms of the effective action of a label

Core (`BALABAN_CORE.tex`), `def:lower-cells`, `def:left-behind`, `prop:r-local-terms`(i): the set `𝒯` of the terms of the effective action of a term of a density other than the action and the relic terms. It consists of the cell terms and the
far regular terms of the scales `j < n`, of the regular terms of the scale `n`, of the terms of the second family, of the terms of the coupling, of the `𝐑`-terms, and of the boundary terms. This file has one index set for all of
them, with the set and the value of every term, and splits the exponent over disjoint sets, the bodies of the components which the operation treats.

* `Label.TermIdx`, `TermAction.termIdx`: the indices, and those of the terms of a label.
* `TermAction.termSet`: the set by which a term counts in a body: the set in `π_n`, for a boundary term the reading set.
* `TermAction.termValue`: the value of a term at a configuration.
* `TermAction.partIn_eq_sum`: the terms which count in a set.
* `TermAction.eval_eq_sum_termValue`: the effective action is the action, the sum of the terms, and the number.
* `TermAction.sum_termValue_eq_sum_partIn_add`: the terms which count in disjoint sets, and those which count in none of them.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace Label

variable (ℓ : Label C n)

/-- **The indices of the terms of the effective action** (Core, `def:lower-cells`, `def:left-behind`), in this order: the cell terms `(j, □)`, the regular terms of the first family `(j, z, X)` which belong to no cell term, those of the second family, the terms of the
coupling `(j, z)`, the `𝐑`-terms `(j, X)`, and the boundary terms `(j, X)`. The number `j` stands for the scale `j + 1`. -/
abbrev TermIdx : Type :=
  (Σ j : Fin n, (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) ⊕ (Σ j : Fin n, Σ _ : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) ⊕
    (Σ j : Fin n, Σ _ : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) ⊕ (Σ j : Fin n, (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) ⊕
      (Σ j : Fin n, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) ⊕ (Σ j : Fin n, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx)

/-- The domains of the terms of the first family at a base point which belong to no cell term: the far domains at the scales `j < n`, all domains at the scale `n`. -/
def singleDomains (j : Fin n) (z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) : Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx) :=
  if (j : ℕ) + 1 < n then ℓ.farDomains (ℓ.succ_le_k j) (C.cellCube (j + 1) (ℓ.succ_le_k j) z) z else ℓ.baseDomains (ℓ.succ_le_k j) z

variable {ℓ}

theorem singleDomains_subset (j : Fin n) (z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx) : ℓ.singleDomains j z ⊆ ℓ.baseDomains (ℓ.succ_le_k j) z := by
  unfold singleDomains
  split_ifs
  · exact filter_subset _ _
  · exact subset_rfl

/-- For a domain of a base point the condition of `domainsIn` is that on the set. -/
theorem mem_domainsIn_of_mem_baseDomains {Y : Finset (Site C.size)} {j : Fin n} {z : (C.cells (j + 1) (ℓ.succ_le_k j)).Idx} {X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx} (h : X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z) :
    X ∈ ℓ.domainsIn Y j ↔ C.scaleSet j.2 ℓ.ord_le X ⊆ Y :=
  mem_domainsIn.trans (and_iff_right (mem_filter.1 h).1)

end Label

namespace TermAction

variable {P : Type*} (T : TermAction N C P) (D : DensityCouplings N C) (ℓ : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-- **The terms `𝒯` of the effective action of a label** (Core, `def:left-behind`), without the relic terms. -/
def termIdx : Finset ℓ.TermIdx :=
  (univ.sigma fun j : Fin n => univ.filter fun _ => (j : ℕ) + 1 < n).disjSum
    ((univ.sigma fun j : Fin n => ((C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j))).sigma fun z => ℓ.singleDomains j z).disjSum
      ((univ.sigma fun j : Fin n => ((C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j))).sigma fun z => ℓ.baseDomains (ℓ.succ_le_k j) z).disjSum
        ((univ.sigma fun _ : Fin n => univ).disjSum ((univ.sigma fun j : Fin n => T.rDomains ℓ j).disjSum (univ.sigma fun j : Fin n => ℓ.boundaryDomains j)))))

variable {ℓ} in
/-- **The set of a term by which it counts in a body** (Core, `def:term-pieces`, `def:left-behind`): its set in `π_n`, and the reading set for a boundary term. -/
def termSet : ℓ.TermIdx → Finset (Site C.size)
  | .inl ⟨j, b⟩ => (C.pi n ℓ.ord_le).unionSites (ℓ.cellDomain (ℓ.succ_le_k j) b)
  | .inr (.inl ⟨j, _, X⟩) => C.scaleSet j.2 ℓ.ord_le X
  | .inr (.inr (.inl ⟨j, _, X⟩)) => C.scaleSet j.2 ℓ.ord_le X
  | .inr (.inr (.inr (.inl ⟨j, z⟩))) => C.scaleSet j.2 ℓ.ord_le (ℓ.couplingDomain j z)
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) => C.scaleSet j.2 ℓ.ord_le X
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) => ℓ.readingSet j.2 X ((T.B (j + 1) (ℓ.succ_le_k j)).support X)

variable {ℓ} in
/-- **The value of a term** (Core, `def:lower-cells`, `def:left-behind`) at a configuration `U` with its current, the fluctuation fields `F`, the pending variables `p`, and the boundary fields `h`; a regular term, a cell term, and an `𝐑`-term with its value at `1`
subtracted. -/
def termValue (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) : ℓ.TermIdx → ℂ
  | .inl ⟨j, b⟩ => T.cellTerm D ℓ a hG (ℓ.succ_le_k j) b U
  | .inr (.inl ⟨j, z, X⟩) => D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z
  | .inr (.inr (.inl ⟨j, z, X⟩)) => D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z
  | .inr (.inr (.inr (.inl ⟨j, z⟩))) =>
      -(((if (j : ℕ) + 1 = n then D.β (j + 1) + D.βc (j + 1) else D.βc (j + 1) : ℝ) : ℂ) * weightedAction (T.cutoff (j + 1) * (C.cells (j + 1) (ℓ.succ_le_k j)).hat z) U)
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) => T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) - T.R (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1)
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) => T.B (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)

/-- The base points sorted by their cells. -/
theorem sum_cell_points {j : ℕ} (hj : j ≤ C.k) (s : Finset (C.cells j hj).Idx) (F : (C.pi j hj).Idx → (C.cells j hj).Idx → ℂ) :
    ∑ Q, ∑ z ∈ s with (C.cells j hj).centre z ∈ (C.pi j hj).sites Q, F Q z = ∑ z ∈ s, F (C.cellCube j hj z) z := by
  classical
  set q : (C.cells j hj).Idx → (C.pi j hj).Idx := C.cellCube j hj with hq
  rw [← sum_fiberwise s q]
  refine sum_congr rfl fun Q _ ↦ ?_
  simp only [CubeGrid.mem_sites]
  exact sum_congr rfl fun z hz ↦ by rw [← (mem_filter.1 hz).2]

/-- The regular terms of the first family which count in `Y` and belong to no cell term. -/
theorem farPartIn_add_lastPartIn (Y : Finset (Site C.size)) (U : Config N C.size) :
    farPartIn D ℓ a hG Y U + lastPartIn D ℓ a hG Y U =
      ∑ j : Fin n, ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)), ∑ X ∈ ℓ.singleDomains j z with C.scaleSet j.2 ℓ.ord_le X ⊆ Y,
        (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z) := by
  classical
  unfold farPartIn lastPartIn
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_cell_points (ℓ.succ_le_k j) _ fun Q z ↦ ∑ X ∈ ℓ.farDomains (ℓ.succ_le_k j) Q z with X ∈ (if (j : ℕ) + 1 < n then ℓ.domainsIn Y j else ∅),
    (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z)]
  by_cases hj : (j : ℕ) + 1 < n
  · rw [ite_eq_right hj.ne, add_zero]
    refine sum_congr rfl fun z _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    rw [ite_eq_left hj, singleDomains, ite_eq_left hj]
    exact filter_congr fun X hX ↦ mem_domainsIn_of_mem_baseDomains (filter_subset _ _ hX)
  · rw [ite_eq_left (show (j : ℕ) + 1 = n by omega)]
    simp only [ite_eq_right hj, notMem_empty, filter_false, sum_empty, sum_const_zero, zero_add]
    refine sum_congr rfl fun z _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    rw [singleDomains, ite_eq_right hj]
    exact filter_congr fun X hX ↦ mem_domainsIn_of_mem_baseDomains hX

/-- **The terms which count in a set** (Core, `def:left-behind`(K1)–(K3)): the regular terms, the terms of the coupling, the `𝐑`-terms, and the boundary terms which count in `Y` are the terms whose sets lie in `Y`. -/
theorem partIn_eq_sum (Y : Finset (Site C.size)) (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.regularPartIn D ℓ a hG Y U + T.rPartIn ℓ a hG Y U + T.boundaryPartIn ℓ a hG Y U F p h = ∑ ι ∈ T.termIdx ℓ with T.termSet ι ⊆ Y, T.termValue D a hG U F p h ι := by
  classical
  rw [sum_filter, termIdx, sum_disjSum, sum_disjSum, sum_disjSum, sum_disjSum, sum_disjSum]
  simp only [sum_sigma]
  have h1 : T.cellPartIn D ℓ a hG Y U = ∑ j : Fin n, ∑ b with (j : ℕ) + 1 < n, if T.termSet (ℓ := ℓ) (.inl ⟨j, b⟩) ⊆ Y then T.termValue (ℓ := ℓ) D a hG U F p h (.inl ⟨j, b⟩) else 0 :=
    sum_congr rfl fun j _ ↦ by
      rw [← sum_filter, filter_filter]
      rfl
  have h2 := farPartIn_add_lastPartIn D ℓ a hG Y U
  have h3 : secondPartIn D ℓ a hG Y U = ∑ j : Fin n, ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)), ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z,
      if T.termSet (ℓ := ℓ) (.inr (.inr (.inl ⟨j, z, X⟩))) ⊆ Y then T.termValue (ℓ := ℓ) D a hG U F p h (.inr (.inr (.inl ⟨j, z, X⟩))) else 0 :=
    sum_congr rfl fun j _ ↦ sum_congr rfl fun z _ ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      exact filter_congr fun X hX ↦ mem_domainsIn_of_mem_baseDomains hX
  have h4 : -T.couplingPartIn D ℓ Y U = ∑ j : Fin n, ∑ z, if T.termSet (ℓ := ℓ) (.inr (.inr (.inr (.inl ⟨j, z⟩)))) ⊆ Y then T.termValue (ℓ := ℓ) D a hG U F p h (.inr (.inr (.inr (.inl ⟨j, z⟩)))) else 0 := by
    rw [couplingPartIn, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_filter, ← sum_neg_distrib]
    refine sum_congr ?_ fun _ _ ↦ rfl
    exact filter_congr fun z _ ↦ mem_domainsIn.trans (and_iff_right (couplingDomain_mem_domains j z))
  have h5 : T.rPartIn ℓ a hG Y U = ∑ j : Fin n, ∑ X ∈ T.rDomains ℓ j, if T.termSet (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inl ⟨j, X⟩))))) ⊆ Y then T.termValue (ℓ := ℓ) D a hG U F p h (.inr (.inr (.inr (.inr (.inl ⟨j, X⟩))))) else 0 :=
    sum_congr rfl fun j _ ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      exact filter_congr fun X hX ↦ mem_domainsIn.trans (and_iff_right (mem_filter.1 hX).1)
  have h6 : T.boundaryPartIn ℓ a hG Y U F p h = ∑ j : Fin n, ∑ X ∈ ℓ.boundaryDomains j, if T.termSet (ℓ := ℓ) (.inr (.inr (.inr (.inr (.inr ⟨j, X⟩))))) ⊆ Y then T.termValue (ℓ := ℓ) D a hG U F p h (.inr (.inr (.inr (.inr (.inr ⟨j, X⟩))))) else 0 :=
    sum_congr rfl fun j _ ↦ by rw [← sum_filter]; rfl
  simp only [sum_filter] at h2
  have e : T.regularPartIn D ℓ a hG Y U = T.cellPartIn D ℓ a hG Y U + (farPartIn D ℓ a hG Y U + lastPartIn D ℓ a hG Y U) + secondPartIn D ℓ a hG Y U + -T.couplingPartIn D ℓ Y U := by
    rw [regularPartIn]; ring
  rw [e, h1, h2, h3, h4, h5, h6]
  simp only [add_assoc]
  rfl

/-- All the terms count in the torus. -/
theorem regularPart_eq_regularPartIn_univ (U : Config N C.size) : T.regularPart D ℓ a hG U = T.regularPartIn D ℓ a hG univ U := by
  classical
  have e : T.regularPartIn D ℓ a hG univ U = T.cellPartIn D ℓ a hG univ U + (farPartIn D ℓ a hG univ U + lastPartIn D ℓ a hG univ U) + secondPartIn D ℓ a hG univ U - T.couplingPartIn D ℓ univ U := by
    rw [regularPartIn]; ring
  rw [e, farPartIn_add_lastPartIn, regularPart, cellPartIn, secondPartIn, couplingPartIn, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hbase : ∀ z, (ℓ.baseDomains (ℓ.succ_le_k j) z).filter (· ∈ ℓ.domainsIn univ j) = ℓ.baseDomains (ℓ.succ_le_k j) z := fun z ↦
    filter_true_of_mem fun X hX ↦ (mem_domainsIn_of_mem_baseDomains hX).2 (subset_univ _)
  have hcoup : (univ.filter fun z ↦ ℓ.couplingDomain j z ∈ ℓ.domainsIn univ j) = univ :=
    filter_true_of_mem fun z _ ↦ mem_domainsIn.2 ⟨couplingDomain_mem_domains j z, subset_univ _⟩
  have hsum : ∀ z, ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z, (D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.Ec (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z) =
      (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z - (D.Ec (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z := fun z ↦ sum_sub_distrib _ _
  simp only [hbase, hcoup, hsum, subset_univ, filter_true]
  by_cases hj : (j : ℕ) + 1 < n
  · have hcells : ℓ.cellsIn univ j = univ := filter_true_of_mem fun b _ ↦ ⟨hj, subset_univ _⟩
    have h := T.regularSummand_eq_sum_cellTerm D ℓ a hG (ℓ.succ_le_k j) U
    rw [sum_cell_points (ℓ.succ_le_k j) _ fun Q z ↦ ∑ X ∈ ℓ.farDomains (ℓ.succ_le_k j) Q z, (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z)] at h
    simp only [hcells, singleDomains, ite_eq_left hj, ite_eq_right hj.ne]
    exact h
  · have hcells : ℓ.cellsIn univ j = ∅ := filter_false_of_mem fun b _ h ↦ hj h.1
    have hsum' : ∀ z, ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z, (D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ U) z - D.E (j + 1) (ℓ.succ_le_k j) X (PairOn.ofCurrent a hG _ 1) z) =
        (D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) U z - (D.E (j + 1) (ℓ.succ_le_k j)).sumIn a hG (ℓ.Λ (j + 1)) 1 z := fun z ↦ sum_sub_distrib _ _
    simp only [hcells, singleDomains, ite_eq_right hj, ite_eq_left (show (j : ℕ) + 1 = n by omega), hsum', sum_empty, zero_add]
    have hnum : 2 ≤ (C.cells (j + 1) (ℓ.succ_le_k j)).num := C.two_le_cellNum (j + 1)
    rw [sum_add_distrib, CubeGrid.weightedAction_eq_sum_hat hnum (T.cutoff (j + 1)) U, mul_sum]

/-- **The effective action is the action, the sum of the terms, and the number** (Core, the text after `def:lower-cells`). -/
theorem eval_eq_sum_termValue (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.eval D ℓ a hG U F p h = -weightedAction (invCouplingSq D.coupling T.cutoff n) U + ∑ ι ∈ T.termIdx ℓ, T.termValue D a hG U F p h ι - T.const := by
  classical
  have h1 := T.partIn_eq_sum D ℓ a hG univ U F p h
  rw [filter_true_of_mem fun _ _ ↦ subset_univ _, ← regularPart_eq_regularPartIn_univ] at h1
  have h2 : T.rPartIn ℓ a hG univ U = T.rPart ℓ a hG U :=
    sum_congr rfl fun j _ ↦ sum_congr (filter_true_of_mem fun X hX ↦ mem_domainsIn.2 ⟨(mem_filter.1 hX).1, subset_univ _⟩) fun _ _ ↦ rfl
  have h3 : T.boundaryPartIn ℓ a hG univ U F p h = T.boundaryPart ℓ a hG U F p h :=
    sum_congr rfl fun j _ ↦ sum_congr (filter_true_of_mem fun X _ ↦ subset_univ _) fun _ _ ↦ rfl
  rw [eval, ← h1, h2, h3]
  ring

/-- The set of a term is not empty. -/
theorem termSet_nonempty {ι : ℓ.TermIdx} (hι : ι ∈ T.termIdx ℓ) : (T.termSet ι).Nonempty := by
  classical
  have hs : ∀ (j : Fin n) (X : Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx), X ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num → (C.scaleSet j.2 ℓ.ord_le X).Nonempty := fun j X hX ↦
    (unionSites_nonempty.2 (Cubes.mem_domains.1 hX).nonempty).mono (CubeSystem.unionSites_subset_scaleSet j.2 ℓ.ord_le X)
  match ι with
  | .inl ⟨j, b⟩ => exact unionSites_nonempty.2 isConn_cellDomain.nonempty
  | .inr (.inl ⟨j, z, X⟩) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hι
    exact hs j X (filter_subset _ _ (singleDomains_subset j z hι.2.2))
  | .inr (.inr (.inl ⟨j, z, X⟩)) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hι
    exact hs j X (filter_subset _ _ hι.2.2)
  | .inr (.inr (.inr (.inl ⟨j, z⟩))) => exact hs j _ (couplingDomain_mem_domains j z)
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hι
    exact hs j X (mem_filter.1 hι.2).1
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) =>
    simp only [termIdx, inr_mem_disjSum, mem_sigma] at hι
    exact (hs j X (mem_filter.1 hι.2).1).mono subset_union_left

/-- **The terms over disjoint sets** (Core, `def:left-behind`, `prop:r-local-terms`(i)): the sum of the terms is the sum over the sets `Y X`, `X ∈ 𝒳`, of the terms which count there, and the sum of the terms which count in none of these sets. -/
theorem sum_termValue_eq_sum_partIn_add {κ : Type*} (𝒳 : Finset κ) (Y : κ → Finset (Site C.size)) (hY : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, X ≠ X' → Disjoint (Y X) (Y X')) (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    ∑ ι ∈ T.termIdx ℓ, T.termValue D a hG U F p h ι =
      ∑ X ∈ 𝒳, (T.regularPartIn D ℓ a hG (Y X) U + T.rPartIn ℓ a hG (Y X) U + T.boundaryPartIn ℓ a hG (Y X) U F p h) + ∑ ι ∈ T.termIdx ℓ with ∀ X ∈ 𝒳, ¬T.termSet ι ⊆ Y X, T.termValue D a hG U F p h ι := by
  classical
  have h1 : ∑ X ∈ 𝒳, (T.regularPartIn D ℓ a hG (Y X) U + T.rPartIn ℓ a hG (Y X) U + T.boundaryPartIn ℓ a hG (Y X) U F p h) = ∑ ι ∈ T.termIdx ℓ with ¬∀ X ∈ 𝒳, ¬T.termSet ι ⊆ Y X, T.termValue D a hG U F p h ι := by
    simp only [partIn_eq_sum]
    rw [← sum_biUnion]
    · refine sum_congr (ext fun ι ↦ ?_) fun _ _ ↦ rfl
      simp only [mem_biUnion, mem_filter, not_forall, not_not, exists_prop]
      exact ⟨fun ⟨X, hX, hι, hs⟩ ↦ ⟨hι, X, hX, hs⟩, fun ⟨hι, X, hX, hs⟩ ↦ ⟨X, hX, hι, hs⟩⟩
    · intro X hX X' hX' hne
      refine disjoint_left.2 fun ι hι hι' ↦ ?_
      obtain ⟨x, hx⟩ := T.termSet_nonempty ℓ (mem_filter.1 hι).1
      exact disjoint_left.1 (hY X hX X' hX' hne) ((mem_filter.1 hι).2 hx) ((mem_filter.1 hι').2 hx)
  rw [h1, add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

end TermAction

end CoreLean.WilsonLoop

end
