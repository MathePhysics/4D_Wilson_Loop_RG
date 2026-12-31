module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The payment of the histories of the terms — Core `prop:summed-factors`, [WL] `eq:history-payment`

The terms of the densities `ϱ_0, ϱ_1, …` of a construction are formed from each other: a term of the
fresh density of the order `n + 1` from a term of `ϱ_n` by a choice of the regions of the step, and
a term of `ϱ_{n+1}` from a fresh one by a choice of the operation.  The Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`, `prop:summed-factors`) and [WL] (`Continuum Limit
Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:history-payment`) attach a number `V_n(Z; t)` to
every component `Z` of the region of large fields of a term `t` and show

`∑_{t : Z_n(t) = U} ∏_Z V_n(Z; t) ≤ 1` for every region `U`.

The proof uses of the terms only their labels and which term is formed from which, and of the
numbers only an inequality for one step (`eq:summed-step`) and one for one operation
(`eq:summed-operation`). This file proves it in this generality.

## Main definitions

* `TermGenealogy`: the terms of a sequence of densities, with their labels, and the maps which send
  a term to the one from which it is formed.
* `TermGenealogy.Descends`: a component of a fresh term is formed from a component of an earlier
  term by steps which merge nothing and which no operation has touched, with the cost of these
  steps.
* `TermGenealogy.IsPaid`: the inequalities of the numbers `V` at the steps and the operations.
* `TermGenealogy.historyVolume`: the history volume of a component, by descent through the terms
  from which its term is formed.
* `TermGenealogy.weight`: the numbers for which the inequality of the steps is an equality.

## Main statements

* `TermGenealogy.tsum_prod_weight_le_one`, `TermGenealogy.IsPaid.le_weight`: the two halves.
* `TermGenealogy.IsPaid.tsum_prod_le_one`: Core `eq:summed-factors`, [WL] `eq:history-payment`.
* `TermGenealogy.IsPaid.mul_exp_historyVolume`: the numbers `V e^{C P}`, with the history volume
  `P`, satisfy the same inequalities with one unit less of the gain of every step ([WL], the proof
  of `prop:large-field-weight`, "The sum over the histories").
* `TermGenealogy.historyVolume_label_le_historyVolume`: the volume read from the label of a term,
  `Label.historyVolume`, is at most the history volume.

## Implementation notes

* **The history volume** of [WL] `eq:history-quantities` continues through the components of the
  second class.  The label of a term does not record it: the operation removes a component of the
  second class from the regions of the earlier orders.  So it is defined by descent.
* **The weights.**  The Core compares `V` with the numbers `V̂` of the chain of a component, which
  begins at the last order at which components merged.  We take instead the numbers which satisfy
  the inequality of every step with equality, also where components merge (`weight`).  They are
  defined by recursion, dominate `V`, and their product over the components of a term is a number of
  the term times that of its parent, so that the sum over the terms is immediate.
* **The first class.**  In the Core a term after an operation has no component of the first class:
  these are summed by the exponentiation.  So the region of a term is not changed by the operation
  (`label_Z_last`).  For a density which keeps a term for every choice of a first class the sum is
  not bounded, since the number of the removed components is not.

## References

* Core, `prop:summed-factors`, `eq:summed-factors`, `eq:summed-step`, `eq:summed-operation`,
  `def:treated-components`; [WL] `prop:large-field-weight`, `eq:history-payment`.
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {C : CubeSystem}

/-! ### Components of labels with the same region -/

namespace Label

variable {n : ℕ} {ℓ ℓ' : Label C n}

/-- The components of the region of large fields are read from the region. -/
theorem largeComponents_congr (h : ℓ.Z n = ℓ'.Z n) : ℓ.largeComponents = ℓ'.largeComponents := by
  rw [largeComponents, largeComponents, largeCubes, largeCubes, h]

variable {k : ℕ} {ℓ : Label C n} {ℓ' : Label C k}

/-- **A component of a region lies in exactly one component of a larger region of a later order**
(Core `lem:step-components`). -/
theorem existsUnique_mem_componentsIn (hnk : n ≤ k) (h : ℓ.Z n ⊆ ℓ'.Z k)
    {Z : Finset (C.pi n ℓ.ord_le).Idx} (hZ : Z ∈ ℓ.largeComponents) :
    ∃! X, X ∈ ℓ'.largeComponents ∧
      Z ∈ ℓ.componentsIn ℓ.largeComponents ((C.pi k ℓ'.ord_le).unionSites X) := by
  simp only [mem_componentsIn, hZ, true_and]
  exact existsUnique_mem_largeComponents_of_isTouchConn (C.pi_side_dvd_pi_of_le hnk ℓ'.ord_le)
    (isTouchConn_of_mem_largeComponents hZ)
    ((unionSites_subset_Z_of_mem_largeComponents hZ).trans h)

/-- **A product over the components of a region is the product over the components of a larger
region of a later order** of the products over the components in them. -/
theorem prod_prod_componentsIn (hnk : n ≤ k) (h : ℓ.Z n ⊆ ℓ'.Z k)
    (f : Finset (C.pi n ℓ.ord_le).Idx → ℝ≥0∞) :
    ∏ X ∈ ℓ'.largeComponents,
        ∏ Z ∈ ℓ.componentsIn ℓ.largeComponents ((C.pi k ℓ'.ord_le).unionSites X), f Z =
      ∏ Z ∈ ℓ.largeComponents, f Z := by
  classical
  rw [← prod_biUnion]
  · refine prod_congr (Finset.ext fun Z ↦ ⟨fun hZ ↦ ?_, fun hZ ↦ ?_⟩) fun _ _ ↦ rfl
    · obtain ⟨X, -, hZ⟩ := mem_biUnion.1 hZ
      exact (mem_componentsIn.1 hZ).1
    · obtain ⟨X, hX, -⟩ := existsUnique_mem_componentsIn hnk h hZ
      exact mem_biUnion.2 ⟨X, hX⟩
  · refine fun X hX Y hY hXY ↦ disjoint_left.2 fun Z hZX hZY ↦ hXY ?_
    exact (existsUnique_mem_componentsIn hnk h (mem_componentsIn.1 hZX).1).unique ⟨hX, hZX⟩
      ⟨hY, hZY⟩

end Label

/-! ### The number of the cubes of a union -/

namespace CubeSystem

/-- **`#_n` is additive over disjoint unions of cubes of `𝗋_n`.** -/
theorem rCubeCount_biUnion {ι : Type*} {n : ℕ} (hn : n ≤ C.k) {s : Finset ι}
    {f : ι → Finset (Site C.size)} (hf : (s : Set ι).PairwiseDisjoint f)
    (hU : ∀ i ∈ s, (C.r n hn).IsUnion (f i)) :
    C.rCubeCount n (s.biUnion f) = ∑ i ∈ s, C.rCubeCount n (f i) := by
  have hpos : 0 < (C.M * C.R n) ^ 4 := by
    have := (C.r n hn).side_pos
    rw [r_side] at this
    exact pow_pos (Nat.pos_of_mul_pos_right this) 4
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [rCubeCount_mul_eq_pointCount hn (IsUnion.biUnion hU), Scales.pointCount_biUnion n hf, sum_mul]
  exact sum_congr rfl fun i hi ↦ (rCubeCount_mul_eq_pointCount hn (hU i hi)).symm

end CubeSystem

/-! ### Sums over the terms which are formed from a term -/

/-- **A sum of a function of the image under a map**, with at most `m b` points over `b`. -/
theorem _root_.ENNReal.tsum_comp_le_tsum_mul {α β : Type*} (φ : α → β) (w : β → ℝ≥0∞) (m : β → ℕ)
    (h : ∀ b, (φ ⁻¹' {b}).encard ≤ m b) : ∑' a, w (φ a) ≤ ∑' b, m b * w b := by
  rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq fun a ↦ w (φ a), tsum_sigma']
  refine tsum_le_tsum fun b ↦ ?_
  calc ∑' a : {a // φ a = b}, w (φ a.1) = ∑' _ : {a // φ a = b}, w b :=
        tsum_congr fun a ↦ by rw [a.2]
    _ = ENat.card {a // φ a = b} * w b := ENNReal.tsum_const _
    _ ≤ m b * w b := by
        gcongr
        exact_mod_cast h b

/-- The points of a subtype over a point of the base are at most the points over it. -/
theorem _root_.Set.encard_preimage_subtype_le {α β γ : Type*} {p : α → Prop} {φ : {a // p a} → β}
    {f : β → γ} {ψ : α → γ} (h : ∀ a, f (φ a) = ψ a.1) (b : β) :
    (φ ⁻¹' {b}).encard ≤ {a | ψ a = f b ∧ p a}.encard :=
  Set.encard_le_encard_of_injOn (f := Subtype.val)
    (fun a ha ↦ ⟨by rw [← h, Set.mem_singleton_iff.1 ha], a.2⟩) Subtype.val_injective.injOn

/-! ### The genealogy of the terms of a construction -/

/-- **The terms of the densities of a construction, with the terms from which they are formed**
(Core `thm:step-density`, `thm:r-operation`, `lem:step-gluing`, `lem:operation-gluing`), as far as
the sum over the histories needs them: the terms `After n` of `ϱ_n`, the terms `Fresh n` of the
fresh density of the order `n + 1`, their labels, and the maps to the terms from which they are
formed. A type of terms is empty beyond the last order. -/
structure TermGenealogy (C : CubeSystem) where
  /-- The terms of the density of the order `n`, after its operation. -/
  After : ℕ → Type*
  /-- The terms of the fresh density of the order `n + 1`. -/
  Fresh : ℕ → Type*
  /-- The label of a term. -/
  label : ∀ {n}, After n → Label C n
  /-- The label of a fresh term. -/
  freshLabel : ∀ {n}, Fresh n → Label C (n + 1)
  /-- The term from which a fresh term is formed by the step. -/
  stepParent : ∀ {n}, Fresh n → After n
  /-- The fresh term from which a term is formed by the operation. -/
  opParent : ∀ {n}, After (n + 1) → Fresh n
  /-- The components of a fresh term on which the operation may act. -/
  old : ∀ {n} (j : Fresh n), Finset (Finset (C.pi (n + 1) (freshLabel j).ord_le).Idx)
  /-- A bound of the number of the choices of the marks of the step, per cube of `𝗋_{n+1}`. -/
  stepChoices : ℕ → ℕ
  /-- A bound of the number of the choices of the operation at one component. -/
  opChoices : ℕ
  /-- They are components of the region of large fields. -/
  old_subset : ∀ {n} (j : Fresh n), old j ⊆ (freshLabel j).largeComponents
  /-- The density of the order `0` has one term. -/
  subsingleton_zero : Subsingleton (After 0)
  /-- A component of a fresh term is a union of cubes of `𝗋_{n+1}`. -/
  isUnion_component : ∀ {n} (j : Fresh n), ∀ X ∈ (freshLabel j).largeComponents,
    (C.r (n + 1) (freshLabel j).ord_le).IsUnion ((C.pi (n + 1) (freshLabel j).ord_le).unionSites X)
  /-- A step does not change the regions of the earlier orders. -/
  freshLabel_Z : ∀ {n} (j : Fresh n), ∀ m ≤ n, (freshLabel j).Z m = (label (stepParent j)).Z m
  /-- An operation does not change the last region. -/
  label_Z_last : ∀ {n} (i : After (n + 1)),
    (label i).Z (n + 1) = (freshLabel (opParent i)).Z (n + 1)
  /-- An operation does not enlarge the regions. -/
  label_Z_subset : ∀ {n} (i : After (n + 1)) (m : ℕ),
    (label i).Z m ⊆ (freshLabel (opParent i)).Z m
  /-- The number of the choices of the marks of a step with a given new region. -/
  encard_step_le : ∀ {n} (i : After n) (S : Finset (Site C.size)),
    {j : Fresh n | stepParent j = i ∧ (freshLabel j).Z (n + 1) = S}.encard ≤
      (stepChoices n ^ C.rCubeCount (n + 1) S : ℕ)
  /-- The number of the choices of an operation. -/
  encard_op_le : ∀ {n} (j : Fresh n),
    {i : After (n + 1) | opParent i = j}.encard ≤ (opChoices ^ #(old j) : ℕ)
  /-- There is a choice. -/
  opChoices_pos : 0 < opChoices

namespace TermGenealogy

variable (𝒯 : TermGenealogy C) {n : ℕ}

/-- The number `Q_X` of the cubes of `𝗋_{n+1}` in a component `X` of a fresh term. -/
def cubeCount (j : 𝒯.Fresh n) (X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx) : ℕ :=
  C.rCubeCount (n + 1) ((C.pi (n + 1) (𝒯.freshLabel j).ord_le).unionSites X)

/-- The components of the region of the parent of a fresh term which lie in a component `X`. -/
def oldIn (j : 𝒯.Fresh n) (X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx) :
    Finset (Finset (C.pi n (𝒯.label (𝒯.stepParent j)).ord_le).Idx) :=
  (𝒯.label (𝒯.stepParent j)).componentsIn (𝒯.label (𝒯.stepParent j)).largeComponents
    ((C.pi (n + 1) (𝒯.freshLabel j).ord_le).unionSites X)

/-- The components of a term are those of the fresh term from which it is formed. -/
theorem largeComponents_label (i : 𝒯.After (n + 1)) :
    (𝒯.label i).largeComponents = (𝒯.freshLabel (𝒯.opParent i)).largeComponents :=
  Label.largeComponents_congr (𝒯.label_Z_last i)

/-- The region of the parent lies in the region of a fresh term. -/
theorem label_Z_subset_freshLabel (j : 𝒯.Fresh n) :
    (𝒯.label (𝒯.stepParent j)).Z n ⊆ (𝒯.freshLabel j).Z (n + 1) :=
  (𝒯.freshLabel_Z j n le_rfl).symm.subset.trans ((𝒯.freshLabel j).Z_mono n.le_succ)

/-- **The numbers `Q_X` of the components add up to the number of the cubes of the region.** -/
theorem sum_cubeCount (j : 𝒯.Fresh n) :
    ∑ X ∈ (𝒯.freshLabel j).largeComponents, 𝒯.cubeCount j X =
      C.rCubeCount (n + 1) ((𝒯.freshLabel j).Z (n + 1)) := by
  rw [← (𝒯.freshLabel j).biUnion_largeComponents]
  exact (CubeSystem.rCubeCount_biUnion (𝒯.freshLabel j).ord_le
    (𝒯.freshLabel j).pairwiseDisjoint_unionSites_largeComponents (𝒯.isUnion_component j)).symm

/-! ### The weights -/

/-- The number `e^{-x}` in `[0, ∞]`. -/
def decay (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))

theorem decay_add (x y : ℝ) : decay (x + y) = decay x * decay y := by
  rw [decay, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, decay, decay]

@[simp]
theorem decay_zero : decay 0 = 1 := by simp [decay]

theorem decay_antitone : Antitone decay := fun x y h ↦ by
  unfold decay
  gcongr

theorem decay_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    decay (∑ i ∈ s, x i) = ∏ i ∈ s, decay (x i) := by
  rw [decay, ← sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    fun _ _ ↦ (Real.exp_pos _).le]
  rfl

theorem decay_mul_natCast (x : ℝ) (m : ℕ) : decay (x * m) = decay x ^ m := by
  rw [mul_comm, ← nsmul_eq_mul, ← Fin.sum_const, decay_sum, Fin.prod_const]

/-- The weight of a component of a fresh term, for given numbers `w` of the components of its
parent: `e^{-c_n Q_X}` times the product of the numbers of the components in it. -/
def stepWeight (c : ℕ → ℝ) (j : 𝒯.Fresh n)
    (w : Finset (C.pi n (𝒯.label (𝒯.stepParent j)).ord_le).Idx → ℝ≥0∞)
    (X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx) : ℝ≥0∞ :=
  decay (c n * 𝒯.cubeCount j X) * ∏ Z ∈ 𝒯.oldIn j X, w Z

open Classical in
/-- **The weights of the components of the terms** (compare the numbers `V̂_n` of the proof of Core
`prop:summed-factors`): the numbers for which the inequality `eq:summed-step` of the step to the
order `n + 1`, with the gain `c_n` of a cube, is an equality, and which an operation divides by the
number of its choices at every component on which it may act. -/
def weight (c : ℕ → ℝ) :
    ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ≥0∞
  | 0, _ => fun _ ↦ 1
  | _ + 1, i => fun X ↦
      𝒯.stepWeight c (𝒯.opParent i) (weight c (𝒯.stepParent (𝒯.opParent i))) X *
        if X ∈ 𝒯.old (𝒯.opParent i) then (𝒯.opChoices : ℝ≥0∞)⁻¹ else 1

/-- The weight of a component of a fresh term. -/
def freshWeight (c : ℕ → ℝ) (j : 𝒯.Fresh n) :
    Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ≥0∞ :=
  𝒯.stepWeight c j (𝒯.weight c (𝒯.stepParent j))

/-- An operation divides the weight of a component on which it may act by the number of choices. -/
theorem weight_of_mem_old {c : ℕ → ℝ} {i : 𝒯.After (n + 1)}
    {X : Finset (C.pi (n + 1) (𝒯.label i).ord_le).Idx} (hX : X ∈ 𝒯.old (𝒯.opParent i)) :
    𝒯.weight c i X = 𝒯.freshWeight c (𝒯.opParent i) X * (𝒯.opChoices : ℝ≥0∞)⁻¹ := by
  simp only [weight, freshWeight, hX, ite_true]

/-- An operation keeps the weight of a component on which it may not act. -/
theorem weight_of_notMem_old {c : ℕ → ℝ} {i : 𝒯.After (n + 1)}
    {X : Finset (C.pi (n + 1) (𝒯.label i).ord_le).Idx} (hX : X ∉ 𝒯.old (𝒯.opParent i)) :
    𝒯.weight c i X = 𝒯.freshWeight c (𝒯.opParent i) X := by
  simp only [weight, freshWeight, hX, ite_false, mul_one]

/-- The product of the weights of the components of a fresh term. -/
theorem prod_freshWeight (c : ℕ → ℝ) (j : 𝒯.Fresh n) :
    ∏ X ∈ (𝒯.freshLabel j).largeComponents, 𝒯.freshWeight c j X =
      decay (c n * C.rCubeCount (n + 1) ((𝒯.freshLabel j).Z (n + 1))) *
        ∏ Z ∈ (𝒯.label (𝒯.stepParent j)).largeComponents, 𝒯.weight c (𝒯.stepParent j) Z := by
  simp only [freshWeight, stepWeight, prod_mul_distrib]
  rw [← decay_sum, ← mul_sum, ← 𝒯.sum_cubeCount j, Nat.cast_sum]
  exact congrArg _ (Label.prod_prod_componentsIn n.le_succ (𝒯.label_Z_subset_freshLabel j) _)

/-- The product of the weights of the components of a term. -/
theorem prod_weight_succ (c : ℕ → ℝ) (i : 𝒯.After (n + 1)) :
    ∏ X ∈ (𝒯.label i).largeComponents, 𝒯.weight c i X =
      (𝒯.opChoices : ℝ≥0∞)⁻¹ ^ #(𝒯.old (𝒯.opParent i)) *
        ∏ X ∈ (𝒯.freshLabel (𝒯.opParent i)).largeComponents,
          𝒯.freshWeight c (𝒯.opParent i) X := by
  classical
  rw [mul_comm, 𝒯.largeComponents_label i]
  simp only [weight, prod_mul_distrib]
  refine congrArg₂ _ rfl ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  congr 2
  exact Finset.ext fun X ↦ ⟨fun h ↦ (mem_filter.1 h).2,
    fun h ↦ mem_filter.2 ⟨𝒯.old_subset _ h, h⟩⟩

/-! ### The sum of the weights -/

/-- The gain `c_n` of a cube at the step to the order `n + 1` pays for the choices of the old
region and of the marks of the step (Core, the proof of `prop:summed-factors`, "A step"). The old
region is counted here as a union of cubes of `π_n`, with `2^{(L R_{n+1})⁴}` choices per cube of
`𝗋_{n+1}`, where the Core counts the unions of cubes of `𝗋_n`, with `2^{L⁴}`; and the marks with
the number `stepChoices n` of the genealogy, `2 · 2^{K_𝗌}` for the constructions, where the Core
has `8^{K_𝗌}`. The gains `ℓ_n^{4r+1}` pay for either number (`paysChoices_of_R_le`). -/
def PaysChoices (c : ℕ → ℝ) : Prop :=
  ∀ n < C.k, ((2 ^ (C.L * C.R (n + 1)) ^ 4 * 𝒯.stepChoices n : ℕ) : ℝ≥0∞) * decay (c n) ≤ 1

variable {𝒯} in
/-- The number of the unions of cubes of `π_n` in a union `S` of cubes of `𝗋_{n+1}`. -/
theorem exists_finset_regions (hn : n < C.k) {S : Finset (Site C.size)}
    (hS : (C.r (n + 1) hn).IsUnion S) :
    ∃ 𝒰 : Finset (Finset (Site C.size)),
      #𝒰 ≤ (2 ^ (C.L * C.R (n + 1)) ^ 4) ^ C.rCubeCount (n + 1) S ∧
      ∀ U ⊆ S, (C.pi n hn.le).IsUnion U → U ∈ 𝒰 := by
  classical
  have hdvd : (C.pi n hn.le).side ∣ (C.r (n + 1) hn).side := by
    rw [CubeSystem.pi_side, CubeSystem.r_side]
    exact ⟨C.R (n + 1) * C.L, by ring⟩
  refine ⟨((C.pi n hn.le).pointsIn S).powerset.image (C.pi n hn.le).unionSites,
    card_image_le.trans ?_, fun U hU h ↦ mem_image.2
      ⟨(C.pi n hn.le).inner U, mem_powerset.2 fun c hc ↦ ?_, h.unionSites_inner⟩⟩
  · have hside : (C.r (n + 1) hn).side / (C.pi n hn.le).side = C.L * C.R (n + 1) := by
      rw [CubeSystem.r_side, show C.M * C.R (n + 1) * C.L ^ (n + 1) =
        C.L * C.R (n + 1) * (C.pi n hn.le).side by rw [CubeSystem.pi_side]; ring,
        Nat.mul_div_cancel _ (C.pi n hn.le).side_pos]
    rw [card_powerset, hS.card_pointsIn hdvd, hside, CubeSystem.rCubeCount_of_le hn, ← pow_mul,
      mul_comm]
  · exact mem_pointsIn.2 (hU (mem_inner.1 hc (centre_mem_sites _)))

variable {𝒯} in
/-- **The sum over the fresh terms with the region `S` of a function of their parents** whose sum
over the terms with a given region is at most one: at most the number of the choices of the old
region and of the marks of the step. -/
theorem tsum_stepParent_le (hn : n < C.k) {S : Finset (Site C.size)}
    (hS : (C.r (n + 1) hn).IsUnion S) {w : 𝒯.After n → ℝ≥0∞}
    (hw : ∀ U : Finset (Site C.size), ∑' i : {i : 𝒯.After n // (𝒯.label i).Z n = U}, w i ≤ 1) :
    ∑' j : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S}, w (𝒯.stepParent j) ≤
      (𝒯.stepChoices n ^ C.rCubeCount (n + 1) S : ℕ) *
        ((2 ^ (C.L * C.R (n + 1)) ^ 4) ^ C.rCubeCount (n + 1) S : ℕ) := by
  obtain ⟨𝒰, h𝒰, hmem⟩ := exists_finset_regions hn hS
  -- The parents have their region in the finite set `𝒰`.
  let φ : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S} →
      ⋃ U ∈ 𝒰, {i : 𝒯.After n | (𝒯.label i).Z n = U} := fun j ↦
    ⟨𝒯.stepParent j.1, Set.mem_biUnion (hmem _ ((𝒯.label_Z_subset_freshLabel j.1).trans j.2.subset)
      ((𝒯.label _).isUnion_Z le_rfl)) rfl⟩
  refine (ENNReal.tsum_comp_le_tsum_mul φ (fun i ↦ w i)
    (fun _ ↦ 𝒯.stepChoices n ^ C.rCubeCount (n + 1) S) fun i ↦
      (Set.encard_preimage_subtype_le (φ := φ) (f := Subtype.val) (fun _ ↦ rfl) i).trans
        (𝒯.encard_step_le i.1 S)).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  calc _ ≤ ∑ U ∈ 𝒰, ∑' i : {i : 𝒯.After n // (𝒯.label i).Z n = U}, w i :=
        tsum_biUnion_le w 𝒰 fun U ↦ {i | (𝒯.label i).Z n = U}
    _ ≤ ∑ _U ∈ 𝒰, 1 := sum_le_sum fun U _ ↦ hw U
    _ ≤ _ := by
        rw [sum_const, nsmul_one]
        exact Nat.cast_le.2 h𝒰

/-- **The sum of the weights over the terms with a given region is at most one**, before the
operation. -/
theorem tsum_prod_freshWeight_le_one {c : ℕ → ℝ} (hc : 𝒯.PaysChoices c)
    (ih : ∀ U : Finset (Site C.size), ∑' i : {i : 𝒯.After n // (𝒯.label i).Z n = U},
      ∏ X ∈ (𝒯.label i.1).largeComponents, 𝒯.weight c i.1 X ≤ 1) (S : Finset (Site C.size)) :
    ∑' j : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S},
      ∏ X ∈ (𝒯.freshLabel j.1).largeComponents, 𝒯.freshWeight c j.1 X ≤ 1 := by
  rcases isEmpty_or_nonempty {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S} with _ | ⟨j₀, hj₀⟩
  · simp
  have hn : n < C.k := (𝒯.freshLabel j₀).ord_le
  have hS : (C.r (n + 1) hn).IsUnion S := by
    rw [← hj₀, ← (𝒯.freshLabel j₀).biUnion_largeComponents]
    exact IsUnion.biUnion (𝒯.isUnion_component j₀)
  set Q := C.rCubeCount (n + 1) S
  calc ∑' j : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S},
        ∏ X ∈ (𝒯.freshLabel j.1).largeComponents, 𝒯.freshWeight c j.1 X
      = decay (c n * Q) * ∑' j : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = S},
          ∏ Z ∈ (𝒯.label (𝒯.stepParent j.1)).largeComponents, 𝒯.weight c (𝒯.stepParent j.1) Z := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j ↦ by rw [𝒯.prod_freshWeight, j.2]
    _ ≤ decay (c n) ^ Q * ((𝒯.stepChoices n ^ Q : ℕ) *
          ((2 ^ (C.L * C.R (n + 1)) ^ 4) ^ Q : ℕ)) := by
        rw [decay_mul_natCast]
        gcongr
        exact tsum_stepParent_le hn hS (w := fun i ↦
          ∏ Z ∈ (𝒯.label i).largeComponents, 𝒯.weight c i Z) ih
    _ = (((2 ^ (C.L * C.R (n + 1)) ^ 4 * 𝒯.stepChoices n : ℕ) : ℝ≥0∞) * decay (c n)) ^ Q := by
        push_cast
        ring
    _ ≤ 1 := pow_le_one₀ zero_le (hc n hn)

/-- **The sum of the weights over the terms with a given region is at most one**, after the
operation (Core `eq:summed-factors` for the weights). -/
theorem tsum_prod_weight_le_one {c : ℕ → ℝ} (hc : 𝒯.PaysChoices c) (n : ℕ) :
    ∀ U : Finset (Site C.size), ∑' i : {i : 𝒯.After n // (𝒯.label i).Z n = U},
      ∏ X ∈ (𝒯.label i.1).largeComponents, 𝒯.weight c i.1 X ≤ 1 := by
  induction n with
  | zero =>
    intro U
    have := 𝒯.subsingleton_zero
    simp only [weight, prod_const_one, ENNReal.tsum_const, mul_one]
    exact_mod_cast (ENat.card_le_one_iff_subsingleton _).2 inferInstance
  | succ n ih =>
    intro U
    let w : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = U} → ℝ≥0∞ := fun j ↦
      (𝒯.opChoices : ℝ≥0∞)⁻¹ ^ #(𝒯.old j.1) *
        ∏ X ∈ (𝒯.freshLabel j.1).largeComponents, 𝒯.freshWeight c j.1 X
    let φ : {i : 𝒯.After (n + 1) // (𝒯.label i).Z (n + 1) = U} →
        {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = U} := fun i ↦
      ⟨𝒯.opParent i.1, (𝒯.label_Z_last i.1).symm.trans i.2⟩
    calc _ = ∑' i, w (φ i) := tsum_congr fun i ↦ 𝒯.prod_weight_succ c i.1
      _ ≤ ∑' j, (𝒯.opChoices ^ #(𝒯.old j.1) : ℕ) * w j := by
          refine ENNReal.tsum_comp_le_tsum_mul φ w (fun j ↦ 𝒯.opChoices ^ #(𝒯.old j.1))
            fun j ↦ le_trans ?_ (𝒯.encard_op_le j.1)
          exact (Set.encard_preimage_subtype_le (φ := φ) (f := Subtype.val) (fun _ ↦ rfl) j).trans
            (Set.encard_le_encard fun _ hi ↦ hi.1)
      _ = ∑' j : {j : 𝒯.Fresh n // (𝒯.freshLabel j).Z (n + 1) = U},
            ∏ X ∈ (𝒯.freshLabel j.1).largeComponents, 𝒯.freshWeight c j.1 X := by
          refine tsum_congr fun j ↦ ?_
          have h0 : (𝒯.opChoices : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 𝒯.opChoices_pos.ne'
          rw [← mul_assoc, Nat.cast_pow, ← mul_pow,
            ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_pow, one_mul]
      _ ≤ 1 := 𝒯.tsum_prod_freshWeight_le_one hc ih U

/-! ### The numbers of the components -/

/-- **A component of a fresh term which descends from a component of an earlier term** (Core
`def:treated-components`(iii), (iv)): `X` at the fresh term `j` of the order `n + 1` is formed from
the component `Z` of the term `a` of the order `h ≤ n` by steps at each of which the new component
contains exactly one old one, and no operation between them may act on it.  The number `x` is the
cost `∑ c_i Q_{X_{i+1}}` of these steps. -/
inductive Descends (c : ℕ → ℝ) :
    ∀ {h : ℕ} (a : 𝒯.After h) (_ : Finset (C.pi h (𝒯.label a).ord_le).Idx) {n : ℕ} (j : 𝒯.Fresh n)
      (_ : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx) (_ : ℝ), Prop
  | single {n : ℕ} (j : 𝒯.Fresh n) {X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx}
      {Z : Finset (C.pi n (𝒯.label (𝒯.stepParent j)).ord_le).Idx} (hZ : 𝒯.oldIn j X = {Z}) :
      Descends c (𝒯.stepParent j) Z j X (c n * 𝒯.cubeCount j X)
  | step {h : ℕ} {a : 𝒯.After h} {Z : Finset (C.pi h (𝒯.label a).ord_le).Idx} {n : ℕ}
      (j : 𝒯.Fresh (n + 1)) {X : Finset (C.pi (n + 2) (𝒯.freshLabel j).ord_le).Idx}
      {Y : Finset (C.pi (n + 1) (𝒯.label (𝒯.stepParent j)).ord_le).Idx} {x : ℝ}
      (hY : 𝒯.oldIn j X = {Y}) (hold : Y ∉ 𝒯.old (𝒯.opParent (𝒯.stepParent j)))
      (hd : Descends c a Z (𝒯.opParent (𝒯.stepParent j)) Y x) :
      Descends c a Z j X (x + c (n + 1) * 𝒯.cubeCount j X)

namespace Descends

variable {𝒯} {c : ℕ → ℝ} {h : ℕ} {a : 𝒯.After h} {Z : Finset (C.pi h (𝒯.label a).ord_le).Idx}
  {j : 𝒯.Fresh n} {X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx} {x : ℝ}

theorem le (hd : 𝒯.Descends c a Z j X x) : h ≤ n := by
  induction hd with
  | single => exact le_rfl
  | step _ _ _ _ ih => exact ih.trans (Nat.le_succ _)

/-- The component from which another descends is a component of its term. -/
theorem mem_largeComponents (hd : 𝒯.Descends c a Z j X x) : Z ∈ (𝒯.label a).largeComponents := by
  induction hd with
  | single j hZ => exact (Label.mem_componentsIn.1 (hZ ▸ mem_singleton_self _ : _ ∈ 𝒯.oldIn _ _)).1
  | step _ _ _ _ ih => exact ih

/-- **The weight along a descent** is the weight at its beginning times `e^{-x}` (Core, the proof of
`prop:summed-factors`, "An operation"). -/
theorem freshWeight_eq (hd : 𝒯.Descends c a Z j X x) :
    𝒯.freshWeight c j X = decay x * 𝒯.weight c a Z := by
  induction hd with
  | single j hZ => rw [freshWeight, stepWeight, hZ, prod_singleton]
  | step j hY hold _ ih =>
    rw [freshWeight, stepWeight, hY, prod_singleton, 𝒯.weight_of_notMem_old hold, ih,
      ← mul_assoc, ← decay_add, add_comm (c _ * _)]

end Descends

/-- **The inequalities of the numbers of the components** (Core, the proof of `prop:summed-factors`)
with the gain `m c_n` of every cube at the step to the order `n + 1`, for numbers `V(X; t)` of the
components of the terms and `V'(X; t)` of those of the fresh terms. -/
structure IsPaid (c : ℕ → ℝ) (m : ℝ)
    (V : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ≥0∞)
    (V' : ∀ {n} (j : 𝒯.Fresh n), Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ≥0∞) :
    Prop where
  /-- **A step** (Core `eq:summed-step`): `V'(𝒳) ≤ e^{-m c_n Q_𝒳} ∏_i V(Z_i)`, the product over the
  components of the old region in `𝒳`. -/
  step_le : ∀ {n} (j : 𝒯.Fresh n), ∀ X ∈ (𝒯.freshLabel j).largeComponents,
    V' j X ≤ decay (m * (c n * 𝒯.cubeCount j X)) * ∏ Z ∈ 𝒯.oldIn j X, V (𝒯.stepParent j) Z
  /-- **An operation does not change the number of a component on which it may not act** (Core, the
  proof of `prop:large-field-factors`, (4)). -/
  kept_le : ∀ {n} (i : 𝒯.After (n + 1)), ∀ X ∈ (𝒯.label i).largeComponents,
    X ∉ 𝒯.old (𝒯.opParent i) → V i X ≤ V' (𝒯.opParent i) X
  /-- **An operation at a component on which it may act** (Core `eq:summed-operation` and the
  comparison after it): the component descends from a component `Z` of the term of the order `h`,
  and its new number is at most that of `Z`, times `e^{-m x}` with the cost `x` of the descent,
  divided by the number of the choices of the operation. -/
  old_le : ∀ {n} (i : 𝒯.After (n + 1)), ∀ X ∈ 𝒯.old (𝒯.opParent i),
    ∃ (h : ℕ) (a : 𝒯.After h) (Z : Finset (C.pi h (𝒯.label a).ord_le).Idx) (x : ℝ),
      𝒯.Descends c a Z (𝒯.opParent i) X x ∧
        V i X ≤ (𝒯.opChoices : ℝ≥0∞)⁻¹ * decay (m * x) * V a Z

namespace IsPaid

variable {𝒯} {c : ℕ → ℝ} {m : ℝ}
  {V : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ≥0∞}
  {V' : ∀ {n} (j : 𝒯.Fresh n), Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ≥0∞}

/-- **The numbers of the components are at most the weights** (Core, the proof of
`prop:summed-factors`: `V_n ≤ V̂_n`). -/
theorem le_weight (hV : 𝒯.IsPaid c 1 V V') (n : ℕ) :
    ∀ i : 𝒯.After n, ∀ X ∈ (𝒯.label i).largeComponents, V i X ≤ 𝒯.weight c i X := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i X hX
    match n, i, X, hX, ih with
    | 0, i, X, hX, _ =>
      rw [Label.largeComponents_eq_empty_of_Z_eq_empty (Label.Z_zero _)] at hX
      exact absurd hX (notMem_empty _)
    | n + 1, i, X, hX, ih =>
      by_cases hold : X ∈ 𝒯.old (𝒯.opParent i)
      · obtain ⟨h, a, Z, x, hd, hle⟩ := hV.old_le i X hold
        rw [𝒯.weight_of_mem_old hold, hd.freshWeight_eq]
        refine hle.trans ?_
        rw [one_mul, mul_assoc, mul_comm]
        gcongr
        exact ih h (Nat.lt_succ_of_le hd.le) a Z hd.mem_largeComponents
      · rw [𝒯.weight_of_notMem_old hold]
        refine (hV.kept_le i X hX hold).trans
          ((hV.step_le _ X (𝒯.largeComponents_label i ▸ hX)).trans ?_)
        rw [one_mul, freshWeight, stepWeight]
        gcongr with Z hZ
        exact ih n n.lt_succ_self _ Z (Label.mem_componentsIn.1 hZ).1

/-- **The sum over the histories** (Core `prop:summed-factors`, `eq:summed-factors`; [WL]
`eq:history-payment`): if the numbers satisfy the inequalities of the steps and the operations, with
gains which pay for the choices of the steps, the sum over the terms with a given region of large
fields of the products of the numbers of their components is at most one. -/
theorem tsum_prod_le_one (hV : 𝒯.IsPaid c 1 V V') (hc : 𝒯.PaysChoices c) (n : ℕ)
    (U : Finset (Site C.size)) :
    ∑' i : {i : 𝒯.After n // (𝒯.label i).Z n = U},
      ∏ X ∈ (𝒯.label i.1).largeComponents, V i.1 X ≤ 1 :=
  (tsum_le_tsum fun i ↦ prod_le_prod fun X hX ↦ hV.le_weight n i.1 X hX).trans
    (𝒯.tsum_prod_weight_le_one hc n U)

end IsPaid

/-! ### The payment of numbers which grow at the steps -/

section Growth

variable {𝒯} {c : ℕ → ℝ}
  {P : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ}
  {P' : ∀ {n} (j : 𝒯.Fresh n), Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ}
  (hstep : ∀ {n} (j : 𝒯.Fresh n), ∀ X ∈ (𝒯.freshLabel j).largeComponents,
    P' j X ≤ ∑ Z ∈ 𝒯.oldIn j X, P (𝒯.stepParent j) Z + c n * 𝒯.cubeCount j X)
  (hop : ∀ {n} (i : 𝒯.After (n + 1)), ∀ X ∈ (𝒯.label i).largeComponents,
    P i X ≤ P' (𝒯.opParent i) X)

include hstep hop

/-- **Numbers which grow at a step by at most its cost, and not at an operation,** grow along a
descent by at most its cost ([WL], the proof of `prop:large-field-weight`, for the history volume:
`P_n(X) - P_h(Z) = ∑_{h < j ≤ n} L⁴ |Z_j ∩ X|_j`). -/
theorem Descends.le_add {h : ℕ} {a : 𝒯.After h} {Z : Finset (C.pi h (𝒯.label a).ord_le).Idx}
    {j : 𝒯.Fresh n} {X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx} {x : ℝ}
    (hd : 𝒯.Descends c a Z j X x) (hX : X ∈ (𝒯.freshLabel j).largeComponents) :
    P' j X ≤ P a Z + x := by
  induction hd with
  | single j hZ => simpa only [hZ, sum_singleton] using hstep j _ hX
  | step j hY _ _ ih =>
    have hY' := (Label.mem_componentsIn.1 (hY ▸ mem_singleton_self _ : _ ∈ 𝒯.oldIn j _)).1
    refine (hstep j _ hX).trans ?_
    rw [hY, sum_singleton, ← add_assoc]
    gcongr
    exact (hop _ _ hY').trans (ih (𝒯.largeComponents_label _ ▸ hY'))

/-- **One unit of the gain of the steps pays for the exponential of numbers which grow at a step by
at most its cost** ([WL] the proof of `prop:large-field-weight`, "The sum over the histories": "so
the proof applies to the numbers `V^ω`"): if `V` satisfies the inequalities of the steps and the
operations with the gain `(m + 1) c_n` of a cube, the numbers `V e^P` satisfy them with the gain
`m c_n`. -/
theorem IsPaid.mul_exp {m : ℝ}
    {V : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ≥0∞}
    {V' : ∀ {n} (j : 𝒯.Fresh n), Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ≥0∞}
    (hV : 𝒯.IsPaid c (m + 1) V V') :
    𝒯.IsPaid c m (fun {_} i X ↦ V i X * decay (-P i X))
      (fun {_} j X ↦ V' j X * decay (-P' j X)) where
  step_le j X hX := by
    refine (mul_le_mul_left (hV.step_le j X hX) _).trans ?_
    rw [prod_mul_distrib, ← decay_sum, mul_right_comm, ← decay_add,
      mul_comm (∏ Z ∈ 𝒯.oldIn j X, V (𝒯.stepParent j) Z) (decay _),
      ← mul_assoc (decay _) (decay _), ← decay_add]
    gcongr
    refine decay_antitone ?_
    have := hstep j X hX
    rw [sum_neg_distrib]
    linarith
  kept_le i X hX hold :=
    mul_le_mul' (hV.kept_le i X hX hold) (decay_antitone (neg_le_neg (hop i X hX)))
  old_le i X hold := by
    obtain ⟨h, a, Z, x, hd, hle⟩ := hV.old_le i X hold
    refine ⟨h, a, Z, x, hd, (mul_le_mul_left hle _).trans ?_⟩
    have hX := 𝒯.old_subset _ hold
    have hP : P i X ≤ P a Z + x :=
      (hop i X ((𝒯.largeComponents_label i).symm.subset hX)).trans (hd.le_add hstep hop hX)
    calc (𝒯.opChoices : ℝ≥0∞)⁻¹ * decay ((m + 1) * x) * V a Z * decay (-P i X)
        = (𝒯.opChoices : ℝ≥0∞)⁻¹ * V a Z * decay ((m + 1) * x + -P i X) := by
          rw [decay_add]
          ring
      _ ≤ (𝒯.opChoices : ℝ≥0∞)⁻¹ * V a Z * decay (m * x + -P a Z) := by
          gcongr
          exact decay_antitone (by linarith)
      _ = (𝒯.opChoices : ℝ≥0∞)⁻¹ * decay (m * x) * (V a Z * decay (-P a Z)) := by
          rw [decay_add]
          ring

end Growth

/-! ### The history volume -/

/-- **The history volume `P_n(X)` of a component of a term, by descent** ([WL]
`eq:history-quantities`: "continuing through every retained component of the second class and
counting each predecessor once"): the sum of the history volumes of the components of the parent in
`X` and of `L⁴ |X|_n`, that is `∑_{m ≤ n} L⁴ |Z_m ∩ X|_m` with the regions `Z_m` *of the terms of
the orders `m` from which the term is formed*.

The label of the term itself does not determine it: an operation which puts a component in the
second class removes it from the regions `Z_m`, `m < n`, of the label.  The volume read from the
label, `Label.historyVolume`, is a lower bound (`historyVolume_label_le_historyVolume`). -/
def historyVolume : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℕ
  | 0, _ => fun _ ↦ 0
  | n + 1, i => fun X ↦
      ∑ Z ∈ 𝒯.oldIn (𝒯.opParent i) X, historyVolume (𝒯.stepParent (𝒯.opParent i)) Z +
        C.L ^ 4 * C.pointCount (n + 1) ((C.pi (n + 1) (𝒯.label i).ord_le).unionSites X)

/-- **The history volume of a component of a fresh term, by descent** (`historyVolume`). -/
def freshHistoryVolume (j : 𝒯.Fresh n) (X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx) :
    ℕ :=
  ∑ Z ∈ 𝒯.oldIn j X, 𝒯.historyVolume (𝒯.stepParent j) Z +
    C.L ^ 4 * C.pointCount (n + 1) ((C.pi (n + 1) (𝒯.freshLabel j).ord_le).unionSites X)

/-- **An operation does not change the history volume** of a component which it leaves or puts in
the second class. -/
theorem historyVolume_succ (i : 𝒯.After (n + 1))
    (X : Finset (C.pi (n + 1) (𝒯.label i).ord_le).Idx) :
    𝒯.historyVolume i X = 𝒯.freshHistoryVolume (𝒯.opParent i) X := by
  rw [historyVolume, freshHistoryVolume]

/-- **The growth of the history volume at a step** ([WL], the proof of `prop:large-field-weight`):
`P_{n+1}(𝒳) = ∑_i P_n(Z_i) + L⁴ |𝒳|_{n+1}`, with `|𝒳|_{n+1} = (M R_{n+1})⁴ Q_𝒳`. -/
theorem freshHistoryVolume_eq (j : 𝒯.Fresh n)
    {X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx}
    (hX : X ∈ (𝒯.freshLabel j).largeComponents) :
    𝒯.freshHistoryVolume j X = ∑ Z ∈ 𝒯.oldIn j X, 𝒯.historyVolume (𝒯.stepParent j) Z +
      C.L ^ 4 * (C.M * C.R (n + 1)) ^ 4 * 𝒯.cubeCount j X := by
  rw [freshHistoryVolume, mul_assoc, mul_comm ((C.M * C.R (n + 1)) ^ 4), cubeCount,
    CubeSystem.rCubeCount_mul_eq_pointCount _ (𝒯.isUnion_component j X hX)]

/-- **The growth at a step of the volume read from the labels**: as for the history volume
(`freshHistoryVolume_eq`), because a step does not change the regions of the earlier orders. -/
theorem historyVolume_freshLabel (j : 𝒯.Fresh n)
    {X : Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx}
    (hX : X ∈ (𝒯.freshLabel j).largeComponents) :
    (𝒯.freshLabel j).historyVolume ((C.pi (n + 1) (𝒯.freshLabel j).ord_le).unionSites X) =
      ∑ Z ∈ 𝒯.oldIn j X, (𝒯.label (𝒯.stepParent j)).historyVolume
        ((C.pi n (𝒯.label (𝒯.stepParent j)).ord_le).unionSites Z) +
      C.L ^ 4 * (C.M * C.R (n + 1)) ^ 4 * 𝒯.cubeCount j X := by
  classical
  set S := (C.pi (n + 1) (𝒯.freshLabel j).ord_le).unionSites X
  set ℓ := 𝒯.label (𝒯.stepParent j)
  -- The part of the old region in `𝒳` is the union of the components in `𝒳`.
  have hpart : S ∩ ℓ.Z n = (𝒯.oldIn j X).biUnion (C.pi n ℓ.ord_le).unionSites := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨hxS, hxZ⟩ := mem_inter.1 hx
      have hY := Label.compAt_mem_largeComponents hxZ
      obtain ⟨X', ⟨hX', hYX'⟩, -⟩ := Label.existsUnique_mem_componentsIn n.le_succ
        (𝒯.label_Z_subset_freshLabel j) hY
      have hxY := Label.mem_unionSites_compAt hxZ
      obtain rfl := Label.eq_of_mem_unionSites_of_mem_largeComponents hX hX' hxS
        ((Label.mem_componentsIn.1 hYX').2 hxY)
      exact mem_biUnion.2 ⟨_, hYX', hxY⟩
    · obtain ⟨Z, hZ, hx⟩ := mem_biUnion.1 hx
      obtain ⟨hZ, hZS⟩ := Label.mem_componentsIn.1 hZ
      exact mem_inter.2 ⟨hZS hx, Label.unionSites_subset_Z_of_mem_largeComponents hZ hx⟩
  have hold : ∑ m ∈ range (n + 1), C.L ^ 4 * C.pointCount m ((𝒯.freshLabel j).Z m ∩ S) =
      ∑ Z ∈ 𝒯.oldIn j X, ℓ.historyVolume ((C.pi n ℓ.ord_le).unionSites Z) := by
    have hdisj : (𝒯.oldIn j X : Set _).PairwiseDisjoint (C.pi n ℓ.ord_le).unionSites :=
      ℓ.pairwiseDisjoint_unionSites_largeComponents.subset
        fun Z hZ ↦ (Label.mem_componentsIn.1 hZ).1
    rw [← ℓ.historyVolume_biUnion hdisj, ← hpart, Label.historyVolume_inter_Z]
    exact sum_congr rfl fun m hm ↦ by
      rw [𝒯.freshLabel_Z j m (Nat.lt_succ_iff.1 (mem_range.1 hm))]
  rw [Label.historyVolume, sum_range_succ, hold,
    inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents hX), mul_assoc, mul_comm
    ((C.M * C.R (n + 1)) ^ 4), cubeCount, CubeSystem.rCubeCount_mul_eq_pointCount _
    (𝒯.isUnion_component j X hX)]

/-- An operation does not increase the volume read from the label.  It can be smaller after the
operation, if a component is put in the second class. -/
theorem historyVolume_label_le (i : 𝒯.After (n + 1)) (S : Finset (Site C.size)) :
    (𝒯.label i).historyVolume S ≤ (𝒯.freshLabel (𝒯.opParent i)).historyVolume S :=
  sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _
    (Scales.pointCount_mono (inter_subset_inter_right (𝒯.label_Z_subset i m)))

/-- **The volume read from the label is at most the history volume** of a component. -/
theorem historyVolume_label_le_historyVolume (i : 𝒯.After n) :
    ∀ X ∈ (𝒯.label i).largeComponents, (𝒯.label i).historyVolume
      ((C.pi n (𝒯.label i).ord_le).unionSites X) ≤ 𝒯.historyVolume i X := by
  induction n with
  | zero => simp [Label.largeComponents_eq_empty_of_Z_eq_empty (Label.Z_zero _)]
  | succ n ih =>
    intro X hX
    rw [𝒯.largeComponents_label i] at hX
    rw [historyVolume_succ, 𝒯.freshHistoryVolume_eq _ hX]
    refine (𝒯.historyVolume_label_le i _).trans ((𝒯.historyVolume_freshLabel _ hX).trans_le ?_)
    gcongr with Z hZ
    exact ih _ Z (Label.mem_componentsIn.1 hZ).1

/-- The gain `c_n` of a cube at the step to the order `n + 1` pays for the history volume of the
cube with the coefficient `B` ([WL], the proof of `prop:large-field-weight`: `C_* L⁴ |𝒳|_{n+1} ≤
ℓ_n^𝖾 Q_𝒳` for `γ` small). -/
def _root_.CoreLean.WilsonLoop.CubeSystem.PaysHistoryVolume (C : CubeSystem) (c : ℕ → ℝ)
    (B : ℝ) : Prop :=
  ∀ n < C.k, B * (C.L ^ 4 * (C.M * C.R (n + 1)) ^ 4) ≤ c n

/-- **The history volume is paid by one unit of the gain of the steps** ([WL] the proof of
`prop:large-field-weight`, "The sum over the histories"): if `V` satisfies the inequalities with the
gain `(m + 1) c_n` of a cube, the numbers `V e^{B P}`, with the history volumes `P` of the
components, satisfy them with the gain `m c_n`. -/
theorem IsPaid.mul_exp_historyVolume {𝒯 : TermGenealogy C} {c : ℕ → ℝ} {B m : ℝ}
    (hB : C.PaysHistoryVolume c B)
    {V : ∀ {n} (i : 𝒯.After n), Finset (C.pi n (𝒯.label i).ord_le).Idx → ℝ≥0∞}
    {V' : ∀ {n} (j : 𝒯.Fresh n), Finset (C.pi (n + 1) (𝒯.freshLabel j).ord_le).Idx → ℝ≥0∞}
    (hV : 𝒯.IsPaid c (m + 1) V V') :
    𝒯.IsPaid c m (fun {_} i X ↦ V i X * decay (-(B * 𝒯.historyVolume i X)))
      (fun {_} j X ↦ V' j X * decay (-(B * 𝒯.freshHistoryVolume j X))) := by
  refine hV.mul_exp (fun {n} j X hX ↦ ?_) fun i X _ ↦ by rw [historyVolume_succ]
  rw [𝒯.freshHistoryVolume_eq j hX, ← mul_sum]
  push_cast
  rw [mul_add, ← mul_assoc B]
  gcongr
  exact hB n (𝒯.freshLabel j).ord_le

end TermGenealogy

end WilsonLoop

end CoreLean
