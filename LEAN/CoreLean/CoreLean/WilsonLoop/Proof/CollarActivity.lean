module

public import CoreLean.WilsonLoop.Core.MeanIntegral
public import CoreLean.WilsonLoop.Proof.MarkedSize

/-!
# The marked activity with a mean at the collar — [WL] `prop:collar-size`

On the term with a new large-field region the inner integral has a mean `ã`, which the outer
field determines, and the marked polymers are expanded for the data shifted by `Re ã`
([WL] `sec:new-region`).  The parity of `prop:marked-size` is lost, and a marked activity is
bounded by the supremum of its marked factors alone.

## Main definitions

* `FluctuationData.markedActivityWithMean`: the marked activity `H̃(M)` with a mean, the tensor
  product of the marked factors of the groups of `𝔊(M)`.
* `FluctuationData.cutMarks`: the data whose marked factors are set to `0` where a cut-off on
  their bonds vanishes.
* `MarkedWord.GroupEstimates`: the bounds of the tensors of the groups below the threshold,
  without the parity clause of `MarkedWord.TensorEstimates`.

## Main statements

* `FluctuationData.paramTerm_cutMarks`: cutting the marked factors does not change `f(Z₀; s)`,
  for any mean.
* `MarkedWord.norm_tprodL_le`: the product of the group bounds, each touched member charged once.
* `MarkedWord.norm_markedActivityWithMean_le`: **[WL] `prop:collar-size`**, `eq:collar-size`, for
  the data of a fluctuation integral with a mean.
* `FluctuationData.markedActivityWithMean_eq_shift`: with a real mean the activity is the marked
  activity of the shifted data.

## Implementation notes

* **The support of the shifted factors.**  Core `lem:marked-activity` ("With a mean") is stated
  with a bound of the shifted factors `𝒳_G(A - μ)`, `ν(μ(b)) ≤ t/3`, at all the fields with
  `ν(A(b)) < 4/3 t`; there `ν(A(b) - μ(b))` can be as large as `5/3 t`, where [WL]
  `lem:tensor-size` says nothing.  [WL] takes the supremum over the fields at which the cut-offs do
  not vanish.  Every term of the activity contains the cut-offs of all the bonds of the marked
  factors (`eq:mayer-resummed`: these bonds lie in `Y₀(𝐃)`), so the activity does not change if
  the marked factors are cut off there (`cutMarks`).  The cut factors have the bound of the
  original ones at every shifted field.
* **The marked sets** are only asked to be nonempty parts of the supports `D_G`: [WL] marks the
  groups on `D_G ∩ Λ_{k+1}`. Such a part can have more components than the group, which the
  constant `c_κ` pays for (`MarkedWord.markedActivityBound_le_of_subset`).
* **The mean.**  The parameter `l` ranges over the evaluation points and the real outer fields are
  parameters of the data `D` and of the mean; `σ_k = 0` is one of their values.  The tensors which
  do not depend on the inner field are not marks of `D`.
* **The numbers.**  `θ = C_m η_m² M⁴`; the potentials have the constant `ε_V` (the text's `ε'_V`)
  and the smallness condition is asked at `ε_* ≥ ε_V` (the text's `ε^*_V`) and at the threshold
  `4/3 t`.  The rate of the operators is `4κ`; the rate `κ₁` is that of the words.

## References

[WL] `sec:new-region`, `sec:collar-groups`, `prop:collar-size`, `eq:collar-size`,
`prop:marked-size`, `lem:tensor-size`, `lem:tensor-members`; Core `lem:data-mean`,
`lem:marked-activity`, `eq:mayer-resummed`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open Cubes

/-! ### Marked factors cut off with the field -/

namespace FluctuationData

section CutMarks

variable {T F P ι J : Type*} {E : J → Type*} [∀ i, NormedAddCommGroup (E i)]
  (D : FluctuationData T F P ι J E)

/-- **The data with the marked factors cut off**: the marked factor of `G` is set to `0` where the
cut-off of one of its bonds vanishes. The integrals do not change (`paramTerm_cutMarks`), and the
suprema of the marked factors are those over the support of the cut-offs, as in [WL]
`prop:marked-size` and `prop:collar-size`. -/
@[simps]
def cutMarks : FluctuationData T F P ι J E where
  cutoff := D.cutoff
  potential := D.potential
  markedBonds := D.markedBonds
  marked i l := {A | ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0}.indicator (D.marked i l)

variable {D}

/-- A marked factor is unchanged where the cut-offs of its bonds do not vanish. -/
theorem cutMarks_marked_of_ne_zero {i : J} {A : T → F}
    (h : ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0) (l : P) :
    D.cutMarks.marked i l A = D.marked i l A :=
  Set.indicator_of_mem (s := {A : T → F | ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0}) h _

/-- A cut marked factor is the marked factor or `0`. -/
theorem cutMarks_marked_eq_or_eq_zero (i : J) (l : P) (A : T → F) :
    D.cutMarks.marked i l A = D.marked i l A ∨ D.cutMarks.marked i l A = 0 := by
  by_cases h : ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0
  · exact .inl (cutMarks_marked_of_ne_zero h l)
  · exact .inr (Set.indicator_of_notMem (by exact h) _)

/-- A bound of a marked factor on the support of its cut-offs bounds the cut factor everywhere. -/
theorem norm_cutMarks_marked_le {i : J} {l : P} {A : T → F} {C : ℝ} (hC : 0 ≤ C)
    (h : (∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0) → ‖D.marked i l A‖ ≤ C) :
    ‖D.cutMarks.marked i l A‖ ≤ C := by
  by_cases hA : ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0
  · rw [cutMarks_marked_of_ne_zero hA]
    exact h hA
  · rw [cutMarks_marked, Set.indicator_of_notMem (by exact hA), norm_zero]
    exact hC

/-- Cutting the marked factors commutes with the shift by a real function. -/
theorem cutMarks_shift [AddGroup F] (μ : T → F) : (D.shift μ).cutMarks = D.cutMarks.shift μ :=
  rfl

variable [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [MeasurableSpace F] [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- **Data with cut marked factors are data** (Core, `def:fluctuation-data`). -/
theorem IsData.cutMarks (h : D.IsData Y ν 𝓛 κ E₀ εV t) : D.cutMarks.IsData Y ν 𝓛 κ E₀ εV t :=
  { h with
    measurable_marked := fun i l hl ↦ by
      refine (h.measurable_marked i l hl).indicator ?_
      simp only [Set.ofPred_forall]
      exact .biInter (D.markedBonds i).countable_toSet fun b _ ↦
        ((h.measurable_cutoff b).comp (measurable_pi_apply b)) (measurableSet_singleton 0).compl
    marked_congr := fun i l A A' hA ↦ by
      have hc : (∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0) ↔
          ∀ b ∈ D.markedBonds i, D.cutoff b (A' b) ≠ 0 :=
        forall₂_congr fun b hb ↦ by rw [hA b hb]
      classical
      simp only [cutMarks_marked, Set.indicator_apply, Set.mem_ofPred_eq, hc,
        h.marked_congr i l A A' hA]
    differentiableOn_marked := fun i A hA ↦ by
      by_cases hc : ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0
      · simpa only [cutMarks_marked_of_ne_zero hc] using h.differentiableOn_marked i A hA
      · have h0 (l : P) : D.cutMarks.marked i l A = 0 := Set.indicator_of_notMem (by exact hc) _
        simp only [h0, differentiableOn_const]
    bounded_marked := fun i ↦ by
      obtain ⟨C, hC⟩ := h.bounded_marked i
      exact ⟨|C|, fun l hl A hA ↦ norm_cutMarks_marked_le (abs_nonneg C)
        fun _ ↦ (hC l hl A hA).trans (le_abs_self C)⟩ }

end CutMarks

section ParamTerm

variable {T F P ι J Q Q' W E' : Type*} {E : J → Type*} [Fintype T] [Fintype J] [DecidableEq Q]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {D : FluctuationData T F P ι J E} {K : FluctuationGeometry T ι J Q}

/-- **The term of a pair `(𝐃, P)` does not see the cut** (Core, `eq:mayer-resummed`): it contains
the cut-offs of the bonds of `Y₀(𝐃)`, among them those of every marked factor. -/
theorem pairTerm_cutMarks (hK : D.IsMarkedOn K) (m : ContinuousMultilinearMap ℂ E E') (l : P)
    (𝒟 : Finset ι) (B : Finset T) : D.cutMarks.pairTerm K m l 𝒟 B = D.pairTerm K m l 𝒟 B := by
  funext A
  by_cases h : ∀ i, ∀ b ∈ D.markedBonds i, D.cutoff b (A b) ≠ 0
  · simp only [pairTerm_def, cutMarks_marked_of_ne_zero (h _)]
    rfl
  · push Not at h
    obtain ⟨i, b, hb, h0⟩ := h
    have hb' : b ∈ K.bondsIn (K.baseUnion 𝒟) :=
      FluctuationGeometry.bondsIn_mono
        ((FluctuationGeometry.markedCubes_subset_markedUnion (mem_univ i)).trans
          (FluctuationGeometry.markedUnion_subset_baseUnion 𝒟)) (hK i ▸ hb)
    rw [pairTerm_def, pairTerm_def, D.cutoffFactor_eq_zero K hb' h0,
      D.cutMarks.cutoffFactor_eq_zero K hb' h0]
    simp only [Complex.ofReal_zero, zero_mul, zero_smul]

variable [Fintype ι] [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- **Cutting the marked factors does not change `f(Z₀; s)`**, with any mean (Core,
`def:fluctuation-activities`(iv), `def:data-mean`(ii)). -/
theorem paramTerm_cutMarks (hK : D.IsMarkedOn K) (m : ContinuousMultilinearMap ℂ E E')
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (a : (T → F) × (T → F)) : D.cutMarks.paramTerm K m c O l a = D.paramTerm K m c O l a := by
  funext Z₀ s
  rw [paramTerm_def, paramTerm_def, resummedTerm_eq_pairSum, resummedTerm_eq_pairSum,
    funext₂ (pairTerm_cutMarks hK m l)]

end ParamTerm

end FluctuationData

section Setting

variable {T F P ι J E' Q W : Type*} {E : J → Type*} [Fintype T] [Fintype ι] [Fintype J]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℂ W] {K : FluctuationGeometry T ι J Q}
  {D : FluctuationData T F P ι J E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M X cA CA : ℝ}

/-- The setting of Core `lem:activity-term` holds for the cut marked factors. -/
theorem IsActivitySetting.cutMarks (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA) :
    IsActivitySetting K D.cutMarks m ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA :=
  { h with
    isData := h.isData.cutMarks
    norm_marked_le := fun l hl A hA ↦ by
      by_cases h0 : ∃ i, D.cutMarks.marked i l A = 0
      · obtain ⟨i, hi⟩ := h0
        rw [m.map_coord_zero i hi, norm_zero]
        exact h.Xsup_nonneg hl
      · push Not at h0
        simp only [fun i ↦ (D.cutMarks_marked_eq_or_eq_zero i l A).resolve_right (h0 i)]
        exact h.norm_marked_le l hl A hA }

/-- The setting of Core `lem:data-mean`(iii) holds for the cut marked factors. -/
theorem IsMeanActivitySetting.cutMarks {c : FibrePairing F W} {ηm Cν : ℝ}
    {a : P → (T → F) × (T → F)}
    (h : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA ηm Cν a) :
    IsMeanActivitySetting K D.cutMarks m c ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA ηm Cν a :=
  { h with isActivitySetting_shift := fun μ hμ ↦ (h.isActivitySetting_shift μ hμ).cutMarks }

/-- **The cut-offs of data with a mean vanish above the threshold `t`** (Core,
`def:fluctuation-data`(i)). The setting asks this of the shifted data, at `4/3 t`; a field `X` with
`ν X ≥ t` is moved above `4/3 t` by the shift `t / (3 ν X) • X`. -/
theorem IsMeanActivitySetting.cutoff_eq_zero {c : FibrePairing F W} {ηm Cν : ℝ}
    {a : P → (T → F) × (T → F)}
    (h : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA ηm Cν a) (h𝓛 : 𝓛.Nonempty)
    (b : T) (Y : F) (hY : t ≤ ν Y) : D.cutoff b Y = 0 := by
  obtain ⟨l, hl⟩ := h𝓛
  have ht : 0 < t := by linarith [(h.isActivitySetting hl).t_pos]
  have hν : 0 < ν Y := ht.trans_le hY
  have hr : 0 ≤ t / 3 / ν Y := by positivity
  have hrn : ν ((t / 3 / ν Y) • Y) = t / 3 := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hr, div_mul_cancel₀ _ hν.ne']
  have hν' : 4 / 3 * t ≤ ν (Y + (t / 3 / ν Y) • Y) := by
    rw [show Y + (t / 3 / ν Y) • Y = (1 + t / 3 / ν Y) • Y by rw [add_smul, one_smul],
      map_smul_eq_mul, Real.norm_of_nonneg (by linarith), add_mul, div_mul_cancel₀ _ hν.ne']
    linarith
  simpa using (h.isActivitySetting_shift (fun _ ↦ (t / 3 / ν Y) • Y) fun _ ↦ hrn.le
    ).isData.cutoff_eq_zero b _ hν'

end Setting

/-! ### The product of the group bounds -/

namespace MarkedWord

variable {n : ℕ} {g : CubeGrid n} {J U : Type*} [DecidableEq U] (w : MarkedWord g J U)
  {s : Finset J}

/-- **The factor in [WL] `prop:marked-size`, `prop:collar-size`**, at one evaluation of the
tensors `X i` of the groups: the projective norm of their tensor product is at most the product of
the group bounds of `lem:tensor-size` and `lem:tensor-members`. A touched member belongs to one
group, so it is charged once, and `r ≤ r'` allows the radius of the members in every group as soon
as one member is touched. -/
theorem norm_tprodL_le {E : J → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {X : ∀ i, E i} {κ₁ r r' : ℝ} {B : U → ℝ} (hr : 0 ≤ r) (hr' : r ≤ r') (hB : ∀ u, 0 ≤ B u)
    (hX : ∀ i ∈ s, ‖X i‖ ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁ - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u) :
    ‖PiTensorProduct.tprodL ℂ fun i : s ↦ X i‖ ≤
      (if w.touched s = ∅ then r else r') ^ w.componentCount s *
        Real.exp (-(κ₁ - 3) * w.cubeCount s) * ∏ u ∈ w.touched s, B u := by
  have hd : (s : Set J).PairwiseDisjoint w.members := fun _ _ _ _ hij ↦ w.disjoint hij
  refine (PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℂ) (fun i : s ↦ X i)).trans ?_
  rw [prod_coe_sort s (fun i ↦ ‖X i‖), componentCount, cubeCount, Nat.cast_sum, mul_sum,
    Real.exp_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, touched, prod_biUnion hd,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ (hX i hi).trans ?_
  have hn' := hr.trans hr'
  have hb := prod_nonneg (s := w.members i) (fun u _ ↦ hB u)
  have hle : (if w.members i = ∅ then r else r') ≤ if s.biUnion w.members = ∅ then r else r' := by
    by_cases hs : s.biUnion w.members = ∅
    · rw [ite_eq_left hs, ite_eq_left (subset_empty.1 (hs ▸ subset_biUnion_of_mem w.members hi))]
    · rw [ite_eq_right hs]
      split_ifs
      exacts [hr', le_rfl]
  have h0 : 0 ≤ if w.members i = ∅ then r else r' := by split_ifs <;> assumption
  gcongr

variable [NeZero n] {T F P ι : Type*} {E : J → Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- **The bounds of the tensors of the groups** read by [WL] `prop:collar-size`, after the
background exponential of the text has been bounded by `exp (#G)`: with `r = b_k / ε_H` and
`r' = b_k / min ε_H r_α`, [WL] `lem:tensor-size` for a group without members and
`lem:tensor-members` for the others, at the fields below the threshold `t`. These are the clauses
of `TensorEstimates` without the parity, for marked sets which can be smaller than `D_G`. -/
structure GroupEstimates (s : Finset J) (K : FluctuationGeometry T ι J g.Idx)
    (D : FluctuationData T F P ι J E) (ν : Seminorm ℝ F) (𝓛 : Set P) (t κ₁ r r' : ℝ)
    (B : U → ℝ) : Prop where
  /-- The marked set of a group lies in its support `D_G`; at the collar it is
  `D_G ∩ Λ_{k+1}` ([WL] `sec:new-region`). -/
  markedCubes_subset : ∀ i, K.markedCubes i ⊆ w.support i
  /-- The marked sets are nonempty: the marks are the groups whose `D_G` meets `Λ_{k+1}`. -/
  markedCubes_nonempty : ∀ i, (K.markedCubes i).Nonempty
  /-- `0 ≤ b_k / ε_H`. -/
  nonneg : 0 ≤ r
  /-- `b_k / ε_H ≤ b_k / min ε_H r_α`. -/
  le : r ≤ r'
  /-- The bounds `B W` of the norms `‖Y_W‖_{(k)}` of the members are nonnegative. -/
  member_nonneg : ∀ u, 0 ≤ B u
  /-- The bound of the tensor `Y_G` below the threshold. -/
  group : ∀ i ∈ s, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ D.markedBonds i, ν (A b) < t) →
    ‖D.marked i l A‖ ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁ - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u

variable {w} {K : FluctuationGeometry T ι J g.Idx} {D : FluctuationData T F P ι J E}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {t κ₁ r r' : ℝ} {B : U → ℝ} {l : P}

/-- **The factor of [WL] `prop:collar-size`**, for the shifted marked factors: if the cut-offs
vanish above the threshold `t`, the bounds of the groups below `t` bound the tensor product of
the cut factors at every shifted field `A - μ`, with no condition on `A` and `μ`. -/
theorem GroupEstimates.norm_tprodL_cutMarks_le (h : w.GroupEstimates s K D ν 𝓛 t κ₁ r r' B)
    (hχ : ∀ b X, t ≤ ν X → D.cutoff b X = 0) (hl : l ∈ 𝓛) (A μ : T → F) :
    ‖PiTensorProduct.tprodL ℂ fun i : s ↦ D.cutMarks.marked i l (A - μ)‖ ≤
      (if w.touched s = ∅ then r else r') ^ w.componentCount s *
        Real.exp (-(κ₁ - 3) * w.cubeCount s) * ∏ u ∈ w.touched s, B u := by
  refine w.norm_tprodL_le (X := fun i ↦ D.cutMarks.marked i l (A - μ)) h.nonneg h.le
    h.member_nonneg fun i hi ↦ ?_
  have hn := h.nonneg
  have hn' := hn.trans h.le
  have hb := prod_nonneg (s := w.members i) (fun u _ ↦ h.member_nonneg u)
  refine FluctuationData.norm_cutMarks_marked_le (by split_ifs <;> positivity) fun hA ↦
    h.group i hi l hl _ fun b hb ↦ ?_
  by_contra hν
  exact hA b hb (hχ b _ (not_lt.1 hν))

end MarkedWord

/-! ### The activity -/

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {F W : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {T ι J P : Type} {E : J → Type} [Fintype T]
  [DecidableEq T] [Fintype ι] [Fintype J] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  {K : FluctuationGeometry T ι J g.Idx} {D : FluctuationData T F P ι J E} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}

namespace FluctuationData

/-- **The marked activity with a mean** `H̃(M)` of [WL] `sec:new-region`, `prop:collar-size`: the
activity of `M` formed with the mean `ã = μ + iμ'`, given as `(μ, μ')` (Core, `def:data-mean`),
and the tensor product of the marked factors of the groups of `𝔊(M)`. The operators are read on
the pairs of `M` only, as in `markedActivity`, so that the definition applies in the case (b).
The real outer fields enter through `D` and the mean. -/
def markedActivityWithMean (D : FluctuationData T F P ι J E) (K : FluctuationGeometry T ι J g.Idx)
    (c : FibrePairing F W) (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    (l : P) (a : (T → F) × (T → F)) (M : Finset G.Idx) :=
  activity g G (activityRestrict g G M
    (D.restrictParamTerm K (marksIn (K.markedCover g G) M) (PiTensorProduct.tprodL ℂ) c O l a)) M

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
/-- With the mean `0` the activity is that of [WL] `prop:marked-polymers`. -/
@[simp]
theorem markedActivityWithMean_zero (M : Finset G.Idx) :
    D.markedActivityWithMean K c O l 0 M = D.markedActivity K c O l M :=
  rfl

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
/-- The marked activity with a mean does not see the cut of the marked factors. -/
theorem markedActivityWithMean_cutMarks (hK : D.IsMarkedOn K) (a : (T → F) × (T → F))
    (M : Finset G.Idx) :
    D.cutMarks.markedActivityWithMean K c O l a M = D.markedActivityWithMean K c O l a M := by
  have h := paramTerm_cutMarks (D := D.restrictMarks (marksIn (K.markedCover g G) M))
    (K := K.restrictMarks _) (fun i ↦ hK i) (PiTensorProduct.tprodL ℂ) c O l a
  exact congrArg (fun f ↦ activity g G (activityRestrict g G M f) M) h

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  {ν : Seminorm ℝ F} {𝓛 : Set P} {γf CB cA CA κ E₀ εV t κ₁ δI Mb X : ℝ}

/-- **The shifted data** of [WL] `sec:new-region` (Core, `lem:data-mean`(ii)): the marked activity
with a real mean `μ` is the marked activity of the data shifted by `μ`, whose marked factors are
`Y_G(· - μ)`. The operators are those of the case (b) for `M`, in particular the background. -/
theorem markedActivityWithMean_eq_shift {μ : T → F} {M : Finset G.Idx}
    (hc : IsActivityTermConstants.{0} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K (D.shift μ) (PiTensorProduct.tprodL ℂ) ν 𝓛 κ E₀ εV t κ₁ δI Mb X
      cA CA)
    (hO : IsActivityOperatorsOn c K O M κ₁ 𝓛 γf (cA / Mb ^ 4) CB) (hl : l ∈ 𝓛) :
    D.markedActivityWithMean K c O l (μ, 0) M = (D.shift μ).markedActivity K c O l M := by
  obtain ⟨X', hS'⟩ := hS.exists_comapMarks (fun i : marksIn (K.markedCover g G) M ↦ i.val)
    (PiTensorProduct.tprodL ℂ)
  have hO' := hO.comapMarks (fun i : marksIn (K.markedCover g G) M ↦ i.val)
  have hD : (D.comapMarks fun i : marksIn (K.markedCover g G) M ↦ i.val).IsLocal
      (K.comapMarks fun i : marksIn (K.markedCover g G) M ↦ i.val).toDomainGeometry := by
    simpa only [comapMarks_shift, shift_shift, add_neg_cancel, shift_zero] using
      IsLocal.shift _ hS'.isData.isLocal (-μ)
  refine (activity_congr_of_eqOn_activityPolydisc (by linarith [hS.one_le_κ₁])
    (fun Z₀ h ↦ analyticOnNhd_activityRestrict_paramTerm_of_isFactorTermBoundedOn (a := 0)
      (fun 𝒟 B hB h ↦ hc.bound hS' hB rfl h.nonempty sdiff_disjoint (hO' _ h)
        (hS'.isActivityFactor_cutoffFactor 𝒟 B)) h hl) fun Z₀ h s hs ↦ ?_).symm
  rw [activityRestrict_of_isActivityPair h, activityRestrict_of_isActivityPair h]
  exact (paramTerm_mean_real _ c O hD hS'.isMarkedOn l μ Z₀ _
    ((hO' Z₀ h).condForm_mem_complexGaussianForms hγ
      ⟨CubeGrid.mapsTo_piecewise_activityPolydisc_compl Z₀ _ _ hs, hl⟩)).symm

end FluctuationData

/-- The number `ε^θ_M` of Core `lem:marked-activity` grows with the constant `ε_V` of the
potentials, so that the smallness condition at `ε^*_V` serves every `ε'_V ≤ ε^*_V`. -/
theorem markedActivityConstant_le_of_le {θ L Mb κ E₀ εV εV' cA ω : ℝ} (h : εV ≤ εV')
    (hc : 0 ≤ cA) :
    markedActivityConstant θ L Mb κ E₀ εV cA ω ≤ markedActivityConstant θ L Mb κ E₀ εV' cA ω := by
  have hD := _root_.CoreLean.PolymerGrid.D7_pos
  have hM : 0 ≤ Mb ^ 8 := Even.pow_nonneg (by decide) _
  have hL : 0 ≤ L ^ 4 := Even.pow_nonneg (by decide) _
  rw [markedActivityConstant_eq, markedActivityConstant_eq]
  gcongr

namespace MarkedWord

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  {U : Type*} [DecidableEq U] {w : MarkedWord g J U} {ν : Seminorm ℝ F} {𝓛 : Set P}

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [DecidableEq T] [Fintype ι]
  [Fintype J] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, FiniteDimensional ℂ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] in
/-- The tensor inputs of [WL] `prop:marked-size` contain those of `prop:collar-size`. -/
theorem TensorEstimates.groupEstimates {s : Finset J} {t κ₁ r r' e : ℝ} {B : U → ℝ}
    (h : w.TensorEstimates s K D ν 𝓛 t κ₁ r r' e B) : w.GroupEstimates s K D ν 𝓛 t κ₁ r r' B :=
  { h with
    markedCubes_subset := fun i ↦ (congrFun h.support_eq i).subset
    markedCubes_nonempty := fun i ↦ h.support_eq ▸ w.support_nonempty i }

/-- **[WL] `prop:collar-size`**, `eq:collar-size`, for the data of a fluctuation integral with a
mean `ã = a(λ)`, at an evaluation with the Core operators of the case (b) for `M`; the background
is a special case (`IsBackgroundActivityOperators.isActivityOperatorsOn`). With
`θ = C_m η_m² M_b⁴ ≤ 1`, `M_b` the side of the blocks, and `324 ε^θ_M ≤ 1` at a constant
`ε_* ≥ ε_V` and the threshold `4/3 t`, for every internally marked `M`

`‖H̃(M)‖ ≤ r(M)^{n(M)} e^{-(κ₁ - 3 - c_κ) #(G_M)} e^{-(κ/360) #(M)} Π_{W ∈ 𝔅(M)} B_W`,

where `r(M)` is `r = b_k/ε_H` if no member is touched and `r' = b_k/min(ε_H, r_α)` otherwise. The
bounds `hY` of the tensors are those of the factors without the shift, below the threshold `t` of
their cut-offs. No parity is used, so a single component without members gives `r` and not the
second order of `norm_markedActivity_le`.

The setting with the mean `h`, the operators `hO` and the bounds `hY` are hypotheses: for the
proposition of [WL] they are still to be proved at the pairs of the collar space (Core
`prop:inner-pairs`, [WL] `lem:tensor-size`, `lem:tensor-members`). -/
theorem norm_markedActivityWithMean_le {M : Finset G.Idx}
    {γf CB Cν cA CA Cm κ E₀ εV εs t δI Mb X ηm κ₁ r r' : ℝ} {B : U → ℝ}
    {a : P → (T → F) × (T → F)} (hc : IsMeanTermConstants.{0} c γf CB Cν cA CA Cm)
    (h : IsMeanActivitySetting K D (PiTensorProduct.tprodL ℂ) c ν 𝓛 κ E₀ εV t (4 * κ) δI Mb X
      cA CA ηm Cν a)
    (hO : IsActivityOperatorsOn c K O M (4 * κ) 𝓛 γf (cA / Mb ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ (4 * κ))
    (hθ : Cm * ηm ^ 2 * Mb ^ 4 ≤ 1) (hεs : εV ≤ εs)
    (hε : 324 * markedActivityConstant (Cm * ηm ^ 2 * Mb ^ 4) (G.side / g.side : ℕ) Mb κ E₀ εs cA
      (cutoffWeight cA Mb (4 / 3 * t)) ≤ 1)
    (hl : l ∈ 𝓛) (hM : IsInternallyMarked (K.markedCover g G) M) {s : Finset J}
    (hs : s = marksIn (K.markedCover g G) M) (hY : w.GroupEstimates s K D ν 𝓛 t κ₁ r r' B) :
    ‖D.markedActivityWithMean K c O l (a l) M‖ ≤
      (if w.touched s = ∅ then r else r') ^ w.componentCount s *
        Real.exp (-(κ₁ - 3 - supportCost (G.side / g.side) κ) * w.cubeCount s) *
        Real.exp (-(κ / 360) * #M) * ∏ u ∈ w.touched s, B u := by
  subst hs
  set s := marksIn (K.markedCover g G) M
  have hS := h.isActivitySetting hl
  have hε' := (mul_le_mul_of_nonneg_left (markedActivityConstant_le_of_le hεs hc.cA_pos.le)
    (by norm_num)).trans hε
  have hbound := hc.norm_activity_activityRestrict_restrictParamTerm_le_marked
    (m' := PiTensorProduct.tprodL ℂ) h.cutMarks hO hA
    (fun μ _ l hl A _ ↦ hY.norm_tprodL_cutMarks_le (h.cutoff_eq_zero ⟨_, hl⟩) hl A μ) hθ hε' hl
  have hr : 0 ≤ if w.touched s = ∅ then r else r' := by
    split_ifs
    exacts [hY.nonneg, hY.nonneg.trans hY.le]
  rw [← FluctuationData.markedActivityWithMean_cutMarks (D := D) hS.isMarkedOn]
  refine (hbound.trans (markedActivityBound_le_of_subset hY.markedCubes_subset
    hY.markedCubes_nonempty hM
    (_root_.CoreLean.PolymerGrid.kappa2_nonneg.trans hS.kappa2_le) (hθ.trans one_le_two)
    (mul_nonneg (by positivity) (prod_nonneg fun u _ ↦ hY.member_nonneg u)))).trans_eq ?_
  rw [show -(κ₁ - 3 - supportCost (G.side / g.side) κ) * (w.cubeCount s : ℝ) =
    -(κ₁ - 3) * w.cubeCount s + supportCost (G.side / g.side) κ * w.cubeCount s by ring,
    Real.exp_add]
  ring

end MarkedWord

end CoreLean.WilsonLoop
