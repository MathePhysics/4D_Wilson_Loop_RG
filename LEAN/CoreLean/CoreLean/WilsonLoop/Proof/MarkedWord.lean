module

public import CoreLean.WilsonLoop.Core.MarkedOddFactors
public import CoreLean.WilsonLoop.Core.VacuumActivityBound
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# The marked expansion of a word — [WL] `sec:marked-polymers`

## Main definitions

* `MarkedWord` records the components and touched members of the groups of one word.
* `Cubes.IsInternallyMarked` uses the links of [WL] `prop:marked-polymers`.
* `MarkedScales` gives the two sizes of the potentials and `eq:marked-data-conditions`.

## Main statements

* `MarkedWord.markedActivityBound_le` changes the decay in relative linear size to decay in
  the number of cubes, with the price of the support of [WL] `prop:marked-size`;
  `MarkedWord.markedActivityBound_le_of_subset` allows marked sets inside the supports.
* `MarkedScales.markedExpansion` applies the Core expansion to the tensor product of the marks.

## Implementation notes

We work with fluctuation data at one evaluation point. The mark index can be the parts of
`MarkedConstituent.groups`. The corresponding condition for the groups of a single term
constituent is `MarkedConstituent.IsMarked.isMarkedPolymer`. The Core allows links through sets
extending beyond the polymer. In a family these give the same graph on each member as internal
links.

For the expansion and activity estimates we use the level-zero instance of the common universe
of `IsActivityTermConstants.bound` for the finite bond, potential and group indices and their
parameter and tensor spaces, as in the application to the step. The fibre can be larger.

## References

[WL] `prop:marked-polymers`, `eq:support-counts`, `prop:marked-size`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace Cubes

variable {m : ℕ} {ι : Type*} [Fintype ι] {D : ι → Finset (Fin 4 → ZMod m)}
  {M : Finset (Fin 4 → ZMod m)}

/-- The links in [WL] `prop:marked-polymers` run through the groups of `𝔊(M)` alone. -/
def IsInternallyMarked (D : ι → Finset (Fin 4 → ZMod m)) (M : Finset (Fin 4 → ZMod m)) : Prop :=
  IsMarkedPolymer (fun i : marksIn D M ↦ D i) M

/-- **The internal links are all the links** when every set `D_G` with a cube in `M` lies in `M`:
the links through the other sets do not join cubes of `M`. -/
theorem isInternallyMarked_iff (h : ∀ x, (D x ∩ M).Nonempty → D x ⊆ M) :
    IsInternallyMarked D M ↔ IsMarkedPolymer D M := by
  have eq : (linkGraph (fun i : marksIn D M ↦ D i)).induce (M : Set _) =
      (linkGraph D).induce (M : Set _) := by
    ext a b
    simp only [SimpleGraph.induce_adj, linkGraph, SimpleGraph.sup_adj, SimpleGraph.fromSets_adj]
    exact or_congr Iff.rfl (and_congr Iff.rfl
      ⟨fun ⟨j, ha, hb⟩ ↦ ⟨j, ha, hb⟩, fun ⟨j, ha, hb⟩ ↦
        ⟨⟨j, mem_marksIn.2 (h j ⟨a, mem_inter.2 ⟨ha, a.2⟩⟩)⟩, ha, hb⟩⟩)
  rw [IsInternallyMarked, IsMarkedPolymer, IsMarkedPolymer, eq]
  exact and_congr Iff.rfl ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, mem_marksIn.2 hi⟩, hi⟩⟩

/-- Every member of a Core family has the internal links of [WL] `prop:marked-polymers`. -/
theorem IsMarkedFamily.isInternallyMarked {𝔐} (h : IsMarkedFamily D 𝔐) (hM : M ∈ 𝔐) :
    IsInternallyMarked D M :=
  (isInternallyMarked_iff fun _ ↦ h.subset_of_inter_nonempty hM).2 (h.isMarkedPolymer M hM)

end Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {𝔊 U : Type*}

/-- The data from [WL] `lem:word-expansion` read by `prop:marked-size`. Distinct groups
touch disjoint families of members because a common member links the components. -/
structure MarkedWord (g : CubeGrid n) (𝔊 U : Type*) where
  /-- The components `Y ∈ G` of the word group `G`. -/
  parts : 𝔊 → Finset (Finset g.Idx)
  /-- The members `𝔅(G)` touched by the components of `G`. -/
  members : 𝔊 → Finset U
  /-- Every group `G ∈ 𝔊` contains at least one component `Y`. -/
  nonempty : ∀ i, (parts i).Nonempty
  /-- Each `Y ∈ G` contains at least one cube of `π_k`. -/
  cubes_nonempty : ∀ i, ∀ Y ∈ parts i, Y.Nonempty
  /-- Distinct groups `G, G′` have disjoint sets `𝔅(G), 𝔅(G′)`. -/
  disjoint : Pairwise (fun i j ↦ Disjoint (members i) (members j))

namespace MarkedWord

open Cubes

variable (w : MarkedWord g 𝔊 U) (s : Finset 𝔊)

/-- The fine cubes of a group, before taking the neighbours in [WL] `prop:marked-polymers`. -/
def cubes (i : 𝔊) : Finset g.Idx := (w.parts i).sup id

/-- The supports `D_G` on the fine grid in [WL] `prop:marked-polymers`. -/
def support (i : 𝔊) : Finset g.Idx := enlarge (w.cubes i)

/-- The support on the coarse grid is the one used in term validity. -/
@[simp] theorem cover_support (G : CubeGrid n) (i : 𝔊) :
    CubeGrid.cover g G (w.support i) = CubeGrid.markCover g G (w.parts i) := rfl

/-- The sum of the union sizes over `s = 𝔊(M)`. For disjoint components within each
group this equals `#(G_M)` of [WL] `prop:marked-size`. -/
def cubeCount : ℕ := ∑ i ∈ s, #(w.cubes i)

/-- The number `n(M)` of [WL] `prop:marked-size`. -/
def componentCount : ℕ := ∑ i ∈ s, #(w.parts i)

/-- The touched members `𝔅(M)` of [WL] `prop:marked-size`. -/
def touched [DecidableEq U] : Finset U := s.biUnion w.members

variable {w s} {T ι : Type*} {K : FluctuationGeometry T ι 𝔊 g.Idx}

omit [NeZero n] in
/-- **The product of the group bounds** in [WL] `prop:marked-size` and `prop:collar-size`:
numbers `X i` below the group bounds of `lem:tensor-size` and `lem:tensor-members` have a
product at most the bound of the word. A touched member belongs to one group, so it is charged
once, and `r ≤ r'` allows the radius of the members in every group as soon as one member is
touched. -/
theorem prod_groupBound_le [DecidableEq U] {X : 𝔊 → ℝ} {κ₁ r r' : ℝ} {B : U → ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ r') (hB : ∀ u, 0 ≤ B u) (h0 : ∀ i ∈ s, 0 ≤ X i)
    (hX : ∀ i ∈ s, X i ≤ (if w.members i = ∅ then r else r') ^ #(w.parts i) *
      Real.exp (-(κ₁ - 3) * #(w.cubes i)) * ∏ u ∈ w.members i, B u) :
    ∏ i ∈ s, X i ≤
      (if w.touched s = ∅ then r else r') ^ w.componentCount s *
        Real.exp (-(κ₁ - 3) * w.cubeCount s) * ∏ u ∈ w.touched s, B u := by
  have hd : (s : Set 𝔊).PairwiseDisjoint w.members := fun _ _ _ _ hij ↦ w.disjoint hij
  rw [componentCount, cubeCount, Nat.cast_sum, mul_sum, Real.exp_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib, touched, prod_biUnion hd, ← prod_mul_distrib]
  refine prod_le_prod₀ h0 fun i hi ↦ (hX i hi).trans ?_
  have hb := prod_nonneg (s := w.members i) (fun u _ ↦ hB u)
  have hle : (if w.members i = ∅ then r else r') ≤ if s.biUnion w.members = ∅ then r else r' := by
    by_cases hs : s.biUnion w.members = ∅
    · rw [ite_eq_left hs, ite_eq_left (subset_empty.1 (hs ▸ subset_biUnion_of_mem w.members hi))]
    · rw [ite_eq_right hs]
      split_ifs
      exacts [hr', le_rfl]
  have h0 : 0 ≤ if w.members i = ∅ then r else r' := by
    split_ifs
    exacts [hr, hr.trans hr']
  gcongr

/-- The supports `D_G` are nonempty. -/
theorem support_nonempty (w : MarkedWord g 𝔊 U) (i : 𝔊) : (w.support i).Nonempty := by
  obtain ⟨Y, hY⟩ := w.nonempty i
  obtain ⟨a, ha⟩ := w.cubes_nonempty i Y hY
  exact ⟨a, subset_enlarge _ (le_sup (f := id) hY ha)⟩

/-- **The counts of the support for marked sets inside the `D_G`**, such as `D_G ∩ Λ_{k+1}` in
[WL] `sec:new-region`. A part of `D_G` can have more components than `G`, so the components are
counted by their cubes; the cubes of the centre lie within four layers of those of the groups. -/
theorem support_counts_of_subset (hK : ∀ i, K.markedCubes i ⊆ w.support i) (G : CubeGrid n)
    (s : Finset 𝔊) :
    #(components (K.markedUnion s)) ≤ 81 * w.cubeCount s ∧
      #(K.markedCentre g G s) ≤ 6561 * w.cubeCount s := by
  let A := s.biUnion w.cubes
  have hA : #A ≤ w.cubeCount s := card_biUnion_le
  have hsub : K.markedUnion s ⊆ enlargeIter 1 A := by
    rw [FluctuationGeometry.markedUnion, enlargeIter_biUnion]
    simp only [enlargeIter_one]
    exact biUnion_mono fun i _ ↦ hK i
  refine ⟨(card_components_le_card _).trans ((card_le_card hsub).trans
    ((card_enlargeIter_le_two_mul_add_one 1 A).trans (Nat.mul_le_mul_left 81 hA))), ?_⟩
  rw [FluctuationGeometry.markedCentre, CubeGrid.activityCentre]
  refine card_image_le.trans ((card_le_card (enlargeIter_mono hsub 3)).trans ?_)
  rw [enlargeIter_enlargeIter]
  exact (card_enlargeIter_le_two_mul_add_one 4 A).trans (Nat.mul_le_mul_left 6561 hA)

/-- **[WL] `eq:support-counts`**, for the full supports `D_G`: count the connected enlargements
of individual cubes. The count of the centre is that of `support_counts_of_subset`. -/
theorem support_counts (hK : K.markedCubes = w.support) (G : CubeGrid n) (s : Finset 𝔊) :
    #(components (K.markedUnion s)) ≤ w.cubeCount s ∧
      #(K.markedCentre g G s) ≤ 194481 * w.cubeCount s := by
  refine ⟨?_, (support_counts_of_subset (fun i ↦ (congrFun hK i).subset) G s).2.trans
    (Nat.mul_le_mul_right _ (by norm_num))⟩
  let A := s.biUnion w.cubes
  have hA : #A ≤ w.cubeCount s := card_biUnion_le
  have eq : K.markedUnion s = enlargeIter 1 (A.biUnion fun c ↦ {c}) := by
    rw [biUnion_singleton_eq_self, FluctuationGeometry.markedUnion, hK, enlargeIter_biUnion]
    simp only [enlargeIter_one]
    rfl
  rw [eq, enlargeIter_biUnion]
  refine (card_components_biUnion_le _ _).trans ?_
  simpa only [card_components_of_isConn ((isConn_singleton _).enlargeIter 1),
    sum_const, smul_eq_mul, mul_one] using hA

/-- **[WL] `eq:marked-size-constants`**, the price of the support, including the allowance
for the mean in `prop:collar-size`. -/
def supportCost (L : ℕ) (κ : ℝ) : ℝ :=
  194481 * (3 * (L : ℝ) ^ 4 + 1 + κ / 4) + 15 * κ

variable [Fintype 𝔊] {M : Finset G.Idx}

/-- **The cubes of `M`** in [WL] `prop:marked-size`, for any nonempty marked sets. Every
component meets the centre. The centre need not lie in `M`. -/
theorem card_le_of_isInternallyMarked (hne : ∀ i, (K.markedCubes i).Nonempty)
    (hM : IsInternallyMarked (K.markedCover g G) M) :
    (#M : ℝ) ≤ 81 * #(K.markedCentre g G (marksIn (K.markedCover g G) M)) +
      324 * G.linSizeRel M (K.markedCentre g G (marksIn (K.markedCover g G) M)) := by
  let s := marksIn (K.markedCover g G) M
  have hmeet (C) (hC : C ∈ components M) : (C ∩ K.markedCentre g G s).Nonempty := by
    obtain ⟨a, ha⟩ := IsMarkedPolymer.inter_biUnion_marksIn_nonempty hM
      (fun i _ ↦ mem_marksIn.1 i.2) (fun i ↦ (hne i).image _) hC
    obtain ⟨haC, haD⟩ := mem_inter.1 ha
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 haD
    exact ⟨a, mem_inter.2 ⟨haC, CubeGrid.cover_mono
      ((FluctuationGeometry.markedCubes_subset_markedUnion i.2).trans
        (subset_enlargeIter 3 _)) hi⟩⟩
  exact (CubeGrid.card_le_linSizeRel_of_forall_components hmeet).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by norm_num)) _)

/-- **The geometric factor of [WL] `prop:marked-size` and `prop:collar-size`**, for nonempty
marked sets inside the supports `D_G` and a mean of cost `θ ≤ 2`. The relative decay pays for
`exp (-(κ / 360) * #M)`, and the price `supportCost` of the full supports also pays for the
additional components of `support_counts_of_subset`. -/
theorem markedActivityBound_le_of_subset (hK : ∀ i, K.markedCubes i ⊆ w.support i)
    (hne : ∀ i, (K.markedCubes i).Nonempty) (hM : IsInternallyMarked (K.markedCover g G) M)
    {κ θ X : ℝ} (hκ : 0 ≤ κ) (hθ : θ ≤ 2) (hX : 0 ≤ X) :
    K.markedActivityBound g G (marksIn (K.markedCover g G) M) θ κ X M ≤
      X * Real.exp (supportCost (G.side / g.side) κ *
        w.cubeCount (marksIn (K.markedCover g G) M)) * Real.exp (-(κ / 360) * #M) := by
  set s := marksIn (K.markedCover g G) M
  have hm := card_le_of_isInternallyMarked hne hM
  obtain ⟨hd, hc⟩ := support_counts_of_subset hK G s
  have hd' : (#(components (K.markedUnion s)) : ℝ) ≤ 81 * w.cubeCount s := by exact_mod_cast hd
  have hc' : (#(K.markedCentre g G s) : ℝ) ≤ 6561 * w.cubeCount s := by exact_mod_cast hc
  set L : ℝ := ((G.side / g.side : ℕ) : ℝ)
  rw [FluctuationGeometry.markedActivityBound, supportCost]
  simp only [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hX
  apply Real.exp_le_exp.mpr
  have hN : (0 : ℝ) ≤ w.cubeCount s := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hd' hκ, mul_le_mul_of_nonneg_left hm hκ,
    mul_le_mul_of_nonneg_left hc' hκ,
    mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 3 * L ^ 4 + 1),
    mul_le_mul_of_nonneg_right hθ (by positivity : 0 ≤ L ^ 4 * #(K.markedCentre g G s)),
    mul_nonneg hκ hN, mul_nonneg hκ (Nat.cast_nonneg (α := ℝ) #(K.markedCentre g G s)),
    mul_nonneg (by positivity : 0 ≤ L ^ 4) hN]

/-- **The geometric factor of [WL] `prop:marked-size`** for the full supports `D_G`. -/
theorem markedActivityBound_le (hK : K.markedCubes = w.support)
    (hM : IsInternallyMarked (K.markedCover g G) M) {κ θ X : ℝ}
    (hκ : 0 ≤ κ) (hθ : θ ≤ 2) (hX : 0 ≤ X) :
    K.markedActivityBound g G (marksIn (K.markedCover g G) M) θ κ X M ≤
      X * Real.exp (supportCost (G.side / g.side) κ *
        w.cubeCount (marksIn (K.markedCover g G) M)) * Real.exp (-(κ / 360) * #M) :=
  markedActivityBound_le_of_subset (fun i ↦ (congrFun hK i).subset)
    (fun i ↦ hK ▸ w.support_nonempty i) hM hκ hθ hX

end MarkedWord

/-- The input numbers for the potentials on `ℓ₀` in [WL] `sec:marked-polymers`.
The Core rate for activity estimates is `4κ`. The word rate is chosen separately. -/
structure MarkedScales where
  /-- The block size `M` in the bounds for the potentials. -/
  M : ℝ
  /-- The decay rate `κ` of the potentials. -/
  κ : ℝ
  /-- The constant `E₀` in the bound for the remainder of each potential. -/
  E₀ : ℝ
  /-- The constant `c_A` of Core `lem:activity-term`, with `γ₂ = c_A M⁻⁴`. -/
  cA : ℝ
  /-- The cutoff threshold `𝖙 = ϑ_k / g_k` in the fluctuation field. -/
  t : ℝ
  /-- The constant `C₁₀(κ, ᾱ₀)` of Core `prop:localised-action`. -/
  C₁₀ : ℝ
  /-- The exponent `q` of `M` in Core `prop:localised-action`. -/
  q : ℕ
  /-- The threshold `εᶠ = max (5ϑ_k / 3) (π C₁₂ ε_k)` of the step potentials. -/
  εf : ℝ
  /-- The larger bound for the `𝐑`-potentials divided by `E₀`, denoted by `ε_𝐑`. -/
  εR : ℝ

namespace MarkedScales

open _root_.CoreLean.PolymerGrid

variable (p : MarkedScales)

/-- The actual size of the potentials, [WL] `eq:marked-data-constant`. -/
def εV : ℝ := 2 * p.C₁₀ * p.εf * p.M ^ p.q + p.εR

/-- The larger size used in the parity argument, [WL] `eq:marked-data-ceiling`. -/
def ceiling (L : ℕ) : ℝ :=
  p.cA / (2 ^ 12 * 81 * (L : ℝ) ^ 4 * D7 *
    Real.exp (15 * p.κ + 3 * 2 ^ 9 + p.cA * p.E₀ / p.M ^ 8) * p.M ^ 8)

/-- **[WL] `eq:marked-data-conditions`**. Here `cutoffWeight` uses `r = t / 2`. -/
structure DataConditions (L : ℕ) : Prop where
  /-- The remainder `ε_𝐑` is at most `C₁₀ εᶠ M^q`. -/
  remainder : p.εR ≤ p.C₁₀ * p.εf * p.M ^ p.q
  /-- The ceiling `ε*_V` dominates `9 C₁₀ εᶠ M^q`. -/
  small : 9 * p.C₁₀ * p.εf * p.M ^ p.q ≤ p.ceiling L
  /-- The vacuum activity sum at `ε⁰_V` satisfies `2¹¹ ε_𝖧 ≤ exp (−5κ)`. -/
  vacuum : 2 ^ 11 * activitySumConstant 377 L p.M p.κ p.E₀ p.εV p.cA
    (cutoffWeight p.cA p.M p.t) ≤ Real.exp (-5 * p.κ)
  /-- The cutoff weight `exp (−γ₂ 𝖙² / 8)` pays for `2¹² (LM)⁴ exp (390κ + 96)`. -/
  tail : 2 ^ 12 * ((L : ℝ) * p.M) ^ 4 * Real.exp (390 * p.κ + 96) *
    cutoffWeight p.cA p.M p.t ≤ 1

variable {p} {L : ℕ}

/-- **[WL] `eq:marked-data-size`**, in the form used to bound the inverse Schwarz radius. -/
theorem DataConditions.three_mul_le (h : p.DataConditions L) :
    3 * p.εV ≤ 9 * p.C₁₀ * p.εf * p.M ^ p.q ∧
      9 * p.C₁₀ * p.εf * p.M ^ p.q ≤ p.ceiling L := by
  refine ⟨?_, h.small⟩
  unfold εV
  linarith [h.remainder]

/-- The smallness needed by Core `lem:marked-activity` at the ceiling. The proof also
covers the cost `θ ≤ 2` of [WL] `prop:collar-size`. -/
theorem DataConditions.marked_le (h : p.DataConditions L) (hL : 0 < L) (hc : 0 < p.cA)
    (hM : 0 < p.M) {θ : ℝ} (hθ : θ ≤ 2) :
    324 * markedActivityConstant θ L p.M p.κ p.E₀ (p.ceiling L) p.cA
      (cutoffWeight p.cA p.M p.t) ≤ 1 := by
  have hD := D7_pos
  have hw : 0 < cutoffWeight p.cA p.M p.t := cutoffWeight_pos
  have he : 0 < p.ceiling L := by unfold ceiling; positivity
  refine (mul_le_mul_of_nonneg_left
    (markedActivityConstant_mono_left _ _ _ _ _ _ _ he.le hc.le hw.le hθ) (by norm_num)).trans ?_
  dsimp only
  rw [markedActivityConstant_eq, show 390 * p.κ + 32 + 32 * 2 = 390 * p.κ + 96 by ring]
  have eq : 4 * (L : ℝ) ^ 4 * D7 *
      Real.exp (15 * p.κ + 3 * 2 ^ 9 + p.cA * p.E₀ / p.M ^ 8) *
      (p.M ^ 8 * p.ceiling L / p.cA) = 4 / (2 ^ 12 * 81) := by
    unfold ceiling
    field_simp
  rw [show 15 * p.κ + 2 ^ 9 + 2 ^ 9 * 2 = 15 * p.κ + 3 * 2 ^ 9 by ring, eq]
  linarith only [h.tail]

end MarkedScales

open Cubes _root_.CoreLean.PolymerGrid

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι J P : Type} {E : J → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype J]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] {K : FluctuationGeometry T ι J g.Idx}
  {D : FluctuationData T F P ι J E} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}

/-- **The marked activity** of [WL] `prop:marked-polymers`. Restrict the operators to
the pairs read by the activity so the same definition applies in case (b). -/
def FluctuationData.markedActivity (D : FluctuationData T F P ι J E)
    (K : FluctuationGeometry T ι J g.Idx) (c : FibrePairing F W)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P) (M : Finset G.Idx) :
    PiTensorProduct ℂ (fun i : marksIn (K.markedCover g G) M ↦ E i) :=
  activity g G (activityRestrict g G M
    (D.restrictParamTerm K (marksIn (K.markedCover g G) M) (PiTensorProduct.tprodL ℂ) c O l 0)) M

open scoped Classical in
/-- **[WL] `eq:marked-expansion`** at the background, including the empty word. The third
condition gives the vacuum bound and hence the absolute convergence results in `VacuumBound`. -/
theorem MarkedScales.markedExpansion [DecidableEq J] {p : MarkedScales}
    {γf CB CA δI X : ℝ} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}
    (h : IsFluctuationIdentitySetting c γf CB p.cA CA K D (PiTensorProduct.tprodL ℂ)
      ν 𝓛 p.κ p.E₀ p.εV p.t (4 * p.κ) δI p.M X O Γ Tr l (univ : Finset G.Idx))
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ)) (hp : p.DataConditions (G.side / g.side)) :
    D.vacuumIntegral Γ l ≠ 0 ∧
    (D.vacuumIntegral Γ l)⁻¹ • D.integral (PiTensorProduct.tprodL ℂ) Γ l =
      ∑ 𝔐 with IsMarkedFamily (K.markedCover g G) 𝔐,
        Qm (polymersMeeting (univ : Finset G.Idx))
          (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct
            (PiTensorProduct.tprodL ℂ (E := E))).glueAlong
            (marksIn (K.markedCover g G)) 𝔐 fun M ↦
            Complex.exp (-Psi (polymersMeeting (univ : Finset G.Idx))
              (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M) • D.markedActivity K c O l M := by
  have hv := h.isActivityTermConstants.isVacuumBounded_vacuumActivity h.toIsActivitySetting
    h.isBackgroundActivityOperators hA hp.vacuum h.param_mem
    (Ps := polymersMeeting (univ : Finset G.Idx)) (fun _ ↦ isConn_of_mem_polymersMeeting)
  refine ⟨h.vacuumIntegral_ne_zero hA.kappaVac_le hv, ?_⟩
  rw [h.inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct hA.kappaVac_le hv]
  refine sum_congr rfl fun 𝔐 _ ↦ ?_
  congr 2
  funext M
  congr 1
  obtain ⟨_, hs⟩ := h.toIsActivitySetting.exists_comapMarks
    (fun i : marksIn (K.markedCover g G) M ↦ i.val) (PiTensorProduct.tprodL ℂ)
  exact (h.isActivityTermConstants.activity_activityRestrict_paramTerm_eq_activity hs
    (h.isBackgroundActivityOperators.comapMarks Subtype.val) h.param_mem).symm

end CoreLean.WilsonLoop
