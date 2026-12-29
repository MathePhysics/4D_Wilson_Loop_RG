module

public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.RelativeFactor
public import CoreLean.WilsonLoop.Core.StepComponentCubes
public import CoreLean.WilsonLoop.Core.StepOldDensity

/-!
# The growth of the costs of a component at a step

The exponents `𝖪`, `𝖡`, and `𝖤` of the relative factor of a component `𝒳` of a new term of a step are at most the sums of those
of the components of `Z_n` in `𝒳` and numbers which are proportional to the number of the cubes of `𝗋_{n+1}` in `𝒳` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-relative-factor`).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.exists_oldIn_of_mem`: a site of `𝒳` in `Z_n` lies in a component of `Z_n` in `𝒳`.
* `CoreLean.WilsonLoop.CoreTerm.numbersCost_step_le`: the numbers.
* `CoreLean.WilsonLoop.CoreTerm.boundaryCost_step_le`: the boundary terms.
* `CoreLean.WilsonLoop.CoreTerm.cellCost_step_le`: the regular sums and the `𝐑`-terms of the cells.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

/-- A sum of nonnegative numbers over a set which is covered by a family of sets. -/
theorem sum_le_sum_sum_of_cover {α ι : Type*} {s : Finset α} {u : Finset ι} {s' : ι → Finset α} {F : α → ℝ} (hF : ∀ x, 0 ≤ F x)
    (h : ∀ x ∈ s, ∃ i ∈ u, x ∈ s' i) : ∑ x ∈ s, F x ≤ ∑ i ∈ u, ∑ x ∈ s' i, F x := by
  classical
  calc ∑ x ∈ s, F x ≤ ∑ x ∈ s, ∑ i ∈ u, if x ∈ s' i then F x else 0 := sum_le_sum fun x hx ↦ by
        obtain ⟨i, hi, hxi⟩ := h x hx
        refine le_trans (le_of_eq (ite_eq_left hxi).symm) (single_le_sum (f := fun i ↦ if x ∈ s' i then F x else 0) (fun j _ ↦ ?_) hi)
        split_ifs
        exacts [hF x, le_rfl]
    _ = ∑ i ∈ u, ∑ x ∈ s, if x ∈ s' i then F x else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun i _ ↦ by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (mem_filter.1 hx).2) fun x _ _ ↦ hF x

namespace CoreTerm

open DensityTerm.ComponentForm Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)} {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
  {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}

/-- **A site of a component `𝒳` in `Z_n` lies in a component of `Z_n` in `𝒳`.** -/
theorem exists_oldIn_of_mem {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {x : Site C.size}
    (hx : x ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) (hxZ : x ∈ t.label.Z n) :
    ∃ Z : OldIn T Ω R Λ X, x ∈ (C.pi n t.label.ord_le).unionSites Z.1.1 := by
  have h1 := compAt_mem_largeComponents hxZ
  have h2 : x ∈ (C.pi n t.label.ord_le).unionSites (t.label.compAt x) := mem_unionSites_compAt hxZ
  have h3 := (stepComp_inl T (Ω := Ω) (R := R) (Λ := Λ) (X := ⟨_, h1⟩) h2).trans (compAt_eq_of_mem hX hx)
  exact ⟨⟨⟨_, h1⟩, h3⟩, h2⟩

variable (c) in
/-- The number of a cube of an old order is not changed by a step. -/
theorem constantAt_stepNewTerm (g : ℕ → ℝ) (op : ℕ → ROperationParams) (γr : ℝ) (j : Fin n) (q : (C.s (j + 1) (t.label.succ_le_k j)).Idx) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).constantAt c g op γr j.castSucc q = t.constantAt c g op γr j q := by
  have h1 : (stepLabel T Ω R Λ).Ω ((j : ℕ) + 1) = t.label.Ω (j + 1) := step_Ω_of_ne _ _ (by have := j.2; omega)
  have h2 : (stepLabel T Ω R Λ).Λ ((j : ℕ) + 1) = t.label.Λ (j + 1) := step_Λ_of_ne _ _ (by have := j.2; omega)
  unfold constantAt
  dsimp only
  rw [show (stepNewTerm hΛ w F hF 𝒜 S hS).label.Ω ((j.castSucc : ℕ) + 1) = t.label.Ω (j + 1) from h1,
    show (stepNewTerm hΛ w F hF 𝒜 S hS).label.Λ ((j.castSucc : ℕ) + 1) = t.label.Λ (j + 1) from h2]
  rfl

/-- The cubes of `𝗋_{n+1}` which meet a component are its cubes. -/
theorem rCubes_component {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {S : Finset (Site C.size)}
    (hS : S ⊆ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) : rCubes hk S ⊆ compCubes (.ofCascade Ω R Λ) T.hLR X := fun Q hQ ↦ by
  obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_filter.1 hQ).2
  have h1 := hS hxS
  rw [← unionSites_compCubes hX, mem_unionSites] at h1
  rwa [mem_singleton.1 (mem_unionSites.1 hx)] at h1

/-- **The growth of `𝖡` at a step** (Core, the proof of `lem:step-relative-factor`, "The boundary terms"). -/
theorem boundaryCost_step_le (hB : 0 ≤ c.B₀) (X : (stepLabel T Ω R Λ).largeComponents) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).boundaryCost c ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) ≤
      ∑ Z : OldIn T Ω R Λ X.1, t.boundaryCost c ((C.pi n t.label.ord_le).unionSites Z.1.1) +
        2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ * ((C.R (n + 1) : ℝ) ^ 4 * (5 ^ 4 * #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) : ℕ)) := by
  classical
  have hc : (0 : ℝ) ≤ 2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ := by
    have : (0 : ℝ) ≤ PolymerGrid.D7 := PolymerGrid.D7_pos.le
    positivity
  unfold boundaryCost
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Fin.sum_univ_castSucc, sum_comm]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by positivity))
  · rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hZ : (stepLabel T Ω R Λ).Z ((j : ℕ) + 1) = t.label.Z (j + 1) := step_Z_of_ne _ _ (by have := j.2; omega)
    rw [← Nat.cast_sum]
    refine Nat.cast_le.2 ((card_le_card fun Q hQ ↦ ?_).trans card_biUnion_le)
    obtain ⟨Q', hQ', hn⟩ := mem_enlargeIter.1 hQ
    obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_filter.1 hQ').2
    obtain ⟨h1, h2⟩ := mem_inter.1 hxS
    have h1' : x ∈ t.label.Z (j + 1) := hZ ▸ h1
    obtain ⟨Z, hZx⟩ := exists_oldIn_of_mem X.2 h2 (t.label.Z_mono j.2 h1')
    exact mem_biUnion.2 ⟨Z, mem_univ _, mem_enlargeIter.2 ⟨Q', mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, mem_inter.2 ⟨h1', hZx⟩⟩⟩, hn⟩⟩
  · exact (card_le_card (enlargeIter_mono (rCubes_component X.2 inter_subset_right) 2)).trans (card_enlargeIter_le_two_mul_add_one 2 _)

/-- The number of the points of a lattice in the blocks of the cubes of `𝗋_{n+1}`. -/
theorem card_pointsIn_rUnion {j : ℕ} (hj : j ≤ C.k) (hjn : j ≤ n + 1) (Y : Finset (C.r (n + 1) hk).Idx) :
    #((C.cells j hj).pointsIn ((C.r (n + 1) hk).unionSites Y)) = #Y * (C.L ^ (n + 1 - j) * (C.M * C.R (n + 1))) ^ 4 := by
  have h1 : (C.cells j hj).side ∣ (C.r (n + 1) hk).side := (Scales.cells_side_dvd_cells hj hk hjn).trans (C.cells_side_dvd_r hk)
  rw [card_pointsIn_unionSites h1]
  congr 2
  rw [C.r_side, Scales.cells_side]
  refine Nat.div_eq_of_eq_mul_left (pow_pos C.L_pos j) ?_
  rw [show C.L ^ (n + 1) = C.L ^ (n + 1 - j) * C.L ^ j by rw [← pow_add, Nat.sub_add_cancel hjn]]
  ring

/-- **The growth of `𝖪` at a step** (Core, the proof of `lem:step-relative-factor`, "The numbers"), for a bound `b` of the numbers of the step per point
(`eq:step-numbers-bound`). -/
theorem numbersCost_step_le {g : ℕ → ℝ} {op : ℕ → ROperationParams} {γr b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ (q : (C.s (n + 1) hk).Idx) (Ω' Λ' : Finset (Site C.size)), |stepNumber c g γr hk q Ω' Λ' - stepNumber c g γr hk q univ univ| ≤
      b * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q))) (X : (stepLabel T Ω R Λ).largeComponents) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).numbersCost c g op γr ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) ≤
      ∑ Z : OldIn T Ω R Λ X.1, t.numbersCost c g op γr ((C.pi n t.label.ord_le).unionSites Z.1.1) +
        b * (3 ^ 4 * #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.M * C.R (n + 1)) ^ 4 : ℕ) := by
  classical
  set 𝒳 := (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 with h𝒳
  unfold numbersCost
  rw [Fin.sum_univ_castSucc, sum_comm]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) ?_
  · -- the pairs of the old orders
    have hZ : (stepLabel T Ω R Λ).Z ((j : ℕ) + 1) = t.label.Z (j + 1) := step_Z_of_ne _ _ (by have := j.2; omega)
    have h1 : ∀ q : (C.s (j + 1) (t.label.succ_le_k j)).Idx,
        |(stepNewTerm hΛ w F hF 𝒜 S hS).constantAt c g op γr j.castSucc q - stepNumber c g γr (t.label.succ_le_k j) q univ univ| =
          |t.constantAt c g op γr j q - stepNumber c g γr (t.label.succ_le_k j) q univ univ| := fun q ↦ by rw [constantAt_stepNewTerm c g op γr j q]
    refine (le_of_eq (sum_congr rfl fun q _ ↦ h1 q)).trans (sum_le_sum_sum_of_cover (fun q ↦ abs_nonneg _) fun q hq ↦ ?_)
    obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
    obtain ⟨h2, h3⟩ := mem_inter.1 hxS
    have h2' : x ∈ t.label.Z (j + 1) := hZ ▸ h2
    obtain ⟨Z, hZx⟩ := exists_oldIn_of_mem X.2 h3 (t.label.Z_mono j.2 h2')
    exact ⟨Z, mem_univ _, mem_filter.2 ⟨mem_univ _, not_disjoint_iff.2 ⟨x, hx, mem_inter.2 ⟨h2', hZx⟩⟩⟩⟩
  · -- the pairs of the new order
    have h1 : ∀ q : (C.s (n + 1) hk).Idx, |(stepNewTerm hΛ w F hF 𝒜 S hS).constantAt c g op γr (Fin.last n) q - stepNumber c g γr hk q univ univ| ≤
        b * #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)) := fun q ↦ by
      have h2 : (stepNewTerm hΛ w F hF 𝒜 S hS).label.relicsAt (((Fin.last n : Fin (n + 1)) : ℕ) + 1) = ∅ := relicsAt_step (.ofCascade Ω R Λ) T.hLR
      unfold constantAt
      dsimp only
      rw [h2, filter_empty, sum_empty, sub_zero]
      exact hb q _ _
    refine (sum_le_sum fun q _ ↦ h1 q).trans ?_
    rw [← mul_sum, ← Nat.cast_sum]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) hb0
    -- the points of the cubes near the component
    have hdvd : (C.cells (n + 1) hk).side ∣ (C.s (n + 1) hk).side :=
      ⟨C.L * C.M₂ * C.R (n + 1), by rw [C.s_side, Scales.cells_side, mul_comm]⟩
    set Fs := univ.filter fun q : (C.s (n + 1) hk).Idx ↦
      ¬ Disjoint ((C.s (n + 1) hk).unionSites (enlarge {q})) ((stepNewTerm hΛ w F hF 𝒜 S hS).label.Z (n + 1) ∩ 𝒳) with hFs
    have h3 : ∑ q ∈ Fs, #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).sites q)) = #((C.cells (n + 1) hk).pointsIn ((C.s (n + 1) hk).unionSites Fs)) := by
      rw [card_pointsIn_unionSites hdvd, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← unionSites_singleton, card_pointsIn_unionSites hdvd, card_singleton, one_mul]
    have h4 : (C.s (n + 1) hk).unionSites Fs ⊆ (C.r (n + 1) hk).unionSites (enlarge (compCubes (.ofCascade Ω R Λ) T.hLR X.1)) := fun x hx ↦ by
      obtain ⟨y, hy, hyX⟩ := not_disjoint_iff.1 (mem_filter.1 (mem_unionSites.1 hx)).2
      have hy2 := (mem_inter.1 hyX).2
      rw [h𝒳, ← unionSites_compCubes X.2, mem_unionSites] at hy2
      obtain ⟨q, hq, hqy⟩ := mem_enlarge.1 (mem_unionSites.1 hy)
      rw [mem_singleton.1 hq] at hqy
      refine mem_unionSites.2 (mem_enlarge.2 ⟨_, hy2, ?_⟩)
      have h5 := (Touch.parent (C.s_side_dvd_r hk) hqy).symm
      rwa [parent_cubeOf (C.s_side_dvd_r hk), parent_cubeOf (C.s_side_dvd_r hk)] at h5
    refine (le_of_eq h3).trans ((card_le_card (pointsIn_mono h4)).trans ?_)
    rw [card_pointsIn_rUnion hk le_rfl, Nat.sub_self, pow_zero, one_mul]
    exact Nat.mul_le_mul_right _ (card_enlargeIter_le_two_mul_add_one 1 _)

/-- A union of cubes of a coarser grid contains a site of a cell exactly when it contains the centre of the cell. -/
theorem mem_iff_centre_mem_of_cell {j : ℕ} {hj : j ≤ C.k} {𝒢 : CubeGrid C.size} (hd : (C.cells j hj).side ∣ 𝒢.side) {U : Finset (Site C.size)} (hU : 𝒢.IsUnion U)
    {z : (C.cells j hj).Idx} {x : Site C.size} (hx : x ∈ (C.cells j hj).unionSites {z}) : x ∈ U ↔ (C.cells j hj).centre z ∈ U := by
  rw [hU.mem_iff_centre x, hU.mem_iff_centre ((C.cells j hj).centre z), ← parent_cubeOf hd x, mem_singleton.1 (mem_unionSites.1 hx), cubeOf_centre_eq_parent hd]

/-- The points of the layers of the old orders whose cells meet a component `𝒳` belong to the components of `Z_n` in `𝒳`, up to the points of the layer `n` in
`𝒳` (Core, the proof of `lem:step-relative-factor`, "The regular sums"). -/
theorem layerCount_step_le (X : (stepLabel T Ω R Λ).largeComponents) (j : Fin n) (A : Finset (Site C.size)) [Decidable ((j : ℕ) + 1 = n ∧ ¬ Disjoint A (t.label.Λ n))] :
    (stepNewTerm hΛ w F hF 𝒜 S hS).layerCount (j + 1) (t.label.succ_le_k j) ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 ∩ A) ≤
      ∑ Z : OldIn T Ω R Λ X.1, t.layerCount (j + 1) (t.label.succ_le_k j) ((C.pi n t.label.ord_le).unionSites Z.1.1 ∩ A) +
        if (j : ℕ) + 1 = n ∧ ¬ Disjoint A (t.label.Λ n) then #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4 else 0 := by
  classical
  set 𝒳 := (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 with h𝒳
  have hΩ : (stepLabel T Ω R Λ).Ω ((j : ℕ) + 1) = t.label.Ω (j + 1) := step_Ω_of_ne _ _ (by have := j.2; omega)
  -- a point with a site of its cell in a component of `Z_n`
  have key : ∀ z ∈ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn ((stepLabel T Ω R Λ).Ω ((j : ℕ) + 1) \ (stepLabel T Ω R Λ).Ω ((j : ℕ) + 1 + 1)),
      ∀ x ∈ (C.cells (j + 1) (t.label.succ_le_k j)).unionSites {z}, x ∈ 𝒳 ∩ A → x ∈ t.label.Z n →
      z ∈ univ.biUnion fun Z : OldIn T Ω R Λ X.1 ↦ ((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn (t.label.Ω (j + 1) \ t.label.Ω (j + 1 + 1))).filter fun z ↦
        ¬ Disjoint ((C.cells (j + 1) (t.label.succ_le_k j)).unionSites {z}) ((C.pi n t.label.ord_le).unionSites Z.1.1 ∩ A) := fun z hz x hx hxA hxZ ↦ by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 (mem_pointsIn.1 hz)
    obtain ⟨h3, h4⟩ := mem_inter.1 hxA
    obtain ⟨Z, hZx⟩ := exists_oldIn_of_mem X.2 h3 hxZ
    refine mem_biUnion.2 ⟨Z, mem_univ _, mem_filter.2 ⟨mem_pointsIn.2 (mem_sdiff.2 ⟨hΩ ▸ h1, fun h ↦ ?_⟩), not_disjoint_iff.2 ⟨x, hx, mem_inter.2 ⟨hZx, h4⟩⟩⟩⟩
    rcases Nat.lt_or_ge ((j : ℕ) + 1) n with hjn | hjn
    · exact h2 ((step_Ω_of_ne (ℓ := t.label) (.ofCascade Ω R Λ) T.hLR (by omega : (j : ℕ) + 1 + 1 ≠ n + 1)).symm ▸ h)
    · rw [t.label.Ω_of_lt _ (by omega)] at h
      exact notMem_empty _ h
  split_ifs with hcase
  · -- the layer `n`
    have hB : #((C.cells (j + 1) (t.label.succ_le_k j)).pointsIn 𝒳) = #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4 := by
      rw [h𝒳, ← unionSites_compCubes X.2, card_pointsIn_rUnion _ (by omega), hcase.1, Nat.add_sub_cancel_left, pow_one]
    rw [← hB]
    refine (card_le_card fun z hz ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hz2
    refine mem_union_right _ (mem_pointsIn.2 ?_)
    have hd : (C.cells (j + 1) (t.label.succ_le_k j)).side ∣ (C.r (n + 1) hk).side :=
      (Scales.cells_side_dvd_cells _ hk (by have := j.2; omega)).trans (C.cells_side_dvd_r hk)
    have hU : (C.r (n + 1) hk).IsUnion 𝒳 := by
      rw [h𝒳, ← unionSites_compCubes X.2]
      exact isUnion_unionSites _
    exact (mem_iff_centre_mem_of_cell hd hU hx).1 (mem_inter.1 hxA).1
  · -- the other layers
    rw [add_zero]
    refine (card_le_card fun z hz ↦ ?_).trans card_biUnion_le
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hz2
    refine key z hz1 x hx hxA (mem_compl.2 fun hxΛ ↦ ?_)
    rcases Nat.lt_or_ge ((j : ℕ) + 1) n with hjn | hjn
    · have h1 : t.label.Λ n ⊆ t.label.Ω (j + 1 + 1) := (t.label.Λ_anti (by omega)).trans (t.label.Λ_subset_Ω _)
      have h2 := (mem_iff_centre_mem_of_cell (C.cells_side_dvd_pi_succ (hjn.trans_le t.label.ord_le)) (t.label.isUnion_Ω (j + 1 + 1) hjn) hx).1 (h1 hxΛ)
      refine (mem_sdiff.1 (mem_pointsIn.1 hz1)).2 ?_
      exact (step_Ω_of_ne (ℓ := t.label) (.ofCascade Ω R Λ) T.hLR (by omega : (j : ℕ) + 1 + 1 ≠ n + 1)).symm ▸ h2
    · exact hcase ⟨by have := j.2; omega, not_disjoint_iff.2 ⟨x, (mem_inter.1 hxA).2, hxΛ⟩⟩

/-- One index of a finite sum at most is the last one. -/
theorem sum_ite_succ_eq_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) : ∑ j : Fin n, (if (j : ℕ) + 1 = n then B else 0) ≤ B := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left hB (Nat.cast_le_one.2 (card_le_one.2 fun i hi j hj ↦ Fin.ext ?_))
  have h1 := (mem_filter.1 hi).2
  have h2 := (mem_filter.1 hj).2
  omega

/-- The points of `Ω_{n+1}` whose cells meet a part of a component `𝒳`. -/
theorem layerCount_last_le (X : (stepLabel T Ω R Λ).largeComponents) (A : Finset (Site C.size)) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).layerCount (n + 1) hk ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 ∩ A) ≤
      #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4 := by
  have h1 : #((C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1)) =
      #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.M * C.R (n + 1)) ^ 4 := by
    rw [← unionSites_compCubes X.2, card_pointsIn_rUnion hk le_rfl, Nat.sub_self, pow_zero, one_mul]
  refine (card_le_card fun z hz ↦ ?_).trans (h1.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ C.L_pos) 4)))
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 (mem_filter.1 hz).2
  refine mem_pointsIn.2 ((mem_iff_centre_mem_of_cell (C.cells_side_dvd_r hk) ?_ hx).1 (mem_inter.1 hxA).1)
  rw [← unionSites_compCubes X.2]
  exact isUnion_unionSites _

/-- A site of `Ω_{n+1}` or of `Λ_n` does not lie in a set `Λ_l ∖ Λ_l^{∼-1}` with `l < n`. -/
theorem disjoint_collar {l : ℕ} (hl : l < n) :
    Disjoint (t.label.Λ l \ (C.r l (hl.le.trans t.label.ord_le)).shrinkSites (t.label.Λ l) 1) (t.label.Λ n) := by
  refine disjoint_left.2 fun x hx hxn ↦ (mem_sdiff.1 hx).2 ?_
  exact t.formation.isNested l hl (t.label.Λ_subset_Ω _ (t.label.Λ_anti hl hxn))

/-- No cell of a point of `Ω_{n+1}` meets a set `Λ_l ∖ Λ_l^{∼-1}` with `l ≤ n`. -/
theorem layerCount_last_collar (l : Fin n) (B : Finset (Site C.size)) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).layerCount (n + 1) hk
      (B ∩ (t.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t.label.Λ (l + 1)) 1)) = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz ↦ ?_)
  obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
  obtain ⟨x, hx, hxA⟩ := not_disjoint_iff.1 hz2
  have hΩ : (stepLabel T Ω R Λ).Ω (n + 1) = (C.r (n + 1) hk).unionSites (Ω : Finset _) := step_Ω_succ (.ofCascade Ω R Λ) T.hLR
  have h1 : (C.cells (n + 1) hk).centre z ∈ (C.r (n + 1) hk).unionSites (Ω : Finset _) := hΩ ▸ (mem_sdiff.1 (mem_pointsIn.1 hz1)).1
  have h2 := (mem_iff_centre_mem_of_cell (C.cells_side_dvd_r hk) (isUnion_unionSites _) hx).2 h1
  rw [← hΩ] at h2
  have h3 : x ∈ t.label.innerΛ n t.label.ord_le := step_Ω_succ_subset_innerΛ t.formation.isNested (.ofCascade Ω R Λ) T.hLR le_rfl h2
  have h4 := (mem_inter.1 hxA).2
  rcases (Nat.succ_le_of_lt l.2).lt_or_eq with hl | hl
  · exact disjoint_left.1 (disjoint_collar hl) h4 (shrinkSites_subset _ _ h3)
  · refine (mem_sdiff.1 h4).2 ?_
    have h5 : ∀ (i : ℕ) (hi : i ≤ C.k), i = n → x ∈ t.label.innerΛ i hi := fun i hi h ↦ by
      subst h
      exact h3
    exact h5 _ _ hl

/-- **The growth of `𝖤` at a step** (Core, the proof of `lem:step-relative-factor`, "The regular sums"), for a bound `CE` of the coefficients. -/
theorem cellCost_step_le {E₁ β' CE : ℝ} {ĝ : ℕ → ℝ} (hE₁ : 0 ≤ E₁)
    (hcoef : ∀ i ≤ n + 1, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ CE) (X : (stepLabel T Ω R Λ).largeComponents) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).cellCost c ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) E₁ β' ĝ ≤
      ∑ Z : OldIn T Ω R Λ X.1, t.cellCost c ((C.pi n t.label.ord_le).unionSites Z.1.1) E₁ β' ĝ +
        E₁ * (2 * (CE + 1) * (#(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4 : ℕ)) := by
  classical
  set t₁ := stepNewTerm hΛ w F hF 𝒜 S hS with ht₁
  set 𝒳 := (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1 with h𝒳
  set Bn : ℕ := #(compCubes (.ofCascade Ω R Λ) T.hLR X.1) * (C.L * (C.M * C.R (n + 1))) ^ 4 with hBn
  set co : ℕ → ℝ := fun i ↦ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) with hco
  set z : OldIn T Ω R Λ X.1 → Finset (Site C.size) := fun Z ↦ (C.pi n t.label.ord_le).unionSites Z.1.1 with hz
  set Cs : Fin n → Finset (Site C.size) := fun l ↦ t.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t.label.Λ (l + 1)) 1 with hCs
  have hB0 : (0 : ℝ) ≤ Bn := Nat.cast_nonneg _
  -- the counts of the old layers
  have h1 : ∀ (j : Fin n) (A : Finset (Site C.size)), (t₁.layerCount (j + 1) (t.label.succ_le_k j) (𝒳 ∩ A) : ℝ) ≤
      ∑ Z, (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z ∩ A) : ℝ) + if (j : ℕ) + 1 = n ∧ ¬ Disjoint A (t.label.Λ n) then (Bn : ℝ) else 0 := fun j A ↦ by
    have h := Nat.cast_le (α := ℝ).2 (layerCount_step_le (hΛ := hΛ) (w := w) (hF := hF) (𝒜 := 𝒜) (hS := hS) X j A)
    rwa [Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at h
  -- the first sum
  have hS1 : ∑ j : Fin (n + 1), co (j + 1) * (t₁.layerCount (j + 1) (t₁.label.succ_le_k j) 𝒳 : ℝ) ≤
      ∑ Z, ∑ j : Fin n, co (j + 1) * (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z) : ℝ) + 2 * CE * Bn := by
    have hCE : 0 ≤ CE := (hcoef 0 (Nat.zero_le _)).1.trans (hcoef 0 (Nat.zero_le _)).2
    rw [Fin.sum_univ_castSucc, sum_comm]
    have h2 : ∀ j : Fin n, co (j + 1) * (t₁.layerCount (j + 1) (t.label.succ_le_k j) 𝒳 : ℝ) ≤
        ∑ Z, co (j + 1) * (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z) : ℝ) + if (j : ℕ) + 1 = n then CE * Bn else 0 := fun j ↦ by
      have h3 := h1 j univ
      simp only [inter_univ] at h3
      obtain ⟨h4, h5⟩ := hcoef (j + 1) (by have := j.2; omega)
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left h3 h4).trans ?_
      rw [mul_add]
      refine add_le_add le_rfl ?_
      by_cases hj : (j : ℕ) + 1 = n
      · rw [ite_eq_left hj]
        refine mul_le_mul h5 ?_ (by split_ifs <;> positivity) hCE
        split_ifs
        exacts [le_rfl, hB0]
      · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj h.1, mul_zero]
    have h3 : co ((Fin.last n : Fin (n + 1)) + 1) * (t₁.layerCount ((Fin.last n : Fin (n + 1)) + 1) (t₁.label.succ_le_k (Fin.last n)) 𝒳 : ℝ) ≤ CE * Bn := by
      have h4 := layerCount_last_le (hΛ := hΛ) (w := w) (hF := hF) (𝒜 := 𝒜) (hS := hS) X univ
      rw [inter_univ] at h4
      exact mul_le_mul (hcoef (n + 1) le_rfl).2 (Nat.cast_le.2 h4) (Nat.cast_nonneg _) hCE
    have h4 := (sum_le_sum fun j (_ : j ∈ univ) ↦ h2 j).trans (le_of_eq sum_add_distrib)
    have h5 := sum_ite_succ_eq_le (n := n) (mul_nonneg hCE hB0)
    refine (add_le_add h4 h3).trans ?_
    linarith only [h5]
  -- the second sum
  have hCl : ∀ l : Fin n, t₁.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t₁.label.Λ (l + 1)) 1 = Cs l := fun l ↦ by
    have h : t₁.label.Λ (l + 1) = t.label.Λ (l + 1) := step_Λ_of_ne (ℓ := t.label) (.ofCascade Ω R Λ) T.hLR (by have := l.2; omega)
    rw [h]
  have hS2 : ∑ l : Fin (n + 1), ∑ j : Fin (n + 1) with l ≤ j, (t₁.layerCount (j + 1) (t₁.label.succ_le_k j)
        (𝒳 ∩ (t₁.label.Λ (l + 1) \ (C.r (l + 1) (t₁.label.succ_le_k l)).shrinkSites (t₁.label.Λ (l + 1)) 1)) : ℝ) ≤
      ∑ Z, ∑ l : Fin n, ∑ j : Fin n with l ≤ j, (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z ∩ Cs l) : ℝ) + 2 * Bn := by
    simp only [sum_filter]
    rw [Fin.sum_univ_castSucc]
    have h2 : ∀ l : Fin n, (∑ j : Fin (n + 1), if l.castSucc ≤ j then (t₁.layerCount (j + 1) (t₁.label.succ_le_k j)
          (𝒳 ∩ (t₁.label.Λ (l + 1) \ (C.r (l + 1) (t.label.succ_le_k l)).shrinkSites (t₁.label.Λ (l + 1)) 1)) : ℝ) else 0) ≤
        ∑ Z, ∑ j : Fin n, (if l ≤ j then (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z ∩ Cs l) : ℝ) else 0) + if (l : ℕ) + 1 = n then (Bn : ℝ) else 0 := fun l ↦ by
      rw [hCl l, Fin.sum_univ_castSucc, sum_comm]
      have h3 : (t₁.layerCount (((Fin.last n : Fin (n + 1)) : ℕ) + 1) (t₁.label.succ_le_k (Fin.last n)) (𝒳 ∩ Cs l) : ℝ) = 0 :=
        Nat.cast_eq_zero.2 (layerCount_last_collar (hΛ := hΛ) (w := w) (hF := hF) (𝒜 := 𝒜) (hS := hS) l 𝒳)
      rw [h3, ite_self, add_zero]
      have h4 : ∀ j : Fin n, (if l.castSucc ≤ j.castSucc then (t₁.layerCount (j + 1) (t.label.succ_le_k j) (𝒳 ∩ Cs l) : ℝ) else 0) ≤
          ∑ Z, (if l ≤ j then (t.layerCount (j + 1) (t.label.succ_le_k j) (z Z ∩ Cs l) : ℝ) else 0) +
            if (j : ℕ) + 1 = n then (if (l : ℕ) + 1 = n then (Bn : ℝ) else 0) else 0 := fun j ↦ by
        have h0 : (0 : ℝ) ≤ if (l : ℕ) + 1 = n then (Bn : ℝ) else 0 := by split_ifs; exacts [hB0, le_rfl]
        by_cases hlj : l ≤ j
        · simp only [ite_eq_left hlj, ite_eq_left (Fin.castSucc_le_castSucc_iff.2 hlj)]
          refine (h1 j (Cs l)).trans (add_le_add le_rfl ?_)
          by_cases hj : (j : ℕ) + 1 = n
          · rw [ite_eq_left hj]
            by_cases hl : (l : ℕ) + 1 = n
            · rw [ite_eq_left hl]
              split_ifs
              exacts [le_rfl, hB0]
            · rw [ite_eq_right hl, ite_eq_right fun h ↦ h.2 (disjoint_collar (lt_of_le_of_ne (Nat.succ_le_of_lt l.2) hl))]
          · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj h.1]
        · simp only [ite_eq_right hlj, ite_eq_right fun h ↦ hlj (Fin.castSucc_le_castSucc_iff.1 h), sum_const_zero, zero_add]
          split_ifs
          exacts [hB0, le_rfl, le_rfl]
      have h5 := (sum_le_sum fun j (_ : j ∈ univ) ↦ h4 j).trans (le_of_eq sum_add_distrib)
      refine h5.trans (add_le_add le_rfl (sum_ite_succ_eq_le ?_))
      split_ifs
      exacts [hB0, le_rfl]
    have h3 : (∑ j : Fin (n + 1), if Fin.last n ≤ j then (t₁.layerCount (j + 1) (t₁.label.succ_le_k j)
          (𝒳 ∩ (t₁.label.Λ (((Fin.last n : Fin (n + 1)) : ℕ) + 1) \ (C.r (((Fin.last n : Fin (n + 1)) : ℕ) + 1) (t₁.label.succ_le_k (Fin.last n))).shrinkSites
            (t₁.label.Λ (((Fin.last n : Fin (n + 1)) : ℕ) + 1)) 1)) : ℝ) else 0) ≤ Bn := by
      rw [Fin.sum_univ_castSucc, sum_eq_zero fun j _ ↦ ite_eq_right (not_le.2 (Fin.castSucc_lt_last j)), zero_add, ite_eq_left le_rfl]
      exact Nat.cast_le.2 (layerCount_last_le (hΛ := hΛ) (w := w) (hF := hF) (𝒜 := 𝒜) (hS := hS) X _)
    have h4 := (sum_le_sum fun l (_ : l ∈ univ) ↦ h2 l).trans (le_of_eq sum_add_distrib)
    have h5 := sum_ite_succ_eq_le (n := n) hB0
    refine (add_le_add h4 h3).trans ?_
    rw [sum_comm]
    linarith only [h5]
  unfold cellCost
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hS1 hS2) hE₁).trans (le_of_eq ?_)
  simp only [← mul_add, ← mul_sum, sum_add_distrib]
  refine congrArg (E₁ * ·) ?_
  ring

end CoreTerm

end CoreLean.WilsonLoop

end

end
