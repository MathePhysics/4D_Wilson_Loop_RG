module

public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.StepRelativeCosts

/-!
# The costs of a component of the second class

The new label of an operation puts a treated component `X` into its layer `n`. So of the numbers `𝖪_n(X)`, `𝖡_n(X)`, and `𝖤_n(X)` of the relative factor only the order `n` contributes, and it contributes a number
which is proportional to the number of the cubes of `𝗋_n` in `X`, and the constant `c_X` of the box (Core, `BALABAN_CORE.tex`, the proof of `lem:second-class-factor`, step (1), "The counts of the new label").

* `ROperationData.boundaryCost_treated_le`, `cellCost_treated_le`, `numbersCost_treated_le`: the three costs.
-/

@[expose] public section

open Finset

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm

namespace DensityTerm.ComponentForm.ROperationData

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G (n + 1)} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {r : Finset (C.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)} {c : DensityConstants C G} {ρ : t.label.RChoice} {w : f.RWeights P ρ} {F : f.RSpace P hL ρ → ℂ} {hF : Measurable F}
  {𝒜 : TermAction N C (RPending f P ρ)} {Q : Set (f.RSpace P hL ρ)} {hQ : MeasurableSet Q} {X : Finset (C.pi (n + 1) t.label.ord_le).Idx} (hX : X ∈ ρ.treated)
include hX

/-- A treated component lies in the sets `Ω'_j` of the new label. -/
theorem treated_subset_Ω {j : ℕ} (hj : j ≤ n + 1) : (C.pi (n + 1) t.label.ord_le).unionSites X ⊆ (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Ω j := by
  have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Ω j = t.label.Ω j ∪ ρ.region := Label.rLabel_Ω_of_le ρ (C.lt_L_mul_R_of_le_L hL (n + 1)) hj
  rw [h]
  exact (ρ.unionSites_subset_region hX).trans subset_union_right

/-- A treated component does not meet the regions `Z'_j`, `j ≤ n`, of the new label of the order `n + 1`. -/
theorem Z_inter_treated {j : ℕ} (hj : j < n + 1) : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z j ∩ (C.pi (n + 1) t.label.ord_le).unionSites X = ∅ := by
  have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Λ j = t.label.Λ j ∪ ρ.region := Label.rLabel_Λ_of_lt ρ (C.lt_L_mul_R_of_le_L hL (n + 1)) hj
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨h1, h2⟩ := mem_inter.1 hx
  rw [Label.Z, mem_compl, h] at h1
  exact h1 (mem_union_right _ (ρ.unionSites_subset_region hX h2))

/-- **The boundary terms** (Core, the proof of `lem:second-class-factor`, step (1)): `𝖡_n(X) ≤ C B₀ R_n⁴`. -/
theorem boundaryCost_treated_le (hB : 0 ≤ c.B₀) : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).boundaryCost c ((C.pi (n + 1) t.label.ord_le).unionSites X) ≤
    2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ * ((C.R (n + 1) : ℝ) ^ 4 * (5 ^ 4 * #(cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) : ℕ)) := by
  have hc : (0 : ℝ) ≤ 2 * 104 ^ 4 * PolymerGrid.D7 * c.B₀ := mul_nonneg (mul_nonneg (by norm_num) PolymerGrid.D7_pos.le) hB
  unfold boundaryCost
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [Fin.sum_univ_castSucc]
  refine (add_le_add (sum_nonpos fun j _ ↦ ?_) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) (by positivity))).trans_eq (zero_add _)
  · have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z ((j.castSucc : ℕ) + 1) ∩ (C.pi (n + 1) t.label.ord_le).unionSites X = ∅ := Z_inter_treated hX (Nat.succ_lt_succ j.2)
    have h2 : ∀ i (hi : i ≤ C.k), enlargeIter 2 (rCubes hi ∅) = ∅ := fun i hi ↦ eq_empty_of_forall_notMem fun q hq ↦ by
      obtain ⟨q', hq', -⟩ := mem_enlargeIter.1 hq
      exact (mem_filter.1 hq').2 (disjoint_empty_right _)
    rw [h, h2, card_empty, Nat.cast_zero, mul_zero]
  · refine (card_le_card (enlargeIter_mono (fun q hq ↦ ?_) 2)).trans (card_enlargeIter_le_two_mul_add_one 2 _)
    obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_filter.1 hq).2
    rw [← mem_singleton.1 (mem_unionSites.1 hx)]
    exact cubeOf_mem_cover (C.pi_side_dvd_r t.label.ord_le) (mem_inter.1 hxS).2

/-- The points of the layer `n` whose cells meet a part of a treated component. -/
theorem layerCount_treated_le {S : Finset (Site C.size)} (hS : S ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).layerCount (n + 1) t.label.ord_le S ≤ #(cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) * (C.M * C.R (n + 1)) ^ 4 := by
  have h1 := card_pointsIn_rUnion (hk := t.label.ord_le) t.label.ord_le le_rfl (cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X)
  rw [Nat.sub_self, pow_zero, one_mul] at h1
  refine (card_le_card fun z hz ↦ ?_).trans h1.le
  obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 (mem_filter.1 hz).2
  exact mem_pointsIn.2 ((mem_iff_centre_mem_of_cell (C.cells_side_dvd_r t.label.ord_le) (isUnion_unionSites _) hx).1 (mem_unionSites.2 (cubeOf_mem_cover (C.pi_side_dvd_r t.label.ord_le) (hS hxS))))

/-- The cells of the points of the lower layers do not meet a treated component. -/
theorem layerCount_treated_eq_zero {j : ℕ} (hj : j < n + 1) (hjk : j ≤ C.k) {S : Finset (Site C.size)} (hS : S ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X) : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).layerCount j hjk S = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz ↦ ?_)
  obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
  obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 hz2
  have hd : (C.cells j hjk).side ∣ (C.pi (j + 1) ((Nat.succ_le_of_lt hj).trans t.label.ord_le)).side := (Scales.cells_side_dvd_cells hjk _ j.le_succ).trans (C.cells_side_dvd_pi _)
  have hU := (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.isUnion_Ω (j + 1) (Nat.succ_le_of_lt hj)
  exact (mem_sdiff.1 (mem_pointsIn.1 hz1)).2 ((mem_iff_centre_mem_of_cell hd hU hx).1 (treated_subset_Ω hX (Nat.succ_le_of_lt hj) (hS hxS)))

/-- **The regular sums and the `𝐑`-terms** (Core, the proof of `lem:second-class-factor`, step (1)): `𝖤_n(X) ≤ C (M R_n)⁴`. -/
theorem cellCost_treated_le {E₁ β' CE : ℝ} {ĝ : ℕ → ℝ} (hE₁ : 0 ≤ E₁) (hcoef : 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 (n + 1), (ĝ l ^ 2)⁻¹ * (c.Ec l + c.ϱ l) ≤ CE) (hCE : 0 ≤ CE) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).cellCost c ((C.pi (n + 1) t.label.ord_le).unionSites X) E₁ β' ĝ ≤
      E₁ * ((CE + 1) * (#(cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) * (C.M * C.R (n + 1)) ^ 4 : ℕ)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = #(cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) * (C.M * C.R (n + 1)) ^ 4 := ⟨_, rfl⟩
  have hlast : ∀ {S : Finset (Site C.size)}, S ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X → ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).layerCount (n + 1) t.label.ord_le S : ℝ) ≤ B := fun hS ↦
    hB ▸ Nat.cast_le.2 (layerCount_treated_le hX hS)
  have hlow : ∀ (j : Fin n) {S : Finset (Site C.size)}, S ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X →
      ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).layerCount ((j.castSucc : ℕ) + 1) ((Nat.succ_le_of_lt j.castSucc.2).trans t.label.ord_le) S : ℝ) = 0 := fun j S hS ↦
    Nat.cast_eq_zero.2 (layerCount_treated_eq_zero hX (Nat.succ_lt_succ j.2) _ hS)
  rw [← hB]
  unfold cellCost
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hE₁
  rw [add_mul, one_mul]
  refine add_le_add ?_ ?_
  · rw [Fin.sum_univ_castSucc]
    refine (add_le_add (sum_nonpos fun j _ ↦ ?_) (mul_le_mul hcoef (hlast Subset.rfl) (Nat.cast_nonneg _) hCE)).trans_eq (zero_add _)
    exact (mul_eq_zero_of_right _ (hlow j Subset.rfl)).le
  · rw [Fin.sum_univ_castSucc]
    refine (add_le_add (sum_nonpos fun l _ ↦ sum_nonpos fun j _ ↦ ?_) ?_).trans_eq (zero_add _)
    · -- the collars of the lower orders do not meet the component
      have h1 : (C.pi (n + 1) t.label.ord_le).unionSites X ∩ ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Λ ((l.castSucc : ℕ) + 1) \
          (C.r ((l.castSucc : ℕ) + 1) ((Nat.succ_le_of_lt l.castSucc.2).trans t.label.ord_le)).shrinkSites ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Λ ((l.castSucc : ℕ) + 1)) 1) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx ↦ (mem_sdiff.1 (mem_inter.1 hx).2).2 ?_
        exact (D.rNewTerm hL r c w F hF 𝒜 Q hQ).formation.isNested _ (Nat.succ_lt_succ l.2) (treated_subset_Ω hX (Nat.succ_le_succ l.2) (mem_inter.1 hx).1)
      rw [h1]
      refine (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun z hz ↦ ?_))).le
      exact (mem_filter.1 hz).2 (disjoint_empty_right _)
    · refine (sum_le_sum_of_subset_of_nonneg (t := {Fin.last n}) (fun j hj ↦ mem_singleton.2 (Fin.last_le_iff.1 (mem_filter.1 hj).2)) fun _ _ _ ↦ Nat.cast_nonneg _).trans ?_
      rw [sum_singleton]
      exact hlast inter_subset_left

/-- **The shares of the relic regions** (Core, the proof of `lem:second-class-factor`, step (1)): near a treated component of the second class only its own constant `c_X` is shared, and only by the cubes in the component. -/
theorem abs_shares_treated_le (hρ : ρ.TreatsSmallOld P.toOperationParams) (hrel : ∀ q ∈ t.label.relics, q.1 < n + 1) (hX1 : X ∉ ρ.first) (𝔫 : StageNumbers C G) (hG : G.LieInput) (op : ℕ → ROperationParams)
    (q : (C.s (n + 1) t.label.ord_le).Idx) (hq : ¬ Disjoint ((C.s (n + 1) t.label.ord_le).unionSites (enlarge {q})) ((C.pi (n + 1) t.label.ord_le).unionSites X)) :
    |∑ p ∈ ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.relicsAt (n + 1)).filter fun p ↦ (C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ p.2,
        (D.rNewTerm hL r c w F hF 𝒜 Q hQ).formation.boxConstant op 𝔫 hG p / #(univ.filter fun q' ↦ (C.s (n + 1) t.label.ord_le).unionSites {q'} ⊆ p.2)| ≤
      if (C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X then
        |t.label.boxGaussianLog (op (n + 1)) X 𝔫 1 hG| / #(univ.filter fun q' ↦ (C.s (n + 1) t.label.ord_le).unionSites {q'} ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X) else 0 := by
  have hso := hρ X hX
  have hz : (C.s (n + 1) t.label.ord_le).centre q ∈ (C.s (n + 1) t.label.ord_le).unionSites {q} := mem_unionSites.2 (by rw [cubeOf_centre]; exact mem_singleton_self q)
  -- a relic region which contains the cube is the component
  have huniq : ∀ p ∈ ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.relicsAt (n + 1)).filter fun p ↦ (C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ p.2, p = (n + 1, (C.pi (n + 1) t.label.ord_le).unionSites X) := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨hp3, hp4⟩ := Label.mem_relicsAt.1 hp1
    rcases (Label.mem_rLabel_relics ρ (C.lt_L_mul_R_of_le_L hL (n + 1))).1 hp3 with ⟨X', hX', rfl⟩ | h
    · by_contra hne
      have hXX : X' ≠ X := fun h ↦ hne (by rw [h])
      obtain ⟨y, hyq, hyX⟩ := not_disjoint_iff.1 hq
      obtain ⟨q', hq', hn⟩ := mem_enlarge.1 (mem_unionSites.1 hyq)
      rw [mem_singleton.1 hq'] at hn
      have h5 := (Touch.parent (C.s_side_dvd_r t.label.ord_le) hn).symm
      rw [parent_cubeOf (C.s_side_dvd_r t.label.ord_le), ← cubeOf_centre (g := C.s (n + 1) t.label.ord_le) q, parent_cubeOf (C.s_side_dvd_r t.label.ord_le)] at h5
      have h6 : (C.r (n + 1) t.label.ord_le).cubeOf ((C.s (n + 1) t.label.ord_le).centre q) ∈ enlargeIter (2 * P.width + 2) (cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) := by
        rw [enlargeIter_succ]
        exact mem_enlarge.2 ⟨_, subset_enlargeIter _ _ (cubeOf_mem_cover (C.pi_side_dvd_r t.label.ord_le) hyX), h5⟩
      exact disjoint_left.1 (hso.free X' (ρ.treated_subset (mem_sdiff.1 hX').1) hXX) h6 (subset_enlargeIter _ _ (cubeOf_mem_cover (C.pi_side_dvd_r t.label.ord_le) (hp2 hz)))
    · exact absurd hp4 (hrel p h.1).ne
  have hconst : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).formation.boxConstant op 𝔫 hG (n + 1, (C.pi (n + 1) t.label.ord_le).unionSites X) = t.label.boxGaussianLog (op (n + 1)) X 𝔫 1 hG := by
    change Label.Formation.boxConstant op 𝔫 hG (.operation t.formation ρ _) _ = _
    rw [Label.Formation.boxConstant, ite_eq_left rfl]
    have h : (ρ.treated \ ρ.first).filter (fun X' ↦ (C.pi (n + 1) t.label.ord_le).unionSites X' = (C.pi (n + 1) t.label.ord_le).unionSites X) = {X} := by
      ext X'
      rw [mem_filter, mem_singleton]
      exact ⟨fun h ↦ unionSites_injective h.2, fun h ↦ by rw [h]; exact ⟨mem_sdiff.2 ⟨hX, hX1⟩, rfl⟩⟩
    exact (sum_congr h fun _ _ ↦ rfl).trans (sum_singleton _ _)
  by_cases hqX : (C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X
  · rw [ite_eq_left hqX]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (t := {(n + 1, (C.pi (n + 1) t.label.ord_le).unionSites X)}) (fun p hp ↦ mem_singleton.2 (huniq p hp)) fun _ _ _ ↦ abs_nonneg _).trans ?_)
    rw [sum_singleton, hconst, abs_div, Nat.abs_cast]
  · rw [ite_eq_right hqX, sum_eq_zero fun p hp ↦ absurd ((mem_filter.1 hp).2.trans (congrArg Prod.snd (huniq p hp)).subset) hqX, abs_zero]

/-- **The numbers of the steps** (Core, the proof of `lem:second-class-factor`, step (1)): `𝖪_n(X) ≤ C ℓ (M R_n)⁴ + |c_X|`, for a bound `b` of the numbers of the step per point. -/
theorem numbersCost_treated_le (hρ : ρ.TreatsSmallOld P.toOperationParams) (hrel : ∀ q ∈ t.label.relics, q.1 < n + 1) (hX1 : X ∉ ρ.first) {g : ℕ → ℝ} {op : ℕ → ROperationParams} {γr b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ (q : (C.s (n + 1) t.label.ord_le).Idx) (Ω' Λ' : Finset (Site C.size)), |stepNumber c g γr t.label.ord_le q Ω' Λ' - stepNumber c g γr t.label.ord_le q univ univ| ≤
      b * #((C.cells (n + 1) t.label.ord_le).pointsIn ((C.s (n + 1) t.label.ord_le).sites q))) :
    (D.rNewTerm hL r c w F hF 𝒜 Q hQ).numbersCost c g op γr ((C.pi (n + 1) t.label.ord_le).unionSites X) ≤
      b * (3 ^ 4 * #(cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X) * (C.M * C.R (n + 1)) ^ 4 : ℕ) + |t.label.boxGaussianLog (op (n + 1)) X (c.stageNumbers g) 1 c.hG| := by
  unfold numbersCost
  rw [Fin.sum_univ_castSucc]
  refine (add_le_add (sum_nonpos fun j _ ↦ ?_) ?_).trans_eq (zero_add _)
  · have h : (D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z ((j.castSucc : ℕ) + 1) ∩ (C.pi (n + 1) t.label.ord_le).unionSites X = ∅ := Z_inter_treated hX (Nat.succ_lt_succ j.2)
    rw [h]
    refine (sum_eq_zero fun q hq ↦ ?_).le
    exact absurd (disjoint_empty_right _) (mem_filter.1 hq).2
  obtain ⟨Fs, hFs⟩ : ∃ Fs, Fs = univ.filter fun q : (C.s (n + 1) t.label.ord_le).Idx ↦
    ¬ Disjoint ((C.s (n + 1) t.label.ord_le).unionSites (enlarge {q})) ((D.rNewTerm hL r c w F hF 𝒜 Q hQ).label.Z (n + 1) ∩ (C.pi (n + 1) t.label.ord_le).unionSites X) := ⟨_, rfl⟩
  have hmeet : ∀ q ∈ Fs, ¬ Disjoint ((C.s (n + 1) t.label.ord_le).unionSites (enlarge {q})) ((C.pi (n + 1) t.label.ord_le).unionSites X) := fun q hq h ↦ by
    rw [hFs] at hq
    exact (mem_filter.1 hq).2 (h.mono_right inter_subset_right)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = |t.label.boxGaussianLog (op (n + 1)) X (c.stageNumbers g) 1 c.hG| := ⟨_, rfl⟩
  obtain ⟨In, hIn⟩ : ∃ In, In = univ.filter fun q : (C.s (n + 1) t.label.ord_le).Idx ↦ (C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ abs_nonneg _
  have h1 : ∀ q ∈ Fs, |(D.rNewTerm hL r c w F hF 𝒜 Q hQ).constantAt c g op γr (Fin.last n) q - stepNumber c g γr t.label.ord_le q univ univ| ≤
      b * #((C.cells (n + 1) t.label.ord_le).pointsIn ((C.s (n + 1) t.label.ord_le).sites q)) + if q ∈ In then κ / #In else 0 := fun q hq ↦ by
    have h2 := abs_shares_treated_le (D := D) (hL := hL) (r := r) (c := c) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := Q) (hQ := hQ) hX hρ hrel hX1 (c.stageNumbers g) c.hG op q (hmeet q hq)
    rw [← hκ, ← hIn] at h2
    have h3 : (q ∈ In) = ((C.s (n + 1) t.label.ord_le).unionSites {q} ⊆ (C.pi (n + 1) t.label.ord_le).unionSites X) := by rw [hIn, mem_filter, and_iff_right (mem_univ q)]
    simp only [h3]
    unfold constantAt
    dsimp only
    rw [sub_right_comm]
    exact (abs_sub _ _).trans (add_le_add (hb q _ _) h2)
  refine le_trans (b := ∑ q ∈ Fs, (b * #((C.cells (n + 1) t.label.ord_le).pointsIn ((C.s (n + 1) t.label.ord_le).sites q)) + if q ∈ In then κ / #In else 0)) ?_ ?_
  · rw [hFs]
    exact sum_le_sum fun q hq ↦ h1 q (by rw [hFs]; exact hq)
  rw [sum_add_distrib, ← hκ]
  refine add_le_add ?_ ?_
  · rw [← mul_sum, ← Nat.cast_sum]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) hb0
    have hdvd : (C.cells (n + 1) t.label.ord_le).side ∣ (C.s (n + 1) t.label.ord_le).side := ⟨C.L * C.M₂ * C.R (n + 1), by rw [C.s_side, Scales.cells_side, mul_comm]⟩
    have h3 : ∑ q ∈ Fs, #((C.cells (n + 1) t.label.ord_le).pointsIn ((C.s (n + 1) t.label.ord_le).sites q)) = #((C.cells (n + 1) t.label.ord_le).pointsIn ((C.s (n + 1) t.label.ord_le).unionSites Fs)) := by
      rw [card_pointsIn_unionSites hdvd, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun q _ ↦ ?_
      rw [← unionSites_singleton, card_pointsIn_unionSites hdvd, card_singleton, one_mul]
    have h4 : (C.s (n + 1) t.label.ord_le).unionSites Fs ⊆ (C.r (n + 1) t.label.ord_le).unionSites (enlarge (cover (C.pi (n + 1) t.label.ord_le) (C.r (n + 1) t.label.ord_le) X)) := fun x hx ↦ by
      obtain ⟨y, hy, hyX⟩ := not_disjoint_iff.1 (hmeet _ (mem_unionSites.1 hx))
      obtain ⟨q, hq, hqy⟩ := mem_enlarge.1 (mem_unionSites.1 hy)
      rw [mem_singleton.1 hq] at hqy
      refine mem_unionSites.2 (mem_enlarge.2 ⟨_, cubeOf_mem_cover (C.pi_side_dvd_r t.label.ord_le) hyX, ?_⟩)
      have h5 := (Touch.parent (C.s_side_dvd_r t.label.ord_le) hqy).symm
      rwa [parent_cubeOf (C.s_side_dvd_r t.label.ord_le), parent_cubeOf (C.s_side_dvd_r t.label.ord_le)] at h5
    refine (le_of_eq h3).trans ((card_le_card (pointsIn_mono h4)).trans ?_)
    rw [card_pointsIn_rUnion t.label.ord_le le_rfl, Nat.sub_self, pow_zero, one_mul]
    exact Nat.mul_le_mul_right _ (card_enlargeIter_le_two_mul_add_one 1 _)
  · -- the shares of `c_X` add up to it at most
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rcases (Nat.eq_zero_or_pos #In) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero, mul_zero]
      exact hκ0
    · have h5 : (#(Fs.filter fun q ↦ q ∈ In) : ℝ) ≤ #In := Nat.cast_le.2 (card_le_card fun q hq ↦ (mem_filter.1 hq).2)
      have h6 : (0 : ℝ) < #In := Nat.cast_pos.2 h0
      exact (mul_le_mul_of_nonneg_right h5 (div_nonneg hκ0 h6.le)).trans_eq (mul_div_cancel₀ _ h6.ne')

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop

end
