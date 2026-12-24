module

public import CoreLean.RetainedPlaquetteFieldsReblock

@[expose] public section

/-! The inner Dirichlet domain of a support and its base-setting neighbourhood. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages WalkLocal Set Metric

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The union of grid cubes at the prescribed distance from the exterior. -/
def retainedSupportInner (S : SeqDom) (m R₁ : ℕ) (W : Set (Torus[S])) : Set (Torus[S]) :=
  let a := (S.L : ℝ)^m * a0 S
  ⋃ c ∈ {c : Torus[S] | c ∈ Lat (ellT S.L S.mT) a ∧ cell a c ⊆ W ∧
    ∀ x ∈ cell a c, ∀ y ∉ W, (21 + 5 * (R₁ : ℝ)) * a ≤ dist x y}, cell a c

/-- A support has the manuscript's collar of width `R₂ M₁ a₁` about the first domain. -/
def RetainedSupportWideCollar (S : SeqDom) (m R₂ : ℕ) (W : Set (Torus[S])) : Prop :=
  ∀ x ∉ W, ∀ y ∈ S.Ω 1, (R₂ : ℝ) * (S.L : ℝ)^m * sp S.L S.k 1 < dist x y

private theorem support_inner_collar (S : SeqDom) (m R₁ : ℕ) (W : Set (Torus[S]))
    {x : Torus[S]} (hx : x ∈ retainedSupportInner S m R₁ W) :
    x ∈ W ∧ ∀ y ∉ W, (21 + 5 * (R₁ : ℝ)) * ((S.L : ℝ)^m * a0 S) ≤ dist x y := by
  obtain ⟨c, hc⟩ := mem_iUnion.mp hx
  obtain ⟨hCube, hxc⟩ := mem_iUnion.mp hc
  exact ⟨hCube.2.1 hxc, hCube.2.2 x hxc⟩

theorem retained_support_inner_subset (S : SeqDom) (m R₁ : ℕ) (W : Set (Torus[S])) :
    retainedSupportInner S m R₁ W ⊆ W := fun _ hx => (support_inner_collar S m R₁ W hx).1

/-- The inner domain is a union of the grid cubes at the chosen block size. -/
theorem retained_support_inner_grid (S : SeqDom) (m R₁ : ℕ) (W : Set (Torus[S])) :
    let a := (S.L : ℝ)^m * a0 S
    ∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) a ∧
      retainedSupportInner S m R₁ W = ⋃ c ∈ C, cell a c := by
  intro a
  exact ⟨{c | c ∈ Lat (ellT S.L S.mT) a ∧ cell a c ⊆ W ∧
    ∀ x ∈ cell a c, ∀ y ∉ W, (21 + 5 * (R₁ : ℝ)) * a ≤ dist x y}, fun _ h => h.1, rfl⟩

private theorem support_inner_spacing (S : SeqDom) (m : ℕ) (hm : 1 ≤ m) :
    sp S.L S.k 1 ≤ (S.L : ℝ)^m * a0 S := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L from (by decide : 1 ≤ 3).trans S.three_le_L)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) (a0_pos S).le

private theorem support_inner_cube_distance {S : SeqDom} {a : ℝ} {c x y : Torus[S]}
    (hx : x ∈ cell a c) (hy : y ∈ cell a c) : dist x y ≤ a := by
  have h₁ : dist x c ≤ a / 2 := by rw [dist_eq_norm]; exact mem_cell.mp hx
  have h₂ : dist c y ≤ a / 2 := by rw [dist_comm, dist_eq_norm]; exact mem_cell.mp hy
  exact (dist_triangle _ _ _).trans (by linarith)

/-- The inner domain contains the full five-spacing neighbourhood of `Ω₁`. -/
theorem retained_support_inner_wide (S : SeqDom) (m R₁ R₂ : ℕ) (hm : 1 ≤ m)
    (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂) (W : Set (Torus[S]))
    (hW : RetainedSupportWideCollar S m R₂ W) : S.IsWide (retainedSupportInner S m R₁ W) := by
  let a := (S.L : ℝ)^m * a0 S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L from (by decide : 1 ≤ 3).trans S.three_le_L)
  have ha : 0 < a := by dsimp only [a]; positivity [a0_pos S]
  have hA₁ : sp S.L S.k 1 ≤ a := support_inner_spacing S m hm
  have hR₂r : (S.L : ℝ) * (20 + 5 * (R₁ : ℝ)) + 6 ≤ (R₂ : ℝ) := by exact_mod_cast hR₂
  have hR₁r : 0 ≤ (R₁ : ℝ) := Nat.cast_nonneg _
  have hR₂' : 27 + 5 * (R₁ : ℝ) ≤ (R₂ : ℝ) * S.L := by
    have hL₃ : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have h₀ := mul_le_mul_of_nonneg_right hL₃ (show 0 ≤ 20 + 5 * (R₁ : ℝ) by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ (R₂ : ℝ) by positivity)
    linarith only [h₀, h₁, hR₂r, hR₁r]
  have hBudget : (21 + 5 * (R₁ : ℝ)) * a + a + 5 * sp S.L S.k 1 ≤
      (R₂ : ℝ) * (S.L : ℝ)^m * sp S.L S.k 1 := calc
    _ ≤ (27 + 5 * (R₁ : ℝ)) * a := by linarith only [hA₁]
    _ ≤ ((R₂ : ℝ) * S.L) * a := mul_le_mul_of_nonneg_right hR₂' ha.le
    _ = _ := by simp only [a, sp, a0, pow_one]; ring
  right
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨c, hc, hxc⟩ := cells_cover ha x
  have hFar (z : Torus[S]) (hz : z ∈ cell a c) (u : Torus[S]) (hu : u ∉ W) :
      (21 + 5 * (R₁ : ℝ)) * a < dist z u := by
    have hdist := support_inner_cube_distance (S := S) hz hxc
    have h := hW u hu y hy
    rw [dist_comm u y] at h
    have hTri := dist_triangle4 y x z u
    have hxz := dist_comm x z ▸ hdist
    have hyx := dist_comm x y ▸ hxy
    linarith only [hBudget, h, hTri, hxz, hyx]
  have hCell : cell a c ⊆ W := by
    intro z hz
    by_contra hn
    have h := hFar z hz z hn
    rw [dist_self] at h
    exact (not_lt_of_ge (by positivity)) h
  exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨⟨hc, hCell, fun z hz u hu => (hFar z hz u hu).le⟩, hxc⟩⟩

/-- Forms and operators on the inner domain can be defined using the field
on the original support as their base-setting neighbourhood. -/
theorem retained_support_inner_neighbourhood_of_spacing (S : SeqDom) (m R₁ R₂ : ℕ)
    (ha : 4 * a0 S < (S.L : ℝ)^m * a0 S) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m R₂ W) :
    RetainedBaseNeighbourhood S m R₁ (retainedSupportInner S m R₁ W) (S.ef ⁻¹' W) := by
  let a := (S.L : ℝ)^m * a0 S
  have hR₂r : (S.L : ℝ) * (20 + 5 * (R₁ : ℝ)) + 6 ≤ (R₂ : ℝ) := by exact_mod_cast hR₂
  have hR₂' : 20 + 5 * (R₁ : ℝ) ≤ R₂ := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ S.L by exact_mod_cast S.Lpos) (by positivity : 0 ≤ 20 + 5 * (R₁ : ℝ))
    linarith only [h, hR₂r]
  intro j hj y hy _ ⟨v, hv, hyv⟩ x hx
  change S.ef x ∈ W
  by_contra hn
  rcases j with _ | j
  · have h := (support_inner_collar S m R₁ W hv).2 _ hn
    have hTri := dist_triangle v y (S.ef x)
    rw [dist_comm v y, dist_comm y (S.ef x)] at hTri
    have hSpacing : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [hSpacing] at hyv hx
    linarith only [h, hTri, hyv, hx, ha]
  rcases j with _ | j
  · have h := hW (S.ef x) hn y hy
    have hDist := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR₂' (by positivity : 0 ≤ (S.L : ℝ)^m))
      (Lattices.sp_pos (k := S.k) S.Lpos 1).le
    exact (not_lt_of_ge (hx.trans hDist)) h
  · have hOutside : S.ef x ∉ S.Ω (j + 1) := by
      intro hm
      have h₁ := S.Ω_anti (show 1 ≤ j + 1 by omega) hm
      have hSelf := hW (S.ef x) hn (S.ef x) h₁
      rw [dist_self] at hSelf
      exact (not_lt_of_ge (mul_nonneg (by positivity) (Lattices.sp_pos S.Lpos 1).le)) hSelf
    have hdist := S.sep (j + 1) (by omega) (by omega) ⟨S.ef x, hOutside⟩ ⟨y, hy⟩
    have hdist' : setDist (S.Ω (j + 1))ᶜ (S.Ω (j + 1 + 1)) ≤ dist (S.ef x) y :=
      setDist_le hOutside hy
    rw [sp_succ] at hx
    have hMul := mul_le_mul_of_nonneg_right hSep (Lattices.sp_pos (k := S.k) S.Lpos (j + 1)).le
    exact (not_lt_of_ge (hx.trans (by linarith only [hMul]))) (hdist.trans_le hdist')

theorem retained_support_inner_neighbourhood (S : SeqDom) (m R₁ R₂ : ℕ) (hm : 1 ≤ m)
    (hL : 5 ≤ S.L) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m R₂ W) :
    RetainedBaseNeighbourhood S m R₁ (retainedSupportInner S m R₁ W) (S.ef ⁻¹' W) := by
  let a := (S.L : ℝ)^m * a0 S
  have hLr : (5 : ℝ) ≤ S.L := by exact_mod_cast hL
  have ha : 4 * a0 S < a := by
    have hA₁ := support_inner_spacing S m hm
    have h₁ : sp S.L S.k 1 = S.L * a0 S := by simp [sp, a0]
    rw [h₁] at hA₁
    have h₀ := mul_le_mul_of_nonneg_right hLr (a0_pos S).le
    dsimp only [a]
    linarith only [hA₁, h₀, a0_pos S]
  exact retained_support_inner_neighbourhood_of_spacing S m R₁ R₂ ha hR₂ hSep W hW

/-- Every truncation can use the same physical inner domain and its
original support as the neighbourhood of its base setting. -/
theorem retained_support_inner_prefix (S : SeqDom) (m R₁ R₂ : ℕ) (hm : 1 ≤ m)
    (hL : 5 ≤ S.L) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m R₂ W) (j : ℕ) :
    let ΩD := retainedSupportInner S m R₁ W
    (S.truncate j).IsWide ΩD ∧ RetainedBaseNeighbourhood (S.truncate j) m R₁ ΩD (S.ef ⁻¹' W) :=
  ⟨plaquette_wide_truncate S _ (retained_support_inner_wide S m R₁ R₂ hm hR₂ W hW) j,
    retained_plaquette_neighbourhood_truncate S m R₁ j _ _
      (retained_support_inner_neighbourhood S m R₁ R₂ hm hL hR₂ hSep W hW)⟩

/-- The inner domain supplies the geometric hypotheses of the base
setting after selecting the common smaller block size. -/
theorem retained_support_inner_reblocked_of_spacing (S : SeqDom) (m R₁ R₂ : ℕ) (hm : 1 ≤ m) (hmM : m ≤ S.mM)
    (ha : 4 * a0 S < (S.L : ℝ)^m * a0 S) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m R₂ W) :
    let T := retainedBaseReblock S m hmM (retained_base_cells hmM)
    let ΩD := retainedSupportInner S m R₁ W
    T.IsWide ΩD ∧ SupportCollar T (T.ef ⁻¹' ΩD) ∧
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧ ΩD = ⋃ c ∈ C, cell (sM T 0) c) ∧
      RetainedBaseNeighbourhood S m R₁ ΩD (S.ef ⁻¹' W) := by
  intro T ΩD
  have hWide : T.IsWide ΩD := retained_support_inner_wide S m R₁ R₂ hm hR₂ W hW
  have hCollar : SupportCollar T (T.ef ⁻¹' ΩD) := by
    intro x y hy hx
    rcases hWide with h | h
    · rw [h]; exact Set.mem_univ _
    · exact h (T.ef x) ⟨y, hy, hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos T.Lpos _).le)⟩
  have hGrid : sM T 0 = (S.L : ℝ)^m * a0 S := by
    change ((S.L ^ m : ℕ) : ℝ) * sp S.L S.k 0 = _
    simp only [Nat.cast_pow, sp, pow_zero, one_mul, a0]
  refine ⟨hWide, hCollar, ?_, retained_support_inner_neighbourhood_of_spacing S m R₁ R₂ ha hR₂ hSep W hW⟩
  rw [hGrid]
  exact retained_support_inner_grid S m R₁ W

theorem retained_support_inner_reblocked (S : SeqDom) (m R₁ R₂ : ℕ) (hm : 1 ≤ m) (hmM : m ≤ S.mM)
    (hL : 5 ≤ S.L) (hR₂ : S.L * (20 + 5 * R₁) + 6 ≤ R₂)
    (hSep : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ)^m * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (W : Set (Torus[S])) (hW : RetainedSupportWideCollar S m R₂ W) :
    let T := retainedBaseReblock S m hmM (retained_base_cells hmM)
    let ΩD := retainedSupportInner S m R₁ W
    T.IsWide ΩD ∧ SupportCollar T (T.ef ⁻¹' ΩD) ∧
      (∃ C : Set (Torus[S]), C ⊆ Lat (ellT S.L S.mT) (sM T 0) ∧ ΩD = ⋃ c ∈ C, cell (sM T 0) c) ∧
      RetainedBaseNeighbourhood S m R₁ ΩD (S.ef ⁻¹' W) := by
  let a := (S.L : ℝ)^m * a0 S
  have hLr : (5 : ℝ) ≤ S.L := by exact_mod_cast hL
  have ha : 4 * a0 S < a := by
    have hA₁ := support_inner_spacing S m hm
    have h₁ : sp S.L S.k 1 = S.L * a0 S := by simp [sp, a0]
    rw [h₁] at hA₁
    have h₀ := mul_le_mul_of_nonneg_right hLr (a0_pos S).le
    dsimp only [a]
    linarith only [hA₁, h₀, a0_pos S]
  exact retained_support_inner_reblocked_of_spacing S m R₁ R₂ hm hmM ha hR₂ hSep W hW

end

end CoreLean.RetainedVariational
