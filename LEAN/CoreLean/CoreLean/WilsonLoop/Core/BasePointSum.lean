module

public import CoreLean.WilsonLoop.Core.CellLayerSum

/-!
# The sum over the base points of the layers of a component, without a gain in the scales

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain`, "The second family", with `def:relative-factor`: a term of the second family of the scale `j` with its base point in the layer `i ≥ j` has
a bound `a_j (a_j / a_i)⁴`, where `a_j` contains the factor `ĝ_j^{-2} E^c_j`.  The base points of the scale `j` in the cell of a point of the layer `i` compensate the factor `(a_j / a_i)⁴`, and
the numbers `a_j` add up over the scales `j ≤ i`.

* `CoreTerm.sum_cubes_le`: the sum over the cubes of the layers.
* `CoreTerm.sum_basePoints_le`: the sum over the base points is at most `∑_i (∑_{j ≤ i} a_j) N_i`, with the numbers `N_i` of the points of the layers.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)

namespace CoreTerm

omit [CompactSpace G.carrier] in
/-- **The sum over the cubes of the layers, without a gain in the scales** (Core `def:relative-factor`): numbers `M⁴ a_j (a_j/a_i)⁴` at cubes of `π_j` of the layers `i ≥ j` of a set. -/
theorem sum_cubes_le {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) {𝒮 : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx} {Y : Finset (Site C.size)}
    (h𝒮 : ∀ j, ∀ b ∈ 𝒮 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) b ∧ (C.pi (j + 1) (t.label.succ_le_k j)).sites b ⊆ Y) :
    ∑ j, ∑ b ∈ 𝒮 j, a j * ((C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹) ^ 4) ≤
      ∑ i : Fin n, (∑ j : Fin n with j ≤ i, a j) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  -- one scale
  have hscale : ∀ j : Fin n, ∑ b ∈ 𝒮 j, a j * ((C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹) ^ 4) ≤
      ∑ i : Fin n with j ≤ i, a j * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := fun j => by
    obtain ⟨f, hf⟩ : ∃ f : (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ, f = fun b => a j * ((C.M : ℝ) ^ 4 * (((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹) ^ 4) := ⟨_, rfl⟩
    have hf0 : ∀ b, 0 ≤ f b := fun b => by
      rw [hf]
      exact mul_nonneg (ha j) (by positivity)
    have h1 : ∀ b ∈ 𝒮 j, f b ≤ ∑ i : Fin n with j ≤ i, if t.label.cellLayer (t.label.succ_le_k j) b = i + 1 then f b else 0 := fun b hb => by
      have h2 := (h𝒮 j b hb).1
      have h3 : t.label.cellLayer (t.label.succ_le_k j) b ≤ n := t.label.topLayer_le _
      obtain ⟨m, hm⟩ : ∃ m, t.label.cellLayer (t.label.succ_le_k j) b = m + 1 := ⟨t.label.cellLayer (t.label.succ_le_k j) b - 1, by omega⟩
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i : Fin n => if t.label.cellLayer (t.label.succ_le_k j) b = i + 1 then f b else 0) (fun i _ => ?_)
        (mem_filter.2 ⟨mem_univ (⟨m, by omega⟩ : Fin n), Fin.le_def.2 (show (j : ℕ) ≤ m by omega)⟩))
      · exact (ite_eq_left hm).symm
      · split_ifs
        exacts [hf0 b, le_rfl]
    refine (sum_le_sum fun b hb => (congrFun hf b).symm.trans_le (h1 b hb)).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have hji : (j : ℕ) ≤ i := (mem_filter.1 hi).2
    rw [← sum_filter]
    have h4 := t.card_cells_mul_le (i := i + 1) (j := j + 1) (Nat.succ_le_succ hji) i.2 (t.label.succ_le_k j) (𝒮 := (𝒮 j).filter fun b => t.label.cellLayer (t.label.succ_le_k j) b = i + 1)
      (fun b hb => (mem_filter.1 hb).2) (Y := Y) fun b hb => (h𝒮 j b (mem_filter.1 hb).1).2
    rw [Nat.add_sub_add_right] at h4
    calc ∑ b ∈ 𝒮 j with t.label.cellLayer (t.label.succ_le_k j) b = i + 1, f b =
          ∑ b ∈ 𝒮 j with t.label.cellLayer (t.label.succ_le_k j) b = i + 1, a j * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ ((i : ℕ) - j))⁻¹ ^ 4) := sum_congr rfl fun b hb => by
            rw [hf]
            dsimp only
            rw [(mem_filter.1 hb).2, Nat.add_sub_add_right]
      _ = a j * ((#((𝒮 j).filter fun b => t.label.cellLayer (t.label.succ_le_k j) b = i + 1) : ℝ) * ((C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ ((i : ℕ) - j))⁻¹ ^ 4)) := by
            rw [sum_const, nsmul_eq_mul]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (ha j)
  refine (sum_le_sum fun j _ => hscale j).trans (le_of_eq ?_)
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← sum_filter, sum_mul]

omit [CompactSpace G.carrier] in
/-- **The sum over the base points of the layers** (Core `prop:lower-scale-chain`, "The second family", with `def:relative-factor`): a cube of `π_j` has `M⁴` base points of the scale `j`. -/
theorem sum_basePoints_le {a : Fin n → ℝ} (ha : ∀ j, 0 ≤ a j) {𝒬 : ∀ j : Fin n, Finset (C.cells (j + 1) (t.label.succ_le_k j)).Idx} {Y : Finset (Site C.size)}
    (h𝒬 : ∀ j, ∀ z ∈ 𝒬 j, (j : ℕ) + 1 ≤ t.label.cellLayer (t.label.succ_le_k j) ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ∧
      (C.pi (j + 1) (t.label.succ_le_k j)).sites ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) ⊆ Y) :
    ∑ j, ∑ z ∈ 𝒬 j, a j * (((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) ((C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) - (j + 1)))⁻¹) ^ 4 ≤
      ∑ i : Fin n, (∑ j : Fin n with j ≤ i, a j) * (t.layerCount (i + 1) (t.label.succ_le_k i) Y : ℝ) := by
  classical
  refine le_trans (sum_le_sum fun j _ => ?_) (t.sum_cubes_le ha (Y := Y)
    (𝒮 := fun j => (𝒬 j).image fun z => (C.pi (j + 1) (t.label.succ_le_k j)).cubeOf ((C.cells (j + 1) (t.label.succ_le_k j)).centre z)) fun j b hb => ?_)
  · obtain ⟨g, hg⟩ : ∃ g : (C.cells (j + 1) (t.label.succ_le_k j)).Idx → (C.pi (j + 1) (t.label.succ_le_k j)).Idx, g = fun z => (C.pi (j + 1) (t.label.succ_le_k j)).cubeOf
      ((C.cells (j + 1) (t.label.succ_le_k j)).centre z) := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ, f = fun b => a j * (((C.L : ℝ) ^ (t.label.cellLayer (t.label.succ_le_k j) b - (j + 1)))⁻¹) ^ 4 := ⟨_, rfl⟩
    -- the base points of one cube
    have hfib : ∀ b, (#{z ∈ 𝒬 j | g z = b} : ℝ) ≤ (C.M : ℝ) ^ 4 := fun b => by
      have h1 : {z ∈ 𝒬 j | g z = b} ⊆ (C.cells (j + 1) (t.label.succ_le_k j)).pointsIn ((C.pi (j + 1) (t.label.succ_le_k j)).unionSites {b}) := fun z hz => by
        have h2 := (mem_filter.1 hz).2
        rw [hg] at h2
        exact mem_pointsIn.2 (mem_unionSites.2 (mem_singleton.2 h2))
      have h3 := card_le_card h1
      rw [card_pointsIn_unionSites (C.cells_side_dvd_pi _), card_singleton, one_mul, CubeSystem.pi_side, Scales.cells_side, Nat.mul_div_cancel _ (pow_pos C.L_pos _)] at h3
      exact_mod_cast h3
    rw [← hg]
    calc _ = ∑ z ∈ 𝒬 j, f (g z) := by rw [hf, hg]
      _ = ∑ b ∈ (𝒬 j).image g, (#{z ∈ 𝒬 j | g z = b} : ℝ) * f b := by
        rw [sum_comp]
        exact sum_congr rfl fun b _ => nsmul_eq_mul _ _
      _ ≤ ∑ b ∈ (𝒬 j).image g, (C.M : ℝ) ^ 4 * f b := sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hfib b) (by rw [hf]; exact mul_nonneg (ha j) (by positivity))
      _ = _ := sum_congr rfl fun b _ => by rw [hf]; ring
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hb
    exact h𝒬 j z hz

end CoreTerm

end CoreLean.WilsonLoop

end
