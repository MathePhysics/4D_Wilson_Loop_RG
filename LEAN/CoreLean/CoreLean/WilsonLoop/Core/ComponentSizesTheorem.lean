module

public import CoreLean.WilsonLoop.Core.ComponentStep
public import CoreLean.WilsonLoop.Core.RareStepsDepth

/-!
# Sizes of components and rare steps

Core, `def:component-sizes`, `lem:component-sizes`. We measure both unions in the
fine grid when comparing distances. The estimates on boxes hold for every period.
Only the last two fields require a small final reference coupling.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-- The four parts of Core `lem:component-sizes`, uniform in the system of parameters
at fixed constants and scale ratio. -/
structure ComponentSizesResult (a : AdmissibleConstants) (L : ℕ) : Prop where
  radii : ∀ (C : CubeSystem) (j : ℕ), j + 1 ≤ C.k →
    (C.R (j + 1) = C.R j ∨ C.R j = C.L * C.R (j + 1)) ∧
    (¬ C.IsRareStep j → C.rSide (j + 1) = C.L * C.rSide j) ∧
    (C.IsRareStep j → C.rSide (j + 1) = C.rSide j)
  separation : ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ →
    ∀ {i j : ℕ}, i < j → j + 1 ≤ S.k → S.IsRareStep i → S.IsRareStep j →
      Real.exp ((1 - (S.L : ℝ) ^ (-a.r⁻¹)) * Real.log (ĝ i ^ (-2 : ℤ)) - 1) <
        ((j + 1 - i : ℕ) : ℝ)
  boxes : ∀ {m : ℕ} [NeZero m] {Z : Finset (Fin 4 → ZMod m)}, IsTouchConn Z →
    #Z ≤ 52 ^ 4 * boxCount Z ∧ (boxCount Z ≤ 2 → IsSmall 100 Z) ∧
    (∀ {s : ℝ}, 0 < s → ∀ b : RealBox m, cubes s m Z ⊆ b.toSet s 100 → boxCount Z ≤ 16)
  step : ∀ (C : CubeSystem), C.L = L → ∀ (j : ℕ) (hj : j + 1 ≤ C.k),
    let g := C.r j (Nat.le_of_succ_le hj)
    let G := C.r (j + 1) hj
    ∀ Z : Finset g.Idx, IsTouchConn Z →
      let W := componentStep g G Z
      IsTouchConn W ∧
      (∀ x ∈ cubes (C.rSide j) g.num (CubeGrid.refine g G W),
        ∃ y ∈ cubes (C.rSide j) g.num Z, dist x y ≤ 11 * C.rSide (j + 1)) ∧
      (∀ w : ℕ, IsSmall w Z → ∃ v : ℕ, IsSmall v W ∧
        v * C.rSide (j + 1) ≤ w * C.rSide j + 22 * C.rSide (j + 1)) ∧
      (¬ C.IsRareStep j → 4 * boxCount W ≤ boxCount Z + 4) ∧
      (C.IsRareStep j → boxCount W ≤ 16 * boxCount Z)
  gap : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
    S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L →
    ∀ ⦃i j : ℕ⦄, i < j → j + 1 ≤ S.k → S.IsRareStep i → S.IsRareStep j → 10 ≤ j - i
  depth : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
    S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ j ≤ S.k,
    (S.eR (j - 1) + 1 ≤ j → S.IsDepthStart j (S.depthStart j)) ∧
    S.depthStart j ≤ S.eR (j - 1) + 2 ∧
    (max (S.depth a ĝ j) (S.eR (j - 1) + 1) : ℕ) ≤
      a.depthLogCoeff L * (1 + Real.log (Real.log (ĝ j ^ (-2 : ℤ))))

/-- A real containing cube can be rounded down (Core, `lem:component-sizes`(ii)).
Test each grid cube halfway between the fractional offset and the upper face. -/
theorem Cubes.isSmall_of_subset_toSet {m w : ℕ} [NeZero m] {s : ℝ} (hs : 0 < s)
    {Z : Finset (Fin 4 → ZMod m)} {b : RealBox m} (h : cubes s m Z ⊆ b.toSet s w) :
    IsSmall w Z := by
  refine isSmall_iff_exists_subset_box.2 ⟨b.corner, fun z hz ↦ ?_⟩
  let p := fun μ ↦ CoreLean.lift s z μ + s * (b.offset μ : ℝ) / 2
  have hp : CoreLean.proj s m p ∈ cube s m z := by
    have he : cube s m z =
        CoreLean.proj s m '' Metric.closedBall (CoreLean.lift s z) (s / 2) :=
      Contracted.Grid.cube_eq_image (g := Contracted.Grid.unitGrid s m hs) z
    rw [he]
    refine ⟨p, Metric.mem_closedBall.2 ((dist_pi_le_iff (by positivity)).2 fun μ ↦ ?_), rfl⟩
    rw [Real.dist_eq, show p μ - CoreLean.lift s z μ = s * (b.offset μ : ℝ) / 2 from
      add_sub_cancel_left _ _, abs_of_nonneg (by have := (b.offset μ).property.1; positivity)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hs.le
      (b.offset μ).property.2.le) (by norm_num)
  obtain ⟨x, hx, he⟩ := h (Set.mem_iUnion₂.2 ⟨z, hz, hp⟩)
  refine mem_box.2 fun μ ↦ mem_arc_iff_exists_int.2 ?_
  have heq : (x μ : AddCircle (s * m)) = (p μ : AddCircle (s * m)) := congrFun he μ
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at heq
  obtain ⟨k, hk⟩ := heq
  rw [zsmul_eq_mul] at hk
  let d : ℤ := ((z μ).val : ℤ) - (b.corner μ).val + k * m
  have hd : x μ = CoreLean.lift s b.corner μ + s * ((d : ℝ) + (b.offset μ : ℝ) / 2) := by
    simp only [p, CoreLean.lift, d] at hk ⊢
    push_cast
    linear_combination -hk
  have ha := mul_nonneg hs.le (b.offset μ).property.1
  have hb := mul_lt_of_lt_one_right hs (b.offset μ).property.2
  have hl : (-1 : ℝ) < d := (mul_lt_mul_iff_right₀ hs).mp (by
    linarith only [hd, ha, hs, (hx μ).1])
  have hu : (d : ℝ) < w := (mul_lt_mul_iff_right₀ hs).mp (by
    linarith only [hd, hb, (hx μ).2])
  have hl' : (-1 : ℤ) < d := by exact_mod_cast hl
  exact ⟨d, by omega, by exact_mod_cast hu, by simp [d]⟩

/-- **Sizes of components and rare steps** (Core, `lem:component-sizes`(i)–(iv)). -/
theorem component_sizes (a : AdmissibleConstants) {L : ℕ} (hL : 28 ≤ L) :
    ComponentSizesResult a L := by
  have h : 1 < L := by omega
  constructor
  · intro C j hj
    exact ⟨C.R_succ_eq_or hj, C.rSide_succ_of_not_isRareStep hj, C.rSide_succ_of_isRareStep hj⟩
  · intro S ĝ ha i j hij hj hiR hjR
    exact ha.exp_lt_sub_of_rare hij hj ((S.isRareStep_iff (Nat.le_trans hij (Nat.le_of_succ_le hj))).1 hiR)
      ((S.isRareStep_iff hj).1 hjR)
  · intro m _ Z hZ
    refine ⟨card_le_mul_boxCount Z, hZ.isSmall_of_boxCount_le_two, ?_⟩
    intro s hs b hb
    exact (isSmall_of_subset_toSet (w := 100) hs (by simpa using hb)).boxCount_le
  · intro C he j hj g G Z hZ W
    have hd : g.side ∣ G.side := C.r_side_dvd_r_of_le (Nat.le_succ j) hj
    have hs : 0 < C.rSide j := by
      rw [C.rSide_eq (Nat.le_of_succ_le hj)]
      exact mul_pos (by exact_mod_cast g.side_pos) (C.spacing_pos 0)
    have hr : C.rSide (j + 1) = C.rSide j * (G.side / g.side : ℕ) := by
      rw [C.rSide_eq hj, C.rSide_eq (Nat.le_of_succ_le hj), mul_right_comm,
        ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    refine ⟨hZ.componentStep hd, ?_, ?_,
      fun ho ↦ CubeSystem.four_mul_boxCount_componentStep_le_of_ordinary hj (he.symm ▸ hL) ho hZ,
      fun hr ↦ CubeSystem.boxCount_componentStep_le_of_rare hj hr Z⟩
    · intro x hx
      rw [hr]
      exact exists_dist_le_of_mem_componentStep hd hs hx
    · intro w hw
      refine ⟨_, isSmall_componentStep hd hw, ?_⟩
      rw [Nat.cast_add, Nat.cast_ofNat, add_mul, add_le_add_iff_right, hr,
        ← mul_assoc, mul_right_comm, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self w _) hs.le
  · filter_upwards [a.eventually_ten_le_sub_of_rare h] with γ hg S ĝ ha hγ he i j hij hj hiR hjR
    exact hg ha hγ he hij hj ((S.isRareStep_iff (Nat.le_trans hij (Nat.le_of_succ_le hj))).1 hiR)
      ((S.isRareStep_iff hj).1 hjR)
  · filter_upwards [a.eventually_isDepthStart_depthStart h, a.eventually_depthStart_le h,
      a.eventually_depth_le_log h] with γ hs hb hd S ĝ ha hγ he j hj
    exact ⟨hs ha hγ he j hj, hb ha hγ he j hj, hd ha hγ he j hj⟩

end CoreLean.WilsonLoop
