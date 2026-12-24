module

public import CoreLean.RetainedFluctuationPropagatorReal
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! Positivity of the real fine precision along a current path. -/

namespace CoreLean.WalkLocal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem positive_of_nonnegative_on_invertible
    (B : LinearMap.BilinForm ℝ E) (T : Module.End ℝ E)
    (hSep : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hSymm : ∀ x y, B x (T y) = B y (T x))
    (hSurj : Function.Surjective T)
    (hNonneg : ∀ x, 0 ≤ B x (T x)) :
    ∀ x ≠ 0, 0 < B x (T x) := by
  intro x hx
  by_contra! hn
  have hZero : B x (T x) = 0 := le_antisymm hn (hNonneg x)
  apply hx (hSep x ?_)
  intro z
  obtain ⟨y, rfl⟩ := hSurj z
  let c := B x (T y)
  let d := B y (T y)
  have hd : 0 ≤ d := hNonneg y
  have hd₁ : 0 < d + 1 := by linarith
  let s := -c / (d + 1)
  have hNonneg' : 0 ≤ B (x + s • y) (T (x + s • y)) := hNonneg _
  have hEq : B (x + s • y) (T (x + s • y)) * (d + 1)^2 = -(c^2) * (d + 2) := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hZero, ← hSymm x y, smul_eq_mul, zero_add]
    dsimp only [s, c, d] at hd₁ ⊢
    field_simp [hd₁.ne']
    <;> ring
  have hProduct := mul_nonneg hNonneg' (sq_nonneg (d + 1))
  rw [hEq] at hProduct
  by_contra hz
  have hc : 0 < c^2 := sq_pos_of_ne_zero hz
  have hd₂ : 0 < d + 2 := by linarith
  have hNeg : -(c^2) * (d + 2) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hd₂
  exact (not_lt_of_ge hProduct) hNeg
-- Use the compact unit sphere to avoid changing the norm on the real space.
/-- A continuous family of symmetric bilinear precisions remains
positive along an invertible path starting at a positive precision. -/
theorem retainedFluctuation_bilinear_posdef_path
    (B : LinearMap.BilinForm ℝ E) (T : unitInterval → Module.End ℝ E)
    (hSep : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hCont : Continuous fun p : unitInterval × E => B p.2 (T p.1 p.2))
    (hSymm : ∀ t x y, B x (T t y) = B y (T t x))
    (hSurj : ∀ t, Function.Surjective (T t))
    (h0 : ∀ x ≠ 0, 0 < B x (T 0 x)) :
    ∀ t x, x ≠ 0 → 0 < B x (T t x) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let A : Set unitInterval := {t | ∀ x ≠ 0, 0 < B x (T t x)}
  have hEq : A = ⋂ x : E, {t : unitInterval | 0 ≤ B x (T t x)} := by
    ext t
    simp only [A, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h x
      by_cases hx : x = 0
      · simp [hx]
      · exact (h x hx).le
    · intro h
      exact positive_of_nonnegative_on_invertible B (T t) hSep (hSymm t) (hSurj t) h
  have hClosed : IsClosed A := by
    rw [hEq]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      (hCont.comp (continuous_id.prodMk continuous_const))
  have hOpen : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    let U : Set (unitInterval × E) := {p | 0 < B p.2 (T p.1 p.2)}
    have hU : IsOpen U := isOpen_lt continuous_const hCont
    have hSubset : ({t} : Set unitInterval) ×ˢ Metric.sphere (0 : E) 1 ⊆ U := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      have hs' : s = t := hs
      subst s
      have hx' : x ≠ 0 := by
        intro hz
        subst x
        simp at hx
      exact ht x hx'
    obtain ⟨W, Z, hW, _, htW, hZ, hWZ⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : E) 1) hU hSubset
    refine Filter.mem_of_superset (hW.mem_nhds (htW (Set.mem_singleton t))) ?_
    intro s hs x hx
    let u := ‖x‖⁻¹ • x
    have hNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : u ∈ Metric.sphere (0 : E) 1 := by
      change dist (‖x‖⁻¹ • x) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNorm.le),
        inv_mul_cancel₀ hNorm.ne']
    have hMem : (s, u) ∈ U := hWZ (show (s, u) ∈ W ×ˢ Z from ⟨hs, hZ hu⟩)
    have hPos : 0 < B u (T s u) := hMem
    have hSc : B x (T s x) = ‖x‖^2 * B u (T s u) := by
      simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    rw [hSc]
    positivity
  rcases isClopen_iff.1 (show IsClopen A from ⟨hClosed, hOpen⟩) with h | h
  · have hz : (0 : unitInterval) ∈ A := h0
    rw [h] at hz
    exact False.elim (Set.notMem_empty _ hz)
  · intro t
    have ht : t ∈ A := by rw [h]; trivial
    exact ht

end

end CoreLean.WalkLocal
