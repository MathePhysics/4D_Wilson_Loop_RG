module

public import CoreLean.WilsonLoop.Core.BondCurvature

/-!
# The bonds which leave a box

A function on the bonds of `ℤ⁴` near the surface of a box vanishes on the bonds outside the box and on the bond at its first corner in the direction `0`. The other bonds which cross
the surface are joined to this one by plaquettes, two of whose sides are such bonds. So the function is bounded on them by its values on the surface of the box and by its curvature
(the repair of the Core, `lem:box-tree-values`, for the bonds of `𝐁₀` which cross the boundary of `Λ_X`).

* `SurfaceBound.norm_crossing_le`: the bound on the bonds which cross the surface.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.BoxOutward

variable {E : Type*} [NormedAddCommGroup E] {ℓ : Fin 4 → ℕ}

/-- The points of the box `∏ {0, …, ℓ_μ - 1}`. -/
def Inside (ℓ : Fin 4 → ℕ) (m : Fin 4 → ℤ) : Prop := ∀ ν, 0 ≤ m ν ∧ m ν < ℓ ν

/-- The points at the distance at most one from the box, and at most one inside it. -/
def Near (ℓ : Fin 4 → ℕ) (m : Fin 4 → ℤ) : Prop := (∀ ν, -1 ≤ m ν ∧ m ν ≤ ℓ ν) ∧ ∃ ν, m ν ≤ 0 ∨ (ℓ ν : ℤ) - 1 ≤ m ν

/-- The bounds of a function near the surface of a box: at most `κ` on the bonds in the box, zero outside it, with the curvature at most `e`, and zero on the bond at the first corner. -/
structure SurfaceBound (ℓ : Fin 4 → ℕ) (F : Fin 4 → (Fin 4 → ℤ) → E) (κ e : ℝ) : Prop where
  inside : ∀ μ m, Near ℓ m → Near ℓ (m + Pi.single μ 1) → Inside ℓ m → Inside ℓ (m + Pi.single μ 1) → ‖F μ m‖ ≤ κ
  outside : ∀ μ m, Near ℓ m → Near ℓ (m + Pi.single μ 1) → ¬Inside ℓ m → ¬Inside ℓ (m + Pi.single μ 1) → F μ m = 0
  curvature : ∀ μ ν m, μ ≠ ν → Near ℓ m → Near ℓ (m + Pi.single μ 1) → Near ℓ (m + Pi.single ν 1) → Near ℓ (m + Pi.single μ 1 + Pi.single ν 1) →
    ‖(F ν (m + Pi.single μ 1) - F ν m) - (F μ (m + Pi.single ν 1) - F μ m)‖ ≤ e
  root : F 0 (-Pi.single 0 1) = 0

variable {F : Fin 4 → (Fin 4 → ℤ) → E} {κ e : ℝ}

/-! ### The points near the surface -/

section Points

variable {m : Fin 4 → ℤ} {μ ν : Fin 4}

theorem Inside.near (hm : Inside ℓ m) (hμ : m μ = 0 ∨ m μ = ℓ μ - 1) : Near ℓ m :=
  ⟨fun i => by have := hm i; omega, μ, by omega⟩

theorem Inside.near_sub (hm : Inside ℓ m) (hμ : m μ = 0) : Near ℓ (m - Pi.single μ 1) := by
  refine ⟨fun i => ?_, μ, .inl (by simp [hμ])⟩
  have := hm i
  rcases eq_or_ne i μ with rfl | h <;> simp_all <;> omega

theorem Inside.near_add (hm : Inside ℓ m) (hμ : m μ = ℓ μ - 1) : Near ℓ (m + Pi.single μ 1) := by
  refine ⟨fun i => ?_, μ, .inr (by simp [hμ])⟩
  have := hm i
  rcases eq_or_ne i μ with rfl | h <;> simp_all <;> omega

theorem Inside.near_sub_sub (hm : Inside ℓ m) (hμν : μ ≠ ν) (hμ : m μ = 0) (hν : m ν = 0) : Near ℓ (m - Pi.single μ 1 - Pi.single ν 1) := by
  refine ⟨fun i => ?_, μ, .inl (by simp [hμ, hμν])⟩
  have := hm i
  rcases eq_or_ne i μ with rfl | h <;> rcases eq_or_ne i ν with rfl | h' <;> simp_all <;> omega

theorem Inside.near_add_sub (hm : Inside ℓ m) (hμν : μ ≠ ν) (hμ : m μ = ℓ μ - 1) (hν : m ν = 0) : Near ℓ (m + Pi.single μ 1 - Pi.single ν 1) := by
  refine ⟨fun i => ?_, μ, .inr (by simp [hμ, hμν])⟩
  have := hm i
  rcases eq_or_ne i μ with rfl | h <;> rcases eq_or_ne i ν with rfl | h' <;> simp_all <;> omega

theorem not_inside_of_lt {i : Fin 4} (h : m i < 0) : ¬Inside ℓ m := fun h1 => by have := h1 i; omega

theorem not_inside_of_le {i : Fin 4} (h : (ℓ i : ℤ) ≤ m i) : ¬Inside ℓ m := fun h1 => by have := h1 i; omega

theorem Inside.sub (hm : Inside ℓ m) (hν : 0 < m ν) : Inside ℓ (m - Pi.single ν 1) := fun i => by
  have := hm i
  rcases eq_or_ne i ν with rfl | h <;> simp_all <;> omega

end Points

/-! ### The steps -/

/-- One step along a face: the plaquette with the corners `z`, `a`, `b`, `c`, whose sides `(z, a)` and `(b, c)` of the direction `μ` cross the surface. -/
theorem SurfaceBound.step_le (H : SurfaceBound ℓ F κ e) {μ ν : Fin 4} (hμν : μ ≠ ν) {z a b c : Fin 4 → ℤ} (ha : a = z + Pi.single μ 1) (hb : b = z + Pi.single ν 1)
    (hc : c = a + Pi.single ν 1) (h₁ : Near ℓ z) (h₂ : Near ℓ a) (h₃ : Near ℓ b) (h₄ : Near ℓ c) (hs : ‖F ν a - F ν z‖ ≤ κ) : ‖F μ b‖ ≤ ‖F μ z‖ + (κ + e) := by
  subst ha hb hc
  have h := H.curvature μ ν z hμν h₁ h₂ h₃ h₄
  have e1 : F μ (z + Pi.single ν 1) = F μ z + ((F ν (z + Pi.single μ 1) - F ν z) - ((F ν (z + Pi.single μ 1) - F ν z) - (F μ (z + Pi.single ν 1) - F μ z))) := by abel
  rw [e1]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add hs h)))

/-- One step along a first face. -/
theorem SurfaceBound.low_step (H : SurfaceBound ℓ F κ e) {μ ν : Fin 4} (hμν : μ ≠ ν) {m : Fin 4 → ℤ} (hm : Inside ℓ m) (hμ : m μ = 0) (hν : 0 < m ν) :
    ‖F μ (m - Pi.single μ 1)‖ ≤ ‖F μ (m - Pi.single ν 1 - Pi.single μ 1)‖ + (κ + e) := by
  have h' := hm.sub hν
  have hμ' : (m - Pi.single ν 1 : Fin 4 → ℤ) μ = 0 := by simp [hμ, hμν]
  have e1 : m = m - Pi.single ν 1 + Pi.single ν 1 := by abel
  have n1 := h'.near_sub hμ'
  have n2 := h'.near (.inl hμ')
  have n4 := hm.near (.inl hμ)
  refine H.step_le hμν (a := m - Pi.single ν 1) (c := m) (by abel) (by abel) e1 n1 n2 (hm.near_sub hμ) n4 ?_
  rw [H.outside ν _ n1 (by rw [show m - Pi.single ν 1 - Pi.single μ 1 + Pi.single ν 1 = m - Pi.single μ 1 by abel]; exact hm.near_sub hμ)
    (not_inside_of_lt (i := μ) (by simp [hμ, hμν])) (not_inside_of_lt (i := μ) (by simp [hμ, hμν])), sub_zero]
  exact H.inside ν _ n2 (e1 ▸ n4) h' (e1 ▸ hm)

/-- One step along a last face. -/
theorem SurfaceBound.high_step (H : SurfaceBound ℓ F κ e) {μ ν : Fin 4} (hμν : μ ≠ ν) {m : Fin 4 → ℤ} (hm : Inside ℓ m) (hμ : m μ = ℓ μ - 1) (hν : 0 < m ν) :
    ‖F μ m‖ ≤ ‖F μ (m - Pi.single ν 1)‖ + (κ + e) := by
  have h' := hm.sub hν
  have hμ' : (m - Pi.single ν 1 : Fin 4 → ℤ) μ = ℓ μ - 1 := by simp [hμ, hμν]
  have e1 : m = m - Pi.single ν 1 + Pi.single ν 1 := by abel
  have e2 : m + Pi.single μ 1 = m - Pi.single ν 1 + Pi.single μ 1 + Pi.single ν 1 := by abel
  have n1 := h'.near (.inr hμ')
  have n2 := h'.near_add hμ'
  have n3 := hm.near (.inr hμ)
  have n4 := hm.near_add hμ
  refine H.step_le hμν (a := m - Pi.single ν 1 + Pi.single μ 1) (c := m + Pi.single μ 1) rfl e1 e2 n1 n2 n3 n4 ?_
  rw [H.outside ν _ n2 (e2 ▸ n4) (not_inside_of_le (i := μ) (by simp [hμ, hμν])) (not_inside_of_le (i := μ) (by simp [hμ, hμν])), zero_sub, norm_neg]
  exact H.inside ν _ n1 (e1 ▸ n3) h' (e1 ▸ hm)

/-- From a first face to another one at a common point. -/
theorem SurfaceBound.corner_low_low (H : SurfaceBound ℓ F κ e) {μ ν : Fin 4} (hμν : μ ≠ ν) {m : Fin 4 → ℤ} (hm : Inside ℓ m) (hμ : m μ = 0) (hν : m ν = 0) :
    ‖F μ (m - Pi.single μ 1)‖ ≤ ‖F ν (m - Pi.single ν 1)‖ + e := by
  have n1 := hm.near_sub_sub hμν hμ hν
  have e1 : m - Pi.single μ 1 - Pi.single ν 1 + Pi.single μ 1 = m - Pi.single ν 1 := by abel
  have e2 : m - Pi.single μ 1 - Pi.single ν 1 + Pi.single ν 1 = m - Pi.single μ 1 := by abel
  have e3 : m - Pi.single ν 1 + Pi.single ν 1 = m := by abel
  have o1 : ¬Inside ℓ (m - Pi.single μ 1 - Pi.single ν 1) := not_inside_of_lt (i := μ) (by simp [hμ, hμν])
  have h := H.curvature μ ν _ hμν n1 (e1 ▸ hm.near_sub hν) (by rw [e2]; exact hm.near_sub hμ) (by rw [e1, e3]; exact hm.near (.inl hμ))
  rw [H.outside ν _ n1 (by rw [e2]; exact hm.near_sub hμ) o1 (by rw [e2]; exact not_inside_of_lt (i := μ) (by simp [hμ])),
    H.outside μ _ n1 (e1 ▸ hm.near_sub hν) o1 (by rw [e1]; exact not_inside_of_lt (i := ν) (by simp [hν])), e1, e2, sub_zero, sub_zero] at h
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl h)

/-- From a last face to a first one at a common point. -/
theorem SurfaceBound.corner_high_low (H : SurfaceBound ℓ F κ e) {μ ν : Fin 4} (hμν : μ ≠ ν) {m : Fin 4 → ℤ} (hm : Inside ℓ m) (hμ : m μ = ℓ μ - 1) (hν : m ν = 0) :
    ‖F μ m‖ ≤ ‖F ν (m - Pi.single ν 1)‖ + e := by
  have n1 := hm.near_sub hν
  have e1 : m - Pi.single ν 1 + Pi.single μ 1 = m + Pi.single μ 1 - Pi.single ν 1 := by abel
  have e2 : m - Pi.single ν 1 + Pi.single ν 1 = m := by abel
  have e3 : m + Pi.single μ 1 - Pi.single ν 1 + Pi.single ν 1 = m + Pi.single μ 1 := by abel
  have n2 := hm.near_add_sub hμν hμ hν
  have o2 : ¬Inside ℓ (m + Pi.single μ 1 - Pi.single ν 1) := not_inside_of_le (i := μ) (by simp [hμ, hμν])
  have h := H.curvature μ ν _ hμν n1 (e1 ▸ n2) (by rw [e2]; exact hm.near (.inr hμ)) (by rw [e1, e3]; exact hm.near_add hμ)
  rw [e1, e2, H.outside ν _ n2 (by rw [e3]; exact hm.near_add hμ) o2 (by rw [e3]; exact not_inside_of_le (i := μ) (by simp [hμ])),
    H.outside μ _ n1 (e1 ▸ n2) (not_inside_of_lt (i := ν) (by simp [hν])) (by rw [e1]; exact o2), sub_zero, zero_sub] at h
  have h2 := norm_le_norm_add_norm_sub (-F ν (m - Pi.single ν 1)) (F μ m)
  rw [norm_neg] at h2
  exact h2.trans (add_le_add le_rfl h)

/-! ### The bounds -/

theorem exists_pos_of_sum {m : Fin 4 → ℤ} {s : ℕ} (hm : Inside ℓ m) (hs : ∑ ν, m ν = (s + 1 : ℕ)) : ∃ ν, 0 < m ν := by
  by_contra! h
  have := sum_nonpos fun ν (_ : ν ∈ univ) => h ν
  omega

theorem sum_sub_single (m : Fin 4 → ℤ) (ν : Fin 4) : ∑ i, (m - Pi.single ν 1 : Fin 4 → ℤ) i = ∑ i, m i - 1 := by
  simp [sum_sub_distrib]

/-- **The first faces**: the bonds from outside the box to a point `m` with `m_μ = 0`. -/
theorem SurfaceBound.norm_low_le (H : SurfaceBound ℓ F κ e) (hκ : 0 ≤ κ) (he : 0 ≤ e) (s : ℕ) :
    ∀ (μ : Fin 4) (m : Fin 4 → ℤ), Inside ℓ m → m μ = 0 → ∑ ν, m ν = s → ‖F μ (m - Pi.single μ 1)‖ ≤ (s + 1) * (κ + e) := by
  induction s with
  | zero =>
    intro μ m hm hμ hs
    have h0 : m = 0 := by
      funext ν
      have h1 := (sum_eq_zero_iff_of_nonneg fun ν _ => (hm ν).1).1 (by exact_mod_cast hs) ν (mem_univ ν)
      simpa using h1
    subst h0
    have hr : ‖F 0 (0 - Pi.single 0 1)‖ = 0 := by rw [zero_sub, H.root, norm_zero]
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [hr]
      positivity
    · refine (H.corner_low_low hμ0 hm rfl rfl).trans ?_
      rw [hr]
      push_cast
      linarith only [hκ]
  | succ s ih =>
    intro μ m hm hμ hs
    obtain ⟨ν, hν⟩ := exists_pos_of_sum hm hs
    have hμν : μ ≠ ν := fun h => by rw [← h, hμ] at hν; exact lt_irrefl _ hν
    have h1 := ih μ _ (hm.sub hν) (by simp [hμ, hμν]) (by rw [sum_sub_single, hs]; push_cast; ring)
    refine (H.low_step hμν hm hμ hν).trans ?_
    push_cast
    linarith only [h1]

/-- **The last faces**: the bonds from a point `m` with `m_μ = ℓ_μ - 1` out of the box. -/
theorem SurfaceBound.norm_high_le (H : SurfaceBound ℓ F κ e) (hκ : 0 ≤ κ) (he : 0 ≤ e) (s : ℕ) :
    ∀ (μ : Fin 4) (m : Fin 4 → ℤ), Inside ℓ m → m μ = ℓ μ - 1 → ∑ ν, m ν = s → ‖F μ m‖ ≤ (s + 2) * (κ + e) := by
  induction s with
  | zero =>
    intro μ m hm hμ hs
    obtain ⟨ν, hν⟩ : ∃ ν, μ ≠ ν := ⟨if μ = 0 then 1 else 0, by split_ifs with h <;> simp [h]⟩
    have h1 := (sum_eq_zero_iff_of_nonneg fun ν _ => (hm ν).1).1 (by exact_mod_cast hs) ν (mem_univ ν)
    have h2 := H.norm_low_le hκ he 0 ν m hm h1 hs
    refine (H.corner_high_low hν hm hμ h1).trans ?_
    push_cast at h2 ⊢
    linarith only [h2, hκ]
  | succ s ih =>
    intro μ m hm hμ hs
    by_cases h : ∃ ν, μ ≠ ν ∧ 0 < m ν
    · obtain ⟨ν, hμν, hν⟩ := h
      have h1 := ih μ _ (hm.sub hν) (by simp [hμ, hμν]) (by rw [sum_sub_single, hs]; push_cast; ring)
      refine (H.high_step hμν hm hμ hν).trans ?_
      push_cast
      linarith only [h1]
    · push Not at h
      obtain ⟨ν, hν⟩ : ∃ ν, μ ≠ ν := ⟨if μ = 0 then 1 else 0, by split_ifs with h <;> simp [h]⟩
      have h1 : m ν = 0 := le_antisymm (h ν hν) (hm ν).1
      have h2 := H.norm_low_le hκ he (s + 1) ν m hm h1 hs
      refine (H.corner_high_low hν hm hμ h1).trans ?_
      push_cast at h2 ⊢
      linarith only [h2, hκ]

/-- **The bonds which cross the surface of a box** are bounded by the values in the box and by the curvature, with a factor of the order of the sides of the box. -/
theorem SurfaceBound.norm_crossing_le (H : SurfaceBound ℓ F κ e) (hκ : 0 ≤ κ) (he : 0 ≤ e) {K : ℕ} (hK : ∀ ν, ℓ ν ≤ K) {μ : Fin 4} {m : Fin 4 → ℤ}
    (h : (Inside ℓ m ∧ ¬Inside ℓ (m + Pi.single μ 1)) ∨ (¬Inside ℓ m ∧ Inside ℓ (m + Pi.single μ 1))) : ‖F μ m‖ ≤ (4 * K + 2) * (κ + e) := by
  have hsum : ∀ m', Inside ℓ m' → ∃ s : ℕ, ∑ ν, m' ν = s ∧ s ≤ 4 * K := fun m' hm' => by
    have h1 := sum_nonneg fun ν (_ : ν ∈ univ) => (hm' ν).1
    refine ⟨(∑ ν, m' ν).toNat, (Int.toNat_of_nonneg h1).symm, ?_⟩
    have h2 : ∑ ν, m' ν ≤ ∑ _ν : Fin 4, (K : ℤ) := sum_le_sum fun ν _ => ((hm' ν).2.le.trans (by exact_mod_cast hK ν))
    simp at h2
    omega
  have hc : 0 ≤ κ + e := add_nonneg hκ he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hμ : m μ = ℓ μ - 1 := by
      by_contra h3
      refine h2 fun i => ?_
      have := h1 i
      rcases eq_or_ne i μ with rfl | h <;> simp_all <;> omega
    obtain ⟨s, hs, hsK⟩ := hsum m h1
    refine (H.norm_high_le hκ he s μ m h1 hμ hs).trans (mul_le_mul_of_nonneg_right ?_ hc)
    have : (s : ℝ) ≤ 4 * K := by exact_mod_cast hsK
    linarith only [this]
  · have hμ : (m + Pi.single μ 1 : Fin 4 → ℤ) μ = 0 := by
      by_contra h3
      refine h1 fun i => ?_
      have := h2 i
      rcases eq_or_ne i μ with rfl | h <;> simp_all <;> omega
    obtain ⟨s, hs, hsK⟩ := hsum _ h2
    have h3 := H.norm_low_le hκ he s μ _ h2 hμ hs
    rw [add_sub_cancel_right] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hc)
    have : (s : ℝ) ≤ 4 * K := by exact_mod_cast hsK
    linarith only [this]

end CoreLean.WilsonLoop.BoxOutward
