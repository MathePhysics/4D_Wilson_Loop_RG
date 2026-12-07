import CoreLean.WilsonLoop.Proof.LatticeInvariance
import CoreLean.WilsonLoop.Proof.ProductMeasure

/-!
# Reflection positivity of the lattice theory

This file proves [WL] `lem:lattice-reflection-positivity`, the reflection positivity of the
Wilson action for the reflections in the hyperplanes of the lattice (Osterwalder and Seiler).

The lattice has `n = 2 m` sites per side.  The reflection `θ = θ_{μ,a}` replaces `x_μ` by
`2a - x_μ`; it fixes the two hyperplanes `{x_μ = a}` and `{x_μ = a + m}` and exchanges the two
halves of the torus which they bound.  A site `x` is located by its *level*, the number
`ℓ ∈ [0, n)` with `x_μ = a + ℓ`.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.reflection μ a`: the reflection `θ_{μ,a}`.
* `CoreLean.WilsonLoop.Reflection.level`: the level of a site.
* `CoreLean.WilsonLoop.Reflection.OnPlane`, `CoreLean.WilsonLoop.Reflection.OnPositive`: the
  sets `E₀` and `E₊` of positive bonds ([WL] `sec:lattice-reflection-positivity`).
* `CoreLean.WilsonLoop.Reflection.halfAction`: the half action `B` of [WL] `eq:half-action`.

## Main results

* `CoreLean.WilsonLoop.Reflection.re_action_eq`: `A = B + B ∘ θ`.
* `CoreLean.WilsonLoop.Reflection.halfAction_congr`: `B` is a function of the field on
  `E₊ ∪ E₀`.
* `CoreLean.WilsonLoop.Reflection.expect_mul_conj_pullback`: `𝔼[F · Θ F] ≥ 0` for every bounded
  measurable function `F` of the field on `E₊ ∪ E₀`.

## Implementation notes

* The bonds are the positive bonds `(ν, x)`, from `x` to `x + e_ν`, which are the coordinates
  of the space of the gauge fields.  The bond `(μ, x)` joins the levels `ℓ` and `ℓ + 1`, and it
  belongs to `E₊` if `ℓ < m`; a bond `(ν, x)` with `ν ≠ μ` lies in the hyperplane of the level
  `ℓ`, and it belongs to `E₊` if `0 < ℓ < m` and to `E₀` if `ℓ ∈ {0, m}`.
* The proof of the positivity is `MeasureTheory.integral_mul_conj_comp_eq`, applied to the
  function `F exp (-β B)` on the product of the copies of the group over the positive bonds.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} [NeZero n]

/-- The reflection `θ_{μ,a}`, which replaces `x_μ` by `2a - x_μ` ([WL], before `cor:symmetries`). -/
def LatticeSymm.reflection (μ : Fin 4) (a : ZMod n) : LatticeSymm n where
  perm := Equiv.refl _
  sign := fun ν ↦ decide (ν ≠ μ)
  shift := Pi.single μ (2 * a)

namespace Reflection

variable (μ : Fin 4) (a : ZMod n)

omit [NeZero n] in
theorem site_apply_self (x : Site n) : (LatticeSymm.reflection μ a).site x μ = 2 * a - x μ := by
  simp [LatticeSymm.reflection, LatticeSymm.site, LatticeSymm.eps]; ring

omit [NeZero n] in
theorem site_apply_of_ne (x : Site n) {ν : Fin 4} (hν : ν ≠ μ) :
    (LatticeSymm.reflection μ a).site x ν = x ν := by
  simp [LatticeSymm.reflection, LatticeSymm.site, LatticeSymm.eps, hν]

/-- The position of the hyperplane `{x_μ = const}` through `x`, counted from the reflection
hyperplane `{x_μ = a}`: the number `ℓ ∈ [0, n)` with `x_μ = a + ℓ`. -/
def level (x : Site n) : ℕ := (x μ - a).val

theorem level_lt (x : Site n) : level μ a x < n := ZMod.val_lt _

theorem level_reflect (x : Site n) :
    level μ a ((LatticeSymm.reflection μ a).site x) =
      if level μ a x = 0 then 0 else n - level μ a x := by
  unfold level
  rw [site_apply_self, show 2 * a - x μ - a = -(x μ - a) by ring, ZMod.neg_val]
  simp [ZMod.val_eq_zero]

theorem level_reflect_sub_unit (x : Site n) :
    level μ a ((LatticeSymm.reflection μ a).site x - unit n μ) = n - 1 - level μ a x := by
  unfold level
  have hlt := ZMod.val_lt (x μ - a)
  have e : (LatticeSymm.reflection μ a).site x μ - unit n μ μ - a =
      ((n - 1 - (x μ - a).val : ℕ) : ZMod n) := by
    rw [site_apply_self, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    simp [unit]; ring
  rw [Pi.sub_apply, e, ZMod.val_natCast_of_lt (by omega)]

omit [NeZero n] in
theorem level_add_unit_of_ne (x : Site n) {ρ : Fin 4} (hρ : ρ ≠ μ) :
    level μ a (x + unit n ρ) = level μ a x := by
  simp [level, unit, Pi.single_eq_of_ne hρ.symm]

theorem level_add_unit_self (x : Site n) (h : level μ a x + 1 < n) :
    level μ a (x + unit n μ) = level μ a x + 1 := by
  unfold level at h ⊢
  have e : (x + unit n μ) μ - a = ((x μ - a).val + 1 : ℕ) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp [unit]; ring
  rw [e, ZMod.val_natCast_of_lt h]

/-! ### The bonds on the reflection hyperplanes and on the positive side -/

variable (m : ℕ)

/-- The positive bond `(x, x + e_ν)` has both ends in the fixed hyperplanes `{x_μ = a}` and
`{x_μ = a + m}` of the reflection: the set `E₀` of [WL] `sec:lattice-reflection-positivity`. -/
def OnPlane (j : Fin 4 × Site n) : Prop :=
  j.1 ≠ μ ∧ (level μ a j.2 = 0 ∨ level μ a j.2 = m)

/-- The positive bond `(x, x + e_ν)` has both ends in the closed half `{a ≤ x_μ ≤ a + m}` of the
torus and not both in the fixed hyperplanes: the set `E₊` of [WL]
`sec:lattice-reflection-positivity`. -/
def OnPositive (j : Fin 4 × Site n) : Prop :=
  if j.1 = μ then level μ a j.2 < m else 0 < level μ a j.2 ∧ level μ a j.2 < m

instance : DecidablePred (OnPlane μ a m) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance : DecidablePred (OnPositive μ a m) := fun _ ↦ inferInstanceAs (Decidable (ite _ _ _))

omit [NeZero n] in
theorem not_onPlane_of_onPositive {j : Fin 4 × Site n} (h : OnPositive μ a m j) :
    ¬ OnPlane μ a m j := by
  rintro ⟨h1, h2⟩
  simp only [OnPositive, h1, ite_false] at h
  omega

variable {G : GaugeGroup N}

omit [NeZero n] in
theorem pullback_apply_of_ne (V : GField G n) {ν : Fin 4} (hν : ν ≠ μ) (x : Site n) :
    (LatticeSymm.reflection μ a).pullback V ν x = V ν ((LatticeSymm.reflection μ a).site x) := by
  simp [LatticeSymm.pullback, LatticeSymm.bond, LatticeSymm.reflection, hν]

omit [NeZero n] in
theorem pullback_apply_self (V : GField G n) (x : Site n) :
    (LatticeSymm.reflection μ a).pullback V μ x =
      (V μ ((LatticeSymm.reflection μ a).site x - unit n μ))⁻¹ := by
  refine Subtype.ext ?_
  simp [LatticeSymm.pullback, LatticeSymm.bond, LatticeSymm.reflection, GField.val, Config.val,
    GField.toConfig]

variable {μ a m}

/-- The reflection fixes the sites of its hyperplanes. -/
theorem site_eq_of_level (hn : n = 2 * m) {x : Site n}
    (h : level μ a x = 0 ∨ level μ a x = m) : (LatticeSymm.reflection μ a).site x = x := by
  funext ρ
  by_cases hρ : ρ = μ
  · subst hρ
    have e : x ρ - a = ((level ρ a x : ℕ) : ZMod n) := (ZMod.natCast_zmod_val _).symm
    have e2 : (2 : ZMod n) * ((level ρ a x : ℕ) : ZMod n) = 0 := by
      rcases h with h | h
      · simp [h]
      · rw [h, ← Nat.cast_ofNat, ← Nat.cast_mul, ← hn, ZMod.natCast_self]
    rw [site_apply_self]
    linear_combination -e2 - 2 * e
  · exact site_apply_of_ne μ a x hρ

/-- The reflection fixes the fields on the bonds of its hyperplanes. -/
theorem pullback_apply_of_onPlane (hn : n = 2 * m) (V : GField G n) {ν : Fin 4} {x : Site n}
    (h : OnPlane μ a m (ν, x)) : (LatticeSymm.reflection μ a).pullback V ν x = V ν x := by
  rw [pullback_apply_of_ne μ a V h.1, site_eq_of_level hn h.2]

/-- The reflected field on the bonds of the positive side is computed from the field on the
bonds of the negative side. -/
theorem pullback_apply_congr_of_onPositive (hn : n = 2 * m) {V W : GField G n}
    (hVW : ∀ ν x, ¬ OnPositive μ a m (ν, x) → ¬ OnPlane μ a m (ν, x) → V ν x = W ν x)
    {ν : Fin 4} {x : Site n} (h : OnPositive μ a m (ν, x)) :
    (LatticeSymm.reflection μ a).pullback V ν x = (LatticeSymm.reflection μ a).pullback W ν x := by
  have hlt := level_lt μ a x
  by_cases hν : ν = μ
  · subst hν
    simp only [OnPositive, ite_true] at h
    rw [pullback_apply_self, pullback_apply_self, hVW]
    · simp only [OnPositive, ite_true, level_reflect_sub_unit]; omega
    · simp [OnPlane]
  · simp only [OnPositive, hν, ite_false] at h
    rw [pullback_apply_of_ne μ a V hν, pullback_apply_of_ne μ a W hν, hVW]
    · simp only [OnPositive, hν, ite_false, level_reflect]; split_ifs <;> omega
    · simp only [OnPlane, level_reflect]; split_ifs <;> omega

/-! ### The half action -/

variable (μ a m)

/-- The weight of the plaquette `p_{μ'ν'}(x)` in the half action: one if it lies in the closed
positive half and not in the fixed hyperplanes, one half if it lies in the fixed hyperplanes,
and zero otherwise ([WL] `eq:half-action`). -/
def weight (μ' ν' : Fin 4) (x : Site n) : ℝ :=
  if μ' = μ ∨ ν' = μ then (if level μ a x < m then 1 else 0)
  else if 0 < level μ a x ∧ level μ a x < m then 1
  else if level μ a x = 0 ∨ level μ a x = m then 1 / 2 else 0

/-- The half action `B(U)` of [WL] `eq:half-action`: the part of the action which belongs to
the closed positive half of the torus, the plaquettes in the fixed hyperplanes of the reflection
being counted with the weight one half. -/
def halfAction (V : GField G n) : ℝ :=
  ∑ μ', ∑ ν', if μ' < ν' then
    ∑ x, weight μ a m μ' ν' x * (actionTerm V.toConfig μ' ν' x).re else 0

variable {μ a m}

theorem weight_add_weight (hn : n = 2 * m) {μ' ν' : Fin 4} (hlt : μ' < ν') (x : Site n) :
    weight μ a m μ' ν' x + weight μ a m μ' ν'
      (squareBase ((LatticeSymm.reflection μ a).site x) μ' (decide (μ' ≠ μ)) ν'
        (decide (ν' ≠ μ))) = 1 := by
  have hl := level_lt μ a x
  by_cases h1 : μ' = μ
  · have h2 : ν' ≠ μ := fun h ↦ hlt.ne (h1.trans h.symm)
    subst h1
    simp only [weight, squareBase, true_or, ite_true, ne_eq, not_true, decide_false,
      Bool.false_eq_true, ite_false, h2, not_false_eq_true, decide_true, add_zero,
      level_reflect_sub_unit]
    split_ifs <;> first | omega | norm_num
  · by_cases h2 : ν' = μ
    · subst h2
      simp only [weight, squareBase, or_true, ite_true, ne_eq, not_true, decide_false,
        Bool.false_eq_true, ite_false, h1, not_false_eq_true, decide_true, zero_add,
        level_reflect_sub_unit]
      split_ifs <;> first | omega | norm_num
    · simp only [weight, squareBase, h1, h2, or_self, ite_false, ne_eq, not_false_eq_true,
        decide_true, ite_true, add_zero, sub_zero, level_reflect]
      split_ifs <;> first | omega | norm_num

omit [NeZero n] in
theorem re_action_eq_sum [NeZero n] (U : Config N n) :
    (action U).re = ∑ μ', ∑ ν', if μ' < ν' then ∑ x, (actionTerm U μ' ν' x).re else 0 := by
  unfold action
  rw [Finset.sum_comm]
  conv_lhs => enter [1, 2, μ']; rw [Finset.sum_comm]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
  split_ifs <;> simp

/-- The action is the sum of the half action and of its reflection ([WL], the proof of
`lem:lattice-reflection-positivity`). -/
theorem re_action_eq (hn : n = 2 * m) (V : GField G n) :
    (action V.toConfig).re =
      halfAction μ a m V + halfAction μ a m ((LatticeSymm.reflection μ a).pullback V) := by
  rw [re_action_eq_sum, halfAction, halfAction, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν' _ ↦ ?_
  split_ifs with hlt
  swap
  · simp
  set θ := LatticeSymm.reflection μ a with hθ
  set T : Site n → ℝ := fun y ↦ (actionTerm V.toConfig μ' ν' y).re with hT
  set φ : Site n → Site n := fun x ↦
    squareBase (θ.site x) μ' (decide (μ' ≠ μ)) ν' (decide (ν' ≠ μ)) with hφ
  have hpull : ∀ x, (actionTerm (θ.pullback V).toConfig μ' ν' x).re = T (φ x) := fun x ↦ by
    rw [LatticeSymm.actionTerm_pullback]; rfl
  have hφsum : ∀ F : Site n → ℝ, ∑ x, F (φ x) = ∑ y, F y := fun F ↦
    Equiv.sum_comp (θ.siteEquiv.trans (Equiv.subRight _)) F
  simp only [hpull]
  calc ∑ x, T x = ∑ x, T (φ x) := (hφsum T).symm
    _ = ∑ x, (weight μ a m μ' ν' (φ x) * T (φ x) + weight μ a m μ' ν' x * T (φ x)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← add_mul, add_comm, weight_add_weight hn hlt, one_mul]
    _ = ∑ x, weight μ a m μ' ν' x * T x + ∑ x, weight μ a m μ' ν' x * T (φ x) := by
        rw [Finset.sum_add_distrib, hφsum fun y ↦ weight μ a m μ' ν' y * T y]

/-- The summand of the action for a plaquette depends on the field on its four bonds. -/
theorem actionTerm_congr {U U' : Config N n} {μ' ν' : Fin 4} {x : Site n}
    (h1 : U μ' x = U' μ' x) (h2 : U ν' (x + unit n μ') = U' ν' (x + unit n μ'))
    (h3 : U μ' (x + unit n ν') = U' μ' (x + unit n ν')) (h4 : U ν' x = U' ν' x) :
    actionTerm U μ' ν' x = actionTerm U' μ' ν' x := by
  simp only [actionTerm, plaq_eq, h1, h2, h3, h4]

/-- The half action is a function of the field on the bonds of the positive side and of the
fixed hyperplanes: it belongs to the algebra `𝒜₊` of [WL] `sec:lattice-reflection-positivity`. -/
theorem halfAction_congr (hn : n = 2 * m) {V W : GField G n}
    (hVW : ∀ ν x, OnPositive μ a m (ν, x) ∨ OnPlane μ a m (ν, x) → V ν x = W ν x) :
    halfAction μ a m V = halfAction μ a m W := by
  unfold halfAction
  refine Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ ?_
  split_ifs with hlt
  swap
  · rfl
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hw : weight μ a m μ' ν' x = 0
  · rw [hw, zero_mul, zero_mul]
  have hl := level_lt μ a x
  have key : ∀ ν y, (OnPositive μ a m (ν, y) ∨ OnPlane μ a m (ν, y)) →
      V.toConfig ν y = W.toConfig ν y := fun ν y h ↦
    congrArg Subtype.val (hVW ν y h)
  suffices hT : actionTerm V.toConfig μ' ν' x = actionTerm W.toConfig μ' ν' x by rw [hT]
  by_cases h1 : μ' = μ
  · have h2 : ν' ≠ μ := fun h ↦ hlt.ne (h1.trans h.symm)
    subst h1
    have hlev : level μ' a x < m := by
      by_contra hc
      exact hw (by simp [weight, hc])
    refine actionTerm_congr (key _ _ ?_) (key _ _ ?_) (key _ _ ?_) (key _ _ ?_)
    · left; simpa [OnPositive] using hlev
    · have := level_add_unit_self μ' a x (by omega)
      simp only [OnPositive, OnPlane, h2, ite_false, ne_eq, not_false_eq_true, true_and, this]
      omega
    · left; simpa [OnPositive, level_add_unit_of_ne μ' a x h2] using hlev
    · simp only [OnPositive, OnPlane, h2, ite_false, ne_eq, not_false_eq_true, true_and]
      omega
  · by_cases h2 : ν' = μ
    · subst h2
      have hlev : level ν' a x < m := by
        by_contra hc
        exact hw (by simp [weight, hc])
      refine actionTerm_congr (key _ _ ?_) (key _ _ ?_) (key _ _ ?_) (key _ _ ?_)
      · simp only [OnPositive, OnPlane, h1, ite_false, ne_eq, not_false_eq_true, true_and]
        omega
      · left; simpa [OnPositive, level_add_unit_of_ne ν' a x h1] using hlev
      · have := level_add_unit_self ν' a x (by omega)
        simp only [OnPositive, OnPlane, h1, ite_false, ne_eq, not_false_eq_true, true_and, this]
        omega
      · left; simpa [OnPositive] using hlev
    · have hlev : level μ a x ≤ m := by
        by_contra hc
        refine hw ?_
        simp only [weight, h1, h2, or_self, ite_false]
        split_ifs <;> first | omega | rfl
      have hcase : ∀ ν y, ν ≠ μ → level μ a y = level μ a x →
          (OnPositive μ a m (ν, y) ∨ OnPlane μ a m (ν, y)) := fun ν y hν hy ↦ by
        simp only [OnPositive, OnPlane, hν, ite_false, ne_eq, not_false_eq_true, true_and, hy]
        omega
      exact actionTerm_congr (key _ _ (hcase _ _ h1 rfl))
        (key _ _ (hcase _ _ h2 (level_add_unit_of_ne μ a x h1)))
        (key _ _ (hcase _ _ h1 (level_add_unit_of_ne μ a x h2))) (key _ _ (hcase _ _ h2 rfl))

/-! ### Reflection positivity -/

variable (μ a m) in
/-- The function `F` of the gauge field depends only on the field on the bonds of `E₊ ∪ E₀`:
it belongs to the algebra `𝒜₊` of [WL] `sec:lattice-reflection-positivity`, up to measurability and
boundedness. -/
def DependsOnPositive (F : GField G n → ℂ) : Prop :=
  ∀ V W, (∀ ν x, OnPositive μ a m (ν, x) ∨ OnPlane μ a m (ν, x) → V ν x = W ν x) → F V = F W

omit [NeZero n] in
theorem DependsOnPositive.const (c : ℂ) : DependsOnPositive μ a m (fun _ : GField G n ↦ c) :=
  fun _ _ _ ↦ rfl

omit [NeZero n] in
theorem DependsOnPositive.add {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V + F' V :=
  fun V W h ↦ congrArg₂ (· + ·) (hF V W h) (hF' V W h)

omit [NeZero n] in
theorem DependsOnPositive.sub {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V - F' V :=
  fun V W h ↦ congrArg₂ (· - ·) (hF V W h) (hF' V W h)

omit [NeZero n] in
theorem DependsOnPositive.mul {F F' : GField G n → ℂ} (hF : DependsOnPositive μ a m F)
    (hF' : DependsOnPositive μ a m F') : DependsOnPositive μ a m fun V ↦ F V * F' V :=
  fun V W h ↦ congrArg₂ (· * ·) (hF V W h) (hF' V W h)

omit [NeZero n] in
theorem DependsOnPositive.sum {ι : Type*} (s : Finset ι) {F : ι → GField G n → ℂ}
    (hF : ∀ i ∈ s, DependsOnPositive μ a m (F i)) :
    DependsOnPositive μ a m fun V ↦ ∑ i ∈ s, F i V :=
  fun V W h ↦ Finset.sum_congr rfl fun i hi ↦ hF i hi V W h

variable (μ a m) in
theorem continuous_halfAction : Continuous (halfAction μ a m : GField G n → ℝ) := by
  unfold halfAction
  refine continuous_finsetSum _ fun μ' _ ↦ continuous_finsetSum _ fun ν' _ ↦ ?_
  split_ifs
  · exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul
      (Complex.continuous_re.comp ((continuous_actionTerm μ' ν' x).comp
        GField.continuous_toConfig))
  · exact continuous_const

variable [CompactSpace G.carrier]

open scoped ComplexConjugate in
/-- **Reflection positivity of the lattice theory** (Osterwalder and Seiler;
[WL] `lem:lattice-reflection-positivity`).  Let `n = 2 m`, and let `θ` be the reflection
`x_μ ↦ 2a - x_μ` of the lattice with `n` sites per side.  For every bounded measurable function
`F` of the gauge field on the bonds of the closed positive half of the torus,
`𝔼[F · Θ F] ≥ 0`, where `(Θ F)(U) = conj (F(θ U))`. -/
theorem expect_mul_conj_pullback (hn : n = 2 * m) (β : ℝ) {F : GField G n → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ V, ‖F V‖ ≤ C)
    (hdep : DependsOnPositive μ a m F) :
    ∃ r : ℝ, 0 ≤ r ∧ expect G n β
      (fun V ↦ F V * conj (F ((LatticeSymm.reflection μ a).pullback V))) = r := by
  set θ := LatticeSymm.reflection μ a with hθ
  -- the function `f = F exp (-β B)`
  set f : GField G n → ℂ := fun V ↦ (Real.exp (-β * halfAction μ a m V) : ℂ) * F V with hf
  have hexpc : Continuous fun V : GField G n ↦ Real.exp (-β * halfAction μ a m V) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_halfAction μ a m))
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hexpc.continuousOn
  have hfm : Measurable f := (Complex.measurable_ofReal.comp hexpc.measurable).mul hF
  have hfC : ∀ V, ‖f V‖ ≤ D * C := fun V ↦ by
    rw [hf, norm_mul, Complex.norm_real]
    exact mul_le_mul (hD V (Set.mem_univ _)) (hC V) (norm_nonneg _)
      ((norm_nonneg _).trans (hD V (Set.mem_univ _)))
  have hfdep : ∀ V W, (∀ ν x, OnPositive μ a m (ν, x) ∨ OnPlane μ a m (ν, x) → V ν x = W ν x) →
      f V = f W := fun V W h ↦ by
    simp only [hf, halfAction_congr hn h, hdep V W h]
  have hint : ∀ V, (Real.exp (-β * (action V.toConfig).re) : ℂ) *
      (F V * conj (F (θ.pullback V))) = f V * conj (f (θ.pullback V)) := fun V ↦ by
    simp only [hf, map_mul, Complex.conj_ofReal, re_action_eq hn (μ := μ) (a := a) V, mul_add,
      Real.exp_add, Complex.ofReal_mul]
    ring
  -- the field as a function on the set of the positive bonds
  set e := MeasurableEquiv.curry (Fin 4) (Site n) G.carrier with he
  have hc : MeasurePreserving e (Measure.pi fun _ ↦ haar G) (haarField G n) :=
    measurePreserving_curry fun _ _ ↦ haar G
  have hΘ : MeasurePreserving (fun W ↦ e.symm (θ.pullback (e W))) (Measure.pi fun _ ↦ haar G)
      (Measure.pi fun _ ↦ haar G) :=
    hc.symm.comp ((θ.measurePreserving_pullback (G := G)).comp hc)
  have key := integral_mul_conj_comp_eq (haar G) {j | OnPositive μ a m j} {j | OnPlane μ a m j}
    (Set.disjoint_left.2 fun _ ↦ not_onPlane_of_onPositive μ a m) hΘ
    (fun W j hj ↦ pullback_apply_of_onPlane hn (e W) hj)
    (fun V W h j hj ↦ pullback_apply_congr_of_onPositive hn (fun ν x ↦ h (ν, x)) hj)
    (hfm.comp e.measurable) (fun W ↦ hfC (e W))
    (fun V W h ↦ hfdep _ _ fun ν x ↦ h (ν, x))
  have hnum : ∫ V, (Real.exp (-β * (action V.toConfig).re) : ℂ) *
      (F V * conj (F (θ.pullback V))) ∂haarField G n =
      ((∫ W, ‖planeMean (haar G) {j | OnPlane μ a m j} (f ∘ e) W‖ ^ 2
        ∂(Measure.pi fun _ ↦ haar G) : ℝ) : ℂ) := by
    simp only [hint]
    rw [← hc.integral_comp' (fun V ↦ f V * conj (f (θ.pullback V)))]
    simpa using key
  refine ⟨(∫ W, ‖planeMean (haar G) {j | OnPlane μ a m j} (f ∘ e) W‖ ^ 2
      ∂(Measure.pi fun _ ↦ haar G)) / partitionFunction G n β,
    div_nonneg (integral_nonneg fun W ↦ sq_nonneg _) (partitionFunction_pos G β).le, ?_⟩
  unfold expect
  rw [hnum, Complex.ofReal_div]
  rfl

open scoped ComplexConjugate in
/-- `𝔼[Θ F]` is the complex conjugate of `𝔼[F]`
([WL] `lem:lattice-reflection-positivity`, first assertion). -/
theorem expect_conj_pullback (β : ℝ) (F : GField G n → ℂ) :
    expect G n β (fun V ↦ conj (F ((LatticeSymm.reflection μ a).pullback V))) =
      conj (expect G n β F) := by
  rw [← expect_conj]
  exact (LatticeSymm.reflection μ a).expect_comp_pullback β fun V ↦ conj (F V)

open scoped ComplexConjugate in
/-- The form `(F, F') ↦ 𝔼[F · Θ F']` is positive semidefinite on the bounded measurable
functions of the field on the bonds of the closed positive half ([WL], after
`lem:lattice-reflection-positivity`). -/
theorem expect_sum_mul_conj_pullback (hn : n = 2 * m) (β : ℝ) {ι : Type*} [Fintype ι]
    {F : ι → GField G n → ℂ} (hF : ∀ i, Measurable (F i)) {C : ℝ} (hC : ∀ i V, ‖F i V‖ ≤ C)
    (hdep : ∀ i, DependsOnPositive μ a m (F i)) (c : ι → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, c i * conj (c j) * expect G n β
      (fun V ↦ F i V * conj (F j ((LatticeSymm.reflection μ a).pullback V))) = r := by
  set θ := LatticeSymm.reflection μ a with hθ
  set Fc : GField G n → ℂ := fun V ↦ ∑ i, c i * F i V with hFc
  have hFcm : Measurable Fc :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hF i)
  have hFcC : ∀ V, ‖Fc V‖ ≤ ∑ i, ‖c i‖ * |C| := fun V ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC i V).trans (le_abs_self C)) (norm_nonneg _))
  have hFcdep : DependsOnPositive μ a m Fc :=
    DependsOnPositive.sum _ fun i _ ↦ (DependsOnPositive.const (c i)).mul (hdep i)
  obtain ⟨r, hr, hr'⟩ := expect_mul_conj_pullback hn β hFcm hFcC hFcdep
  refine ⟨r, hr, ?_⟩
  rw [← hr']
  have hterm : ∀ i j, Integrable (fun V ↦ c i * conj (c j) * (F i V * conj (F j (θ.pullback V))))
      (gibbsMeasure G n β) := fun i j ↦
    integrable_gibbsMeasure_of_bound G β
      (measurable_const.mul ((hF i).mul (Complex.continuous_conj.measurable.comp
        ((hF j).comp θ.measurableEmbedding_pullback.measurable))))
      (C := ‖c i * conj (c j)‖ * (|C| * |C|)) fun V ↦ by
        rw [norm_mul _ (_ * _), norm_mul (F i V), RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (mul_le_mul ((hC i V).trans (le_abs_self C))
          ((hC j _).trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg C)) (norm_nonneg _)
  have hexp : (fun V ↦ Fc V * conj (Fc (θ.pullback V))) =
      fun V ↦ ∑ i, ∑ j, c i * conj (c j) * (F i V * conj (F j (θ.pullback V))) := by
    funext V
    simp only [hFc, map_sum, map_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, expect_finset_sum G β _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expect_finset_sum G β _ fun j _ ↦ hterm i j]
  exact Finset.sum_congr rfl fun j _ ↦ (expect_const_mul G β _ _).symm

end Reflection

end WilsonLoop

end CoreLean
