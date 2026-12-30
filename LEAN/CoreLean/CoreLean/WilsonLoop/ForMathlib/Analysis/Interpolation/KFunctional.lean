module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The K-functional of two seminorms and the interpolation distance

For two seminorms `M`, `R` on an additive group and `t ≥ 0`, Peetre's **K-functional** is
`K_f(t) = inf_g {M (f - g) + t R g}`, and the **interpolation distance** of exponent `θ ∈ [0, 1]`
is `D_θ(f) = sup_{t > 0} t^{-θ} K_f(t)`.  This is `eq:interpolation-distance` of the Supplement
(section `sec:density-induction`), where `f` is a pair of readings of the two runs, `M f` the larger
of the separate suprema and `R f` the supremum of the difference at real arguments.  The point of
`D_θ` is that it is *linear* in the errors: an error which is inherited passes through linear maps
and integrals with a factor, and only a new error pays the power, by `D_θ ≤ M^{1-θ} R^θ`.

## Main definitions

* `kFunctional M R t f`: the K-functional `K_f(t)`.
* `interpDist M R θ f`: the interpolation distance `D_θ(f)`.

## Main statements

* `interpDist_add_le`, `interpDist_sum_le`, `interpDist_le_tsum`: subadditivity, for finite sums
  and for series; `interpDist_mono`: monotonicity in the two seminorms.
* `interpDist_le_rpow_mul_rpow`: `D_θ(f) ≤ M(f)^{1-θ} R(f)^θ`.
* `le_two_mul_interpDist`: `R(f) ≤ 2 D_θ(f)` if `R ≤ 2 M`.
* `interpDist_map_le`: a linear map with the bounds `A` in `M` and `B` in `R` costs at most
  `A^{1-θ} B^θ`; `interpDist_map_le_add` allows a displacement `ε`, which costs
  `A^{1-θ} B^θ (2ε)^θ M(f)`; `interpDist_map_le_exp` is the factor of `eq:coefficient-distance`, for
  an abstract map whose bounds in `M` and `R` are hypotheses.
* `le_sum_mul_kFunctional`: infima over finitely many approximants, chosen separately.
* `exists_dyadic_approximants`: approximants at the parameters `t = 2^j`.
* `le_mul_interpDist_of_le_rpow_mul_rpow`: a third seminorm `N ≤ c R^ϑ M^{1-ϑ}` is at most a
  multiple of `D_θ`, for `θ < ϑ`; `le_mul_interpDist_of_le_half`, uniformly for `θ ≤ ϑ / 2`.

## Implementation notes

The two definitions take functions `M R : V → ℝ`; the theorems take elements of a type with
`AddGroupSeminormClass`, so they apply to `Seminorm` and to `AddGroupSeminorm`.  In Mathlib the
file would stand in a new folder `Mathlib/Analysis/Interpolation/`, after
`Mathlib/Analysis/Normed/Module/Seminorm/Basic.lean`.  The values are real: `D_θ` is the supremum
of a bounded family for `θ ∈ [0, 1]` (`bddAbove_range_kFunctional`).
`Real.le_rpow_mul_rpow_of_le` belongs in `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`.

Open: the concrete form of `eq:coefficient-distance`, that is `interpDist_map_le_exp` for the
alternating sum `CoreLean.ParamExp.boxDiff` of the Core's `lem:parameter-expansion`.

## References

Supplement, `eq:interpolation-distance`, `eq:coefficient-distance` and the paragraph "Returning to
a complex test", which uses `lem:two-constants-real`.
-/

@[expose] public section

open Filter Finset Set

open scoped Topology

/-- **Peetre's K-functional** `K_f(t) = inf_g {M (f - g) + t R g}` (Supplement,
`eq:interpolation-distance`). -/
noncomputable def kFunctional {V : Type*} [Sub V] (M R : V → ℝ) (t : ℝ) (f : V) : ℝ :=
  ⨅ g, (M (f - g) + t * R g)

/-- **The interpolation distance** `D_θ(f) = sup_{t > 0} t^{-θ} K_f(t)` (Supplement,
`eq:interpolation-distance`). -/
noncomputable def interpDist {V : Type*} [Sub V] (M R : V → ℝ) (θ : ℝ) (f : V) : ℝ :=
  ⨆ t : Ioi (0 : ℝ), (t : ℝ) ^ (-θ) * kFunctional M R t f

/-- A number below two others is below their geometric means. -/
theorem Real.le_rpow_mul_rpow_of_le {a b c θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (ha : c ≤ a) (hb : c ≤ b) : c ≤ a ^ (1 - θ) * b ^ θ := by
  calc c = c ^ (1 - θ) * c ^ θ := by rw [← Real.rpow_add' hc (by simp)]; simp
    _ ≤ a ^ (1 - θ) * b ^ θ :=
      mul_le_mul (rpow_le_rpow hc ha (sub_nonneg.2 hθ.2)) (rpow_le_rpow hc hb hθ.1)
        (rpow_nonneg hc _) (rpow_nonneg (hc.trans ha) _)

/-- A bound `y ≤ C D` for every `D > x` gives `y ≤ C x`. -/
theorem Real.le_mul_of_forall_gt {x y C : ℝ} (h : ∀ D, x < D → y ≤ C * D) : y ≤ C * x := by
  have hlim : Tendsto (fun D ↦ C * D) (𝓝[>] x) (𝓝 (C * x)) :=
    ((continuous_const_mul C).tendsto x).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h)

variable {V F G : Type*} [AddCommGroup V] [FunLike F V ℝ] [AddGroupSeminormClass F V ℝ]
  [FunLike G V ℝ] [AddGroupSeminormClass G V ℝ] {M : F} {R : G} {t θ : ℝ} {f : V}

/-! ### The K-functional -/

/-- The costs of the approximants are bounded below, by zero. -/
theorem bddBelow_range_kFunctional (M : F) (R : G) (ht : 0 ≤ t) (f : V) :
    BddBelow (range fun g ↦ M (f - g) + t * R g) :=
  ⟨0, forall_mem_range.2 fun _ ↦
    add_nonneg (apply_nonneg M _) (mul_nonneg ht (apply_nonneg R _))⟩

/-- Every approximant bounds the K-functional. -/
theorem kFunctional_le (ht : 0 ≤ t) (f g : V) : kFunctional M R t f ≤ M (f - g) + t * R g :=
  ciInf_le (bddBelow_range_kFunctional M R ht f) g

/-- The K-functional is nonnegative. -/
theorem kFunctional_nonneg (ht : 0 ≤ t) (f : V) : 0 ≤ kFunctional M R t f :=
  Real.iInf_nonneg fun _ ↦ add_nonneg (apply_nonneg M _) (mul_nonneg ht (apply_nonneg R _))

/-- The approximant zero: `K_f(t) ≤ M f`. -/
theorem kFunctional_le_left (ht : 0 ≤ t) (f : V) : kFunctional M R t f ≤ M f := by
  simpa using kFunctional_le (M := M) (R := R) ht f 0

/-- The approximant `f`: `K_f(t) ≤ t R f`. -/
theorem kFunctional_le_right (ht : 0 ≤ t) (f : V) : kFunctional M R t f ≤ t * R f := by
  simpa using kFunctional_le (M := M) (R := R) ht f f

/-- At the parameter `t = 0` the approximant `f` costs nothing. -/
@[simp]
theorem kFunctional_zero_left (f : V) : kFunctional M R 0 f = 0 :=
  le_antisymm (by simpa using kFunctional_le_right (M := M) (R := R) le_rfl f)
    (kFunctional_nonneg le_rfl f)

/-- Below every number larger than `K_f(t)` there is the cost of an approximant. -/
theorem exists_lt_of_kFunctional_lt {V : Type*} [Sub V] [Nonempty V] {M R : V → ℝ} {f : V}
    {c : ℝ} (h : kFunctional M R t f < c) :
    ∃ g, M (f - g) + t * R g < c :=
  exists_lt_of_ciInf_lt h

/-- **Only competitors no worse than zero matter**: a lower bound for the costs of the
approximants `g` with `M (f - g) ≤ M f`, and hence `M g ≤ 2 M f`, bounds `K_f(t)` from below. -/
theorem le_kFunctional (ht : 0 ≤ t) {c : ℝ}
    (h : ∀ g, M (f - g) ≤ M f → M g ≤ 2 * M f → c ≤ M (f - g) + t * R g) :
    c ≤ kFunctional M R t f := by
  refine le_ciInf fun g ↦ ?_
  have hR := mul_nonneg ht (apply_nonneg R g)
  rcases le_total (M (f - g)) (M f) with hg | hg
  · refine h g hg ?_
    have := map_sub_le_add M f (f - g)
    rw [sub_sub_cancel] at this
    linarith
  · have := h 0 (by simp) (by simp)
    simp only [sub_zero, map_zero, mul_zero, add_zero] at this
    linarith

/-- The K-functional is subadditive (Supplement, after `eq:interpolation-distance`). -/
theorem kFunctional_add_le (ht : 0 ≤ t) (f₁ f₂ : V) :
    kFunctional M R t (f₁ + f₂) ≤ kFunctional M R t f₁ + kFunctional M R t f₂ := by
  refine le_ciInf_add_ciInf fun g₁ g₂ ↦ (kFunctional_le ht _ (g₁ + g₂)).trans ?_
  have h₁ := map_add_le_add M (f₁ - g₁) (f₂ - g₂)
  have h₂ := mul_le_mul_of_nonneg_left (map_add_le_add R g₁ g₂) ht
  rw [add_sub_add_comm]
  linarith

/-- The K-functional is monotone in the two seminorms and in `t`. -/
theorem kFunctional_mono {F' G' : Type*} [FunLike F' V ℝ] [FunLike G' V ℝ]
    {M' : F'} {R' : G'} {t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (hM : ∀ g, M g ≤ M' g)
    (hR : ∀ g, R g ≤ R' g) (f : V) : kFunctional M R t f ≤ kFunctional M' R' t' f :=
  le_ciInf fun g ↦ (kFunctional_le ht f g).trans <| add_le_add (hM _) <|
    mul_le_mul htt' (hR g) (apply_nonneg R g) (ht.trans htt')

/-- A lower bound for a multiple of the costs of all approximants bounds the multiple of
`K_f(t)`. -/
theorem le_mul_kFunctional {V : Type*} [Sub V] {M R : V → ℝ} {f : V} {w c : ℝ} (hw : 0 ≤ w)
    (h : ∀ g, c ≤ w * (M (f - g) + t * R g)) : c ≤ w * kFunctional M R t f := by
  have : Nonempty V := ⟨f⟩
  rw [kFunctional, Real.mul_iInf_of_nonneg hw]
  exact le_ciInf h

/-- **The approximants may be chosen separately**: a lower bound for a weighted sum of the costs of
finitely many approximants bounds the weighted sum of the K-functionals. -/
theorem le_sum_mul_kFunctional {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Sub (V i)]
    {M R : ∀ i, V i → ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {f : ∀ i, V i} {c : ℝ}
    (h : ∀ g : ∀ i, V i, c ≤ ∑ i, w i * (M i (f i - g i) + t * R i (g i))) :
    c ≤ ∑ i, w i * kFunctional (M i) (R i) t (f i) := by
  have key : c - ∑ i, w i * kFunctional (M i) (R i) t (f i) ≤ (∑ i, w i) * 0 := by
    refine Real.le_mul_of_forall_gt fun ε hε ↦ ?_
    have hex (i : ι) : ∃ g, M i (f i - g) + t * R i g < kFunctional (M i) (R i) t (f i) + ε :=
      have : Nonempty (V i) := ⟨f i⟩
      exists_lt_of_kFunctional_lt (lt_add_of_pos_right _ hε)
    choose g hg using hex
    have h' := (h g).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).le (hw i))
    simp only [mul_add, sum_add_distrib, ← sum_mul] at h'
    linarith
  linarith

/-! ### The interpolation distance -/

/-- `K_f(t) ≤ t^θ M(f)^{1-θ} R(f)^θ`. -/
theorem kFunctional_le_rpow_mul (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (f : V) :
    kFunctional M R t f ≤ t ^ θ * (M f ^ (1 - θ) * R f ^ θ) := by
  refine (Real.le_rpow_mul_rpow_of_le hθ (kFunctional_nonneg ht f) (kFunctional_le_left ht f)
    (kFunctional_le_right ht f)).trans_eq ?_
  rw [Real.mul_rpow ht (apply_nonneg R f)]
  ring

/-- To bound `D_θ(f)`, bound `K_f(t)` by a multiple of `t^θ` for every `t > 0`. -/
theorem interpDist_le {V : Type*} [Sub V] {M R : V → ℝ} {f : V} {D : ℝ}
    (h : ∀ t, 0 < t → kFunctional M R t f ≤ t ^ θ * D) : interpDist M R θ f ≤ D := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
  rw [Real.rpow_neg (le_of_lt ht), inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)]
  exact h t ht

/-- The supremum which defines `D_θ(f)` is that of a bounded family. -/
theorem bddAbove_range_kFunctional (M : F) (R : G) (hθ : θ ∈ Icc (0 : ℝ) 1) (f : V) :
    BddAbove (range fun t : Ioi (0 : ℝ) ↦ (t : ℝ) ^ (-θ) * kFunctional M R t f) := by
  refine ⟨M f ^ (1 - θ) * R f ^ θ, forall_mem_range.2 fun ⟨t, ht⟩ ↦ ?_⟩
  rw [Real.rpow_neg (le_of_lt ht), inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)]
  exact kFunctional_le_rpow_mul hθ (le_of_lt ht) f

/-- The interpolation distance is nonnegative. -/
theorem interpDist_nonneg (M : F) (R : G) (θ : ℝ) (f : V) : 0 ≤ interpDist M R θ f :=
  Real.iSup_nonneg fun ⟨_, ht⟩ ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (kFunctional_nonneg (le_of_lt ht) f)

/-- `K_f(t) ≤ t^θ D_θ(f)`. -/
theorem kFunctional_le_rpow_mul_interpDist (hθ : θ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (f : V) :
    kFunctional M R t f ≤ t ^ θ * interpDist M R θ f := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using mul_nonneg (Real.rpow_nonneg le_rfl θ) (interpDist_nonneg M R θ f)
  · have h := le_ciSup (bddAbove_range_kFunctional M R hθ f) ⟨t, ht⟩
    rwa [Real.rpow_neg ht.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht θ)] at h

/-- **A new error pays the power**: `D_θ(f) ≤ M(f)^{1-θ} R(f)^θ`. -/
theorem interpDist_le_rpow_mul_rpow (hθ : θ ∈ Icc (0 : ℝ) 1) (f : V) :
    interpDist M R θ f ≤ M f ^ (1 - θ) * R f ^ θ :=
  interpDist_le fun _ ht ↦ kFunctional_le_rpow_mul hθ ht.le f

/-- `D_θ(f)` vanishes with `M(f)`. -/
theorem interpDist_nonpos_of_left_nonpos (h : M f ≤ 0) : interpDist M R θ f ≤ 0 :=
  interpDist_le fun t ht ↦ by simpa using (kFunctional_le_left (R := R) ht.le f).trans h

/-- `D_θ(f) ≤ c^θ M(f)` if `R(f) ≤ c M(f)`; in the Supplement `c = 2`. -/
theorem interpDist_le_rpow_mul_left (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c)
    (h : R f ≤ c * M f) : interpDist M R θ f ≤ c ^ θ * M f := by
  have hM := apply_nonneg M f
  calc interpDist M R θ f ≤ M f ^ (1 - θ) * (c * M f) ^ θ :=
        (interpDist_le_rpow_mul_rpow hθ f).trans <| mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (apply_nonneg R f) h hθ.1) (Real.rpow_nonneg hM _)
    _ = c ^ θ * (M f ^ (1 - θ) * M f ^ θ) := by rw [Real.mul_rpow hc hM]; ring
    _ = c ^ θ * M f := by rw [← Real.rpow_add' hM (by simp)]; simp

/-- `R(f) ≤ c^{1-θ} D_θ(f)` if `R ≤ c M`. -/
theorem le_rpow_mul_interpDist (hθ : θ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (h : ∀ g, R g ≤ c * M g) (f : V) : R f ≤ c ^ (1 - θ) * interpDist M R θ f := by
  have key : c⁻¹ * R f ≤ kFunctional M R c⁻¹ f := by
    refine le_ciInf fun g ↦ ?_
    have h₁ := map_add_le_add R (f - g) g
    rw [sub_add_cancel] at h₁
    calc c⁻¹ * R f ≤ c⁻¹ * (c * M (f - g) + R g) := by gcongr; linarith [h (f - g)]
      _ = M (f - g) + c⁻¹ * R g := by field_simp
  have h₂ := key.trans (kFunctional_le_rpow_mul_interpDist hθ (inv_nonneg.2 hc.le) f)
  rw [inv_mul_le_iff₀ hc] at h₂
  refine h₂.trans_eq ?_
  rw [Real.inv_rpow hc.le, Real.rpow_sub hc, Real.rpow_one]
  ring

/-- `R(f) ≤ 2 D_θ(f)` if `R ≤ 2 M`. -/
theorem le_two_mul_interpDist (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ∀ g, R g ≤ 2 * M g) (f : V) :
    R f ≤ 2 * interpDist M R θ f := by
  refine (le_rpow_mul_interpDist hθ two_pos h f).trans
    (mul_le_mul_of_nonneg_right ?_ (interpDist_nonneg M R θ f))
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_self 1 hθ.1)

/-- The interpolation distance of zero vanishes. -/
@[simp]
theorem interpDist_zero (M : F) (R : G) (θ : ℝ) : interpDist M R θ (0 : V) = 0 :=
  le_antisymm (interpDist_le fun t ht ↦ by
    simpa using kFunctional_le_left (M := M) (R := R) ht.le 0) (interpDist_nonneg M R θ 0)

/-- **The interpolation distance is subadditive** (Supplement, after
`eq:interpolation-distance`). -/
theorem interpDist_add_le (hθ : θ ∈ Icc (0 : ℝ) 1) (f₁ f₂ : V) :
    interpDist M R θ (f₁ + f₂) ≤ interpDist M R θ f₁ + interpDist M R θ f₂ :=
  interpDist_le fun t ht ↦ by
    rw [mul_add]
    exact (kFunctional_add_le ht.le f₁ f₂).trans
      (add_le_add (kFunctional_le_rpow_mul_interpDist hθ ht.le f₁)
        (kFunctional_le_rpow_mul_interpDist hθ ht.le f₂))

/-- Subadditivity of the interpolation distance for finite sums. -/
theorem interpDist_sum_le (hθ : θ ∈ Icc (0 : ℝ) 1) {ι : Type*} (s : Finset ι) (f : ι → V) :
    interpDist M R θ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, interpDist M R θ (f i) :=
  le_sum_of_subadditive _ (interpDist_zero M R θ).le (interpDist_add_le hθ) s f

/-- **Termwise approximation of a series**: if the partial sums of `∑ f_i` tend to `f` in `M`, then
`D_θ(f) ≤ ∑ D_θ(f_i)`. -/
theorem interpDist_le_tsum (hθ : θ ∈ Icc (0 : ℝ) 1) {ι : Type*} {f : V} {u : ι → V}
    (hu : Tendsto (fun s : Finset ι ↦ M (f - ∑ i ∈ s, u i)) atTop (𝓝 0))
    (hs : Summable fun i ↦ interpDist M R θ (u i)) :
    interpDist M R θ f ≤ ∑' i, interpDist M R θ (u i) := by
  refine interpDist_le fun t ht ↦ ?_
  have hlim := hu.add_const (t ^ θ * ∑' i, interpDist M R θ (u i))
  rw [zero_add] at hlim
  refine ge_of_tendsto' hlim fun s ↦ ?_
  calc kFunctional M R t f
      ≤ kFunctional M R t (f - ∑ i ∈ s, u i) + kFunctional M R t (∑ i ∈ s, u i) := by
        simpa using kFunctional_add_le (M := M) (R := R) ht.le (f - ∑ i ∈ s, u i) (∑ i ∈ s, u i)
    _ ≤ M (f - ∑ i ∈ s, u i) + t ^ θ * interpDist M R θ (∑ i ∈ s, u i) :=
        add_le_add (kFunctional_le_left ht.le _) (kFunctional_le_rpow_mul_interpDist hθ ht.le _)
    _ ≤ _ := by
        gcongr
        exact (interpDist_sum_le hθ s u).trans
          (hs.sum_le_tsum s fun i _ ↦ interpDist_nonneg M R θ (u i))

/-- The interpolation distance is monotone in the two seminorms. -/
theorem interpDist_mono {F' G' : Type*} [FunLike F' V ℝ] [AddGroupSeminormClass F' V ℝ]
    [FunLike G' V ℝ] [AddGroupSeminormClass G' V ℝ] {M' : F'} {R' : G'}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hM : ∀ g, M g ≤ M' g) (hR : ∀ g, R g ≤ R' g) (f : V) :
    interpDist M R θ f ≤ interpDist M' R' θ f :=
  interpDist_le fun _ ht ↦ (kFunctional_mono ht.le le_rfl hM hR f).trans
    (kFunctional_le_rpow_mul_interpDist hθ ht.le f)

/-! ### Linear maps -/

section Map

variable {W F' G' H : Type*} [AddCommGroup W] [FunLike F' W ℝ] [AddGroupSeminormClass F' W ℝ]
  [FunLike G' W ℝ] [AddGroupSeminormClass G' W ℝ] [FunLike H V W] [AddMonoidHomClass H V W]
  {M' : F'} {R' : G'} {T : H} {A B ε : ℝ}

/-- **A linear map with a displacement**: if `M'(T g) ≤ A M(g)` and `R'(T g) ≤ B (R(g) + ε M(g))`,
then `K_{T f}(t) ≤ A K_f(t B / A) + min(A, 2 t B ε) M(f)`.  A competitor no worse than zero has
`M(g) ≤ 2 M(f)`. -/
theorem kFunctional_map_le_add (hA : 0 < A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hM : ∀ g, M' (T g) ≤ A * M g) (hR : ∀ g, R' (T g) ≤ B * (R g + ε * M g))
    (ht : 0 ≤ t) (f : V) :
    kFunctional M' R' t (T f) ≤
      A * kFunctional M R (t * B / A) f + min A (2 * t * B * ε) * M f := by
  have hs : 0 ≤ t * B / A := by positivity
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hA]
  refine le_kFunctional hs fun g _ hg ↦ ?_
  rw [div_le_iff₀' hA, sub_le_iff_le_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hA.ne']
  have hf := apply_nonneg M f
  have hRg := mul_nonneg (mul_nonneg ht hB) (apply_nonneg R g)
  have hMg := mul_nonneg hA.le (apply_nonneg M (f - g))
  rcases min_cases A (2 * t * B * ε) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith [(kFunctional_le_left (M := M') (R := R') ht (T f)).trans (hM f)]
  · have h₁ := kFunctional_le (M := M') (R := R') ht (T f) (T g)
    rw [← map_sub] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hR g) ht
    have h₃ := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ t * B * ε)
    linarith [hM (f - g)]

/-- The rescaling of the parameter by a linear map. -/
private theorem mul_div_rpow_eq (hA : 0 < A) (hB : 0 ≤ B) (ht : 0 ≤ t) (θ : ℝ) :
    A * (t * B / A) ^ θ = t ^ θ * (A ^ (1 - θ) * B ^ θ) := by
  rw [Real.div_rpow (by positivity) hA.le, Real.mul_rpow ht hB, Real.rpow_sub hA, Real.rpow_one]
  ring

/-- **A linear map with a displacement** (Supplement, after `eq:coefficient-distance`): the
displacement `ε` alone pays the power. -/
theorem interpDist_map_le_add (hθ : θ ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hM : ∀ g, M' (T g) ≤ A * M g) (hR : ∀ g, R' (T g) ≤ B * (R g + ε * M g)) (f : V) :
    interpDist M' R' θ (T f) ≤
      A ^ (1 - θ) * B ^ θ * (interpDist M R θ f + (2 * ε) ^ θ * M f) := by
  have hf := apply_nonneg M f
  have hD := interpDist_nonneg M R θ f
  rcases hA.eq_or_lt with rfl | hA
  · exact (interpDist_nonpos_of_left_nonpos (by simpa using hM f)).trans (by positivity)
  refine interpDist_le fun t ht ↦ ?_
  have h : min A (2 * t * B * ε) ≤ t ^ θ * (A ^ (1 - θ) * B ^ θ) * (2 * ε) ^ θ := by
    refine (Real.le_rpow_mul_rpow_of_le hθ (by positivity) (min_le_left _ _)
      (min_le_right _ _)).trans_eq ?_
    rw [show 2 * t * B * ε = t * B * (2 * ε) by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow ht.le hB]
    ring
  calc kFunctional M' R' t (T f)
      ≤ A * kFunctional M R (t * B / A) f + min A (2 * t * B * ε) * M f :=
        kFunctional_map_le_add hA hB hε hM hR ht.le f
    _ ≤ A * ((t * B / A) ^ θ * interpDist M R θ f) +
          t ^ θ * (A ^ (1 - θ) * B ^ θ) * (2 * ε) ^ θ * M f := by
        gcongr
        exact kFunctional_le_rpow_mul_interpDist hθ (by positivity) f
    _ = _ := by rw [← mul_assoc, mul_div_rpow_eq hA hB ht.le]; ring

/-- **A linear map** with the bounds `A` in `M` and `B` in `R` costs `A^{1-θ} B^θ`. -/
theorem interpDist_map_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : ∀ g, M' (T g) ≤ A * M g) (hR : ∀ g, R' (T g) ≤ B * R g) (f : V) :
    interpDist M' R' θ (T f) ≤ A ^ (1 - θ) * B ^ θ * interpDist M R θ f := by
  -- `interpDist_map_le_add` with `ε = 0` has the term `0 ^ θ * M f`, not zero for `θ = 0`.
  have hD := interpDist_nonneg M R θ f
  rcases hA.eq_or_lt with rfl | hA
  · exact (interpDist_nonpos_of_left_nonpos (by simpa using hM f)).trans (by positivity)
  refine interpDist_le fun t ht ↦ ?_
  have h := kFunctional_map_le_add hA hB le_rfl hM (fun g ↦ by simpa using hR g) ht.le f
  rw [mul_zero, min_eq_right hA.le, zero_mul, add_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (kFunctional_le_rpow_mul_interpDist hθ (by positivity) f) hA.le).trans_eq ?_)
  rw [← mul_assoc, mul_div_rpow_eq hA hB ht.le, mul_assoc]

/-- A linear map which increases neither seminorm, such as a restriction, costs nothing. -/
theorem interpDist_map_le_self (hθ : θ ∈ Icc (0 : ℝ) 1) (hM : ∀ g, M' (T g) ≤ M g)
    (hR : ∀ g, R' (T g) ≤ R g) (f : V) : interpDist M' R' θ (T f) ≤ interpDist M R θ f := by
  simpa using interpDist_map_le hθ zero_le_one zero_le_one (fun g ↦ by simpa using hM g)
    (fun g ↦ by simpa using hR g) f

/-- **The factor of a coefficient** (Supplement, `eq:coefficient-distance`), for an abstract linear
map `T`: if `T` has the bounds `(r - 1)^{-q}` in `M` and `2^q` in `R`, it costs
`exp (-((1 - θ) log (r - 1) - θ log 2) q)`.  Both bounds are hypotheses.  In the Supplement `T`
takes a reading to a coefficient of `q` parameters; the first bound is Cauchy's formula on the
circles of the Core's `lem:parameter-expansion`, the second the alternating sum over the `2^q` real
vertices.
The concrete statement, for `CoreLean.ParamExp.boxDiff`, is open. -/
theorem interpDist_map_le_exp (hθ : θ ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 < r) {q : ℕ}
    (hM : ∀ g, M' (T g) ≤ ((r - 1) ^ q)⁻¹ * M g) (hR : ∀ g, R' (T g) ≤ 2 ^ q * R g) (f : V) :
    interpDist M' R' θ (T f) ≤
      Real.exp (-((1 - θ) * Real.log (r - 1) - θ * Real.log 2) * q) * interpDist M R θ f := by
  have hr' : 0 < r - 1 := sub_pos.2 hr
  refine (interpDist_map_le hθ (by positivity) (by positivity) hM hR f).trans_eq ?_
  congr 1
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity), Real.log_inv,
    Real.log_pow, Real.log_pow, ← Real.exp_add]
  ring_nf

end Map

/-- The interpolation distance is absolutely homogeneous. -/
theorem interpDist_smul {𝕜 V F G : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [FunLike F V ℝ] [SeminormClass F 𝕜 V] [FunLike G V ℝ] [SeminormClass G 𝕜 V] {M : F} {R : G}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (c : 𝕜) (f : V) :
    interpDist M R θ (c • f) = ‖c‖ * interpDist M R θ f := by
  have key (c : 𝕜) (f : V) : interpDist M R θ (c • f) ≤ ‖c‖ * interpDist M R θ f := by
    have h := interpDist_map_le (M := M) (R := R) (M' := M) (R' := R)
      (T := DistribSMul.toAddMonoidHom V c) hθ (norm_nonneg c) (norm_nonneg c)
      (fun g ↦ (map_smul_eq_mul M c g).le) (fun g ↦ (map_smul_eq_mul R c g).le) f
    rwa [← Real.rpow_add' (norm_nonneg c) (by simp), sub_add_cancel, Real.rpow_one] at h
  refine (key c f).antisymm ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h := key c⁻¹ (c • f)
    rwa [inv_smul_smul₀ hc, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.2 hc)] at h

/-! ### Return to a third seminorm -/

section Return

variable {K : Type*} [FunLike K V ℝ] {N : K} {ϑ c : ℝ}

/-- The dyadic form of the interpolation inequality. -/
private theorem le_mul_pow_of_le_rpow_mul_rpow (hc : 0 ≤ c) (hϑ : ϑ ∈ Icc (0 : ℝ) 1)
    (hN : ∀ g, N g ≤ c * (R g ^ ϑ * M g ^ (1 - ϑ))) {E : ℝ} (hE : 0 ≤ E) (j : ℕ) {g : V}
    (hM : M g ≤ E * ((2 : ℝ) ^ j) ^ θ) (hR : 2 ^ j * R g ≤ E * ((2 : ℝ) ^ j) ^ θ) :
    N g ≤ c * E * ((2 : ℝ) ^ (θ - ϑ)) ^ j := by
  have hb : (0 : ℝ) < 2 ^ j := by positivity
  set b : ℝ := 2 ^ j with hb_def
  have hX : 0 ≤ E * b ^ θ := by positivity
  have hR' : R g ≤ E * b ^ θ / b := (le_div_iff₀' hb).2 hR
  have hpow : ((2 : ℝ) ^ (θ - ϑ)) ^ j = b ^ θ / b ^ ϑ := by
    rw [← Real.rpow_sub hb, hb_def, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul
      two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm]
  calc N g ≤ c * ((E * b ^ θ / b) ^ ϑ * (E * b ^ θ) ^ (1 - ϑ)) := by
        refine (hN g).trans (mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow (apply_nonneg R g) hR' hϑ.1)
          (Real.rpow_le_rpow (apply_nonneg M g) hM (sub_nonneg.2 hϑ.2))
          (Real.rpow_nonneg (apply_nonneg M g) _) (by positivity)) hc)
    _ = c * ((E * b ^ θ) ^ ϑ * (E * b ^ θ) ^ (1 - ϑ)) / b ^ ϑ := by
        rw [Real.div_rpow hX hb.le]; ring
    _ = c * E * ((2 : ℝ) ^ (θ - ϑ)) ^ j := by
        rw [← Real.rpow_add' hX (by simp), hpow, add_sub_cancel, Real.rpow_one]; ring

/-- The approximants of `f` at the dyadic parameters `t = 2^j`, for `D > D_θ(f)`. -/
theorem exists_dyadic_approximants (hθ : θ ∈ Icc (0 : ℝ) 1) {D : ℝ}
    (hD : interpDist M R θ f < D) :
    ∃ g : ℕ → V, (∀ j, M (f - g j) ≤ D * ((2 : ℝ) ^ j) ^ θ) ∧
      ∀ j, 2 ^ j * R (g j) ≤ D * ((2 : ℝ) ^ j) ^ θ := by
  have hex (j : ℕ) : ∃ g, M (f - g) + 2 ^ j * R g < D * ((2 : ℝ) ^ j) ^ θ := by
    refine exists_lt_of_kFunctional_lt
      ((kFunctional_le_rpow_mul_interpDist hθ (by positivity) f).trans_lt ?_)
    rw [mul_comm D]
    gcongr
  choose g hg using hex
  refine ⟨g, fun j ↦ ?_, fun j ↦ ?_⟩
  · have : 0 ≤ 2 ^ j * R (g j) := mul_nonneg (by positivity) (apply_nonneg R _)
    linarith [hg j]
  · linarith [hg j, apply_nonneg M (f - g j)]

/-- A telescoping sum with geometric increments, whose last term tends to zero. -/
private theorem le_add_mul_inv_of_geometric_steps [AddGroupSeminormClass K V ℝ] {g : ℕ → V}
    {a b e q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b) (h₀ : N (f - g 0) ≤ a)
    (hstep : ∀ j, N (g j - g (j + 1)) ≤ b * q ^ j) (hlast : ∀ n, N (g n) ≤ e * q ^ n) :
    N f ≤ a + b * (1 - q)⁻¹ := by
  have hsum (n : ℕ) : N (f - g n) ≤ a + ∑ j ∈ range n, b * q ^ j := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have h := map_add_le_add N (f - g n) (g n - g (n + 1))
      rw [sub_add_sub_cancel] at h
      rw [sum_range_succ]
      linarith [hstep n]
  have hgeom (n : ℕ) : ∑ j ∈ range n, b * q ^ j ≤ b * (1 - q)⁻¹ := by
    rw [← mul_sum, ← tsum_geometric_of_lt_one hq0 hq1]
    gcongr
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun j _ ↦ by positivity
  have hlim : Tendsto (fun n : ℕ ↦ a + b * (1 - q)⁻¹ + e * q ^ n) atTop
      (𝓝 (a + b * (1 - q)⁻¹ + e * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _).const_add _
  rw [mul_zero, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have h := map_add_le_add N (f - g n) (g n)
  rw [sub_add_cancel] at h
  linarith [hsum n, hgeom n, hlast n]

/-- The increments of the dyadic approximants in the third seminorm. -/
private theorem apply_sub_succ_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hϑ : ϑ ∈ Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (hN : ∀ g, N g ≤ c * (R g ^ ϑ * M g ^ (1 - ϑ))) {D : ℝ} (hD : 0 ≤ D) {g : ℕ → V}
    (hMg : ∀ j, M (f - g j) ≤ D * ((2 : ℝ) ^ j) ^ θ)
    (hRg : ∀ j, 2 ^ j * R (g j) ≤ D * ((2 : ℝ) ^ j) ^ θ) (j : ℕ) :
    N (g j - g (j + 1)) ≤ 3 * c * D * ((2 : ℝ) ^ (θ - ϑ)) ^ j := by
  have hpow : ((2 : ℝ) ^ (j + 1)) ^ θ ≤ 2 * ((2 : ℝ) ^ j) ^ θ := by
    rw [pow_succ', Real.mul_rpow two_pos.le (by positivity)]
    gcongr
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hθ.2
  have hDpow := mul_le_mul_of_nonneg_left hpow hD
  have h₁ : M (g j - g (j + 1)) ≤ M (f - g (j + 1)) + M (f - g j) := by
    simpa using map_sub_le_add M (f - g (j + 1)) (f - g j)
  have h₂ := mul_le_mul_of_nonneg_left (map_sub_le_add R (g j) (g (j + 1)))
    (by positivity : (0 : ℝ) ≤ 2 ^ j)
  have h₃ := (hRg (j + 1)).trans hDpow
  rw [pow_succ'] at h₃
  have h₄ : 0 ≤ D * ((2 : ℝ) ^ j) ^ θ := by positivity
  have h := le_mul_pow_of_le_rpow_mul_rpow (θ := θ) hc hϑ hN (E := 3 * D) (by positivity) j
    (g := g j - g (j + 1)) (by linarith [hMg j, hMg (j + 1)]) (by linarith [hRg j])
  linarith

/-- The bound of `N f` by a number `D > D_θ(f)`. -/
private theorem le_mul_of_interpDist_lt [AddGroupSeminormClass K V ℝ]
    (hθ : 0 ≤ θ) (hθϑ : θ < ϑ) (hϑ : ϑ ≤ 1) (hc : 0 ≤ c) (hRM : ∀ g, R g ≤ 2 * M g)
    (hN : ∀ g, N g ≤ c * (R g ^ ϑ * M g ^ (1 - ϑ))) {D : ℝ} (hD : interpDist M R θ f < D) :
    N f ≤ 5 * c / (1 - 2 ^ (θ - ϑ)) * D := by
  have hθ' : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ, hθϑ.le.trans hϑ⟩
  have hϑ' : ϑ ∈ Icc (0 : ℝ) 1 := ⟨hθ.trans hθϑ.le, hϑ⟩
  have hD0 : 0 < D := (interpDist_nonneg M R θ f).trans_lt hD
  obtain ⟨g, hMg, hRg⟩ := exists_dyadic_approximants hθ' hD
  have hstep := apply_sub_succ_le hθ' hϑ' hc hN hD0.le hMg hRg
  -- The first error.
  have h₀ : N (f - g 0) ≤ 2 * c * D := by
    have h₁ : M (f - g 0) ≤ D := by simpa using hMg 0
    have h := le_mul_pow_of_le_rpow_mul_rpow (θ := θ) hc hϑ' hN (E := 2 * D) (by positivity) 0
      (g := f - g 0) (by simp; linarith) (by simp; linarith [hRM (f - g 0)])
    rw [pow_zero, mul_one] at h
    linarith
  -- The last approximant.
  have hlast (n : ℕ) : N (g n) ≤ c * (M f + D) * ((2 : ℝ) ^ (θ - ϑ)) ^ n := by
    have hMf := apply_nonneg M f
    have h1 : 1 ≤ ((2 : ℝ) ^ n) ^ θ := Real.one_le_rpow (one_le_pow₀ one_le_two) hθ
    refine le_mul_pow_of_le_rpow_mul_rpow hc hϑ' hN (by positivity) n ?_ ?_
    · have h₁ : M (g n) ≤ M f + M (f - g n) := by simpa using map_sub_le_add M f (f - g n)
      nlinarith [hMg n]
    · nlinarith [hRg n]
  set q : ℝ := 2 ^ (θ - ϑ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hθϑ)
  have hf := le_add_mul_inv_of_geometric_steps hq0 hq1 (by positivity) h₀ hstep hlast
  have hinv : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ (sub_pos.2 hq1)).2 (by linarith)
  have hcD : 0 ≤ c * D := by positivity
  calc N f ≤ 2 * (c * D) * 1 + 3 * c * D * (1 - q)⁻¹ := by linarith
    _ ≤ 2 * (c * D) * (1 - q)⁻¹ + 3 * c * D * (1 - q)⁻¹ := by gcongr
    _ = 5 * c / (1 - q) * D := by ring

/-- **Return to a third seminorm** (Supplement, "Returning to a complex test").  Let `R ≤ 2 M`, and
let `N` be a seminorm with `N ≤ c R^ϑ M^{1-ϑ}`.  Then `N ≤ 5 c (1 - 2^{-(ϑ-θ)})⁻¹ D_θ` for `θ < ϑ`:
the approximants `g_j` at `t = 2^j` have increments with `N(g_{j+1} - g_j) ≤ 3 c D 2^{-j(ϑ-θ)}`.

In the Supplement the elements of `V` are the pairs of holomorphic readings, `N` is the supremum of
the difference of the two runs on a smaller complex disc, and the hypothesis on `N` is
`lem:two-constants-real`, with `ϑ = θ_c`. -/
theorem le_mul_interpDist_of_le_rpow_mul_rpow [AddGroupSeminormClass K V ℝ]
    (hθ : 0 ≤ θ) (hθϑ : θ < ϑ) (hϑ : ϑ ≤ 1) (hc : 0 ≤ c)
    (hRM : ∀ g, R g ≤ 2 * M g) (hN : ∀ g, N g ≤ c * (R g ^ ϑ * M g ^ (1 - ϑ))) (f : V) :
    N f ≤ 5 * c / (1 - 2 ^ (θ - ϑ)) * interpDist M R θ f :=
  Real.le_mul_of_forall_gt fun _ hD ↦ le_mul_of_interpDist_lt hθ hθϑ hϑ hc hRM hN hD

/-- **Return to a third seminorm, uniformly in `θ`**: for `θ ≤ ϑ / 2`, the choice of the Supplement,
the constant depends on `c` and `ϑ` only. -/
theorem le_mul_interpDist_of_le_half [AddGroupSeminormClass K V ℝ] (hθ : 0 ≤ θ)
    (hθϑ : θ ≤ ϑ / 2) (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1) (hc : 0 ≤ c) (hRM : ∀ g, R g ≤ 2 * M g)
    (hN : ∀ g, N g ≤ c * (R g ^ ϑ * M g ^ (1 - ϑ))) (f : V) :
    N f ≤ 5 * c / (1 - 2 ^ (-(ϑ / 2))) * interpDist M R θ f := by
  have h1 : (2 : ℝ) ^ (-(ϑ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2 : (2 : ℝ) ^ (θ - ϑ) ≤ 2 ^ (-(ϑ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  refine (le_mul_interpDist_of_le_rpow_mul_rpow hθ (by linarith) hϑ hc hRM hN f).trans
    (mul_le_mul_of_nonneg_right ?_ (interpDist_nonneg M R θ f))
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.2 h1) (by linarith)

end Return
