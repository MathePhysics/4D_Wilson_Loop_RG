module

public import CoreLean.WilsonLoop.Core.ParameterBoxDiff
public import CoreLean.WilsonLoop.Core.ParameterExpansion
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Piecewise
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Marginal
public import CoreLean.WilsonLoop.ForMathlib.Topology.Constructions

/-!
# The coefficients of the expansion in parameters — Core `lem:parameter-expansion`

The Core writes the coefficient of `σ` in the expansion in parameters as
  `f_σ = ∫_{[0,1]^σ} (∏_{Δ ∈ σ} ∂/∂s(Δ)) f(s_σ) ds`,
an integral over the unit box of `ℝ^σ` which depends on no order of the variables. Upstream's
`ParamExp.term l σ f s` iterates the integrals and the derivatives in the order of a list `l`.
This file defines the Core's coefficient, identifies it with upstream's term for every order, and
gives the API its users need.

## Main definitions

* `ParamExp.unitBox σ s`: the points of `ℂ^ι` which are real numbers of `[0, 1]` in the variables
  of `σ` and agree with `s` elsewhere, at which the coefficient reads `f`.
* `ParamExp.coeff σ f s`: the Core's coefficient `f_σ` at the base point `s` (the values of the
  variables outside `σ`), the integral over `[0,1]^σ` of the mixed derivative.

## Main statements

* `ParamExp.coeff_eq_boxDiff`: `f_σ` is the alternating sum `ParamExp.boxDiff` of `f` over the
  corners of the box; `ParamExp.setIntegral_Dσ_eq_coeff`: the integral of the derivatives taken
  in any order is `f_σ`; `ParamExp.tendsto_coeff`: `f_σ` converges with `f` on the box.
* `ParamExp.term_eq_coeff`: upstream's term in the order of any list `l` is `f_σ`;
  `ParamExp.term_eq_of_perm`, `ParamExp.term_filter_mem`: it depends neither on the order of `l`
  nor on the variables of `l` outside `σ`.
* `ParamExp.coeff_congr_of_eqOn`, `ParamExp.coeff_congr_base`: `f_σ` reads `f` on the box only,
  and the base point outside `σ` only; `ParamExp.coeff_eq_zero_of_update`,
  `ParamExp.coeff_eq_zero_of_inv`, `ParamExp.coeff_eq_zero_of_dependsOn`: it vanishes if `f`
  there does not depend on some `s(Δ)`, `Δ ∈ σ`.
* `ParamExp.coeff_add`, `…_sum`, `…_smul`, `ParamExp.map_coeff`, `ParamExp.integral_coeff`,
  `ParamExp.continuous_coeff`: it is linear in `f`, commutes with continuous linear maps and with
  integrals in an outer variable, and is continuous in an outer variable;
  `ParamExp.coeff_map_equiv`: relabelling the parameters along an equivalence `ι ≃ κ`.
* `ParamExp.coeff_comp_piecewise`: the coefficient of `τ` of `g` read at the points
  `τ.piecewise p s` is that of `g`; `ParamExp.analyticOnNhd_unitBox_union_of_dependsOn`: a function
  blind to the parameters of `σ₂` is analytic on the box of `σ₁ ∪ σ₂` if it is on that of `σ₁`.
* `ParamExp.analyticOnNhd_coeff_of_ball`, `ParamExp.norm_coeff_le_of_ball`: on the open polydisc,
  `f_σ` is analytic in the base point, and bounded by `F e^{-(κ₁ - 1)#σ}`.
* `ParamExp.expansion_coeff_of_ball`, `ParamExp.parameter_expansion_coeff_of_ball`: the expansion
  `f(1_{σ₀}, s) = Σ_{σ ⊆ σ₀} f_σ`, and the lemma as the Core states it, with the Core's
  coefficients; `ParamExp.apply_compl_piecewise_eq_sum_coeff_sdiff`: the expansion about a centre
  `D`, `f(1_{Dᶜ}, 0) = Σ_{Y ⊇ D} f_{Y \ D}`.

## Implementation notes

The mixed derivative in the definition of `coeff` is upstream's `Dσ` in the order of
`σ.toList`; `setIntegral_Dσ_eq_coeff` shows that the integral does not depend on that choice. All
the identities go through the alternating sum over the corners of the box, which follows from
`φ(1) - φ(0) = ∫₀¹ φ'` in each variable (the proof of the Core's lemma) and from Fubini's theorem
for the box (`MeasureTheory.integral_updateFinset_insert`); no symmetry of the mixed derivatives
is needed. The analyticity of `f` is asked on the box only (`AnalyticOnNhd ℂ f (unitBox σ s)`);
the forms on the open polydisc follow by `AnalyticOnNhd.mono` and `unitBox_subset_ball`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `eq:parameter-expansion`.
-/

@[expose] public section

open MeasureTheory Set Metric Function Filter Topology
open scoped Interval

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The unit box -/

/-- The points of `ℂ^ι` whose coordinates in `σ` are real numbers of `[0, 1]` and which agree
with `s` outside `σ`: the points at which the coefficient `f_σ` at the base point `s` reads `f`. -/
def unitBox (σ : Finset ι) (s : ι → ℂ) : Set (ι → ℂ) :=
  {p | (∀ i ∈ σ, ∃ t ∈ Icc (0 : ℝ) 1, p i = t) ∧ ∀ i ∉ σ, p i = s i}

omit [DecidableEq ι] in
@[simp]
theorem mem_unitBox {σ : Finset ι} {s p : ι → ℂ} :
    p ∈ unitBox σ s ↔ (∀ i ∈ σ, ∃ t ∈ Icc (0 : ℝ) 1, p i = t) ∧ ∀ i ∉ σ, p i = s i :=
  Iff.rfl

omit [DecidableEq ι] in
@[simp]
theorem unitBox_empty (s : ι → ℂ) : unitBox ∅ s = {s} := by
  ext p
  simp [funext_iff]

omit [DecidableEq ι] in
/-- The box of `σ` at the base point `0` lies in the box of every `τ ⊇ σ` at `0`. -/
theorem unitBox_zero_mono {σ τ : Finset ι} (h : σ ⊆ τ) : unitBox σ (0 : ι → ℂ) ⊆ unitBox τ 0 := by
  refine fun p hp ↦ ⟨fun i _ ↦ ?_, fun i hi ↦ hp.2 i fun hiσ ↦ hi (h hiσ)⟩
  by_cases hiσ : i ∈ σ
  exacts [hp.1 i hiσ, ⟨0, by simp, by simp [hp.2 i hiσ]⟩]

omit [DecidableEq ι] in
/-- Resetting the variables outside `τ` to `0` keeps a point in the box of `σ` at `0`. -/
theorem piecewise_zero_mem_unitBox (τ : Finset ι) [∀ i, Decidable (i ∈ τ)] {σ : Finset ι}
    {p : ι → ℂ} (hp : p ∈ unitBox σ 0) : τ.piecewise p 0 ∈ unitBox σ 0 := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hiτ : i ∈ τ
    · simpa [hiτ] using hp.1 i hi
    · exact ⟨0, by simp, by simp [hiτ]⟩
  · by_cases hiτ : i ∈ τ
    · simpa [hiτ] using hp.2 i hi
    · simp [hiτ]

/-- The corners of the box lie in it. -/
theorem piecewise_mem_unitBox {σ τ : Finset ι} (hτ : τ ⊆ σ) (s : ι → ℂ) :
    τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 s) ∈ unitBox σ s := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i ∈ τ
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [h]⟩
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [h, hi]⟩
  · simp [hi, show i ∉ τ from fun h => hi (hτ h)]

/-- The point `s` with the real coordinates `y` in `σ` depends continuously on `y`. -/
theorem continuous_updateFinset_ofReal (σ : Finset ι) (s : ι → ℂ) :
    Continuous fun y : σ → ℝ => updateFinset s σ fun i => (y i : ℂ) :=
  continuous_const.updateFinset (continuous_pi fun i => Complex.continuous_ofReal.comp
    (continuous_apply i))

/-- The point `s` with the real coordinates `y` in `σ` lies in the box. -/
theorem updateFinset_mem_unitBox {σ : Finset ι} (s : ι → ℂ) {y : σ → ℝ}
    (hy : y ∈ univ.pi fun _ => Icc (0 : ℝ) 1) :
    updateFinset s σ (fun i => (y i : ℂ)) ∈ unitBox σ s :=
  ⟨fun i hi => ⟨y ⟨i, hi⟩, hy _ (mem_univ _), by simp [updateFinset, hi]⟩,
    fun i hi => by simp [updateFinset, hi]⟩

omit [DecidableEq ι] in
/-- A point of the box of `σ` at `s` is its own values on `σ` completed by `s`. -/
theorem piecewise_eq_of_mem_unitBox {σ : Finset ι} [∀ i, Decidable (i ∈ σ)] {s p : ι → ℂ}
    (hp : p ∈ unitBox σ s) : σ.piecewise p s = p :=
  funext fun i => by
    by_cases hi : i ∈ σ
    · simp [hi]
    · simp [hi, hp.2 i hi]

/-- The box is the image of the unit box of `ℝ^σ`. -/
theorem unitBox_eq_image (σ : Finset ι) (s : ι → ℂ) :
    unitBox σ s =
      (fun y : σ → ℝ => updateFinset s σ fun i => (y i : ℂ)) '' univ.pi fun _ => Icc 0 1 := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · refine ⟨fun i => (p i).re, fun i _ => ?_, funext fun i => ?_⟩
    · obtain ⟨t, ht, e⟩ := hp.1 i i.2
      simpa [e] using ht
    · by_cases hi : i ∈ σ
      · obtain ⟨t, -, e⟩ := hp.1 i hi
        simp [updateFinset, hi, e]
      · simp [updateFinset, hi, hp.2 i hi]
  · rintro _ ⟨y, hy, rfl⟩
    exact updateFinset_mem_unitBox s hy

omit [DecidableEq ι] in
theorem isCompact_unitBox (σ : Finset ι) (s : ι → ℂ) : IsCompact (unitBox σ s) := by
  classical
  rw [unitBox_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (continuous_updateFinset_ofReal σ s)

/-- The box of `σ` at a base point with the real coordinate `t ∈ [0, 1]` in a variable `a ∉ σ`
lies in the box of `insert a σ`. -/
theorem unitBox_update_subset {σ : Finset ι} {a : ι} (ha : a ∉ σ) (s : ι → ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : unitBox σ (update s a t) ⊆ unitBox (insert a σ) s := by
  rintro p ⟨hp, hp'⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨t, ht, by simpa using hp' i ha⟩
    · exact hp i hi
  · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    rw [hp' i fun h => hi (Finset.mem_insert_of_mem h), update_of_ne hia]

/-- Moving a variable of `σ` to a real number of `[0, 1]` keeps a point in the box of `σ`. -/
theorem update_ofReal_mem_unitBox {σ : Finset ι} {s p : ι → ℂ} (hp : p ∈ unitBox σ s) {a : ι}
    (ha : a ∈ σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : update p a (t : ℂ) ∈ unitBox σ s := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases eq_or_ne i a with rfl | hia
    · exact ⟨t, ht, update_self ..⟩
    · rw [update_of_ne hia]
      exact hp.1 i hi
  · rw [update_of_ne (ne_of_mem_of_not_mem ha hi).symm, hp.2 i hi]

omit [DecidableEq ι] in
/-- The coordinates of a point of the box in the variables of `σ` have norm at most `1`. -/
theorem norm_apply_le_one_of_mem_unitBox {σ : Finset ι} {s p : ι → ℂ} (hp : p ∈ unitBox σ s)
    {i : ι} (hi : i ∈ σ) : ‖p i‖ ≤ 1 := by
  obtain ⟨t, ht, e⟩ := hp.1 i hi
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

omit [DecidableEq ι] in
/-- The coordinates of a point of a box at the base point `0` have norm at most `1`. -/
theorem norm_apply_le_one_of_mem_unitBox_zero {σ : Finset ι} {p : ι → ℂ}
    (hp : p ∈ unitBox σ 0) (i : ι) : ‖p i‖ ≤ 1 := by
  by_cases hi : i ∈ σ
  · exact norm_apply_le_one_of_mem_unitBox hp hi
  · simp [hp.2 i hi]

omit [DecidableEq ι] in
/-- On the open polydisc of a radius `r > 1`, the box at a point of the polydisc lies in it. -/
theorem unitBox_subset_ball [Fintype ι] {σ : Finset ι} {r : ℝ} (hr : 1 < r) {s : ι → ℂ}
    (hs : s ∈ ball (0 : ι → ℂ) r) : unitBox σ s ⊆ ball (0 : ι → ℂ) r := by
  rintro p ⟨hp, hp'⟩
  rw [mem_ball_zero_iff] at hs ⊢
  refine (pi_norm_lt_iff (by linarith)).2 fun i => ?_
  by_cases hi : i ∈ σ
  · linarith [norm_apply_le_one_of_mem_unitBox ⟨hp, hp'⟩ hi]
  · rw [hp' i hi]
    exact (norm_le_pi_norm s i).trans_lt hs

omit [NormedSpace ℂ E] in
/-- The alternating sum over the corners reads `f` on the box only. -/
theorem boxDiff_congr_of_eqOn {σ : Finset ι} {f g : (ι → ℂ) → E} {s : ι → ℂ}
    (h : EqOn f g (unitBox σ s)) : boxDiff σ f s = boxDiff σ g s :=
  boxDiff_congr fun _ hτ => h (piecewise_mem_unitBox hτ s)

/-- Upstream's point `setOne l s`, which is `1` in the variables of `l`, is a `Finset.piecewise`. -/
theorem setOne_eq_piecewise (l : List ι) (s : ι → ℂ) :
    setOne l s = l.toFinset.piecewise (1 : ι → ℂ) s :=
  funext fun i => by by_cases hi : i ∈ l <;> simp [setOne, hi]

/-! ### The integral of a derivative along a variable, and upstream's term -/

section Analytic

variable [Fintype ι] [CompleteSpace E]

/-- The derivative in a variable `a`, along the segment `[0, 1]` of that variable, is
integrable when `g` is analytic on the segment. -/
theorem intervalIntegrable_pd_update {g : (ι → ℂ) → E} {s : ι → ℂ} {a : ι}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ g (update s a t)) :
    IntervalIntegrable (fun t : ℝ => pd a g (update s a t)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hc : Continuous fun t : ℝ => update s a (t : ℂ) :=
    continuous_const.update a Complex.continuous_ofReal
  exact (ContinuousAt.comp (g := pd a g) (f := fun t : ℝ => update s a (t : ℂ)) (x := t)
    (analyticAt_pd (h t ht)).continuousAt hc.continuousAt).continuousWithinAt

/-- `∫₀¹ ∂_a` of the alternating sum over `σ`, at the base points along the segment of the
variable `a ∉ σ`, is the alternating sum over `insert a σ`: the step of the proof of the Core's
lemma in one variable. -/
theorem integral_boxDiff_pd {σ : Finset ι} {a : ι} (ha : a ∉ σ) {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox (insert a σ) s)) :
    ∫ t in (0 : ℝ)..1, boxDiff σ (pd a f) (update s a t) = boxDiff (insert a σ) f s := by
  rw [boxDiff_insert ha]
  simp only [boxDiff_eq_sum_smul ℝ]
  have hpt : ∀ τ ∈ σ.powerset, ∀ z : ℂ,
      τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 (update s a z)) =
        update (τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 s)) a z := fun τ hτ z => by
    have haτ : a ∉ τ := fun h => ha (Finset.mem_powerset.1 hτ h)
    rw [Finset.update_piecewise_of_notMem (hi := haτ), Finset.update_piecewise_of_notMem (hi := ha)]
  -- the corners of the box of `σ`, with `a` on the segment, lie in the box of `insert a σ`
  have hmem : ∀ τ ∈ σ.powerset, ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ f (update (τ.piecewise 1 (σ.piecewise 0 s)) a t) := fun τ hτ t ht => by
    refine hf _ (unitBox_update_subset ha s ht ?_)
    rw [← hpt τ hτ]
    exact piecewise_mem_unitBox (Finset.mem_powerset.1 hτ) _
  rw [intervalIntegral.integral_finsetSum fun τ hτ => ?_]
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    simp_rw [hpt τ hτ]
    rw [intervalIntegral.integral_smul, ftc_line (hmem τ hτ), add_sub_cancel_left]
  · simp_rw [hpt τ hτ]
    exact (intervalIntegrable_pd_update (hmem τ hτ)).smul _

/-- **Upstream's term is the alternating sum over the corners.** For a list `l` without
repetitions containing `σ`, a base point `s` which vanishes in the variables of `l` outside `σ`,
and `f` analytic on the box of `σ` at `s`, the iterated expansion in the order of `l` is the
alternating sum of `f` over the corners of the box. -/
theorem term_eq_boxDiff {l : List ι} (hl : l.Nodup) {σ : Finset ι} (hσ : σ ⊆ l.toFinset)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hs : ∀ i ∈ l, i ∉ σ → s i = 0)
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : term l σ f s = boxDiff σ f s := by
  induction l generalizing σ f s with
  | nil =>
    obtain rfl : σ = ∅ := Finset.subset_empty.mp (by simpa using hσ)
    simp [term, Dσ, iterInt]
  | cons a l ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    by_cases ha : a ∈ σ
    · -- the variable `a` is integrated
      set σ' := σ.erase a
      have haσ' : a ∉ σ' := Finset.notMem_erase a σ
      have hσeq : insert a σ' = σ := Finset.insert_erase ha
      rw [← hσeq] at hf ⊢
      rw [term_cons_insert hal, ← integral_boxDiff_pd haσ' hf]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      refine ih hl (fun i hi => ?_) (fun i hi hiσ => ?_) fun p hp => ?_
      · have hi' := hσ (Finset.mem_of_mem_erase hi)
        rw [List.toFinset_cons, Finset.mem_insert] at hi'
        exact hi'.resolve_left (Finset.ne_of_mem_erase hi)
      · have hia : i ≠ a := fun h => hal (h ▸ hi)
        rw [update_of_ne hia]
        exact hs i (List.mem_cons_of_mem _ hi) fun h => hiσ (Finset.mem_erase.2 ⟨hia, h⟩)
      · exact analyticAt_pd (hf p (unitBox_update_subset haσ' s ht hp))
    · -- the variable `a` is set to `0`, its value in `s`
      have hs0 : s a = 0 := hs a List.mem_cons_self ha
      rw [term_cons_of_not_mem ha, ← hs0, update_eq_self]
      refine ih hl (fun i hi => ?_) (fun i hi => hs i (List.mem_cons_of_mem _ hi)) hf
      have hi' := hσ hi
      rw [List.toFinset_cons, Finset.mem_insert] at hi'
      exact hi'.resolve_left fun h => ha (h ▸ hi)

end Analytic

/-! ### The coefficient -/

omit [NormedSpace ℂ E] in
/-- A function continuous on the box of `σ` at `s` is integrable over the unit box. -/
theorem integrableOn_box {σ : Finset ι} {G : (ι → ℂ) → E} {s : ι → ℂ}
    (hG : ∀ p ∈ unitBox σ s, ContinuousAt G p) :
    IntegrableOn (fun y : σ → ℝ => G (updateFinset s σ fun i => (y i : ℂ)))
      (univ.pi fun _ => Icc (0 : ℝ) 1) :=
  ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) fun _ hy =>
    (ContinuousAt.comp (f := fun y : σ → ℝ => updateFinset s σ fun i => (y i : ℂ))
      (hG _ (updateFinset_mem_unitBox s hy))
      (continuous_updateFinset_ofReal σ s).continuousAt).continuousWithinAt

/-- **The Core's coefficient** `f_σ` of `lem:parameter-expansion` at the base point `s`:
`∫_{[0,1]^σ} (∏_{Δ ∈ σ} ∂/∂s(Δ)) f(s_σ) ds`, the integral over the unit box of `ℝ^σ`, against the
Lebesgue measure, of the mixed derivative of `f` in the variables of `σ` at the point which is `s`
outside `σ` (the Core's `s_σ` for `s = 0`). The derivatives are upstream's `Dσ`, in the order of
`σ.toList`; the integral does not depend on that order (`setIntegral_Dσ_eq_coeff`). -/
def coeff (σ : Finset ι) (f : (ι → ℂ) → E) (s : ι → ℂ) : E :=
  ∫ y in univ.pi fun _ : σ => Icc (0 : ℝ) 1, Dσ σ.toList σ f (updateFinset s σ fun i => (y i : ℂ))

/-- The coefficient of no variable is the value at the base point. -/
@[simp]
theorem coeff_empty [CompleteSpace E] (f : (ι → ℂ) → E) (s : ι → ℂ) : coeff ∅ f s = f s := by
  have hu : ∀ y : (∅ : Finset ι) → ℝ, updateFinset s ∅ (fun i => (y i : ℂ)) = s :=
    fun y => funext fun i => by simp [updateFinset]
  rw [coeff, Finset.toList_empty]
  simp only [Dσ, hu, setIntegral_const]
  rw [Measure.real, volume_pi_pi]
  simp

/-- The coefficient depends on the base point through its values outside `σ` only. -/
theorem coeff_congr_base {σ : Finset ι} {f : (ι → ℂ) → E} {s s' : ι → ℂ}
    (h : ∀ i ∉ σ, s i = s' i) : coeff σ f s = coeff σ f s' := by
  have : ∀ y : σ → ℝ, (updateFinset s σ fun i => (y i : ℂ)) = updateFinset s' σ fun i => y i :=
    fun y => funext fun i => by
      by_cases hi : i ∈ σ
      · simp [updateFinset, hi]
      · simp [updateFinset, hi, h i hi]
  simp only [coeff, this]

section Analytic

variable [Fintype ι] [CompleteSpace E]

/-- **The integral of the mixed derivative is the alternating sum over the corners**, for the
derivatives taken in the order of any list `l` without repetitions which lists `σ`: Fubini's
theorem peels the variables off the box in the order of `l`, and each is integrated by
`integral_boxDiff_pd`. -/
theorem setIntegral_Dσ_eq_boxDiff {l : List ι} (hl : l.Nodup) {σ : Finset ι}
    (hlσ : l.toFinset = σ) {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) :
    ∫ y in univ.pi (fun _ : σ => Icc (0 : ℝ) 1), Dσ l σ f (updateFinset s σ fun i => (y i : ℂ)) =
      boxDiff σ f s := by
  induction l generalizing σ f s with
  | nil =>
    obtain rfl : σ = ∅ := by simpa using hlσ.symm
    rw [boxDiff_empty, ← coeff_empty f s, coeff, Finset.toList_empty]
  | cons a l ih =>
    subst hlσ
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    have hal' : a ∉ l.toFinset := by simpa using hal
    have hD : Dσ (a :: l) (a :: l).toFinset f = Dσ l l.toFinset (pd a f) := by
      rw [Dσ, ite_eq_left (List.mem_toFinset.2 List.mem_cons_self)]
      exact Dσ_congr l (fun b hb => by
        simp [hb, show b ≠ a from fun h => hal (h ▸ hb)]) _
    rw [hD]
    rw [List.toFinset_cons] at hf ⊢
    set S := l.toFinset
    set G := Dσ l S (pd a f)
    -- the integrand as a function of the real coordinates
    set F : (ι → ℝ) → E := fun u => G fun i => if i ∈ insert a S then (u i : ℂ) else s i
    have hF : ∀ y : ↥(insert a S) → ℝ,
        G (updateFinset s (insert a S) fun i => (y i : ℂ)) = F (updateFinset 0 (insert a S) y) :=
      fun y => by
        simp only [F]
        congr 1
        funext i
        by_cases hi : i ∈ insert a S <;> simp [updateFinset, hi]
    have hF' : ∀ (x : ℝ) (y : S → ℝ), F (updateFinset (update 0 a x) S y) =
        G (updateFinset (update s a x) S fun i => (y i : ℂ)) := fun x y => by
      simp only [F]
      congr 1
      funext i
      by_cases hiS : i ∈ S
      · simp [updateFinset, hiS]
      · by_cases hia : i = a
        · subst hia
          simp [updateFinset, hiS]
        · simp [updateFinset, hiS, hia]
    have hGc : ∀ p ∈ unitBox (insert a S) s, ContinuousAt G p := fun p hp =>
      (analyticAt_Dσ l S (analyticAt_pd (hf p hp))).continuousAt
    have hint : Integrable (fun y => F (updateFinset 0 (insert a S) y))
        (Measure.pi fun _ : ↥(insert a S) => volume.restrict (Icc (0 : ℝ) 1)) := by
      have h := integrableOn_box hGc
      simp_rw [hF] at h
      rwa [IntegrableOn, volume_pi, Measure.restrict_pi_pi] at h
    simp_rw [hF]
    rw [volume_pi, Measure.restrict_pi_pi, integral_updateFinset_insert (X := fun _ : ι => ℝ)
      (fun _ => volume.restrict (Icc (0 : ℝ) 1)) hal' F 0 hint,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← integral_boxDiff_pd hal' hf]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp_rw [hF', ← Measure.restrict_pi_pi, ← volume_pi]
    exact ih hl rfl fun p hp => analyticAt_pd (hf p (unitBox_update_subset hal' s hx hp))

/-- **The Core's coefficient is the alternating sum** of `f` over the corners of the box, for `f`
analytic on the box. -/
theorem coeff_eq_boxDiff {σ : Finset ι} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : coeff σ f s = boxDiff σ f s :=
  setIntegral_Dσ_eq_boxDiff (Finset.nodup_toList σ) (Finset.toList_toFinset σ) hf

/-- **The coefficients `f_σ` of analytic functions converge** if the functions do on the unit box of
`σ`: `f_σ` is an alternating sum of values at the corners of the box. -/
theorem tendsto_coeff {X : Type*} {l : Filter X} {σ : Finset ι} {f : X → (ι → ℂ) → E}
    {f₀ : (ι → ℂ) → E} {s : ι → ℂ} (hf : ∀ᶠ x in l, AnalyticOnNhd ℂ (f x) (unitBox σ s))
    (hf₀ : AnalyticOnNhd ℂ f₀ (unitBox σ s))
    (h : ∀ p ∈ unitBox σ s, Tendsto (fun x ↦ f x p) l (𝓝 (f₀ p))) :
    Tendsto (fun x ↦ coeff σ (f x) s) l (𝓝 (coeff σ f₀ s)) := by
  rw [coeff_eq_boxDiff hf₀]
  refine Tendsto.congr' (hf.mono fun x hx ↦ (coeff_eq_boxDiff hx).symm) ?_
  exact tendsto_finsetSum _ fun τ hτ ↦
    (h _ (piecewise_mem_unitBox (Finset.mem_powerset.1 hτ) s)).const_smul _

/-- **The coefficient does not depend on the order of the derivatives**: the integral over the
unit box of the mixed derivative taken in the order of any list `l` without repetitions which
lists `σ` is the coefficient `f_σ`. -/
theorem setIntegral_Dσ_eq_coeff {l : List ι} (hl : l.Nodup) {σ : Finset ι}
    (hlσ : l.toFinset = σ) {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) :
    ∫ y in univ.pi (fun _ : σ => Icc (0 : ℝ) 1), Dσ l σ f (updateFinset s σ fun i => (y i : ℂ)) =
      coeff σ f s := by
  rw [setIntegral_Dσ_eq_boxDiff hl hlσ hf, coeff_eq_boxDiff hf]

/-! ### Upstream's term -/

/-- **Upstream's term is the Core's coefficient**: for a list `l` without repetitions containing
`σ`, a base point `s` which vanishes in the variables of `l` outside `σ`, and `f` analytic on the
box of `σ` at `s`, the iterated expansion `term l σ f s` in the order of `l` is `f_σ`. -/
theorem term_eq_coeff {l : List ι} (hl : l.Nodup) {σ : Finset ι} (hσ : σ ⊆ l.toFinset)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hs : ∀ i ∈ l, i ∉ σ → s i = 0)
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : term l σ f s = coeff σ f s := by
  rw [term_eq_boxDiff hl hσ hs hf, coeff_eq_boxDiff hf]

/-- Upstream's term does not depend on the order of the list of the variables. -/
theorem term_eq_of_perm {l l' : List ι} (hl : l.Nodup) (hp : l.Perm l') {σ : Finset ι}
    (hσ : σ ⊆ l.toFinset) {f : (ι → ℂ) → E} {s : ι → ℂ} (hs : ∀ i ∈ l, i ∉ σ → s i = 0)
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : term l σ f s = term l' σ f s := by
  rw [term_eq_boxDiff hl hσ hs hf, term_eq_boxDiff (hp.nodup_iff.1 hl)
    (by rwa [← List.toFinset_eq_of_perm l l' hp]) (fun i hi => hs i (hp.mem_iff.2 hi)) hf]

/-- Upstream's term does not depend on the variables of the list outside `σ`, at a base point
which vanishes there. -/
theorem term_filter_mem {l : List ι} (hl : l.Nodup) {σ : Finset ι} (hσ : σ ⊆ l.toFinset)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hs : ∀ i ∈ l, i ∉ σ → s i = 0)
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) :
    term (l.filter (· ∈ σ)) σ f s = term l σ f s := by
  rw [term_eq_boxDiff hl hσ hs hf, term_eq_boxDiff (hl.filter _)
    (fun i hi => by simpa [hi] using hσ hi) (fun i hi hiσ => by simp_all) hf]

/-! ### Locality, vanishing and relabelling -/

/-- The coefficient reads `f` on the box only. -/
theorem coeff_congr_of_eqOn {σ : Finset ι} {f g : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (hg : AnalyticOnNhd ℂ g (unitBox σ s))
    (h : EqOn f g (unitBox σ s)) : coeff σ f s = coeff σ g s := by
  rw [coeff_eq_boxDiff hf, coeff_eq_boxDiff hg, boxDiff_congr_of_eqOn h]

omit [CompleteSpace E] in
/-- **A function blind to the parameters of `σ₂` is analytic on the box of `σ₁ ∪ σ₂`** if it is
analytic on the box of `σ₁`, for `σ₂` disjoint from `σ₁`: it is its composition with the affine
map `p ↦ σ₂.piecewise s p`, which resets the parameters of `σ₂` to the base point and maps the box
of `σ₁ ∪ σ₂` into that of `σ₁`. -/
theorem analyticOnNhd_unitBox_union_of_dependsOn {σ₁ σ₂ : Finset ι} (hσ : Disjoint σ₁ σ₂)
    {f : (ι → ℂ) → E} {s : ι → ℂ} (hd : DependsOn f (↑σ₂)ᶜ)
    (hf : AnalyticOnNhd ℂ f (unitBox σ₁ s)) : AnalyticOnNhd ℂ f (unitBox (σ₁ ∪ σ₂) s) := by
  have he : f = fun p => f (σ₂.piecewise s p) :=
    funext fun p => (hd.apply_piecewise disjoint_compl_left s p).symm
  intro p hp
  rw [he]
  refine (hf _ ⟨fun i hi => ?_, fun i hi => ?_⟩).comp
    (analyticAt_const.finsetPiecewise analyticAt_id)
  · have h₂ : i ∉ σ₂ := Finset.disjoint_left.1 hσ hi
    simpa [h₂] using hp.1 i (Finset.mem_union_left _ hi)
  · by_cases h₂ : i ∈ σ₂
    · simp [h₂]
    · simpa [h₂] using hp.2 i (by simp [hi, h₂])

omit [CompleteSpace E] in
/-- A function analytic on the box of `τ` at `s`, read at the points `τ.piecewise p s` (`p` on `τ`,
`s` elsewhere), is analytic on the box. -/
theorem analyticOnNhd_comp_piecewise {τ : Finset ι} {g : (ι → ℂ) → E} {s : ι → ℂ}
    (hg : AnalyticOnNhd ℂ g (unitBox τ s)) :
    AnalyticOnNhd ℂ (fun p => g (τ.piecewise p s)) (unitBox τ s) := fun p hp =>
  (hg _ (by rwa [piecewise_eq_of_mem_unitBox hp])).comp
    (analyticAt_id.finsetPiecewise analyticAt_const)

/-- **The coefficient of `τ` reads the parameters of `τ` only**: a function `g` analytic on the box
of `τ` at `s`, read at the points `τ.piecewise p s` (`p` on `τ`, `s` elsewhere), has the coefficient
of `τ` at `s` of `g`. -/
theorem coeff_comp_piecewise {τ : Finset ι} {g : (ι → ℂ) → E} {s : ι → ℂ}
    (hg : AnalyticOnNhd ℂ g (unitBox τ s)) :
    coeff τ (fun p => g (τ.piecewise p s)) s = coeff τ g s :=
  coeff_congr_of_eqOn (analyticOnNhd_comp_piecewise hg) hg fun p hp => by
    simp only [piecewise_eq_of_mem_unitBox hp]

/-- `lem:parameter-expansion`, the last statement, for the coefficient at any base point: if, on
the box, `f` does not depend on `s(Δ)` for some `Δ ∈ σ` (it takes the same values at
`s(Δ) = 1` and `s(Δ) = 0`), then `f_σ = 0`. -/
theorem coeff_eq_zero_of_update {σ : Finset ι} {Δ : ι} (hΔ : Δ ∈ σ) {f : (ι → ℂ) → E}
    {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox σ s))
    (h : ∀ p ∈ unitBox σ s, f (update p Δ 1) = f (update p Δ 0)) : coeff σ f s = 0 := by
  rw [coeff_eq_boxDiff hf,
    boxDiff_eq_zero_of_update hΔ fun τ hτ => h _ (piecewise_mem_unitBox hτ s)]

/-- `lem:parameter-expansion`, the last statement, from upstream's invariance `Inv Δ f` of `f`
under the translations of `s(Δ)`. -/
theorem coeff_eq_zero_of_inv {σ : Finset ι} {Δ : ι} (hΔ : Δ ∈ σ) {f : (ι → ℂ) → E}
    {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (h : Inv Δ f) : coeff σ f s = 0 :=
  coeff_eq_zero_of_update hΔ hf fun p _ => by
    have : update p Δ 1 = update p Δ 0 + (1 : ℂ) • Pi.single Δ 1 := funext fun i => by
      by_cases hi : i = Δ
      · subst hi
        simp
      · simp [hi]
    rw [this, h]

/-- `lem:parameter-expansion`, the last statement, for a function which reads every parameter but
one: if `f` does not depend on `s(Δ)` for some `Δ ∈ σ` (`DependsOn f {Δ}ᶜ`), then `f_σ = 0`. -/
theorem coeff_eq_zero_of_dependsOn {σ : Finset ι} {Δ : ι} (hΔ : Δ ∈ σ) {f : (ι → ℂ) → E}
    {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (h : DependsOn f {Δ}ᶜ) :
    coeff σ f s = 0 :=
  coeff_eq_zero_of_update hΔ hf fun p _ => by
    rw [h.apply_update_of_notMem (by simp), h.apply_update_of_notMem (by simp)]

omit [Fintype ι] in
/-- Relabelling the parameters along `e : ι ≃ κ`: the coefficient of `σ.map e` of `f` at `s` is
the coefficient of `σ` of `f` read through `e` at `s ∘ e`. -/
theorem coeff_map_equiv {κ : Type*} [DecidableEq κ] [Fintype κ] (e : ι ≃ κ) {σ : Finset ι}
    {f : (κ → ℂ) → E} {s : κ → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox (σ.map e.toEmbedding) s)) :
    coeff (σ.map e.toEmbedding) f s = coeff σ (fun p => f (p ∘ e.symm)) (s ∘ e) := by
  have : Fintype ι := Fintype.ofEquiv κ e.symm
  have hmem : MapsTo (fun p : ι → ℂ => p ∘ e.symm) (unitBox σ (s ∘ e))
      (unitBox (σ.map e.toEmbedding) s) :=
    fun p hp => ⟨fun k hk => hp.1 _ (Finset.mem_map_equiv.1 hk), fun k hk => by
      simpa using hp.2 (e.symm k) (by simpa [Finset.mem_map_equiv] using hk)⟩
  have hL : AnalyticOnNhd ℂ (fun p : ι → ℂ => p ∘ e.symm) univ :=
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ)
      (e.symm k)).analyticOnNhd univ
  rw [coeff_eq_boxDiff hf, coeff_eq_boxDiff (f := fun p => f (p ∘ e.symm))
    (hf.comp (hL.mono (subset_univ _)) hmem), boxDiff_map_equiv]

/-! ### Linearity -/

omit [Fintype ι] in
@[simp]
theorem coeff_zero [Finite ι] (σ : Finset ι) (s : ι → ℂ) : coeff σ (0 : (ι → ℂ) → E) s = 0 := by
  have := Fintype.ofFinite ι
  rw [coeff_eq_boxDiff (f := (0 : (ι → ℂ) → E)) analyticOnNhd_const, boxDiff_zero]

theorem coeff_add {σ : Finset ι} {f g : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (hg : AnalyticOnNhd ℂ g (unitBox σ s)) :
    coeff σ (f + g) s = coeff σ f s + coeff σ g s := by
  rw [coeff_eq_boxDiff (hf.add hg), coeff_eq_boxDiff hf, coeff_eq_boxDiff hg, boxDiff_add]

theorem coeff_neg {σ : Finset ι} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : coeff σ (-f) s = -coeff σ f s := by
  rw [coeff_eq_boxDiff hf.neg, coeff_eq_boxDiff hf, boxDiff_neg]

theorem coeff_sub {σ : Finset ι} {f g : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (hg : AnalyticOnNhd ℂ g (unitBox σ s)) :
    coeff σ (f - g) s = coeff σ f s - coeff σ g s := by
  rw [coeff_eq_boxDiff (hf.sub hg), coeff_eq_boxDiff hf, coeff_eq_boxDiff hg, boxDiff_sub]

theorem coeff_smul {σ : Finset ι} (c : ℂ) {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : coeff σ (c • f) s = c • coeff σ f s := by
  rw [coeff_eq_boxDiff hf.const_smul, coeff_eq_boxDiff hf, boxDiff_smul]

theorem coeff_sum {α : Type*} {σ : Finset ι} (t : Finset α) {f : α → (ι → ℂ) → E} {s : ι → ℂ}
    (hf : ∀ a ∈ t, AnalyticOnNhd ℂ (f a) (unitBox σ s)) :
    coeff σ (∑ a ∈ t, f a) s = ∑ a ∈ t, coeff σ (f a) s := by
  rw [coeff_eq_boxDiff (Finset.analyticOnNhd_sum t hf), boxDiff_sum]
  exact Finset.sum_congr rfl fun a ha => (coeff_eq_boxDiff (hf a ha)).symm

/-- Continuous linear maps commute with the coefficient. -/
theorem map_coeff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    (L : E →L[ℂ] E') {σ : Finset ι} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) : L (coeff σ f s) = coeff σ (fun p => L (f p)) s := by
  rw [coeff_eq_boxDiff hf, coeff_eq_boxDiff (f := fun p => L (f p))
    ((L.analyticOnNhd univ).comp hf (mapsTo_univ _ _)), map_boxDiff]

/-- The coefficient of a pair of functions is the pair of their coefficients. -/
theorem coeff_prodMk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    {σ : Finset ι} {f : (ι → ℂ) → E} {g : (ι → ℂ) → E'} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox σ s)) (hg : AnalyticOnNhd ℂ g (unitBox σ s)) :
    coeff σ (fun p => (f p, g p)) s = (coeff σ f s, coeff σ g s) := by
  have h : AnalyticOnNhd ℂ (fun p => (f p, g p)) (unitBox σ s) := fun p hp =>
    (hf p hp).prod (hg p hp)
  exact Prod.ext (map_coeff (ContinuousLinearMap.fst ℂ E E') h)
    (map_coeff (ContinuousLinearMap.snd ℂ E E') h)

omit [Fintype ι] [CompleteSpace E] in
/-- The integral in an outer variable of the alternating sum is the alternating sum of the
integral. -/
theorem integral_boxDiff {α : Type*} [MeasurableSpace α] {μ : Measure α} {σ : Finset ι}
    {F : α → (ι → ℂ) → E} {s : ι → ℂ}
    (hF : ∀ τ ⊆ σ, Integrable (fun a => F a (τ.piecewise 1 (σ.piecewise 0 s))) μ) :
    ∫ a, boxDiff σ (F a) s ∂μ = boxDiff σ (fun p => ∫ a, F a p ∂μ) s := by
  simp only [boxDiff_eq_sum_smul ℝ]
  rw [integral_finsetSum _ fun τ hτ => ?_]
  · simp only [integral_smul]
  · exact (hF τ (Finset.mem_powerset.1 hτ)).smul _

/-- The integral in an outer variable of the coefficient is the coefficient of the integral, for
integrands and an integral analytic on the box. -/
theorem integral_coeff {α : Type*} [MeasurableSpace α] {μ : Measure α} {σ : Finset ι}
    {F : α → (ι → ℂ) → E} {s : ι → ℂ} (hF : ∀ a, AnalyticOnNhd ℂ (F a) (unitBox σ s))
    (hI : AnalyticOnNhd ℂ (fun p => ∫ a, F a p ∂μ) (unitBox σ s))
    (hint : ∀ p ∈ unitBox σ s, Integrable (fun a => F a p) μ) :
    ∫ a, coeff σ (F a) s ∂μ = coeff σ (fun p => ∫ a, F a p ∂μ) s := by
  simp_rw [coeff_eq_boxDiff (hF _), coeff_eq_boxDiff hI]
  exact integral_boxDiff fun τ hτ => hint _ (piecewise_mem_unitBox hτ s)

/-- The coefficient is continuous in an outer variable in which `f` is continuous on the box. -/
theorem continuous_coeff {X : Type*} [TopologicalSpace X] {σ : Finset ι} {F : X → (ι → ℂ) → E}
    {s : ι → ℂ} (hF : ∀ x, AnalyticOnNhd ℂ (F x) (unitBox σ s))
    (hc : ∀ p ∈ unitBox σ s, Continuous fun x => F x p) :
    Continuous fun x => coeff σ (F x) s := by
  simp_rw [coeff_eq_boxDiff (hF _), boxDiff]
  exact continuous_finsetSum _ fun τ hτ =>
    (hc _ (piecewise_mem_unitBox (Finset.mem_powerset.1 hτ) s)).fun_const_smul _

end Analytic

/-! ### Analyticity in the base point and the bounds -/

/-- The corner `p_τ` of the box depends analytically on the base point. -/
theorem analyticAt_piecewise [Fintype ι] (σ τ : Finset ι) (s : ι → ℂ) :
    AnalyticAt ℂ (fun s : ι → ℂ => τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 s)) s :=
  analyticAt_const.finsetPiecewise (analyticAt_const.finsetPiecewise analyticAt_id)

/-- The alternating sum is analytic in the base point where `f` is analytic at the corners. -/
theorem analyticAt_boxDiff [Fintype ι] {σ : Finset ι} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (h : ∀ τ ⊆ σ, AnalyticAt ℂ f (τ.piecewise 1 (σ.piecewise 0 s))) :
    AnalyticAt ℂ (boxDiff σ f) s := by
  rw [show boxDiff σ f = fun s => ∑ τ ∈ σ.powerset,
      (-1 : ℂ) ^ (σ \ τ).card • f (τ.piecewise 1 (σ.piecewise 0 s)) from
    funext (boxDiff_eq_sum_smul ℂ σ f)]
  refine Finset.analyticAt_fun_sum _ fun τ hτ => ?_
  exact ((h τ (Finset.mem_powerset.1 hτ)).comp_of_eq (analyticAt_piecewise σ τ s)
    rfl).fun_const_smul

/-- **The coefficient is analytic in the base point** (in the parameters outside `σ`, on which
alone it depends) on the open polydisc of a radius `r > 1` on which `f` is analytic. -/
theorem analyticOnNhd_coeff_of_ball [Fintype ι] [CompleteSpace E] (σ : Finset ι) {r : ℝ}
    (hr : 1 < r) {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    AnalyticOnNhd ℂ (coeff σ f) (ball 0 r) := fun s hs => by
  refine (analyticAt_boxDiff (σ := σ) (f := f) fun τ hτ =>
    hf _ (unitBox_subset_ball hr hs (piecewise_mem_unitBox hτ s))).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hs] with s' hs'
  exact (coeff_eq_boxDiff (hf.mono (unitBox_subset_ball hr hs'))).symm

/-- `eq:parameter-expansion`, the bound of the coefficient at a base point of the open polydisc of
a radius `r > 1` on which `f` is analytic and bounded by `F`: `|f_σ| ≤ F (r - 1)^{-#σ}`. -/
theorem norm_coeff_le_div_pow_of_ball [Fintype ι] [CompleteSpace E] (σ : Finset ι) {r : ℝ}
    (hr : 1 < r) {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f (ball 0 r)) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) r, ‖f p‖ ≤ F) {s : ι → ℂ} (hs : s ∈ ball (0 : ι → ℂ) r) :
    ‖coeff σ f s‖ ≤ F / (r - 1) ^ σ.card := by
  rw [← term_eq_coeff (Finset.nodup_toList σ) (by simp)
    (fun i hi hiσ => absurd (Finset.mem_toList.1 hi) hiσ) (hf.mono (unitBox_subset_ball hr hs))]
  exact norm_term_le_div_pow_of_ball _ (Finset.nodup_toList σ) hr f hf hF (by simp) s hs

/-- `eq:parameter-expansion`, the bound of the coefficient at a base point of the open polydisc
`|s(Δ)| < e^{κ₁}`, `κ₁ ≥ 1`, on which `f` is analytic and bounded by `F`:
`|f_σ| ≤ F e^{-(κ₁ - 1)#σ}`. -/
theorem norm_coeff_le_of_ball [Fintype ι] [CompleteSpace E] (σ : Finset ι) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁))) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖f p‖ ≤ F) {s : ι → ℂ}
    (hs : s ∈ ball (0 : ι → ℂ) (Real.exp κ₁)) :
    ‖coeff σ f s‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) := by
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  rw [← term_eq_coeff (Finset.nodup_toList σ) (by simp)
    (fun i hi hiσ => absurd (Finset.mem_toList.1 hi) hiσ) (hf.mono (unitBox_subset_ball he hs))]
  exact norm_term_le_of_ball _ (Finset.nodup_toList σ) hκ f hf hF (by simp) s hs

/-! ### The expansion in parameters with the Core's coefficients -/

section Expansion

variable [Fintype ι] [CompleteSpace E]

/-- `eq:parameter-expansion`, first part, with the Core's coefficients: for `f` analytic on the
open polydisc of a radius `r > 1`, a base point `s` in it and the parameters `σ₀` of the
expansion, `f(1_{σ₀}, s) = Σ_{σ ⊆ σ₀} f_σ`, where `f_σ` is formed at the point which vanishes on
`σ₀ \ σ` and is `s` outside `σ₀`. -/
theorem expansion_coeff_of_ball (σ₀ : Finset ι) {r : ℝ} (hr : 1 < r) (f : (ι → ℂ) → E)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (s : ι → ℂ) (hs : s ∈ ball (0 : ι → ℂ) r) :
    f (σ₀.piecewise 1 s) = ∑ σ ∈ σ₀.powerset, coeff σ f (σ₀.piecewise (0 : ι → ℂ) s) := by
  have hs' : σ₀.piecewise (0 : ι → ℂ) s ∈ ball (0 : ι → ℂ) r := by
    rw [mem_ball_zero_iff] at hs ⊢
    refine (pi_norm_lt_iff (zero_lt_one.trans hr)).2 fun i => ?_
    by_cases hi : i ∈ σ₀
    · simpa [hi] using zero_lt_one.trans hr
    · simpa [hi] using (norm_le_pi_norm s i).trans_lt hs
  have hset : setOne σ₀.toList (σ₀.piecewise 0 s) = σ₀.piecewise (1 : ι → ℂ) s := by
    rw [setOne_eq_piecewise, Finset.toList_toFinset, Finset.piecewise_idem_right]
  rw [← hset, expansion_of_ball σ₀.toList (Finset.nodup_toList σ₀) hr f hf _ hs',
    Finset.toList_toFinset]
  refine Finset.sum_congr rfl fun σ hσ => term_eq_coeff (Finset.nodup_toList σ₀)
    (by simpa using Finset.mem_powerset.1 hσ) (fun i hi _ => by simp [Finset.mem_toList.1 hi])
    (hf.mono (unitBox_subset_ball hr hs'))

/-- `lem:parameter-expansion`, `eq:parameter-expansion`, as the Core states it, with the Core's
coefficients: for `κ₁ ≥ 1` and `f` analytic and bounded by `F` on the open polydisc
`|s(Δ)| < e^{κ₁}` of `ℂ^ι`, `f(1, …, 1) = Σ_{σ ⊆ ι} f_σ` and `|f_σ| ≤ F e^{-(κ₁ - 1)#σ}`, where
`f_σ = coeff σ f 0`. The last statement of the lemma is `coeff_eq_zero_of_update`; the forms at a
base point are `expansion_coeff_of_ball` and `norm_coeff_le_of_ball`. -/
theorem parameter_expansion_coeff_of_ball {κ₁ : ℝ} (hκ : 1 ≤ κ₁) (f : (ι → ℂ) → E)
    (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁))) {F : ℝ}
    (hF : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖f p‖ ≤ F) :
    f 1 = ∑ σ ∈ (Finset.univ : Finset ι).powerset, coeff σ f 0 ∧
      ∀ σ : Finset ι, ‖coeff σ f 0‖ ≤ F * Real.exp (-(κ₁ - 1) * σ.card) := by
  have he : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) (Real.exp κ₁) := mem_ball_self (by linarith)
  refine ⟨?_, fun σ => norm_coeff_le_of_ball σ hκ hf hF h0⟩
  simpa using expansion_coeff_of_ball Finset.univ he f hf 0 h0

/-- **The expansion about a centre** (Core, `eq:parameter-expansion` with the parameters of the
cubes outside a centre `D`, as in `eq:parameter-localisation`, `eq:activity-expansion` and the
proof of `lem:determinant-polymers`(iii)): for `f` analytic on the open polydisc of a radius
`r > 1`, `f` at the parameters `1` outside `D` and `0` on `D` is the sum, over the sets `Y ⊇ D`,
of the coefficients of `Y \ D` at `0`. -/
theorem apply_compl_piecewise_eq_sum_coeff_sdiff (D : Finset ι) {r : ℝ} (hr : 1 < r)
    {f : (ι → ℂ) → E} (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    f (Dᶜ.piecewise 1 0) = ∑ Y with D ⊆ Y, coeff (Y \ D) f 0 := by
  rw [expansion_coeff_of_ball Dᶜ hr f hf 0 (mem_ball_self (by linarith)), Finset.piecewise_same]
  refine Finset.sum_nbij' (fun σ ↦ D ∪ σ) (fun Y ↦ Y \ D) (fun σ _ ↦ by simp)
    (fun Y _ ↦ by simp) (fun σ hσ ↦ ?_)
    (fun Y hY ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.1 hY).2) fun σ hσ ↦ ?_ <;>
    rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_left] at hσ
  · exact Finset.union_sdiff_cancel_left hσ
  · rw [Finset.union_sdiff_cancel_left hσ]

end Expansion

end ParamExp

end CoreLean
