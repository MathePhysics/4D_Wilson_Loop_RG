module

public import CoreLean.WilsonLoop.FixedVolumeGap.Gibbs
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.DependsOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Reflection
public import CoreLean.WilsonLoop.Proof.ProductMeasure

/-!
# Site reflection positivity on rectangular periodic lattices

[WL] `lem:lattice-reflection-positivity` for the measure of [FV] `eq:measure`, as needed
in [FV] `lem:sparse`. Only the side normal to the reflecting planes must be even.

* `TorusReflection.pullback` reverses normal bonds and fixes tangential bonds in the planes.
* `TorusReflection.action_eq` splits the action as in [WL] `eq:half-action`.
* `TorusReflection.DependsOnHalf` expresses locality on the closed half. It is preserved
  by addition, subtraction, multiplication, finite sums and finite products.
* `TorusReflection.integral_mul_conj_pullback_nonneg` applies product reflection positivity
  to the observable times the exponential of the half action.
* `TorusReflection.norm_integral_mul_conj_pullback_sq_le` is reflection Cauchy–Schwarz.
* `TorusReflection.norm_integral_prod_le_prod_rpow` bounds the mixed expectation in terms
  of the fully reflected expectations.
* `TorusReflection.torusGibbsReal_forall_mem_le_rpow` specialises the mixed bound to
  reflected copies of an event on a set of cells.

The level of the lower endpoint distinguishes the two normal bonds even for a side of
length two. Tangential plaquettes in either plane have half weight.

The lower vertex identifies a unit cell with a site, so `Chessboard.Cell n` and `TorusSite n`
are definitionally equal. Reflection through `a` acts by `2 * a - x μ` on sites and by
`2 * a - 1 - x μ` on lower vertices of cells.
-/

@[expose] public section

open MeasureTheory Chessboard
open scoped ComplexConjugate ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop.TorusReflection

section

variable {N d : ℕ} {n : Fin d → ℕ} {G : GaugeGroup N} (μ : Fin d) (a : ZMod (n μ))

/-- Level counted from the reflecting plane through `a` ([WL] `eq:half-action`). -/
def level (x : TorusSite n) : ℕ := (x μ - a).val

/-- The pullback under reflection through sites ([WL] `lem:lattice-reflection-positivity`). -/
def pullback (U : TorusField G n) : TorusField G n := fun ν x ↦
  if ν = μ then (U ν (reflect μ (2 * a) x - TorusSite.unit μ))⁻¹
  else U ν (reflect μ (2 * a) x)

private theorem wilsonTerm_swap (U : TorusField G n) (i j : Fin d) (x : TorusSite n) :
    wilsonTerm (U.plaq i j x) = wilsonTerm (U.plaq j i x) := by
  rw [← wilsonTerm_inv]
  congr 1
  unfold TorusField.plaq
  group

private theorem wilsonTerm_normal (U : TorusField G n) {j : Fin d} (hj : j ≠ μ)
    (x : TorusSite n) :
    wilsonTerm ((pullback μ a U).plaq μ j x) =
      wilsonTerm (U.plaq μ j (reflect μ (2 * a) x - TorusSite.unit μ)) := by
  let y := reflect μ (2 * a) x - TorusSite.unit μ
  rw [← wilsonTerm_inv (U.plaq ..), ← wilsonTerm_mul_mul_inv (U μ y)]
  congr 1
  simp only [TorusField.plaq, pullback, y, TorusSite.unit, reflect_add_single,
    hj, ite_false, ite_true, sub_add_cancel, add_sub_right_comm]
  group

/-- A reflected plaquette has the same weight as the plaquette with the reflected base,
shifted down one step if normal to the plane ([FV] `lem:sparse`). -/
theorem wilsonTerm_plaq_pullback (U : TorusField G n) {i j : Fin d} (h : i ≠ j)
    (x : TorusSite n) :
    wilsonTerm ((pullback μ a U).plaq i j x) =
      wilsonTerm (U.plaq i j (reflect μ (2 * a) x -
        if i = μ ∨ j = μ then TorusSite.unit μ else 0)) := by
  by_cases hi : i = μ
  · subst i
    simpa using wilsonTerm_normal μ a U h.symm x
  by_cases hj : j = μ
  · subst j
    rw [wilsonTerm_swap, wilsonTerm_swap U]
    simpa using wilsonTerm_normal μ a U hi x
  simp [TorusField.plaq, pullback, hi, hj, TorusSite.unit, reflect_add_single]

variable [∀ i, NeZero (n i)]

private theorem level_reflect (x : TorusSite n) :
    level μ a (reflect μ (2 * a) x) =
      if level μ a x = 0 then 0 else n μ - level μ a x := by
  simp only [level, reflect_apply, Function.update_self,
    show 2 * a - x μ - a = -(x μ - a) by ring, ZMod.neg_val, ZMod.val_eq_zero]

private theorem level_normal (x : TorusSite n) :
    level μ a (reflect μ (2 * a) x - TorusSite.unit μ) = n μ - 1 - level μ a x := by
  simp only [level, TorusSite.unit, Pi.sub_apply, Pi.single_eq_same, reflect_apply,
    Function.update_self, show 2 * a - x μ - 1 - a = -(x μ - a) - 1 by ring,
    ZMod.val_neg_sub_one]

variable (m : ℕ)

/-- Positive bonds in the closed half ([WL] `sec:lattice-reflection-positivity`).
A normal bond must start strictly before the opposite plane. -/
def InHalf (ν : Fin d) (x : TorusSite n) : Prop :=
  if ν = μ then level μ a x < m else level μ a x ≤ m

/-- Bonds tangent to the two fixed planes ([WL] `sec:lattice-reflection-positivity`). -/
def OnPlane (ν : Fin d) (x : TorusSite n) : Prop :=
  ν ≠ μ ∧ (level μ a x = 0 ∨ level μ a x = m)

variable {μ a m}

omit [∀ i, NeZero (n i)] in
/-- The closed half includes both planes ([WL] `sec:lattice-reflection-positivity`). -/
theorem OnPlane.inHalf {ν : Fin d} {x : TorusSite n} (h : OnPlane μ a m ν x) :
    InHalf μ a m ν x := by
  rw [InHalf, ite_eq_right h.1]
  have := h.2
  omega

omit [∀ i, NeZero (n i)] in
/-- Reflection fixes the plane bonds pointwise ([WL] `lem:lattice-reflection-positivity`). -/
theorem pullback_of_onPlane (hn : n μ = 2 * m) (U : TorusField G n)
    {ν : Fin d} {x : TorusSite n} (h : OnPlane μ a m ν x) :
    pullback μ a U ν x = U ν x := by
  have he : -(x μ - a) = x μ - a := (ZMod.neg_eq_self_iff _).mpr
    (h.2.imp (ZMod.val_eq_zero _).mp (fun e ↦ (congrArg (2 * ·) e).trans hn.symm))
  rw [pullback, ite_eq_right h.1]
  congr 1
  funext j
  by_cases hj : j = μ
  · subst j; simp only [reflect_apply, Function.update_self]; linear_combination he
  · simp [hj]

private theorem pullback_congr (hn : n μ = 2 * m) {U V : TorusField G n}
    (h : ∀ ν x, ¬ InHalf μ a m ν x → U ν x = V ν x) {ν : Fin d} {x : TorusSite n}
    (hx : InHalf μ a m ν x) (hp : ¬ OnPlane μ a m ν x) :
    pullback μ a U ν x = pullback μ a V ν x := by
  by_cases he : ν = μ
  · subst ν
    simp only [pullback, ite_true]
    rw [h]
    simp only [InHalf, ite_true, level_normal] at hx ⊢
    omega
  · simp only [pullback, he, ite_false]
    rw [h]
    simp only [InHalf, he, ite_false, level_reflect] at hx ⊢
    have := mt (And.intro he) hp
    split <;> omega

variable (μ a m)

/-- Fraction of a plaquette assigned to the positive half ([WL] `eq:half-action`). -/
def weight (i j : Fin d) (x : TorusSite n) : ℝ :=
  if i = μ ∨ j = μ then (if level μ a x < m then 1 else 0)
  else if level μ a x = 0 ∨ level μ a x = m then 1 / 2
  else if level μ a x < m then 1 else 0

/-- The portion of the action in the closed half, with weight one half on the fixed planes
([WL] `eq:half-action`). -/
def halfAction (U : TorusField G n) : ℝ :=
  ∑ i, ∑ j, if i < j then ∑ x, weight μ a m i j x * wilsonTerm (U.plaq i j x) else 0

theorem continuous_halfAction : Continuous (halfAction μ a m : TorusField G n → ℝ) := by
  unfold halfAction
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  split
  · exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul
      (continuous_wilsonTerm.comp (TorusField.continuous_plaq i j x))
  · exact continuous_const

variable {μ a m}

private theorem weight_add (hn : n μ = 2 * m) (i j : Fin d) (x : TorusSite n) :
    weight μ a m i j (reflect μ (2 * a) x -
      if i = μ ∨ j = μ then TorusSite.unit μ else 0) + weight μ a m i j x = 1 := by
  have hl : level μ a x < n μ := ZMod.val_lt _
  by_cases h : i = μ ∨ j = μ
  · simp only [weight, h, ite_true, level_normal]
    split_ifs <;> first | omega | norm_num
  · simp only [weight, h, ite_false, sub_zero, level_reflect]
    split_ifs <;> first | omega | norm_num

/-- The two halves give the full action ([WL] `lem:lattice-reflection-positivity`). -/
theorem action_eq (hn : n μ = 2 * m) (U : TorusField G n) :
    U.action = halfAction μ a m U + halfAction μ a m (pullback μ a U) := by
  unfold TorusField.action halfAction
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i < j
  swap
  · simp [h]
  simp only [h, ite_true, wilsonTerm_plaq_pullback μ a U h.ne]
  let e := (reflect μ (2 * a)).trans (Equiv.subRight
    (if i = μ ∨ j = μ then TorusSite.unit μ else 0))
  let T (x) := wilsonTerm (U.plaq i j x)
  calc
    ∑ x, T x = ∑ x, T (e x) := (Equiv.sum_comp e T).symm
    _ = ∑ x, (weight μ a m i j (e x) * T (e x) + weight μ a m i j x * T (e x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← add_mul, show weight μ a m i j (e x) + _ = 1 from weight_add hn i j x, one_mul]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      exact congrArg (· + ∑ x, weight μ a m i j x * T (e x))
        (Equiv.sum_comp e fun x ↦ weight μ a m i j x * T x)

omit [∀ i, NeZero (n i)] in
private theorem level_step (hn : n μ = 2 * m) (x : TorusSite n) (h : level μ a x < m) :
    level μ a (x + TorusSite.unit μ) = level μ a x + 1 := by
  unfold level at h ⊢
  rw [Pi.add_apply, TorusSite.unit, Pi.single_eq_same, add_sub_right_comm,
    ZMod.val_add_of_lt, ZMod.val_one'' (by omega)]
  rw [ZMod.val_one'' (by omega)]
  omega

/-- The half action uses only the bonds of the closed half ([WL] `eq:half-action`). -/
theorem halfAction_congr (hn : n μ = 2 * m) {U V : TorusField G n}
    (h : ∀ ν x, InHalf μ a m ν x → U ν x = V ν x) :
    halfAction μ a m U = halfAction μ a m V := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  swap
  · rfl
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hw : weight μ a m i j x = 0
  · rw [hw, zero_mul, zero_mul]
  have hl : level μ a x ≤ m := by
    by_contra! he
    apply hw
    unfold weight
    split_ifs <;> first | omega | rfl
  have hc (e : i = μ ∨ j = μ) : level μ a x < m := by
    by_contra he
    exact hw (by simp [weight, e, he])
  have hs (k : Fin d) (hk : k = μ → i = μ ∨ j = μ) :
      level μ a (x + TorusSite.unit k) =
        if k = μ then level μ a x + 1 else level μ a x := by
    split_ifs with he
    · subst k; exact level_step hn _ (hc (hk rfl))
    · simp [level, TorusSite.unit, Pi.single_eq_of_ne (Ne.symm he)]
  unfold TorusField.plaq
  rw [h i x, h j (x + TorusSite.unit i), h i (x + TorusSite.unit j), h j x] <;>
    simp only [InHalf, hs i Or.inl, hs j Or.inr] <;>
    split_ifs <;> omega

variable (μ a m) [CompactSpace G.carrier]

/-- Reindexing the bonds and inverting the normal ones preserves product Haar measure
([WL] `lem:lattice-reflection-positivity`). -/
theorem measurePreserving_pullback :
    MeasurePreserving (pullback μ a : TorusField G n → _) (torusHaar G n) (torusHaar G n) := by
  let p : Measure (TorusSite n → G.carrier) := Measure.pi fun _ ↦ haar G
  let f (ν : Fin d) (W : TorusSite n → G.carrier) (x : TorusSite n) :=
    if ν = μ then (W (reflect μ (2 * a) x - TorusSite.unit μ))⁻¹
    else W (reflect μ (2 * a) x)
  have hf (ν) : MeasurePreserving (f ν) p p := by
    by_cases h : ν = μ
    · have hi : MeasurePreserving (fun (W : TorusSite n → G.carrier) x ↦ (W x)⁻¹) p p :=
        measurePreserving_pi _ _ fun _ ↦ Measure.measurePreserving_inv (haar G)
      have he := (measurePreserving_piCongrLeft (fun _ ↦ haar G)
        ((reflect μ (2 * a)).trans (Equiv.subRight (TorusSite.unit μ)))).symm
      simpa [f, h, Function.comp_def] using hi.comp he
    · simpa [f, h] using
        (measurePreserving_piCongrLeft (fun _ ↦ haar G) (reflect μ (2 * a))).symm
  exact measurePreserving_pi _ _ hf

/-- Dependence only on the bonds of the closed positive half
([WL] `sec:lattice-reflection-positivity`). -/
def DependsOnHalf (F : TorusField G n → ℂ) : Prop :=
  ∀ U V, (∀ ν x, InHalf μ a m ν x → U ν x = V ν x) → F U = F V

variable {μ a m}

section Locality

omit [∀ i, NeZero (n i)] [CompactSpace G.carrier]

variable {F H : TorusField G n → ℂ}

/-- Indexing the field by positive bonds identifies locality on the closed half
([WL] `sec:lattice-reflection-positivity`) with `DependsOn` on that set of bonds. -/
theorem dependsOnHalf_iff_dependsOn :
    DependsOnHalf μ a m F ↔
      DependsOn (F ∘ Function.curry) {j : Fin d × TorusSite n | InHalf μ a m j.1 j.2} :=
  ⟨fun h _ _ e ↦ h _ _ fun ν x ↦ e (ν, x),
    fun h U V e ↦ h (x := Function.uncurry U) (y := Function.uncurry V) fun j ↦ e j.1 j.2⟩

theorem DependsOnHalf.const (c : ℂ) : DependsOnHalf μ a m (fun _ : TorusField G n ↦ c) :=
  fun _ _ _ ↦ rfl

theorem DependsOnHalf.add (hF : DependsOnHalf μ a m F) (hH : DependsOnHalf μ a m H) :
    DependsOnHalf μ a m fun U ↦ F U + H U := by
  rw [dependsOnHalf_iff_dependsOn] at hF hH ⊢
  exact hF.add hH

theorem DependsOnHalf.sub (hF : DependsOnHalf μ a m F) (hH : DependsOnHalf μ a m H) :
    DependsOnHalf μ a m fun U ↦ F U - H U := by
  rw [dependsOnHalf_iff_dependsOn] at hF hH ⊢
  exact hF.comp₂ hH (· - ·)

theorem DependsOnHalf.mul (hF : DependsOnHalf μ a m F) (hH : DependsOnHalf μ a m H) :
    DependsOnHalf μ a m fun U ↦ F U * H U := by
  rw [dependsOnHalf_iff_dependsOn] at hF hH ⊢
  exact hF.mul hH

theorem DependsOnHalf.sum {ι : Type*} (s : Finset ι) {F : ι → TorusField G n → ℂ}
    (hF : ∀ i ∈ s, DependsOnHalf μ a m (F i)) :
    DependsOnHalf μ a m fun U ↦ ∑ i ∈ s, F i U :=
  dependsOnHalf_iff_dependsOn.mpr <| dependsOn_finsetSum (f := fun i ↦ F i ∘ Function.curry)
    s fun i hi ↦ dependsOnHalf_iff_dependsOn.mp (hF i hi)

theorem DependsOnHalf.prod {ι : Type*} (s : Finset ι) {F : ι → TorusField G n → ℂ}
    (hF : ∀ i ∈ s, DependsOnHalf μ a m (F i)) :
    DependsOnHalf μ a m fun U ↦ ∏ i ∈ s, F i U :=
  dependsOnHalf_iff_dependsOn.mpr <| dependsOn_finsetProd (f := fun i ↦ F i ∘ Function.curry)
    s fun i hi ↦ dependsOnHalf_iff_dependsOn.mp (hF i hi)

end Locality

private theorem integral_haar_nonneg (hn : n μ = 2 * m) {f : TorusField G n → ℂ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ U, ‖f U‖ ≤ C) (hd : DependsOnHalf μ a m f) :
    0 ≤ ∫ U, f U * conj (f (pullback μ a U)) ∂torusHaar G n := by
  classical
  let Z := {j : Fin d × TorusSite n | OnPlane μ a m j.1 j.2}
  let P := {j : Fin d × TorusSite n | InHalf μ a m j.1 j.2} \ Z
  let e := MeasurableEquiv.curry (Fin d) (TorusSite n) G.carrier
  have he : MeasurePreserving e (Measure.pi fun _ ↦ haar G) (torusHaar G n) :=
    measurePreserving_curry fun _ _ ↦ haar G
  have hθ : MeasurePreserving (fun W ↦ e.symm (pullback μ a (e W)))
      (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) :=
    he.symm.comp ((measurePreserving_pullback μ a).comp he)
  have key := integral_mul_conj_comp_eq (haar G) P Z Set.disjoint_sdiff_left hθ
    (fun W j hj ↦ pullback_of_onPlane hn (e W) hj)
    (fun V W h j hj ↦ pullback_congr hn (U := e V) (V := e W)
      (fun ν x hx ↦ h (ν, x) (fun hp ↦ hx hp.1) (fun hz ↦ hx (OnPlane.inHalf hz))) hj.1 hj.2)
    (hf.comp e.measurable) (fun W ↦ hC (e W))
    (fun V W h ↦ hd _ _ fun ν x hx ↦ h (ν, x) (by
      by_cases hz : (ν, x) ∈ Z
      · exact Or.inr hz
      · exact Or.inl ⟨hx, hz⟩))
  rw [← he.integral_comp' (fun U ↦ f U * conj (f (pullback μ a U)))]
  simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at key
  rw [key]
  exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Reflection positivity** of [FV] `eq:measure` through planes of sites
([WL] `lem:lattice-reflection-positivity`, [FV] `lem:sparse`). -/
theorem integral_mul_conj_pullback_nonneg (hn : n μ = 2 * m) (β : ℝ)
    {F : TorusField G n → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C)
    (hd : DependsOnHalf μ a m F) :
    0 ≤ ∫ U, F U * conj (F (pullback μ a U)) ∂torusGibbs G n β := by
  let B (U : TorusField G n) := Real.exp (-β * halfAction μ a m U)
  let f (U) := (B U : ℂ) * F U
  have hc : Continuous B :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_halfAction μ a m))
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hf : Measurable f := (Complex.measurable_ofReal.comp hc.measurable).mul hF
  have hbound (U) : ‖f U‖ ≤ D * C := by
    unfold f
    rw [norm_mul, Complex.norm_real]
    have h := hD U (Set.mem_univ _)
    exact mul_le_mul h (hC U) (norm_nonneg _) ((norm_nonneg _).trans h)
  have hdep : DependsOnHalf μ a m f := fun U V h ↦ by
    simp only [f, B, halfAction_congr hn h, hd _ _ h]
  have hw : Measurable (fun U : TorusField G n ↦ Real.exp (-β * U.action)) :=
    (Real.continuous_exp.comp (continuous_const.mul TorusField.continuous_action)).measurable
  have hz := inv_nonneg.mpr (torusPartitionFn_pos G n β).le
  rw [torusGibbs, integral_smul_measure, ENNReal.toReal_ofReal hz, Complex.real_smul,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine mul_nonneg (Complex.zero_le_real.mpr hz)
    ((integral_haar_nonneg hn hf hbound hdep).trans_eq ?_)
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, action_eq (a := a) hn]
  simp only [f, B, mul_add, Real.exp_add, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

/-- **Reflection Cauchy–Schwarz** for bounded measurable tests of the closed half
([FV] `lem:sparse`). -/
theorem norm_integral_mul_conj_pullback_sq_le (hn : n μ = 2 * m) (β : ℝ)
    {F H : TorusField G n → ℂ} (hF : Measurable F) (hH : Measurable H)
    {C D : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) (hD : ∀ U, ‖H U‖ ≤ D)
    (hd : DependsOnHalf μ a m F) (he : DependsOnHalf μ a m H) :
    ‖∫ U, F U * conj (H (pullback μ a U)) ∂torusGibbs G n β‖ ^ 2 ≤
      ‖∫ U, F U * conj (F (pullback μ a U)) ∂torusGibbs G n β‖ *
      ‖∫ U, H U * conj (H (pullback μ a U)) ∂torusGibbs G n β‖ := by
  apply norm_integral_mul_conj_comp_sq_le (measurePreserving_pullback μ a).measurable
    hF hH hC hD
  intro z
  refine integral_mul_conj_pullback_nonneg hn β (hF.add (measurable_const.mul hH))
    (C := C + ‖z‖ * D) (fun U ↦ ?_) (hd.add ((DependsOnHalf.const z).mul he))
  refine (norm_add_le _ _).trans (add_le_add (hC _) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)

/-- **Mixed chessboard estimate for `torusGibbs`** ([FV] `lem:sparse`). The label `t` specifies
a reference observable. Its copies `X t x` in the closed unit cells may read boundary bonds.
They must transform by conjugation under reflection and read only the closed half whenever
the cell is on its positive side. -/
theorem norm_integral_prod_le_prod_rpow {α : Type*} (hn : ∀ i, Even (n i)) (β : ℝ)
    (X : α → TorusSite n → TorusField G n → ℂ) (hX : ∀ t x, Measurable (X t x))
    (hb : ∀ t x, ∃ C : ℝ, ∀ U, ‖X t x U‖ ≤ C)
    (hd : ∀ t x μ a, level μ a x < n μ / 2 → DependsOnHalf μ a (n μ / 2) (X t x))
    (hr : ∀ t x μ a U, conj (X t (reflect μ (2 * a - 1) x) (pullback μ a U)) = X t x U)
    (f : TorusSite n → α) :
    ‖∫ U, ∏ x, X (f x) x U ∂torusGibbs G n β‖ ≤
      ∏ y, ‖∫ U, ∏ x, X (f y) x U ∂torusGibbs G n β‖ ^ (Fintype.card (TorusSite n) : ℝ)⁻¹ := by
  refine le_prod_rpow hn (fun p ↦ ‖∫ U, ∏ x, X (p x) x U ∂torusGibbs G n β‖)
    (fun _ ↦ norm_nonneg _) ?_ f
  intro p μ a
  have hm : n μ = 2 * (n μ / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (hn μ))).symm
  let r := reflect μ (2 * a - 1)
  let P (x : TorusSite n) := level μ a x < n μ / 2
  let _ : DecidablePred P := fun x ↦ Nat.decLt _ _
  let S := Finset.univ.filter P
  let H (q : TorusSite n → α) (U) := ∏ x ∈ S, X (q x) x U
  have hmeas (q) : Measurable (H q) :=
    Finset.measurable_prod S fun x _ ↦ hX (q x) x
  choose C hC using hb
  have hbound (q) (U) : ‖H q U‖ ≤ ∏ x ∈ S, C (q x) x :=
    (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ hC (q x) x U)
  have hdep (q) : DependsOnHalf μ a (n μ / 2) (H q) :=
    DependsOnHalf.prod S fun x hx ↦ hd (q x) x μ a (Finset.mem_filter.mp hx).2
  have hflip (x) : P (r x) ↔ ¬ P x := by
    have e : r x μ - a = -(x μ - a) - 1 := by
      simp only [r, reflect_apply, Function.update_self]
      ring
    unfold P level
    rw [e, ZMod.val_neg_sub_one]
    have := (x μ - a).val_lt
    omega
  have hmul (q s : TorusSite n → α) (U) :
      H q U * conj (H s (pullback μ a U)) =
        ∏ x, X (if P x then q x else s (r x)) x U := by
    simp only [H, S, Finset.prod_filter, map_prod]
    conv_lhs => rhs; rw [← Equiv.prod_comp r]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hx : P x <;> simp [hflip, hx, show ∀ t, conj (X t (r x) (pullback μ a U)) =
      X t x U from fun t ↦ hr t x μ a U]
  have hs := norm_integral_mul_conj_pullback_sq_le hm β (hmeas p) (hmeas (p ∘ r))
    (hbound _) (hbound _) (hdep _) (hdep _)
  simp_rw [hmul] at hs
  simpa only [Function.comp_apply, r, reflect_reflect, ite_self, fold, ite_true,
    Bool.false_eq_true, ite_false, P, level, apply_ite p] using! hs

end

variable {N d : ℕ} {G : GaugeGroup N} {n : Fin d → ℕ}
  [∀ μ, NeZero (n μ)] [CompactSpace G.carrier]

open Finset in
/-- **Chessboard estimate for events** ([FV] `lem:sparse`). The probability of observing
reflected copies of a cell event on `S` is bounded by the corresponding power of its
probability on the whole lattice. -/
theorem torusGibbsReal_forall_mem_le_rpow (hn : ∀ μ, Even (n μ)) (β : ℝ)
    (E : TorusSite n → TorusField G n → Prop) (hm : ∀ x, MeasurableSet {U | E x U})
    (hd : ∀ x μ a, level μ a x < n μ / 2 → ∀ U V,
      (∀ ν y, InHalf μ a (n μ / 2) ν y → U ν y = V ν y) → (E x U ↔ E x V))
    (hr : ∀ x μ a U, E (reflect μ (2 * a - 1) x) (pullback μ a U) ↔ E x U)
    (S : Finset (TorusSite n)) :
    (torusGibbs G n β).real {U | ∀ x ∈ S, E x U} ≤
      ((torusGibbs G n β).real {U | ∀ x, E x U} ^ (Fintype.card (TorusSite n) : ℝ)⁻¹) ^ #S := by
  classical
  let X (b : Bool) (x : TorusSite n) (U : TorusField G n) :=
    if b = true → E x U then (1 : ℂ) else 0
  have hm' (b : Bool) (x) : MeasurableSet {U | b = true → E x U} := by
    cases b <;> simp [hm]
  have hi (p : TorusSite n → Bool) :
      ‖∫ U, ∏ x, X (p x) x U ∂torusGibbs G n β‖ =
        (torusGibbs G n β).real {U | ∀ x, p x = true → E x U} := by
    have he : (fun U ↦ ∏ x, X (p x) x U) =
        {U | ∀ x, p x = true → E x U}.indicator (fun _ ↦ (1 : ℂ)) := by
      funext U
      simp [X, Fintype.prod_boole, Set.indicator]
    have hs : MeasurableSet {U | ∀ x, p x = true → E x U} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x ↦ hm' _ x
    rw [he, integral_indicator_const _ hs, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg measureReal_nonneg]
  let f (x) := decide (x ∈ S)
  have hc := norm_integral_prod_le_prod_rpow hn β X
    (fun b x ↦ Measurable.ite (hm' b x) measurable_const measurable_const)
    (fun b x ↦ ⟨1, fun U ↦ by unfold X; split <;> simp⟩)
    (fun b x μ a hx U V h ↦ by simp [X, hd x μ a hx U V h])
    (fun b x μ a U ↦ by simp [X, hr]) f
  simp_rw [hi] at hc
  have he (y : TorusSite n) :
      (torusGibbs G n β).real {U | ∀ x, f y = true → E x U} ^
        (Fintype.card (TorusSite n) : ℝ)⁻¹ =
      if y ∈ S then (torusGibbs G n β).real {U | ∀ x, E x U} ^
        (Fintype.card (TorusSite n) : ℝ)⁻¹ else 1 := by
    by_cases hy : y ∈ S <;> simp [f, hy]
  simp_rw [he] at hc
  rw [prod_ite_mem, univ_inter, prod_const] at hc
  simpa [f] using hc

end CoreLean.WilsonLoop.TorusReflection
