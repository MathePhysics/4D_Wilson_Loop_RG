module

public import CoreLean.AverageHolo
public import CoreLean.ChartLocal
public import CoreLean.SmallPlaquettes
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
public import CoreLean.WilsonLoop.Lattice.RootedForest

/-!
# The gauge of a forest for a small complex move of a field

Let `T` be a forest of bonds which spans a set `A` of sites and is rooted outside `A`
(`RootedForest A T`), and `U` a gauge field which equals `1` on `T`.  A move `e^{iX} U` with a
`1`-form `X` with values in `𝔤^c` does not equal `1` on `T` any more, and the transformation
`u = F.transform (e^{iX} U)` of the points of `A` puts it back into the gauge of the forest.  The
transformation is a product of the factors `e^{± iX(b)}` along the paths of the forest.  So for
small `X` the transform is again a small move of the same field, `(e^{iX} U)^u = e^{iX'} U`, with a
form `X'` which has its values in `𝔤^c`, vanishes on `T`, is a holomorphic function of `X`, and is
real for real `X`.

Core `prop:box-denominator` ("The extension") uses this for the background `V^r_Λ` of the box:
`prop:free-data`(iii) continues the critical field of the box to complex outer fields as a move of
a fixed field, in a gauge which is fixed on the bonds `𝗀_Λ` and not on the tree `G_r`.

## Main definitions

* `CoreLean.WilsonLoop.RootedForest.gaugedForm`: the form `X'`.

## Main statements

* `CoreLean.WilsonLoop.RootedForest.transform_map`: the transformation of a forest commutes with the
  homomorphisms of the groups of the values.
* `CoreLean.WilsonLoop.RootedForest.transform_mem`, `CoreLean.WilsonLoop.forestGauge_mem`: it has
  its values in every subgroup which contains those of the field on the forest.
* `CoreLean.WilsonLoop.RootedForest.analyticAt_transform`: it is an analytic function of the field.
* `CoreLean.WilsonLoop.RootedForest.exists_list_transform_moveC`: it is a product of at most `D`
  factors `e^{± iX(b)}`, `b ∈ T`, for heights less than `D`.
* `CoreLean.WilsonLoop.RootedForest.moveC_gaugedForm`, `gaugedForm_mem_lieC`, `norm_gaugedForm_le`,
  `gaugedForm_eq_zero`, `gaugedForm_of_notMem`, `gaugedForm_mem_lie`, `analyticAt_gaugedForm`: the
  properties of `X'`, for `‖X‖_∞ ≤ a` with `512 (2D + 1) a ≤ 1`.

## References

* Core, `prop:box-denominator` ("The extension"), `prop:free-data`(iii), `def:box-background`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.RootedForest

open AverageHolo Complex

variable {N n : ℕ} {A : Set (Site n)} {T : Set (Fin 4 × Site n)} (F : RootedForest A T)

/-- **The transformation of a forest commutes with the homomorphisms** `f : K →* K'` of the groups
of the values: `u_{f ∘ V} = f ∘ u_V`. -/
theorem transform_map {K K' : Type*} [Group K] [Group K'] (f : K →* K')
    (V : Fin 4 → Site n → K) :
    F.transform (fun μ x ↦ f (V μ x)) = GaugeTransform.map f (F.transform V) := by
  refine (F.eq_transform _ (GaugeTransform.mem_trivialOff.2 fun x hx ↦ ?_) fun b hb ↦ ?_).symm
  · rw [GaugeTransform.map_apply, F.transform_apply_of_notMem V hx, map_one]
  · rw [← GaugeTransform.comp_smul]
    exact (congrArg f (F.smul_transform_apply_eq_one V hb)).trans (map_one f)

/-- **The transformation of a forest has its values in every subgroup which contains the values of
the field on the bonds of the forest**: it is a product of these values and their inverses. -/
theorem transform_mem {K : Type*} [Group K] {S : Subgroup K}
    {V : Fin 4 → Site n → K} (hV : ∀ b ∈ T, V b.1 b.2 ∈ S) (x : Site n) :
    F.transform V x ∈ S := by
  induction x using F.induction with
  | notMem x hx => exact F.transform_apply_of_notMem V hx ▸ one_mem S
  | parent x hx ih =>
    have hb := hV _ (F.parentEdge_mem x hx)
    rw [F.transform_apply_of_mem _ hx]
    unfold EdgeForest.step
    split_ifs <;> simp only [Equiv.mulRight_symm_apply, Equiv.coe_mulRight]
    exacts [mul_mem ih hb, mul_mem ih (inv_mem hb)]

/-- The values of `forestGauge` lie in every subgroup which contains those of the field on `T`. -/
theorem _root_.CoreLean.WilsonLoop.forestGauge_mem {K : Type*} [Group K] {S : Subgroup K}
    {V : Fin 4 → Site n → K} (hV : ∀ b ∈ T, V b.1 b.2 ∈ S) (x : Site n) :
    forestGauge A T V x ∈ S := by
  unfold forestGauge
  split_ifs with h
  · exact h.some.transform_mem hV x
  · exact one_mem S

/-- **The transformation of a forest is an analytic function of the field** (on the bonds of the
forest): it is a product along the paths of the forest of the values and their inverses. -/
theorem analyticAt_transform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → Config N n} {z : E} (hV : ∀ b ∈ T, AnalyticAt ℂ
      (fun p ↦ ((V p b.1 b.2 : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) z) (x : Site n) :
    AnalyticAt ℂ (fun p ↦ ((F.transform (V p) x : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) z := by
  induction x using F.induction with
  | notMem x hx =>
    simp_rw [F.transform_apply_of_notMem _ hx]
    exact analyticAt_const
  | parent x hx ih =>
    have hb := hV _ (F.parentEdge_mem x hx)
    simp_rw [F.transform_apply_of_mem _ hx]
    unfold EdgeForest.step
    split_ifs <;> simp only [Equiv.mulRight_symm_apply, Equiv.coe_mulRight, Units.val_mul]
    exacts [ih.mul hb, ih.mul hb.val_units_inv]

variable {U : Config N n} {X : Form1 N n}

/-- **The transformation which returns a moved field into the gauge of the forest is a product of
exponentials along the path to the root**: for a field `U` which equals `1` on `T`, and heights
less than `D`, it is at every site a product of at most `D` factors `e^{± iX(b)}`, `b ∈ T`. -/
theorem exists_list_transform_moveC (hU : ∀ b ∈ T, U b.1 b.2 = 1) (x : Site n) :
    ∀ D : ℕ, (x ∈ A → F.height x < D) → ∃ l : List (Matrix (Fin N) (Fin N) ℂ), l.length ≤ D ∧
      (∀ Y ∈ l, ∃ b ∈ T, Y = X b.1 b.2 ∨ Y = -X b.1 b.2) ∧
      F.transform (moveC U X) x = (l.map fun Y ↦ expU (I • Y)).prod := by
  induction x using F.induction with
  | notMem x hx => exact fun D _ ↦ ⟨[], by simp, by simp, F.transform_apply_of_notMem _ hx⟩
  | parent x hx ih =>
    intro D hD
    obtain ⟨l, hl, hlT, hle⟩ := ih (D - 1) fun hp ↦ by
      have := F.height_lt x hx hp
      have := hD hx
      omega
    have hb := F.parentEdge_mem x hx
    have hlen : l.length + 1 ≤ D := by
      have := hD hx
      omega
    have hmove : moveC U X (F.parentEdge x).1 (F.parentEdge x).2 =
        expU (I • X (F.parentEdge x).1 (F.parentEdge x).2) := by
      rw [moveC, hU _ hb, mul_one]
    rw [F.transform_apply_of_mem _ hx, hle]
    unfold EdgeForest.step
    split_ifs
    · refine ⟨l ++ [X (F.parentEdge x).1 (F.parentEdge x).2], by simpa using hlen,
        fun Y hY ↦ ?_, by simp [hmove]⟩
      rcases List.mem_append.1 hY with hY | hY
      exacts [hlT Y hY, ⟨_, hb, .inl (List.mem_singleton.1 hY)⟩]
    · refine ⟨l ++ [-X (F.parentEdge x).1 (F.parentEdge x).2], by simpa using hlen,
        fun Y hY ↦ ?_, by simp [hmove, expU_inv]⟩
      rcases List.mem_append.1 hY with hY | hY
      exacts [hlT Y hY, ⟨_, hb, .inr (List.mem_singleton.1 hY)⟩]

variable (U X) in
/-- **The form of a moved field in the gauge of the forest**: `X' = i⁻¹ log((e^{iX} U)^u U⁻¹)` at
every bond, `u` the transformation which puts `e^{iX} U` into the gauge of the forest. -/
def gaugedForm : Form1 N n := fun μ x ↦
  -I • LogM (((F.transform (moveC U X) • moveC U X) μ x * (U μ x)⁻¹ : GL (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ)

section Small

variable {G : GaugeGroup N} (hG : G.LieInput) (hUG : ∀ μ x, U μ x ∈ G.carrier)
  (hU : ∀ b ∈ T, U b.1 b.2 = 1) {a : ℝ} {D : ℕ} (hD : ∀ x ∈ A, F.height x < D)
  (hXC : ∀ μ x, X μ x ∈ G.lieC) (hX : ∀ μ x, ‖X μ x‖ ≤ a) (ha : 512 * (2 * D + 1) * a ≤ 1)

include hG hUG hU hD hXC hX ha

/-- The product of exponentials at a bond, as one exponential. -/
private theorem exists_expU_eq (μ : Fin 4) (x : Site n) :
    ∃ Z ∈ G.lieC, expU (I • Z) =
      (F.transform (moveC U X) • moveC U X) μ x * (U μ x)⁻¹ ∧ ‖Z‖ ≤ 2 * (2 * D + 1) * a := by
  have ha₀ : 0 ≤ a := (norm_nonneg _).trans (hX μ x)
  obtain ⟨l, hl, hlT, hle⟩ := F.exists_list_transform_moveC (X := X) hU x D (hD x)
  obtain ⟨l', hl', hlT', hle'⟩ :=
    F.exists_list_transform_moveC (X := X) hU (x + unit n μ) D (hD _)
  have hmem : ∀ Y, (∃ b ∈ T, Y = X b.1 b.2 ∨ Y = -X b.1 b.2) → Y ∈ G.lieC ∧ ‖Y‖ ≤ a := by
    rintro Y ⟨b, -, rfl | rfl⟩
    · exact ⟨hXC _ _, hX _ _⟩
    · exact ⟨(G.lieCSubmodule hG).neg_mem (hXC _ _), (norm_neg _).trans_le (hX _ _)⟩
  set m := l ++ X μ x :: (l'.map fun Y ↦ Ad (U μ x) (-Y)).reverse
  have hm : ∀ Y ∈ m, Y ∈ G.lieC ∧ ‖Y‖ ≤ a := by
    intro Y hY
    simp only [m, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map] at hY
    rcases hY with hY | rfl | ⟨Y, hY, rfl⟩
    · exact hmem Y (hlT Y hY)
    · exact ⟨hXC _ _, hX _ _⟩
    · obtain ⟨h₁, h₂⟩ := hmem Y (hlT' Y hY)
      exact ⟨GaugeGroup.Ad_mem_lieC_of_mem (hUG μ x) ((G.lieCSubmodule hG).neg_mem h₁),
        by rwa [SmallPlaquettes.norm_Ad_unitary G (hUG μ x), norm_neg]⟩
  have hlen : (m.length : ℝ) ≤ 2 * D + 1 := by
    have : m.length ≤ 2 * D + 1 := by
      simp only [m, List.length_append, List.length_cons, List.length_reverse, List.length_map]
      omega
    exact_mod_cast this
  obtain ⟨Z, hZ, hZe, hZn⟩ := exists_exp_prod_lieC hG m ha₀ (fun Y hY ↦ (hm Y hY).2)
    (fun Y hY ↦ (hm Y hY).1) (le_trans (by gcongr) ha)
  refine ⟨Z, hZ, ?_, hZn.trans (by gcongr)⟩
  have hinv : ((l'.map fun Y ↦ Ad (U μ x) (-Y)).reverse.map fun Y ↦ expU (I • Y)).prod =
      U μ x * (F.transform (moveC U X) (x + unit n μ))⁻¹ * (U μ x)⁻¹ := by
    rw [hle', List.prod_inv_reverse, ← MulAut.conj_apply, map_list_prod]
    simp only [List.map_reverse, List.map_map]
    congr 3
    funext Y
    simp only [Function.comp_apply, MulAut.conj_apply, expU_inv, expU_conj, ← smul_neg, Ad_smul]
  rw [hZe, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hinv, ← hle,
    GaugeTransform.smul_apply, moveC]
  group

/-- `512 (2D + 1) a ≤ 1` puts the exponents into the domain of the logarithm. -/
private theorem gaugedForm_spec (μ : Fin 4) (x : Site n) :
    F.gaugedForm U X μ x ∈ G.lieC ∧ expU (I • F.gaugedForm U X μ x) =
      (F.transform (moveC U X) • moveC U X) μ x * (U μ x)⁻¹ ∧
      ‖F.gaugedForm U X μ x‖ ≤ 2 * (2 * D + 1) * a := by
  obtain ⟨Z, hZ, hZe, hZn⟩ := F.exists_expU_eq hG hUG hU hD hXC hX ha μ x
  have hZ2 : ‖I • Z‖ < Real.log 2 := by
    rw [norm_smul, norm_I, one_mul]
    linarith [Real.log_two_gt_d9]
  have h : F.gaugedForm U X μ x = Z := by
    rw [gaugedForm, ← hZe, expU_val, LogM_exp hZ2, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [h]
  exact ⟨hZ, hZe, hZn⟩

/-- **The transform of the moved field is a move of the same field** by the gauged form:
`(e^{iX} U)^u = e^{iX'} U`. -/
theorem moveC_gaugedForm :
    moveC U (F.gaugedForm U X) = F.transform (moveC U X) • moveC U X := by
  funext μ x
  rw [moveC, (F.gaugedForm_spec hG hUG hU hD hXC hX ha μ x).2.1, inv_mul_cancel_right]

/-- The gauged form has its values in `𝔤^c`. -/
theorem gaugedForm_mem_lieC (μ : Fin 4) (x : Site n) : F.gaugedForm U X μ x ∈ G.lieC :=
  (F.gaugedForm_spec hG hUG hU hD hXC hX ha μ x).1

/-- The gauged form is at most `2 (2D + 1) a`. -/
theorem norm_gaugedForm_le (μ : Fin 4) (x : Site n) :
    ‖F.gaugedForm U X μ x‖ ≤ 2 * (2 * D + 1) * a :=
  (F.gaugedForm_spec hG hUG hU hD hXC hX ha μ x).2.2

/-- **The gauged form is real for a real form**: if `X` has its values in `𝔤`, so has `X'`. -/
theorem gaugedForm_mem_lie (hXr : ∀ μ x, X μ x ∈ G.lie) (μ : Fin 4) (x : Site n) :
    F.gaugedForm U X μ x ∈ G.lie := by
  have hmove : moveC U X = fun μ x ↦ G.carrier.subtype
      ⟨moveC U X μ x, mul_mem (GaugeGroup.expU_I_smul_mem (hXr μ x)) (hUG μ x)⟩ := rfl
  have ht : ∀ y, F.transform (moveC U X) y ∈ G.carrier := fun y ↦ by
    rw [hmove, F.transform_map]
    exact Subtype.property _
  obtain ⟨h₁, h₂, h₃⟩ := F.gaugedForm_spec hG hUG hU hD hXC hX ha μ x
  have hmem : (F.transform (moveC U X) • moveC U X) μ x * (U μ x)⁻¹ ∈ G.carrier := by
    rw [GaugeTransform.smul_apply]
    exact mul_mem (mul_mem (mul_mem (ht _) (mul_mem (GaugeGroup.expU_I_smul_mem (hXr μ x))
      (hUG μ x))) (inv_mem (ht _))) (inv_mem (hUG μ x))
  have hn : ‖I • F.gaugedForm U X μ x‖ ≤ 1 / 256 := by
    rw [norm_smul, norm_I, one_mul]
    linarith
  have hlog : ∀ W : GL (Fin N) ℂ, expU (I • F.gaugedForm U X μ x) = W →
      ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧
        LogM (W : Matrix (Fin N) (Fin N) ℂ) = I • F.gaugedForm U X μ x := by
    rintro W rfl
    have := hn.trans_lt (show (1 / 256 : ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9])
    exact ⟨norm_exp_sub_one_lt_one this, LogM_exp this⟩
  obtain ⟨hW, hL⟩ := hlog _ h₂
  refine GaugeGroup.mem_lie_iff.2 ⟨h₁, ?_⟩
  simpa only [gaugedForm, neg_smul] using
    conjTranspose_neg_I_smul_LogM (G.unitary _ hmem) hW (by rw [hL]; linarith)

/-- **The gauged form is a holomorphic function of the form.** -/
theorem analyticAt_gaugedForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : E → Form1 N n} {z : E} (hY : ∀ μ x, AnalyticAt ℂ (fun p ↦ Y p μ x) z) (hYz : Y z = X)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun p ↦ F.gaugedForm U (Y p) μ x) z := by
  subst hYz
  obtain ⟨-, h₂, h₃⟩ := F.gaugedForm_spec hG hUG hU hD hXC hX ha μ x
  have hmove : ∀ μ x, AnalyticAt ℂ (fun p ↦ ((moveC U (Y p) μ x : GL (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ)) z := fun μ x ↦ by
    simp only [moveC, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) (I • Y z μ x)).comp
      (f := fun p ↦ I • Y p μ x) (analyticAt_const.fun_smul (hY μ x))).mul
      analyticAt_const
  have htr := F.analyticAt_transform (V := fun p ↦ moveC U (Y p)) fun b _ ↦ hmove b.1 b.2
  refine analyticAt_const.fun_smul (AnalyticAt.comp (g := LogM) (f := fun p ↦
    (((F.transform (moveC U (Y p)) • moveC U (Y p)) μ x * (U μ x)⁻¹ : GL (Fin N) ℂ) :
      Matrix (Fin N) (Fin N) ℂ)) (analyticOnNhd_LogM _ ?_) ?_)
  · rw [Set.mem_ofPred_eq, ← h₂, expU_val]
    refine norm_exp_sub_one_lt_one ?_
    rw [norm_smul, norm_I, one_mul]
    linarith [Real.log_two_gt_d9]
  · simp only [GaugeTransform.smul_apply, Units.val_mul]
    exact (((htr x).mul (hmove μ x)).mul (htr _).val_units_inv).mul analyticAt_const

end Small

/-- The gauged form vanishes on the bonds of the forest. -/
theorem gaugedForm_eq_zero (hU : ∀ b ∈ T, U b.1 b.2 = 1) {b : Fin 4 × Site n} (hb : b ∈ T) :
    F.gaugedForm U X b.1 b.2 = 0 := by
  rw [gaugedForm, F.smul_transform_apply_eq_one _ hb, hU b hb]
  simp [LogM]

/-- At a bond with no end in `A` the gauged form is the form, if this is small. -/
theorem gaugedForm_of_notMem {μ : Fin 4} {x : Site n} (hx : x ∉ A) (hx' : x + unit n μ ∉ A)
    (h : ‖X μ x‖ < Real.log 2) : F.gaugedForm U X μ x = X μ x := by
  rw [gaugedForm, GaugeTransform.smul_apply_of_mem_trivialOff
    (F.transform_mem_trivialOff _) _ hx hx', moveC, mul_inv_cancel_right, expU_val,
    LogM_exp (by rwa [norm_smul, norm_I, one_mul]), smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end CoreLean.WilsonLoop.RootedForest
