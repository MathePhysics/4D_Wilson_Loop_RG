module

public import CoreLean.GroupMeanHolo
public import CoreLean.RelativeAverageLinear
public import CoreLean.WilsonLoop.Core.BondLoops
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The linear part of the relative average on subspaces stable under the adjoint action

Let `W` be a complex subspace of the matrices. If the adjoint action of the links of a
configuration preserves `W`, then the linear part `Q(V)` of the relative average maps the forms
with values in `W` to `W`. The derivatives of the exponential, of the logarithm and of the group
mean are series in the operators `ad_Y` for which `ad_Y W ⊆ W`. Core `prop:relative-average` has
this for `W = 𝔤ᶜ`, where it follows from the values of the average in the group. The present
statement holds also for subspaces which are not Lie algebras, such as the complement of `𝔤ᶜ` for
the trace form.

## Main definitions and statements

* `Submodule.adStabilizer`, `Submodule.adNormalizer`: the invertible matrices `g` with
  `Ad_g W = W`, and the matrices `Z` with `[Z, W] ⊆ W`.
* `IsLieCurve`, `IsGroupCurve`: curves of matrices through the normaliser with velocity in `W`,
  and curves of invertible matrices through the stabiliser with left logarithmic velocity in `W`.
* `IsLieCurve.expU`, `IsGroupCurve.logM`, `IsLieCurve.meanV`: the exponential, the logarithm and the
  exponent of the group mean preserve these curves.
* `RelativeAverage.trans_mem_adStabilizer`, `RelativeAverage.blockAvg_mem_of_adStabilizer`: the
  mean transports of a block stabilise `W`, and the block average maps `W`-valued forms to `W`.
* `RelativeAverage.Qlin_mem_of_adStabilizer`: `Q(V)` maps `W`-valued forms to `W`.

## References

Core `def:group-mean`, `lem:group-mean`, `eq:average`, `eq:relative-average`, `eq:linear-part`,
`prop:relative-average`. Supplement `lem:form-lift`.
-/

@[expose] public section

open NormedSpace BakerCampbellHausdorff Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The stabiliser and the normaliser of a subspace -/

/-- The invertible matrices `g` with `Ad_g W = W`. For `W = 𝔤ᶜ` this is
`GaugeGroup.lieCStabilizer`. -/
def _root_.Submodule.adStabilizer (W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ where
  carrier := {g | ∀ X, Ad g X ∈ W ↔ X ∈ W}
  mul_mem' {g g'} hg hg' X := by
    simp only [Set.mem_ofPred_eq] at hg hg' ⊢
    rw [Ad_mul, hg, hg']
  one_mem' X := by rw [Ad_one]
  inv_mem' {g} hg X := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← hg, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- The matrices `Z` with `[Z, W] ⊆ W`. -/
def _root_.Submodule.adNormalizer (W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := {Z | ∀ X ∈ W, Z * X - X * Z ∈ W}
  zero_mem' X _ := by simp
  add_mem' {Z Z'} hZ hZ' X hX := by
    convert W.add_mem (hZ X hX) (hZ' X hX) using 1
    noncomm_ring
  smul_mem' c Z hZ X hX := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_sub] using W.smul_mem c (hZ X hX)

variable {W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}

theorem _root_.Submodule.Ad_mem_of_mem_adStabilizer {g : GLN} (hg : g ∈ W.adStabilizer) {X : Mat}
    (hX : X ∈ W) : Ad g X ∈ W :=
  (hg X).2 hX

/-- A subgroup whose adjoint action maps `W` into itself lies in the stabiliser of `W`. -/
theorem _root_.Submodule.le_adStabilizer {H : Subgroup GLN}
    (hH : ∀ g ∈ H, ∀ X ∈ W, Ad g X ∈ W) : H ≤ W.adStabilizer := fun g hg X ↦
  ⟨fun hX ↦ by simpa only [← Ad_mul, inv_mul_cancel, Ad_one] using hH _ (H.inv_mem hg) _ hX,
    hH g hg X⟩

/-- `G` stabilises `𝔤ᶜ` (Core `lem:norms`(iii)). -/
theorem GaugeGroup.carrier_le_adStabilizer_lieC {G : GaugeGroup N} (hG : G.LieInput) :
    G.carrier ≤ (G.lieCSubmodule hG).adStabilizer :=
  Submodule.le_adStabilizer fun _ hg _ hX ↦ GaugeGroup.Ad_mem_lieC_of_mem hg hX

private theorem isClosed_real (W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) :
    IsClosed ((W.restrictScalars ℝ : Submodule ℝ Mat) : Set Mat) :=
  Submodule.isClosed_of_finiteDimensional _

private theorem ad_mem_preserving_iff {Z : Mat} :
    ad ℝ Z ∈ preserving (W.restrictScalars ℝ) ↔ Z ∈ W.adNormalizer :=
  Iff.rfl

private theorem exp_ad_eq_Ad (Z X : Mat) : exp (ad ℝ Z) X = Ad (expU Z) X := by
  rw [exp_ad_apply, Ad, expU_inv, expU_val, expU_val]

/-- `Ad_{e^Z} W = W` if `[Z, W] ⊆ W`. -/
theorem expU_mem_adStabilizer {Z : Mat} (hZ : Z ∈ W.adNormalizer) : expU Z ∈ W.adStabilizer := by
  have key {Y : Mat} (hY : Y ∈ W.adNormalizer) (X : Mat) (hX : X ∈ W) : Ad (expU Y) X ∈ W := by
    rw [← exp_ad_eq_Ad]
    exact exp_mem_preserving (isClosed_real W) (ad_mem_preserving_iff.2 hY) X hX
  refine fun X ↦ ⟨fun hX ↦ ?_, key hZ X⟩
  have h := key (W.adNormalizer.neg_mem hZ) _ hX
  rwa [← expU_inv, ← Ad_mul, inv_mul_cancel, Ad_one] at h

/-- Conversely `[Z, W] ⊆ W` if `Ad_{e^Z} W = W` and `Z` is small: `ad_Z` is the logarithm of
`Ad_{e^Z}`. -/
theorem mem_adNormalizer_of_expU {Z : Mat} (h : expU Z ∈ W.adStabilizer) (hZ : ‖Z‖ < 1 / 8) :
    Z ∈ W.adNormalizer := by
  have hexp : exp (ad ℝ Z) ∈ preserving (W.restrictScalars ℝ) := fun X hX ↦ by
    rw [exp_ad_eq_Ad]
    exact (h X).2 hX
  have had : ‖ad ℝ Z‖ < 1 / 4 := (norm_ad_le Z).trans_lt (by linarith)
  rw [← ad_mem_preserving_iff, ← log1p_exp_sub_one ℝ had]
  exact log1p_mem_preserving (isClosed_real W)
    (Subalgebra.sub_mem _ hexp (Subalgebra.one_mem _))
    ((norm_exp_sub_one_lt ℝ had).trans (by norm_num))

/-! ### Curves with velocity in the subspace -/

/-- A curve of matrices whose value at `0` normalises `W` and whose velocity at `0` lies in
`W`. -/
structure IsLieCurve (W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ))
    (Z : ℝ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  normalizes : Z 0 ∈ W.adNormalizer
  exists_deriv : ∃ Z' ∈ W, HasDerivAt Z Z' 0

/-- A curve of invertible matrices whose value at `0` stabilises `W` and whose left logarithmic
velocity `g(0)⁻¹ g'(0)` lies in `W`. -/
structure IsGroupCurve (W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ))
    (g : ℝ → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  stabilizes : g 0 ∈ W.adStabilizer
  exists_deriv : ∃ Y ∈ W, HasDerivAt (fun t ↦ (g t : Matrix (Fin N) (Fin N) ℂ)) (g 0 * Y) 0

namespace IsLieCurve

variable {Z : ℝ → Matrix (Fin N) (Fin N) ℂ}

/-- The line from a normalising matrix in a direction of `W`. -/
theorem line {A X : Mat} (hA : A ∈ W.adNormalizer) (hX : X ∈ W) :
    IsLieCurve W fun t ↦ A + t • X :=
  ⟨by simpa using hA, X, hX, hasDerivAt_add_smul A X 0⟩

theorem const_smul (c : ℂ) (h : IsLieCurve W Z) : IsLieCurve W fun t ↦ c • Z t := by
  obtain ⟨Z', hZ', hd⟩ := h.exists_deriv
  exact ⟨W.adNormalizer.smul_mem c h.normalizes, c • Z', W.smul_mem c hZ', hd.const_smul c⟩

theorem sum {ι : Type*} (s : Finset ι) {Z : ι → ℝ → Mat} (h : ∀ i ∈ s, IsLieCurve W (Z i)) :
    IsLieCurve W fun t ↦ ∑ i ∈ s, Z i t := by
  classical
  choose! Z' hZ' hd using fun i hi ↦ (h i hi).exists_deriv
  exact ⟨W.adNormalizer.sum_mem fun i hi ↦ (h i hi).normalizes, ∑ i ∈ s, Z' i,
    W.sum_mem hZ', HasDerivAt.fun_sum hd⟩

/-- The exponential of a curve: the velocity is the series `(1 - e^{-ad Z}) / ad Z` at `Z'`. -/
theorem expU (h : IsLieCurve W Z) : IsGroupCurve W fun t ↦ expU (Z t) := by
  obtain ⟨Z', hZ', hd⟩ := h.exists_deriv
  refine ⟨expU_mem_adStabilizer h.normalizes, expSubOneDiv ℝ (-ad ℝ (Z 0)) Z', ?_, ?_⟩
  · exact expSubOneDiv_mem_preserving (isClosed_real W)
      (Subalgebra.neg_mem _ (ad_mem_preserving_iff.2 h.normalizes)) Z' hZ'
  · simp only [expU_val]
    exact (BakerCampbellHausdorff.hasFDerivAt_exp (𝕂 := ℝ) (Z 0)).comp_hasDerivAt 0 hd

end IsLieCurve

namespace IsGroupCurve

variable {g g₁ g₂ : ℝ → (Matrix (Fin N) (Fin N) ℂ)ˣ}

theorem const {g₀ : GLN} (h : g₀ ∈ W.adStabilizer) : IsGroupCurve W fun _ ↦ g₀ :=
  ⟨h, 0, W.zero_mem, by simpa using hasDerivAt_const (0 : ℝ) (g₀ : Mat)⟩

theorem mul (h₁ : IsGroupCurve W g₁) (h₂ : IsGroupCurve W g₂) :
    IsGroupCurve W fun t ↦ g₁ t * g₂ t := by
  obtain ⟨Y₁, hY₁, hd₁⟩ := h₁.exists_deriv
  obtain ⟨Y₂, hY₂, hd₂⟩ := h₂.exists_deriv
  refine ⟨mul_mem h₁.stabilizes h₂.stabilizes, Ad (g₂ 0)⁻¹ Y₁ + Y₂,
    W.add_mem (W.Ad_mem_of_mem_adStabilizer (inv_mem h₂.stabilizes) hY₁) hY₂, ?_⟩
  simp only [Units.val_mul]
  convert hd₁.mul hd₂ using 1
  simp only [Ad, inv_inv, mul_add, mul_assoc, Units.mul_inv_cancel_left]

theorem inv (h : IsGroupCurve W g) : IsGroupCurve W fun t ↦ (g t)⁻¹ := by
  obtain ⟨Y, hY, hd⟩ := h.exists_deriv
  refine ⟨inv_mem h.stabilizes, -Ad (g 0) Y,
    W.neg_mem (W.Ad_mem_of_mem_adStabilizer h.stabilizes hY), ?_⟩
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (g 0)).comp_hasDerivAt 0 hd
  simp only [Function.comp_def, Ring.inverse_unit] at hi
  convert hi using 1
  simp [Ad, mul_assoc]

/-- The logarithm of a curve near `1`. -/
theorem logM (h : IsGroupCurve W g) (h₁ : ‖(g 0 : Mat) - 1‖ < 1)
    (h₂ : ‖LogM (g 0 : Mat)‖ < 1 / 8) : IsLieCurve W fun t ↦ LogM (g t : Mat) := by
  obtain ⟨Y, hY, hd⟩ := h.exists_deriv
  have hexp : CoreLean.expU (LogM (g 0 : Mat)) = g 0 := Units.ext (by rw [expU_val, exp_LogM h₁])
  have hn : LogM (g 0 : Mat) ∈ W.adNormalizer :=
    mem_adNormalizer_of_expU (by rw [hexp]; exact h.stabilizes) h₂
  have hL := ((analyticOnNhd_LogM (g 0 : Mat) h₁).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt 0 hd
  refine ⟨hn, _, ?_, hL⟩
  have hE := (BakerCampbellHausdorff.hasFDerivAt_exp (𝕂 := ℝ)
    (LogM (g 0 : Mat))).comp_hasDerivAt 0 hL
  have hev : (fun t ↦ exp (LogM (g t : Mat))) =ᶠ[𝓝 0] fun t ↦ (g t : Mat) := by
    filter_upwards [(hd.continuousAt.sub continuousAt_const).norm.eventually_lt
      continuousAt_const h₁] with t ht using exp_LogM ht
  have he := hE.unique (hd.congr_of_eventuallyEq hev)
  refine deriv_mem_of_dexp (isClosed_real W) hY (ad_mem_preserving_iff.2 hn) h₂ ?_
  rw [exp_LogM h₁] at he ⊢
  exact he

end IsGroupCurve

/-! ### The group mean -/

section Mean

open GroupMean MeanTransports

private theorem norm_psi_lt {X Y : Mat} (hX : ‖X‖ ≤ 1 / 256) (hY : ‖Y‖ ≤ 1 / 256) :
    ‖psi X Y‖ < 1 / 8 := by
  have h := norm_Phi_le (X := X) (Y := Y) (by linarith) (by linarith)
  have e : psi X Y = Phi X Y + X + Y := by unfold Phi; abel
  have h₂ : 256 * ‖X‖ * ‖Y‖ ≤ 1 / 256 := by nlinarith [norm_nonneg X, norm_nonneg Y]
  rw [e]
  linarith [norm_add_le (Phi X Y + X) Y, norm_add_le (Phi X Y) X]

private theorem expU_psi {X Y : Mat} (hX : ‖X‖ ≤ 1 / 256) (hY : ‖Y‖ ≤ 1 / 256) :
    expU (Complex.I • psi X Y) = expU (Complex.I • X) * expU (Complex.I • Y) :=
  Units.ext <| by
    rw [Units.val_mul, expU_val, expU_val, expU_val,
      exp_I_psi (by linarith [Real.log_two_gt_d9])]

/-- The product `Ψ` of Core `eq:product` normalises `W` if its arguments do. -/
theorem psi_mem_adNormalizer {X Y : Mat} (hXW : X ∈ W.adNormalizer) (hYW : Y ∈ W.adNormalizer)
    (hX : ‖X‖ ≤ 1 / 256) (hY : ‖Y‖ ≤ 1 / 256) : psi X Y ∈ W.adNormalizer := by
  have h : Complex.I • psi X Y ∈ W.adNormalizer := by
    refine mem_adNormalizer_of_expU ?_ (by rw [norm_I_smul]; exact norm_psi_lt hX hY)
    rw [expU_psi hX hY]
    exact mul_mem (expU_mem_adStabilizer (W.adNormalizer.smul_mem _ hXW))
      (expU_mem_adStabilizer (W.adNormalizer.smul_mem _ hYW))
  exact (W.adNormalizer.smul_mem_iff Complex.I_ne_zero).1 h

/-- The product `Ψ` of Core `eq:product` along two curves. -/
theorem IsLieCurve.psi {X Y : ℝ → Mat} (hX : IsLieCurve W X) (hY : IsLieCurve W Y)
    (hX₀ : ‖X 0‖ ≤ 1 / 256) (hY₀ : ‖Y 0‖ ≤ 1 / 256) : IsLieCurve W fun t ↦ psi (X t) (Y t) := by
  have hg := (hX.const_smul Complex.I).expU.mul (hY.const_smul Complex.I).expU
  have hlog : LogM ((CoreLean.expU (Complex.I • X 0) * CoreLean.expU (Complex.I • Y 0) : GLN) :
      Mat) = Complex.I • CoreLean.psi (X 0) (Y 0) := by
    rw [psi_eq_Log, smul_smul, mul_inv_cancel₀ Complex.I_ne_zero, one_smul, Units.val_mul,
      expU_val, expU_val]
  have h₁ : ‖((CoreLean.expU (Complex.I • X 0) * CoreLean.expU (Complex.I • Y 0) : GLN) : Mat) - 1‖
      < 1 := by
    rw [← expU_psi hX₀ hY₀, expU_val]
    exact norm_exp_sub_one_lt_one (by
      rw [norm_I_smul]; linarith [norm_psi_lt hX₀ hY₀, Real.log_two_gt_d9])
  have h := (hg.logM h₁ (by rw [hlog, norm_I_smul]; exact norm_psi_lt hX₀ hY₀)).const_smul
    Complex.I⁻¹
  simpa only [psi_eq_Log, Units.val_mul, expU_val] using h

variable {n : ℕ}

/-- The exponent of the group mean normalises `W` if the exponents do (Core `lem:group-mean`). -/
theorem meanV_mem_adNormalizer (hn : 0 < n) {X : Fin n → Mat} (hX : ∀ i, ‖X i‖ ≤ 1 / 512)
    (hXW : ∀ i, X i ∈ W.adNormalizer) : meanV X ∈ W.adNormalizer := by
  obtain ⟨Z, hZW, hZ, hfix⟩ := fixed_exists hn X (1 / 512) hX hM512 (W.adNormalizer : Set Mat)
    (Submodule.isClosed_of_finiteDimensional _) W.adNormalizer.zero_mem fun Z hZW hZ ↦ by
      refine W.adNormalizer.smul_mem _ (W.adNormalizer.sum_mem fun i _ ↦ ?_)
      have e : X i + Phi (X i) (-Z) = psi (X i) (-Z) + Z := by unfold Phi; abel
      rw [e]
      refine W.adNormalizer.add_mem (psi_mem_adNormalizer (hXW i) (W.adNormalizer.neg_mem hZW)
        ((hX i).trans (by norm_num)) ?_) hZW
      rw [norm_neg]
      linarith
  rwa [← meanV_unique hn hX (by linarith) ((sum_psi_eq_zero_iff hn X Z).2 hfix)]

/-- The derivative of `Ψ` maps `W × W` to `W` at normalising arguments, and its second partial
derivative is within `1/2` of the identity. -/
private theorem exists_hasFDerivAt_psi {X Y : Mat} (hXW : X ∈ W.adNormalizer)
    (hYW : Y ∈ W.adNormalizer) (hX : ‖X‖ ≤ 1 / 512) (hY : ‖Y‖ ≤ 1 / 256) :
    ∃ D : Mat × Mat →L[ℝ] Mat, HasFDerivAt (fun p : Mat × Mat ↦ psi p.1 p.2) D (X, Y) ∧
      (∀ x ∈ W, ∀ y ∈ W, D (x, y) ∈ W) ∧
      ‖D.comp (ContinuousLinearMap.inr ℝ Mat Mat) - 1‖ ≤ 1 / 2 := by
  have hD := (analyticOnNhd_psi (N := N) (X, Y)
    (by simp only [Set.mem_ofPred_eq]; linarith [Real.log_two_gt_d9])).differentiableAt.hasFDerivAt
      |>.restrictScalars ℝ
  refine ⟨_, hD, fun x hx y hy ↦ ?_, ?_⟩
  · obtain ⟨D', hD', hd⟩ := ((IsLieCurve.line hXW hx).psi (IsLieCurve.line hYW hy)
      (by simpa using hX.trans (by norm_num)) (by simpa using hY)).exists_deriv
    have hl : HasDerivAt (fun t : ℝ ↦ (X + t • x, Y + t • y)) (x, y) 0 :=
      HasDerivAt.prodMk (hasDerivAt_add_smul X x 0) (hasDerivAt_add_smul Y y 0)
    have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hD hl (by simp)
    rwa [this.unique hd]
  · have hY₂ : HasFDerivAt (fun y ↦ Phi X y) (_ - 1 : Mat →L[ℝ] Mat) Y :=
      ((hD.comp Y (hasFDerivAt_prodMk_right X Y)).sub_const X).sub (hasFDerivAt_id Y)
    refine hY₂.le_of_lipschitzOn (s := Metric.ball 0 (1 / 32)) (C := 1 / 2)
      (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)) ?_
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
    rw [mem_ball_zero_iff] at hy hy'
    rw [dist_eq_norm, dist_eq_norm]
    refine (Phi_lip (hX.trans (by norm_num)) hy'.le hy.le).trans ?_
    push_cast
    nlinarith [norm_nonneg (y - y')]

/-- A solution `v` of `Σ_i D_i(x_i, -v) = 0` lies in `W` if the `x_i` do, the `D_i` map `W × W` to
`W`, and their second partial derivatives are within `1/2` of the identity: the mean of these
derivatives has an inverse which preserves `W`. -/
private theorem mem_of_sum_eq_zero (hn : 0 < n) {D : Fin n → Mat × Mat →L[ℝ] Mat}
    (hDW : ∀ i, ∀ x ∈ W, ∀ y ∈ W, D i (x, y) ∈ W)
    (hD₂ : ∀ i, ‖(D i).comp (ContinuousLinearMap.inr ℝ Mat Mat) - 1‖ ≤ 1 / 2)
    {x : Fin n → Mat} (hx : ∀ i, x i ∈ W) {v : Mat} (h₀ : ∑ i, D i (x i, -v) = 0) : v ∈ W := by
  set B : Mat →L[ℝ] Mat := (n : ℝ)⁻¹ • ∑ i, (D i).comp (ContinuousLinearMap.inr ℝ Mat Mat)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hB : B ∈ preserving (W.restrictScalars ℝ) :=
    Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun i _ y hy ↦ hDW i 0 W.zero_mem y hy) _
  have hB₁ : ‖1 - B‖ < 1 := by
    have e : 1 - B = -((n : ℝ)⁻¹ • ∑ i, ((D i).comp (ContinuousLinearMap.inr ℝ Mat Mat) - 1)) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn', neg_sub]
    have hs := norm_sum_le_of_le Finset.univ fun i _ ↦ hD₂ i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [e, norm_neg, norm_smul, norm_inv, Real.norm_natCast]
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * (1 / 2)) := by gcongr
      _ < 1 := by rw [inv_mul_cancel_left₀ hn']; norm_num
  have hBv : B v ∈ W := by
    have e : B v = (n : ℝ)⁻¹ • ∑ i, D i (x i, 0) := by
      have hs (i) : D i (x i, 0) = D i (x i, -v) + D i (0, v) := by rw [← map_add]; simp
      simp only [hs, Finset.sum_add_distrib, h₀, zero_add]
      simp [B]
    rw [e]
    exact (W.restrictScalars ℝ).smul_mem _
      ((W.restrictScalars ℝ).sum_mem fun i _ ↦ hDW i _ (hx i) 0 W.zero_mem)
  obtain ⟨C, hC, hCB⟩ := exists_leftInverse_mem_preserving (isClosed_real W) hB hB₁
  have hCv : C (B v) = v := congrArg (fun T : Mat →L[ℝ] Mat ↦ T v) hCB
  rw [← hCv]
  exact hC _ hBv

/-- **The exponent of the group mean along curves** (Core `lem:group-mean`): differentiate
`Σ_i Ψ(X_i, -V) = 0`. -/
theorem IsLieCurve.meanV (hn : 0 < n) {X : ℝ → Fin n → Mat} (hX : ∀ i, IsLieCurve W fun t ↦ X t i)
    (hX₀ : ‖X 0‖ < 1 / 512) : IsLieCurve W fun t ↦ meanV (X t) := by
  have hXi (i) : ‖X 0 i‖ ≤ 1 / 512 := (norm_le_pi_norm _ i).trans hX₀.le
  have hVW := meanV_mem_adNormalizer hn hXi fun i ↦ (hX i).normalizes
  choose x hxW hx using fun i ↦ (hX i).exists_deriv
  have hXd : HasDerivAt X x 0 := hasDerivAt_pi.2 hx
  obtain ⟨v, hv⟩ : ∃ v, HasDerivAt (fun t ↦ MeanTransports.meanV (X t)) v 0 :=
    ⟨_, ((meanV_differentiableAt hn hX₀).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hXd⟩
  choose D hD hDW hD₂ using fun i ↦ exists_hasFDerivAt_psi (hX i).normalizes
    (W.adNormalizer.neg_mem hVW) (hXi i) (by rw [norm_neg]; exact (meanV_spec hn hXi).1)
  have hterm (i) : HasDerivAt (fun t ↦ CoreLean.psi (X t i) (-MeanTransports.meanV (X t)))
      (D i (x i, -v)) 0 := by
    have hp : HasDerivAt (fun t ↦ (X t i, -MeanTransports.meanV (X t))) (x i, -v) 0 :=
      HasDerivAt.prodMk (hx i) hv.neg
    exact (hD i).comp_hasDerivAt 0 hp
  refine ⟨hVW, v, mem_of_sum_eq_zero hn hDW hD₂ hxW ?_, hv⟩
  refine (HasDerivAt.fun_sum fun i _ ↦ hterm i).unique
    ((hasDerivAt_const (0 : ℝ) (0 : Mat)).congr_of_eventuallyEq ?_)
  filter_upwards [hXd.continuousAt.norm.eventually_lt continuousAt_const hX₀] with t ht
  exact (meanV_spec hn fun i ↦ (norm_le_pi_norm _ i).trans ht.le).2

end Mean

/-! ### The relative average -/

namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports

variable {n : ℕ} [NeZero n] {V : Config N n} {B : Form1 N n} {y : Site n} {μ : Fin 4} {h : ℕ}

omit [NeZero n] in
/-- The links of `e^{itB}V`. -/
theorem isGroupCurve_moveC (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (ν : Fin 4) (z : Site n) : IsGroupCurve W fun t : ℝ ↦ moveC V (t • B) ν z := by
  have h := ((IsLieCurve.line W.adNormalizer.zero_mem (hB ν z)).const_smul Complex.I).expU.mul
    (.const (hV ν z))
  simpa only [zero_add, moveC, Pi.smul_apply] using h

/-- The transports of `e^{itB}V` along a path. -/
theorem isGroupCurve_hol (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (γ : List (Bond n)) : IsGroupCurve W fun t : ℝ ↦ (moveC V (t • B)).hol γ := by
  induction γ with
  | nil => simpa [Config.hol] using IsGroupCurve.const (W := W) (one_mem _)
  | cons b γ ih =>
    simp only [LatticePaths.hol_cons]
    refine IsGroupCurve.mul ?_ ih
    obtain ⟨z, ν, s⟩ := b
    cases s
    · simpa [Config.val] using (isGroupCurve_moveC hV hB ν _).inv
    · simpa [Config.val] using isGroupCurve_moveC hV hB ν z

/-- The mean transports of `e^{itB}V` (Core `def:group-mean`(ii)). -/
theorem isGroupCurve_trans (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (hg : GoodAt V y h) (x : Pts h) : IsGroupCurve W fun t : ℝ ↦ trans (moveC V (t • B)) y h x := by
  have h₀ : moveC V ((0 : ℝ) • B) = V := by rw [zero_smul, moveC_zero]
  have hexps (i) : IsLieCurve W fun t : ℝ ↦ expsG (moveC V (t • B)) y h x i := by
    refine IsLieCurve.const_smul _ (((isGroupCurve_hol hV hB _).mul
      (isGroupCurve_hol hV hB _).inv).logM ?_ ?_)
    · simp only [h₀]
      exact hg.1 x i
    · have he := hg.expsG_le x i
      rw [expsG, norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul] at he
      simp only [h₀]
      exact he.trans_lt (by norm_num)
  refine (((IsLieCurve.meanV (card_ords_pos _) hexps ?_).const_smul Complex.I).expU).mul
    (isGroupCurve_hol hV hB _)
  simp only [h₀]
  exact (hg.2 x).trans (by norm_num)

/-- The mean transports of a block stabilise every subspace which the links stabilise (Core
`def:group-mean`, `lem:group-mean`). -/
theorem trans_mem_adStabilizer (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hg : GoodAt V y h)
    (x : Pts h) : trans V y h x ∈ W.adStabilizer := by
  simpa only [zero_smul, moveC_zero] using
    (isGroupCurve_trans hV (B := 0) (fun _ _ ↦ W.zero_mem) hg x).stabilizes

omit [NeZero n] in
/-- A block average preserves the subspaces which its transports stabilise (Core
`eq:block-average`). -/
theorem blockAvg_mem_of_adStabilizer (hT : ∀ x, trans V y h x ∈ W.adStabilizer) {l : Form0 N n}
    (hl : ∀ x : Pts h, l (ofs y (offP h x)) ∈ W) : blockAvg V l y h ∈ W :=
  W.smul_mem _ (W.sum_mem fun x _ ↦ W.Ad_mem_of_mem_adStabilizer (hT x) (hl x))

/-- The site factors of `e^{itB}V` (Core `eq:site-factor`). -/
theorem isGroupCurve_siteFactor (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (hg : GoodAt V y h) : IsGroupCurve W fun t : ℝ ↦ siteFactor V (t • B) y h := by
  have htrans (x) := isGroupCurve_trans hV hB hg x
  have hx (x) := trans_mem_adStabilizer hV hg x
  refine ((IsLieCurve.sum _ fun x _ ↦ ((htrans x).mul (.const (inv_mem (hx x)))).logM ?_ ?_)
    |>.const_smul _).expU <;> simp [moveC_zero, LogM_one]

/-- The averages of `e^{itB}V` (Core `eq:average`), where the loops of the bond at `V` lie in the
ball of radius `1/32`. -/
theorem isGroupCurve_avgM (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (hl : LoopsIn (fun U ↦ ‖(U : Mat) - 1‖ ≤ 1 / 32) V y μ h) :
    IsGroupCurve W fun t : ℝ ↦ avgM (moveC V (t • B)) y μ h := by
  have h₀ : moveC V ((0 : ℝ) • B) = V := by rw [zero_smul, moveC_zero]
  have hloop (x Γ Γ') : IsLieCurve W fun t : ℝ ↦ LogM ((moveC V (t • B)).hol
      (lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
        x Γ Γ') : Mat) := by
    have hb := hl x Γ Γ'
    refine (isGroupCurve_hol hV hB _).logM ?_ ?_ <;> simp only [h₀]
    · exact hb.trans_lt (by norm_num)
    · exact (norm_LogM_le (hb.trans (by norm_num))).trans_lt (by linarith)
  exact ((IsLieCurve.sum _ fun x _ ↦ .sum _ fun Γ _ ↦ .sum _ fun Γ' _ ↦
    ((hloop x Γ Γ').const_smul _).const_smul _).const_smul Complex.I).expU.mul
      (isGroupCurve_hol hV hB _)

/-- **The linear part of the relative average preserves the subspaces which are stable under the
adjoint action of the links** (Core `eq:linear-part`, `prop:relative-average`; Supplement
`lem:form-lift`). For `W = 𝔤ᶜ` this is `LocalLevels.Qlin_mem_at`. -/
theorem Qlin_mem_of_adStabilizer (hV : ∀ ν z, V ν z ∈ W.adStabilizer) (hB : ∀ ν z, B ν z ∈ W)
    (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y μ h) h)
    (hl : LoopsIn (fun U ↦ ‖(U : Mat) - 1‖ ≤ 1 / 32) V y μ h) : Qlin V y μ h B ∈ W := by
  have hM := isGroupCurve_avgM hV hB hl
  have hM₀ : avgM V y μ h ∈ W.adStabilizer := by
    simpa only [zero_smul, moveC_zero] using hM.stabilizes
  have hrel : IsGroupCurve W fun t : ℝ ↦ relAvg V (t • B) y μ h :=
    (((isGroupCurve_siteFactor hV hB hg).inv.mul hM).mul
      (isGroupCurve_siteFactor hV hB hg')).mul (.const (inv_mem hM₀))
  obtain ⟨Z', hZ', hd⟩ := ((hrel.logM (by simp [relAvg_zero])
    (by simp [relAvg_zero, LogM_one])).const_smul (1 / Complex.I)).exists_deriv
  have hd' := (relLog_differentiableAt hg hg'
    (hl.loopsGood fun _ hU ↦ hU.trans_lt (by norm_num))).hasFDerivAt.restrictScalars ℝ
      |>.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const B) (by simp)
  have e : fderiv ℂ (fun B ↦ relLog V B y μ h) 0 B = Z' := by
    simpa using hd'.unique hd
  rw [Qlin, _root_.smul_apply, e]
  exact W.smul_mem _ hZ'

end RelativeAverage

end CoreLean
