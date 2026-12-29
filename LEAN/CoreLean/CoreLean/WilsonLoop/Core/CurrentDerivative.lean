module

public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.HessianPlaquetteDeriv
public import CoreLean.WilsonLoop.GaugeGroup.LieCProjForm
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The derivative of the current at the trivial configuration is the Hessian

The current `J(U) = D^*_U F(U)` (Core `def:current`, `eq:current`) is a rational function of the
values of the configuration on the bonds (`CoreLean.analyticAt_current`).  At `U = 1` the
curvature vanishes (`curv_one`), so only the derivative of `F` survives in the derivative of `J`:
`∂J(1)[Y] = D^*_1 ∂F(1)[Y]`, with `∂F(1)[Y] = π D_1 ((ia)⁻¹ Y)` read off the holonomies of the
plaquettes (`hasDerivAt_plaqHol_of_eq_one`, `hasDerivAt_imW_of_eq_one`).  Since `D^*_1` commutes
with `π` (`Ds2_one_piProj`), `∂J(1) = π D^*_1 D_1 (ia)⁻¹` (`currentDerivOne`).  In the exponential
chart `U = e^{iaA}` the direction is `Y = iaA`, and `∂J(1)[iaA] = π 𝐇(1) A` with `𝐇(1) = D^*D` the
Hessian at `1` (`currentDerivOne_I_mul_smul`): `∂J(1)[iaA] = 𝐇(1) A` for `A` with values in
`𝔤^c`, and the projections onto `𝔤` agree for every `A`
(`projForm1L2_currentDerivOne_I_mul_smul`), `π` being the orthogonal projection onto
`𝔤^c ⊇ 𝔤`.  This is the identity `∂J(1)[A₁] = 𝐇(1) A₁` of Supplement `S-prop:current-terms`(c),
for every direction of the values, not only along the forms with values in `𝔤^c`; the derivative
along those in the exponential chart is a corollary (`hasFDerivAt_current_expMul_oneC`).

The derivative is stated along real curves of configurations through `1`
(`hasDerivAt_current_of_eq_one`), as the complex derivative of the current in the values of the
configuration (`hasFDerivAt_current_ofForm_one`), and along every real family of configurations
through `1` whose values are differentiable (`Config.hasFDerivAt_current_of_eq_one`).

## Main definitions

* `currentDerivOne a hG`: the derivative `∂J(1)` of the current at `1` in the values of the
  configuration, `π D^*_1 D_1 (ia)⁻¹`.

## Main statements

* `hasDerivAt_curv_of_eq_one`, `hasDerivAt_current_of_eq_one`: along a real curve of
  configurations through `1` with the velocity `Y` of the values, the curvature and the current
  have the derivatives `π D_1 ((ia)⁻¹ Y)` and `∂J(1)[Y]`.
* `hasFDerivAt_current_ofForm_one`: the current, as a function of the values, has the complex
  derivative `∂J(1)` at `1`.
* `Config.hasFDerivAt_current_of_eq_one`: along a real family of configurations through `1`, the
  current has the derivative `∂J(1)` of the derivative of the values.
* `currentDerivOne_I_mul_smul`, `currentDerivOne_I_mul_smul_of_mem`,
  `projForm1L2_currentDerivOne_I_mul_smul`: `∂J(1)[iaA] = π 𝐇(1) A`, which is `𝐇(1) A` for `A`
  with values in `𝔤^c`, and whose projection onto `𝔤` is that of `𝐇(1) A` for every `A`.
* `hasFDerivAt_current_expMul_oneC`: the derivative of `v ↦ J(e^{ia ι(v)})` at `0` is `D^*D ∘ ι`
  for `ι` with values in `𝔤^c`.

## References

* Core `def:current`, `eq:current`, `def:hessian`, `lem:current-expansion`(i).
* Supplement `S-prop:current-terms`(c) ("`j₁ = 𝐇(1)A₁`, since `∂J(1)[A₁] = 𝐇(1)A₁`").
-/

@[expose] public section

open Filter Complex
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RelativeAverage

variable {N n : ℕ} [NeZero n] (a : ℂ) {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The derivative of the current at `1` -/

/-- **The derivative `∂J(1)` of the current at `1`** in the values of the configuration (Core
`eq:current`, `def:current`): `Y ↦ π D^*_1 D_1 ((ia)⁻¹ Y)`.  At `1` the curvature vanishes, and its
derivative in the direction `Y` of the values is `π D_1 ((ia)⁻¹ Y)` (`hasDerivAt_curv_of_eq_one`);
the derivative of the current is `D^*_1` of that (`hasDerivAt_current_of_eq_one`), and `D^*_1`
commutes with `π` (`Ds2_one_piProj`). -/
def currentDerivOne : Form1 N n →L[ℂ] Form1 N n :=
  (piForm1L hG).comp ((dStarD a 1).comp ((I * a)⁻¹ • ContinuousLinearMap.id ℂ (Form1 N n)))

@[simp]
theorem currentDerivOne_apply (Y : Form1 N n) :
    currentDerivOne a hG Y = piForm1L hG (dStarD a 1 ((I * a)⁻¹ • Y)) :=
  rfl

/-- `∂J(1)[Y] = D^*_1 π D_1 ((ia)⁻¹ Y)`: the derivative of the current at `1` is `D^*_1` of that of
the curvature (`Ds2_one_piProj`). -/
theorem currentDerivOne_eq_Ds2 (Y : Form1 N n) :
    currentDerivOne a hG Y = Ds2 a 1 (fun μ ν x ↦ piProj hG (D1 a 1 ((I * a)⁻¹ • Y) μ ν x)) :=
  (Ds2_one_piProj hG a _).symm

/-- **`∂J(1)[iaA] = π 𝐇(1) A`** (Supplement `S-prop:current-terms`(c): "`∂J(1)[A₁] = 𝐇(1)A₁`";
Core `def:hessian`, where `𝐇(1) = D^*D`, `RetainedUnit.hessLin_oneC`): the derivative of the
current at `1` in the direction `iaA` of the values, the velocity of `e^{iasA}` at `s = 0`, is the
projection onto `𝔤^c` of the Hessian at `1` applied to `A`. -/
theorem currentDerivOne_I_mul_smul [NeZero N] (ha : a ≠ 0) (A : Form1 N n) :
    currentDerivOne a hG ((I * a) • A) = piForm1L hG (hessLin a hG ha 1 A) := by
  rw [currentDerivOne_apply, smul_smul, inv_mul_cancel₀ (mul_ne_zero I_ne_zero ha), one_smul]
  have h1 : (1 : Config N n) = oneC := rfl
  rw [h1, RetainedUnit.hessLin_oneC hG ha]
  rfl

/-- **`∂J(1)[iaA] = 𝐇(1) A` for `A` with values in `𝔤^c`** (Supplement `S-prop:current-terms`(c);
`currentDerivOne_I_mul_smul`): `𝐇(1) A` then has its values in `𝔤^c`, where `π` is the identity. -/
theorem currentDerivOne_I_mul_smul_of_mem [NeZero N] (ha : a ≠ 0) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lieC) : currentDerivOne a hG ((I * a) • A) = hessLin a hG ha 1 A := by
  rw [currentDerivOne_I_mul_smul a hG ha]
  funext μ x
  exact piProj_self hG (hessOp_mem a hG (fun _ _ ↦ G.complexified.one_mem) hA μ x)

/-- **The projections onto `𝔤` of `∂J(1)[iaA]` and of `𝐇(1) A` agree** for every `A`
(Supplement `S-prop:current-terms`(c), read on the real currents; `currentDerivOne_I_mul_smul`,
`LieSpace.projForm1L2_piForm1L`). -/
theorem projForm1L2_currentDerivOne_I_mul_smul [NeZero N] (ha : a ≠ 0) (A : Form1 N n) :
    LieSpace.projForm1L2 hG n (currentDerivOne a hG ((I * a) • A)) =
      LieSpace.projForm1L2 hG n (hessLin a hG ha 1 A) := by
  rw [currentDerivOne_I_mul_smul a hG ha, LieSpace.projForm1L2_piForm1L]

/-! ### The derivative along curves and families through `1` -/

section Curve

variable {c : ℝ → Config N n} {t₀ : ℝ} {Y : Form1 N n}

/-- **The derivative of the curvature at `1`**: along a real curve of configurations through `1`
with the velocity `Y` of the values, `F(U)_{μν}(x) = a⁻² π Im U(∂p_{μν}(x))` has the derivative
`π (D_1 ((ia)⁻¹ Y))_{μν}(x)`: the holonomy of the plaquette has the derivative
`a (D_1 Y)_{μν}(x)` (`hasDerivAt_plaqHol_of_eq_one`, `D1_eq_inv_smul_plaqD1`), and `Im W` the
derivative `-i` times that of `W` at `W = 1` (`hasDerivAt_imW_of_eq_one`). -/
theorem hasDerivAt_curv_of_eq_one (hc : ∀ μ x, HasDerivAt (fun t ↦ (c t μ x : Mat)) (Y μ x) t₀)
    (h1 : c t₀ = 1) (μ ν : Fin 4) (x : Site n) :
    HasDerivAt (fun t ↦ curv a hG (c t) μ ν x) (piProj hG (D1 a 1 ((I * a)⁻¹ • Y) μ ν x)) t₀ := by
  have hH := hasDerivAt_plaqHol_of_eq_one (u := fun t ↦ plaqRestrict (c t) μ ν x)
    (A := plaqRestrict Y μ ν x) (by rw [h1]; rfl) fun j ↦ hc _ _
  have hW := hasDerivAt_imW_of_eq_one (by rw [h1]; exact plaqHol_one) hH
  have h := ((((piL hG).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hW)).const_smul
    ((a ^ 2)⁻¹ : ℂ)
  convert h using 1
  · funext t
    simp only [curv, plaq_eq_plaqHol]
    rfl
  rw [D1_smul_form, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, D1_eq_inv_smul_plaqD1, smul_smul]
  change piProj hG _ = (a ^ 2)⁻¹ • piProj hG (-(I • plaqD1 1 (plaqRestrict Y μ ν x)))
  rw [← proj_smul, ← neg_smul, smul_smul]
  congr 2
  field_simp
  rw [I_sq]
  ring

/-- **The derivative of the current at `1` along a curve** (Core `eq:current`): along a real curve
of configurations through `1` with the velocity `Y` of the values, the current has the derivative
`∂J(1)[Y] = D^*_1 ∂F(1)[Y]` (`currentDerivOne`): `J(U) = D^*_U F(U)` and `F(1) = 0`
(`curv_one`), so that only the derivative of `F` (`hasDerivAt_curv_of_eq_one`) survives. -/
theorem hasDerivAt_current_of_eq_one
    (hc : ∀ μ x, HasDerivAt (fun t ↦ (c t μ x : Mat)) (Y μ x) t₀) (h1 : c t₀ = 1) :
    HasDerivAt (fun t ↦ current a hG (c t)) (currentDerivOne a hG Y) t₀ := by
  have hinv : ∀ μ x, HasDerivAt (fun t ↦ (((c t μ x)⁻¹ : GLN) : Mat)) (-Y μ x) t₀ := fun μ x ↦ by
    simpa [h1] using (hc μ x).val_units_inv
  have hF := hasDerivAt_curv_of_eq_one a hG hc h1
  refine hasDerivAt_pi.2 fun μ ↦ hasDerivAt_pi.2 fun x ↦ ?_
  simp only [current, Ds2, currentDerivOne_eq_Ds2]
  refine HasDerivAt.fun_sum fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, Config.val, Bool.false_eq_true, ↓reduceIte, Ad, inv_inv]
    convert ((((hinv ν (x - unit n ν)).fun_mul (hF ν μ (x - unit n ν))).fun_mul
      (hc ν (x - unit n ν))).sub (hF ν μ x)).const_smul a⁻¹ using 1
    simp [h1, curv_one]
  · exact hasDerivAt_const _ _

end Curve

/-- **The complex derivative of the current at `1` in the values of the configuration** (Core
`eq:current`): the current of `Config.ofForm X`, the configuration with the values `X` where they
are invertible, has the complex derivative `∂J(1)` at `X = 1` (`currentDerivOne`).  It is
holomorphic there (`CoreLean.analyticAt_current`), and its derivative in the direction `Y` is that
of the current along the real curve `t ↦ 1 + tY` (`hasDerivAt_current_of_eq_one`). -/
theorem hasFDerivAt_current_ofForm_one :
    HasFDerivAt (fun X : Form1 N n ↦ current a hG (Config.ofForm X)) (currentDerivOne a hG) 1 := by
  have hd : DifferentiableAt ℂ (fun X : Form1 N n ↦ current a hG (Config.ofForm X)) 1 :=
    (CoreLean.analyticAt_current a hG
      (Config.analyticAt_ofForm_apply fun _ _ ↦ isUnit_one)).differentiableAt
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun Y ↦ ?_)
  have hline : HasDerivAt (fun t : ℝ ↦ (1 : Form1 N n) + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add (1 : Form1 N n)
  have h₁ := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  -- the values of `ofForm (1 + tY)` are `1 + tY` near `t = 0`
  have hc : ∀ μ x, HasDerivAt (fun t : ℝ ↦ (Config.ofForm (1 + t • Y) μ x : Mat)) (Y μ x) 0 := by
    intro μ x
    have hl : HasDerivAt (fun t : ℝ ↦ (1 : Mat) + t • Y μ x) (Y μ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Y μ x)).const_add (1 : Mat)
    refine hl.congr_of_eventuallyEq ?_
    have ht : Filter.Tendsto (fun t : ℝ ↦ (1 : Mat) + t • Y μ x) (𝓝 0) (𝓝 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 : Mat) + t • Y μ x).tendsto' 0 1 (by simp)
    filter_upwards [ht.eventually (Units.isOpen.mem_nhds isUnit_one)] with t ht
    simpa using Units.val_unitOrOne_of_isUnit ht
  have h₂ := hasDerivAt_current_of_eq_one a hG hc
    (by simpa using Config.ofForm_toForm (1 : Config N n))
  exact h₁.unique h₂

/-- **The derivative of the current along a real family of configurations through `1`** (Core
`eq:current`; Supplement `S-prop:current-terms`(c)): if the values of a family `U` of
configurations over a real normed space have the derivative `T` at `p₀`, where `U(p₀) = 1`, then the
current has the derivative `∂J(1) ∘ T` there (`hasFDerivAt_current_ofForm_one`, the family being
`Config.ofForm` of its values, `Config.ofForm_toForm`). -/
theorem _root_.CoreLean.Config.hasFDerivAt_current_of_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E} {T : E →L[ℝ] Form1 N n}
    (hU : HasFDerivAt (fun p ↦ Config.toForm (U p)) T p₀) (h1 : U p₀ = 1) :
    HasFDerivAt (fun p ↦ current a hG (U p))
      (((currentDerivOne a hG).restrictScalars ℝ).comp T) p₀ := by
  have h0 : Config.toForm (U p₀) = 1 := by rw [h1, Config.toForm_one]
  have hJ : HasFDerivAt (fun X ↦ current a hG (Config.ofForm X)) (currentDerivOne a hG)
      (Config.toForm (U p₀)) := h0 ▸ hasFDerivAt_current_ofForm_one a hG
  simpa only [Function.comp_def, Config.ofForm_toForm] using (hJ.restrictScalars ℝ).comp p₀ hU

/-! ### Along the exponential chart -/

/-- **The derivative of the current at `1` along the exponential chart** (Core
`lem:current-expansion`(i) at `U = 1`): for a continuous real linear map `ι` into the `1`-forms
with values in `𝔤^c`, the derivative at `0` of `v ↦ J(e^{ia ι(v)})` is `D^*D ∘ ι`.  The values of
`e^{ia ι(v)}` have the derivative `ia ι` at `0`, and `∂J(1)[iaA] = 𝐇(1) A = D^*D A` for `A` with
values in `𝔤^c` (`Config.hasFDerivAt_current_of_eq_one`, `currentDerivOne_I_mul_smul_of_mem`,
`RetainedUnit.hessLin_oneC`); the remainder is in fact `O(‖v‖²)`
(`norm_current_expMul_oneC_sub_le`). -/
theorem hasFDerivAt_current_expMul_oneC [NeZero N] (ha : a ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ι : E →L[ℝ] Form1 N n) (hι : ∀ v μ x, ι v μ x ∈ G.lieC) :
    HasFDerivAt (fun v ↦ current a hG (expMul a (ι v) oneC))
      (((dStarD a oneC).restrictScalars ℝ).comp ι) 0 := by
  have hT : HasFDerivAt (fun v ↦ Config.toForm (expMul a (ι v) oneC)) ((I * a) • ι) 0 := by
    refine hasFDerivAt_pi'.2 fun μ ↦ hasFDerivAt_pi'.2 fun x ↦ ?_
    set ℓ : E →L[ℝ] Mat := (I * a) • ((ContinuousLinearMap.proj x).comp
      ((ContinuousLinearMap.proj μ).comp ι))
    have he : HasFDerivAt (NormedSpace.exp : Mat → Mat) (1 : Mat →L[ℝ] Mat) (ℓ 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have h := HasFDerivAt.comp 0 he ℓ.hasFDerivAt
    convert h using 1
    · funext v
      simp [ℓ, Config.toForm_apply, expMul, oneC, expU_val]
    · ext v : 1
      simp [ℓ]
  have h1 : expMul a (ι 0) oneC = 1 := by
    funext μ x
    simp [expMul]
    rfl
  convert Config.hasFDerivAt_current_of_eq_one a hG hT h1 using 1
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, currentDerivOne_I_mul_smul_of_mem a hG ha (hι v),
    dStarD_apply]
  exact (RetainedUnit.hessLin_oneC hG ha (ι v)).symm

end CoreLean.WilsonLoop
