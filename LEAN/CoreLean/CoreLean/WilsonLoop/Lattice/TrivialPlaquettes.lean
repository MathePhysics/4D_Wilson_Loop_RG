module

public import CoreLean.SupportContinuation
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Lattice.WeightedAction

@[expose] public section

/-!
# Trivial plaquettes — the action term, the curvature and the current

A plaquette `U(∂p)` is *trivial* if it is `id`.  For a unitary plaquette the action term
`1 - Re tr U(∂p)` of `eq:action` is `½ |U(∂p) - id|²` (`lem:action`(i)), so it is nonnegative and
vanishes exactly at the trivial plaquettes; the curvature `F(U)_{μν}(x)` of a trivial plaquette
vanishes, and so does the current `J(U)(b)` of a bond whose six plaquettes are trivial.  The trivial
configuration `U = 1` has trivial plaquettes, curvature and current.

## Main statements

* `CoreLean.WilsonLoop.actionTerm_eq_half_mul_hs_sq`: `1 - tr Re U(∂p) = ½ |U(∂p) - id|²` for a
  unitary plaquette; `re_actionTerm_eq_half_mul_hs_sq`, `re_actionTerm_nonneg` and
  `re_actionTerm_eq_zero_iff` follow.
* `CoreLean.WilsonLoop.re_plaquetteAction_eq`, `re_plaquetteAction_nonneg`: the action of a gauge
  field with a weight `ζ` of the plaquettes is `∑_p ζ(p) · ½ |U(∂p) - id|²`, nonnegative if `ζ` is.
* `CoreLean.WilsonLoop.curv_apply_eq_zero_of_plaq_eq_one`,
  `CoreLean.WilsonLoop.current_apply_eq_zero_of_six`: the curvature of a trivial plaquette and the
  current of a bond whose six plaquettes are trivial vanish.
* `CoreLean.WilsonLoop.plaq_one`, `curv_one`, `current_one`, `actionTerm_one`: the trivial
  configuration.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:action`, `eq:action`, `lem:action`,
  `eq:current`.
-/

open Matrix

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The action term of a unitary plaquette -/

/-- **`lem:action`(i) for one plaquette**: for a unitary plaquette, the action term is the real
number `1 - tr Re U(∂p) = ½ |U(∂p) - id|²`. -/
theorem actionTerm_eq_half_mul_hs_sq [NeZero N] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    actionTerm U μ ν x = ((1 / 2 * hs ((plaq U μ ν x : Mat) - 1) ^ 2 : ℝ) : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, ← plaquette_norm (Nat.pos_of_ne_zero (NeZero.ne N)) _ hp, actionTerm,
      ntr_reW_of_unitary _ hp, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  · rw [Complex.ofReal_im, im_actionTerm_eq_zero hp]

/-- The real part of the action term of a unitary plaquette is `½ |U(∂p) - id|²`. -/
theorem re_actionTerm_eq_half_mul_hs_sq [NeZero N] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    (actionTerm U μ ν x).re = 1 / 2 * hs ((plaq U μ ν x : Mat) - 1) ^ 2 := by
  rw [actionTerm_eq_half_mul_hs_sq hp, Complex.ofReal_re]

/-- The action term of a unitary plaquette has a nonnegative real part. -/
theorem re_actionTerm_nonneg [NeZero N] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    0 ≤ (actionTerm U μ ν x).re := by
  rw [re_actionTerm_eq_half_mul_hs_sq hp]
  positivity

/-- **The action term of a unitary plaquette vanishes exactly at a trivial plaquette.** -/
theorem re_actionTerm_eq_zero_iff [NeZero N] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    (actionTerm U μ ν x).re = 0 ↔ plaq U μ ν x = 1 := by
  rw [re_actionTerm_eq_half_mul_hs_sq hp]
  refine ⟨fun h ↦ Units.val_eq_one.1 (sub_eq_zero.1 (eq_zero_of_hs ?_)), fun h ↦ ?_⟩
  · have : hs ((plaq U μ ν x : Mat) - 1) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · simp [h, SupportCont.hs_zero]

/-! ### Curvature and current at trivial plaquettes -/

/-- The curvature of a trivial plaquette vanishes. -/
theorem curv_apply_eq_zero_of_plaq_eq_one (a : ℂ) (hG : G.LieInput) {U : Config N n}
    {μ ν : Fin 4} {x : Site n} (h : plaq U μ ν x = 1) : curv a hG U μ ν x = 0 := by
  have h0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  simp [curv, h, imW, h0]

/-- **The current of a bond whose six plaquettes are trivial vanishes**: `J(U)(b)` is formed from
the curvature on the plaquettes `p_{νμ}(x)` and `p_{νμ}(x - e_ν)`, `ν ≠ μ` (`eq:current`). -/
theorem current_apply_eq_zero_of_six (a : ℂ) (hG : G.LieInput) {U : Config N n} {μ : Fin 4}
    {x : Site n} (h : SupportCont.Six (fun ν μ y ↦ plaq U ν μ y = 1) μ x) :
    current a hG U μ x = 0 := by
  simp only [current, Ds2]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  split_ifs with hν
  · simp [Dbw, curv_apply_eq_zero_of_plaq_eq_one a hG (h ν hν).1,
      curv_apply_eq_zero_of_plaq_eq_one a hG (h ν hν).2, Ad]
  · rfl

/-! ### The trivial configuration -/

/-- The plaquettes of the trivial configuration are trivial.  Upstream states this for its
trivial configuration `LevelsBridge.oneC` (`LevelsBridge.plaq_oneC`). -/
@[simp]
theorem plaq_one (μ ν : Fin 4) (x : Site n) : plaq (1 : Config N n) μ ν x = 1 :=
  Config.hol_one _

/-- The action terms of the trivial configuration vanish. -/
@[simp]
theorem actionTerm_one [NeZero n] [NeZero N] (μ ν : Fin 4) (x : Site n) :
    actionTerm (1 : Config N n) μ ν x = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  simp only [actionTerm, reW, plaq_one, inv_one, Units.val_one, ntr, trace_smul, trace_add,
    trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

/-- The curvature of the trivial configuration vanishes: its plaquettes are `1`. -/
@[simp]
theorem curv_one [NeZero n] (a : ℂ) (hG : G.LieInput) : curv a hG (1 : Config N n) = 0 := by
  funext μ ν x
  exact curv_apply_eq_zero_of_plaq_eq_one a hG (plaq_one μ ν x)

/-- The current of the trivial configuration vanishes. -/
@[simp]
theorem current_one [NeZero n] (a : ℂ) (hG : G.LieInput) : current a hG (1 : Config N n) = 0 := by
  funext μ x
  exact current_apply_eq_zero_of_six a hG fun ν _ ↦ ⟨plaq_one _ _ _, plaq_one _ _ _⟩

/-! ### The plaquette-weighted action of a gauge field -/

/-- **The plaquette-weighted action of a gauge field** is the sum of `ζ(p) · ½ |U(∂p) - id|²`
over the positive plaquettes (`lem:action`(i)). -/
theorem re_plaquetteAction_eq [NeZero N] [NeZero n] (ζ : Site n × Fin 4 × Fin 4 → ℝ)
    {U : Config N n} (hU : U.IsGaugeField) :
    (plaquetteAction ζ U).re = ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then ζ (x, μ, ν) * (1 / 2 * hs ((plaq U μ ν x : Mat) - 1) ^ 2) else 0 := by
  simp only [plaquetteAction, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [Complex.re_ofReal_mul, re_actionTerm_eq_half_mul_hs_sq (plaq_mem_unitary hU μ ν x)]
  · rfl

/-- **The plaquette-weighted action of a gauge field with a nonnegative weight is nonnegative**
(`lem:action`(i)). -/
theorem re_plaquetteAction_nonneg [NeZero N] [NeZero n] {ζ : Site n × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p, 0 ≤ ζ p) {U : Config N n} (hU : U.IsGaugeField) :
    0 ≤ (plaquetteAction ζ U).re := by
  rw [re_plaquetteAction_eq ζ hU]
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hζ _) (by positivity)
  · exact le_rfl

end WilsonLoop

end CoreLean
