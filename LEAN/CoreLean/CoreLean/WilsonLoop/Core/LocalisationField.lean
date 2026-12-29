module

public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The field of the localisation expansion — [WL] `sec:localisation-expansion`

To expand the words of the dressed loop in the localisation parameters, [WL]
(`sec:localisation-expansion`) moves the background `U_{k+1}` to the configurations
`e^{iη𝐇(s, B')}U_{k+1}`, where `s` assigns a complex number `s(Δ)` to every cube `Δ` of the grid
`π_k`, `B'` is the field of the step on the bonds of `𝖻(Ω_{k+1})`, bonds of the lattice `T^{(k)}`
of the step, and `𝐇(s, B') = 𝓗_k(s; 𝔟) - 𝓗_k(s; 0)`, a `1`-form on the fine lattice, is the field
of Core `lem:step-field` formed with the operators with parameters of Core
`def:parameter-operators` at `𝔟 = a_k⁻¹B'`.  The tensors of the words (`lem:word-expansion`,
`lem:tensor-size`, `lem:tensor-members`) and the insertions made at the step (`lem:new-insertions`,
`prop:old-regions`(iii)) use three properties of this field:

* (a) `𝐇(1, B')` is the background field `𝓗(𝔟)`, and `𝐇(0, B') = 0`;
* (b) its locality: for parameters vanishing outside a set `𝔖` of cubes it vanishes outside
  `Z(𝔖)`, and on a component `Y` of `Y(𝔖)` it depends on `s`, `B'` and the pair on `Y` only;
* (c) for `|s(Δ)| ≤ e^{κ₁}` and `e^{112κ₁}|B'|_∞ ≤ c₁₂` it is holomorphic in `s` and `B'`, and
  satisfies the three bounds of `eq:localised-h-bound`: `|𝐇_Y(s, B')| ≤ C_𝐇|B'|_Y`, the bound
  of `∇_U𝐇_Y`, and the bound of the Hölder quotient.

This file records, as a structure `CoreLean.WilsonLoop.LocalisationField` of which the results on
the integrals of the words are stated for every instance, the part of these properties used by
the analyticity of the integrals: of (a) only `𝐇(0, B') = 0`, and of (c) the holomorphy and the
first bound of `eq:localised-h-bound` at `Y` the whole torus, `‖𝐇(s, B')‖ ≤ C_𝐇‖B'‖`.  It
constructs the field of the step from order zero, where [WL] takes `𝐇(s, B')(b) = s(Δ_b)B'(b)`
with the cube `Δ_b` of the initial site of `b` (`CoreLean.WilsonLoop.LocalisationField.ofCube`).

## Main definitions

* `CoreLean.WilsonLoop.LocalisationField`: a field `𝐇(s, B')` on the fine lattice of a field
  `B'` on a lattice of its own, with values in `𝔤^c`, holomorphic on the polydisc `‖s‖ < R`,
  `‖B'‖ < ε` with `1 < R` and `0 < ε`, bounded there by `C_𝐇‖B'‖`, and vanishing at `s = 0`.
* `CoreLean.WilsonLoop.LocalisationField.ofCube`: the field `s(Δ_b)B'(b)` of the step from order
  zero, with `B'` on the fine lattice.

## Main statements

* `CoreLean.WilsonLoop.LocalisationField.norm_toFun_le`: on the polydisc, `‖𝐇(s, B')‖ ≤ C_𝐇ε`.

## Implementation notes

* The fields are the `1`-forms `Fin 4 → Site n → Mat` of `Lattice/ComplexTransport.lean`, with the
  supremum of the operator norms; the parameters are functions `ι → ℂ` on a finite type of cubes,
  with the supremum norm, so that the polydisc of (c) is a product of balls.
* **Two lattices.**  The field `𝐇(s, B')` is a `1`-form on the fine lattice `Site n`, on which the
  background `U_{k+1}` lives, and `B'` a `1`-form on a lattice `Site m` of its own: at the step `k`
  of [WL] the lattice `T^{(k)}` of the step (in Lean `Site (C.cellNum k)` with the fine lattice
  `Site C.size`), whose bonds `𝖻(Ω_{k+1})` carry `B'`; at the step from order zero `m = n`.  The
  field `B'` is given on all the bonds of `Site m`; a field on the bonds of `𝖻(Ω_{k+1})` only is an
  instance after composition with the restriction to them (the source's `𝔟` vanishes on the other
  bonds).  The source states (c)
  on the closed polydisc `|s(Δ)| ≤ e^{κ₁}`; on an open one the structure asks less, and the closed
  one is recovered with slightly smaller radii.  The source has `R = e^{κ₁}` with `κ₁ ≥ 1` (Core
  `def:block-size`), so that `1 < R`: the parameter `s = 1` of (a), the end point of the
  expansion `eq:parameter-expansion`, lies inside the polydisc.
* The field `B'` ranges over all `Mat`-valued `1`-forms, while the field `𝔟` of Core
  `prop:parameter-field`(iii) has values in `𝔤^c`.  The structure thus asks for more than the
  source states; a field given on the `𝔤^c`-valued `1`-forms only is an instance after composition
  with a projection of `Mat` onto `𝔤^c`, with `C_𝐇` and `ε` changed by the norm of the projection.
* For `k ≥ 1` the instance, a field with `B'` on the lattice `T^{(k)}`, is the field of Core
  `lem:step-field` and `prop:parameter-field`(iii), which needs the operators with parameters of
  the step (the walk families of `Core/StepWalks.lean`, not yet bundled).  The properties left out
  of the structure are statements about those operators, and are left to that instance and to the
  results which use them: the property (a) at `s = 1`, the locality (b) (the predicate
  `LocalisationField.IsLocal` of `Core/LocalisationLocality.lean`), and the bound of `∇_U𝐇_Y` and
  of the Hölder quotient of `eq:localised-h-bound` (used for `k ≥ 1` through
  `eq:localised-h-size`).
* The cubes are an arbitrary finite type `ι`; the locality (b) is stated for a graph on them, for
  the cubes of a grid that of their walls.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`, the properties
  (a)–(c) of the parameters, `eq:localised-h-bound`, and "The step from order zero".
* Core (`BALABAN_CORE.tex`), `def:block-size`, `def:parameter-operators`, `prop:parameter-field`,
  `lem:step-field`.
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n m : ℕ} [NeZero n] [NeZero m] {G : GaugeGroup N} {ι : Type*} [Fintype ι]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The field of the localisation expansion** ([WL] `sec:localisation-expansion`, `𝐇(0, B') = 0`
of the property (a) and the property (c) with the first bound of `eq:localised-h-bound` at `Y` the
whole torus; Core `lem:step-field`(i), `prop:parameter-field`(iii)): a field `𝐇(s, B')` of
complex parameters `s : ι → ℂ` on the cubes and of fields `B'`, a `1`-form on the fine lattice
`Site n` of a `1`-form `B'` on the lattice `Site m` (in [WL] at the step `k`, `𝐇` lives on the fine
lattice and `B'` on the bonds of the lattice `T^{(k)}` of the step), holomorphic on the polydisc
`‖s‖ < R`, `‖B'‖ < ε` with `1 < R` and `0 < ε` (in [WL] `R = e^{κ₁}` and `ε = c₁₂e^{-112κ₁}`),
with values in `𝔤^c` at fields with values in `𝔤^c`, bounded there by `‖𝐇(s, B')‖ ≤ C_𝐇‖B'‖`,
and vanishing at `s = 0`.  The locality (b), (a) at `s = 1`, and the bounds of `∇_U𝐇_Y` and of
the Hölder quotient of `eq:localised-h-bound` are not recorded (see the implementation notes of
the module). -/
structure LocalisationField (G : GaugeGroup N) (n m : ℕ) [NeZero n] [NeZero m] (ι : Type*)
    [Fintype ι] where
  /-- The field `𝐇(s, B')`. -/
  toFun : (ι → ℂ) → (Fin 4 → Site m → Mat) → Fin 4 → Site n → Mat
  /-- The radius `R` of the parameters, `e^{κ₁}` in [WL]. -/
  paramRadius : ℝ
  /-- The radius `ε` of the fields, `c₁₂e^{-112κ₁}` in [WL]. -/
  fieldRadius : ℝ
  /-- The constant `C_𝐇` of the first bound of `eq:localised-h-bound`. -/
  normConst : ℝ
  /-- `1 < R`: the parameter `s = 1` lies in the polydisc (in [WL] `R = e^{κ₁}`, `κ₁ ≥ 1`). -/
  one_lt_paramRadius : 1 < paramRadius
  /-- `0 < ε`. -/
  fieldRadius_pos : 0 < fieldRadius
  /-- `0 ≤ C_𝐇`. -/
  normConst_nonneg : 0 ≤ normConst
  /-- The field is holomorphic in `(s, B')` on the polydisc. -/
  differentiableOn : DifferentiableOn ℂ (fun p ↦ toFun p.1 p.2)
    (ball (0 : ι → ℂ) paramRadius ×ˢ ball (0 : Fin 4 → Site m → Mat) fieldRadius)
  /-- At fields with values in `𝔤^c`, the field has values in `𝔤^c`. -/
  mem_lieC : ∀ s B', ‖s‖ < paramRadius → ‖B'‖ < fieldRadius → (∀ μ x, B' μ x ∈ G.lieC) →
    ∀ μ x, toFun s B' μ x ∈ G.lieC
  /-- `‖𝐇(s, B')‖ ≤ C_𝐇‖B'‖` on the polydisc: the first bound of `eq:localised-h-bound`, at `Y`
  the whole torus. -/
  norm_le : ∀ s B', ‖s‖ < paramRadius → ‖B'‖ < fieldRadius → ‖toFun s B'‖ ≤ normConst * ‖B'‖
  /-- `𝐇(0, B') = 0` (the property (a) at `s = 0`). -/
  toFun_zero_left : ∀ B', ‖B'‖ < fieldRadius → toFun 0 B' = 0

namespace LocalisationField

attribute [coe] toFun

instance : CoeFun (LocalisationField G n m ι)
    fun _ ↦ (ι → ℂ) → (Fin 4 → Site m → Mat) → Fin 4 → Site n → Mat :=
  ⟨toFun⟩

variable (H : LocalisationField G n m ι)

/-- The polydisc `‖s‖ < R`, `‖B'‖ < ε` on which the field is holomorphic. -/
def domain : Set ((ι → ℂ) × (Fin 4 → Site m → Mat)) :=
  ball 0 H.paramRadius ×ˢ ball 0 H.fieldRadius

theorem mem_domain {p : (ι → ℂ) × (Fin 4 → Site m → Mat)} :
    p ∈ H.domain ↔ ‖p.1‖ < H.paramRadius ∧ ‖p.2‖ < H.fieldRadius := by
  simp [domain]

theorem isOpen_domain : IsOpen H.domain :=
  isOpen_ball.prod isOpen_ball

theorem continuousOn_domain : ContinuousOn (fun p ↦ H p.1 p.2) H.domain :=
  H.differentiableOn.continuousOn

/-- **The field is bounded on the polydisc**: `‖𝐇(s, B')‖ ≤ C_𝐇ε`. -/
theorem norm_toFun_le {s : ι → ℂ} {B' : Fin 4 → Site m → Mat} (h : (s, B') ∈ H.domain) :
    ‖H s B'‖ ≤ H.normConst * H.fieldRadius := by
  rw [mem_domain] at h
  exact (H.norm_le s B' h.1 h.2).trans (mul_le_mul_of_nonneg_left h.2.le H.normConst_nonneg)

/-! ### The step from order zero -/

/-- **The field of the step from order zero** ([WL] `sec:localisation-expansion`, "The step from
order zero": `𝐇(s, B')(b) = s(Δ_b)B'(b)`, `Δ_b` the cube of `π_0` which contains the initial site
of `b`): for a map `Δ` from the bonds to the cubes, the field `s(Δ_b)B'(b)`.  It is linear in `B'`
and polynomial in `s`, so that the properties hold for every pair of radii `1 < R`, `0 < ε`, with
`C_𝐇 = R` ([WL]: `|𝐇_Y(s, B')| ≤ e^{κ₁}|B'|_Y`).

The field `B'` lives on the fine lattice, as at the step from order zero, where `T^{(0)}` is the
fine lattice: the field is a `LocalisationField G n n ι`.  It is not stated for a field `B'` on
another lattice, through a linear map to the fine `1`-forms: the field of the steps `k ≥ 1` is not
of this form (it is built from the propagators of the step, whose kernels reach every bond), so
that such a generalisation would have no user in the source, and it would need a locality
hypothesis on the map besides. -/
def ofCube (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε) :
    LocalisationField G n n ι where
  toFun s B' μ x := s (Δ μ x) • B' μ x
  paramRadius := R
  fieldRadius := ε
  normConst := R
  one_lt_paramRadius := hR
  fieldRadius_pos := hε
  normConst_nonneg := zero_le_one.trans hR.le
  differentiableOn := by
    refine Differentiable.differentiableOn ?_
    refine differentiable_pi.2 fun μ ↦ differentiable_pi.2 fun x ↦ ?_
    have hs : Differentiable ℂ fun p : (ι → ℂ) × (Fin 4 → Site n → Mat) ↦ p.1 (Δ μ x) :=
      ((ContinuousLinearMap.proj (Δ μ x)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin 4 → Site n → Mat))).differentiable
    have hB : Differentiable ℂ fun p : (ι → ℂ) × (Fin 4 → Site n → Mat) ↦ p.2 μ x :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) x).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) μ).comp
          (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin 4 → Site n → Mat)))).differentiable
    exact hs.smul hB
  mem_lieC s B' _ _ hB' μ x := (G.lieCSubmodule hG).smul_mem _ (hB' μ x)
  norm_le s B' hs _ := by
    have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
    refine pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun μ ↦
      pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun x ↦ ?_
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm s _).trans hs.le)
      ((norm_le_pi_norm (B' μ) x).trans (norm_le_pi_norm B' μ)) (norm_nonneg _) hR₀
  toFun_zero_left B' _ := by
    funext μ x
    simp

@[simp]
theorem ofCube_apply (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) (s : ι → ℂ) (B' : Fin 4 → Site n → Mat) (μ : Fin 4) (x : Site n) :
    ofCube hG Δ hR hε s B' μ x = s (Δ μ x) • B' μ x :=
  rfl

/-- At the parameters `1` the field of order zero is `B'`. -/
@[simp]
theorem ofCube_one (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) (B' : Fin 4 → Site n → Mat) : ofCube hG Δ hR hε 1 B' = B' := by
  funext μ x
  simp

@[simp]
theorem ofCube_paramRadius (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) : (ofCube hG Δ hR hε).paramRadius = R :=
  rfl

@[simp]
theorem ofCube_fieldRadius (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) : (ofCube hG Δ hR hε).fieldRadius = ε :=
  rfl

@[simp]
theorem ofCube_normConst (hG : G.LieInput) (Δ : Fin 4 → Site n → ι) {R ε : ℝ} (hR : 1 < R)
    (hε : 0 < ε) : (ofCube hG Δ hR hε).normConst = R :=
  rfl

end LocalisationField

end CoreLean.WilsonLoop
