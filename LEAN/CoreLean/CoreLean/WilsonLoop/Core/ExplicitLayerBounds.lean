module

public import CoreLean.WilsonLoop.Core.ExplicitConditions
public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.PairSpaceGauge

/-!
# The explicit conditions of the pairs of the constructions

The pairs at which the steps and the operations of the Core read their terms are the sets
`𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)` of Core `def:evaluation-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`).
A pair of these sets is of one of five kinds and satisfies the *explicit conditions* (E1)–(E4):
those of the space of several scales of `def:pair-space-layers`, with the radii `ρ₀`, `ρ₁` in the
place of `α̃₀`, `α̃₁`, factors `d_i` in the place of `c_{j,i}`, a number `ϑ ∈ (0, 1]` in front of
the radius of the gauges on the cubes, and the bound `d_i ρ_{0,i} / C_J` of the second entry.  The
conditions *with the radii `θρ`* have the factors `θ c_{j,i}` and `ϑ = θ`, those *with the radii
`ρ⁺`* the factors `c⁺_{j,i} = θ c_{j,i} + ϰ 2^{-(j-i)}` of `eq:layer-factor-plus` and `ϑ = 1`.

This file sets up these conditions on the conditions of several scales with general bounds
(`IsLayerPairRep` with `LayerBounds`), and proves what the Core says of them in
`def:evaluation-pairs`: the conditions with the radii `θρ` imply those with the radii `ρ⁺`
(`𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)` on the conditions), the conditions with the radii `ρ⁺` are those of the
space `𝔘̃^c_j(X; ρ₀, ρ₁)` of `def:pair-space-layers` ("the explicit conditions are the conditions of
the space of Definition `def:pair-space-layers`"), and they are invariant under the gauge
transformations with values in `G` applied to the pair, its gauge field and the forms of (E4).

## Main definitions

* `CoreLean.WilsonLoop.layerMargin β θ`: the number `ϰ = min{βθ/2, (1 - θ)(1 - β)}` of
  `eq:layer-factor-plus`.
  The factor `c⁺_{j,i} = θ c_{j,i} + ϰ 2^{-(j-i)}` is upstream's `layerFactorPlus θ β j i`
  (`Core/ExplicitConditions.lean`), read through `layerFactorPlus_eq`.
* `CoreLean.WilsonLoop.LayerBounds.explicit ρ₀ ρ₁ C_J d ϑ`: the bounds of (E1)–(E4) with the
  factors `d` and the number `ϑ`.
* `CoreLean.WilsonLoop.EvaluationRadii`: the radii `ρ₀`, `ρ₁`, `ρ₂`, the number `C_J ≥ 1` and the
  number `θ ∈ [1/2, 1)` of `def:evaluation-pairs`; `EvaluationRadii.scaledBy`,
  `EvaluationRadii.scaledBounds`, `EvaluationRadii.plusBounds`: the bounds of the explicit
  conditions with the radii `ϑρ`, `θρ` and `ρ⁺`.

## Main statements

* `CoreLean.WilsonLoop.mul_layerFactor_lt_layerFactorPlus`,
  `CoreLean.WilsonLoop.layerFactorPlus_le_layerFactor`: `θ c_{j,i} < c⁺_{j,i} ≤ c_{j,i}`.
* `CoreLean.WilsonLoop.LayerBounds.explicit_layerFactor`: the conditions of
  `def:pair-space-layers` are the explicit conditions with the factors `c_{j,i}`, `ϑ = 1`,
  `C_J = 1`.
* `CoreLean.WilsonLoop.IsLayerPairRep.plusBounds_of_scaledBounds`: the explicit conditions with the
  radii `θρ` imply those with the radii `ρ⁺`.
* `CoreLean.WilsonLoop.IsLayerPairRep.mem_layerPairSpace_of_explicit`: a pair with a
  representative satisfying explicit conditions with factors `d_i ≤ c_{j,i}`, `ϑ ≤ 1` and
  `C_J ≥ 1` lies in the space `𝔘̃^c_j(X; ρ₀, ρ₁)`; `mem_layerPairSpace_of_plusBounds`,
  `mem_layerPairSpace_of_scaledBy`: so for the radii `ρ⁺` and `ϑρ`.
* `CoreLean.WilsonLoop.IsLayerPairRep.gauge`, `CoreLean.WilsonLoop.IsLayerPairRep.exists_gauge`:
  the conditions on the layers, for any bounds, are invariant under the gauge transformations with
  values in `G` (the remark in `def:evaluation-pairs` before the moved pairs);
  `CoreLean.WilsonLoop.isLayerPairRep_gauge_iff`: a pair and its transform satisfy them together;
  `CoreLean.WilsonLoop.PairOn.gauge_mem_layerPairSpace`: so the space of several scales is.

## Implementation notes

* **One structure for both sets of conditions.**  The explicit conditions differ from those of
  `def:pair-space-layers` only in their bounds, so both are `IsLayerPairRep` with a choice of
  `LayerBounds`; the space of several scales is `LayerBounds.ofRadii`, and the explicit conditions
  are `LayerBounds.explicit`.
* **The domain of a term and its label.**  The Core's layers `X_i` are those of the label of the
  term (`eq:layer-factor`); here they are those of the sequence of domains `Ω` given to
  `IsLayerPairRep` (`layerOf`).  On the chain tori every domain is interior and the label is the
  sequence of the torus (Core, the proof of `thm:collected-step`: "in the torus settings all
  the domains of the sequences are the torus, and every domain is interior"), which is the case
  formalised first.

## References

* Core `def:evaluation-pairs`, `eq:layer-factor-plus`, `def:pair-space-layers`,
  `eq:layer-factor`, `def:local-divergence-form`, `lem:covariance`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths

/-! ### The factors `c⁺_{j,i}` -/

/-- **The number `ϰ` of the factors `c⁺_{j,i}`** (Core `eq:layer-factor-plus`):
`ϰ = min{βθ/2, (1 - θ)(1 - β)}`. -/
def layerMargin (β θ : ℝ) : ℝ := min (β * θ / 2) ((1 - θ) * (1 - β))

/-- **The factors `c⁺_{j,i}` of the explicit conditions with the radii `ρ⁺`** (Core
`eq:layer-factor-plus`): upstream's `layerFactorPlus θ β j i = θ c_{j,i} + ϰ 2^{-(j-i)}`, with the
factors `c_{j,i}` of `eq:layer-factor` (`layerFactor`) and the margin `ϰ = layerMargin β θ`. -/
theorem layerFactorPlus_eq (θ β : ℝ) (j i : ℕ) :
    layerFactorPlus θ β j i = θ * layerFactor β j i + layerMargin β θ * (2⁻¹ : ℝ) ^ (j - i) :=
  rfl

variable {β θ : ℝ}

/-- `ϰ > 0` for `β, θ ∈ (0, 1)`. -/
theorem layerMargin_pos (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    0 < layerMargin β θ :=
  lt_min (by positivity) (mul_pos (sub_pos.2 hθ₁) (sub_pos.2 hβ₁))

/-- `ϰ ≥ 0` for `β, θ ∈ [0, 1]`. -/
theorem layerMargin_nonneg (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    0 ≤ layerMargin β θ :=
  le_min (by positivity) (mul_nonneg (sub_nonneg.2 hθ₁) (sub_nonneg.2 hβ₁))

/-- `1 - β ≤ c_{j,i}` for `β ≥ 0`: the factors of `eq:layer-factor` decrease from `1` towards
`1 - β`. -/
theorem one_sub_le_layerFactor (hβ : 0 ≤ β) (j i : ℕ) : 1 - β ≤ layerFactor β j i := by
  unfold layerFactor
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (j - i)]

/-- `c⁺_{j,j} = θ + ϰ` on the layer of the scale itself. -/
@[simp]
theorem layerFactorPlus_self (θ β : ℝ) (j : ℕ) : layerFactorPlus θ β j j = θ + layerMargin β θ := by
  simp [layerFactorPlus_eq]

/-- **`θ c_{j,i} < c⁺_{j,i}`** (Core `eq:layer-factor-plus`), for `β, θ ∈ (0, 1)`. -/
theorem mul_layerFactor_lt_layerFactorPlus (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (j i : ℕ) : θ * layerFactor β j i < layerFactorPlus θ β j i :=
  lt_add_of_pos_right _ (mul_pos (layerMargin_pos hβ₀ hβ₁ hθ₀ hθ₁) (by positivity))

/-- `θ c_{j,i} ≤ c⁺_{j,i}` for `β, θ ∈ [0, 1]`. -/
theorem mul_layerFactor_le_layerFactorPlus (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) (j i : ℕ) : θ * layerFactor β j i ≤ layerFactorPlus θ β j i :=
  le_add_of_nonneg_right (mul_nonneg (layerMargin_nonneg hβ₀ hβ₁ hθ₀ hθ₁) (by positivity))

/-- **`c⁺_{j,i} ≤ c_{j,i}`** (Core `eq:layer-factor-plus`), for `β ∈ [0, 1]` and `θ ≤ 1`: the
margin `ϰ 2^{-(j-i)} ≤ (1 - θ)(1 - β)` is at most `(1 - θ) c_{j,i}`. -/
theorem layerFactorPlus_le_layerFactor (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hθ₁ : θ ≤ 1) (j i : ℕ) :
    layerFactorPlus θ β j i ≤ layerFactor β j i := by
  have hp : (2⁻¹ : ℝ) ^ (j - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp₀ : (0 : ℝ) ≤ 2⁻¹ ^ (j - i) := by positivity
  have hc := one_sub_le_layerFactor hβ₀ j i
  have hϰ : layerMargin β θ * (2⁻¹ : ℝ) ^ (j - i) ≤ (1 - θ) * (1 - β) := by
    rcases le_total 0 (layerMargin β θ) with h | h
    · exact (mul_le_of_le_one_right h hp).trans (min_le_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h hp₀).trans
        (mul_nonneg (sub_nonneg.2 hθ₁) (sub_nonneg.2 hβ₁))
  rw [layerFactorPlus_eq]
  nlinarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hθ₁)]

/-- **`(1 - β)/2 ≤ c⁺_{j,i}`** for `β ∈ [0, 1]` and `θ ∈ [1/2, 1]`: `c⁺_{j,i} ≥ θ c_{j,i}` and
`c_{j,i} ≥ 1 - β`. -/
theorem half_mul_one_sub_le_layerFactorPlus (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hθ₀ : 1 / 2 ≤ θ)
    (hθ₁ : θ ≤ 1) (j i : ℕ) : (1 - β) / 2 ≤ layerFactorPlus θ β j i := by
  have hc := one_sub_le_layerFactor hβ₀ j i
  have h := mul_layerFactor_le_layerFactorPlus hβ₀ hβ₁ (by linarith) hθ₁ j i
  nlinarith

/-! ### The bounds of the explicit conditions -/

namespace LayerBounds

/-- **The bounds of the explicit conditions (E1)–(E4)** (Core `def:evaluation-pairs`) for the radii
`ρ₀`, `ρ₁`, the number `C_J`, the factors `d` and the number `ϑ`: the plaquettes are bounded by
`d_i ρ_{0,i}` (E1), the gauges on the cubes have the radius `ϑ ρ_{0,i}` (E2), the form by
`d_i ρ_{1,i}` (E3), and the five numbers of the second entry by `d_i ρ_{0,i} / C_J` (E4). -/
def explicit (ρ₀ ρ₁ : ℕ → ℝ) (CJ : ℝ) (d : ℕ → ℝ) (ϑ : ℝ) : LayerBounds where
  plaq i := d i * ρ₀ i
  size i := d i * ρ₀ i / CJ
  box i := ϑ * ρ₀ i
  form i := d i * ρ₁ i

section Explicit

variable (ρ₀ ρ₁ : ℕ → ℝ) (CJ : ℝ) (d : ℕ → ℝ) (ϑ : ℝ) (i : ℕ)

@[simp] theorem explicit_plaq : (explicit ρ₀ ρ₁ CJ d ϑ).plaq i = d i * ρ₀ i := rfl

@[simp] theorem explicit_size : (explicit ρ₀ ρ₁ CJ d ϑ).size i = d i * ρ₀ i / CJ := rfl

/-- The bound of the five numbers of the second entry in upstream's form `d_i (ρ_{0,i} / C_J)`. -/
theorem explicit_size_eq_mul_div : (explicit ρ₀ ρ₁ CJ d ϑ).size i = d i * (ρ₀ i / CJ) :=
  mul_div_assoc _ _ _

@[simp] theorem explicit_box : (explicit ρ₀ ρ₁ CJ d ϑ).box i = ϑ * ρ₀ i := rfl

@[simp] theorem explicit_form : (explicit ρ₀ ρ₁ CJ d ϑ).form i = d i * ρ₁ i := rfl

end Explicit

/-- **The conditions of `def:pair-space-layers` are explicit conditions** (Core
`def:evaluation-pairs`): those with the factors `c_{j,i}`, the number `ϑ = 1` and `C_J = 1`. -/
theorem explicit_layerFactor (β : ℝ) (j : ℕ) (ρ₀ ρ₁ : ℕ → ℝ) :
    explicit ρ₀ ρ₁ 1 (layerFactor β j) 1 = ofRadii β j ρ₀ ρ₁ := by
  ext i <;> simp [explicit]

/-- The explicit bounds grow with the factors and the number `ϑ`, for nonnegative radii and
`C_J ≥ 0`. -/
theorem leUpTo_explicit {ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {d d' : ℕ → ℝ} {ϑ ϑ' : ℝ} {j : ℕ}
    (h₀ : ∀ i ≤ j, 0 ≤ ρ₀ i) (h₁ : ∀ i ≤ j, 0 ≤ ρ₁ i) (hCJ : 0 ≤ CJ) (hd : ∀ i ≤ j, d i ≤ d' i)
    (hϑ : ϑ ≤ ϑ') : (explicit ρ₀ ρ₁ CJ d ϑ).LeUpTo j (explicit ρ₀ ρ₁ CJ d' ϑ') := fun i hi ↦
  ⟨mul_le_mul_of_nonneg_right (hd i hi) (h₀ i hi),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hd i hi) (h₀ i hi)) hCJ,
    mul_le_mul_of_nonneg_right hϑ (h₀ i hi), mul_le_mul_of_nonneg_right (hd i hi) (h₁ i hi)⟩

/-- **The explicit bounds grow with the radii**: for nonnegative factors and `ϑ ≥ 0`, larger radii
`ρ₀ ≤ ρ₀'`, `ρ₁ ≤ ρ₁'` and a smaller number `0 < C_J' ≤ C_J` give larger bounds. -/
theorem leUpTo_explicit_of_le {ρ₀ ρ₁ ρ₀' ρ₁' : ℕ → ℝ} {CJ CJ' : ℝ} {d : ℕ → ℝ} {ϑ : ℝ} {j : ℕ}
    (h₀ : ∀ i ≤ j, 0 ≤ ρ₀ i) (hρ₀ : ∀ i ≤ j, ρ₀ i ≤ ρ₀' i) (hρ₁ : ∀ i ≤ j, ρ₁ i ≤ ρ₁' i)
    (hCJ' : 0 < CJ') (hCJ : CJ' ≤ CJ) (hd : ∀ i ≤ j, 0 ≤ d i) (hϑ : 0 ≤ ϑ) :
    (explicit ρ₀ ρ₁ CJ d ϑ).LeUpTo j (explicit ρ₀' ρ₁' CJ' d ϑ) := fun i hi ↦
  ⟨mul_le_mul_of_nonneg_left (hρ₀ i hi) (hd i hi),
    div_le_div₀ (mul_nonneg (hd i hi) ((h₀ i hi).trans (hρ₀ i hi)))
      (mul_le_mul_of_nonneg_left (hρ₀ i hi) (hd i hi)) hCJ' hCJ,
    mul_le_mul_of_nonneg_left (hρ₀ i hi) hϑ, mul_le_mul_of_nonneg_left (hρ₁ i hi) (hd i hi)⟩

/-- The explicit bounds are nonnegative for nonnegative radii, factors, `ϑ` and `C_J`. -/
theorem nonnegUpTo_explicit {ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {d : ℕ → ℝ} {ϑ : ℝ} {j : ℕ}
    (h₀ : ∀ i ≤ j, 0 ≤ ρ₀ i) (h₁ : ∀ i ≤ j, 0 ≤ ρ₁ i) (hCJ : 0 ≤ CJ) (hd : ∀ i ≤ j, 0 ≤ d i)
    (hϑ : 0 ≤ ϑ) : (explicit ρ₀ ρ₁ CJ d ϑ).NonnegUpTo j := fun i hi ↦
  ⟨mul_nonneg (hd i hi) (h₀ i hi), div_nonneg (mul_nonneg (hd i hi) (h₀ i hi)) hCJ,
    mul_nonneg hϑ (h₀ i hi), mul_nonneg (hd i hi) (h₁ i hi)⟩

/-- **The explicit bounds with `C_J ≥ 1`, factors `d_i ≤ c_{j,i}` and `ϑ ≤ 1` are within those of
the space of several scales** (Core `def:evaluation-pairs`: "the explicit conditions are the
conditions of the space of `def:pair-space-layers`"), for nonnegative radii and factors. -/
theorem explicit_leUpTo_ofRadii {β : ℝ} {ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {d : ℕ → ℝ} {ϑ : ℝ} {j : ℕ}
    (h₀ : ∀ i ≤ j, 0 ≤ ρ₀ i) (h₁ : ∀ i ≤ j, 0 ≤ ρ₁ i) (hCJ : 1 ≤ CJ) (hd₀ : ∀ i ≤ j, 0 ≤ d i)
    (hd : ∀ i ≤ j, d i ≤ layerFactor β j i) (hϑ : ϑ ≤ 1) :
    (explicit ρ₀ ρ₁ CJ d ϑ).LeUpTo j (ofRadii β j ρ₀ ρ₁) := by
  rw [← explicit_layerFactor]
  intro i hi
  obtain ⟨h1, -, h3, h4⟩ := leUpTo_explicit h₀ h₁ zero_le_one hd hϑ i hi
  exact ⟨h1, (div_le_self (mul_nonneg (hd₀ i hi) (h₀ i hi)) hCJ).trans
    (by simpa [explicit] using h1), h3, h4⟩

end LayerBounds

/-! ### The radii of the sets of the constructions -/

/-- **The radii of the sets of the pairs of the constructions** (Core `def:evaluation-pairs`): the
sequences of positive numbers `ρ₀`, `ρ₁`, `ρ₂`, the number `C_J ≥ 1` of the second entries and the
number `θ ∈ [1/2, 1)` of the smaller set `𝔈_j(X; θρ)`. -/
structure EvaluationRadii where
  /-- The radii `ρ_{0,i}` of the plaquettes, the gauges on the cubes and the second entries. -/
  ρ₀ : ℕ → ℝ
  /-- The radii `ρ_{1,i}` of the forms `A'`. -/
  ρ₁ : ℕ → ℝ
  /-- The radii `ρ_{2,i}` of the fields of the moved pairs, the free fields and the twists. -/
  ρ₂ : ℕ → ℝ
  ρ₀_pos : ∀ i, 0 < ρ₀ i
  ρ₁_pos : ∀ i, 0 < ρ₁ i
  ρ₂_pos : ∀ i, 0 < ρ₂ i
  /-- The number `C_J` of the bounds of the second entries. -/
  CJ : ℝ
  one_le_CJ : 1 ≤ CJ
  /-- The number `θ` of the smaller set `𝔈_j(X; θρ)`. -/
  θ : ℝ
  half_le_θ : 1 / 2 ≤ θ
  θ_lt_one : θ < 1

namespace EvaluationRadii

variable (R : EvaluationRadii)

theorem θ_pos : 0 < R.θ := lt_of_lt_of_le (by norm_num) R.half_le_θ

/-- **The bounds of the explicit conditions with the radii `ϑρ`** (Core `def:evaluation-pairs`),
`ϑ ∈ (0, 1]`: the factors `ϑ c_{j,i}` and the number `ϑ`. -/
def scaledBy (β : ℝ) (j : ℕ) (ϑ : ℝ) : LayerBounds :=
  LayerBounds.explicit R.ρ₀ R.ρ₁ R.CJ (fun i ↦ ϑ * layerFactor β j i) ϑ

/-- **The bounds of the explicit conditions with the radii `θρ`** (Core `def:evaluation-pairs`):
those with the radii `ϑρ` for `ϑ = θ`. -/
def scaledBounds (β : ℝ) (j : ℕ) : LayerBounds := R.scaledBy β j R.θ

/-- **The bounds of the explicit conditions with the radii `ρ⁺`** (Core `def:evaluation-pairs`):
the factors `c⁺_{j,i}` of `eq:layer-factor-plus` and the number `ϑ = 1`. -/
def plusBounds (β : ℝ) (j : ℕ) : LayerBounds :=
  LayerBounds.explicit R.ρ₀ R.ρ₁ R.CJ (layerFactorPlus R.θ β j) 1

variable {R} {β : ℝ} {j : ℕ}

/-- **The bounds with the radii `θρ` are within those with the radii `ρ⁺`**, for `β ∈ [0, 1]`
(Core `def:evaluation-pairs`: `𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)`). -/
theorem scaledBounds_leUpTo_plusBounds (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (R.scaledBounds β j).LeUpTo j (R.plusBounds β j) :=
  LayerBounds.leUpTo_explicit (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    (zero_le_one.trans R.one_le_CJ)
    (fun i _ ↦ mul_layerFactor_le_layerFactorPlus hβ₀ hβ₁ R.θ_pos.le R.θ_lt_one.le j i)
    R.θ_lt_one.le

/-- **The bounds with the radii `ϑρ` are within those of `𝔘̃^c_j(X; ρ₀, ρ₁)`**, for `β ≤ 1` and
`ϑ ∈ [0, 1]`. -/
theorem scaledBy_leUpTo_ofRadii (hβ₁ : β ≤ 1) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) (hϑ₁ : ϑ ≤ 1) :
    (R.scaledBy β j ϑ).LeUpTo j (LayerBounds.ofRadii β j R.ρ₀ R.ρ₁) :=
  LayerBounds.explicit_leUpTo_ofRadii (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    R.one_le_CJ (fun i _ ↦ mul_nonneg hϑ₀ (layerFactor_nonneg hβ₁ j i))
    (fun i _ ↦ mul_le_of_le_one_left (layerFactor_nonneg hβ₁ j i) hϑ₁) hϑ₁

/-- **The bounds with the radii `ρ⁺` are within those of `𝔘̃^c_j(X; ρ₀, ρ₁)`**, for `β ∈ [0, 1]`
(Core `def:evaluation-pairs`: the explicit conditions are those of `def:pair-space-layers`). -/
theorem plusBounds_leUpTo_ofRadii (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (R.plusBounds β j).LeUpTo j (LayerBounds.ofRadii β j R.ρ₀ R.ρ₁) :=
  LayerBounds.explicit_leUpTo_ofRadii (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    R.one_le_CJ (fun i _ ↦ layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le hβ₀ hβ₁ j i)
    (fun i _ ↦ layerFactorPlus_le_layerFactor hβ₀ hβ₁ R.θ_lt_one.le j i) le_rfl

/-- The bounds with the radii `ρ⁺` are nonnegative, for `β ∈ [0, 1]`. -/
theorem nonnegUpTo_plusBounds (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : (R.plusBounds β j).NonnegUpTo j :=
  LayerBounds.nonnegUpTo_explicit (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    (zero_le_one.trans R.one_le_CJ)
    (fun i _ ↦ layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le hβ₀ hβ₁ j i) zero_le_one

/-- The bounds with the radii `ϑρ` are nonnegative, for `β ≤ 1` and `ϑ ≥ 0`. -/
theorem nonnegUpTo_scaledBy (hβ₁ : β ≤ 1) {ϑ : ℝ} (hϑ₀ : 0 ≤ ϑ) :
    (R.scaledBy β j ϑ).NonnegUpTo j :=
  LayerBounds.nonnegUpTo_explicit (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    (zero_le_one.trans R.one_le_CJ) (fun i _ ↦ mul_nonneg hϑ₀ (layerFactor_nonneg hβ₁ j i)) hϑ₀

/-- The bounds with the radii `θρ` are nonnegative, for `β ≤ 1`. -/
theorem nonnegUpTo_scaledBounds (hβ₁ : β ≤ 1) : (R.scaledBounds β j).NonnegUpTo j :=
  nonnegUpTo_scaledBy hβ₁ R.θ_pos.le

/-- **The order of the radii**: `R ≤ R'` if the radii of `R` are at most those of `R'`, with the
same numbers `C_J` and `θ`.  The sets of the constructions grow with the radii. -/
instance : Preorder EvaluationRadii where
  le R R' := (∀ i, R.ρ₀ i ≤ R'.ρ₀ i) ∧ (∀ i, R.ρ₁ i ≤ R'.ρ₁ i) ∧ (∀ i, R.ρ₂ i ≤ R'.ρ₂ i) ∧
    R.CJ = R'.CJ ∧ R.θ = R'.θ
  le_refl _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, rfl, rfl⟩
  le_trans _ _ _ h h' := ⟨fun i ↦ (h.1 i).trans (h'.1 i), fun i ↦ (h.2.1 i).trans (h'.2.1 i),
    fun i ↦ (h.2.2.1 i).trans (h'.2.2.1 i), h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

/-- **Constant radii** `ρ̄ = (ρ̄₀, ρ̄₁, ρ̄₂)` (Core, the sets `𝔈°` before `prop:deep-membership`):
the three sequences of radii are constant. -/
def IsConstant (R : EvaluationRadii) : Prop :=
  ∀ i, R.ρ₀ i = R.ρ₀ 0 ∧ R.ρ₁ i = R.ρ₁ 0 ∧ R.ρ₂ i = R.ρ₂ 0

variable {R' : EvaluationRadii}

/-- **The bounds with the radii `ρ⁺` grow with the radii**, for `β ∈ [0, 1]`. -/
theorem plusBounds_leUpTo_of_le (h : R ≤ R') (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (R.plusBounds β j).LeUpTo j (R'.plusBounds β j) := by
  obtain ⟨h₀, h₁, -, hCJ, hθ⟩ := h
  rw [plusBounds, plusBounds, ← hCJ, ← hθ]
  exact LayerBounds.leUpTo_explicit_of_le (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ h₀ i)
    (fun i _ ↦ h₁ i) (zero_lt_one.trans_le R.one_le_CJ) le_rfl
    (fun i _ ↦ layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le hβ₀ hβ₁ j i) zero_le_one

/-- **The bounds with the radii `θρ` grow with the radii**, for `β ≤ 1`. -/
theorem scaledBounds_leUpTo_of_le (h : R ≤ R') (hβ₁ : β ≤ 1) :
    (R.scaledBounds β j).LeUpTo j (R'.scaledBounds β j) := by
  obtain ⟨h₀, h₁, -, hCJ, hθ⟩ := h
  rw [scaledBounds, scaledBounds, scaledBy, scaledBy, ← hCJ, ← hθ]
  exact LayerBounds.leUpTo_explicit_of_le (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ h₀ i)
    (fun i _ ↦ h₁ i) (zero_lt_one.trans_le R.one_le_CJ) le_rfl
    (fun i _ ↦ mul_nonneg R.θ_pos.le (layerFactor_nonneg hβ₁ j i)) R.θ_pos.le

/-- **The size `ρ_{0,i}/C_J` of the second entries of the free fields grows with the radii.** -/
theorem ρ₀_div_CJ_le_of_le (h : R ≤ R') (i : ℕ) : R.ρ₀ i / R.CJ ≤ R'.ρ₀ i / R'.CJ := by
  rw [h.2.2.2.1]
  exact div_le_div_of_nonneg_right (h.1 _) (zero_le_one.trans R'.one_le_CJ)

end EvaluationRadii

/-! ### The explicit conditions of a pair -/

section Explicit

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br β : ℝ}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {q : PairOn N X}
  {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
  {R : EvaluationRadii}

/-- **The explicit conditions with the radii `θρ` imply those with the radii `ρ⁺`** (Core
`def:evaluation-pairs`: `𝔈_j(X; θρ) ⊂ 𝔈_j(X; ρ)` on the conditions), for `β ∈ [0, 1]` and
`B_r ≥ 0`. -/
theorem IsLayerPairRep.plusBounds_of_scaledBounds
    (h : IsLayerPairRep C G βd Br Ω j (R.scaledBounds β j) q U A' F) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hBr : 0 ≤ Br) : IsLayerPairRep C G βd Br Ω j (R.plusBounds β j) q U A' F :=
  h.mono hBr (EvaluationRadii.scaledBounds_leUpTo_plusBounds hβ₀ hβ₁)

/-- **A pair satisfying explicit conditions within the bounds of `def:pair-space-layers` lies in the
space of several scales `𝔘̃^c_j(X; ρ₀, ρ₁)`** (Core `def:evaluation-pairs`: "the explicit
conditions are the conditions of the space of `def:pair-space-layers`"): for factors
`0 ≤ d_i ≤ c_{j,i}`, `ϑ ≤ 1`, `C_J ≥ 1` and nonnegative radii. -/
theorem IsLayerPairRep.mem_layerPairSpace_of_explicit [NeZero N] {P : PairSpaceParams N C G}
    {ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ} {d : ℕ → ℝ} {ϑ : ℝ}
    (h : IsLayerPairRep C G P.βd P.Br Ω j (LayerBounds.explicit ρ₀ ρ₁ CJ d ϑ) q U A' F)
    (h₀ : ∀ i ≤ j, 0 ≤ ρ₀ i) (h₁ : ∀ i ≤ j, 0 ≤ ρ₁ i) (hCJ : 1 ≤ CJ) (hd₀ : ∀ i ≤ j, 0 ≤ d i)
    (hd : ∀ i ≤ j, d i ≤ layerFactor P.β j i) (hϑ : ϑ ≤ 1) :
    q ∈ layerPairSpace P Ω j X ρ₀ ρ₁ :=
  ⟨U, A', F, h.mono P.Br_nonneg (LayerBounds.explicit_leUpTo_ofRadii h₀ h₁ hCJ hd₀ hd hϑ)⟩

/-- **A pair satisfying the explicit conditions with the radii `ρ⁺` lies in the space of several
scales `𝔘̃^c_j(X; ρ₀, ρ₁)`** (`mem_layerPairSpace_of_explicit`). -/
theorem IsLayerPairRep.mem_layerPairSpace_of_plusBounds [NeZero N] {P : PairSpaceParams N C G}
    (h : IsLayerPairRep C G P.βd P.Br Ω j (R.plusBounds P.β j) q U A' F) :
    q ∈ layerPairSpace P Ω j X R.ρ₀ R.ρ₁ :=
  h.mem_layerPairSpace_of_explicit (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    R.one_le_CJ (fun i _ ↦ layerFactorPlus_nonneg R.θ_pos.le R.θ_lt_one.le P.β_pos.le
      P.β_lt_one.le j i)
    (fun i _ ↦ layerFactorPlus_le_layerFactor P.β_pos.le P.β_lt_one.le R.θ_lt_one.le j i) le_rfl

/-- **A pair satisfying the explicit conditions with the radii `ϑρ`, `ϑ ∈ [0, 1]`, lies in the
space of several scales `𝔘̃^c_j(X; ρ₀, ρ₁)`** (`mem_layerPairSpace_of_explicit`). -/
theorem IsLayerPairRep.mem_layerPairSpace_of_scaledBy [NeZero N] {P : PairSpaceParams N C G}
    {ϑ : ℝ} (h : IsLayerPairRep C G P.βd P.Br Ω j (R.scaledBy P.β j ϑ) q U A' F) (hϑ₀ : 0 ≤ ϑ)
    (hϑ₁ : ϑ ≤ 1) : q ∈ layerPairSpace P Ω j X R.ρ₀ R.ρ₁ :=
  h.mem_layerPairSpace_of_explicit (fun i _ ↦ (R.ρ₀_pos i).le) (fun i _ ↦ (R.ρ₁_pos i).le)
    R.one_le_CJ (fun i _ ↦ mul_nonneg hϑ₀ (layerFactor_nonneg P.β_lt_one.le j i))
    (fun i _ ↦ mul_le_of_le_one_left (layerFactor_nonneg P.β_lt_one.le j i) hϑ₁) hϑ₁

/-- **The trivial pair satisfies the explicit conditions with the radii `ρ⁺`** (Core
`def:evaluation-pairs`(i)), with the real part `1`, `A' = 0` and the zero forms. -/
theorem isLayerPairRep_trivial_plusBounds (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBr : 0 ≤ Br) :
    IsLayerPairRep C G βd Br Ω j (R.plusBounds β j) (PairOn.trivial : PairOn N X) 1 0 0 :=
  isLayerPairRep_trivial hBr (EvaluationRadii.nonnegUpTo_plusBounds hβ₀ hβ₁)

/-- **The trivial pair satisfies the explicit conditions with the radii `θρ`** (Core
`def:evaluation-pairs`(i)). -/
theorem isLayerPairRep_trivial_scaledBounds (hβ₁ : β ≤ 1) (hBr : 0 ≤ Br) :
    IsLayerPairRep C G βd Br Ω j (R.scaledBounds β j) (PairOn.trivial : PairOn N X) 1 0 0 :=
  isLayerPairRep_trivial hBr (EvaluationRadii.nonnegUpTo_scaledBounds hβ₁)

end Explicit

/-! ### Gauge covariance -/

section Gauge

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {Ω : ℕ → Finset (Site C.size)} {j : ℕ}
  {X : Finset (Site C.size)} {bd : LayerBounds} {q : PairOn N X} {U : SupportField G X}
  {A' : Form1 N C.size} {F : SecondEntryForms N C.size}

/-- The bounds of Core `def:evaluation-pairs`(E3) are taken at the first site in layer `m`. -/
theorem IsLayerPairRep.isFieldOfSizeOn (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    {m : ℕ} (hm : m ≤ j) :
    IsFieldOfSizeOn C.toScales (U.extend 1).toConfig X (layerOf Ω j X m) m (bd.form m) A' :=
  ⟨h.form_le m hm, h.grad_le m hm⟩

/-- **The conditions on the layers are gauge covariant** (Core `def:evaluation-pairs`: "the
explicit conditions are invariant under a gauge transformation with values in `G` which is applied
to the pair, to its gauge field, and to the forms of (E4)"; the remark after `def:pair-space`): if
`(U, A', F)` represents `q` with the bounds `bd`, then `(U^u, Ad_u A', F^u)` represents `q^u` with
the same bounds, for a gauge transformation with values in `G` and a scale `j ≤ k`.  The scale
enters through the Hölder seminorms of the second entry, as in `IsPairSpaceRep.gauge`. -/
theorem IsLayerPairRep.gauge (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hj : j ≤ C.k)
    (u : Site C.size → G.carrier) :
    IsLayerPairRep C G βd Br Ω j bd (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
      (AdF1 (fun x ↦ (u x : GLN)) A') (F.gauge fun x ↦ (u x : GLN)) := by
  have hU := (SupportField.eqOnBondsIn_extend_gauge U u).symm
  have hX : ∀ B : CoverBox, ∀ z ∈ {z | z ∈ B.sites ∧ ofs 0 z ∈ X}, ofs 0 z ∈ X :=
    fun _ _ hz ↦ hz.2
  exact
    { eq := fun b ↦ PairOn.gauge_U_eq_expU_mul u (h.eq b)
      forms := (h.forms.gauge fun x _ ↦ (u x).2).congr hU
      J_mem := fun b ↦ GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.J_mem b)
      plaq_le := fun m hm x μ ν hμν hp hx ↦ by
        rw [plaqDev_extend_gauge_of_subset (p := (x, μ, ν)) u hp]
        exact h.plaq_le m hm x μ ν hμν hp hx
      plaq_pair_le := fun m hm x μ ν hμν hp hx ↦ by
        rw [hs_plaq_toConfig_gauge_sub_one (p := (x, μ, ν)) u hp]
        exact h.plaq_pair_le m hm x μ ν hμν hp hx
      size := fun m hm ↦ ((h.size m hm).gauge fun x _ ↦ G.unitary _ (u x).2).congr hU
        (hm.trans hj)
      box_class := fun m hm B hB ↦ (h.box_class m hm B hB).extend_gauge u (hX B)
      box_top := fun B hB hΩ ↦ (h.box_top B hB hΩ).extend_gauge u (hX B)
      form_mem := fun b hb ↦ GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (h.form_mem b hb)
      form_le := fun _ hm ↦ ((h.isFieldOfSizeOn hm).gauge u).A_le
      grad_le := fun _ hm ↦ ((h.isFieldOfSizeOn hm).gauge u).grad_le }

/-- **A pair and its transform satisfy the conditions on the layers together** (Core
`def:evaluation-pairs`: "a pair and such a transform of it satisfy them together"), for a gauge
transformation with values in `G` and a scale `j ≤ k`. -/
theorem isLayerPairRep_gauge_iff (hj : j ≤ C.k) (u : Site C.size → G.carrier) :
    IsLayerPairRep C G βd Br Ω j bd (q.gauge fun x ↦ (u x : GLN)) (U.gauge u)
        (AdF1 (fun x ↦ (u x : GLN)) A') (F.gauge fun x ↦ (u x : GLN)) ↔
      IsLayerPairRep C G βd Br Ω j bd q U A' F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.gauge hj u⟩
  have e : ((fun x ↦ ((u⁻¹ x : G.carrier) : GLN)) * fun x ↦ (u x : GLN)) = 1 := by
    funext x
    simp
  have eA : AdF1 (fun x ↦ ((u⁻¹ x : G.carrier) : GLN)) (AdF1 (fun x ↦ (u x : GLN)) A') = A' := by
    funext μ x
    simp only [AdF1, ← Ad_mul]
    rw [show ((u⁻¹ x : G.carrier) : GLN) * (u x : GLN) = 1 from congrFun e x]
    simp [Ad]
  have := h.gauge hj u⁻¹
  rwa [PairOn.gauge_gauge, SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one,
    SecondEntryForms.gauge_gauge, e, PairOn.gauge_one, SecondEntryForms.gauge_one, eA] at this

/-- **The transform of a pair by a gauge transformation with values in `G` on `X` satisfies the
conditions on the layers** with the same bounds (Core `def:evaluation-pairs`, the remark after
`def:pair-space`; `PairOn.gauge_of_forall_gauge`). -/
theorem IsLayerPairRep.exists_gauge (h : IsLayerPairRep C G βd Br Ω j bd q U A' F)
    (hj : j ≤ C.k) {u : Site C.size → GLN} (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    ∃ (U' : SupportField G X) (A'' : Form1 N C.size) (F' : SecondEntryForms N C.size),
      IsLayerPairRep C G βd Br Ω j bd (q.gauge u) U' A'' F' :=
  PairOn.gauge_of_forall_gauge
    (P := fun q' ↦ ∃ U' A'' F', IsLayerPairRep C G βd Br Ω j bd q' U' A'' F')
    (fun w ↦ ⟨_, _, _, h.gauge hj w⟩) hu

variable [NeZero N] {P : PairSpaceParams N C G} in
/-- **The space of several scales is invariant under the gauge transformations with values in `G`
on `X`** (Core `def:pair-space-layers`, with the remark after `def:pair-space`), for `j ≤ k`. -/
theorem PairOn.gauge_mem_layerPairSpace {α₀ α₁ : ℕ → ℝ} (hq : q ∈ layerPairSpace P Ω j X α₀ α₁)
    (hj : j ≤ C.k) {u : Site C.size → GLN} (hu : ∀ x ∈ X, u x ∈ G.carrier) :
    q.gauge u ∈ layerPairSpace P Ω j X α₀ α₁ :=
  let ⟨_, _, _, h⟩ := hq
  h.exists_gauge hj hu

end Gauge

end WilsonLoop

end CoreLean
