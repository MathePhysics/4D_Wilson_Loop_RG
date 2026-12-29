module

public import CoreLean.WilsonLoop.Core.TorusMovedBackground

/-!
# A smaller rate and larger constants in the background field — `thm:background-field`(iv)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`) states the background
field "with smaller numbers `a^v_1` and `δ₂` in `thm:minimiser` and `prop:linearising` if
necessary": the rate `δ₂` of the decay `e^{-δ₂ d(y, c'_-)}` of the derivative of the fluctuation in
`eq:background-derivative` may be lowered at will, since `d ≥ 0` and the constants `B₆`, `B'_6` are
nonnegative, so that a smaller rate gives a larger right side.  The constants `B₆`, `B'_6` of
`eq:background-bounds` and `eq:background-derivative` bound from above, and may be raised at will.
This file records both, for the three forms of the statement: the derivative bounds of upstream
(`RetainedVariational.RetainedBackgroundDerivativeBounds`), the background field on a polydisc
(`RetainedVariational.IsBackgroundFieldOn`) and the theorem on the torus at the numbers `Kd`
(`BackgroundFieldNumbers.IsTorusBackgroundField`).  The constant `B₆` is raised to that of
`prop:comparison` in `Core/ComparisonRate.lean`, so that the two results have one `B₆`.

## Main definitions

* `CoreLean.WilsonLoop.BackgroundFieldNumbers.withB₆δ₂`,
  `CoreLean.WilsonLoop.BackgroundFieldNumbers.withδ₂`: the numbers `Kd` with the constant `B₆` and
  the rate `δ₂` replaced by others.

## Main statements

* `CoreLean.RetainedVariational.RetainedBackgroundDerivativeBounds.mono`,
  `CoreLean.RetainedVariational.IsBackgroundFieldOn.mono`: the bounds and the background field at
  every smaller rate and all larger constants; `mono_δ₂`: at a smaller rate.
* `CoreLean.WilsonLoop.BackgroundFieldNumbers.IsTorusBackgroundField.withB₆δ₂`,
  `IsTorusBackgroundField.mono_δ₂`: the theorem on the torus at the numbers `Kd` with a larger `B₆`
  and a smaller rate.

## References

* Core, `thm:background-field`(iv), `eq:background-bounds`, `eq:background-derivative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex

variable {N : ℕ} {G : GaugeGroup N}

/-- **The derivative bounds at a smaller rate and larger constants** (Core,
`eq:background-derivative`): the bounds of `thm:background-field`(iv) with the decay
`e^{-δ₂ d(y, c'_-)}` and the constants `B₆`, `B'_6` hold with `e^{-δ'₂ d(y, c'_-)}` for every
`δ'₂ ≤ δ₂` and with all larger constants, since the weighted distance is nonnegative and so are the
constants and the size `b` of the direction. -/
theorem RetainedBackgroundDerivativeBounds.mono [NeZero N] {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {c : LBond S} {δ₂ δ₂' βb B₆ B₆' C₆ C₆' b : ℝ}
    {K : Form1 N (SequenceAverages.N0 S)}
    (h : RetainedBackgroundDerivativeBounds U c δ₂ βb B₆ B₆' b K) (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆')
    (hb : 0 ≤ b) (hδ : δ₂' ≤ δ₂) (hC₆ : B₆ ≤ C₆) (hC₆' : B₆' ≤ C₆') :
    RetainedBackgroundDerivativeBounds U c δ₂' βb C₆ C₆' b K := by
  intro y
  have hC₆0 := hB₆.trans hC₆
  have hC₆0' := hB₆'.trans hC₆'
  have he : Real.exp (-δ₂ * S.dF y.val (SequenceAverages.crd S 0 c.val.2.1)) ≤
      Real.exp (-δ₂' * S.dF y.val (SequenceAverages.crd S 0 c.val.2.1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (S.dF_nonneg _ _))
  obtain ⟨h₁, h₂⟩ := h y
  refine ⟨fun x hx ↦ ?_, fun ζ hζ β hβ hβb ↦ (h₂ ζ hζ β hβ hβb).trans ?_⟩
  · have hmono : B₆ * Real.exp (-δ₂ * S.dF y.val (SequenceAverages.crd S 0 c.val.2.1)) * b ≤
        C₆ * Real.exp (-δ₂' * S.dF y.val (SequenceAverages.crd S 0 c.val.2.1)) * b := by
      gcongr
    exact ⟨(h₁ x hx).1.trans hmono, (h₁ x hx).2.trans hmono⟩
  · have := add_nonneg (Transports.holderNorm_nonneg (L := S.L)
      (j := S.toDomSeq.sc y.val) (U := RelativeAverage.oneC) (β := β)
      (f := fun (_ : Unit) x ↦ ((ζ x : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) (norm_nonneg ζ)
    gcongr

/-- **The derivative bounds at a smaller rate** (Core, `eq:background-derivative`): the case of
`RetainedBackgroundDerivativeBounds.mono` with the same constants. -/
theorem RetainedBackgroundDerivativeBounds.mono_δ₂ [NeZero N] {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {c : LBond S} {δ₂ δ₂' βb B₆ B₆' b : ℝ}
    {K : Form1 N (SequenceAverages.N0 S)}
    (h : RetainedBackgroundDerivativeBounds U c δ₂ βb B₆ B₆' b K) (hB₆ : 0 ≤ B₆) (hB₆' : 0 ≤ B₆')
    (hb : 0 ≤ b) (hδ : δ₂' ≤ δ₂) :
    RetainedBackgroundDerivativeBounds U c δ₂' βb B₆ B₆' b K :=
  h.mono hB₆ hB₆' hb hδ le_rfl le_rfl

variable [NeZero N] {S : SeqDom} {hG : G.LieInput} {aV0 r ε' B₃ B₆ B₆' C₆ C₆' δ₂ δ₂' βb : ℝ}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ : Config N (SequenceAverages.N0 S)}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {w : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **A background field at a smaller rate and larger constants** (Core, `thm:background-field`,
"with a smaller `δ₂` if necessary"): a background field on a polydisc with the rate `δ₂` and the
constants `B₆`, `B'_6` of `eq:background-bounds` and `eq:background-derivative` is one with every
smaller rate and all larger constants, for nonnegative `B₆`, `B'_6`; no other property reads
them. -/
theorem IsBackgroundFieldOn.mono
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w) (hB₆ : 0 ≤ B₆)
    (hB₆' : 0 ≤ B₆') (hδ : δ₂' ≤ δ₂) (hC₆ : B₆ ≤ C₆) (hC₆' : B₆' ≤ C₆') :
    IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ C₆ C₆' δ₂' βb φ w :=
  { h with
    toIsBoundedLandauFamilyOn := h.toIsBoundedLandauFamilyOn.mono le_rfl hC₆
    derivativeBounds := fun B hB c' ΔB hΔB hc' ↦
      (h.derivativeBounds B hB c' ΔB hΔB hc').mono hB₆ hB₆' (norm_nonneg _) hδ hC₆ hC₆' }

/-- **A background field at a smaller rate** (Core, `thm:background-field`, "with a smaller `δ₂` if
necessary"): the case of `IsBackgroundFieldOn.mono` with the same constants. -/
theorem IsBackgroundFieldOn.mono_δ₂
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w) (hB₆ : 0 ≤ B₆)
    (hB₆' : 0 ≤ B₆') (hδ : δ₂' ≤ δ₂) :
    IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂' βb φ w :=
  h.mono hB₆ hB₆' hδ le_rfl le_rfl

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

namespace BackgroundFieldNumbers

/-- **The numbers `Kd` with another constant `B₆` and another rate** (Core, `thm:background-field`,
whose numbers may be taken larger, and whose rate may be taken smaller, "with a smaller `δ₂` if
necessary"): the numbers `C_d`, `C'_d`, `C_cf`, `B'_6` of `Kd` with the constant `B₆` replaced by
`B ≥ 0` and the rate `δ₂` by `δ > 0`.  For `B ≥ Kd.B₆` and `δ ≤ Kd.δ₂` the theorem holds with them
where it holds with `Kd` (`IsTorusBackgroundField.withB₆δ₂`). -/
def withB₆δ₂ (Kd : BackgroundFieldNumbers) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) :
    BackgroundFieldNumbers :=
  { Kd with B₆ := B, B₆_nonneg := hB, δ₂ := δ, δ₂_pos := hδ }

/-- **The numbers `Kd` with another rate** (Core, `thm:background-field`, "with a smaller `δ₂` if
necessary"): the numbers `C_d`, `C'_d`, `C_cf`, `B₆`, `B'_6` of `Kd` with the rate `δ₂` replaced by
`δ > 0`.  For `δ ≤ Kd.δ₂` the theorem holds with them where it holds with `Kd`
(`IsTorusBackgroundField.mono_δ₂`). -/
def withδ₂ (Kd : BackgroundFieldNumbers) (δ : ℝ) (hδ : 0 < δ) : BackgroundFieldNumbers :=
  Kd.withB₆δ₂ Kd.B₆ δ Kd.B₆_nonneg hδ

variable (Kd : BackgroundFieldNumbers) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)

@[simp] theorem withB₆δ₂_Cd : (Kd.withB₆δ₂ B δ hB hδ).Cd = Kd.Cd := rfl

@[simp] theorem withB₆δ₂_Cd' : (Kd.withB₆δ₂ B δ hB hδ).Cd' = Kd.Cd' := rfl

@[simp] theorem withB₆δ₂_Ccf : (Kd.withB₆δ₂ B δ hB hδ).Ccf = Kd.Ccf := rfl

@[simp] theorem withB₆δ₂_B₆ : (Kd.withB₆δ₂ B δ hB hδ).B₆ = B := rfl

@[simp] theorem withB₆δ₂_B₆' : (Kd.withB₆δ₂ B δ hB hδ).B₆' = Kd.B₆' := rfl

@[simp] theorem withB₆δ₂_δ₂ : (Kd.withB₆δ₂ B δ hB hδ).δ₂ = δ := rfl

/-- Replacing the constant and the rate by their own values gives the numbers back. -/
@[simp] theorem withB₆δ₂_self : Kd.withB₆δ₂ Kd.B₆ Kd.δ₂ Kd.B₆_nonneg Kd.δ₂_pos = Kd := rfl

@[simp] theorem withδ₂_Cd : (Kd.withδ₂ δ hδ).Cd = Kd.Cd := rfl

@[simp] theorem withδ₂_Cd' : (Kd.withδ₂ δ hδ).Cd' = Kd.Cd' := rfl

@[simp] theorem withδ₂_Ccf : (Kd.withδ₂ δ hδ).Ccf = Kd.Ccf := rfl

@[simp] theorem withδ₂_B₆ : (Kd.withδ₂ δ hδ).B₆ = Kd.B₆ := rfl

@[simp] theorem withδ₂_B₆' : (Kd.withδ₂ δ hδ).B₆' = Kd.B₆' := rfl

@[simp] theorem withδ₂_δ₂ : (Kd.withδ₂ δ hδ).δ₂ = δ := rfl

/-- Replacing the rate by its own value gives the numbers back. -/
@[simp] theorem withδ₂_self : Kd.withδ₂ Kd.δ₂ Kd.δ₂_pos = Kd := rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {L : ℕ}

/-- **`thm:background-field` on the torus at a larger constant `B₆` and a smaller rate** (Core,
`thm:background-field`, "with a smaller `δ₂` if necessary"): if the theorem holds on the torus with
the numbers `Kd` (`IsTorusBackgroundField`), it holds with the numbers `Kd` with every larger
constant `B ≥ B₆` and every smaller rate `δ ∈ (0, δ₂]` (`withB₆δ₂`), with the same block size `M_c`,
the same `a'_0`, `B'_3` and thresholds (`RetainedVariational.IsBackgroundFieldOn.mono`). -/
theorem IsTorusBackgroundField.withB₆δ₂ {βb : ℝ} {Kd : BackgroundFieldNumbers} {Mc : ℕ}
    (h : Kd.IsTorusBackgroundField hG L βb Mc) (hB : Kd.B₆ ≤ B) (hδ : 0 < δ) (hδ₂ : δ ≤ Kd.δ₂) :
    (Kd.withB₆δ₂ B δ (Kd.B₆_nonneg.trans hB) hδ).IsTorusBackgroundField hG L βb Mc := by
  obtain ⟨aV0, haV0, B₃', hB₃', h⟩ := h
  refine ⟨aV0, haV0, B₃', hB₃', fun {r} hr {K} hK ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := h hr hK
  refine ⟨c, hc, fun {S e he R} _ D hfit hMc hR {V ε} hε hV {U} hU {ρ} hρ0 hρ ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, φ, w, hφ⟩ := h D hfit hMc hR hε hV hU hρ0 hρ
  exact ⟨h₁, h₂, h₃, h₄, h₅, φ, w, hφ.mono Kd.B₆_nonneg Kd.B₆'_nonneg hδ₂ hB le_rfl⟩

/-- **`thm:background-field` on the torus at a smaller rate** (Core, `thm:background-field`, "with
a smaller `δ₂` if necessary"): if the theorem holds on the torus with the numbers `Kd`
(`IsTorusBackgroundField`), it holds with the numbers `Kd` with every smaller rate `δ ∈ (0, δ₂]`
(`withδ₂`); the case `B = B₆` of `IsTorusBackgroundField.withB₆δ₂`. -/
theorem IsTorusBackgroundField.mono_δ₂ {βb : ℝ} {Kd : BackgroundFieldNumbers} {Mc : ℕ}
    (h : Kd.IsTorusBackgroundField hG L βb Mc) (hδ : 0 < δ) (hδ₂ : δ ≤ Kd.δ₂) :
    (Kd.withδ₂ δ hδ).IsTorusBackgroundField hG L βb Mc :=
  h.withB₆δ₂ le_rfl hδ hδ₂

end BackgroundFieldNumbers

end CoreLean.WilsonLoop
