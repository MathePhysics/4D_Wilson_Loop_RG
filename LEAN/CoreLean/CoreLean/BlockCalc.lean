/-
The block bounds of BALABAN_CORE.tex (`def:block-bounds`) and their composition (`lem:composition`), in abstract form:
the points of `𝐁` form a finite type `β` with the spacing `a(y) = a_{j(y)} > 0` and the weighted distance `d`; the
objects of each kind carry block norms `[·]_y`.

* `BB T nrm₁ nrm₂ Xo Xi b p δ`: `T` has the block bound `(b, p, δ)` from `Xi` to `Xo`: `[Tf]_y = 0` for `y ∉ Xo`, and
  `[Tf]_y ≤ b a(y)^p Σ_{y' ∈ Xi} e^{-δd(y, y')}[f]_{y'}` for `y ∈ Xo` (the core's bound in `X` is `Xo = Xi = X`);
* `zpow_ratio_le`: `a(z)^p ≤ L^{|p|}a(y)^p e^{|p|εd(y, z)}` from `a(z)^{±1} ≤ La(y)^{±1}e^{εd(y, z)}` (`pow_sc_le_dF`);
* `BBon … Ys`: the block bound for the inputs `f` with `[f]_y = 0` outside `Ys` (a left factor bounded only on the
  functions supported near a cube, such as `χ_□Q'(G'^2 - G'^2_□)Q'^*`, `lem:domain-difference`(iii)); `BBon_of_BB`;
* `BB_comp_on`: `lem:composition` for two factors, the left one bounded on the inputs supported in `X₂`, the outputs
  of the right one: `T₁T₂` has the block bound `(cL^{|p₂|}b₁b₂, p₁ + p₂, (1 - α)δ)` from `Xi₂` to `Xo₁` when
  `|p₂|ε ≤ αδ/2` and `Σ_z e^{-(αδ/2)d(y, z)} ≤ c`;
* `BB_comp`: the unrestricted case.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace BlockCalc

variable {β : Type*} [Fintype β] [DecidableEq β] {V₁ V₂ V₃ : Type*}

/-- **The block bound `(b, p, δ)` from `Xi` to `Xo`** (`def:block-bounds`). -/
def BB (a : β → ℝ) (d : β → β → ℝ) (T : V₁ → V₂) (nrm₁ : V₁ → β → ℝ) (nrm₂ : V₂ → β → ℝ) (Xo Xi : Finset β)
    (b : ℝ) (p : ℤ) (δ : ℝ) : Prop :=
  ∀ f y, (y ∉ Xo → nrm₂ (T f) y = 0) ∧
    (y ∈ Xo → nrm₂ (T f) y ≤ b * a y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y')

/-- **The ratio of the spacings to an integer power.** -/
lemma zpow_ratio_le {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z) {L ε : ℝ}
    (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z)) (p : ℤ) (y z : β) :
    a z ^ p ≤ L ^ p.natAbs * a y ^ p * Real.exp (p.natAbs * ε * d y z) := by
  rcases Int.eq_nat_or_neg p with ⟨n, rfl | rfl⟩
  · have hn : (n : ℤ).natAbs = n := by simp
    rw [zpow_natCast, zpow_natCast, hn]
    have h := pow_le_pow_left₀ (ha z).le (hup y z) n
    calc a z ^ n ≤ (L * a y * Real.exp (ε * d y z)) ^ n := h
      _ = L ^ n * a y ^ n * Real.exp (n * ε * d y z) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
  · have hn : (-(n : ℤ)).natAbs = n := by simp
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, hn, ← inv_pow, ← inv_pow]
    have h := pow_le_pow_left₀ (inv_pos.2 (ha z)).le (hdn y z) n
    calc (a z)⁻¹ ^ n ≤ (L * (a y)⁻¹ * Real.exp (ε * d y z)) ^ n := h
      _ = L ^ n * (a y)⁻¹ ^ n * Real.exp (n * ε * d y z) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- **The block bound `(b, p, δ)` from `Xi` to `Xo` on the inputs supported in `Ys`.** -/
def BBon (a : β → ℝ) (d : β → β → ℝ) (T : V₁ → V₂) (nrm₁ : V₁ → β → ℝ) (nrm₂ : V₂ → β → ℝ) (Xo Xi Ys : Finset β)
    (b : ℝ) (p : ℤ) (δ : ℝ) : Prop :=
  ∀ f, (∀ y', y' ∉ Ys → nrm₁ f y' = 0) → ∀ y, (y ∉ Xo → nrm₂ (T f) y = 0) ∧
    (y ∈ Xo → nrm₂ (T f) y ≤ b * a y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y')

omit [Fintype β] [DecidableEq β] in
/-- A block bound holds on the inputs supported in any set. -/
lemma BBon_of_BB {a : β → ℝ} {d : β → β → ℝ} {T : V₁ → V₂} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    {Xo Xi : Finset β} {b δ : ℝ} {p : ℤ} (h : BB a d T nrm₁ nrm₂ Xo Xi b p δ) (Ys : Finset β) :
    BBon a d T nrm₁ nrm₂ Xo Xi Ys b p δ := fun f _ y => h f y

/-- **`lem:composition` with a left factor bounded on the inputs supported in `X₂`** (the outputs of the right
factor). -/
theorem BB_comp_on {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z))
    {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} {nrm₃ : V₃ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y)
    (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    {T₁ : V₂ → V₃} {T₂ : V₁ → V₂} {X₁ Y₁ X₂ Y₂ : Finset β} {b₁ b₂ δ α c : ℝ} {p₁ p₂ : ℤ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hεp : p₂.natAbs * ε ≤ α * δ / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * δ / 2 * d y z)) ≤ c)
    (h₁ : BBon a d T₁ nrm₂ nrm₃ X₁ Y₁ X₂ b₁ p₁ δ) (h₂ : BB a d T₂ nrm₁ nrm₂ X₂ Y₂ b₂ p₂ δ) :
    BB a d (T₁ ∘ T₂) nrm₁ nrm₃ X₁ Y₂ (c * L ^ p₂.natAbs * (b₁ * b₂)) (p₁ + p₂) ((1 - α) * δ) := by
  intro f y
  have hsupp : ∀ z, z ∉ X₂ → nrm₂ (T₂ f) z = 0 := fun z hz => (h₂ f z).1 hz
  refine ⟨fun hy => (h₁ (T₂ f) hsupp y).1 hy, fun hy => ?_⟩
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hLp : 0 ≤ L ^ p₂.natAbs := by positivity
  set S := ∑ y' ∈ Y₂, Real.exp (-((1 - α) * δ * d y y')) * nrm₁ f y' with hS
  -- the first factor
  refine ((h₁ (T₂ f) hsupp y).2 hy).trans ?_
  -- the second factor at the points of `X₁ ∩ X₂`
  have hz : ∀ z ∈ Y₁, Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z ≤
      b₂ * (L ^ p₂.natAbs * a y ^ p₂) * Real.exp (-(α * δ / 2 * d y z)) *
        ∑ y' ∈ Y₂, Real.exp (-((1 - α) * δ * d y y')) * nrm₁ f y' := by
    intro z _
    by_cases hz2 : z ∈ X₂
    · have h2 := (h₂ f z).2 hz2
      have hr := zpow_ratio_le ha hd hL hε hup hdn p₂ y z
      have hay : 0 < a y ^ p₂ := zpow_pos (ha y) _
      calc Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z
          ≤ Real.exp (-(δ * d y z)) * (b₂ * a z ^ p₂ *
            ∑ y' ∈ Y₂, Real.exp (-(δ * d z y')) * nrm₁ f y') :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Real.exp (-(δ * d y z)) * (b₂ * (L ^ p₂.natAbs * a y ^ p₂ * Real.exp (p₂.natAbs * ε * d y z)) *
            ∑ y' ∈ Y₂, Real.exp (-(δ * d z y')) * nrm₁ f y') := by
            gcongr
            exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
        _ = b₂ * (L ^ p₂.natAbs * a y ^ p₂) * ∑ y' ∈ Y₂,
            (Real.exp (-(δ * d y z)) * Real.exp (p₂.natAbs * ε * d y z) * Real.exp (-(δ * d z y'))) * nrm₁ f y' := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => by ring
        _ ≤ b₂ * (L ^ p₂.natAbs * a y ^ p₂) * ∑ y' ∈ Y₂,
            (Real.exp (-(α * δ / 2 * d y z)) * Real.exp (-((1 - α) * δ * d y y'))) * nrm₁ f y' := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (hn₁ _ _)
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have t := hd_tri y z y'
            have h1 := hd y z
            have h2 := hd z y'
            have e1 : p₂.natAbs * ε * d y z ≤ α * δ / 2 * d y z := mul_le_mul_of_nonneg_right hεp h1
            have e2 : (1 - α) * δ * d y y' ≤ (1 - α) * δ * (d y z + d z y') :=
              mul_le_mul_of_nonneg_left t (by nlinarith)
            have h3 : 0 ≤ α * δ * d z y' := by positivity
            linarith
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => by ring
    · rw [(h₂ f z).1 hz2, mul_zero]
      have : 0 ≤ ∑ y' ∈ Y₂, Real.exp (-((1 - α) * δ * d y y')) * nrm₁ f y' :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
      have : 0 ≤ a y ^ p₂ := (zpow_pos (ha y) _).le
      positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
  have hay1 : 0 < a y ^ p₁ := zpow_pos (ha y) _
  calc b₁ * a y ^ p₁ * ∑ z ∈ Y₁, Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z
      ≤ b₁ * a y ^ p₁ * ∑ z ∈ Y₁, b₂ * (L ^ p₂.natAbs * a y ^ p₂) * Real.exp (-(α * δ / 2 * d y z)) * S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hz) (by positivity)
    _ = b₁ * a y ^ p₁ * (b₂ * (L ^ p₂.natAbs * a y ^ p₂) * S) * ∑ z ∈ Y₁, Real.exp (-(α * δ / 2 * d y z)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ ≤ b₁ * a y ^ p₁ * (b₂ * (L ^ p₂.natAbs * a y ^ p₂) * S) * c := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le).trans (hsum y)) ?_
        have : 0 ≤ a y ^ p₂ := (zpow_pos (ha y) _).le
        positivity
    _ = c * L ^ p₂.natAbs * (b₁ * b₂) * a y ^ (p₁ + p₂) * S := by
        rw [zpow_add₀ (ha y).ne']; ring

/-- **`lem:composition` for two factors.** -/
theorem BB_comp {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z))
    {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} {nrm₃ : V₃ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y)
    (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    {T₁ : V₂ → V₃} {T₂ : V₁ → V₂} {X₁ Y₁ X₂ Y₂ : Finset β} {b₁ b₂ δ α c : ℝ} {p₁ p₂ : ℤ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hεp : p₂.natAbs * ε ≤ α * δ / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * δ / 2 * d y z)) ≤ c)
    (h₁ : BB a d T₁ nrm₂ nrm₃ X₁ Y₁ b₁ p₁ δ) (h₂ : BB a d T₂ nrm₁ nrm₂ X₂ Y₂ b₂ p₂ δ) :
    BB a d (T₁ ∘ T₂) nrm₁ nrm₃ X₁ Y₂ (c * L ^ p₂.natAbs * (b₁ * b₂)) (p₁ + p₂) ((1 - α) * δ) :=
  BB_comp_on ha hd hd_tri hL hε hup hdn hn₁ hn₂ hb₁ hb₂ hδ hα0 hα1 hεp hsum (BBon_of_BB h₁ X₂) h₂

end BlockCalc
end CoreLean

end
