module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.DifferentiableOnNormingFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.HolomorphicDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedReadings

/-!
# The interpolation distance of a derivative of a pair of readings

The tests `𝓣` of a reading are parametrised by one distinguished complex variable `z`, on the disc
of radius `r`, and by the other arguments `p ∈ P`, through a map `φ : ℂ → P → 𝓣`.  The slices
`S g z = g (φ z ·)` of a bounded reading are bounded functions of `p`, holomorphic in `z` as soon as
each `z ↦ g (φ z p)` is.  The estimate `interpDist_iteratedDeriv_le` then bounds the distance of the
derivative in `z`, which is again a pair of readings in the other arguments.  The real paired
readings are used at real points of the distinguished variable only.

## Main definitions

* `IsHolomorphicSlicing φ r S`: the linear map `S` takes a reading `g` to its slices
  `z ↦ g (φ z ·)`, `|z| < r`, and these are holomorphic in `z`.

## Main statements

* `lp.continuous_oscSeminorm`: the oscillation is a continuous seminorm.
* `lp.isNormingFamily_evalCLM`: the evaluations norm a space of bounded functions.
* `IsHolomorphicSlicing.exists_of_forall_mem`: such a map exists if the slices are holomorphic and
  in the space of readings of the other arguments.
* `IsHolomorphicSlicing.differentiableOn`, `IsHolomorphicSlicing.iteratedDeriv_apply`: the slices
  are holomorphic with values in the readings, and their derivatives are the pointwise ones.
* `pairedDist_iteratedDeriv_le`, `pairedDist_iteratedDeriv_le_of_le_half`: the `k`-th derivative at
  a real point costs `C_k r^{-k}` in the interpolation distance.

## Implementation notes

In Mathlib the file would stand in `Mathlib/Analysis/Interpolation/`, after that of `pairedDist`;
the two statements on `lp` belong with `lp.oscSeminorm` and `IsNormingFamily`.

## References

Supplement, "Choice of radii" and `eq:interpolation-distance`.
-/

@[expose] public section

open Metric Set

open Polynomial.Chebyshev (derivConst derivSum)

open scoped ENNReal

/-- The oscillation over a set of pairs is continuous, since it is at most twice the norm. -/
theorem lp.continuous_oscSeminorm {𝕜 P E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Q : Set (P × P)) :
    Continuous (oscSeminorm 𝕜 Q : Seminorm 𝕜 (lp (fun _ : P ↦ E) ∞)) :=
  Seminorm.continuous_of_le (q := (2 : NNReal) • normSeminorm 𝕜 _)
    (continuous_const.mul continuous_norm) fun f ↦ oscSeminorm_le_two_mul_norm f

/-- The evaluations at the points norm every space of bounded functions. -/
theorem lp.isNormingFamily_evalCLM {𝕜 P E : Type*} [NontriviallyNormedField 𝕜] [Nonempty P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (V : Submodule 𝕜 (lp (fun _ : P ↦ E) ∞)) :
    IsNormingFamily fun p : P ↦ (lp.evalCLM 𝕜 (fun _ : P ↦ E) ∞ p).comp V.subtypeL :=
  fun _ _ h ↦ lp.norm_le_of_forall_le' _ h

variable {𝓣 P E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Submodule ℂ (lp (fun _ : 𝓣 ↦ E) ∞)} {V' : Submodule ℂ (lp (fun _ : P ↦ E) ∞)}
  {Q : Set (𝓣 × 𝓣)} {Q' : Set (P × P)} {φ : ℂ → P → 𝓣} {S : V →ₗ[ℂ] ℂ → V'} {θ r : ℝ}

/-- **The slices of the readings in one complex variable**: the map `S` takes `g ∈ V` to its slices
`z ↦ g (φ z ·)` in `V'`, for `|z| < r`, and every `z ↦ g (φ z p)` is holomorphic there. -/
structure IsHolomorphicSlicing (φ : ℂ → P → 𝓣) (r : ℝ) (S : V →ₗ[ℂ] ℂ → V') : Prop where
  apply_eq : ∀ g : V, ∀ z ∈ ball 0 r, ∀ p,
    (S g z : lp (fun _ : P ↦ E) ∞) p = (g : lp (fun _ : 𝓣 ↦ E) ∞) (φ z p)
  differentiableOn_apply : ∀ g : V, ∀ p,
    DifferentiableOn ℂ (fun z ↦ (g : lp (fun _ : 𝓣 ↦ E) ∞) (φ z p)) (ball 0 r)

/-- The slices exist as a linear map as soon as they are holomorphic and belong to `V'`. -/
theorem IsHolomorphicSlicing.exists_of_forall_mem
    (hV : ∀ g ∈ V, ∀ z ∈ ball 0 r, ∃ h ∈ V', ∀ p, h p = g (φ z p))
    (hhol : ∀ g : V, ∀ p, DifferentiableOn ℂ (fun z ↦ (g : lp (fun _ : 𝓣 ↦ E) ∞) (φ z p))
      (ball 0 r)) :
    ∃ S : V →ₗ[ℂ] ℂ → V', IsHolomorphicSlicing φ r S := by
  classical
  have hex (g : V) (z : ℂ) : ∃ h : V', ∀ p, (h : lp (fun _ : P ↦ E) ∞) p =
      if z ∈ ball 0 r then (g : lp (fun _ : 𝓣 ↦ E) ∞) (φ z p) else 0 := by
    by_cases hz : z ∈ ball 0 r
    · obtain ⟨h, hh, hp⟩ := hV g g.2 z hz
      exact ⟨⟨h, hh⟩, fun p ↦ by rw [ite_eq_left hz]; exact hp p⟩
    · exact ⟨0, fun p ↦ by rw [ite_eq_right hz]; rfl⟩
  choose s hs using hex
  refine ⟨⟨⟨s, fun g₁ g₂ ↦ ?_⟩, fun c g ↦ ?_⟩,
    fun g z hz p ↦ (hs g z p).trans (ite_eq_left hz), hhol⟩
  all_goals
    ext z p
    by_cases hz : z ∈ ball 0 r <;> simp [hs, hz]

namespace IsHolomorphicSlicing

/-- A slice is bounded by the reading. -/
theorem norm_le (hS : IsHolomorphicSlicing φ r S) (g : V) (z : ℂ) (hz : z ∈ ball 0 r) :
    ‖S g z‖ ≤ ‖g‖ :=
  lp.norm_le_of_forall_le (norm_nonneg g) fun p ↦
    (congrArg norm (hS.apply_eq g z hz p)).trans_le
      (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)

/-- At a point `z` of the disc where `φ z` maps the pairs `Q'` into `Q`, a slice does not increase
the oscillation over the pairs. -/
theorem oscSeminorm_le (hS : IsHolomorphicSlicing φ r S) {z : ℂ} (hz : z ∈ ball 0 r)
    (hQ : ∀ p p', (p, p') ∈ Q' → (φ z p, φ z p') ∈ Q) (g : V) :
    pairedOsc V' Q' (S g z) ≤ pairedOsc V Q g := by
  refine (pairedOsc_le_iff (apply_nonneg _ _)).2 fun p p' h ↦ ?_
  rw [hS.apply_eq g z hz, hS.apply_eq g z hz]
  exact norm_sub_le_pairedOsc (hQ p p' h) g

variable [CompleteSpace E] [CompleteSpace V']

/-- **The slices of a reading are holomorphic** with values in the readings of the other
arguments. -/
protected theorem differentiableOn (hS : IsHolomorphicSlicing φ r S) (g : V) :
    DifferentiableOn ℂ (S g) (ball 0 r) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have : S g = fun _ ↦ 0 := by
      ext z p
      exact hP.elim p
    rw [this]
    exact differentiableOn_const 0
  · exact (lp.isNormingFamily_evalCLM V').differentiableOn (C := ‖g‖) isOpen_ball
      (fun p ↦ (hS.differentiableOn_apply g p).congr fun z hz ↦ hS.apply_eq g z hz p)
      fun z hz p ↦ (congrArg norm (hS.apply_eq g z hz p)).trans_le
        (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)

/-- The derivatives of the slices are the pointwise derivatives of the reading. -/
theorem iteratedDeriv_apply (hS : IsHolomorphicSlicing φ r S) (g : V) (k : ℕ) {z : ℂ}
    (hz : z ∈ ball 0 r) (p : P) :
    ((iteratedDeriv k (S g) z : V') : lp (fun _ : P ↦ E) ∞) p =
      iteratedDeriv k (fun z ↦ (g : lp (fun _ : 𝓣 ↦ E) ∞) (φ z p)) z := by
  refine (((lp.evalCLM ℂ (fun _ : P ↦ E) ∞ p).comp V'.subtypeL).iteratedDeriv_comp_left
    (((hS.differentiableOn g).contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds hz))).symm.trans ?_
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hS.apply_eq g w hw p

end IsHolomorphicSlicing

variable [CompleteSpace E] [CompleteSpace V']

/-- **The interpolation distance of a derivative of a pair of readings** (Supplement, "Choice of
radii"): `interpDist_iteratedDeriv_le` for the slices of a reading.  The pairs `Q'` of the other
arguments give pairs in `Q` at the real points `|x| ≤ δ` of the distinguished variable. -/
theorem pairedDist_iteratedDeriv_le (hS : IsHolomorphicSlicing φ r S) {δ ρ : ℝ} (hδ : 0 < δ)
    (hρ : 1 < ρ) (hr : δ * ((ρ + ρ⁻¹) / 2) < r)
    (hQ : ∀ x : ℝ, |x| ≤ δ → ∀ p p', (p, p') ∈ Q' → (φ x p, φ x p') ∈ Q)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (k : ℕ) {x : ℝ} (hx : |x| ≤ δ) (f : V) :
    pairedDist V' Q' θ (iteratedDeriv k (S f) x) ≤
      δ⁻¹ ^ k * derivSum k (ρ ^ (-(1 - θ))) * pairedDist V Q θ f := by
  have hδr : δ < r :=
    (lt_mul_of_one_lt_right hδ (Polynomial.Chebyshev.one_lt_add_inv_div_two hρ)).trans hr
  exact interpDist_iteratedDeriv_le (M := normSeminorm ℂ V)
    (R := pairedOsc V Q) (R' := pairedOsc V' Q') (ev := S.toAddMonoidHom)
    ((lp.continuous_oscSeminorm (𝕜 := ℂ) Q').comp continuous_subtype_val) hδ hρ hr
    hS.differentiableOn hS.norm_le
    (fun g x hx ↦ hS.oscSeminorm_le (by simpa using hx.trans_lt hδr) (hQ x hx) g) hθ k hx f

/-- **The interpolation distance of a derivative of a pair of readings, uniformly in `θ ≤ 1 / 2`**
(Supplement, "Choice of radii"): with the real paired readings on the half ball, the `k`-th
derivative at a real point of the half ball, such as zero, costs `C_k r^{-k}`. -/
theorem pairedDist_iteratedDeriv_le_of_le_half (hS : IsHolomorphicSlicing φ r S) (hr : 0 < r)
    (hQ : ∀ x : ℝ, |x| ≤ r / 2 → ∀ p p', (p, p') ∈ Q' → (φ x p, φ x p') ∈ Q)
    (hθ : θ ∈ Icc (0 : ℝ) (1 / 2)) (k : ℕ) {x : ℝ} (hx : |x| ≤ r / 2) (f : V) :
    pairedDist V' Q' θ (iteratedDeriv k (S f) x) ≤
      derivConst k * r⁻¹ ^ k * pairedDist V Q θ f :=
  interpDist_iteratedDeriv_le_of_le_half (M := normSeminorm ℂ V)
    (R := pairedOsc V Q) (R' := pairedOsc V' Q') (ev := S.toAddMonoidHom)
    ((lp.continuous_oscSeminorm (𝕜 := ℂ) Q').comp continuous_subtype_val) hr
    hS.differentiableOn hS.norm_le
    (fun g x hx ↦ hS.oscSeminorm_le (by simpa using hx.trans_lt (half_lt_self hr)) (hQ x hx) g)
    hθ k hx f
