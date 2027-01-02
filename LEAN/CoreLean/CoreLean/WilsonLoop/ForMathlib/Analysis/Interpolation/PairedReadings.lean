module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# The interpolation distance of a pair of readings

A pair `f = (f_A, f_B)` of readings of two runs is one bounded function on the disjoint union `P`
of the tests of the two runs, with the larger of the two separate suprema as its norm.  The real
paired readings are a set `Q ⊆ P × P`, and `R(f) = sup_{(p, p') ∈ Q} ‖f p - f p'‖`.  The
approximants (bounded holomorphic readings, Borel in the integration variables) are a subspace `V`
of the bounded functions.  This is the setting of `eq:interpolation-distance` of the Supplement.

## Main definitions

* `lp.oscSeminorm 𝕜 Q`: the seminorm `R(f) = sup_{(p, p') ∈ Q} ‖f p - f p'‖` on the bounded
  functions.
* `pairedOsc V Q`: the restriction of this seminorm to a space `V` of approximants.
* `pairedDist V Q θ f`: the interpolation distance of `f ∈ V`, for the supremum norm and
  `pairedOsc V Q`, with approximants in `V`.

## Main statements

* `lp.oscSeminorm_le_iff`, `lp.oscSeminorm_le_two_mul_norm`: `R ≤ 2 M`.
* `lp.norm_coe_apply_sub_le`, `lp.norm_coe_apply_le_mul_one_add`: an approximant at one test.
* `pairedDist_le`, `kFunctional_le_rpow_mul_pairedDist`: between the K-functional and the distance.
* `pairedDist_le_of_comp`: a pull-back of tests which respects the pairs, such as a restriction or
  an unchanged reading, costs nothing.

## Implementation notes

The bounded functions `P → E` are `lp (fun _ : P ↦ E) ∞`; no topology on `P` is needed.  In Mathlib
the seminorm would stand in `Mathlib/Analysis/Normed/Lp/lpSpace.lean`.

## References

Supplement, `eq:interpolation-distance` and "Choice of radii".
-/

@[expose] public section

open Set

open scoped ENNReal

namespace lp

variable {𝕜 P E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Two values of a bounded function differ by at most twice the norm. -/
theorem norm_sub_le_two_mul_norm (f : lp (fun _ : P ↦ E) ∞) (p p' : P) :
    ‖f p - f p'‖ ≤ 2 * ‖f‖ := by
  linarith [norm_sub_le (f p) (f p'), norm_apply_le_norm ENNReal.top_ne_zero f p,
    norm_apply_le_norm ENNReal.top_ne_zero f p']

/-- The differences over a set of pairs are bounded. -/
theorem bddAbove_range_norm_sub (Q : Set (P × P)) (f : lp (fun _ : P ↦ E) ∞) :
    BddAbove (range fun q : Q ↦ ‖f q.1.1 - f q.1.2‖) :=
  ⟨2 * ‖f‖, forall_mem_range.2 fun q ↦ norm_sub_le_two_mul_norm f q.1.1 q.1.2⟩

variable (𝕜) in
/-- **The oscillation of a bounded function over a set of pairs**, the seminorm
`R(f) = sup_{(p, p') ∈ Q} ‖f p - f p'‖` of `eq:interpolation-distance` in the Supplement. -/
noncomputable def oscSeminorm (Q : Set (P × P)) : Seminorm 𝕜 (lp (fun _ : P ↦ E) ∞) :=
  Seminorm.of (fun f ↦ ⨆ q : Q, ‖f q.1.1 - f q.1.2‖)
    (fun f g ↦ Real.iSup_le (fun q ↦ by
      have h : (f + g) q.1.1 - (f + g) q.1.2 = f q.1.1 - f q.1.2 + (g q.1.1 - g q.1.2) := by
        simp only [lp.coeFn_add, Pi.add_apply]
        abel
      rw [h]
      exact (norm_add_le _ _).trans (add_le_add (le_ciSup (bddAbove_range_norm_sub Q f) q)
        (le_ciSup (bddAbove_range_norm_sub Q g) q)))
      (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)))
    (fun c f ↦ by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
      simp only [lp.coeFn_smul, Pi.smul_apply, ← smul_sub, norm_smul])

variable {Q : Set (P × P)} {f : lp (fun _ : P ↦ E) ∞}

/-- The value of the oscillation. -/
@[simp]
theorem oscSeminorm_apply (Q : Set (P × P)) (f : lp (fun _ : P ↦ E) ∞) :
    oscSeminorm 𝕜 Q f = ⨆ q : Q, ‖f q.1.1 - f q.1.2‖ :=
  rfl

/-- The difference at a pair in `Q` is at most the oscillation over `Q`. -/
theorem norm_sub_le_oscSeminorm {p p' : P} (h : (p, p') ∈ Q) (f : lp (fun _ : P ↦ E) ∞) :
    ‖f p - f p'‖ ≤ oscSeminorm 𝕜 Q f :=
  le_ciSup (bddAbove_range_norm_sub Q f) ⟨(p, p'), h⟩

/-- The oscillation is at most `C ≥ 0` if and only if the difference at every pair is. -/
theorem oscSeminorm_le_iff {C : ℝ} (hC : 0 ≤ C) :
    oscSeminorm 𝕜 Q f ≤ C ↔ ∀ p p', (p, p') ∈ Q → ‖f p - f p'‖ ≤ C :=
  ⟨fun h _ _ hq ↦ (norm_sub_le_oscSeminorm hq f).trans h,
    fun h ↦ Real.iSup_le (fun q ↦ h _ _ q.2) hC⟩

/-- `R ≤ 2 M`. -/
theorem oscSeminorm_le_two_mul_norm (f : lp (fun _ : P ↦ E) ∞) :
    oscSeminorm 𝕜 Q f ≤ 2 * ‖f‖ :=
  (oscSeminorm_le_iff (by positivity)).2 fun p p' _ ↦ norm_sub_le_two_mul_norm f p p'

end lp

section PairedDist

variable {𝕜 P E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The oscillation over the pairs `Q`, on the space `V` of approximants. -/
noncomputable def pairedOsc (V : Submodule 𝕜 (lp (fun _ : P ↦ E) ∞)) (Q : Set (P × P)) :
    Seminorm 𝕜 V :=
  (lp.oscSeminorm 𝕜 Q).comp V.subtype

/-- **The interpolation distance of a pair of readings** (Supplement,
`eq:interpolation-distance`), for the approximants in `V` and the set `Q` of real paired
readings. -/
noncomputable def pairedDist (V : Submodule 𝕜 (lp (fun _ : P ↦ E) ∞)) (Q : Set (P × P)) (θ : ℝ)
    (f : V) : ℝ :=
  interpDist (normSeminorm 𝕜 V) (pairedOsc V Q) θ f

variable {V : Submodule 𝕜 (lp (fun _ : P ↦ E) ∞)} {Q : Set (P × P)} {θ : ℝ}

/-- The values of two readings differ by at most the norm of their difference. -/
theorem lp.norm_coe_apply_sub_le (g h : V) (p : P) :
    ‖(g : lp (fun _ : P ↦ E) ∞) p - (h : lp (fun _ : P ↦ E) ∞) p‖ ≤ ‖g - h‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero ((g - h : V) : lp (fun _ : P ↦ E) ∞) p

/-- An approximant exceeds the bound of the reading by the relative error at most. -/
theorem lp.norm_coe_apply_le_mul_one_add {g h : V} {m : ℝ} (hm : 0 < m) (hg : ‖g‖ ≤ m) (p : P) :
    ‖(h : lp (fun _ : P ↦ E) ∞) p‖ ≤ m * (1 + m⁻¹ * ‖g - h‖) := by
  rw [mul_add, mul_one, mul_inv_cancel_left₀ hm.ne']
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p).trans ?_
  have := norm_le_insert' h g
  rw [norm_sub_rev] at this
  change ‖h‖ ≤ _
  linarith

/-- On `V` the oscillation is that of the bounded function. -/
@[simp]
theorem pairedOsc_apply (f : V) :
    pairedOsc V Q f = lp.oscSeminorm 𝕜 Q (f : lp (fun _ : P ↦ E) ∞) :=
  rfl

/-- The difference at a pair in `Q` is at most the oscillation. -/
theorem norm_sub_le_pairedOsc {p p' : P} (h : (p, p') ∈ Q) (f : V) :
    ‖(f : lp (fun _ : P ↦ E) ∞) p - (f : lp (fun _ : P ↦ E) ∞) p'‖ ≤ pairedOsc V Q f :=
  lp.norm_sub_le_oscSeminorm (𝕜 := 𝕜) h _

/-- The oscillation is at most `C ≥ 0` if and only if the difference at every pair is. -/
theorem pairedOsc_le_iff {f : V} {C : ℝ} (hC : 0 ≤ C) : pairedOsc V Q f ≤ C ↔
    ∀ p p', (p, p') ∈ Q →
      ‖(f : lp (fun _ : P ↦ E) ∞) p - (f : lp (fun _ : P ↦ E) ∞) p'‖ ≤ C :=
  lp.oscSeminorm_le_iff (𝕜 := 𝕜) hC

/-- The interpolation distance of a pair of readings is nonnegative. -/
theorem pairedDist_nonneg (f : V) : 0 ≤ pairedDist V Q θ f :=
  interpDist_nonneg _ _ θ f

/-- The interpolation distance of zero vanishes. -/
@[simp]
theorem pairedDist_zero : pairedDist V Q θ 0 = 0 :=
  interpDist_zero _ _ θ

/-- To bound `D_θ(f)`, bound `K_f(t)` by a multiple of `t^θ` for every `t > 0`. -/
theorem pairedDist_le {f : V} {D : ℝ}
    (h : ∀ t, 0 < t → kFunctional (normSeminorm 𝕜 V) (pairedOsc V Q) t f ≤ t ^ θ * D) :
    pairedDist V Q θ f ≤ D :=
  interpDist_le h

/-- `K_f(t) ≤ t^θ D_θ(f)`. -/
theorem kFunctional_le_rpow_mul_pairedDist (hθ : θ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (f : V) :
    kFunctional (normSeminorm 𝕜 V) (pairedOsc V Q) t f ≤ t ^ θ * pairedDist V Q θ f :=
  kFunctional_le_rpow_mul_interpDist hθ ht f

/-- **Restrictions and unchanged readings cost nothing** (Supplement, "Choice of radii"): let `φ`
map the tests `P'` to the tests `P` and the pairs `Q'` into `Q`, and let the pull-back of every
approximant in `V` be in `V'`.  Then the pull-back does not increase the distance. -/
theorem pairedDist_le_of_comp {P' : Type*} {V' : Submodule 𝕜 (lp (fun _ : P' ↦ E) ∞)}
    {Q' : Set (P' × P')} (hθ : θ ∈ Icc (0 : ℝ) 1) (φ : P' → P)
    (hφ : ∀ p p', (p, p') ∈ Q' → (φ p, φ p') ∈ Q) (T : V →ₗ[𝕜] V')
    (hT : ∀ g : V, ∀ p, (T g : lp (fun _ : P' ↦ E) ∞) p = (g : lp (fun _ : P ↦ E) ∞) (φ p))
    (f : V) : pairedDist V' Q' θ (T f) ≤ pairedDist V Q θ f := by
  refine interpDist_map_le_self hθ (fun g ↦ ?_) (fun g ↦ ?_) f
  · refine lp.norm_le_of_forall_le (norm_nonneg g) fun p ↦ ?_
    exact (congrArg norm (hT g p)).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)
  · refine (pairedOsc_le_iff (apply_nonneg _ _)).2 fun p p' h ↦ ?_
    rw [hT, hT]
    exact norm_sub_le_pairedOsc (hφ p p' h) g

end PairedDist
