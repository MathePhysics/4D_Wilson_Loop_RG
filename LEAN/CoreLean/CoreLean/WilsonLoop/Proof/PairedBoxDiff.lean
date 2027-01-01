module

public import CoreLean.WilsonLoop.Core.ParameterCoefficientSchwarz
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedReadings

/-!
# Coefficient extraction in the interpolation distance of paired readings

Each output test `p` gives a family of input tests `φ z p`. Taking the alternating
difference in the variables of `σ` acts on the whole reading. In particular the
approximant used to estimate the oscillation is the same at all real vertices.

## Main definitions

* `boxDiffReading` takes bounded readings to bounded readings by the vertex formula.
* `pairedBoxDiff` restricts this linear map to the admissible subspaces `V` and `V'`.
  Only the final alternating sum has to lie in `V'`.

## Main statements

* `norm_boxDiffReading_le_of_analyticOnNhd` gives the separate bound by Cauchy's estimate.
* `pairedOsc_boxDiff_le` gives the real bound by transporting paired tests at the vertices.
* `pairedDist_boxDiff_le` interpolates these bounds for any linear map with the vertex formula.
* `pairedDist_pairedBoxDiff_le` applies the estimate directly to the restricted map.
* `pairedDist_pairedBoxDiff_empty_le` gives the cost one without analyticity for the empty
  box. For a fixed pullback, `pairedBoxDiff_const` computes the entire map.

## Implementation notes

The sets of tests may be infinite and need no topology. Analyticity is pointwise in the
output test, on a neighbourhood of the closed polydisc of the reduced radius `r`. Neither
subspace of approximants needs to be closed. The comparison here is for exact vertex
pairs. A geometric displacement of a pair needs a separate estimate.

## References

* Supplement `eq:interpolation-distance`, `eq:coefficient-distance`,
  `prop:two-run-density-step` and `prop:two-run-loop-step`.
* Core `lem:parameter-expansion`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

/-- The real vertex estimate of Supplement `eq:coefficient-distance` for a single box.
Only the corners need bounds. The parameter type need only have zero and one. -/
theorem ParamExp.norm_boxDiff_le_of_le {ι R E : Type*} [DecidableEq ι] [Zero R] [One R]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {σ : Finset ι} {s : ι → R}
    {f : (ι → R) → E} {C : ℝ}
    (hf : ∀ τ ∈ σ.powerset, ‖f (τ.piecewise 1 (σ.piecewise 0 s))‖ ≤ C) :
    ‖boxDiff σ f s‖ ≤ 2 ^ σ.card * C := by
  rw [boxDiff_eq_sum_smul ℂ]
  calc
    _ ≤ ∑ _τ ∈ σ.powerset, C := norm_sum_le_of_le _ fun τ hτ ↦ by
      simpa [norm_smul] using hf τ hτ
    _ = _ := by simp [Finset.card_powerset]

namespace WilsonLoop

open ParamExp

variable {ι P P' E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## The coefficient map -/

/-- The alternating difference of a bounded reading as a bounded function of the output test
(Supplement `eq:coefficient-distance`). Boundedness uses just the finite vertex sum. -/
def boxDiffReading (σ : Finset ι) (s : ι → ℂ) (φ : (ι → ℂ) → P' → P) :
    lp (fun _ : P ↦ E) ∞ →ₗ[ℂ] lp (fun _ : P' ↦ E) ∞ where
  toFun g := ⟨fun p ↦ boxDiff σ (fun z ↦ g (φ z p)) s, by
    refine memℓp_infty ⟨2 ^ σ.card * ‖g‖, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact norm_boxDiff_le_of_le fun _ _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero g _⟩
  map_add' g h := by
    refine lp.ext (funext fun p ↦ ?_)
    exact boxDiff_add σ (fun z ↦ g (φ z p)) (fun z ↦ h (φ z p)) s
  map_smul' c g := by
    refine lp.ext (funext fun p ↦ ?_)
    exact boxDiff_smul σ c (fun z ↦ g (φ z p)) s

/-- Evaluation of the coefficient at a test (Supplement `eq:coefficient-distance`). -/
@[simp]
theorem boxDiffReading_apply (σ : Finset ι) (s : ι → ℂ) (φ : (ι → ℂ) → P' → P)
    (g : lp (fun _ : P ↦ E) ∞) (p : P') :
    boxDiffReading σ s φ g p = boxDiff σ (fun z ↦ g (φ z p)) s :=
  rfl

/-- Coefficient extraction on admissible approximants (Supplement `eq:coefficient-distance`).
The membership condition is automatic for `V' = ⊤`. In general it concerns the coefficient,
even when the individual vertex pullbacks do not belong to `V'`. -/
def pairedBoxDiff (V : Submodule ℂ (lp (fun _ : P ↦ E) ∞))
    (V' : Submodule ℂ (lp (fun _ : P' ↦ E) ∞)) (σ : Finset ι) (s : ι → ℂ)
    (φ : (ι → ℂ) → P' → P) (hmem : ∀ g ∈ V, boxDiffReading σ s φ g ∈ V') :
    V →ₗ[ℂ] V' :=
  ((boxDiffReading σ s φ).comp V.subtype).codRestrict V' fun g ↦ hmem g g.property

/-- Forgetting output admissibility recovers the alternating sum as a bounded reading
(Supplement `eq:coefficient-distance`). -/
@[simp]
theorem coe_pairedBoxDiff (V : Submodule ℂ (lp (fun _ : P ↦ E) ∞))
    (V' : Submodule ℂ (lp (fun _ : P' ↦ E) ∞)) (σ : Finset ι) (s : ι → ℂ)
    (φ : (ι → ℂ) → P' → P) (hmem : ∀ g ∈ V, boxDiffReading σ s φ g ∈ V') (g : V) :
    (pairedBoxDiff V V' σ s φ hmem g : lp (fun _ : P' ↦ E) ∞) = boxDiffReading σ s φ g :=
  rfl

/-- The restricted map has the vertex formula of Supplement `eq:coefficient-distance`. -/
theorem pairedBoxDiff_apply (V : Submodule ℂ (lp (fun _ : P ↦ E) ∞))
    (V' : Submodule ℂ (lp (fun _ : P' ↦ E) ∞)) (σ : Finset ι) (s : ι → ℂ)
    (φ : (ι → ℂ) → P' → P) (hmem : ∀ g ∈ V, boxDiffReading σ s φ g ∈ V')
    (g : V) (p : P') :
    (pairedBoxDiff V V' σ s φ hmem g : lp (fun _ : P' ↦ E) ∞) p =
      boxDiff σ (fun z ↦ (g : lp (fun _ : P ↦ E) ∞) (φ z p)) s := by
  rw [coe_pairedBoxDiff, boxDiffReading_apply]

variable {V : Submodule ℂ (lp (fun _ : P ↦ E) ∞)} {V' : Submodule ℂ (lp (fun _ : P' ↦ E) ∞)}
  {Q : Set (P × P)} {Q' : Set (P' × P')} {σ : Finset ι} {s : ι → ℂ}
  {φ : (ι → ℂ) → P' → P} {r θ : ℝ}

/-! ## Empty boxes and fixed pullbacks -/

/-- The empty choice in Supplement `eq:coefficient-distance` costs one, even without an
analytic parameter family. Only the pullback at the base point has to preserve pairs. -/
theorem pairedDist_pairedBoxDiff_empty_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ p q, (p, q) ∈ Q' → (φ s p, φ s q) ∈ Q)
    (hmem : ∀ g ∈ V, boxDiffReading ∅ s φ g ∈ V') (f : V) :
    pairedDist V' Q' θ (pairedBoxDiff V V' ∅ s φ hmem f) ≤ pairedDist V Q θ f := by
  refine pairedDist_le_of_comp hθ (φ s) hQ _ (fun g p ↦ ?_) f
  rw [pairedBoxDiff_apply, boxDiff_empty]

variable {ψ : P' → P} {S : V →ₗ[ℂ] V'}

/-- For a parameter-independent test map, the empty coefficient is the given pullback
and all nonempty coefficients vanish (Supplement `eq:coefficient-distance`). -/
theorem boxDiffReading_const (σ : Finset ι) (s : ι → ℂ)
    (g : lp (fun _ : P ↦ E) ∞) (h : lp (fun _ : P' ↦ E) ∞)
    (hh : ∀ p, h p = g (ψ p)) :
    boxDiffReading σ s (fun _ ↦ ψ) g = if σ = ∅ then h else 0 := by
  by_cases hσ : σ = ∅
  · subst σ
    rw [ite_eq_left rfl]
    refine lp.ext (funext fun p ↦ ?_)
    rw [boxDiffReading_apply, boxDiff_empty, hh]
  · rw [ite_eq_right hσ]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hσ
    refine lp.ext (funext fun p ↦ ?_)
    rw [boxDiffReading_apply]
    exact boxDiff_eq_zero_of_update hi fun _ _ ↦ rfl

/-- A fixed admissible pullback supplies the output membership in Supplement
`eq:coefficient-distance` for every choice of parameters. -/
theorem boxDiffReading_const_mem (σ : Finset ι) (s : ι → ℂ)
    (hS : ∀ g p, (S g : lp (fun _ : P' ↦ E) ∞) p = (g : lp (fun _ : P ↦ E) ∞) (ψ p)) :
    ∀ g ∈ V, boxDiffReading σ s (fun _ ↦ ψ) g ∈ V' := by
  intro g hg
  rw [boxDiffReading_const σ s g (S ⟨g, hg⟩).val (hS ⟨g, hg⟩)]
  exact ite_mem.mpr ⟨fun _ ↦ (S ⟨g, hg⟩).property, fun _ ↦ V'.zero_mem⟩

/-- The coefficient map of a fixed pullback `S` (Supplement `eq:coefficient-distance`).
In particular, for the identity on tests it is the identity over the empty box and
the zero map over every nonempty box. -/
theorem pairedBoxDiff_const (σ : Finset ι) (s : ι → ℂ)
    (hS : ∀ g p, (S g : lp (fun _ : P' ↦ E) ∞) p = (g : lp (fun _ : P ↦ E) ∞) (ψ p)) :
    pairedBoxDiff V V' σ s (fun _ ↦ ψ) (boxDiffReading_const_mem σ s hS) =
      if σ = ∅ then S else 0 := by
  refine LinearMap.ext fun g ↦ Subtype.ext ?_
  rw [coe_pairedBoxDiff, boxDiffReading_const σ s _ (S g).val (hS g)]
  split <;> rfl

/-! ## The two bounds before interpolation -/

/-- The oscillation bound of Supplement `eq:coefficient-distance`. At each vertex a pair
in `Q'` gives a pair in `Q`, so each summand costs at most the oscillation of the same `g`. -/
theorem pairedOsc_boxDiff_le
    (hQ : ∀ τ ∈ σ.powerset, ∀ p q, (p, q) ∈ Q' →
      (φ (τ.piecewise 1 (σ.piecewise 0 s)) p, φ (τ.piecewise 1 (σ.piecewise 0 s)) q) ∈ Q)
    (g : V) (g' : V')
    (heq : ∀ p, (g' : lp (fun _ : P' ↦ E) ∞) p =
      boxDiff σ (fun z ↦ (g : lp (fun _ : P ↦ E) ∞) (φ z p)) s) :
    pairedOsc V' Q' g' ≤ 2 ^ σ.card * pairedOsc V Q g := by
  refine (pairedOsc_le_iff (mul_nonneg (by positivity) (apply_nonneg _ _))).2 fun p q hpq ↦ ?_
  rw [heq, heq, ← boxDiff_sub]
  exact norm_boxDiff_le_of_le fun τ hτ ↦ norm_sub_le_pairedOsc (hQ τ hτ p q hpq) g

variable [Fintype ι] [CompleteSpace E]

/-- The separate bound of Supplement `eq:coefficient-distance` on the reduced polydisc.
Apply Core `lem:parameter-expansion` at each test with the uniform bound `‖g‖`. -/
theorem norm_boxDiffReading_le_of_analyticOnNhd (hr : 1 < r) (g : lp (fun _ : P ↦ E) ∞)
    (ha : ∀ p, AnalyticOnNhd ℂ (fun z ↦ g (φ z p)) (closedPolydisc σ r s)) :
    ‖boxDiffReading σ s φ g‖ ≤ ((r - 1) ^ σ.card)⁻¹ * ‖g‖ := by
  have hr' : 0 < r - 1 := sub_pos.mpr hr
  refine lp.norm_le_of_forall_le (by positivity) fun p ↦ ?_
  rw [boxDiffReading_apply, ← coeff_eq_boxDiff
    ((ha p).mono (unitBox_subset_closedPolydisc hr.le s)), ← div_eq_inv_mul]
  exact norm_coeff_le_div_pow_of_closedPolydisc σ hr (ha p) fun z _ ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero g (φ z p)

/-! ## Interpolation -/

/-- **Coefficient distance** (Supplement `eq:coefficient-distance`). A single map acts on
every admissible approximant before the infimum in `eq:interpolation-distance`. The reduced
radius need only exceed one. The estimate includes both endpoints of the interpolation
interval and costs one for the empty set of parameters. -/
theorem pairedDist_boxDiff_le {ι P P' E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (V : Submodule ℂ (lp (fun _ : P ↦ E) ∞))
    (V' : Submodule ℂ (lp (fun _ : P' ↦ E) ∞)) (Q : Set (P × P)) (Q' : Set (P' × P'))
    (σ : Finset ι) (s : ι → ℂ) (r θ : ℝ) (φ : (ι → ℂ) → P' → P) (T : V →ₗ[ℂ] V')
    (hr : 1 < r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ (g : V) p, AnalyticOnNhd ℂ
      (fun z ↦ (g : lp (fun _ : P ↦ E) ∞) (φ z p)) (closedPolydisc σ r s))
    (hQ : ∀ τ ∈ σ.powerset, ∀ p q, (p, q) ∈ Q' →
      (φ (τ.piecewise 1 (σ.piecewise 0 s)) p, φ (τ.piecewise 1 (σ.piecewise 0 s)) q) ∈ Q)
    (hT : ∀ g p, (T g : lp (fun _ : P' ↦ E) ∞) p =
      boxDiff σ (fun z ↦ (g : lp (fun _ : P ↦ E) ∞) (φ z p)) s)
    (f : V) :
    pairedDist V' Q' θ (T f) ≤
      Real.exp (-((1 - θ) * Real.log (r - 1) - θ * Real.log 2) * σ.card) *
        pairedDist V Q θ f := by
  refine interpDist_map_le_exp hθ hr (fun g ↦ ?_) (fun g ↦ ?_) f
  · have heq : (T g : lp (fun _ : P' ↦ E) ∞) = boxDiffReading σ s φ g :=
      lp.ext (funext fun p ↦ by rw [hT, boxDiffReading_apply])
    exact (congrArg norm heq).trans_le (norm_boxDiffReading_le_of_analyticOnNhd hr g.val (ha g))
  · exact pairedOsc_boxDiff_le hQ g (T g) (hT g)

/-- Supplement `eq:coefficient-distance` when admissibility of the output is given
directly. This form constructs the linear map from membership of the coefficients. -/
theorem pairedDist_pairedBoxDiff_le (hr : 1 < r) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ (g : V) p, AnalyticOnNhd ℂ
      (fun z ↦ (g : lp (fun _ : P ↦ E) ∞) (φ z p)) (closedPolydisc σ r s))
    (hQ : ∀ τ ∈ σ.powerset, ∀ p q, (p, q) ∈ Q' →
      (φ (τ.piecewise 1 (σ.piecewise 0 s)) p, φ (τ.piecewise 1 (σ.piecewise 0 s)) q) ∈ Q)
    (hmem : ∀ g ∈ V, boxDiffReading σ s φ g ∈ V') (f : V) :
    pairedDist V' Q' θ (pairedBoxDiff V V' σ s φ hmem f) ≤
      Real.exp (-((1 - θ) * Real.log (r - 1) - θ * Real.log 2) * σ.card) *
        pairedDist V Q θ f := by
  exact pairedDist_boxDiff_le V V' Q Q' σ s r θ φ (pairedBoxDiff V V' σ s φ hmem)
    hr hθ ha hQ (pairedBoxDiff_apply V V' σ s φ hmem) f

end WilsonLoop

end CoreLean
