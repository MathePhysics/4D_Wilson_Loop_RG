module

public import CoreLean.WilsonLoop.Core.OneLoopFibreSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# The factors of the one-loop integrands and their products

The integrand of a one-loop integral at `U = 1` is a product of the symbols of its factors, read at
the internal momenta `q` and `q + p` and at the external momentum `p` (Supplement
`S-prop:current-terms`(d)).  A singular factor of the degree `a` is a periodic function of one
momentum, bounded by `d(q)^{-a}`, whose derivative costs one more factor `d(q)⁻¹`; a regular factor
is bounded with its derivative.  A product of such factors is periodic in both momenta, continuous
off the singular points `q ≡ 0` and `q ≡ -p`, and a sum of one-loop integrands
(`S-lem:one-loop-lipschitz`) whose degree is the sum of the degrees of the factors.

## Main definitions

* `IsSingularFactor a M s`: the singular factors `s(q)` of the degree `a`, with the constant `M`.
* `IsRegularFactor M s`: the regular factors, bounded by `M` with their derivatives everywhere.
* `IsOneLoopTorusSymbol D M f`: the functions `f(q, p)` of the two momenta which are periodic,
  continuous off the singular points and sums of one-loop integrands of total degree at most `D`.
* `IsOneLoopTorusSymbol.fibreSymbol`: such a function as a one-loop fibre symbol
  (`OneLoopFibreSymbol`), with its values at the momenta of the tori as summands.

## Main statements

* `IsOneLoopTorusSymbol.add`, `.sub`, `.neg`, `.const_smul`, `.clm_comp`, `.finsetSum`, `.mono`,
  `.mono_degree`, and `IsOneLoopTorusSymbol.bilinear`, `.comp`, for products and for composites of
  operators: the degrees add; the same for `IsSingularFactor`.
* `IsOneLoopTorusSymbol.trace`, `.mean`: the trace of a symbol of operators on a cell, and the mean
  of finitely many symbols.
* `IsRegularFactor.isSingularFactor`, `.isOneLoopRegularFactor_add`,
  `.isOneLoopRegularFactor_external`: a regular factor `s` as a singular factor, and `s(q + p)`,
  `s(p)` as the regular factors `IsOneLoopRegularFactor` of an integrand.
* `IsSingularFactor.internal`, `IsSingularFactor.shifted`, `isOneLoopTorusSymbol_external`: a
  singular factor at `q` and at `q + p`, and a regular factor at `p`.
* `IsOneLoopTorusSymbol.fibreSymbol_fibre_sub`: the summand at the character `χ - ψ_q` is the value
  of the function at `(q' - p, p)`.

## References

Supplement `S-sec:symbols` ("Bloch norms"), `S-lem:one-loop-lipschitz`, `S-lem:infinite-volume`,
`S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Function MeasureTheory EuclideanSpace Module
open scoped Real Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Singular factors -/

/-- **A singular factor of the degree `a`** (Supplement `S-sec:symbols`, "Bloch norms",
`S-prop:current-terms`(d)): a function `s` of one momentum, periodic modulo `2π ℤ^ι`, differentiable
off the period lattice, with `‖s(q)‖ ≤ M d(q)^{-a}` and `‖s'(q)‖ ≤ M d(q)^{-a} (1 + d(q)⁻¹)`.  The
regular factors (`IsRegularFactor`) have the degree `0`, and a bounded derivative
(`IsRegularFactor.isSingularFactor`). -/
structure IsSingularFactor (a M : ℝ) (s : EuclideanSpace ℝ ι → F) : Prop where
  /-- The function is periodic modulo `2π ℤ^ι`. -/
  periodic : MomentumPeriodic s
  /-- It is differentiable off the period lattice. -/
  differentiableAt : ∀ q, 0 < momentumDist q → DifferentiableAt ℝ s q
  /-- Its norm is at most `M d(q)^{-a}`. -/
  norm_le : ∀ q, 0 < momentumDist q → ‖s q‖ ≤ M * momentumDist q ^ (-a)
  /-- A derivative costs one more factor `d(q)⁻¹`. -/
  norm_fderiv_le : ∀ q, 0 < momentumDist q →
    ‖fderiv ℝ s q‖ ≤ M * momentumDist q ^ (-a) * (1 + (momentumDist q)⁻¹)

/-- **A regular factor** (Supplement `S-prop:current-terms`(d)): a function `s` of one momentum,
periodic modulo `2π ℤ^ι` and differentiable everywhere, bounded by `M` together with its
derivative. -/
structure IsRegularFactor (M : ℝ) (s : EuclideanSpace ℝ ι → F) : Prop where
  /-- The function is periodic modulo `2π ℤ^ι`. -/
  periodic : MomentumPeriodic s
  /-- It is differentiable everywhere. -/
  differentiable : Differentiable ℝ s
  /-- Its norm is at most `M`. -/
  norm_le : ∀ q, ‖s q‖ ≤ M
  /-- The norm of its derivative is at most `M`. -/
  norm_fderiv_le : ∀ q, ‖fderiv ℝ s q‖ ≤ M

namespace IsRegularFactor

/-- A constant is a regular factor, of the constant `‖x‖`. -/
theorem const (x : F) : IsRegularFactor ‖x‖ fun _ : EuclideanSpace ℝ ι ↦ x where
  periodic _ _ _ := rfl
  differentiable := differentiable_const x
  norm_le _ := le_rfl
  norm_fderiv_le _ := by simp

variable {M : ℝ} {s : EuclideanSpace ℝ ι → F} (h : IsRegularFactor M s)
include h

/-- The constant of a regular factor is nonnegative. -/
theorem nonneg : 0 ≤ M := (norm_nonneg _).trans (h.norm_le 0)

/-- The constant of a regular factor may be enlarged. -/
theorem mono {M' : ℝ} (hM : M ≤ M') : IsRegularFactor M' s :=
  { h with
    norm_le := fun q ↦ (h.norm_le q).trans hM
    norm_fderiv_le := fun q ↦ (h.norm_fderiv_le q).trans hM }

/-- **A regular factor is a singular factor of the degree `0`** with the same constant. -/
theorem isSingularFactor : IsSingularFactor 0 M s where
  periodic := h.periodic
  differentiableAt q _ := h.differentiable q
  norm_le q _ := by simpa using h.norm_le q
  norm_fderiv_le q hq := by
    simpa using (h.norm_fderiv_le q).trans
      (le_mul_of_one_le_right h.nonneg (le_add_of_nonneg_right (inv_nonneg.2 hq.le)))

/-- **A regular factor at the shifted momentum `q + p`** is a regular factor of the one-loop
integrands (Supplement `S-prop:current-terms`(c)–(e)). -/
theorem isOneLoopRegularFactor_add : IsOneLoopRegularFactor M fun q p ↦ s (q + p) where
  aestronglyMeasurable p :=
    (h.differentiable.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  differentiableAt q _ p _ _ := (h.differentiable (q + p)).comp p (differentiableAt_id.const_add q)
  norm_le q _ p _ _ := h.norm_le (q + p)
  norm_fderiv_le q _ p _ _ := by
    rw [fderiv_comp_add_left]
    exact h.norm_fderiv_le (q + p)

/-- **A regular factor at the external momentum `p`** is a regular factor of the one-loop
integrands. -/
theorem isOneLoopRegularFactor_external : IsOneLoopRegularFactor M fun _ p ↦ s p where
  aestronglyMeasurable _ := aestronglyMeasurable_const
  differentiableAt _ _ p _ _ := h.differentiable p
  norm_le _ _ p _ _ := h.norm_le p
  norm_fderiv_le _ _ p _ _ := h.norm_fderiv_le p

end IsRegularFactor

/-- A constant is a singular factor of the degree `0`. -/
theorem isSingularFactor_const (x : F) :
    IsSingularFactor 0 ‖x‖ fun _ : EuclideanSpace ℝ ι ↦ x :=
  (IsRegularFactor.const x).isSingularFactor

/-! ### The symbols of the two momenta -/

/-- **A periodic one-loop integrand** (Supplement `S-sec:symbols`, `S-lem:one-loop-lipschitz`,
`S-lem:infinite-volume`): a function `f(q, p)` of the internal and the external momentum, periodic
modulo `2π ℤ^ι` in both, continuous where `p ≢ 0`, `q ≢ 0` and `q ≢ -p`, and a sum of one-loop
integrands of total degree at most `D` with the constant `M`. -/
structure IsOneLoopTorusSymbol (D M : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) :
    Prop where
  /-- The function is periodic in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ cubicLattice ι π, ∀ q p, f (q + ℓ) p = f q p
  /-- The function is periodic in the external momentum. -/
  periodic_right : ∀ ℓ ∈ cubicLattice ι π, ∀ q p, f q (p + ℓ) = f q p
  /-- It is continuous where `p ≢ 0`, `q ≢ 0` and `q ≢ -p`. -/
  continuousOn : ContinuousOn (uncurry f) (torusSymbolRegularSet {0, 1})
  /-- It is a sum of one-loop integrands of total degree at most `D`. -/
  bound : IsOneLoopIntegrandSum D M f

/-- At the regular points `(q, p)` of a one-loop symbol both internal momenta `q` and `q + p` are
off the period lattice. -/
theorem momentumDist_pos_of_mem_torusSymbolRegularSet_zero_one
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ torusSymbolRegularSet {0, 1}) :
    0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) := by
  simpa using hx.2

namespace IsSingularFactor

variable {a M : ℝ} {s : EuclideanSpace ℝ ι → F} (h : IsSingularFactor a M s)
include h

theorem continuousOn : ContinuousOn s {q | 0 < momentumDist q} :=
  fun q hq ↦ (h.differentiableAt q hq).continuousAt.continuousWithinAt

private theorem aestronglyMeasurable_add [Nonempty ι] (p : EuclideanSpace ℝ ι) :
    AEStronglyMeasurable (fun q ↦ s (q + p)) (volume.restrict (EuclideanSpace.cube ι π)) := by
  have hU : IsOpen {q : EuclideanSpace ℝ ι | 0 < momentumDist (q + p)} :=
    isOpen_lt continuous_const (continuous_momentumDist.comp (continuous_add_const p))
  have hc : ContinuousOn (fun q ↦ s (q + p)) {q | 0 < momentumDist (q + p)} :=
    h.continuousOn.comp (continuous_add_const p).continuousOn fun _ hq ↦ hq
  have hr := hc.aestronglyMeasurable (μ := volume.restrict (EuclideanSpace.cube ι π))
    hU.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_restrict_cube_momentumDist_add_pos p)] at hr

/-- **A singular factor at the internal momentum `q`** has the degrees `(a, 0)`. -/
theorem internal [Nonempty ι] (ha : 0 ≤ a) : IsOneLoopTorusSymbol a M fun q _ ↦ s q where
  periodic_left ℓ hℓ q _ := h.periodic ℓ hℓ q
  periodic_right _ _ _ _ := rfl
  continuousOn := h.continuousOn.comp continuous_fst.continuousOn fun _ hx ↦
    (momentumDist_pos_of_mem_torusSymbolRegularSet_zero_one hx).1
  bound := by
    have hM {q : EuclideanSpace ℝ ι} (hq : 0 < momentumDist q) :
        0 ≤ M * momentumDist q ^ (-a) := (norm_nonneg _).trans (h.norm_le q hq)
    refine .of_isOneLoopIntegrand (a := a) (b := 0) ⟨fun _ ↦ ?_, fun _ _ _ _ _ ↦
      differentiableAt_const _, fun q _ p h₀ h₁ ↦ ?_, fun q _ p h₀ h₁ ↦ ?_⟩ ha le_rfl (by simp)
    · simpa using h.aestronglyMeasurable_add 0
    · simpa using h.norm_le q h₀
    · have := hM h₀
      simp only [fderiv_fun_const, Pi.zero_apply, norm_zero, neg_zero, Real.rpow_zero, mul_one]
      positivity

/-- A singular factor at `q + p` is a one-loop integrand of the degrees `(0, a)`. -/
theorem isOneLoopIntegrand_add [Nonempty ι] : IsOneLoopIntegrand 0 a M fun q p ↦ s (q + p) where
  aestronglyMeasurable := h.aestronglyMeasurable_add
  differentiableAt q _ p _ h₁ := (h.differentiableAt _ h₁).comp p (differentiableAt_id.const_add q)
  norm_le q _ p _ h₁ := by simpa using h.norm_le _ h₁
  norm_fderiv_le q _ p _ h₁ := by
    rw [fderiv_comp_add_left]
    simpa using h.norm_fderiv_le _ h₁

/-- **A singular factor at the internal momentum `q + p`** has the degrees `(0, a)`. -/
theorem shifted [Nonempty ι] (ha : 0 ≤ a) : IsOneLoopTorusSymbol a M fun q p ↦ s (q + p) where
  periodic_left ℓ hℓ q p := by rw [add_right_comm, h.periodic ℓ hℓ]
  periodic_right ℓ hℓ q p := by rw [← add_assoc, h.periodic ℓ hℓ]
  continuousOn := h.continuousOn.comp (continuous_fst.add continuous_snd).continuousOn fun _ hx ↦
    (momentumDist_pos_of_mem_torusSymbolRegularSet_zero_one hx).2
  bound := .of_isOneLoopIntegrand h.isOneLoopIntegrand_add le_rfl ha (by simp)

omit h in
/-- A periodic function `s` is a singular factor of the degree `a` if `s(q + p)` is a one-loop
integrand of the degrees `(0, a)`, the converse of `IsSingularFactor.isOneLoopIntegrand_add`. -/
theorem of_isOneLoopIntegrand [Nonempty ι] (hp : MomentumPeriodic s)
    (hs : IsOneLoopIntegrand 0 a M fun q p ↦ s (q + p)) : IsSingularFactor a M s := by
  obtain ⟨q₀, hq₀, h₀⟩ := exists_mem_cube_momentumDist_pos (ι := ι)
  have hd (q : EuclideanSpace ℝ ι) (hq : 0 < momentumDist q) : DifferentiableAt ℝ s q := by
    have := (hs.differentiableAt q₀ hq₀ (q - q₀) h₀ (by simpa using hq)).comp q
      (differentiableAt_id.sub_const q₀)
    simpa [Function.comp_def] using this
  refine ⟨hp, hd, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · simpa using hs.norm_le q₀ hq₀ (q - q₀) h₀ (by simpa using hq)
  · have := hs.norm_fderiv_le q₀ hq₀ (q - q₀) h₀ (by simpa using hq)
    rw [fderiv_comp_add_left] at this
    simpa using this

omit h in
/-- **A regular factor is a singular factor of the degree `0`**: a periodic function `s` whose
values `s(q + p)` are a regular factor (`IsOneLoopRegularFactor`), bounded with its derivative.
The converse fails: the derivative of a singular factor of the degree `0` is only bounded by
`M (1 + d(q)⁻¹)`.  The weaker bound is the one which products keep (a factor of the degree `1` times
one that vanishes to first order at `q ≡ 0`, like the projection `Π_D` of Supplement
`S-prop:current-terms`(d)), and all that `S-lem:one-loop-lipschitz` uses. -/
theorem _root_.CoreLean.WilsonLoop.IsOneLoopRegularFactor.isSingularFactor [Nonempty ι]
    {s : EuclideanSpace ℝ ι → F} (hp : MomentumPeriodic s)
    (hs : IsOneLoopRegularFactor M fun q p ↦ s (q + p)) : IsSingularFactor 0 M s :=
  .of_isOneLoopIntegrand hp hs.isOneLoopIntegrand

theorem nonneg [Nonempty ι] : 0 ≤ M := h.isOneLoopIntegrand_add.nonneg

theorem mono {M' : ℝ} (hM : M ≤ M') : IsSingularFactor a M' s where
  periodic := h.periodic
  differentiableAt := h.differentiableAt
  norm_le q hq := (h.norm_le q hq).trans (by gcongr)
  norm_fderiv_le q hq := (h.norm_fderiv_le q hq).trans (by gcongr)

theorem add {t : EuclideanSpace ℝ ι → F} {M' : ℝ} (ht : IsSingularFactor a M' t) :
    IsSingularFactor a (M + M') fun q ↦ s q + t q where
  periodic ℓ hℓ q := by beta_reduce; rw [h.periodic ℓ hℓ, ht.periodic ℓ hℓ]
  differentiableAt q hq := (h.differentiableAt q hq).add (ht.differentiableAt q hq)
  norm_le q hq := (norm_add_le_of_le (h.norm_le q hq) (ht.norm_le q hq)).trans_eq (by ring)
  norm_fderiv_le q hq := by
    rw [fderiv_fun_add (h.differentiableAt q hq) (ht.differentiableAt q hq)]
    exact (norm_add_le_of_le (h.norm_fderiv_le q hq) (ht.norm_fderiv_le q hq)).trans_eq (by ring)

/-- **A continuous linear map of a singular factor**, with the constant `‖L‖ M`. -/
theorem clm_comp [Nonempty ι] (L : F →L[ℝ] G) : IsSingularFactor a (‖L‖ * M) fun q ↦ L (s q) :=
  .of_isOneLoopIntegrand (fun ℓ hℓ q ↦ by rw [h.periodic ℓ hℓ])
    (h.isOneLoopIntegrand_add.clm_comp L)

theorem const_smul [Nonempty ι] {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) : IsSingularFactor a (‖c‖ * M) fun q ↦ c • s q :=
  .of_isOneLoopIntegrand (fun ℓ hℓ q ↦ by rw [h.periodic ℓ hℓ])
    (h.isOneLoopIntegrand_add.const_smul c)

theorem neg [Nonempty ι] : IsSingularFactor a M fun q ↦ -s q := by
  simpa using h.const_smul (-1 : ℝ)

/-- **The product of two singular factors**: the degrees add
(`IsOneLoopIntegrand.bilinear₂`). -/
theorem bilinear [Nonempty ι] {r : EuclideanSpace ℝ ι → E} {b M' : ℝ} (B : E →L[ℝ] F →L[ℝ] G)
    (hr : IsSingularFactor b M' r) : IsSingularFactor (b + a) (2 * ‖B‖ * M' * M) fun q ↦
      B (r q) (s q) :=
  .of_isOneLoopIntegrand (fun ℓ hℓ q ↦ by rw [h.periodic ℓ hℓ, hr.periodic ℓ hℓ]) <| by
    simpa using hr.isOneLoopIntegrand_add.bilinear₂ B h.isOneLoopIntegrand_add

end IsSingularFactor

/-- **A regular factor at the external momentum `p`** has the degrees `(0, 0)`. -/
theorem isOneLoopTorusSymbol_external {M : ℝ} {s : EuclideanSpace ℝ ι → F}
    (hp : MomentumPeriodic s) (hd : ∀ p, DifferentiableAt ℝ s p) (hs : ∀ p, ‖s p‖ ≤ M)
    (hs' : ∀ p, ‖fderiv ℝ s p‖ ≤ M) : IsOneLoopTorusSymbol 0 M fun _ p ↦ s p where
  periodic_left _ _ _ _ := rfl
  periodic_right ℓ hℓ _ p := hp ℓ hℓ p
  continuousOn := (Continuous.comp (continuous_iff_continuousAt.2 fun p ↦ (hd p).continuousAt)
    continuous_snd).continuousOn
  bound := .of_isOneLoopIntegrand (IsRegularFactor.isOneLoopRegularFactor_external
    ⟨hp, hd, hs, hs'⟩).isOneLoopIntegrand le_rfl le_rfl (by simp)

namespace IsOneLoopTorusSymbol

variable {D M D' M' : ℝ} {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- The zero function, of any degree and with any constant `M ≥ 0`. -/
theorem _root_.CoreLean.WilsonLoop.isSingularFactor_zero {a : ℝ} (hM : 0 ≤ M) :
    IsSingularFactor a M fun _ : EuclideanSpace ℝ ι ↦ (0 : F) where
  periodic _ _ _ := rfl
  differentiableAt _ _ := differentiableAt_const _
  norm_le q hq := by
    rw [norm_zero]
    positivity
  norm_fderiv_le q hq := by
    rw [fderiv_fun_const, Pi.zero_apply, norm_zero]
    positivity

/-- The zero function, with any constant `M ≥ 0`. -/
theorem zero (hM : 0 ≤ M) :
    IsOneLoopTorusSymbol D M fun _ _ : EuclideanSpace ℝ ι ↦ (0 : F) where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  bound := .zero hM

theorem nonneg [Nonempty ι] (h : IsOneLoopTorusSymbol D M f) : 0 ≤ M := h.bound.nonneg

theorem mono (h : IsOneLoopTorusSymbol D M f) (hM : M ≤ M') : IsOneLoopTorusSymbol D M' f :=
  { h with bound := h.bound.mono hM }

theorem mono_degree (h : IsOneLoopTorusSymbol D M f) (hD : D ≤ D') : IsOneLoopTorusSymbol D' M f :=
  { h with bound := h.bound.mono_degree hD }

theorem add (hf : IsOneLoopTorusSymbol D M f) (hg : IsOneLoopTorusSymbol D M' g) :
    IsOneLoopTorusSymbol D (M + M') fun q p ↦ f q p + g q p where
  periodic_left ℓ hℓ q p := by rw [hf.periodic_left ℓ hℓ, hg.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ q p := by rw [hf.periodic_right ℓ hℓ, hg.periodic_right ℓ hℓ]
  continuousOn := hf.continuousOn.add hg.continuousOn
  bound := hf.bound.add hg.bound

/-- **A continuous linear map of a symbol**, with the constant `‖L‖ M`. -/
theorem clm_comp (L : F →L[ℝ] G) (h : IsOneLoopTorusSymbol D M f) :
    IsOneLoopTorusSymbol D (‖L‖ * M) fun q p ↦ L (f q p) where
  periodic_left ℓ hℓ q p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ q p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := L.continuous.comp_continuousOn h.continuousOn
  bound := h.bound.clm_comp L

theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (h : IsOneLoopTorusSymbol D M f) : IsOneLoopTorusSymbol D (‖c‖ * M) fun q p ↦ c • f q p where
  periodic_left ℓ hℓ q p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ q p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := h.continuousOn.const_smul c
  bound := h.bound.const_smul c

theorem neg (h : IsOneLoopTorusSymbol D M f) : IsOneLoopTorusSymbol D M fun q p ↦ -f q p := by
  simpa using h.const_smul (-1 : ℝ)

theorem sub (hf : IsOneLoopTorusSymbol D M f) (hg : IsOneLoopTorusSymbol D M' g) :
    IsOneLoopTorusSymbol D (M + M') fun q p ↦ f q p - g q p := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem finsetSum {κ : Type*} (s : Finset κ) {M : κ → ℝ}
    {f : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}
    (h : ∀ i ∈ s, IsOneLoopTorusSymbol D (M i) (f i)) :
    IsOneLoopTorusSymbol D (∑ i ∈ s, M i) fun q p ↦ ∑ i ∈ s, f i q p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (ι := ι) (F := F) (D := D) le_rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **The product of two symbols**: the degrees add (Supplement `S-prop:current-terms`(d)). -/
theorem bilinear [Nonempty ι] {r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (B : E →L[ℝ] F →L[ℝ] G) (hr : IsOneLoopTorusSymbol D M r) (hf : IsOneLoopTorusSymbol D' M' f) :
    IsOneLoopTorusSymbol (D + D') (2 * ‖B‖ * M * M') fun q p ↦ B (r q p) (f q p) where
  periodic_left ℓ hℓ q p := by rw [hr.periodic_left ℓ hℓ, hf.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ q p := by rw [hr.periodic_right ℓ hℓ, hf.periodic_right ℓ hℓ]
  continuousOn := B.continuous₂.comp_continuousOn (hr.continuousOn.prodMk hf.continuousOn)
  bound := hr.bound.bilinear₂ B hf.bound

/-! ### Composites of operator-valued symbols -/

section CompL

variable {𝕜 U V W : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- Composition of operators, as a real bilinear map, has the norm at most `1`. -/
private theorem norm_compL_restrictScalars_le :
    ‖(ContinuousLinearMap.compL 𝕜 U V W).bilinearRestrictScalars ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun S T ↦ by
    simpa using S.opNorm_comp_le T

/-- **The composite of two operator-valued symbols**: the degrees add
(Supplement `S-prop:current-terms`(d)). -/
theorem comp [Nonempty ι] {S : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → V →L[𝕜] W}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → U →L[𝕜] V} (hS : IsOneLoopTorusSymbol D M S)
    (hT : IsOneLoopTorusSymbol D' M' T) :
    IsOneLoopTorusSymbol (D + D') (2 * M * M') fun q p ↦ S q p ∘L T q p := by
  refine (bilinear ((ContinuousLinearMap.compL 𝕜 U V W).bilinearRestrictScalars ℝ) hS hT).mono ?_
  have := hS.nonneg
  have := hT.nonneg
  gcongr
  nlinarith [norm_compL_restrictScalars_le (𝕜 := 𝕜) (U := U) (V := V) (W := W)]

/-- **The composite of two operator-valued singular factors**: the degrees add. -/
theorem _root_.CoreLean.WilsonLoop.IsSingularFactor.comp [Nonempty ι] {a b : ℝ}
    {S : EuclideanSpace ℝ ι → V →L[𝕜] W} {T : EuclideanSpace ℝ ι → U →L[𝕜] V}
    (hS : IsSingularFactor a M S) (hT : IsSingularFactor b M' T) :
    IsSingularFactor (a + b) (2 * M * M') fun q ↦ S q ∘L T q := by
  refine (hT.bilinear ((ContinuousLinearMap.compL 𝕜 U V W).bilinearRestrictScalars ℝ) hS).mono ?_
  have := hS.nonneg
  have := hT.nonneg
  gcongr
  nlinarith [norm_compL_restrictScalars_le (𝕜 := 𝕜) (U := U) (V := V) (W := W)]

end CompL

/-! ### The summands on the tori -/

section Fibre

variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F} {α : Type*}

/-- **A periodic one-loop integrand as a one-loop fibre symbol** along any family of tori, with its
values at the momenta of the torus as summands (Supplement `S-sec:symbols`, "Symbols"). -/
@[simps]
def fibreSymbol (h : IsOneLoopTorusSymbol D M f) (l : Filter α) (K : α → ℕ) [∀ a, NeZero (K a)] :
    OneLoopFibreSymbol l K d F D M where
  fibre a q χ := f (torusMomentum (planeWaveAddEquiv.symm χ)) (torusMomentum q)
  symbol := f
  isSymbol := ⟨h.periodic_left, h.periodic_right, h.continuousOn, .of_forall fun a q q' _ ↦ by
    rw [← planeWaveAddEquiv_apply, AddEquiv.symm_apply_apply]⟩
  bound := h.bound

theorem fibreSymbol_fibre_planeWave (h : IsOneLoopTorusSymbol D M f) (l : Filter α) (K : α → ℕ)
    [∀ a, NeZero (K a)] (a : α) (q q' : Fin d → ZMod (K a)) :
    (h.fibreSymbol l K).fibre a q (planeWave q') = f (torusMomentum q') (torusMomentum q) := by
  rw [fibreSymbol_fibre, ← planeWaveAddEquiv_apply, AddEquiv.symm_apply_apply]

/-- **The summand at the shifted character** `χ - ψ_q`, `χ = ψ_{q'}`, is the value at `(q' - p, p)`,
`p` the momentum of `q`. -/
theorem fibreSymbol_fibre_sub (h : IsOneLoopTorusSymbol D M f) (l : Filter α) (K : α → ℕ)
    [∀ a, NeZero (K a)] (a : α) (q q' : Fin d → ZMod (K a)) :
    (h.fibreSymbol l K).fibre a q (planeWave q' - planeWave q) =
      f (torusMomentum q' - torusMomentum q) (torusMomentum q) := by
  rw [← planeWaveAddEquiv_apply, ← planeWaveAddEquiv_apply, ← map_sub, planeWaveAddEquiv_apply,
    fibreSymbol_fibre_planeWave]
  have hm := torusMomentum_add_sub_mem_cubicLattice (q' - q) q
  rw [sub_add_cancel] at hm
  have := h.periodic_left _ hm (torusMomentum (q' - q)) (torusMomentum q)
  have h' := h.periodic_left _ hm (torusMomentum q' - torusMomentum q -
    (torusMomentum q' - (torusMomentum (q' - q) + torusMomentum q))) (torusMomentum q)
  rw [sub_add_cancel] at h'
  rw [h']
  congr 1
  abel

end Fibre

end IsOneLoopTorusSymbol

/-! ### Traces and means -/

section Trace

variable {F V D : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup V] [Module ℂ V] [Fintype D] (e : RealForm F V)

/-- The trace of the operators on a cell, as a real linear form on the operators of `ℓ²`. -/
private def cellTraceCLM :
    (PiLp 2 (fun _ : D ↦ e.WithInner) →L[ℂ] PiLp 2 fun _ : D ↦ e.WithInner) →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap
    (LinearMap.trace ℂ (D → V) ∘ₗ (e.cellL e).symm.toLinearMap)).restrictScalars ℝ

private theorem cellTraceCLM_cellL (T : Module.End ℂ (D → V)) :
    cellTraceCLM e (e.cellL e T) = LinearMap.trace ℂ (D → V) T := by
  simp only [cellTraceCLM, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

private theorem norm_cellTraceCLM_le :
    ‖cellTraceCLM (D := D) e‖ ≤ finrank ℂ (D → V) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ ?_
  obtain ⟨T, rfl⟩ := (e.cellL e).surjective T
  rw [cellTraceCLM_cellL]
  have : FiniteDimensional ℂ (D → V) := (e.cellEquiv D).symm.finiteDimensional
  refine LinearMap.norm_trace_le_of_norm_comp_le T (ι := (e.cellEquiv D).toLinearMap)
    (e.cellEquiv D).injective fun x ↦ ?_
  simpa using (e.cellL e T).le_opNorm (e.cellEquiv D x)

/-- The trace of a one-loop symbol of operators on a cell, with the dimension as a factor. -/
theorem IsOneLoopTorusSymbol.trace {ι : Type*} [Fintype ι] [Nonempty ι] {d C : ℝ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Module.End ℂ (D → V)}
    (hf : IsOneLoopTorusSymbol d C fun q p ↦ e.cellL e (f q p)) :
    IsOneLoopTorusSymbol d (finrank ℂ (D → V) * C) fun q p ↦
      LinearMap.trace ℂ (D → V) (f q p) := by
  have hC := hf.nonneg
  have h := hf.clm_comp (cellTraceCLM e)
  simp only [cellTraceCLM_cellL] at h
  exact h.mono (by gcongr; exact norm_cellTraceCLM_le e)

end Trace

/-- The mean of finitely many one-loop symbols has their constant. -/
theorem IsOneLoopTorusSymbol.mean {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ} {d C : ℝ}
    (hC : 0 ≤ C) {f : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℂ}
    (hf : ∀ i, IsOneLoopTorusSymbol d C (f i)) :
    IsOneLoopTorusSymbol d C fun q p ↦ (n : ℂ)⁻¹ * ∑ i, f i q p := by
  refine ((IsOneLoopTorusSymbol.finsetSum Finset.univ fun i _ ↦ hf i).const_smul
    (n : ℂ)⁻¹).mono ?_
  rcases eq_or_ne n 0 with rfl | h
  · simpa using hC
  · simp [h]

end CoreLean.WilsonLoop
