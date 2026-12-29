module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Line
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace

/-!
# The one-loop form of a fibre

Let `ρ` be a representation of a finite abelian group `H` (the translations of a torus) on a real
inner product space `V`, `σ` a complexification of it on `W` (`RealForm.IsComplexification e ρ σ`),
and `A : X → (V →L V)` a family of operators of `V` (the operators of a level at the background
`U(B)`, `B ∈ X`), with first and second order terms `A₁ = DA(0)` and `A₂ = D²A(0)`.  For a
character `χ` and an operator `b` (a block inverse of `A(0)`), the **one-loop form of the fibre
`χ`** is the bilinear form
`Φ_χ(x, y) = tr(Q_χ (b A₂[x, y])~) - tr(Q_χ (b A₁[x] b A₁[y])~)`
on `X` (`Representation.fibreOneLoopForm`): a vertex term and a bubble term, read on the Bloch
fibre at the quasi-momentum `χ` (`Representation.fibreTrace`).  It is the integrand of Supplement
`S-sec:symbols`, "Symbols": "on the coset `𝒪 ≠ ℤp` the second-order coefficient in `t` of each
quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜` is the
one-loop integrand of its Bloch form, with internal lines at the quasi-momenta `p'` and `p' + p`".

The form `Φ_χ` is not symmetric: `A₁[x]` and `A₁[y]` move between the fibres of a coset of `ℤψ₀`.
Its sum over the characters of a set of pairs `{𝒪, -𝒪}`, such as the characters `χ ∉ ℤψ₀`, is
symmetric (`Representation.sum_fibreOneLoopForm_comm`), the sum of the bubbles being a trace on the
blocks of these pairs.

## Main definitions

* `Representation.fibreTraceL σ e χ`: the fibre trace `f ↦ tr(Q_χ f̃)` as a continuous linear form
  on the operators.
* `Representation.fibreOneLoopForm σ e χ b A₁ A₂`: the one-loop form `Φ_χ` of the fibre `χ`;
  `Representation.fibreOneLoopForm_eq_trace_blochFibre`: its two terms are traces of Bloch fibres
  on the cell of a fundamental chart.

## Main statements

* `Representation.fibreOneLoopForm_bilinearComp`: the form along a linear map of the backgrounds.
* `Representation.contDiffAt_sum_log_det_blochBlockMap`: a coset sum of `log det` of the blocks of
  a family of class `C²` is of class `C²` where the blocks are invertible.
* `Representation.isKerIntertwining_fderiv`: the first derivative of a family which commutes with
  `T_p` near `0` commutes with `T_p`.
* `Representation.IsKerIntertwining.sum_fibreTrace_comp_comm`: the sum of the fibre traces over
  the characters of a set of pairs of a product of operators commuting with `T_p` does not depend
  on the order.
* `Representation.sum_fibreOneLoopForm_comm`: `Σ_χ Φ_χ` over the characters of a set of pairs is
  symmetric.
* `Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_comp_smul`: **along every line
  `t ↦ t x`, the second derivative of `Σ_{𝒪 ∈ s} log det A(t x)_𝒪` at `0` is
  `Σ_χ Φ_χ(x, x)` over the characters of the pairs of `s`**, for a family which commutes with
  `T_p = ker ψ₀` near `0`; for the pairs `𝒪 ≠ ℤψ₀`, over the characters `χ ∉ ℤψ₀`.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-prop:top-level` (e).
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace Representation

variable {H V W X : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {σ : Representation ℂ (Multiplicative H) W}

/-! ### The one-loop form of a fibre -/

section Form

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : RealForm V W}

variable (σ e) in
/-- **The fibre trace as a continuous linear form on the operators**: `f ↦ tr(Q_χ f̃)`
(`Representation.fibreTrace`). -/
def fibreTraceL (χ : AddChar H ℂ) : (V →L[ℝ] V) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (σ.fibreTrace e χ ∘ₗ ContinuousLinearMap.coeLM ℝ)

@[simp]
theorem fibreTraceL_apply (χ : AddChar H ℂ) (f : V →L[ℝ] V) :
    fibreTraceL σ e χ f = σ.fibreTrace e χ (f : V →ₗ[ℝ] V) :=
  rfl

variable (σ e) in
/-- **The one-loop form of the fibre `χ`** of the first and second order terms `A₁`, `A₂` of a
family of operators (for a family `A`, `A₁ = DA(0)` and `A₂ = D²A(0)`), for an operator `b` (a
block inverse of `A(0)`): the bilinear form
`Φ_χ(x, y) = tr(Q_χ (b A₂[x, y])~) - tr(Q_χ (b A₁[x] b A₁[y])~)`
(`fibreOneLoopForm_apply`), a vertex term and a bubble term on the Bloch fibre at `χ`.  It is not
symmetric fibre by fibre; its sum over the characters of a set of pairs is
(`sum_fibreOneLoopForm_comm`). -/
def fibreOneLoopForm (χ : AddChar H ℂ) (b : V →L[ℝ] V) (A₁ : X →L[ℝ] V →L[ℝ] V)
    (A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V) : X →L[ℝ] X →L[ℝ] ℂ :=
  ContinuousLinearMap.compL ℝ X (V →L[ℝ] V) ℂ
      ((fibreTraceL σ e χ).comp (ContinuousLinearMap.mul ℝ (V →L[ℝ] V) b)) ∘L A₂ -
    ContinuousLinearMap.compL ℝ X (V →L[ℝ] V) ℂ (fibreTraceL σ e χ) ∘L
      (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).bilinearComp
        ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) b).comp A₁)
        ((ContinuousLinearMap.mul ℝ (V →L[ℝ] V) b).comp A₁)

theorem fibreOneLoopForm_apply (χ : AddChar H ℂ) (b : V →L[ℝ] V) (A₁ : X →L[ℝ] V →L[ℝ] V)
    (A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V) (x y : X) :
    fibreOneLoopForm σ e χ b A₁ A₂ x y =
      σ.fibreTrace e χ ((b * A₂ x y : V →L[ℝ] V) : V →ₗ[ℝ] V) -
        σ.fibreTrace e χ ((b * A₁ x * b * A₁ y : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  simp [fibreOneLoopForm, mul_assoc]

/-- **The one-loop form along a linear map of the backgrounds**: the form of `A₁ ∘ P` and
`A₂(P ·, P ·)` is `Φ_χ(P ·, P ·)`. -/
theorem fibreOneLoopForm_bilinearComp {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (χ : AddChar H ℂ) (b : V →L[ℝ] V) (A₁ : X →L[ℝ] V →L[ℝ] V)
    (A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V) (P : X' →L[ℝ] X) :
    fibreOneLoopForm σ e χ b (A₁ ∘L P) (A₂.bilinearComp P P) =
      (fibreOneLoopForm σ e χ b A₁ A₂).bilinearComp P P := by
  ext x y
  simp [fibreOneLoopForm_apply]

/-- **The one-loop form as traces on the cell**: for the translations of the complex fields
`Y → V'` of a finite set `Y` with a fundamental chart `c` (`AddAction.FundamentalChart`), the
two terms of `Φ_χ(x, y)` are the traces of the Bloch fibres at `χ` of `Q_χ (b A₂[x, y])~` and
`Q_χ (b A₁[x] b A₁[y])~` on the functions on the cell (`fibreTrace_eq_trace_blochFibre`): the
vertex and the bubble of the one-loop integrand of the Bloch form, with the internal lines read
on the cell. -/
theorem fibreOneLoopForm_eq_trace_blochFibre {D Y V' : Type*} [AddAction H Y] [Finite Y]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    (c : AddAction.FundamentalChart H D Y) (e : RealForm V (Y → V')) (χ : AddChar H ℂ)
    (b : V →L[ℝ] V) (A₁ : X →L[ℝ] V →L[ℝ] V) (A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V) (x y : X) :
    fibreOneLoopForm (translation ℂ V' H Y) e χ b A₁ A₂ x y =
      LinearMap.trace ℂ (D → V') (blochFibre c c χ ((translation ℂ V' H Y).isotypicProj χ ∘ₗ
          e.extend ((b * A₂ x y : V →L[ℝ] V) : V →ₗ[ℝ] V))) -
        LinearMap.trace ℂ (D → V') (blochFibre c c χ ((translation ℂ V' H Y).isotypicProj χ ∘ₗ
          e.extend ((b * A₁ x * b * A₁ y : V →L[ℝ] V) : V →ₗ[ℝ] V))) := by
  rw [fibreOneLoopForm_apply, fibreTrace_eq_trace_blochFibre c, fibreTrace_eq_trace_blochFibre c]

end Form

/-! ### The sums over the characters of a set of pairs -/

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative H) V} {e : RealForm V W} {ψ₀ : AddChar H ℂ}

/-- **A coset sum of `log det` is of class `C²`** at a point where the family `A` is of class `C²`
and the blocks of `A(x₀)` are invertible: the determinant is analytic
(`ContinuousLinearMap.contDiff_det`) and `log` smooth away from `0`. -/
theorem contDiffAt_sum_log_det_blochBlockMap {A : X → V →L[ℝ] V} {x₀ : X}
    (hA : ContDiffAt ℝ 2 A x₀) {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hu : ∀ j ∈ s, IsUnit (ρ.blochBlockMapL ψ₀ j (A x₀))) :
    ContDiffAt ℝ 2 (fun z ↦ ∑ j ∈ s,
      Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A z : V →ₗ[ℝ] V) j))) x₀ := by
  refine ContDiffAt.sum fun j hj ↦ ?_
  exact (Real.contDiffAt_log.2 (hu j hj).linearMap_det_ne_zero).comp x₀
    (ContinuousLinearMap.contDiff_det.contDiffAt.comp x₀
      ((ρ.blochBlockMapL ψ₀ j).contDiff.contDiffAt.comp x₀ hA))

omit [Fintype H] in
/-- **The first derivative of a family which commutes with `T_p` near `0` commutes with `T_p`**
(`isKerIntertwining_of_hasDerivAt` along the lines). -/
theorem isKerIntertwining_fderiv {A : X → V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0)
    (hAk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ₀ (A x : V →ₗ[ℝ] V)) (x : X) :
    ρ.IsKerIntertwining ρ ψ₀ (fderiv ℝ A 0 x : V →ₗ[ℝ] V) :=
  isKerIntertwining_of_hasDerivAt
    (by simpa using (hA.eventually_hasDerivAt_comp_smul x).self_of_nhds)
    (hAk.comp_smul_nhds_zero x)

variable [FiniteDimensional ℂ W]

/-- **The sum of the fibre traces over the characters of a set of pairs is a trace**: for
operators `f`, `g` which commute with `T_p = ker ψ₀` and a set `s` of pairs `{𝒪, -𝒪}`,
`Σ_χ tr(Q_χ (f g)~) = Σ_χ tr(Q_χ (g f)~)` over the characters `χ` of the pairs of `s`; on the
blocks of `s` it is the trace of the product of the blocks
(`IsKerIntertwining.ofReal_sum_trace_blochBlockMap`).  Fibre by fibre it is not: `f` and `g`
move between the fibres of a coset of `ℤψ₀`. -/
theorem IsKerIntertwining.sum_fibreTrace_comp_comm (hρσ : e.IsComplexification ρ σ)
    {f g : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f) (hg : ρ.IsKerIntertwining ρ ψ₀ g)
    (s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))) :
    ∑ χ with ψ₀.blochPair χ ∈ s, σ.fibreTrace e χ (f ∘ₗ g) =
      ∑ χ with ψ₀.blochPair χ ∈ s, σ.fibreTrace e χ (g ∘ₗ f) := by
  rw [← IsKerIntertwining.ofReal_sum_trace_blochBlockMap hρσ (hf.comp hg),
    ← IsKerIntertwining.ofReal_sum_trace_blochBlockMap hρσ (hg.comp hf)]
  refine sum_congr rfl fun j _ ↦ congrArg Complex.ofReal ?_
  rw [hg.blochBlockMap_comp, hf.blochBlockMap_comp]
  exact LinearMap.trace_comp_comm' _ _

/-- **The sum of the one-loop forms of the fibres of a set of pairs is symmetric**, for a symmetric
second order term `A₂` (Schwarz), and a first order term `A₁` and an operator `b` which commute
with `T_p = ker ψ₀`: the vertex terms are symmetric fibre by fibre, and the sum of the bubbles is
by cyclicity (`IsKerIntertwining.sum_fibreTrace_comp_comm`). -/
theorem sum_fibreOneLoopForm_comm (hρσ : e.IsComplexification ρ σ) {b : V →L[ℝ] V}
    {A₁ : X →L[ℝ] V →L[ℝ] V} {A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V}
    (hbk : ρ.IsKerIntertwining ρ ψ₀ (b : V →ₗ[ℝ] V))
    (hA₁ : ∀ x, ρ.IsKerIntertwining ρ ψ₀ (A₁ x : V →ₗ[ℝ] V)) (hA₂ : ∀ x y, A₂ x y = A₂ y x)
    (s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))) (x y : X) :
    ∑ χ with ψ₀.blochPair χ ∈ s, fibreOneLoopForm σ e χ b A₁ A₂ x y =
      ∑ χ with ψ₀.blochPair χ ∈ s, fibreOneLoopForm σ e χ b A₁ A₂ y x := by
  simp only [fibreOneLoopForm_apply, sum_sub_distrib, hA₂ x y]
  congr 1
  have h := IsKerIntertwining.sum_fibreTrace_comp_comm (σ := σ) hρσ (hbk.comp (hA₁ x))
    (hbk.comp (hA₁ y)) s
  simpa [Module.End.mul_eq_comp, LinearMap.comp_assoc] using h

/-- **The second derivative of a coset sum of `log det` along a line is the sum of the one-loop
forms of the fibres of its pairs** (Supplement `S-sec:symbols`, "Symbols"): for a family `A` of
class `C²` at `0` which commutes with `T_p = ker ψ₀` near `0`, and an operator `b` commuting with
`T_p` which inverts `A(0)` on the blocks of a set `s` of pairs, along every line `t ↦ t x`
`∂_t² Σ_{𝒪 ∈ s} log det A(t x)_𝒪 |_{t=0} = Σ_χ Φ_χ(x, x)` over the characters `χ` of the pairs
of `s`, `Φ_χ` the one-loop form of `DA(0)` and `D²A(0)`
(`ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually` along the line).  For the pairs
`𝒪 ≠ ℤψ₀` these are the characters `χ ∉ ℤψ₀`. -/
theorem ofReal_deriv_deriv_sum_log_det_blochBlockMap_comp_smul (hρσ : e.IsComplexification ρ σ)
    {A : X → V →L[ℝ] V} {b : V →L[ℝ] V} (hA : ContDiffAt ℝ 2 A 0)
    (hAk : ∀ᶠ x in 𝓝 0, ρ.IsKerIntertwining ρ ψ₀ (A x : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ ψ₀ (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL ψ₀ j (b * A 0) = 1) (x : X) :
    ((deriv (deriv fun t : ℝ ↦ ∑ j ∈ s,
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A (t • x) : V →ₗ[ℝ] V) j))) 0 : ℝ) : ℂ) =
      ∑ χ with ψ₀.blochPair χ ∈ s,
        fibreOneLoopForm σ e χ b (fderiv ℝ A 0) (fderiv ℝ (fderiv ℝ A) 0) x x := by
  rw [ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually hρσ
    (A := fun t : ℝ ↦ A (t • x)) (hA.eventually_hasDerivAt_comp_smul x)
    (hA.hasDerivAt_fderiv_comp_smul x x) (hAk.comp_smul_nhds_zero x) hbk
    (by simpa only [zero_smul] using hb)]
  simp [fibreOneLoopForm_apply]

end Representation
