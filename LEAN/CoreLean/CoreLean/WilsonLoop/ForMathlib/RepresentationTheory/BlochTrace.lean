module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.TraceCompression
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochLogDet
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification

/-!
# The traces of the real Bloch blocks as sums of complex fibre traces

Let `ρ` be a representation of a finite abelian group `H` (the translations of a torus) on a
real inner product space `V` (the real fields), `W` a complexification of `V` (a real form
`e : RealForm V W`, `W = V ⊕ iV`), and `σ` a complex representation on `W` which the inclusion
`V → W` intertwines with `ρ` (`RealForm.IsComplexification e ρ σ`).  For a character `χ` of `H`
the **fibre trace** of a real operator `f` of `V` is `tr(Q_χ f̃)`, with the complex linear extension
`f̃` of `f` and the isotypic projection `Q_χ` of `σ` (`Representation.fibreTrace`): for an operator
commuting with `ρ` it is the trace of its Bloch fibre at the quasi-momentum `χ`, that is of its
symbol.

The trace of the block `f_𝒪` of an operator which commutes with the translations `T_p = ker ψ₀`
on the real Bloch block `X_𝒪` of a pair `{𝒪, -𝒪}` of cosets of `ℤψ₀` is the sum of the fibre traces
of `f` over the characters `χ ∈ 𝒪 ∪ (-𝒪)`
(`Representation.IsKerIntertwining.ofReal_trace_blochBlockMap`), and the sum over a set of pairs
of these traces is the sum of the fibre traces over the characters of these pairs; over the pairs
`𝒪 ≠ ℤψ₀` it is the sum over the characters `χ ∉ ℤψ₀`
(`Representation.IsKerIntertwining.ofReal_sum_trace_blochBlockMap`).  With the second derivative of
the coset sums of `log det` (`Representation.hasDerivAt_deriv_sum_log_det_blochBlockMap`) this is
Supplement `S-sec:symbols`, "Symbols": "on the coset `𝒪 ≠ ℤp` the second-order coefficient in `t`
of each quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", and
"the sets `𝒪 ∪ (-𝒪)` with `𝒪 ≠ ℤp` partition the `p' ∉ ℤp`"
(`Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap`).

## Main definitions

* `Representation.fibreTrace σ e χ f`: `tr(Q_χ f̃)`, the trace of the Bloch fibre of `f` at `χ`.

## Main statements

* `Representation.extend_realIsotypicProj`: the complex extension of the real isotypic projection
  of a set `s = -s` of characters is `Σ_{χ ∈ s} Q_χ`.
* `Representation.ofReal_trace_realIsotypicProj_comp`: `tr(P_s f) = Σ_{χ ∈ s} tr(Q_χ f̃)`.
* `Representation.fibreTrace_eq_trace_blochFibre`,
  `Representation.IsIntertwiningMap.fibreTrace_translation`: on the fields of a set with a
  fundamental chart, the fibre trace is the trace of a Bloch fibre on the cell.
* `Representation.IsKerIntertwining.ofReal_trace_blochBlockMap`:
  `tr f_𝒪 = Σ_{χ ∈ 𝒪 ∪ (-𝒪)} tr(Q_χ f̃)`.
* `AddChar.sum_sum_blochPair`, `AddChar.sum_nonzeroBlochPairs_sum_blochPair`: the pairs of a set
  partition their characters; the pairs `𝒪 ≠ ℤψ₀` partition the `χ ∉ ℤψ₀`.
* `Representation.isKerIntertwining_of_hasDerivAt`: the derivative of a curve of operators which
  commute with `T_p` commutes with `T_p`.
* `Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap`: the second derivative of
  `Σ_{𝒪 ∈ s} log det A_𝒪` is `Σ_χ [tr(Q_χ (bA'')~) - tr(Q_χ (bA'bA')~)]` over the characters of
  the pairs of `s` (for `s` the pairs `𝒪 ≠ ℤψ₀`, over the `χ ∉ ℤψ₀`) for a block
  inverse `b` of `A` (it exists: `differentiableAt_deriv_sum_log_det_blochBlockMap`), and
  `…_of_eventually` for a curve which commutes with `T_p` near `t`.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace AddChar

variable {G : Type*} [AddCommGroup G] [Fintype G] (ψ₀ : AddChar G ℂ)

omit [Fintype G] in
/-- **The pairs `{𝒪, -𝒪}` of a set `s` of pairs partition the characters of these pairs**: a sum
over the characters `χ` whose pair `ψ₀.blochPair χ` lies in `s` is the sum over the pairs of `s` of
the sums over their characters. -/
theorem sum_sum_blochPair [Finite G] {M : Type*} [AddCommMonoid M]
    (s : Finset (Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀))) (g : AddChar G ℂ → M) :
    ∑ j ∈ s, ∑ χ with ψ₀.blochPair χ = j, g χ = ∑ χ with ψ₀.blochPair χ ∈ s, g χ := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := ψ₀.blochPair) fun χ hχ ↦ (mem_filter.1 hχ).2]
  refine sum_congr rfl fun j hj ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext χ
  simp only [mem_filter, mem_univ, true_and, iff_and_self]
  rintro rfl
  exact hj

/-- The characters whose pair is a pair `{𝒪, -𝒪}` with `𝒪 ≠ ℤψ₀` are the characters `χ ∉ ℤψ₀`
(`AddChar.blochPair_mem_nonzeroBlochPairs_iff`). -/
theorem filter_blochPair_mem_nonzeroBlochPairs :
    univ.filter (fun χ ↦ ψ₀.blochPair χ ∈ ψ₀.nonzeroBlochPairs) =
      univ.filter (· ∉ AddSubgroup.zmultiples ψ₀) := by
  ext χ
  simp [blochPair_mem_nonzeroBlochPairs_iff]

/-- **A sum over the characters off `ℤψ₀` of a function supported on the characters of a set of
pairs `𝒪 ≠ ℤψ₀`** is the sum over the characters of these pairs. -/
theorem sum_indicator_blochPair_mem {M : Type*} [AddCommMonoid M]
    {s : Finset (Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hs : s ⊆ ψ₀.nonzeroBlochPairs) (g : AddChar G ℂ → M) :
    ∑ χ with χ ∉ AddSubgroup.zmultiples ψ₀, {χ | ψ₀.blochPair χ ∈ s}.indicator g χ =
      ∑ χ with ψ₀.blochPair χ ∈ s, g χ := by
  classical
  rw [← filter_blochPair_mem_nonzeroBlochPairs, sum_filter, sum_filter]
  refine sum_congr rfl fun χ _ ↦ ?_
  by_cases h : ψ₀.blochPair χ ∈ s
  · simp [h, hs h]
  · simp [h]

/-- **The pairs `{𝒪, -𝒪}` of cosets `𝒪 ≠ ℤψ₀` partition the characters `χ ∉ ℤψ₀`** (Supplement
`S-sec:symbols`, "Symbols": "the sets `𝒪 ∪ (-𝒪)` with `𝒪 ≠ ℤp` partition the `p' ∉ ℤp`"). -/
theorem sum_nonzeroBlochPairs_sum_blochPair {M : Type*} [AddCommMonoid M]
    (g : AddChar G ℂ → M) :
    ∑ j ∈ ψ₀.nonzeroBlochPairs, ∑ χ with ψ₀.blochPair χ = j, g χ =
      ∑ χ with χ ∉ AddSubgroup.zmultiples ψ₀, g χ := by
  rw [sum_sum_blochPair, filter_blochPair_mem_nonzeroBlochPairs]

end AddChar

namespace Representation

section Fibre

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℂ (Multiplicative H) W}

/-- **The fibre trace** `tr(Q_χ f̃)` of a real operator `f` at a character `χ`: the trace of the
complex linear extension `f̃` of `f` (`RealForm.extend`) composed with the isotypic projection
`Q_χ` of `σ`.  For an operator commuting with the translations it is the trace of its Bloch fibre
at the quasi-momentum `χ`, the trace of its symbol (Supplement `S-sec:symbols`, "Symbols"). -/
def fibreTrace (σ : Representation ℂ (Multiplicative H) W) (e : RealForm V W) (χ : AddChar H ℂ) :
    (V →ₗ[ℝ] V) →ₗ[ℝ] ℂ :=
  ((LinearMap.trace ℂ W).restrictScalars ℝ ∘ₗ (σ.isotypicProj χ).compRight ℝ) ∘ₗ
    e.extendAlgHom.toLinearMap

theorem fibreTrace_apply (e : RealForm V W) (χ : AddChar H ℂ) (f : V →ₗ[ℝ] V) :
    σ.fibreTrace e χ f = LinearMap.trace ℂ W (σ.isotypicProj χ ∘ₗ e.extend f) := by
  rw [← RealForm.extendAlgHom_apply]
  rfl

variable {e : RealForm V W}

/-- **The complex extension of a real isotypic projection** of a set `s` of characters closed
under `χ ↦ -χ` is `Σ_{χ ∈ s} Q_χ` (`map_realIsotypicProj`). -/
theorem extend_realIsotypicProj (hρσ : e.IsComplexification ρ σ) {s : Finset (AddChar H ℂ)}
    (hs : ∀ χ ∈ s, -χ ∈ s) : e.extend (ρ.realIsotypicProj s) = ∑ χ ∈ s, σ.isotypicProj χ :=
  (e.eq_extend_of_incl fun a ↦ by rw [LinearMap.sum_apply, map_realIsotypicProj hs hρσ]).symm

/-- **The trace of a real isotypic projection times an operator is the sum of the fibre traces**:
`tr(P_s f) = Σ_{χ ∈ s} tr(Q_χ f̃)` for `s` closed under `χ ↦ -χ`. -/
theorem ofReal_trace_realIsotypicProj_comp [FiniteDimensional ℂ W]
    (hρσ : e.IsComplexification ρ σ) {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s)
    (f : V →ₗ[ℝ] V) :
    (LinearMap.trace ℝ V (ρ.realIsotypicProj s ∘ₗ f) : ℂ) = ∑ χ ∈ s, σ.fibreTrace e χ f := by
  rw [← e.trace_extend, e.extend_comp, extend_realIsotypicProj hρσ hs]
  exact (congrArg _ (sum_mul ..)).trans (map_sum ..)

/-- **The fibre trace is the trace of a Bloch fibre**: for the translations of the complex fields
`X → V'` of a finite set `X` with a fundamental chart `c`, and every real operator `f`,
`tr(Q_χ f̃)` is the trace of the Bloch fibre of `Q_χ f̃` on the functions on the cell
(`trace_isotypicProj_comp_eq_trace_blochFibre`; Supplement `S-sec:symbols`, "Symbols"). -/
theorem fibreTrace_eq_trace_blochFibre {D X V' : Type*} [AddAction H X] [Finite X]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    (c : AddAction.FundamentalChart H D X) (e : RealForm V (X → V')) (χ : AddChar H ℂ)
    (f : V →ₗ[ℝ] V) :
    (translation ℂ V' H X).fibreTrace e χ f = LinearMap.trace ℂ (D → V')
      (blochFibre c c χ ((translation ℂ V' H X).isotypicProj χ ∘ₗ e.extend f)) := by
  rw [fibreTrace_apply, trace_isotypicProj_comp_eq_trace_blochFibre c]

/-- **The fibre trace of an operator commuting with the translations is the trace of its Bloch
fibre**: for translations which complexify `ρ`, and `f` commuting with `ρ`, `tr(Q_χ f̃)` is the
trace of the Bloch fibre of `f̃` on the functions on the cell
(`IsIntertwiningMap.trace_isotypicProj_comp`): the trace of the symbol of `f` at the
quasi-momentum `χ` (Supplement `S-sec:symbols`, "Symbols"). -/
theorem IsIntertwiningMap.fibreTrace_translation {D X V' : Type*} [AddAction H X] [Finite X]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    (c : AddAction.FundamentalChart H D X) {e : RealForm V (X → V')}
    (hρσ : e.IsComplexification ρ (translation ℂ V' H X)) (χ : AddChar H ℂ) {f : V →ₗ[ℝ] V}
    (hf : ρ.IsIntertwiningMap ρ f) :
    (translation ℂ V' H X).fibreTrace e χ f =
      LinearMap.trace ℂ (D → V') (blochFibre c c χ (e.extend f)) := by
  rw [fibreTrace_apply]
  exact (hρσ.isIntertwiningMap_extend hf).trace_isotypicProj_comp c χ

end Fibre

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℂ (Multiplicative H) W} {e : RealForm V W}

/-- **The trace of the block of an operator which commutes with `T_p` is the sum of its fibre
traces over the characters of the pair**: `tr f_𝒪 = Σ_{χ ∈ 𝒪 ∪ (-𝒪)} tr(Q_χ f̃)` for the pair `j`
of cosets of `ℤψ₀` (`trace_restrict_range_eq_trace_comp`, `ofReal_trace_realIsotypicProj_comp`). -/
theorem IsKerIntertwining.ofReal_trace_blochBlockMap (hρσ : e.IsComplexification ρ σ)
    {ψ₀ : AddChar H ℂ} {f : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (LinearMap.trace ℝ (ρ.blochBlock ψ₀ j) (blochBlockMap ρ ρ ψ₀ f j) : ℂ) =
      ∑ χ with ψ₀.blochPair χ = j, σ.fibreTrace e χ f := by
  rw [hf.blochBlockMap_eq_restrict, LinearMap.trace_restrict_range_eq_trace_comp
    ((ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).idem j), realBlochProj,
    ofReal_trace_realIsotypicProj_comp hρσ (by simp [AddChar.blochPair_neg])]

/-- **The sum of the traces of the blocks of a set `s` of pairs of an operator which commutes with
`T_p` is the sum of its fibre traces over the characters of these pairs**; for the pairs
`𝒪 ≠ ℤψ₀` (`s = ψ₀.nonzeroBlochPairs`) these are the characters `χ ∉ ℤψ₀`
(`AddChar.filter_blochPair_mem_nonzeroBlochPairs`). -/
theorem IsKerIntertwining.ofReal_sum_trace_blochBlockMap (hρσ : e.IsComplexification ρ σ)
    {ψ₀ : AddChar H ℂ} {f : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))) :
    (∑ j ∈ s, LinearMap.trace ℝ (ρ.blochBlock ψ₀ j) (blochBlockMap ρ ρ ψ₀ f j) : ℂ) =
      ∑ χ with ψ₀.blochPair χ ∈ s, σ.fibreTrace e χ f := by
  simp_rw [hf.ofReal_trace_blochBlockMap hρσ]
  exact ψ₀.sum_sum_blochPair s _

/-! ### The second-order coefficient of the coset sums of `log det` -/

variable {ψ₀ : AddChar H ℂ}

omit [FiniteDimensional ℂ W] in
/-- The product of the blocks of `Y` and of an operator `X` which commutes with `T_p` is the
block of `Y X`. -/
theorem IsKerIntertwining.blochBlockMapL_mul {X : V →L[ℝ] V}
    (hX : ρ.IsKerIntertwining ρ ψ₀ (X : V →ₗ[ℝ] V)) (Y : V →L[ℝ] V)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.blochBlockMapL ψ₀ j Y * ρ.blochBlockMapL ψ₀ j X = ρ.blochBlockMapL ψ₀ j (Y * X) := by
  ext1 v
  exact congr($((hX.blochBlockMap_comp (Y : V →ₗ[ℝ] V) j).symm) v)

omit [Fintype H] [FiniteDimensional ℂ W] in
/-- **The derivative of a curve of operators which commute with `T_p` commutes with `T_p`**: the
operators which commute with `T_p` form a closed subspace. -/
theorem isKerIntertwining_of_hasDerivAt {A : ℝ → V →L[ℝ] V} {A' : V →L[ℝ] V} {t : ℝ}
    (hA : HasDerivAt A A' t) (hk : ∀ᶠ u in 𝓝 t, ρ.IsKerIntertwining ρ ψ₀ (A u : V →ₗ[ℝ] V)) :
    ρ.IsKerIntertwining ρ ψ₀ (A' : V →ₗ[ℝ] V) := by
  refine isKerIntertwining_iff_commute.2 fun y hy ↦ ?_
  let R : V →L[ℝ] V := LinearMap.toContinuousLinearMap (ρ (Multiplicative.ofAdd y))
  let L : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip R - ContinuousLinearMap.mul ℝ (V →L[ℝ] V) R
  have hL (X : V →L[ℝ] V) : L X = 0 ↔ Commute (X : V →ₗ[ℝ] V) (ρ (Multiplicative.ofAdd y)) := by
    change X * R - R * X = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h ↦ congrArg ContinuousLinearMap.toLinearMap h,
      fun h ↦ ContinuousLinearMap.coe_injective h⟩
  have h0 : HasDerivAt (fun u ↦ L (A u)) 0 t :=
    (hasDerivAt_const t (0 : V →L[ℝ] V)).congr_of_eventuallyEq
      (hk.mono fun u hu ↦ (hL _).2 (isKerIntertwining_iff_commute.1 hu y hy))
  exact (hL A').1 ((L.hasFDerivAt.comp_hasDerivAt t hA).unique h0)

omit [FiniteDimensional ℂ W] in
/-- On each block `𝒪 ≠ ℤψ₀` a left block inverse `b` of `a` is the inverse of `a_𝒪`. -/
theorem IsKerIntertwining.ringInverse_blochBlockMapL {a b : V →L[ℝ] V}
    (ha : ρ.IsKerIntertwining ρ ψ₀ (a : V →ₗ[ℝ] V))
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hb : ρ.blochBlockMapL ψ₀ j (b * a) = 1) :
    IsUnit (ρ.blochBlockMapL ψ₀ j a) ∧
      Ring.inverse (ρ.blochBlockMapL ψ₀ j a) = ρ.blochBlockMapL ψ₀ j b := by
  have h1 : ρ.blochBlockMapL ψ₀ j b * ρ.blochBlockMapL ψ₀ j a = 1 := by
    rw [ha.blochBlockMapL_mul, hb]
  have h2 : ρ.blochBlockMapL ψ₀ j a * ρ.blochBlockMapL ψ₀ j b = 1 := by
    refine ContinuousLinearMap.coe_injective ?_
    have := congrArg ContinuousLinearMap.toLinearMap h1
    rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_one,
      mul_eq_one_comm] at this
    rw [ContinuousLinearMap.toLinearMap_mul, this, ContinuousLinearMap.toLinearMap_one]
  exact ⟨⟨⟨_, _, h2, h1⟩, rfl⟩, Ring.inverse_unit ⟨_, _, h2, h1⟩⟩

omit [FiniteDimensional ℂ W] in
/-- **The coset sum of `log det` has a second derivative** at `t` if `A` has the derivative `A'`
near `t`, `A'` the derivative `A''` at `t`, and `A(t)`, commuting with `T_p`, has a left inverse
on the blocks of a set `s` of pairs. -/
theorem differentiableAt_deriv_sum_log_det_blochBlockMap {A A' : ℝ → V →L[ℝ] V}
    {A'' b : V →L[ℝ] V} {t : ℝ} (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u)
    (hA' : HasDerivAt A' A'' t) (hAk : ρ.IsKerIntertwining ρ ψ₀ (A t : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL ψ₀ j (b * A t) = 1) :
    DifferentiableAt ℝ (deriv fun u ↦ ∑ j ∈ s,
      Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A u : V →ₗ[ℝ] V) j))) t :=
  (hasDerivAt_deriv_sum_log_det_blochBlockMap hA hA' fun j hj ↦
    (hAk.ringInverse_blochBlockMapL (hb j hj)).1).differentiableAt

/-- **The second derivative of the coset sum of `log det` as a sum of fibre traces** (Supplement
`S-sec:symbols`, "Symbols": "on the coset `𝒪 ≠ ℤp` the second-order coefficient in `t` of each
quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`", with "internal
lines at the quasi-momenta `p'` and `p' + p`"): let `A` have the derivative `A'` near `t`, `A'` the
derivative `A''` at `t`, let `A(t)`, `A'(t)`, `A''` commute with `T_p`, and let `b`, commuting with
`T_p`, be a left inverse of `A(t)` on the blocks of a set `s` of pairs.  Then the second
derivative of `Σ_{𝒪 ∈ s} log det A_𝒪` at `t` is `Σ_χ [tr(Q_χ (bA'')~) - tr(Q_χ (bA'bA')~)]` over the
characters `χ` of the pairs of `s`: the one-loop integrand `𝓜(χ)` summed over these characters; for
the pairs `𝒪 ≠ ℤψ₀` these are the characters off `ℤψ₀`
(`AddChar.filter_blochPair_mem_nonzeroBlochPairs`)
(`hasDerivAt_deriv_sum_log_det_blochBlockMap`, `IsKerIntertwining.ofReal_sum_trace_blochBlockMap`;
the second derivative exists, `differentiableAt_deriv_sum_log_det_blochBlockMap`).  The inverse is
asked for on the blocks only: on the block `ℤψ₀` the operators need not be invertible
(`S-sec:symbols`, "Cosets").  See `ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually` for
a curve which commutes with `T_p` near `t`. -/
theorem ofReal_deriv_deriv_sum_log_det_blochBlockMap (hρσ : e.IsComplexification ρ σ)
    {A A' : ℝ → V →L[ℝ] V} {A'' b : V →L[ℝ] V} {t : ℝ}
    (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u) (hA' : HasDerivAt A' A'' t)
    (hAk : ρ.IsKerIntertwining ρ ψ₀ (A t : V →ₗ[ℝ] V))
    (hA'k : ρ.IsKerIntertwining ρ ψ₀ (A' t : V →ₗ[ℝ] V))
    (hA''k : ρ.IsKerIntertwining ρ ψ₀ (A'' : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ ψ₀ (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL ψ₀ j (b * A t) = 1) :
    ((deriv (deriv fun u ↦ ∑ j ∈ s,
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A u : V →ₗ[ℝ] V) j))) t : ℝ) : ℂ) =
      ∑ χ with ψ₀.blochPair χ ∈ s,
        (σ.fibreTrace e χ ((b * A'' : V →L[ℝ] V) : V →ₗ[ℝ] V) -
          σ.fibreTrace e χ ((b * A' t * b * A' t : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
  have hinv (j) (hj : j ∈ s) := hAk.ringInverse_blochBlockMapL (hb j hj)
  rw [(hasDerivAt_deriv_sum_log_det_blochBlockMap hA hA' fun j hj ↦ (hinv j hj).1).deriv]
  have hbA'' : ρ.IsKerIntertwining ρ ψ₀ ((b * A'' : V →L[ℝ] V) : V →ₗ[ℝ] V) := hbk.comp hA''k
  have hbA'bA' : ρ.IsKerIntertwining ρ ψ₀ ((b * A' t * b * A' t : V →L[ℝ] V) : V →ₗ[ℝ] V) :=
    ((hbk.comp hA'k).comp hbk).comp hA'k
  simp_rw [Complex.ofReal_sum, Complex.ofReal_sub]
  rw [sum_sub_distrib, sum_sub_distrib]
  congr 1
  · rw [← hbA''.ofReal_sum_trace_blochBlockMap hρσ s]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [(hinv j hj).2, hA''k.blochBlockMapL_mul]
    rfl
  · rw [← hbA'bA'.ofReal_sum_trace_blochBlockMap hρσ s]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [(hinv j hj).2, hA'k.blochBlockMapL_mul, hbk.blochBlockMapL_mul, hA'k.blochBlockMapL_mul]
    rfl

/-- **The second derivative of the coset sum of `log det` as a sum of fibre traces, for a curve
which commutes with `T_p` near `t`** (`ofReal_deriv_deriv_sum_log_det_blochBlockMap`; its
derivatives then commute with `T_p`, `isKerIntertwining_of_hasDerivAt`). -/
theorem ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually
    (hρσ : e.IsComplexification ρ σ) {A A' : ℝ → V →L[ℝ] V} {A'' b : V →L[ℝ] V} {t : ℝ}
    (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u) (hA' : HasDerivAt A' A'' t)
    (hAk : ∀ᶠ u in 𝓝 t, ρ.IsKerIntertwining ρ ψ₀ (A u : V →ₗ[ℝ] V))
    (hbk : ρ.IsKerIntertwining ρ ψ₀ (b : V →ₗ[ℝ] V))
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))}
    (hb : ∀ j ∈ s, ρ.blochBlockMapL ψ₀ j (b * A t) = 1) :
    ((deriv (deriv fun u ↦ ∑ j ∈ s,
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ (A u : V →ₗ[ℝ] V) j))) t : ℝ) : ℂ) =
      ∑ χ with ψ₀.blochPair χ ∈ s,
        (σ.fibreTrace e χ ((b * A'' : V →L[ℝ] V) : V →ₗ[ℝ] V) -
          σ.fibreTrace e χ ((b * A' t * b * A' t : V →L[ℝ] V) : V →ₗ[ℝ] V)) := by
  have hA'k : ∀ᶠ u in 𝓝 t, ρ.IsKerIntertwining ρ ψ₀ (A' u : V →ₗ[ℝ] V) := by
    filter_upwards [hA, hAk.eventually_nhds] with u hu hku
    exact isKerIntertwining_of_hasDerivAt hu hku
  exact ofReal_deriv_deriv_sum_log_det_blochBlockMap hρσ hA hA' hAk.self_of_nhds
    hA'k.self_of_nhds (isKerIntertwining_of_hasDerivAt hA' hA'k) hbk hb

end Representation
