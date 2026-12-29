module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Bounds on Bochner integrals: seminorms, closed subspaces, series

Facts about the Bochner integral which Mathlib has only for norms, for convex sets of a
probability measure, or for countable families.

* A continuous linear map fixing the values of a function on a set fixes its integral there
  (`ContinuousLinearMap.map_setIntegral_eq_of_eqOn`).
* A continuous seminorm of an integral is at most the integral of the seminorm
  (`Seminorm.apply_integral_le`), from Hahn–Banach: a continuous seminorm is the supremum of the
  continuous linear functionals below it (`Seminorm.exists_clm_le_apply_eq`).  For a norm this is
  `MeasureTheory.norm_integral_le_integral_norm`.
* The integral of a function with values in a closed subspace lies in the subspace
  (`Submodule.integral_mem`), through the quotient map.  Mathlib has it for convex closed sets and
  probability measures (`Convex.integral_mem`).
* `∫ f ≤ (∫⁻ (g)₊).toReal` for `f ≤ g` almost everywhere, with no measurability of `g`
  (`MeasureTheory.integral_le_toReal_lintegral_ofReal`, and `..._mul` for `f ≤ gA`): bounds of
  integrals by numbers which are
  only known to be measurable after the fact.
* For `f` with values in `𝕜`, `f ≥ 0` almost everywhere, `‖∫ f‖ = ∫ ‖f‖`
  (`MeasureTheory.norm_integral_of_nonneg_ae`), so that the integral of `f • W` with `‖W‖ ≤ M`
  almost everywhere is at most `M ‖∫ f‖` (`MeasureTheory.norm_integral_smul_le_of_nonneg_ae`): a
  mean of `W` keeps the bound of `W`.  If `∫ f = 0`, then `∫ f • W = 0` for every `W`
  (`MeasureTheory.integral_smul_eq_zero_of_nonneg_ae`).
* A series of functions continuous on a set `s` of a second countable space, converging at every
  point of `s`, has only countably many terms which do not vanish on `s`
  (`exists_countable_forall_eq_zero_of_continuousOn`), so that it can be integrated term by term
  over `s` under a bound of the lower integral of the series of norms
  (`MeasureTheory.hasSum_setIntegral_of_continuousOn`), for an index type of any cardinality.
  Mathlib's `MeasureTheory.hasSum_integral_of_summable_integral_norm` asks the index type to be
  countable; without continuity the statement is false for uncountable index types (the indicator
  functions of the points of `[0, 1]`).

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) these are the steps "integrating (W1) over
`x`" and "summation and integration may be exchanged" of the proof of `lem:square-root-walks`,
where the families of walk terms of the resolvents `(x + Γ)^{-1}` are integrated in `x`; the
index sets of the families are arbitrary.

## Implementation notes

Mathlib candidates: the first in `Mathlib/Analysis/LocallyConvex/WithSeminorms.lean` or next to
`norm_integral_le_integral_norm`, the second in
`Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`, the others in
`Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Seminorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A continuous seminorm is attained by a continuous linear functional below it**
(Hahn–Banach, `Module.Dual.exists_continuous_extension_of_le_seminorm_real`, from the functional
`c v ↦ c p(v)` on the line through `v`): for every `v` there is a continuous real linear
functional `ℓ ≤ p` with `ℓ v = p v`. -/
theorem exists_clm_le_apply_eq (p : Seminorm ℝ E) (hp : Continuous p) (v : E) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ v = p v ∧ ∀ x, ℓ x ≤ p x := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp, fun x ↦ by simp⟩
  let f := LinearPMap.mkSpanSingleton' (σ := RingHom.id ℝ) v (p v) fun c hc ↦ by
    rw [(smul_eq_zero.1 hc).resolve_right hv, map_zero, zero_smul]
  obtain ⟨g, hgv, hgp⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real f.domain
    f.toFun hp fun ⟨x, hx⟩ ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      change f ⟨c • v, hx⟩ ≤ p (c • v)
      rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, map_smul_eq_mul, smul_eq_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (apply_nonneg p v)
  exact ⟨g, (hgv ⟨v, Submodule.mem_span_singleton_self v⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _), fun x ↦ (le_abs_self _).trans (hgp x)⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **A continuous seminorm of an integral is at most the integral of the seminorm**:
`p(∫ f) ≤ ∫ p ∘ f` (for a norm, `MeasureTheory.norm_integral_le_integral_norm`).  The functional
`ℓ ≤ p` with `ℓ(∫ f) = p(∫ f)` (`Seminorm.exists_clm_le_apply_eq`) commutes with the integral. -/
theorem apply_integral_le [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) (f : X → E) :
    p (∫ x, f x ∂μ) ≤ ∫ x, p (f x) ∂μ := by
  by_cases hf : Integrable f μ
  swap
  · rw [integral_undef hf, map_zero]
    exact integral_nonneg fun x ↦ apply_nonneg p _
  obtain ⟨ℓ, hℓ, hℓp⟩ := p.exists_clm_le_apply_eq hp (∫ x, f x ∂μ)
  obtain ⟨C, -, hC⟩ := p.bound_of_continuous_normedSpace hp
  rw [← hℓ, ← ℓ.integral_comp_comm hf]
  refine integral_mono (ℓ.integrable_comp hf) ?_ fun x ↦ hℓp (f x)
  exact Integrable.mono' (hf.norm.const_mul C) (hp.comp_aestronglyMeasurable hf.1)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (apply_nonneg p _)]; exact hC _)

end Seminorm

/-- **The integral of a function with values in a closed subspace lies in the subspace**: the
quotient map, continuous and linear, commutes with the integral. -/
theorem Submodule.integral_mem {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace X] {μ : Measure X}
    (P : Submodule 𝕜 E) (hP : IsClosed (P : Set E)) {f : X → E} (hf : ∀ᵐ x ∂μ, f x ∈ P) :
    ∫ x, f x ∂μ ∈ P := by
  by_cases hi : Integrable f μ
  swap
  · rw [integral_undef hi]
    exact P.zero_mem
  have : IsClosed (P : Set E) := hP
  have : NormedSpace ℝ (E ⧸ P) := NormedSpace.restrictScalars ℝ 𝕜 _
  rw [← Submodule.Quotient.mk_eq_zero]
  change P.mkQL _ = 0
  rw [← (P.mkQL).integral_comp_comm hi]
  refine integral_eq_zero_of_ae (hf.mono fun x hx ↦ ?_)
  simpa using hx

/-- **A continuous linear map fixing the values of a function on `s` fixes its integral over
`s`**: if `f` is integrable on `s`, `L ∫_s f = ∫_s L ∘ f`; otherwise both integrals vanish. -/
theorem ContinuousLinearMap.map_setIntegral_eq_of_eqOn {𝕜 V X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace X] {μ : Measure X} {s : Set X} (L : V →L[𝕜] V) {f : X → V}
    (hs : MeasurableSet s) (h : ∀ x ∈ s, L (f x) = f x) :
    L (∫ x in s, f x ∂μ) = ∫ x in s, f x ∂μ := by
  by_cases hf : IntegrableOn f s μ
  · rw [← L.integral_comp_comm hf]
    exact setIntegral_congr_fun hs h
  · rw [integral_undef hf, map_zero]

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **An integral is at most the lower integral of a majorant**: `∫ f ≤ (∫⁻ (g)₊).toReal` for
`f ≤ g` almost everywhere, if the lower integral is finite.  No measurability of `f` or `g` is
needed: the integral of a non-integrable `f` is `0`. -/
theorem integral_le_toReal_lintegral_ofReal {f g : X → ℝ}
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ∞) (hfg : f ≤ᵐ[μ] g) :
    ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal := by
  by_cases hf : Integrable f μ
  swap
  · rw [integral_undef hf]
    exact ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg
    (lintegral_mono_ae (hfg.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)))

/-- **An integral is at most the lower integral of a majorant times a constant**:
`∫ f ≤ (∫⁻ (g)₊).toReal · A` for `f ≤ g A` almost everywhere with `A ≥ 0`, if the lower integral
of `g` is finite (`integral_le_toReal_lintegral_ofReal`). -/
theorem integral_le_toReal_lintegral_ofReal_mul {f g : X → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hg : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ∞) (hfg : ∀ᵐ x ∂μ, f x ≤ g x * A) :
    ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal * A := by
  have h : ∫⁻ x, ENNReal.ofReal (g x * A) ∂μ =
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) * ENNReal.ofReal A := by
    simp_rw [ENNReal.ofReal_mul' hA]
    exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  have := integral_le_toReal_lintegral_ofReal
    (by rw [h]; exact ENNReal.mul_ne_top hg ENNReal.ofReal_ne_top) hfg
  rwa [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at this

section Nonneg

open scoped ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  {f : X → 𝕜}

/-- **The norm of the integral of a function which is nonnegative almost everywhere is the integral
of the norm.** -/
theorem norm_integral_of_nonneg_ae (hf : 0 ≤ᵐ[μ] f) : ‖∫ x, f x ∂μ‖ = ∫ x, ‖f x‖ ∂μ := by
  have h : ∫ x, f x ∂μ = ((∫ x, ‖f x‖ ∂μ : ℝ) : 𝕜) := by
    rw [← integral_ofReal]
    exact integral_congr_ae (hf.mono fun x hx ↦ (RCLike.norm_of_nonneg' hx).symm)
  rw [h, RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- **A bounded factor under the integral of a nonnegative function**: if `f ≥ 0` is integrable and
`‖W‖ ≤ M`, both almost everywhere, then `‖∫ f • W‖ ≤ M ‖∫ f‖`. -/
theorem norm_integral_smul_le_of_nonneg_ae (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) {W : X → E}
    {M : ℝ} (hW : ∀ᵐ x ∂μ, ‖W x‖ ≤ M) : ‖∫ x, f x • W x ∂μ‖ ≤ M * ‖∫ x, f x ∂μ‖ := by
  rw [norm_integral_of_nonneg_ae hf, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul M) (hW.mono fun x hx ↦ ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- **If the integral of a nonnegative integrable function vanishes, so does the integral of its
product with any factor**: the function vanishes almost everywhere. -/
theorem integral_smul_eq_zero_of_nonneg_ae (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ)
    (h : ∫ x, f x ∂μ = 0) (W : X → E) : ∫ x, f x • W x ∂μ = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hfi.norm).1
    ((norm_integral_of_nonneg_ae hf).symm.trans (by rw [h, norm_zero]))
  exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [norm_eq_zero.1 hx])

end Nonneg

end MeasureTheory

section ContinuousOn

variable {ι X E : Type*} [TopologicalSpace X] [SecondCountableTopology X]

/-- **A convergent series of functions continuous on a set has countably many terms which do not
vanish there**: if `X` is second countable, the `f i` are continuous on `s` and `Σ_i f i x`
converges for `x ∈ s`, all but countably many `f i` vanish on `s`.  The terms which do not vanish
at the points of a countable dense subset of `s` are countably many, and a term vanishing there
vanishes on `s` by continuity. -/
theorem exists_countable_forall_eq_zero_of_continuousOn [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [FirstCountableTopology E] [T1Space E] {f : ι → X → E}
    {s : Set X} (hf : ∀ i, ContinuousOn (f i) s) (hsum : ∀ x ∈ s, Summable fun i ↦ f i x) :
    ∃ C : Set ι, C.Countable ∧ ∀ i ∉ C, ∀ x ∈ s, f i x = 0 := by
  obtain ⟨D, hDc, hDs, hsD⟩ := TopologicalSpace.exists_countable_dense_subset s
  refine ⟨⋃ x ∈ D, Function.support fun i ↦ f i x,
    hDc.biUnion fun x hx ↦ (hsum x (hDs hx)).countable_support, fun i hi x hx ↦ ?_⟩
  simp only [mem_iUnion, Function.mem_support, not_exists, not_not] at hi
  have hD : f i '' D ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hi y hy
  exact closure_minimal hD isClosed_singleton
    (((hf i x hx).mono hDs).mem_closure_image (hsD hx))

namespace MeasureTheory

/-- **A series of functions continuous on a set is integrated term by term there**: if `X` is second
countable, the `f i` are continuous on a measurable set `s`, `Σ_i f i x = g x` for `x ∈ s`, and the
lower integral over `s` of `Σ_i ‖f i x‖` is finite, then `g` is integrable on `s` and
`Σ_i ∫_s f i = ∫_s g`.  The index type is arbitrary: only countably many `f i` do not vanish on
`s` (`exists_countable_forall_eq_zero_of_continuousOn`), and the series over them is integrated
by `MeasureTheory.hasSum_integral_of_summable_integral_norm`. -/
theorem hasSum_setIntegral_of_continuousOn [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) {f : ι → X → E} {g : X → E} (hf : ∀ i, ContinuousOn (f i) s)
    (hg : ∀ x ∈ s, HasSum (fun i ↦ f i x) (g x))
    (hfin : ∫⁻ x in s, ∑' i, ‖f i x‖ₑ ∂μ ≠ ∞) :
    IntegrableOn g s μ ∧ HasSum (fun i ↦ ∫ x in s, f i x ∂μ) (∫ x in s, g x ∂μ) := by
  obtain ⟨C, hC, hzero⟩ :=
    exists_countable_forall_eq_zero_of_continuousOn hf fun x hx ↦ (hg x hx).summable
  have : Countable C := hC.to_subtype
  have hsupp (x : X) (hx : x ∈ s) : Function.support (fun i ↦ f i x) ⊆ C := fun i hi ↦ by
    by_contra h
    exact hi (hzero i h x hx)
  have hmeas (i : ι) : AEStronglyMeasurable (f i) (μ.restrict s) := (hf i).aestronglyMeasurable hs
  have hlin : ∑' i : C, ∫⁻ x in s, ‖f i x‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_tsum fun i : C ↦ (hmeas i).eNorm]
    rwa [setLIntegral_congr_fun hs fun x hx ↦
      tsum_subtype_eq_of_support_subset (f := fun i ↦ ‖f i x‖ₑ)
      fun i hi ↦ hsupp x hx (by simpa using hi)]
  have hint (i : C) : Integrable (f i) (μ.restrict s) :=
    ⟨hmeas i, (le_tsum (fun i : C ↦ ∫⁻ x in s, ‖f i x‖ₑ ∂μ) i).trans_lt hlin.lt_top⟩
  have hgC (x : X) (hx : x ∈ s) : HasSum (fun i : C ↦ f i x) (g x) :=
    (hasSum_subtype_iff_of_support_subset (f := fun i ↦ f i x)
      (hsupp x hx)).2 (hg x hx)
  have key := hasSum_integral_of_summable_integral_norm hint <|
    (ENNReal.summable_toReal hlin).congr fun i ↦ (integral_norm_eq_lintegral_eNorm (hmeas i)).symm
  rw [setIntegral_congr_fun hs fun x hx ↦ (hgC x hx).tsum_eq] at key
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset C))
    (f := fun t x ↦ ∑ i ∈ t, f i x)
    (fun t ↦ by simpa only [← Finset.sum_apply] using
      Finset.aestronglyMeasurable_sum t fun i _ ↦ hmeas i)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx ↦ hgC x hx)), ?_⟩, ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_iff' hs).2
      (Eventually.of_forall fun x hx ↦ ?_))) hfin.lt_top
    rw [← (hg x hx).tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm
  · refine (hasSum_subtype_iff_of_support_subset fun i hi ↦ ?_).1 key
    by_contra h
    exact hi (setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hzero i h x hx)

end MeasureTheory

end ContinuousOn
