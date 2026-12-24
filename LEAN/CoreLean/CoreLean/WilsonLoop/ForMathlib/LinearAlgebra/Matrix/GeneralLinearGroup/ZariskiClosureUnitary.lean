module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.GeneralLinearGroup.ZariskiClosure
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.LocallyConstant.Algebra

@[expose] public section

/-!
# Compact groups of unitary matrices are algebraic

Let `H` be a closed subgroup of `GL_n(𝕜)`, `𝕜 = ℝ` or `ℂ`, of unitary matrices; it is compact
(`Unitary.isCompact_of_isClosed`).  Every unitary matrix outside `H` is separated from `H` by a
regular function on `GL_n(𝕜)` (a polynomial in the entries of `g` and `g⁻¹`) that vanishes on
`H`.  So the unitary elements of the Zariski closure of `H` in `GL_n(𝕜)` are those of `H`.

For `𝕜 = ℂ` the Zariski closure is the complexification `H_ℂ` of the compact group `H`, and the
statement is `H_ℂ ∩ U(n) = H`.  The name is used only as a name here: the decomposition
`H_ℂ = H exp(i𝔨)` of the complexification, `𝔨` the Lie algebra of `H`, is not proved.

## Main statements

* `Matrix.GeneralLinearGroup.exists_mem_regularFunctions_eq_integral`: the average
  `g ↦ ∫ f (g * ι k) ∂μ(k)` of the translates of a regular function `f` over a finite measure on
  a compact space is a regular function.
* `Matrix.GeneralLinearGroup.mem_of_mem_zariskiClosure_of_mem_unitaryGroup`: **a unitary element
  of the Zariski closure of a closed group `H` of unitary matrices lies in `H`**.
* `Matrix.GeneralLinearGroup.mem_zariskiClosure_iff_of_mem_unitaryGroup`: the same as an
  equivalence.

## Implementation notes

The proof is the classical one.  If `x ∉ H` is unitary, the cosets `H` and `xH` are disjoint
compact sets of unitary matrices, on which `star g = g⁻¹`, so that the regular functions
restricted to `H ∪ xH` form a star subalgebra that separates points.  By the Stone–Weierstrass
theorem a regular function `f` is within `1/3` of `0` on `H` and of `1` on `xH`.  Its average
`F g = ∫_H f (g h) dh` over the Haar measure of `H` is a regular function (the comultiplication,
`Matrix.GeneralLinearGroup.exists_sum_mul_eq_apply_mul`), constant on the cosets `gH`, within
`1/3` of `0` at `1` and of `1` at `x`; and `F - F 1` vanishes on `H` and not at `x`.

Mathlib does not have this statement; a Mathlib candidate.

## References

* C. Chevalley, *Theory of Lie Groups I*, Chapter VI, §VIII–IX.
* A. L. Onishchik, E. B. Vinberg, *Lie Groups and Algebraic Groups*, Chapter 3, §4, Theorem 5.
-/

open Matrix MeasureTheory

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The averages of a regular function are regular.**  For a regular function `f` on
`GL_n(𝕜)`, a finite measure `μ` on a compact space `K` and a continuous map `ι : K → GL_n(𝕜)`,
the function `g ↦ ∫ f (g * ι k) ∂μ(k)` is regular. -/
theorem exists_mem_regularFunctions_eq_integral {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (ι : C(K, (GL n 𝕜))) {f : C(GL n 𝕜, 𝕜)} (hf : f ∈ regularFunctions n 𝕜) :
    ∃ F ∈ regularFunctions n 𝕜, ∀ g, F g = ∫ k, f (g * ι k) ∂μ := by
  obtain ⟨m, a, b, ha, hb, hab⟩ := exists_sum_mul_eq_apply_mul hf
  refine ⟨∑ i, (∫ k, b i (ι k) ∂μ) • a i,
    sum_mem fun i _ ↦ Subalgebra.smul_mem _ (ha i) _, fun g ↦ ?_⟩
  have hint (i : Fin m) : Integrable (fun k ↦ a i g * b i (ι k)) μ :=
    (((b i).continuous.comp ι.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  simp only [hab, integral_finsetSum _ fun i _ ↦ hint i, integral_const_mul,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- **Compact groups of unitary matrices are algebraic**: a unitary element `x` of the Zariski
closure of a closed (hence compact) subgroup `H` of `GL_n(𝕜)` of unitary matrices, `𝕜 = ℝ` or
`ℂ`, lies in `H`. -/
theorem mem_of_mem_zariskiClosure_of_mem_unitaryGroup {H : Subgroup (GL n 𝕜)}
    (hHcl : IsClosed (H : Set (GL n 𝕜)))
    (hH : ∀ h ∈ H, (h : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) {x : GL n 𝕜}
    (hxu : (x : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) (hx : x ∈ zariskiClosure H) : x ∈ H := by
  have hHc : IsCompact (H : Set (GL n 𝕜)) := Unitary.isCompact_of_isClosed hHcl hH
  by_contra hxH
  have hstar (g : GL n 𝕜) (hg : (g : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) :
      star g = g⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext (mem_unitaryGroup_iff'.1 hg))
  -- the compact set `S = H ∪ xH` of unitary matrices
  set S : Set (GL n 𝕜) := (H : Set (GL n 𝕜)) ∪ (fun h ↦ x * h) '' H with hS
  have hxHc : IsCompact ((fun h ↦ x * h) '' (H : Set (GL n 𝕜))) :=
    hHc.image (continuous_const.mul continuous_id)
  have hSstar : ∀ g ∈ S, star g = g⁻¹ := by
    rintro g (hg | ⟨h, hh, rfl⟩)
    · exact hstar g (hH g hg)
    · change star (x * h) = (x * h)⁻¹
      rw [star_mul, _root_.mul_inv_rev, hstar x hxu, hstar h (hH h hh)]
  have hdisj : ∀ h ∈ H, x * h ∉ H := fun h hh hxh ↦
    hxH (by simpa using H.mul_mem hxh (H.inv_mem hh))
  have : CompactSpace S := isCompact_iff_compactSpace.1 (hHc.union hxHc)
  -- the star subalgebra of the restrictions to `S` of the regular functions
  let res : C(GL n 𝕜, 𝕜) →ₐ[𝕜] C(S, 𝕜) :=
    ContinuousMap.compRightAlgHom 𝕜 𝕜 ⟨Subtype.val, continuous_subtype_val⟩
  let A : StarSubalgebra 𝕜 C(S, 𝕜) :=
    { (regularFunctions n 𝕜).map res with
      star_mem' := by
        rintro _ ⟨f, hf, rfl⟩
        refine ⟨_, star_comp_star_mem_regularFunctions (comp_inv_mem_regularFunctions hf), ?_⟩
        ext s
        simp [res, hSstar s.1 s.2] }
  have hsep : A.SeparatesPoints := by
    intro s t hst
    obtain ⟨i, j, hij⟩ : ∃ i j, ((s : GL n 𝕜) : Matrix n n 𝕜) i j ≠
        ((t : GL n 𝕜) : Matrix n n 𝕜) i j := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hst (Subtype.ext (Units.ext (Matrix.ext h)))
    exact ⟨_, ⟨res (entry i j), ⟨entry i j, entry_mem_regularFunctions i j, rfl⟩, rfl⟩, hij⟩
  -- the function `ψ` with the values `0` on `H` and `1` on `xH`
  have hclopen : IsClopen {s : S | (s : GL n 𝕜) ∉ H} := by
    refine ⟨?_, (hHc.isClosed.preimage continuous_subtype_val).isOpen_compl⟩
    have h : {s : S | (s : GL n 𝕜) ∉ H} =
        Subtype.val ⁻¹' ((fun h ↦ x * h) '' (H : Set (GL n 𝕜))) := by
      ext ⟨s, hs⟩
      refine ⟨fun hsH ↦ hs.resolve_left hsH, ?_⟩
      rintro ⟨h, hh, rfl⟩
      exact hdisj h hh
    rw [h]
    exact hxHc.isClosed.preimage continuous_subtype_val
  let ψ : C(S, 𝕜) := (LocallyConstant.charFn 𝕜 hclopen).toContinuousMap
  -- a regular function `f` within `1/3` of `ψ` on `S`
  obtain ⟨f, hf, hfψ⟩ : ∃ f ∈ regularFunctions n 𝕜, ∀ s : S, ‖ψ s - f s‖ < 1 / 3 := by
    have hψ : ψ ∈ closure (A : Set C(S, 𝕜)) := by
      rw [← StarSubalgebra.topologicalClosure_coe,
        ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
      trivial
    obtain ⟨_, ⟨f, hf, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hψ (1 / 3) (by norm_num)
    refine ⟨f, hf, fun s ↦ ?_⟩
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_lt_iff (by norm_num)).1 hd s
  have hfH : ∀ h ∈ H, ‖f h‖ ≤ 1 / 3 := fun h hh ↦ by
    have := hfψ ⟨h, Or.inl hh⟩
    have h0 : ψ ⟨h, Or.inl hh⟩ = 0 := (LocallyConstant.charFn_eq_zero 𝕜 _ hclopen).2 (by simpa)
    rw [h0, zero_sub, norm_neg] at this
    exact this.le
  have hfxH : ∀ h ∈ H, ‖f (x * h) - 1‖ ≤ 1 / 3 := fun h hh ↦ by
    have := hfψ ⟨x * h, Or.inr ⟨h, hh, rfl⟩⟩
    have h1 : ψ ⟨x * h, Or.inr ⟨h, hh, rfl⟩⟩ = 1 :=
      (LocallyConstant.charFn_eq_one 𝕜 _ hclopen).2 (hdisj h hh)
    rw [h1, norm_sub_rev] at this
    exact this.le
  -- the average of `f` over the Haar measure of `H`
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc
  borelize ↥H
  let μ : Measure H := Measure.haarMeasure ⊤
  obtain ⟨F, hF, hFint⟩ :=
    exists_mem_regularFunctions_eq_integral μ ⟨Subtype.val, continuous_subtype_val⟩ hf
  simp only [ContinuousMap.coe_mk] at hFint
  have hinv : ∀ h ∈ H, F h = F 1 := fun h hh ↦ by
    rw [hFint, hFint]
    simpa using integral_mul_left_eq_self (μ := μ) (fun k : H ↦ f (k : GL n 𝕜)) ⟨h, hh⟩
  have hFx : F x = F 1 := by
    have h := hx (F - algebraMap 𝕜 _ (F 1)) (sub_mem hF (Subalgebra.algebraMap_mem _ _))
      fun h hh ↦ by simp [hinv h hh]
    simpa [sub_eq_zero] using h
  have hint : Integrable (fun k : H ↦ f (x * k)) μ :=
    (f.continuous.comp
      (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : ‖F 1‖ ≤ 1 / 3 * μ.real Set.univ := by
    rw [hFint]
    exact norm_integral_le_of_norm_le_const (.of_forall fun k ↦ by simpa using hfH k k.2)
  have h2 : ‖F x - ∫ _ : H, (1 : 𝕜) ∂μ‖ ≤ 1 / 3 * μ.real Set.univ := by
    rw [hFint, ← integral_sub hint (integrable_const _)]
    exact norm_integral_le_of_norm_le_const (.of_forall fun k ↦ hfxH k k.2)
  have h3 : ‖∫ _ : H, (1 : 𝕜) ∂μ‖ = μ.real Set.univ := by
    rw [integral_const, norm_smul, norm_one, mul_one, Real.norm_of_nonneg measureReal_nonneg]
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos
  have h4 : ‖∫ _ : H, (1 : 𝕜) ∂μ‖ ≤ ‖F x - ∫ _ : H, (1 : 𝕜) ∂μ‖ + ‖F x‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  rw [hFx] at h2 h4
  linarith

/-- A unitary element lies in the Zariski closure of a closed subgroup `H` of `GL_n(𝕜)` of
unitary matrices if and only if it lies in `H`. -/
theorem mem_zariskiClosure_iff_of_mem_unitaryGroup {H : Subgroup (GL n 𝕜)}
    (hHc : IsClosed (H : Set (GL n 𝕜)))
    (hH : ∀ h ∈ H, (h : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) {x : GL n 𝕜}
    (hxu : (x : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜) : x ∈ zariskiClosure H ↔ x ∈ H :=
  ⟨mem_of_mem_zariskiClosure_of_mem_unitaryGroup hHc hH hxu, fun h ↦ le_zariskiClosure H h⟩

end Matrix.GeneralLinearGroup
