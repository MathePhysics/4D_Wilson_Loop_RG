module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.ClosedSubgroup.LieAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Ultrafilter

@[expose] public section

/-!
# The closed subgroup theorem for linear groups

Let `H` be a closed subgroup of the units of a finite-dimensional real Banach algebra `𝔸` (a
closed subgroup of `GL_n(ℝ)` or `GL_n(ℂ)`), with the Lie algebra
`𝔥 = {X | ∀ t ∈ ℝ, exp (t X) ∈ H}` (`ClosedSubgroup.lieAlgebra`).  The closed subgroup theorem
(von Neumann 1929, Cartan 1930), in the local form: the exponential maps a neighbourhood of `0`
in `𝔥` onto a neighbourhood of `1` in `H`.  Equivalently, a small `X ∈ 𝔸` with `exp X ∈ H` lies
in `𝔥`.

## Main statements

* `ClosedSubgroup.eventually_eq_zero_of_expUnit_mem`: for a finite-dimensional subspace `𝔪` of a
  real Banach algebra with `𝔪 ∩ 𝔥 = 0`, the only small `A ∈ 𝔪` with `exp A ∈ H` is `0`.
* `ClosedSubgroup.eventually_mem_lieAlgebra_of_expUnit_mem`: **the closed subgroup theorem**:
  `X ∈ 𝔥` for the `X` near `0` with `exp X ∈ H`.
* `ClosedSubgroup.eventually_nhds_one_exists_exp_eq`,
  `ClosedSubgroup.eventually_exists_expUnit_eq`: the elements of `H` near `1` are the
  exponentials of the elements of `𝔥` in any given neighbourhood of `0`.

## Implementation notes

The proof is the standard one (Hall, Theorem 3.42).  Let `𝔪` be a complement of `𝔥`.  If
`exp (A k) ∈ H` with `0 ≠ A k → 0` in `𝔪`, a cluster point `Y` of the unit vectors
`A k / ‖A k‖` lies in `𝔪`, and in `𝔥` by von Neumann's lemma
(`ClosedSubgroup.mem_lieAlgebra_of_tendsto`), so `Y = 0`, which is absurd.  The map
`(A, B) ↦ exp A exp B` from `𝔪 × 𝔥` has the derivative `(A, B) ↦ A + B` at `0`, so by the inverse
function theorem every `exp X` near `1` is `exp A exp B` with small `A ∈ 𝔪`, `B ∈ 𝔥`; if
`exp X ∈ H` then `exp A ∈ H`, so `A = 0`, and `X = B` since `exp` is injective near `0`.

The first statement holds in any real Banach algebra; the theorem is false in infinite dimension.
Mathlib does not have the closed subgroup theorem; a Mathlib candidate.

For a closed group of unitary matrices the theorem is `CoreLean.eventually_log_mem` and
`CoreLean.chart_ii` (`CoreLean/ChartLocal.lean`), proved there with the logarithm and the Lie
product formula.  The statements here need neither, and they cover the closed subgroups of
`GL_n(ℂ)` that are not unitary, such as the complexification of a compact group.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Theorem 3.42.
-/

open Filter Topology NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

-- The properties of `exp` and `expUnit` are stated for the normed `ℚ`-algebras.
attribute [local instance] NormedAlgebra.ratOfReal

namespace ClosedSubgroup

variable (H : ClosedSubgroup 𝔸ˣ)

/-- Let `H` be a closed subgroup of the units of a real Banach algebra and `𝔪` a
finite-dimensional subspace that meets the Lie algebra of `H` only in `0`.  Then `0` is the only
`A ∈ 𝔪` near `0` with `exp A ∈ H`. -/
theorem eventually_eq_zero_of_expUnit_mem {𝔪 : Submodule ℝ 𝔸} [FiniteDimensional ℝ 𝔪]
    (h𝔪 : Disjoint 𝔪 H.lieAlgebra) : ∀ᶠ A in 𝓝 (0 : 𝔸), A ∈ 𝔪 → expUnit A ∈ H → A = 0 := by
  by_contra hcon
  set s : Set 𝔸 := {A | A ∈ 𝔪 ∧ expUnit A ∈ H ∧ A ≠ 0} with hs
  have hne : (𝓝 (0 : 𝔸) ⊓ 𝓟 s).NeBot :=
    frequently_mem_iff_neBot.1 ((not_eventually.1 hcon).mono fun A hA ↦ by
      simpa [hs, and_assoc] using hA)
  -- a cluster point of the unit vectors `A / ‖A‖`, in the compact unit sphere of `𝔪`
  have hK : IsCompact (Subtype.val '' Metric.sphere (0 : 𝔪) 1) :=
    (isCompact_sphere 0 1).image continuous_subtype_val
  have hu : map (fun A : 𝔸 ↦ ‖A‖⁻¹ • A) (𝓝 0 ⊓ 𝓟 s) ≤ 𝓟 (Subtype.val '' Metric.sphere (0 : 𝔪) 1) :=
    le_principal_iff.2 <| mem_map.2 <| mem_inf_of_right fun A hA ↦
      ⟨⟨‖A‖⁻¹ • A, 𝔪.smul_mem _ hA.1⟩, by simp [norm_smul, hA.2.2], rfl⟩
  obtain ⟨_, ⟨Y, hY1, rfl⟩, hY⟩ := hK.exists_clusterPt hu
  obtain ⟨U, hU, hUY⟩ := mapClusterPt_iff_ultrafilter.1 hY
  have hUs : ∀ᶠ A in (U : Filter 𝔸), A ∈ s := hU (mem_inf_of_right (mem_principal_self s))
  have hY𝔥 : (Y : 𝔸) ∈ H.lieAlgebra :=
    mem_lieAlgebra_of_tendsto (l := (U : Filter 𝔸)) (A := id) (c := fun A ↦ ‖A‖⁻¹)
      (tendsto_id.mono_left (hU.trans inf_le_left)) hUY (hUs.mono fun A hA ↦ hA.2.1)
  have hY0 : (Y : 𝔸) = 0 := Submodule.disjoint_def.1 h𝔪 _ Y.2 hY𝔥
  rw [mem_sphere_zero_iff_norm] at hY1
  change ‖(Y : 𝔸)‖ = 1 at hY1
  rw [hY0, norm_zero] at hY1
  exact zero_ne_one hY1

variable [FiniteDimensional ℝ 𝔸]

/-- **The closed subgroup theorem** for a closed subgroup `H` of the units of a
finite-dimensional real Banach algebra (a closed linear group): every `X` close enough to `0`
with `exp X ∈ H` lies in the Lie algebra of `H`. -/
theorem eventually_mem_lieAlgebra_of_expUnit_mem :
    ∀ᶠ X in 𝓝 (0 : 𝔸), expUnit X ∈ H → X ∈ H.lieAlgebra := by
  obtain ⟨𝔪, h𝔪⟩ := H.lieAlgebra.exists_isCompl
  -- `Φ (A, B) = exp A * exp B` on `𝔪 × 𝔥` is a local homeomorphism at `0`
  let L : (𝔪 × H.lieAlgebra) ≃L[ℝ] 𝔸 :=
    (Submodule.prodEquivOfIsCompl 𝔪 H.lieAlgebra h𝔪.symm).toContinuousLinearEquiv
  let Φ : 𝔪 × H.lieAlgebra → 𝔸 := fun p ↦ exp (p.1 : 𝔸) * exp (p.2 : 𝔸)
  have hexp0 : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have hΦ : HasStrictFDerivAt Φ (L : 𝔪 × H.lieAlgebra →L[ℝ] 𝔸) 0 := by
    have h1 : HasStrictFDerivAt (fun p : 𝔪 × H.lieAlgebra ↦ exp (p.1 : 𝔸)) _ 0 :=
      HasStrictFDerivAt.comp (g := exp) (f := fun p : 𝔪 × H.lieAlgebra ↦ (p.1 : 𝔸)) 0 hexp0
        (𝔪.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔪 H.lieAlgebra)).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun p : 𝔪 × H.lieAlgebra ↦ exp (p.2 : 𝔸)) _ 0 :=
      HasStrictFDerivAt.comp (g := exp) (f := fun p : 𝔪 × H.lieAlgebra ↦ (p.2 : 𝔸)) 0 hexp0
        (H.lieAlgebra.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔪 H.lieAlgebra)).hasStrictFDerivAt
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [L, Submodule.coe_prodEquivOfIsCompl', add_comm]
  have hmap : map Φ (𝓝 0) = 𝓝 1 := by simpa [Φ] using hΦ.map_nhds_eq_of_equiv
  -- `exp` is injective near `0`
  have hexp : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 :=
    hexp0
  have hsrc : (hexp.toOpenPartialHomeomorph exp).source ∈ 𝓝 (0 : 𝔸) :=
    (hexp.toOpenPartialHomeomorph exp).open_source.mem_nhds hexp.mem_toOpenPartialHomeomorph_source
  have hW : ∀ᶠ p : 𝔪 × H.lieAlgebra in 𝓝 0,
      ((p.1 : 𝔸) ∈ 𝔪 → expUnit (p.1 : 𝔸) ∈ H → (p.1 : 𝔸) = 0) ∧
        (p.2 : 𝔸) ∈ (hexp.toOpenPartialHomeomorph exp).source :=
    (((continuous_subtype_val.comp continuous_fst).tendsto' (0 : 𝔪 × H.lieAlgebra) (0 : 𝔸)
      rfl).eventually (H.eventually_eq_zero_of_expUnit_mem h𝔪.symm.disjoint)).and
      ((continuous_subtype_val.comp continuous_snd).tendsto' (0 : 𝔪 × H.lieAlgebra) (0 : 𝔸)
        rfl hsrc)
  have hW' : ∀ᶠ x in 𝓝 (1 : 𝔸), ∃ p : 𝔪 × H.lieAlgebra,
      (((p.1 : 𝔸) ∈ 𝔪 → expUnit (p.1 : 𝔸) ∈ H → (p.1 : 𝔸) = 0) ∧
        (p.2 : 𝔸) ∈ (hexp.toOpenPartialHomeomorph exp).source) ∧ Φ p = x := by
    rw [← hmap]
    exact image_mem_map hW
  have hexp1 : Tendsto (exp : 𝔸 → 𝔸) (𝓝 0) (𝓝 1) := by
    simpa using hexp0.continuousAt.tendsto
  filter_upwards [hexp1.eventually hW', hsrc] with X ⟨⟨A, B⟩, ⟨hA, hB⟩, hAB⟩ hXs hXH
  have hAH : expUnit (A : 𝔸) ∈ H := by
    have h : expUnit (A : 𝔸) = expUnit X * (expUnit (B : 𝔸))⁻¹ :=
      eq_mul_inv_of_mul_eq (Units.ext (by simpa only [Units.val_mul, val_expUnit] using hAB))
    rw [h]
    exact mul_mem hXH (inv_mem (expUnit_mem_of_mem_lieAlgebra B.2))
  have hBX : (B : 𝔸) = X := by
    refine (hexp.toOpenPartialHomeomorph exp).injOn hB hXs ?_
    rw [show Φ (A, B) = exp (A : 𝔸) * exp (B : 𝔸) from rfl, hA A.2 hAH, exp_zero, one_mul] at hAB
    exact hAB
  exact hBX ▸ B.2

/-- **The closed subgroup theorem**, near `1` in the algebra: every element of a closed subgroup
`H` of the units of a finite-dimensional real Banach algebra close enough to `1` is the
exponential of an element of the Lie algebra of `H` in a given neighbourhood `U` of `0`. -/
theorem eventually_nhds_one_exists_exp_eq {U : Set 𝔸} (hU : U ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (1 : 𝔸), ∀ g ∈ H, (g : 𝔸) = x → ∃ X ∈ H.lieAlgebra, X ∈ U ∧ exp X = x := by
  have hexp : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 :=
    hasStrictFDerivAt_exp_zero
  have hmap : map (exp : 𝔸 → 𝔸) (𝓝 0) = 𝓝 1 := by simpa using hexp.map_nhds_eq_of_equiv
  rw [← hmap, eventually_map]
  filter_upwards [H.eventually_mem_lieAlgebra_of_expUnit_mem, hU] with X hX hXU g hg hgX
  exact ⟨X, hX (by rwa [expUnit_eq_iff.2 hgX.symm]), hXU, rfl⟩

/-- **The closed subgroup theorem**, near `1` in the group: every element of a closed subgroup
`H` of the units of a finite-dimensional real Banach algebra close enough to `1` is the
exponential of an element of the Lie algebra of `H` in a given neighbourhood `U` of `0`. -/
theorem eventually_exists_expUnit_eq {U : Set 𝔸} (hU : U ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸ˣ), g ∈ H → ∃ X ∈ H.lieAlgebra, X ∈ U ∧ expUnit X = g := by
  filter_upwards [(Units.continuous_val.tendsto (1 : 𝔸ˣ)).eventually
    (H.eventually_nhds_one_exists_exp_eq hU)] with g hg hgH
  obtain ⟨X, hX, hXU, hXg⟩ := hg g hgH rfl
  exact ⟨X, hX, hXU, expUnit_eq_iff.2 hXg⟩

end ClosedSubgroup
