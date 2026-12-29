module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Inclusions of kernels in the limit

Let `Q i : E → F` be continuous linear maps converging to `Q₀`, where `Q₀` has a continuous right
inverse `R` and `F` is complete, and `j i : E → G` continuous linear maps converging to `j₀`.  If
eventually `ker Q i ≤ ker j i`, then `ker Q₀ ≤ ker j₀`
(`ContinuousLinearMap.ker_le_ker_of_tendsto_of_hasRightInverse`): every `v ∈ ker Q₀` is the limit
of the vectors `v_i = v - R (Q i R)⁻¹ Q i v ∈ ker Q i`, and `j i v_i = 0` tends to `j₀ v`.  A
surjection onto a finite-dimensional space has a continuous right inverse
(`ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional`), which gives
`ContinuousLinearMap.ker_le_ker_of_tendsto`.  Without a right inverse this fails:
`Q i = i • id → 0` has trivial kernels.

The derivative form (`ContinuousLinearMap.ker_le_ker_of_hasDerivAt_of_hasRightInverse`,
`ContinuousLinearMap.ker_le_ker_of_hasDerivAt`) is how a constraint is linearised along a family
of critical points: if `g t` vanishes on `ker Q t` for `t` near `x`, `g x = 0`, `Q` is continuous
at `x` and `Q x` has a continuous right inverse, then the derivative `g'` of `g` at `x` vanishes
on `ker Q x`.

## Main statements

* `ContinuousLinearMap.ker_le_ker_of_tendsto_of_hasRightInverse`: the inclusion of kernels passes
  to the limit when the limit of the first family has a continuous right inverse;
  `ContinuousLinearMap.ker_le_ker_of_tendsto`: the case of a surjection onto a finite-dimensional
  space; `ContinuousLinearMap.ker_le_ker_of_tendsto_of_le_range`: the case of maps onto a
  finite-dimensional complemented subspace containing the ranges.
* `ContinuousLinearMap.ker_le_ker_of_hasDerivAt_of_hasRightInverse`,
  `ContinuousLinearMap.ker_le_ker_of_hasDerivAt`: the derivative forms.
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The inclusion of kernels passes to the limit when the limit has a continuous right
inverse**: if `Q i → Q₀` with `Q₀` having a continuous right inverse into a complete space,
`j i → j₀`, and eventually `ker Q i ≤ ker j i`, then `ker Q₀ ≤ ker j₀`. -/
theorem ker_le_ker_of_tendsto_of_hasRightInverse [CompleteSpace F] {ι : Type*} {l : Filter ι}
    [l.NeBot] {Q : ι → E →L[𝕜] F} {Q₀ : E →L[𝕜] F} {j : ι → E →L[𝕜] G} {j₀ : E →L[𝕜] G}
    (hQ : Tendsto Q l (𝓝 Q₀)) (hj : Tendsto j l (𝓝 j₀)) (hQ₀ : Q₀.HasRightInverse)
    (hker : ∀ᶠ i in l, LinearMap.ker (Q i : E →ₗ[𝕜] F) ≤ LinearMap.ker (j i : E →ₗ[𝕜] G)) :
    LinearMap.ker (Q₀ : E →ₗ[𝕜] F) ≤ LinearMap.ker (j₀ : E →ₗ[𝕜] G) := by
  obtain ⟨R, hR⟩ := hQ₀
  have hQR : Q₀.comp R = 1 := by
    ext w
    exact hR w
  -- `T i = Q i R → 1`, so `T i` is eventually invertible and `T i⁻¹ → 1`
  set T : ι → F →L[𝕜] F := fun i ↦ (Q i).comp R
  have hT : Tendsto T l (𝓝 1) := by
    rw [← hQR]
    exact ((compL 𝕜 F E F).flip R).continuous.tendsto Q₀ |>.comp hQ
  have hTu : ∀ᶠ i in l, IsUnit (T i) := hT (Units.isOpen.mem_nhds isUnit_one)
  have hTinv : Tendsto (fun i ↦ Ring.inverse (T i)) l (𝓝 1) := by
    have h := (NormedRing.inverse_continuousAt (1 : (F →L[𝕜] F)ˣ)).tendsto.comp hT
    simpa only [Function.comp_def, Units.val_one, Ring.inverse_one] using h
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  -- the vectors `v_i = v - R T i⁻¹ Q i v ∈ ker Q i` tend to `v`
  set w : ι → E := fun i ↦ v - R (Ring.inverse (T i) (Q i v))
  have hw : Tendsto w l (𝓝 v) := by
    have hQv : Tendsto (fun i ↦ Q i v) l (𝓝 0) := by
      rw [← hv]
      exact ((apply 𝕜 F v).continuous.tendsto Q₀).comp hQ
    have h := ((isBoundedBilinearMap_apply.continuous.tendsto (1, 0)).comp
      (hTinv.prodMk_nhds hQv))
    simp only [Function.comp_def, map_zero] at h
    simpa [w] using tendsto_const_nhds.sub ((R.continuous.tendsto 0).comp h)
  have hwker : ∀ᶠ i in l, j i (w i) = 0 := by
    filter_upwards [hTu, hker] with i hi hk
    refine hk ?_
    rw [LinearMap.mem_ker]
    change Q i (v - R (Ring.inverse (T i) (Q i v))) = 0
    rw [map_sub, ← comp_apply (Q i) R]
    change Q i v - (T i * Ring.inverse (T i)) (Q i v) = 0
    rw [Ring.mul_inverse_cancel _ hi, one_apply_eq_self, sub_self]
  have hlim : Tendsto (fun i ↦ j i (w i)) l (𝓝 (j₀ v)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (j₀, v)).comp (hj.prodMk_nhds hw)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hwker.mono fun _ h ↦ h.symm))

/-- **The inclusion of kernels passes to the limit when the limit is onto**: if
`Q i → Q₀` with `Q₀` surjective onto a finite-dimensional space, `j i → j₀`, and eventually
`ker Q i ≤ ker j i`, then `ker Q₀ ≤ ker j₀`. -/
theorem ker_le_ker_of_tendsto [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {ι : Type*}
    {l : Filter ι} [l.NeBot] {Q : ι → E →L[𝕜] F} {Q₀ : E →L[𝕜] F} {j : ι → E →L[𝕜] G}
    {j₀ : E →L[𝕜] G} (hQ : Tendsto Q l (𝓝 Q₀)) (hj : Tendsto j l (𝓝 j₀))
    (hQ₀ : Function.Surjective Q₀)
    (hker : ∀ᶠ i in l, LinearMap.ker (Q i : E →ₗ[𝕜] F) ≤ LinearMap.ker (j i : E →ₗ[𝕜] G)) :
    LinearMap.ker (Q₀ : E →ₗ[𝕜] F) ≤ LinearMap.ker (j₀ : E →ₗ[𝕜] G) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  ker_le_ker_of_tendsto_of_hasRightInverse hQ hj
    (.of_surjective_of_finiteDimensional hQ₀) hker

/-- **The inclusion of kernels passes to the limit when the limit is onto a subspace containing
the ranges**: if `Q i → Q₀`, `j i → j₀`, eventually `ker Q i ≤ ker j i`, and for a
finite-dimensional complemented subspace `F₀` the range of `Q₀` contains `F₀` and eventually the
range of `Q i` lies in `F₀`, then `ker Q₀ ≤ ker j₀`.  With a continuous projection `P` onto `F₀`,
`P ∘ Q i` has the kernel of `Q i` and `P ∘ Q₀` is onto `F₀` (`ker_le_ker_of_tendsto`). -/
theorem ker_le_ker_of_tendsto_of_le_range [CompleteSpace 𝕜] {ι : Type*} {l : Filter ι}
    [l.NeBot] {Q : ι → E →L[𝕜] F} {Q₀ : E →L[𝕜] F} {j : ι → E →L[𝕜] G} {j₀ : E →L[𝕜] G}
    {F₀ : Submodule 𝕜 F} [FiniteDimensional 𝕜 F₀] (hF₀ : F₀.ClosedComplemented)
    (hQ : Tendsto Q l (𝓝 Q₀)) (hj : Tendsto j l (𝓝 j₀))
    (hQ₀ : F₀ ≤ LinearMap.range (Q₀ : E →ₗ[𝕜] F))
    (hrange : ∀ᶠ i in l, LinearMap.range (Q i : E →ₗ[𝕜] F) ≤ F₀)
    (hker : ∀ᶠ i in l, LinearMap.ker (Q i : E →ₗ[𝕜] F) ≤ LinearMap.ker (j i : E →ₗ[𝕜] G)) :
    LinearMap.ker (Q₀ : E →ₗ[𝕜] F) ≤ LinearMap.ker (j₀ : E →ₗ[𝕜] G) := by
  obtain ⟨P, hP⟩ := hF₀
  have hPQ : Tendsto (fun i ↦ P.comp (Q i)) l (𝓝 (P.comp Q₀)) :=
    ((compL 𝕜 E F F₀ P).continuous.tendsto Q₀).comp hQ
  have hsurj : Function.Surjective (P.comp Q₀) := fun y ↦ by
    obtain ⟨x, hx⟩ := hQ₀ y.2
    exact ⟨x, by simpa [hP] using congrArg P hx⟩
  have h := ker_le_ker_of_tendsto hPQ hj hsurj <| by
    filter_upwards [hrange, hker] with i hi hk v hv
    refine hk (LinearMap.mem_ker.2 ?_)
    have hv' : P (Q i v) = 0 := hv
    have hmem : Q i v ∈ F₀ := hi (LinearMap.mem_range_self _ v)
    simpa [hP ⟨_, hmem⟩] using congrArg Subtype.val hv'
  refine le_trans (fun v hv ↦ ?_) h
  have hv' : Q₀ v = 0 := hv
  simp [hv']

/-- **The derivative of a family of functionals vanishing on moving kernels** vanishes on the
kernel at the base point: if `g t` vanishes on `ker Q t` for `t` near `x`, `g x = 0`, `Q` is
continuous at `x` and `Q x` has a continuous right inverse into a complete space, then the
derivative `g'` of `g` at `x` vanishes on `ker Q x` (`ker_le_ker_of_tendsto_of_hasRightInverse`
along the slopes `(t - x)⁻¹ • g t`). -/
theorem ker_le_ker_of_hasDerivAt_of_hasRightInverse [CompleteSpace F] {Q : 𝕜 → E →L[𝕜] F}
    {g : 𝕜 → E →L[𝕜] G} {g' : E →L[𝕜] G} {x : 𝕜} (hQ : ContinuousAt Q x)
    (hQx : (Q x).HasRightInverse) (hg : HasDerivAt g g' x) (hgx : g x = 0)
    (hker : ∀ᶠ t in 𝓝 x, LinearMap.ker (Q t : E →ₗ[𝕜] F) ≤ LinearMap.ker (g t : E →ₗ[𝕜] G)) :
    LinearMap.ker (Q x : E →ₗ[𝕜] F) ≤ LinearMap.ker (g' : E →ₗ[𝕜] G) := by
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg
  refine ker_le_ker_of_tendsto_of_hasRightInverse (hQ.tendsto.mono_left nhdsWithin_le_nhds)
    hslope hQx ?_
  filter_upwards [nhdsWithin_le_nhds hker] with t ht v hv
  rw [LinearMap.mem_ker] at hv ⊢
  change ((t - x)⁻¹ • (g t - g x)) v = 0
  rw [hgx, sub_zero, smul_apply]
  rw [show g t v = 0 from LinearMap.mem_ker.1 (ht hv), smul_zero]

/-- **The derivative of a family of functionals vanishing on moving kernels**, when `Q x` is onto
a finite-dimensional space (`ker_le_ker_of_hasDerivAt_of_hasRightInverse`). -/
theorem ker_le_ker_of_hasDerivAt [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {Q : 𝕜 → E →L[𝕜] F}
    {g : 𝕜 → E →L[𝕜] G} {g' : E →L[𝕜] G} {x : 𝕜} (hQ : ContinuousAt Q x)
    (hQx : Function.Surjective (Q x)) (hg : HasDerivAt g g' x) (hgx : g x = 0)
    (hker : ∀ᶠ t in 𝓝 x, LinearMap.ker (Q t : E →ₗ[𝕜] F) ≤ LinearMap.ker (g t : E →ₗ[𝕜] G)) :
    LinearMap.ker (Q x : E →ₗ[𝕜] F) ≤ LinearMap.ker (g' : E →ₗ[𝕜] G) :=
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  ker_le_ker_of_hasDerivAt_of_hasRightInverse hQ (.of_surjective_of_finiteDimensional hQx) hg hgx
    hker

end ContinuousLinearMap
