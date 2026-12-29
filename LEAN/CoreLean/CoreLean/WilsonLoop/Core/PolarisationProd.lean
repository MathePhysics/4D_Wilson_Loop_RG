module

public import CoreLean.WilsonLoop.Core.PolarisationComp

/-!
# The polarisation of a function of a field and an independent variable

A function `H(B, c)` of a field `B` and of an independent variable `c` has the two mixed second
derivatives and the second derivative in `c` at the origin.  This file reads the first two along an
orbit and along the graph of a function `c = g(B)`, when `c = 0` is stationary at the origin.

## Main statements

* `polarisation_eq_zero_of_transport`: the mixed derivative vanishes in the directions of an orbit
  along which the second variable is transported linearly, if the second variable is stationary at
  the origin.
* `polarisation_comp_prodMk_of_fderiv_eq_zero`: the polarisation of `B ↦ H(B, g(B))` is the sum of
  the two mixed derivatives and of the second derivative in `c`, taken along `Dg(0)`.

## Implementation notes

`fderiv_fderiv_comp_prodMk_of_apply_zero` writes the second derivative of `B ↦ H(B, g(B))` as that
of the sum of a vertex, a loop and a drift, which are functions of `B`.  Here the terms are the
entries of the polarisation of `H` itself, and the drift is absent by stationarity.

## References

* Supplement `S-prop:current-terms` (c), (e), `S-eq:theta-trace`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The mixed derivative vanishes along an orbit** (`S-prop:current-terms` (c), (e)): suppose that
near the origin the restriction of `H` to each line `ℝ c` above `g(p)` is its restriction to some
line `ℝ d` above the origin, and that `∂₂H(0, 0) = 0`.  Then `∂₂H(g(p), 0) = 0` near the origin,
so that `D²H(0)[Dg(0) v, c] = 0`.  Only the existence of `d` is needed, at each `p` and `c`. -/
theorem polarisation_eq_zero_of_transport {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : E × F → W} {g : X → E} (hH : ContDiffAt ℝ 2 H 0) (h0 : ∀ c, fderiv ℝ H 0 (0, c) = 0)
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0)
    (ht : ∀ᶠ p in 𝓝 0, ∀ c : F, ∃ d : F, ∀ t : ℝ, H (g p, t • c) = H (0, t • d))
    (v : X) (c : F) : polarisation H (fderiv ℝ g 0 v, 0) (0, c) = 0 := by
  have he (a : E) (ha : DifferentiableAt ℝ H (a, 0)) (d : F) :
      HasDerivAt (fun t : ℝ ↦ H (a, t • d)) (fderiv ℝ H (a, 0) (0, d)) 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ (a, t • d)) (0, d) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) a).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const d)
    exact ha.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)
  let k := fun p ↦ (g p, (0 : F))
  have hk := hg.hasFDerivAt.prodMk (hasFDerivAt_const (0 : F) (0 : X) (𝕜 := ℝ))
  have hk0 : k 0 = 0 := Prod.ext hg0 rfl
  have hz : (fun p ↦ fderiv ℝ H (k p) (0, c)) =ᶠ[𝓝 0] (fun _ ↦ (0 : W)) := by
    have hT : Tendsto k (𝓝 0) (𝓝 0) := by
      exact hk0 ▸ (show Tendsto k (𝓝 0) (𝓝 (k 0)) from hk.continuousAt)
    filter_upwards [ht, hT.eventually (hH.eventually_differentiableAt (by norm_num))]
      with p hp hd
    obtain ⟨d, hd'⟩ := hp c
    have ha := he (g p) hd c
    rw [funext hd'] at ha
    exact (ha.unique (he 0 (hH.differentiableAt (by norm_num)) d)).trans (h0 d)
  have hh : HasFDerivAt (fderiv ℝ H) (polarisation H) (k 0) := by
    rw [hk0]
    exact (hH.differentiableAt_fderiv le_rfl).hasFDerivAt
  have h := (hh.comp 0 hk).clm_apply
    (hasFDerivAt_const (0, c) (0 : X) (𝕜 := ℝ))
  have h' := h.fderiv.symm.trans (hz.fderiv_eq.trans (fderiv_const_apply _))
  simpa [polarisation] using DFunLike.congr_fun h' v

/-- **The polarisation along a graph at a stationary point** (`S-prop:current-terms` (c)): if
`H(B, 0) = 0` near the origin, `∂₂H(0, 0) = 0` and `g(0) = 0`, the polarisation of `B ↦ H(B, g(B))`
is the sum of the two mixed derivatives of `H` and of its second derivative in the second
variable, taken along `Dg(0)`. -/
theorem polarisation_comp_prodMk_of_fderiv_eq_zero {H : E × F → W} {g : E → F}
    (hH : ContDiffAt ℝ 2 H 0) (h0 : ∀ᶠ x in 𝓝 0, H (x, 0) = 0)
    (hD : fderiv ℝ (fun z ↦ H (0, z)) 0 = 0) (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (x y : E) :
    polarisation (fun z ↦ H (z, g z)) x y =
      polarisation H (0, fderiv ℝ g 0 x) (y, 0) + polarisation H (x, 0) (0, fderiv ℝ g 0 y) +
        polarisation H (0, fderiv ℝ g 0 x) (0, fderiv ℝ g 0 y) := by
  let A := ContinuousLinearMap.inl ℝ E F
  have he : H ∘ A =ᶠ[𝓝 0] fun _ ↦ 0 := h0
  have hd : DifferentiableAt ℝ H (0, 0) := hH.differentiableAt (by norm_num)
  have hD' : fderiv ℝ H 0 = 0 := by
    have hx := fderiv_comp 0 (g := H) (f := A) (by simpa [A] using hd) A.differentiableAt
    rw [he.fderiv_eq, map_zero, A.fderiv, fderiv_const_apply] at hx
    ext p
    · exact (DFunLike.congr_fun hx p).symm
    · rw [hd.fderiv_comp_prodMk_right] at hD
      exact DFunLike.congr_fun hD p
  have hz : polarisation H (x, 0) (y, 0) = 0 := by
    have hh := polarisation_comp hH A.contDiff.contDiffAt (map_zero A) x y
    rw [polarisation_congr he, A.fderiv, hD', zero_apply, add_zero] at hh
    simpa [A, polarisation] using hh.symm
  have hh := polarisation_comp_of_fderiv_eq_zero hH (contDiffAt_id.prodMk hg)
    (Prod.ext rfl hg0) hD' x y
  rw [((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).prodMk
    (hg.differentiableAt (by norm_num)).hasFDerivAt).fderiv] at hh
  refine hh.trans ?_
  dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  rw [show (x, fderiv ℝ g 0 x) = (x, (0 : F)) + (0, fderiv ℝ g 0 x) by simp,
    show (y, fderiv ℝ g 0 y) = (y, (0 : F)) + (0, fderiv ℝ g 0 y) by simp,
    map_add (polarisation H), add_apply, map_add, map_add, hz]
  abel

end CoreLean.WilsonLoop
