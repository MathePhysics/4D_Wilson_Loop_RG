module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealDeriv

/-!
# Polarisation of second derivatives along real lines

For a map `f : E → F` between complex normed spaces, of class `C²` over `ℂ` at `0`, the second
derivative `q(v) = (d/dt)² f(t v) |_{t = 0}` along the real line through `v` is the diagonal
`D²f(0)(v, v)` of a complex bilinear map.  So it is a complex quadratic form, and its value at
`v + i w` is determined by its values at the real combinations `v`, `w`, `v + w`, `v - w`:

`q(v + i w) = q(v) - q(w) + (i / 2) (q(v + w) - q(v - w))`.

## Main statements

* `ContDiffAt.iteratedDeriv_comp_ofReal_smul`: `(d/dt)^k f(t v) |_{t = 0} = D^k f(0)(v, …, v)`.
* `ContDiffAt.iteratedDeriv_two_comp_ofReal_smul_add_I_smul`: the polarisation identity above.

## Implementation notes

The identity uses only the bilinearity of `D²f(0)`, not its symmetry.  Core `lem:cell-smooth`
uses it to bound the energy of a complex curvature by those of four real ones.
-/

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F}

/-- **The derivatives along a real line through `0`**: for `f` of class `C^k` over `ℂ` at `0`,
`(d/dt)^k f(t v) |_{t = 0} = D^k f(0)(v, …, v)`. -/
theorem ContDiffAt.iteratedDeriv_comp_ofReal_smul {k : ℕ} (hf : ContDiffAt ℂ k f 0) (v : E) :
    iteratedDeriv k (fun t : ℝ ↦ f ((t : ℂ) • v)) 0 = iteratedFDeriv ℂ k f 0 fun _ ↦ v := by
  have hg : ContDiffAt ℂ k (fun s : ℂ ↦ f (0 + s • v)) ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]
    exact ContDiffAt.comp (g := f) 0 (by simpa using hf) (by fun_prop)
  have h := hg.iteratedDeriv_comp_ofReal
  simp only [zero_add, Complex.ofReal_zero] at h
  rw [h, ← hf.iteratedDeriv_comp_line v le_rfl]
  simp

/-- **Polarisation of the second derivative along real lines**: for `f` of class `C²` over `ℂ` at
`0` and `q(v) = (d/dt)² f(t v) |_{t = 0}`,
`q(v + i w) = q(v) - q(w) + (i / 2) (q(v + w) - q(v - w))`. -/
theorem ContDiffAt.iteratedDeriv_two_comp_ofReal_smul_add_I_smul (hf : ContDiffAt ℂ 2 f 0)
    (v w : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ f ((t : ℂ) • (v + Complex.I • w))) 0 =
      iteratedDeriv 2 (fun t : ℝ ↦ f ((t : ℂ) • v)) 0 -
        iteratedDeriv 2 (fun t : ℝ ↦ f ((t : ℂ) • w)) 0 +
        (Complex.I / 2) • (iteratedDeriv 2 (fun t : ℝ ↦ f ((t : ℂ) • (v + w))) 0 -
          iteratedDeriv 2 (fun t : ℝ ↦ f ((t : ℂ) • (v - w))) 0) := by
  simp only [hf.iteratedDeriv_comp_ofReal_smul, iteratedFDeriv_two_apply, map_add, map_sub,
    map_smul, add_apply, sub_apply, smul_apply]
  match_scalars <;> ring_nf; simp [Complex.I_sq]
