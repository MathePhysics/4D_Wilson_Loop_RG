module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Complex.RealDeriv
public import CoreLean.WilsonLoop.Core.Polarisation

@[expose] public section

/-!
# The polarisation of the real restriction of a holomorphic function

The functions whose polarisations the Core studies are holomorphic functions `Φ` of complex
fields, read on the real fields: Core `def:polarisation` defines `Π(B₁, B₂)` as the mixed second
derivative of `Φ(U_j(e^{i(sB₁ + tB₂)}))`, and the coefficients `Π(b, b')` of
`def:polarisation`(ii) are those of the complex bilinear form `D²Φ(0)`.  A real function `F` on
a real space `V` which is, near `0`, the restriction of such a `Φ` along a real linear map
`ι : V → E` into a complex space, up to a constant, has the polarisation (the real second
derivative, `polarisation`) `Π_F(B₁, B₂) = D²Φ(0)[ι B₁, ι B₂]`.

## Main statements

* `ofReal_polarisation_eq_iteratedFDeriv`: `(Π_F(B₁, B₂) : ℂ) = D²Φ(0)[ι B₁, ι B₂]` for
  `F = Φ ∘ ι + c` near `0` and `Φ` of class `C²` at `0` in the complex sense.
* `contDiffAt_of_eventuallyEq_comp`: such an `F` is of class `C²` at `0`.

## References

* Core `def:polarisation`, `prop:polarisation`.
-/

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {F : V → ℝ} {Φ : E → ℂ}

/-- A real function which is, near `0`, a holomorphic function `Φ` of class `C²` at `0` read along
a real linear map `ι`, up to a constant, is of class `C²` at `0`. -/
theorem contDiffAt_of_eventuallyEq_comp (ι : V →L[ℝ] E) (c : ℂ) (hΦ : ContDiffAt ℂ 2 Φ 0)
    (hF : ∀ᶠ B in 𝓝 0, (F B : ℂ) = Φ (ι B) + c) : ContDiffAt ℝ 2 F 0 := by
  have hg : ContDiffAt ℝ 2 (fun B ↦ Φ (ι B) + c) 0 :=
    (ContDiffAt.comp (g := Φ) 0 (by rw [map_zero]; exact hΦ.restrict_scalars ℝ)
      ι.contDiff.contDiffAt).add contDiffAt_const
  refine (Complex.reCLM.contDiff.contDiffAt.comp 0 hg).congr_of_eventuallyEq ?_
  filter_upwards [hF] with B hB
  simp [← hB]

/-- **The polarisation of the real restriction of a holomorphic function** (Core
`def:polarisation`): if `F = Φ ∘ ι + c` near `0`, with `ι : V → E` real linear and `Φ` of class
`C²` at `0` in the complex sense, then `Π_F(B₁, B₂) = D²Φ(0)[ι B₁, ι B₂]`, the second complex
derivative of `Φ`. -/
theorem ofReal_polarisation_eq_iteratedFDeriv (ι : V →L[ℝ] E) (c : ℂ) (hΦ : ContDiffAt ℂ 2 Φ 0)
    (hF : ∀ᶠ B in 𝓝 0, (F B : ℂ) = Φ (ι B) + c) (B₁ B₂ : V) :
    (polarisation F B₁ B₂ : ℂ) = iteratedFDeriv ℂ 2 Φ 0 ![ι B₁, ι B₂] := by
  -- `Φ` is of class `C²` on an open neighbourhood `u` of `0`
  obtain ⟨u', hu'0, hΦu'⟩ := hΦ.contDiffOn le_rfl (by simp)
  obtain ⟨u, huu', hu, hu0⟩ := mem_nhds_iff.1 hu'0
  have hΦu : ContDiffOn ℝ 2 Φ u := (hΦu'.mono huu').restrict_scalars ℝ
  have hιu : IsOpen (ι ⁻¹' u) := hu.preimage ι.continuous
  have hι0 : ι 0 ∈ u := by simpa using hu0
  -- the second real derivative of `Φ ∘ ι` at `0`
  have hcomp : iteratedFDeriv ℝ 2 (fun B ↦ Φ (ι B)) 0 =
      (iteratedFDeriv ℝ 2 Φ 0).compContinuousLinearMap fun _ ↦ ι := by
    change iteratedFDeriv ℝ 2 (Φ ∘ ι) 0 = _
    rw [← iteratedFDerivWithin_of_isOpen 2 hιu (show (0 : V) ∈ ι ⁻¹' u from hι0),
      ι.iteratedFDerivWithin_comp_right hΦu hu.uniqueDiffOn hιu.uniqueDiffOn hι0 le_rfl,
      iteratedFDerivWithin_of_isOpen 2 hu hι0, map_zero]
  have hFc := contDiffAt_of_eventuallyEq_comp ι c hΦ hF
  have hΦι : ContDiffAt ℝ 2 (fun B ↦ Φ (ι B)) 0 :=
    ContDiffAt.comp (g := Φ) 0 (by rw [map_zero]; exact hΦ.restrict_scalars ℝ)
      ι.contDiff.contDiffAt
  have hleft := congrArg (· ![B₁, B₂]) (Complex.ofRealCLM.iteratedFDeriv_comp_left hFc le_rfl)
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply] at hleft
  have hev : (Complex.ofRealCLM ∘ F) =ᶠ[𝓝 0] fun B ↦ Φ (ι B) + c :=
    hF.mono fun B hB ↦ by simpa using hB
  rw [polarisation_eq_iteratedFDeriv, ← hleft, (hev.iteratedFDeriv ℝ 2).eq_of_nhds,
    fun_iteratedFDeriv_add_apply hΦι contDiffAt_const,
    iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, add_zero, hcomp,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ← ContDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ) hΦ]
  rw [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars]
  congr 1
  ext i
  fin_cases i <;> rfl

end CoreLean.WilsonLoop
