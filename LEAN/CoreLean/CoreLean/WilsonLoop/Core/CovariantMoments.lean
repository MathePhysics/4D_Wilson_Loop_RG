module

public import CoreLean.PolTorusComplex
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbol
public import CoreLean.WilsonLoop.Core.PolarisationConstants
public import CoreLean.WilsonLoop.Core.PolarisationSymmetry
public import CoreLean.WilsonLoop.Core.RegularTermsPolarisation

/-!
# The second moments of an invariant function of the fields — Core `prop:polarisation`(iv)

Core `prop:polarisation`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`): the second moments
`∑_x Π_{μν}(x) x_κ x_λ` of the polarisation of a family of regular terms are
`β (δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ})` up to an exponentially small error.  The proof
uses the invariance under the isometries of the torus, the vanishing on the gradients and the decay
only.  Upstream proves it from these facts for the kernels on the torus
(`Polarisation.moments_complex`); this file states it for a function of the fields.

## Main statements

* `polarisationKernel_signedPerm`: the symmetries of the kernel of a function which is invariant
  under the isometries of the torus.
* `norm_polarisationMoment_sub_beta_le`: **Core `prop:polarisation`(iv)**, the second moments.
* `polarisationMoment_add_smul`: the moments are linear.

## Implementation notes

* The function is complex.  `exists_polarisationKernel_bounds`
  (`Core/RegularTermsPolarisation.lean`) has the same moments for the real functions which are
  presented by upstream's families of regular terms.  Here nothing is asked of the function but the
  four properties; the families on our spaces of pairs need not be presented by those of upstream
  (`Core/FamilyNearBounds.lean`).

## References

* Core `prop:polarisation`(ii), (iii), (iv), `eq:polarisation-moments`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Polarisation

section Symmetry

variable {n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : (Fin 4 × Site n → E) → W}

/-- **The symmetries of the kernel** (Core `prop:polarisation`(ii)), in the form of upstream's
moment algebra: for `F` invariant near `0` under the isometries of the torus and a signed
permutation `r`, `(rx)_{πκ} = ε_κ x_κ`,
`Π_{μν}(x) = ε_μ ε_ν Π_{πμ,πν}(rx + s)`, `s = ½(1 − ε_μ)e_{πμ} − ½(1 − ε_ν)e_{πν}`. -/
theorem polarisationKernel_signedPerm (hF : ∀ h : LatticeSymm n, F ∘ h.fieldEquiv E =ᶠ[𝓝 0] F)
    (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (μ ν : Fin 4) (x : Site n) :
    polarisationKernel F μ ν x = ((ε μ : ℝ) * ε ν) •
      polarisationKernel F (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x) := by
  set h : LatticeSymm n := .signedPerm π fun i ↦ decide (ε i = 1)
  have hT : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F := fun a ↦ by
    rw [← LatticeSymm.fieldEquiv_translation]
    exact hF _
  have hs : ∀ i, (h.dirSign i : ℝ) = ε i := fun i ↦ by
    rcases hε i with hi | hi
    · simp [h, hi]
    · simp [h, hi]
  have heps : ∀ i, h.eps i = (ε i : ZMod n) := fun i ↦ by
    rcases hε i with hi | hi <;> simp [h, LatticeSymm.eps, hi]
  have key := polarisationCoeff_latticeSymm h (hF h) (μ, 0) (ν, x)
  have himage : ∀ ν x, h.imageBond (ν, x) =
      (π ν, h.site x - if ε ν = 1 then 0 else unit n (π ν)) := fun ν x ↦ by
    rcases hε ν with hi | hi
    · simp [LatticeSymm.imageBond, h, hi]
    · have := h.site_add_unit x ν
      rw [heps, hi] at this
      simp [LatticeSymm.imageBond, this, hi, h, sub_eq_add_neg]
  have hx : (h.imageBond (ν, x)).2 = (h.imageBond (μ, 0)).2 + rT ε hε π (shiftv ε π μ ν) x := by
    have hsite : ∀ i, h.site x i = (ε (π.symm i) : ZMod n) * x (π.symm i) := fun i ↦ by
      rw [LatticeSymm.site, heps]
      simp [h]
    have h₂ : h.site 0 = 0 := by rw [h.site_zero]; rfl
    funext i
    rw [himage, himage, h₂]
    simp only [rT, Equiv.coe_fn_mk, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hsite, shiftv, unit]
    split_ifs <;> simp [Pi.single_apply] <;> ring
  have e : polarisationCoeff F (h.imageBond (μ, 0)) (h.imageBond (ν, x)) =
      polarisationKernel F (π μ) (π ν) (rT ε hε π (shiftv ε π μ ν) x) := by
    rw [← polarisationCoeff_translate hT _ _ (h.imageBond (μ, 0)).2, ← hx, himage, himage]
  rw [e, hs, hs] at key
  rw [key, smul_smul]
  have : ((ε μ : ℝ) * ε ν) * (ε μ * ε ν) = 1 := by
    rcases hε μ with hi | hi <;> rcases hε ν with hj | hj <;> simp [hi, hj]
  rw [this, one_smul]
  rfl

end Symmetry

/-! ### The moments of a sum -/

/-- The second moments are linear on the complex functions of class `C²` at `0`. -/
theorem polarisationMoment_add_smul {d n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F F' : (Fin d × (Fin d → ZMod n) → E) → ℂ}
    (hF : ContDiffAt ℝ 2 F 0) (hF' : ContDiffAt ℝ 2 F' 0) (z : ℂ) (μ ν κ l : Fin d) :
    polarisationMoment (F + fun B ↦ z * F' B) μ ν κ l =
      polarisationMoment F μ ν κ l + z * polarisationMoment F' μ ν κ l := by
  have hz : ContDiffAt ℝ 2 (fun B ↦ z * F' B) 0 := contDiffAt_const.mul hF'
  have key : ∀ b b', polarisationCoeff (fun B ↦ z * F' B) b b' = z * polarisationCoeff F' b b' :=
    fun b b' ↦ by
    have h := polarisation_continuousLinearMap_comp hF' (ContinuousLinearMap.mul ℝ ℂ z)
    simp only [polarisationCoeff, Finset.mul_sum, Complex.real_smul]
    simp_rw [mul_left_comm z]
    simp only [← Finset.mul_sum]
    exact congrArg _ ((Finset.sum_congr rfl fun i _ ↦ h _ _).trans (Finset.mul_sum _ _ _).symm)
  simp only [polarisationMoment, polarisationKernel, polarisationCoeff_add hF hz, key, smul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_smul_comm]

/-! ### The moments of an invariant function -/

/-- **Core `prop:polarisation`(iv), the second moments, for any invariant function of the fields**:
let `F` be a complex function of the fields of the torus `(ℤ/n)⁴`, `n` even, of class `C²` at `0`
and invariant near `0` under the isometries of the torus, whose polarisation vanishes on the
gradients and decays as `C e^{−δ|x|_∞}`.  Then `∑_x Π_{μν}(x) x_κ x_λ` is `β(F) T_{μνκλ}` up to a
multiple of `C e^{−δn/4}`. -/
theorem norm_polarisationMoment_sub_beta_le {n : ℕ} [NeZero n] (hn : Even n) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : (Fin 4 × Site n → E) → ℂ} (hF : ContDiffAt ℝ 2 F 0)
    (hcov : ∀ h : LatticeSymm n, F ∘ h.fieldEquiv E =ᶠ[𝓝 0] F) (hward : VanishesOnGradients F)
    {C δ : ℝ} (hδ : 0 < δ) (hdec : IsPolarisationDecay F C δ) (μ ν κ l : Fin 4) :
    ‖polarisationMoment F μ ν κ l -
        polarisationBeta (d := 2) F * (polarisationTensor μ ν κ l : ℂ)‖ ≤
      18 * (51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))) := by
  have hW : ∀ μ (lam : (Fin 4 → ZMod n) → ℝ),
      ∑ x, ∑ ν, polarisationKernel F μ ν x * ((lam (x + Pi.single ν 1) - lam x : ℝ) : ℂ) = 0 := by
    intro μ lam
    have := hward.sum_smul_polarisationCoeff_right hF lam (μ, 0)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [bondGradient_apply, Complex.real_smul, mul_comm]
    rfl
  obtain ⟨-, -, h2⟩ := moments_complex (fun μ ν x ↦ polarisationKernel F μ ν x) hn
    (fun μ lam ↦ by simpa [Complex.re_sum] using congrArg Complex.re (hW μ lam))
    (fun μ lam ↦ by simpa [Complex.im_sum] using congrArg Complex.im (hW μ lam))
    (fun ε hε π μ ν x ↦ by
      simpa [mul_assoc] using polarisationKernel_signedPerm hcov ε hε π μ ν x) hδ
    (fun μ ν y i ↦ (hdec.isExpDecay_kernel μ ν y |> le_of_abs_le).trans <| by
      have hC := hdec.nonneg
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      refine mul_le_mul_of_nonpos_left ?_ (by linarith)
      have := norm_le_pi_norm (fun i ↦ (y i).valMinAbs) i
      rwa [Int.norm_eq_abs] at this)
  have hM : ∀ μ ν κ l, polarisationMoment F μ ν κ l =
      ∑ x, polarisationKernel F μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) := fun μ ν κ l ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Complex.real_smul, mul_comm]
    simp [nc]
  set e := 51 * 5040 * (4 / δ) ^ 7 * Real.exp (5 * δ / 2) * C * Real.exp (-(δ * n / 4))
  have h := h2 μ ν κ l
  have h₀ := h2 0 1 0 1
  rw [← hM, ← hM] at h h₀
  rw [show (invTensor 0 1 0 1 : ℝ) = 1 by simp [invTensor], Complex.ofReal_one, mul_one] at h₀
  have hT : ‖(polarisationTensor μ ν κ l : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real]; exact abs_invTensor_le μ ν κ l
  rw [invTensor_eq_polarisationTensor] at h
  have := norm_sub_le (polarisationMoment F μ ν κ l - polarisationMoment F 1 2 1 2 *
    (polarisationTensor μ ν κ l : ℂ)) ((polarisationMoment F 0 1 0 1 -
      polarisationMoment F 1 2 1 2) * (polarisationTensor μ ν κ l : ℂ))
  have h₁ := mul_le_mul h₀ hT (norm_nonneg _) ((norm_nonneg _).trans h₀)
  rw [← norm_mul] at h₁
  refine le_trans (le_of_eq ?_) (this.trans ((add_le_add h h₁).trans_eq (by ring)))
  congr 1
  rw [polarisationBeta]
  ring_nf

end WilsonLoop

end CoreLean
