module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
public import CoreLean.PolarisationWard
public import CoreLean.WilsonLoop.Core.LieForm
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Annihilates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equiv
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.PiCongr
public import CoreLean.WilsonLoop.GaugeGroup.InvariantForms

/-!
# The polarisation of a function of the unit fields, and its coefficient

Core `def:polarisation` attaches to a family of regular terms the second derivative at `B = 0` of
the sum of its terms at the minimal configurations `U_j(e^{iB})`, as a function of the unit field
`B` on the positive bonds of the torus with values in `𝔤`.  The construction only uses that
function, and [WL] (`eq:polarisation-coefficient`, `lem:zero-coupling-family`) applies it to other
functions, such as `B ↦ log Z^{(k)}(U_{k+1}(e^{iB}))`.  This file therefore defines the
polarisation and the coefficient of an arbitrary function `F` of the unit fields:

* the **polarisation** `Π(B₁, B₂) = ∂_s∂_t F(sB₁ + tB₂)|_{s=t=0}` (`eq:polarisation`), the second
  Fréchet derivative of `F` at `0`;
* the **trace-form coefficients** `Π(b, b')`, with `Π(X 𝟙_b, Y 𝟙_{b'}) = Π(b, b') tr XY` when `F` is
  invariant under the constant gauge transformations and `𝔤` is simple (`def:polarisation`(ii));
* the **kernel** `Π_{μν}(x) = Π(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)` on the torus `(ℤ/n)^d`;
* the **coefficient** `β(F) = Σ_x Π_{12}(x) x₁x₂` with the coordinates of `x` in `(-n/2, n/2]`
  (`eq:coefficient`, `eq:polarisation-coefficient`).

## Main definitions

* `CoreLean.WilsonLoop.polarisation F`: `Π = D²F(0)`, a continuous bilinear map.
* `CoreLean.WilsonLoop.polarisationCoeff F b b'`: `Π(b, b')`, defined for every `F` as the
  normalised trace `(dim 𝔤)⁻¹ Σ_a Π(T_a 𝟙_b, T_a 𝟙_{b'})` over an orthonormal basis `T_a`.
* `CoreLean.WilsonLoop.polarisationKernel F μ ν x`: `Π_{μν}(x)`.
* `CoreLean.WilsonLoop.polarisationMoment F μ ν κ λ`: the second moment
  `Σ_x Π_{μν}(x) x_κ x_λ` (`eq:polarisation-moments`, left side).
* `CoreLean.WilsonLoop.polarisationBeta F`: the coefficient `β(F)`, the moment with
  `μ = κ = 1`, `ν = λ = 2`.
* `CoreLean.WilsonLoop.momentum q`, `CoreLean.WilsonLoop.planeWave q`: the momentum
  `p = 2πq̃/n` of a label `q ∈ (ℤ/n)^d` and its plane wave `x ↦ e^{ip·x}`, a character of the torus
  (Core `def:symbols`(i)).
* `CoreLean.WilsonLoop.polarisationSymbol F ψ`: the symbol `Π̂_{μν}(ψ) = Σ_x Π_{μν}(x) ψ(x)` of
  the kernel at a character `ψ` (Supplement `S-sec:k-step-total`, `S-eq:symbol-plane-wave`).
* `CoreLean.WilsonLoop.bondGradient M λ`, `CoreLean.WilsonLoop.gradientSymbol ψ`: the gradient
  `(dλ)(μ, y) = λ(y + e_μ) - λ(y)` of a function on the sites, and its symbol `ψ(e_μ) - 1` at a
  character, `e^{ip_μ} - 1` at the plane wave of `p` (`gradientSymbol_planeWave`).
* `CoreLean.WilsonLoop.VanishesOnGradients F`: the identity `prop:polarisation`(iii),
  `Σ_b Π(b, b') (dλ)(b) = 0` for every real function `λ` on the sites, as a predicate.
* `CoreLean.WilsonLoop.permField E σ ε`, `CoreLean.WilsonLoop.adField hG β w`,
  `CoreLean.WilsonLoop.translateBond a`: the weighted permutations `B ↦ ε · B ∘ σ⁻¹` of the fields
  (the isometries of the torus), the constant gauge transformations `B ↦ Ad_w ∘ B`, and the
  translations of the positive bonds of the torus; `adField_eq_lieAd`: the constant case of the
  gauge transformations `lieAd` of `Core/LieForm.lean`.
* `CoreLean.WilsonLoop.fundamentalBox d n`, `CoreLean.WilsonLoop.liftKernel F`: the integer points
  of `(-n/2, n/2]^d` and the kernel read on them, extended by `0`, for upstream's moment algebra
  `CoreLean.Polarisation` (`PolarisationWard.lean`, `PolarisationSym.lean`).

## Main statements

* `polarisation_eq_deriv_deriv`: `Π(B₁, B₂)` is the mixed partial derivative of
  `eq:polarisation`, for `F` of class `C²` at `0`.
* `polarisation_congr`, `polarisationBeta_congr`: `Π` and `β(F)` depend only on `F` near `0`.
* `polarisation_comm`, `polarisationCoeff_comm`: the symmetry `Π(b, b') = Π(b', b)`
  (`prop:polarisation`(ii), second part).
* `polarisation_comp_continuousLinearEquiv`, `polarisationCoeff_perm`: the transport of the
  polarisation along a linear symmetry of the fields, and the invariance
  `Π(σb, σb') = ε ε' Π(b, b')` under a signed permutation of the bonds which preserves `F`
  (`prop:polarisation`(ii), first part, with the extension `Π(b⁻¹, b') = -Π(b, b')`);
  `polarisationCoeff_translate`: for a translation invariant `F`,
  `Π(⟨y, y + e_μ⟩, ⟨y + x, y + x + e_ν⟩) = Π_{μν}(x)`.
* `polarisation_add`, `polarisation_add_const`, `polarisationBeta_add`,
  `polarisationBeta_add_const`: the polarisation and the coefficient are additive on the
  functions of class `C²`, and blind to constants ([WL] `eq:beta-split`,
  `lem:zero-coupling-family`).
* `polarisation_single_single`, `polarisation_eq_sum`: **`def:polarisation`(ii)**:
  for a simple group and `F` invariant under the constant gauge transformations,
  `Π(B₁, B₂) = Σ_{b, b'} ⟨B₁(b), B₂(b')⟩ Π(b, b')`, with values in any real normed space.
* `sum_norm_sq_bondGradient_le`: `Σ_b |(dλ)(b)|² ≤ 4d Σ_x |λ(x)|²`.
* `planeWave_apply_eq_exp`: the plane wave of `q` is `x ↦ e^{ip·x}` with `p = momentum q`.
* `vanishesOnGradients_of_polarisation`: the vanishing `Π(dλ, B) = 0` of the polarisation gives
  `prop:polarisation`(iii); `VanishesOnGradients.sum_smul_polarisationCoeff_right`: (iii) in the
  second argument, by the symmetry (ii).
* `polarisationSymbol_mulVec_gradientSymbol`, `star_gradientSymbol_vecMul_polarisationSymbol`,
  `polarisationSymbol_annihilates`: the symbol of a polarisation which vanishes on the gradients
  (Core `prop:polarisation`(iii)) annihilates the symbol of the gradient on both sides, the first
  two relations of Supplement `S-eq:level-symbols`.
* `polarisationMoment_eq_m2`, `polarisationBeta_eq_m2`: the moments are upstream's
  `Polarisation.m2` of the lifted kernel, so that upstream's moment algebra
  (`Polarisation.polarisation_moments`, `Polarisation.second_moments_approx`) applies to them.

## Implementation notes

* **Units.** The torus is `(ℤ/n)^d`, in the units of the lattice `T^{(j)}` (`a_j = 1`): the
  points `x/a_j` of `eq:coefficient` are the sites themselves, with the representatives
  `ZMod.valMinAbs` in `(-n/2, n/2]`.  A positive bond `⟨x, x + e_μ⟩` is the pair `(μ, x)`, as in
  `CoreLean.WilsonLoop.CoordinateSets`; the unit fields are the functions on the positive bonds.
* **Values.** `F` takes values in any real normed space `W`, and so do `Π(b, b')` and `β`; the
  Core's `Π(b, b')` are complex numbers (`W = ℂ`), real when `F` is real up to a constant, and the
  coefficient which changes the coupling is real.  The trace-form decomposition
  (`def:polarisation`(ii)) holds for every `W`: it is [WL] `lem:invariant-forms` with values in
  `W` (`GaugeGroup.IsSimple.eq_inner_smul_of_adInvariant`).
* **Invariance near `0`.** The source's functions, such as `B ↦ log Z^{(k)}(U_{k+1}(e^{iB}))`, are
  defined for small `B` only; the invariance hypotheses are therefore `F ∘ A =ᶠ[𝓝 0] F`, and the
  polarisation depends only on `F` near `0` (`polarisation_congr`).
* **Junk values.** `polarisation F` is the second Fréchet derivative, `0` where `F` is not
  differentiable; the statements which identify it with the mixed partial derivatives or use its
  symmetry assume `ContDiffAt ℝ 2 F 0`.  `polarisationCoeff` is defined for every `F` by the
  normalised trace, which is the number of `def:polarisation`(ii) when that number exists.
* **Not here.** The decay `prop:polarisation`(i), the Ward identity (iii) and the moments (iv)
  are properties of the families of regular terms; the torus chain `𝔗_∞` and the limit of the
  coefficients along it ([WL] `eq:beta-definition`) come with the functions of the construction.

## References

* Core, `def:polarisation`, `eq:polarisation`, `eq:coefficient`, `prop:polarisation`.
* [WL] `eq:polarisation-coefficient`, `lem:invariant-forms`, `lem:zero-coupling-family`.
-/

@[expose] public section

open Filter Module
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The polarisation of a function -/

section Polarisation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (F : V → W)

/-- **The polarisation of `F`** (Core `def:polarisation`(i), `eq:polarisation`): the bilinear form
`Π(B₁, B₂) = ∂_s∂_t F(sB₁ + tB₂)|_{s=t=0}`, defined as the second Fréchet derivative `D²F(0)`
(`polarisation_eq_deriv_deriv`). -/
def polarisation : V →L[ℝ] V →L[ℝ] W :=
  fderiv ℝ (fderiv ℝ F) 0

/-- `Π(B₁, B₂) = D²F(0)(B₁, B₂)`. -/
theorem polarisation_apply (B₁ B₂ : V) :
    polarisation F B₁ B₂ = fderiv ℝ (fderiv ℝ F) 0 B₁ B₂ :=
  rfl

/-- `Π(B₁, B₂)` is the iterated derivative `D²F(0)` applied to `(B₁, B₂)`. -/
theorem polarisation_eq_iteratedFDeriv (B₁ B₂ : V) :
    polarisation F B₁ B₂ = iteratedFDeriv ℝ 2 F 0 ![B₁, B₂] := by
  rw [iteratedFDeriv_two_apply]
  rfl

variable {F}

/-- **The polarisation is the mixed partial derivative of `eq:polarisation`**:
`Π(B₁, B₂) = ∂_s∂_t F(sB₁ + tB₂)|_{s=t=0}` for `F` of class `C²` at `0`. -/
theorem polarisation_eq_deriv_deriv (hF : ContDiffAt ℝ 2 F 0) (B₁ B₂ : V) :
    polarisation F B₁ B₂ = deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ F (s • B₁ + t • B₂)) 0) 0 := by
  have hline : Tendsto (fun s : ℝ ↦ s • B₁) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const B₁
  -- the inner derivative is `DF(sB₁)[B₂]` for `s` near `0`
  have hinner : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ F (s • B₁ + t • B₂)) 0) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ F (s • B₁) B₂ := by
    refine (hline.eventually (hF.eventually_differentiableAt (by norm_num))).mono fun s hs ↦ ?_
    have hl : HasDerivAt (fun t : ℝ ↦ s • B₁ + t • B₂) B₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const B₂).const_add (s • B₁)
    exact (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv
  rw [hinner.deriv_eq]
  have hl : HasDerivAt (fun s : ℝ ↦ s • B₁) B₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const B₁
  have h := ((hF.differentiableAt_fderiv le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) B₂)
  simp only [Function.comp_apply, map_zero, add_zero] at h
  rw [h.deriv, polarisation_apply]

/-- **The polarisation is symmetric** for `F` of class `C²` at `0` (the symmetry of the second
derivative; Core, proof of `prop:polarisation`(ii)). -/
theorem polarisation_comm (hF : ContDiffAt ℝ 2 F 0) (B₁ B₂ : V) :
    polarisation F B₁ B₂ = polarisation F B₂ B₁ :=
  (hF.isSymmSndFDerivAt (by simp)) B₁ B₂

/-- **The polarisation along a linear change of the fields**: `Π_{F ∘ A}(B₁, B₂) =
Π_F(A B₁, A B₂)` for a continuous linear equivalence `A`. -/
theorem polarisation_comp_continuousLinearEquiv (F : V → W) (A : V ≃L[ℝ] V) (B₁ B₂ : V) :
    polarisation (F ∘ A) B₁ B₂ = polarisation F (A B₁) (A B₂) := by
  simpa [polarisation] using
    A.symm.fderiv_fderiv_comp_comp_symm_apply (ContinuousLinearEquiv.refl ℝ W) F 0 B₁ B₂

/-- **The polarisation depends only on `F` near `0`.** -/
theorem polarisation_congr {G : V → W} (h : F =ᶠ[𝓝 0] G) : polarisation F = polarisation G :=
  h.fderiv.fderiv_eq

/-- **A linear symmetry of `F` is a symmetry of its polarisation**: if `F ∘ A = F` near `0`, then
`Π(A B₁, A B₂) = Π(B₁, B₂)`. -/
theorem polarisation_map_of_comp_eq {A : V ≃L[ℝ] V} (hA : F ∘ A =ᶠ[𝓝 0] F) (B₁ B₂ : V) :
    polarisation F (A B₁) (A B₂) = polarisation F B₁ B₂ := by
  rw [← polarisation_comp_continuousLinearEquiv, polarisation_congr hA]

variable (F) in
/-- A constant does not change the polarisation. -/
@[simp]
theorem polarisation_add_const (c : W) : polarisation (fun B ↦ F B + c) = polarisation F := by
  have h : fderiv ℝ (fun B ↦ F B + c) = fderiv ℝ F := funext fun _ ↦ fderiv_add_const c
  rw [polarisation, h, polarisation]

/-- **The polarisation is additive** on the functions of class `C²` at `0`. -/
theorem polarisation_add {F G : V → W} (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) :
    polarisation (F + G) = polarisation F + polarisation G := by
  have h : fderiv ℝ (F + G) =ᶠ[𝓝 0] fderiv ℝ F + fderiv ℝ G :=
    ((hF.eventually_differentiableAt (by norm_num)).and
      (hG.eventually_differentiableAt (by norm_num))).mono fun y hy ↦ fderiv_add hy.1 hy.2
  rw [polarisation, h.fderiv_eq,
    fderiv_add (hF.differentiableAt_fderiv le_rfl) (hG.differentiableAt_fderiv le_rfl)]
  rfl

end Polarisation

/-! ### Weighted permutations of the bonds -/

section PermField

variable {β : Type*} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The weighted permutation of the fields** along a permutation `σ` of the bonds with weights
`ε`: `(A B)(b) = ε(b) B(σ⁻¹ b)`.  The isometries of the torus which preserve the lattice act on the
fields on the positive bonds in this way, with the signs `ε(b) = -1` where the image of a positive
bond is negative (`B(b⁻¹) = -B(b)`); these are `LatticeSymm.fieldEquiv`
(`Core/PolarisationSymmetry.lean`).  It is `ContinuousLinearEquiv.piCongr'` along `σ` with
the weights `ε(b)`. -/
def permField (σ : Equiv.Perm β) (ε : β → ℝˣ) : (β → E) ≃L[ℝ] (β → E) :=
  ContinuousLinearEquiv.piCongr' σ fun b ↦ ContinuousLinearEquiv.smulLeft (ε b)

variable {E}

@[simp]
theorem permField_apply (σ : Equiv.Perm β) (ε : β → ℝˣ) (B : β → E) (b : β) :
    permField E σ ε B b = (ε b : ℝ) • B (σ.symm b) :=
  rfl

/-- The trivial weighted permutation is the identity. -/
@[simp]
theorem permField_one : permField E (1 : Equiv.Perm β) 1 = ContinuousLinearEquiv.refl ℝ _ := by
  ext B b
  simp [Equiv.Perm.one_def]

/-- The composition of two weighted permutations of the fields. -/
theorem permField_trans (σ τ : Equiv.Perm β) (ε δ : β → ℝˣ) :
    (permField E σ ε).trans (permField E τ δ) = permField E (σ.trans τ) (δ * (ε ∘ τ.symm)) := by
  ext B b
  simp [mul_smul]

/-- The inverse of a weighted permutation of the fields: `(A⁻¹ B)(b) = ε(σ b)⁻¹ B(σ b)`. -/
theorem permField_symm (σ : Equiv.Perm β) (ε : β → ℝˣ) :
    (permField E σ ε).symm = permField E σ⁻¹ fun b ↦ (ε (σ b))⁻¹ := by
  ext B b
  simp [permField, ContinuousLinearEquiv.piCongr'_symm_apply, Equiv.Perm.inv_def]

@[simp]
theorem permField_single [DecidableEq β] (σ : Equiv.Perm β) (ε : β → ℝˣ) (b : β) (X : E) :
    permField E σ ε (Pi.single b X) = Pi.single (σ b) ((ε (σ b) : ℝ) • X) := by
  funext c
  rw [permField_apply]
  rcases eq_or_ne c (σ b) with rfl | hc
  · simp
  · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne (fun h ↦ hc (by rw [← h]; simp)), smul_zero]

end PermField

/-! ### The coefficients of the bonds -/

section Coefficients

variable {β E W : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (F : (β → E) → W)

/-- **The coefficient `Π(b, b')` of two bonds** (Core `def:polarisation`(ii)): the normalised trace
`(dim E)⁻¹ Σ_a Π(T_a 𝟙_b, T_a 𝟙_{b'})` of the bilinear form `(X, Y) ↦ Π(X 𝟙_b, Y 𝟙_{b'})` over an
orthonormal basis `T_a` of `E`.  When that form is `c ⟨X, Y⟩`, as it is for a simple group and a
function invariant under the constant gauge transformations (`polarisation_single_single`), this
is `c` (`polarisationCoeff_eq_of_forall`). -/
def polarisationCoeff (b b' : β) : W :=
  (finrank ℝ E : ℝ)⁻¹ • ∑ i, polarisation F (Pi.single b (stdOrthonormalBasis ℝ E i))
    (Pi.single b' (stdOrthonormalBasis ℝ E i))

variable {F}

/-- If `Π(X 𝟙_b, Y 𝟙_{b'}) = ⟨X, Y⟩ c` for all `X, Y`, then `Π(b, b') = c`. -/
theorem polarisationCoeff_eq_of_forall [Nontrivial E] {b b' : β} {c : W}
    (h : ∀ X Y : E, polarisation F (Pi.single b X) (Pi.single b' Y) = inner ℝ X Y • c) :
    polarisationCoeff F b b' = c := by
  have hpos : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [polarisationCoeff, h, real_inner_self_eq_norm_sq,
    (stdOrthonormalBasis ℝ E).orthonormal.1, one_pow, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hpos]

/-- **`Π(b, b') = Π(b', b)`** for `F` of class `C²` at `0` (Core `prop:polarisation`(ii)). -/
theorem polarisationCoeff_comm (hF : ContDiffAt ℝ 2 F 0) (b b' : β) :
    polarisationCoeff F b b' = polarisationCoeff F b' b := by
  simp only [polarisationCoeff, polarisation_comm hF (Pi.single b _)]

variable (F) in
@[simp]
theorem polarisationCoeff_add_const (c : W) :
    polarisationCoeff (fun B ↦ F B + c) = polarisationCoeff F := by
  funext b b'
  simp [polarisationCoeff]

/-- `Π(b, b')` is additive on the functions of class `C²` at `0`. -/
theorem polarisationCoeff_add {F G : (β → E) → W} (hF : ContDiffAt ℝ 2 F 0)
    (hG : ContDiffAt ℝ 2 G 0) (b b' : β) :
    polarisationCoeff (F + G) b b' = polarisationCoeff F b b' + polarisationCoeff G b b' := by
  simp only [polarisationCoeff, polarisation_add hF hG, add_apply,
    Finset.sum_add_distrib, smul_add]

/-- **The coefficients along a symmetry of the bonds** (Core `prop:polarisation`(ii)): if `F` is
invariant near `0` under the weighted permutation `(A B)(b) = ε(b) B(σ⁻¹ b)` of the fields, then
`Π(σb, σb') = ε(σb)⁻¹ ε(σb')⁻¹ Π(b, b')`.  For signs `ε = ±1` this is `Π(σb, σb') = ε ε' Π(b, b')`,
the invariance of (ii) with the extension `Π(b⁻¹, b') = -Π(b, b')` to the negative bonds. -/
theorem polarisationCoeff_perm {σ : Equiv.Perm β} {ε : β → ℝˣ}
    (hF : F ∘ permField E σ ε =ᶠ[𝓝 0] F) (b b' : β) :
    polarisationCoeff F (σ b) (σ b') =
      ((ε (σ b) : ℝ)⁻¹ * (ε (σ b') : ℝ)⁻¹) • polarisationCoeff F b b' := by
  have h (X Y : E) : polarisation F (Pi.single (σ b) X) (Pi.single (σ b') Y) =
      ((ε (σ b) : ℝ)⁻¹ * (ε (σ b') : ℝ)⁻¹) • polarisation F (Pi.single b X) (Pi.single b' Y) := by
    have key := polarisation_map_of_comp_eq hF (Pi.single b ((ε (σ b) : ℝ)⁻¹ • X))
      (Pi.single b' ((ε (σ b') : ℝ)⁻¹ • Y))
    simp only [permField_single, smul_smul, mul_inv_cancel₀ (ε _).ne_zero, one_smul] at key
    rw [key, Pi.single_smul', Pi.single_smul', map_smul, map_smul, smul_apply,
      smul_smul, mul_comm]
  simp only [polarisationCoeff, h, ← Finset.smul_sum, smul_comm _ ((finrank ℝ E : ℝ)⁻¹)]

end Coefficients

/-! ### The coefficients of a gauge invariant function: `def:polarisation`(ii) -/

section Gauge

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β] [DecidableEq β]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : (β → LieSpace hG) → W}

/-- `Ad_w` applied to the values of a field, `B ↦ Ad_w ∘ B`: the constant gauge transformation by
`w` of the unit fields: `ContinuousLinearEquiv.piCongr'` along the identity with the weights
`Ad_w` (`ContinuousLinearEquiv.piCongr'_refl_left`). -/
def adField (hG : G.LieInput) (β : Type*) (w : G.carrier) :
    (β → LieSpace hG) ≃L[ℝ] (β → LieSpace hG) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ (LieSpace.adHom hG w).toContinuousLinearEquiv

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem adField_apply (w : G.carrier) (B : β → LieSpace hG) (b : β) :
    adField hG β w B b = LieSpace.adHom hG w (B b) :=
  rfl

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem adField_one : adField hG β 1 = ContinuousLinearEquiv.refl ℝ _ := by
  ext B b
  simp

omit [Fintype β] [DecidableEq β] in
theorem adField_mul (w w' : G.carrier) (B : β → LieSpace hG) :
    adField hG β (w * w') B = adField hG β w (adField hG β w' B) := by
  funext b
  simp [map_mul]

omit [Fintype β] in
@[simp]
theorem adField_single (w : G.carrier) (b : β) (X : LieSpace hG) :
    adField hG β w (Pi.single b X) = Pi.single b (LieSpace.adHom hG w X) := by
  funext c
  rcases eq_or_ne c b with rfl | hc
  · simp
  · simp [Pi.single_eq_of_ne hc]

omit [Fintype β] [DecidableEq β] in
/-- On the fields of a set of bonds of the lattice, `adField` is the gauge transformation `lieAd`
by the constant function `w`. -/
theorem adField_eq_lieAd {n : ℕ} (T : Finset (Fin 4 × Site n)) (w : G.carrier)
    (B : T → LieSpace hG) :
    adField hG T w B =
      lieAd hG T (v := fun _ ↦ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (fun _ ↦ w.2) B :=
  rfl

/-- **Core `def:polarisation`(ii)** for the fields of two bonds: if `𝔤` is simple and `F` is
invariant near `0` under the constant gauge transformations, `F(Ad_w ∘ B) = F(B)` for `w ∈ G` and
`B` near `0`, then `Π(X 𝟙_b, Y 𝟙_{b'}) = ⟨X, Y⟩ Π(b, b')`, with `⟨X, Y⟩ = tr XY` on `𝔤`.  The
bilinear map `(X, Y) ↦ Π(X 𝟙_b, Y 𝟙_{b'})` is `Ad(G)`-invariant, hence `⟨X, Y⟩` times its
normalised trace `Π(b, b')` ([WL] `lem:invariant-forms`,
`GaugeGroup.IsSimple.eq_inner_smul_of_adInvariant`).  The values are in any real normed space `W`,
for instance `ℂ`, where the source's `Π(b, b')` are complex numbers. -/
theorem polarisation_single_single (hsimple : G.IsSimple)
    (hF : ∀ w : G.carrier, F ∘ adField hG β w =ᶠ[𝓝 0] F) (b b' : β) (X Y : LieSpace hG) :
    polarisation F (Pi.single b X) (Pi.single b' Y) = inner ℝ X Y • polarisationCoeff F b b' := by
  let Φ : LieSpace hG →ₗ[ℝ] LieSpace hG →ₗ[ℝ] W :=
    LinearMap.mk₂ ℝ (fun X Y ↦ polarisation F (Pi.single b X) (Pi.single b' Y))
      (fun X X' Y ↦ by simp [Pi.single_add]) (fun c X Y ↦ by simp [Pi.single_smul'])
      (fun X Y Y' ↦ by simp [Pi.single_add]) (fun c X Y ↦ by simp [Pi.single_smul'])
  have hΦ (w : G.carrier) (X Y : LieSpace hG) :
      Φ (LieSpace.adHom hG w X) (LieSpace.adHom hG w Y) = Φ X Y := by
    simp only [Φ, LinearMap.mk₂_apply, ← adField_single]
    exact polarisation_map_of_comp_eq (hF w) _ _
  exact hsimple.eq_inner_smul_of_adInvariant Φ hΦ X Y

/-- **Core `def:polarisation`(ii)**: if `𝔤` is simple and `F` is invariant near `0` under the
constant gauge transformations, `Π(B₁, B₂) = Σ_{b, b'} tr B₁(b) B₂(b') Π(b, b')`. -/
theorem polarisation_eq_sum (hsimple : G.IsSimple)
    (hF : ∀ w : G.carrier, F ∘ adField hG β w =ᶠ[𝓝 0] F) (B₁ B₂ : β → LieSpace hG) :
    polarisation F B₁ B₂ = ∑ b, ∑ b', inner ℝ (B₁ b) (B₂ b') • polarisationCoeff F b b' := by
  conv_lhs => rw [← Finset.univ_sum_single B₁, ← Finset.univ_sum_single B₂]
  simp only [map_sum, sum_apply, polarisation_single_single hsimple hF]
  exact Finset.sum_comm

end Gauge

/-! ### The kernel and the coefficient on the torus -/

section Torus

variable {d n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The kernel `Π_{μν}(x) = Π(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)`** of a function of the fields on the
positive bonds `(μ, x)` of the torus `(ℤ/n)^d` (Core `def:polarisation`(ii)). -/
def polarisationKernel (F : (Fin d × (Fin d → ZMod n) → E) → W) (μ ν : Fin d)
    (x : Fin d → ZMod n) : W :=
  polarisationCoeff F (μ, 0) (ν, x)

/-- **The second moments `Σ_x Π_{μν}(x) x_κ x_λ`** of the kernel (Core `eq:polarisation-moments`,
left side), with the coordinates of `x` in `(-n/2, n/2]` (`ZMod.valMinAbs`). -/
def polarisationMoment (F : (Fin d × (Fin d → ZMod n) → E) → W) (μ ν κ l : Fin d) : W :=
  ∑ x : Fin d → ZMod n, (((x κ).valMinAbs : ℝ) * (x l).valMinAbs) • polarisationKernel F μ ν x

/-- **The coefficient `β(F) = Σ_x Π_{12}(x) x₁x₂`** of a function of the fields of the torus
(Core `eq:coefficient`, [WL] `eq:polarisation-coefficient`), the coordinates of `x` being taken in
`(-n/2, n/2]`; the directions `1, 2` are `0, 1 : Fin (d + 2)`. -/
def polarisationBeta (F : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W) : W :=
  polarisationMoment F 0 1 0 1

omit [NeZero n] in
/-- The translation `(μ, y) ↦ (μ, a + y)` of the positive bonds of the torus.  With the weights
`1` it acts on the fields by `permField`; it is the translation `LatticeSymm.translation a` of
`Core/LatticeTransport.lean` read on the positive bonds (`LatticeSymm.bondPerm_translation`,
`LatticeSymm.fieldEquiv_translation` in `Core/PolarisationSymmetry.lean`). -/
def translateBond (a : Fin d → ZMod n) : Equiv.Perm (Fin d × (Fin d → ZMod n)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addLeft a)

omit [NeZero n] in
@[simp]
theorem translateBond_apply (a : Fin d → ZMod n) (b : Fin d × (Fin d → ZMod n)) :
    translateBond a b = (b.1, a + b.2) :=
  rfl

/-- **The kernel determines the coefficients** of a function invariant under the translations of
the torus near `0` (Core `prop:polarisation`(ii) for the translations):
`Π(⟨y, y + e_μ⟩, ⟨y + x, y + x + e_ν⟩) = Π_{μν}(x)`. -/
theorem polarisationCoeff_translate {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hF : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F) (μ ν : Fin d)
    (y x : Fin d → ZMod n) :
    polarisationCoeff F (μ, y) (ν, y + x) = polarisationKernel F μ ν x := by
  have h := polarisationCoeff_perm (hF y) (μ, 0) (ν, x)
  simp only [translateBond_apply, add_zero, Pi.one_apply, Units.val_one, inv_one, mul_one,
    one_smul] at h
  exact h

/-- **The coefficient depends only on the germ at zero** ([WL] `eq:polarisation-coefficient`, Core
`def:polarisation`). -/
theorem polarisationBeta_congr {F G : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W}
    (h : F =ᶠ[𝓝 0] G) : polarisationBeta F = polarisationBeta G := by
  simp only [polarisationBeta, polarisationMoment, polarisationKernel, polarisationCoeff,
    polarisation_congr h]

@[simp]
theorem polarisationKernel_add_const (F : (Fin d × (Fin d → ZMod n) → E) → W) (c : W) :
    polarisationKernel (fun B ↦ F B + c) = polarisationKernel F := by
  funext μ ν x
  simp [polarisationKernel]

@[simp]
theorem polarisationMoment_add_const (F : (Fin d × (Fin d → ZMod n) → E) → W) (c : W) :
    polarisationMoment (fun B ↦ F B + c) = polarisationMoment F := by
  funext μ ν κ l
  simp [polarisationMoment]

/-- A constant does not change the coefficient. -/
@[simp]
theorem polarisationBeta_add_const (F : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W)
    (c : W) : polarisationBeta (fun B ↦ F B + c) = polarisationBeta F := by
  simp [polarisationBeta]

/-- **The coefficient is additive** on the functions of class `C²` at `0` ([WL], before
`eq:beta-split`: "the moment is linear in the family"). -/
theorem polarisationBeta_add {F G : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → E) → W}
    (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) :
    polarisationBeta (F + G) = polarisationBeta F + polarisationBeta G := by
  simp only [polarisationBeta, polarisationMoment, polarisationKernel,
    polarisationCoeff_add hF hG, smul_add, Finset.sum_add_distrib]

/-! #### Momenta, plane waves and symbols -/

/-- **The plane wave of the momentum label `q`**: the character `x ↦ e^{2πi q·x/n}` of the torus
`(ℤ/n)^d` (`ZMod.stdAddChar` of the dot product), the function `x ↦ e^{ip·x}` of the momentum
`p = 2πq/n` (`planeWave_apply_eq_exp`; Core `def:symbols`(i)). -/
def planeWave (q : Fin d → ZMod n) : AddChar (Fin d → ZMod n) ℂ where
  toFun x := ZMod.stdAddChar (q ⬝ᵥ x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [dotProduct_add, AddChar.map_add_eq_mul]

@[simp]
theorem planeWave_apply (q x : Fin d → ZMod n) : planeWave q x = ZMod.stdAddChar (q ⬝ᵥ x) :=
  rfl

/-- The plane wave of the momentum `0` is the trivial character. -/
@[simp]
theorem planeWave_zero : planeWave (0 : Fin d → ZMod n) = 1 := by
  ext x
  simp

/-- **The momentum `p = 2πq̃/n` of a label `q`** of the torus `(ℤ/n)^d`, with the representatives
`q̃ = ZMod.valMinAbs q` in `(-n/2, n/2]`, so that `|p_i| ≤ π` (`abs_momentum_le`; in fact
`p ∈ (-π, π]^d`): the momenta `T̃` of Core `def:symbols`(i), in the units of the lattice, with the
representatives in `(-π, π]` where the Core takes `[-π, π)`. -/
def momentum (q : Fin d → ZMod n) : Fin d → ℝ :=
  fun i ↦ 2 * Real.pi * (q i).valMinAbs / n

/-- **The momenta lie in `(-π, π]^d`**, the representatives `ZMod.valMinAbs` lying in
`(-n/2, n/2]`. -/
theorem momentum_mem_Ioc (q : Fin d → ZMod n) (i : Fin d) :
    momentum q i ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h := (q i).valMinAbs_mem_Ioc
  have h₁ : -(n : ℝ) < (q i).valMinAbs * 2 := by exact_mod_cast h.1
  have h₂ : ((q i).valMinAbs : ℝ) * 2 ≤ n := by exact_mod_cast h.2
  rw [momentum, Set.mem_Ioc, lt_div_iff₀ hn, div_le_iff₀ hn]
  constructor <;> nlinarith [Real.pi_pos]

/-- The momenta lie in `[-π, π]^d`. -/
theorem abs_momentum_le (q : Fin d → ZMod n) (i : Fin d) : |momentum q i| ≤ Real.pi :=
  abs_le.2 ⟨(momentum_mem_Ioc q i).1.le, (momentum_mem_Ioc q i).2⟩

/-- The momentum vanishes exactly at the label `0`. -/
@[simp]
theorem momentum_eq_zero_iff {q : Fin d → ZMod n} : momentum q = 0 ↔ q = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [funext_iff, momentum, Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, hn, or_false,
    Real.pi_ne_zero, OfNat.ofNat_ne_zero, false_or, Int.cast_eq_zero, ZMod.valMinAbs_eq_zero]

/-- `|p|² > 0` at the momentum `p` of a label `q ≠ 0`. -/
theorem sum_momentum_sq_pos {q : Fin d → ZMod n} (hq : q ≠ 0) : 0 < ∑ i, momentum q i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, momentum q i ≠ 0 := by
    by_contra! h
    exact hq (momentum_eq_zero_iff.1 (funext h))
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ ↦ sq_nonneg (momentum q j))
    (Finset.mem_univ i))

/-- **The plane wave is `x ↦ e^{ip·x}`** with the momentum `p` of the label (`momentum`) and the
representatives `x̃ = ZMod.valMinAbs x` of the sites. -/
theorem planeWave_apply_eq_exp (q x : Fin d → ZMod n) :
    planeWave q x = Complex.exp (Complex.I * ∑ i, (momentum q i * (x i).valMinAbs : ℝ)) := by
  have hdot : q ⬝ᵥ x = ((∑ i, (q i).valMinAbs * (x i).valMinAbs : ℤ) : ZMod n) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
  rw [planeWave_apply, hdot, ZMod.stdAddChar_coe]
  congr 1
  simp only [momentum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The symbol of the polarisation** at a character `ψ` of the torus (Supplement
`S-sec:k-step-total`, before `S-eq:symbol-plane-wave`): the matrix
`Π̂_{μν}(ψ) = Σ_x Π_{μν}(x) ψ(x)` of the kernel `Π_{μν}` (`polarisationKernel`); at the plane wave
`ψ = planeWave q` of the momentum `p` it is `Σ_x Π_{μν}(x) e^{ip·x}`.  For a function which is
invariant under the translations, the polarisation at the plane wave `B = b e^{ip·y}` is
`Π(B^*, B) = |T| Σ_{μν} tr(b_μ^* b_ν) Π̂_{μν}(p)` (`S-eq:symbol-plane-wave`):
`polarisationForm_planeWaveField` (`Core/PolarisationFourier.lean`), for each component of `b` in
an orthonormal basis of `𝔤`, which `polarisationForm_ofReal` relates to the polarisation for a
function invariant under the constant gauge transformations. -/
def polarisationSymbol (F : (Fin d × (Fin d → ZMod n) → E) → ℝ)
    (ψ : AddChar (Fin d → ZMod n) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun μ ν ↦ ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) * ψ x

theorem polarisationSymbol_apply (F : (Fin d × (Fin d → ZMod n) → E) → ℝ)
    (ψ : AddChar (Fin d → ZMod n) ℂ) (μ ν : Fin d) :
    polarisationSymbol F ψ μ ν = ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) * ψ x :=
  rfl

/-- At the trivial character the symbol is the sum of the kernel, its zeroth moment. -/
@[simp]
theorem polarisationSymbol_one (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (μ ν : Fin d) :
    polarisationSymbol F 1 μ ν = ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) := by
  simp [polarisationSymbol_apply]

/-- A constant does not change the symbol. -/
@[simp]
theorem polarisationSymbol_add_const (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (c : ℝ) :
    polarisationSymbol (fun B ↦ F B + c) = polarisationSymbol F := by
  funext ψ
  simp [polarisationSymbol]

/-- **The symbol is additive** on the functions of class `C²` at `0`. -/
theorem polarisationSymbol_add {F G : (Fin d × (Fin d → ZMod n) → E) → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hG : ContDiffAt ℝ 2 G 0) (ψ : AddChar (Fin d → ZMod n) ℂ) :
    polarisationSymbol (F + G) ψ = polarisationSymbol F ψ + polarisationSymbol G ψ := by
  ext μ ν
  simp only [polarisationSymbol_apply, Matrix.add_apply, polarisationKernel,
    polarisationCoeff_add hF hG, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

/-! #### The gradients -/

section Gradient

variable (M : Type*) [AddCommGroup M] [Module ℝ M]

omit [NeZero n] in
/-- **The gradient** `(dλ)(μ, y) = λ(y + e_μ) - λ(y)` of a function `λ` on the sites of the torus
`(ℤ/n)^d`, a field on the positive bonds (Supplement `S-lem:level-lift`(iii):
`(dλ)(c) = λ(c_+) - λ(c_-)`; the gradients of Core `prop:polarisation`(iii)). -/
def bondGradient : ((Fin d → ZMod n) → M) →ₗ[ℝ] Fin d × (Fin d → ZMod n) → M where
  toFun l b := l (b.2 + Pi.single b.1 1) - l b.2
  map_add' l l' := by ext b; simp only [Pi.add_apply]; abel
  map_smul' c l := by ext b; simp [smul_sub]

variable {M}

omit [NeZero n] in
theorem bondGradient_apply (l : (Fin d → ZMod n) → M) (b : Fin d × (Fin d → ZMod n)) :
    bondGradient M l b = l (b.2 + Pi.single b.1 1) - l b.2 :=
  rfl

omit [NeZero n] in
/-- The gradient of `X` at the site `z` is the sum over the directions `μ` of `X` on the bond
`(μ, z - e_μ)` entering `z` minus `X` on the bond `(μ, z)` leaving it. -/
theorem bondGradient_single (z : Fin d → ZMod n) (X : M) :
    bondGradient M (Pi.single z X) =
      ∑ μ, (Pi.single (μ, z - Pi.single μ 1) X - Pi.single (μ, z) X) := by
  ext ⟨ν, y⟩
  simp only [bondGradient_apply, Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    Pi.single_apply, Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    eq_sub_iff_add_eq]

omit [NeZero n] in
/-- The conjugate of a gradient is the gradient of the conjugate. -/
theorem star_bondGradient [StarAddMonoid M] (l : (Fin d → ZMod n) → M) :
    star (bondGradient M l) = bondGradient M (star l) := by
  ext b
  simp [bondGradient_apply, star_sub]

/-- **The gradient is bounded**: `Σ_b |(dλ)(b)|² ≤ 4d Σ_x |λ(x)|²`, by
`|u - v|² ≤ 2|u|² + 2|v|²` and the invariance of the sums under the translations. -/
theorem sum_norm_sq_bondGradient_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : (Fin d → ZMod n) → F) :
    ∑ b, ‖bondGradient F l b‖ ^ 2 ≤ 4 * d * ∑ x, ‖l x‖ ^ 2 := by
  have h (μ : Fin d) : ∑ x, ‖bondGradient F l (μ, x)‖ ^ 2 ≤ 4 * ∑ x, ‖l x‖ ^ 2 := by
    have hs : ∑ x, ‖l (x + Pi.single μ 1)‖ ^ 2 = ∑ x, ‖l x‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun _ ↦ rfl
    calc
      _ ≤ ∑ x, (2 * ‖l (x + Pi.single μ 1)‖ ^ 2 + 2 * ‖l x‖ ^ 2) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [bondGradient_apply]
        nlinarith [norm_sub_le (l (x + Pi.single μ 1)) (l x), norm_nonneg
          (l (x + Pi.single μ 1) - l x), sq_nonneg (‖l (x + Pi.single μ 1)‖ - ‖l x‖)]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]; ring
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun μ _ ↦ h μ).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Gradient

/-- **The symbol of the gradient** at a character `ψ` of the torus: `v_μ(ψ) = ψ(e_μ) - 1`, so that
the gradient of `λ = ψ` is `v_μ(ψ) ψ` on the bonds `(μ, ·)`.  At the plane wave of a momentum `p`
it is `e^{ip_μ} - 1` (`gradientSymbol_planeWave`). -/
def gradientSymbol (ψ : AddChar (Fin d → ZMod n) ℂ) (μ : Fin d) : ℂ :=
  ψ (Pi.single μ 1) - 1

/-- The plane wave of `q` takes the value `e^{ip_μ}` at `e_μ`. -/
theorem planeWave_single (q : Fin d → ZMod n) (μ : Fin d) :
    planeWave q (Pi.single μ 1) = Complex.exp (Complex.I * momentum q μ) := by
  rw [planeWave_apply, dotProduct_single, mul_one, ← ZMod.coe_valMinAbs (q μ),
    ZMod.stdAddChar_coe, momentum]
  congr 1
  push_cast
  ring

theorem gradientSymbol_planeWave (q : Fin d → ZMod n) (μ : Fin d) :
    gradientSymbol (planeWave q) μ = Complex.exp (Complex.I * momentum q μ) - 1 := by
  rw [gradientSymbol, planeWave_single]

/-- **The polarisation vanishes on the gradients** (Core `prop:polarisation`(iii), as stated
there): `Σ_b Π(b, b') (dλ)(b) = 0` for every real function `λ` on the sites of the torus and every
bond `b'`, with the coefficients `Π(b, b')` of the bonds (`polarisationCoeff`).  It follows from
the vanishing `Π(dλ, B) = 0` of the polarisation itself (`vanishesOnGradients_of_polarisation`;
the Ward identity Core `lem:ward`(ii)), and with the symmetry (ii) it holds in the second argument
(`VanishesOnGradients.sum_smul_polarisationCoeff_right`). -/
def VanishesOnGradients (F : (Fin d × (Fin d → ZMod n) → E) → W) : Prop :=
  ∀ (l : (Fin d → ZMod n) → ℝ) (b' : Fin d × (Fin d → ZMod n)),
    ∑ b, bondGradient ℝ l b • polarisationCoeff F b b' = 0

/-- **A polarisation which vanishes on the gradients in the first argument vanishes on them in the
sense of the coefficients**: `Π(dλ, B) = 0` for all `λ` and `B` gives
`Σ_b Π(b, b') (dλ)(b) = 0` (Core `prop:polarisation`(iii), from the Ward identity). -/
theorem vanishesOnGradients_of_polarisation {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hF : ∀ l B, polarisation F (bondGradient E l) B = 0) : VanishesOnGradients F := by
  intro l b'
  have h (X : E) : ∑ b, bondGradient ℝ l b • Pi.single b X = bondGradient E (fun z ↦ l z • X) := by
    ext b
    simp [bondGradient_apply, sub_smul, Finset.sum_apply, Pi.single_apply]
  have h' (X : E) (Y : Fin d × (Fin d → ZMod n) → E) :
      ∑ b, bondGradient ℝ l b • polarisation F (Pi.single b X) Y = 0 := by
    rw [← hF (fun z ↦ l z • X) Y, ← h]
    simp
  simp only [polarisationCoeff, Finset.smul_sum,
    smul_comm (bondGradient ℝ l _) ((finrank ℝ E : ℝ)⁻¹)]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h', smul_zero, Finset.sum_const_zero]

/-- `vanishesOnGradients_of_polarisation` from the vanishing in the second argument, for `F` of
class `C²` at `0` (the symmetry Core `prop:polarisation`(ii)). -/
theorem vanishesOnGradients_of_polarisation_right {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hF₂ : ContDiffAt ℝ 2 F 0) (hF : ∀ B l, polarisation F B (bondGradient E l) = 0) :
    VanishesOnGradients F :=
  vanishesOnGradients_of_polarisation fun l B ↦ by rw [polarisation_comm hF₂, hF]

/-- **The vanishing on the gradients in the second argument** (Core `prop:polarisation`(ii),(iii)):
`Σ_{b'} Π(b, b') (dλ)(b') = 0`, for `F` of class `C²` at `0`. -/
theorem VanishesOnGradients.sum_smul_polarisationCoeff_right
    {F : (Fin d × (Fin d → ZMod n) → E) → W} (h : VanishesOnGradients F)
    (hF₂ : ContDiffAt ℝ 2 F 0) (l : (Fin d → ZMod n) → ℝ) (b : Fin d × (Fin d → ZMod n)) :
    ∑ b', bondGradient ℝ l b' • polarisationCoeff F b b' = 0 := by
  simpa only [polarisationCoeff_comm hF₂ b] using h l b

/-- **The vanishing on the gradients, read on the coefficients at each site** (Core
`prop:polarisation`(iii), with the sum over the second argument; the source sums over the first,
and the two agree by the symmetry (ii)): if `Π(B, dλ) = 0` for all `B` and `λ`, then
`Σ_ν (Π(b, ⟨z - e_ν, z⟩) - Π(b, ⟨z, z + e_ν⟩)) = 0` for every bond `b` and every site `z`. -/
theorem sum_polarisationCoeff_sub_single {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hF : ∀ B l, polarisation F B (bondGradient E l) = 0) (b : Fin d × (Fin d → ZMod n))
    (z : Fin d → ZMod n) :
    ∑ ν, (polarisationCoeff F b (ν, z - Pi.single ν 1) - polarisationCoeff F b (ν, z)) = 0 := by
  simp only [polarisationCoeff, ← smul_sub, ← Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← map_sub, ← map_sum]
  simp only [← bondGradient_single, hF, Finset.sum_const_zero, smul_zero]

/-- **The vanishing on the gradients, read on the kernel** (Core `prop:polarisation`(iii)): if
`Π(B, dλ) = 0` for all `B` and `λ`, then `Σ_ν (Π_{μν}(z - e_ν) - Π_{μν}(z)) = 0` at every site. -/
theorem sum_polarisationKernel_sub_single {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hF : ∀ B l, polarisation F B (bondGradient E l) = 0) (μ : Fin d) (z : Fin d → ZMod n) :
    ∑ ν, (polarisationKernel F μ ν (z - Pi.single ν 1) - polarisationKernel F μ ν z) = 0 :=
  sum_polarisationCoeff_sub_single hF (μ, 0) z

/-- **The vanishing on the gradients in the first argument, read on the kernel** (Core
`prop:polarisation`(ii),(iii)): if `F` is invariant under the translations near `0` and
`Π(dλ, B) = 0` for all `λ` and `B`, then `Σ_μ (Π_{μν}(x + e_μ) - Π_{μν}(x)) = 0` at every site. -/
theorem sum_polarisationKernel_add_single {F : (Fin d × (Fin d → ZMod n) → E) → W}
    (hT : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F)
    (hF : ∀ l B, polarisation F (bondGradient E l) B = 0) (ν : Fin d) (x : Fin d → ZMod n) :
    ∑ μ, (polarisationKernel F μ ν (x + Pi.single μ 1) - polarisationKernel F μ ν x) = 0 := by
  have h (μ : Fin d) : polarisationKernel F μ ν (x + Pi.single μ 1) =
      polarisationCoeff F (μ, 0 - Pi.single μ 1) (ν, x) := by
    rw [← polarisationCoeff_translate hT μ ν (0 - Pi.single μ 1)]
    congr 2
    abel
  have h₀ (μ : Fin d) : polarisationKernel F μ ν x = polarisationCoeff F (μ, 0) (ν, x) := rfl
  simp only [h, h₀, polarisationCoeff, ← smul_sub, ← Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← sub_apply, ← map_sub, ← sum_apply,
    ← map_sum, ← bondGradient_single, hF, Finset.sum_const_zero, smul_zero]

open Matrix in
/-- **The symbol of a polarisation which vanishes on the gradients annihilates the symbol of the
gradient** (Supplement, proof of `S-prop:gaussian-total`, "The symbols", the first relation
`S-eq:level-symbols`): if `Π(B, dλ) = 0` for all `B` and `λ`, then `Π̂(ψ) v(ψ) = 0` at every
character `ψ`. -/
theorem polarisationSymbol_mulVec_gradientSymbol {F : (Fin d × (Fin d → ZMod n) → E) → ℝ}
    (hF : ∀ B l, polarisation F B (bondGradient E l) = 0) (ψ : AddChar (Fin d → ZMod n) ℂ) :
    polarisationSymbol F ψ *ᵥ gradientSymbol ψ = 0 := by
  ext μ
  have key (ν : Fin d) : ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) * ψ x * gradientSymbol ψ ν =
      ∑ z, (((polarisationKernel F μ ν (z - Pi.single ν 1) - polarisationKernel F μ ν z : ℝ) :
        ℂ) * ψ z) := by
    simp only [gradientSymbol, mul_sub, mul_one, mul_assoc, ← AddChar.map_add_eq_mul,
      Finset.sum_sub_distrib, Complex.ofReal_sub, sub_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (Pi.single ν 1)) _ _ fun x ↦ by simp
  simp only [mulVec, dotProduct, polarisationSymbol_apply, Finset.sum_mul, key, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, sum_polarisationKernel_sub_single hF,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

open Matrix in
/-- **The symbol of the gradient annihilates the symbol of a polarisation on the left** (Supplement,
proof of `S-prop:gaussian-total`, "The symbols", the second relation `S-eq:level-symbols`): if `F`
is invariant under the translations near `0` and `Π(dλ, B) = 0` for all `λ` and `B`, then
`v(ψ)^* Π̂(ψ) = 0` at every character `ψ`. -/
theorem star_gradientSymbol_vecMul_polarisationSymbol {F : (Fin d × (Fin d → ZMod n) → E) → ℝ}
    (hT : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F)
    (hF : ∀ l B, polarisation F (bondGradient E l) B = 0) (ψ : AddChar (Fin d → ZMod n) ℂ) :
    star (gradientSymbol ψ) ᵥ* polarisationSymbol F ψ = 0 := by
  ext ν
  have key (μ : Fin d) : star (gradientSymbol ψ) μ * ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) *
      ψ x = ∑ z, (((polarisationKernel F μ ν (z + Pi.single μ 1) - polarisationKernel F μ ν z :
        ℝ) : ℂ) * ψ z) := by
    simp only [gradientSymbol, Pi.star_apply, star_sub, star_one, RCLike.star_def,
      ← AddChar.map_neg_eq_conj, sub_mul, one_mul, Finset.mul_sum, Complex.ofReal_sub,
      Finset.sum_sub_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (-Pi.single μ 1)) _ _ fun x ↦ ?_
    simp only [Equiv.coe_addRight, neg_add_cancel_right, AddChar.map_add_eq_mul]
    ring
  simp only [vecMul, dotProduct, polarisationSymbol_apply, Pi.zero_apply, key]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, sum_polarisationKernel_add_single hT hF,
    Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

open Matrix in
/-- **The symbol of a polarisation which vanishes on the gradients annihilates the symbol of the
gradient on both sides** (the first two relations `S-eq:level-symbols`), for `F` of class `C²` at
`0`, invariant under the translations near `0`, with `Π(dλ, B) = 0` (Core `prop:polarisation`(ii),
(iii); the second argument by the symmetry `polarisation_comm`). -/
theorem polarisationSymbol_annihilates {F : (Fin d × (Fin d → ZMod n) → E) → ℝ}
    (hF₂ : ContDiffAt ℝ 2 F 0) (hT : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F)
    (hF : ∀ l B, polarisation F (bondGradient E l) B = 0) (ψ : AddChar (Fin d → ZMod n) ℂ) :
    (polarisationSymbol F ψ).Annihilates (gradientSymbol ψ) :=
  ⟨polarisationSymbol_mulVec_gradientSymbol (fun B l ↦ by rw [polarisation_comm hF₂, hF]) ψ,
    star_gradientSymbol_vecMul_polarisationSymbol hT hF ψ⟩

/-! #### Upstream's moment algebra -/

variable (d n) in
/-- **The integer points of `(-n/2, n/2]^d`**, the coordinates `ZMod.valMinAbs` of the sites of the
torus `(ℤ/n)^d`. -/
def fundamentalBox : Finset (Fin d → ℤ) :=
  Finset.univ.map ⟨fun (x : Fin d → ZMod n) i ↦ (x i).valMinAbs,
    fun _ _ h ↦ funext fun i ↦ ZMod.valMinAbs_inj.1 (congrFun h i)⟩

/-- The fundamental box is the set of the `v` with `-n < 2 v_i ≤ n`. -/
theorem mem_fundamentalBox {v : Fin d → ℤ} :
    v ∈ fundamentalBox d n ↔ ∀ i, v i * 2 ∈ Set.Ioc (-(n : ℤ)) n := by
  simp only [fundamentalBox, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ZMod.valMinAbs_mem_Ioc (x i)
  · intro h
    exact ⟨fun i ↦ v i, funext fun i ↦ (ZMod.valMinAbs_spec _ _).2 ⟨rfl, h i⟩⟩

/-- **The kernel on `ℤ^d`**: `Π_{μν}` read at the integer points of `(-n/2, n/2]^d` and extended by
`0`, the kernel of upstream's moment algebra `CoreLean.Polarisation`. -/
def liftKernel (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (μ ν : Fin d) : (Fin d → ℤ) → ℝ :=
  (fundamentalBox d n : Set (Fin d → ℤ)).indicator fun v ↦ polarisationKernel F μ ν fun i ↦ v i

theorem liftKernel_eq_zero_of_notMem (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (μ ν : Fin d)
    {v : Fin d → ℤ} (hv : v ∉ fundamentalBox d n) : liftKernel F μ ν v = 0 :=
  Set.indicator_of_notMem hv _

/-- The sums over the fundamental box against the lifted kernel are the sums over the torus. -/
theorem sum_fundamentalBox_liftKernel_mul (F : (Fin d × (Fin d → ZMod n) → E) → ℝ) (μ ν : Fin d)
    (g : (Fin d → ℤ) → ℝ) :
    ∑ v ∈ fundamentalBox d n, liftKernel F μ ν v * g v =
      ∑ x : Fin d → ZMod n, polarisationKernel F μ ν x * g fun i ↦ (x i).valMinAbs := by
  rw [fundamentalBox, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmem : (fun i ↦ (x i).valMinAbs) ∈ fundamentalBox d n :=
    Finset.mem_map_of_mem _ (Finset.mem_univ x)
  change liftKernel F μ ν (fun i ↦ (x i).valMinAbs) * g (fun i ↦ (x i).valMinAbs) = _
  rw [liftKernel, Set.indicator_of_mem (Finset.mem_coe.2 hmem)]
  simp only [ZMod.coe_valMinAbs]

/-- **The second moments are upstream's `Polarisation.m2`** of the lifted kernel, so that
upstream's moment algebra of `prop:polarisation`(iv) (`Polarisation.polarisation_moments`,
`Polarisation.second_moments_approx`) applies to them. -/
theorem polarisationMoment_eq_m2 (F : (Fin 4 × (Fin 4 → ZMod n) → E) → ℝ) (μ ν κ l : Fin 4) :
    polarisationMoment F μ ν κ l = Polarisation.m2 (fundamentalBox 4 n) (liftKernel F) μ ν κ l := by
  rw [Polarisation.m2, sum_fundamentalBox_liftKernel_mul]
  simp only [polarisationMoment, smul_eq_mul, mul_comm]

/-- The first moments of the kernel are upstream's `Polarisation.m1`. -/
theorem sum_polarisationKernel_mul_eq_m1 (F : (Fin 4 × (Fin 4 → ZMod n) → E) → ℝ)
    (μ ν κ : Fin 4) :
    ∑ x : Fin 4 → ZMod n, polarisationKernel F μ ν x * (x κ).valMinAbs =
      Polarisation.m1 (fundamentalBox 4 n) (liftKernel F) μ ν κ := by
  rw [Polarisation.m1, sum_fundamentalBox_liftKernel_mul]

/-- The zeroth moments of the kernel are upstream's `Polarisation.m0`. -/
theorem sum_polarisationKernel_eq_m0 (F : (Fin 4 × (Fin 4 → ZMod n) → E) → ℝ) (μ ν : Fin 4) :
    ∑ x : Fin 4 → ZMod n, polarisationKernel F μ ν x =
      Polarisation.m0 (fundamentalBox 4 n) (liftKernel F) μ ν := by
  simpa [Polarisation.m0] using (sum_fundamentalBox_liftKernel_mul F μ ν fun _ ↦ 1).symm

/-- **The coefficient is upstream's `m²_{12;12}`** of the lifted kernel. -/
theorem polarisationBeta_eq_m2 (F : (Fin 4 × (Fin 4 → ZMod n) → E) → ℝ) :
    polarisationBeta F = Polarisation.m2 (fundamentalBox 4 n) (liftKernel F) 0 1 0 1 :=
  polarisationMoment_eq_m2 F 0 1 0 1

end Torus

end CoreLean.WilsonLoop
