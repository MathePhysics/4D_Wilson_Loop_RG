module

public import CoreLean.WilsonLoop.Core.ConstantFieldsOne
public import CoreLean.WilsonLoop.Core.GaugeParameterBridge
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.RegularGaugeParameter
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.RegularisedPseudoInverse

/-!
# The regular gauge parameter on the `𝔤`-valued forms

The regular gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` of a step (`gaugeParameterReg`) is, on the
`𝔤`-valued forms at a configuration in `G`, `a₀` times the real operator `(DᵀD + a₀² Σ)⁻¹ Dᵀ` of the
covariant derivative at the spacing `1`.  This is a regularised pseudo-inverse of `D`
(`ContinuousLinearMap.regPinv`), with the regulariser `Σ = c cᵀ` for the embedding `c` of the
constants.

## Main definitions

* `GaugeGroup.LieSpace.sumConstL2`: `Σ` on the `𝔤`-valued functions.
* `WilsonLoop.regularLaplacian hG a U`: `DᵀD + a² Σ`;
  `WilsonLoop.regularGaugeParameter hG a U`: `(DᵀD + a² Σ)⁻¹ Dᵀ`.

## Main statements

* `PairConcrete.Data.gaugeParameterReg_valForm1L2`: `φ̃ = a₀ (DᵀD + a₀² Σ)⁻¹ Dᵀ`.
* `WilsonLoop.toContinuousLinearMap_regularGaugeParameter`: `(DᵀD + a² Σ)⁻¹ Dᵀ` is the regularised
  pseudo-inverse of `D` with the regulariser `a² Σ`.
* `WilsonLoop.regularGaugeParameter_one`: at `U = 1` it is the gauge parameter `D⁺`.
* `WilsonLoop.covariantDerivative_one_sumConstL2`, `WilsonLoop.isUnit_regularLaplacian_one`: at
  `U = 1` the regulariser vanishes under `D`, and `DᵀD + a² Σ` is invertible.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(c).
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

variable (ι : Type*) [Fintype ι]

/-- **The constant function with the sum of a function**, `(Σ f)(i) = Σ_k f(k)`, on the `𝔤`-valued
`ℓ²` functions: `c cᵀ` for the embedding `c` of the constants.  On the complex `0`-forms it is
`SequenceOperators.sumConst` (`valL2_sumConstL2`). -/
def sumConstL2 : Module.End ℝ (L2 hG ι) := constL2 hG ι ∘ₗ (constL2 hG ι).adjoint

variable {hG ι}

/-- The transpose of the embedding of the constants is the sum. -/
theorem adjoint_constL2_apply (f : L2 hG ι) : (constL2 hG ι).adjoint f = ∑ i, f.ofLp i := by
  refine ext_inner_right ℝ fun X ↦ ?_
  rw [LinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  rfl

@[simp]
theorem ofLp_sumConstL2_apply (f : L2 hG ι) (i : ι) :
    (sumConstL2 hG ι f).ofLp i = ∑ k, f.ofLp k := by
  rw [sumConstL2, LinearMap.comp_apply, ofLp_constL2_apply, adjoint_constL2_apply]

theorem adjoint_sumConstL2 : (sumConstL2 hG ι).adjoint = sumConstL2 hG ι := by
  rw [sumConstL2, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

/-- `Σ` on the `𝔤`-valued `0`-forms is the complex `Σ`. -/
theorem valL2_sumConstL2 [NeZero n] (f : L2 hG (Site n)) :
    valL2 hG (Site n) (sumConstL2 hG (Site n) f) =
      SequenceOperators.sumConst (valL2 hG (Site n) f) := by
  funext i
  rw [SequenceOperators.sumConst_apply, valL2_apply, ofLp_sumConstL2_apply]
  exact map_sum val _ _

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup SequenceOperators

variable [NeZero n]

/-- The covariant Laplacian with the regulariser, `DᵀD + a² Σ`, on the `𝔤`-valued `0`-forms, `D` the
covariant derivative at the spacing `1`. -/
def regularLaplacian (a : ℝ) (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Site n)) :=
  (covariantDerivative hG 1 U).adjoint ∘ₗ covariantDerivative hG 1 U +
    a ^ 2 • LieSpace.sumConstL2 hG (Site n)

/-- **The regular gauge parameter** `(DᵀD + a² Σ)⁻¹ Dᵀ` on the `𝔤`-valued forms, `D` the covariant
derivative at the spacing `1` (Supplement `S-sec:symbols`, "Cosets").  On the complex forms it is
`PairConcrete.Data.gaugeParameterReg`, up to the factor `a₀`
(`PairConcrete.Data.gaugeParameterReg_valForm1L2`). -/
def regularGaugeParameter (a : ℝ) (U : Config N n) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n) :=
  Ring.inverse (regularLaplacian hG a U) ∘ₗ (covariantDerivative hG 1 U).adjoint

/-- **The regular gauge parameter is the regularised pseudo-inverse of the covariant derivative**
(`ContinuousLinearMap.regPinv`), with the regulariser `a² Σ`. -/
theorem toContinuousLinearMap_regularGaugeParameter (a : ℝ) (U : Config N n) :
    LinearMap.toContinuousLinearMap (regularGaugeParameter hG a U) =
      ContinuousLinearMap.regPinv
        (LinearMap.toContinuousLinearMap (a ^ 2 • LieSpace.sumConstL2 hG (Site n)))
        (LinearMap.toContinuousLinearMap (covariantDerivative hG 1 U)) :=
  ContinuousLinearMap.toContinuousLinearMap_ringInverse_comp_adjoint _ _

omit [NeZero n] in
/-- The translations fix the constants. -/
theorem siteTranslationRep_constL2 {H : Type*} [AddCommGroup H] (φ : H →+ Site n)
    (g : Multiplicative H) (X : LieSpace hG) :
    siteTranslationRep φ hG g (LieSpace.constL2 hG (Site n) X) = LieSpace.constL2 hG (Site n) X :=
  rfl

/-- `Σ` commutes with the translations. -/
theorem isIntertwiningMap_sumConstL2 {H : Type*} [AddCommGroup H] (φ : H →+ Site n) :
    (siteTranslationRep φ hG).IsIntertwiningMap (siteTranslationRep φ hG)
      (LieSpace.sumConstL2 hG (Site n)) := by
  refine ⟨fun g f ↦ ?_⟩
  have h : LieSpace.sumConstL2 hG (Site n) (siteTranslationRep φ hG g f) =
      LieSpace.sumConstL2 hG (Site n) f := WithLp.ofLp_injective 2 <| funext fun x ↦ by
    rw [LieSpace.ofLp_sumConstL2_apply, LieSpace.ofLp_sumConstL2_apply]
    exact Equiv.sum_comp (Equiv.addLeft (φ g.toAdd)) f.ofLp
  rw [h]
  exact (siteTranslationRep_constL2 hG φ g _).symm

/-- A `0`-form killed by `D(1)` is constant (`ker_covariantDerivative_one`). -/
theorem exists_eq_constL2_of_covariantDerivative_one_eq_zero {f : LieSpace.L2 hG (Site n)}
    (hf : covariantDerivative hG 1 (1 : Config N n) f = 0) :
    ∃ X, f = LieSpace.constL2 hG (Site n) X := by
  have h : f ∈ LinearMap.ker (covariantDerivative hG ((1 : ℝ) : ℂ) (1 : Config N n)) := by
    rwa [Complex.ofReal_one]
  rw [ker_covariantDerivative_one hG one_ne_zero] at h
  exact h.imp fun _ h ↦ h.symm

/-- `D(1) Σ = 0`. -/
theorem covariantDerivative_one_sumConstL2 (a : ℂ) (f : LieSpace.L2 hG (Site n)) :
    covariantDerivative hG a (1 : Config N n) (LieSpace.sumConstL2 hG (Site n) f) = 0 :=
  covariantDerivative_one_constL2 hG a _

/-- **`D(1)ᵀD(1) + a² Σ` is invertible**: `D f = 0` makes `f` a constant `X`, and the sum of the
constant `X` is a nonzero multiple of `X`.  The complex counterpart is
`PairConcrete.Data.isUnit_ckern_lap_add_sumConst_one`. -/
theorem isUnit_regularLaplacian_one {a : ℝ} (ha : a ≠ 0) :
    IsUnit (regularLaplacian hG a (1 : Config N n)) := by
  refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun f hf ↦ ?_)
  set D := covariantDerivative hG 1 (1 : Config N n)
  set c := LieSpace.constL2 hG (Site n)
  have h : ‖D f‖ ^ 2 + a ^ 2 * ‖c.adjoint f‖ ^ 2 = 0 := by
    have h := congrArg (inner ℝ f) hf
    rwa [inner_zero_right, regularLaplacian, LinearMap.add_apply, inner_add_right,
      LinearMap.comp_apply, LinearMap.adjoint_inner_right D, LinearMap.smul_apply, inner_smul_right,
      LieSpace.sumConstL2, LinearMap.comp_apply, ← LinearMap.adjoint_inner_left c,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h
  obtain ⟨X, rfl⟩ := exists_eq_constL2_of_covariantDerivative_one_eq_zero hG
    (norm_eq_zero.1 (sq_eq_zero_iff.1 h₁))
  have h₃ : c.adjoint (c X) = 0 := by simpa [ha] using h₂
  rw [LieSpace.adjoint_constL2_apply] at h₃
  simp only [c, LieSpace.ofLp_constL2_apply, Finset.sum_const, Finset.card_univ] at h₃
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h₃
  rw [(smul_eq_zero.1 h₃).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero), map_zero]

/-- **At `U = 1` the regular gauge parameter is the gauge parameter** `D(1)⁺` (Supplement
`S-sec:symbols`, "Cosets"): the regulariser vanishes on the range of `D(1)⁺`.  On the complex forms
this is `PairConcrete.Data.gaugeParameterReg_eq_gaugeParameter_of_U_eq_one`. -/
theorem regularGaugeParameter_one {a : ℝ} (ha : a ≠ 0) :
    regularGaugeParameter hG a (1 : Config N n) = gaugeParameter hG 1 := by
  refine LinearMap.toContinuousLinearMap.injective ?_
  rw [toContinuousLinearMap_regularGaugeParameter, ContinuousLinearMap.regPinv_eq_pinv]
  · rfl
  · rw [← LinearMap.adjoint_toContinuousLinearMap, map_smulₛₗ, LieSpace.adjoint_sumConstL2,
      conj_trivial]
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, map_smul,
      covariantDerivative_one_sumConstL2, smul_zero, zero_apply]
  · rw [← LinearMap.adjoint_toContinuousLinearMap]
    exact (isUnit_regularLaplacian_one hG ha).map
      (Module.End.toContinuousLinearMap (LieSpace.L2 hG (Site n)))

end WilsonLoop

namespace PairConcrete.Data

open Lattices SequenceAverages GaugeGroup SequenceOperators CompressedInverse WilsonLoop

variable {S : SeqDom} {d : Data S N}

local notation "n₀" => SequenceAverages.N0 S

/-- **The regular gauge parameter of a step is `a₀ (DᵀD + a₀² Σ)⁻¹ Dᵀ` on the `𝔤`-valued forms**
(Supplement `S-sec:symbols`, "Cosets"), on a pair whose `Ω_D` is the whole lattice and whose
configuration has values in `G`. -/
theorem gaugeParameterReg_valForm1L2 (hΩ : d.ΩD = Set.univ) (hU : LatticeKappa.IsGField G d.U)
    (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    d.gaugeParameterReg hG (LieSpace.valForm1L2 hG _ A) =
      aC S • LieSpace.valL2 hG _ (regularGaugeParameter hG (a0 S) d.U A) := by
  set D := covariantDerivative hG 1 d.U
  set T : Module.End ℂ (Form0 N n₀) := Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst
  have hD : D0L (aC S) d.U = (aC S)⁻¹ • D0L 1 d.U := by
    simpa using D0L_mul_spacing (aC S) 1 d.U
  have hDs : Ds1L (aC S) d.U = (aC S)⁻¹ • Ds1L 1 d.U := by
    simpa using Ds1L_mul_spacing (aC S) 1 d.U
  have hgD (l) : LieSpace.valForm1L2 hG _ (D l) = D0L 1 d.U (LieSpace.valL2 hG _ l) := by
    simpa using valForm1L2_covariantDerivative hG hU 1 l
  have hgDs (f) : LieSpace.valL2 hG _ (adjoint D f) =
      Ds1L 1 d.U (LieSpace.valForm1L2 hG _ f) := by
    rw [adjoint_covariantDerivative]
    simpa using valL2_covariantDivergence hG hU 1 f
  set K := regularLaplacian hG (a0 S) d.U with hK
  have ha : (a0 S : ℝ) ≠ 0 := (a0_pos S).ne'
  have hT (l) : T (LieSpace.valL2 hG _ l) = LieSpace.valL2 hG _ (((a0 S ^ 2)⁻¹ • K) l) := by
    rw [LinearMap.add_apply, LinearMap.comp_apply, hD, hDs, LinearMap.smul_apply,
      LinearMap.smul_apply, ← hgD, map_smul, ← hgDs, smul_smul, ← mul_inv, ← sq,
      ← LieSpace.valL2_sumConstL2, hK, regularLaplacian, LinearMap.smul_apply,
      LinearMap.add_apply, smul_add, LinearMap.smul_apply, inv_smul_smul₀ (pow_ne_zero 2 ha),
      map_add, map_smul, ← Complex.coe_smul, aC]
    push_cast
    rfl
  have hTL : PreservesLie G T := (LieSpace.preservesLie_iff_valL2 hG).2 fun f k ↦ by
    rw [hT]
    exact LieSpace.valL2_apply_mem _ k
  have hTc : LieSpace.compressL2 hG (T.restrictScalars ℝ) = (a0 S ^ 2)⁻¹ • K :=
    LinearMap.ext fun l ↦ by
      rw [LieSpace.compressL2_apply, LinearMap.restrictScalars_apply, hT, LieSpace.projL2_valL2]
  have hDsA : Ds1L (aC S) d.U (LieSpace.valForm1L2 hG _ A) =
      (aC S)⁻¹ • LieSpace.valL2 hG _ (adjoint D A) := by
    rw [hDs, LinearMap.smul_apply, hgDs]
  rw [gaugeParameterReg, LinearMap.comp_apply, hDsA, map_smul, hΩ, piF0_univ_eq_piFun,
    LieSpace.cinv_piFun_valL2 hTL, hTc, Ring.inverse_smul (inv_ne_zero (pow_ne_zero 2 ha)), inv_inv,
    LinearMap.smul_apply, map_smul, ← Complex.coe_smul, smul_smul, aC,
    regularGaugeParameter, LinearMap.comp_apply]
  congr 1
  have ha : (a0 S : ℂ) ≠ 0 := aC_ne S
  push_cast
  field_simp

end PairConcrete.Data

end CoreLean
