module

public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast

@[expose] public section

/-!
# The operators of the `𝔤`-valued forms along an equality of sizes

The lattices `Site n` of upstream's concrete layer have sizes computed from the data, and the same
lattice often appears with two sizes that are equal only propositionally: the fine lattice of a
torus of the chain is `Site S.size`, `Site (nn … 0)` in upstream's tower and
`Site (N0 (oldSeq …))` in the data of a step.  This file transports the `𝔤`-valued `ℓ²` forms
along such equalities, by linear isometries, and shows that the operators of the `𝔤`-valued forms
at a transported configuration are the transported operators: the covariant derivative `D`, the
Hessian `𝐇`, the gauge parameter `φ = D⁺`, the gauge invariant Hessian `h` and the Hessian
difference `K(U, j)` (Supplement `S-sec:symbols`, `S-eq:gauge-invariant-hessian`,
`S-eq:hessian-difference`).  It is the counterpart for the `𝔤`-valued forms
of `Core/SequenceOperatorsCast.lean`.

## Main definitions

* `GaugeGroup.LieSpace.castL2 hG h`, `GaugeGroup.LieSpace.castForm1L2 hG h`: the transports of the
  `𝔤`-valued `ℓ²` `0`-forms and `1`-forms along `h : n = n'`, linear isometries.

## Main statements

* `GaugeGroup.LieSpace.valL2_castL2`, `valForm1L2_castForm1L2`: the transports read on upstream's
  forms are `Form0.castₗ`, `Form1.castₗ`.
* `WilsonLoop.covariantDerivative_cast`, `levelHessian_cast`, `gaugeParameter_cast`,
  `gaugeInvariantHessian_cast`, `hessianDifference_cast`: the operators at `U.cast h` are those
  at `U`, conjugated by the transports.

## Implementation notes

Every statement is proved by `subst`: the operators are defined uniformly in the size.

## References

* Supplement `S-sec:symbols` ("The operators"), `S-eq:gauge-invariant-hessian`,
  `S-eq:hessian-difference`.
* Core `def:differences`, `def:hessian`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n n' : ℕ}

namespace GaugeGroup.LieSpace

variable [NeZero n] [NeZero n']

/-- **The transport of the `𝔤`-valued `ℓ²` `0`-forms along an equality of sizes**, the linear
isometry `f ↦ f ∘ cast⁻¹`. -/
def castL2 (h : n = n') : L2 hG (Site n) ≃ₗᵢ[ℝ] L2 hG (Site n') :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) (Site.castEquiv h)

/-- **The transport of the `𝔤`-valued `ℓ²` `1`-forms along an equality of sizes**, the linear
isometry `f ↦ f ∘ cast⁻¹` on the bonds. -/
def castForm1L2 (h : n = n') : L2 hG (Fin 4 × Site n) ≃ₗᵢ[ℝ] L2 hG (Fin 4 × Site n') :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace hG) (Site.bondCastEquiv h)

/-- The transport of the `0`-forms evaluates `f` at the cast-back site. -/
@[simp]
theorem castL2_apply (h : n = n') (f : L2 hG (Site n)) (x : Site n') :
    castL2 hG h f x = f ((Site.castEquiv h).symm x) :=
  rfl

/-- The transport of the `1`-forms evaluates `f` at the cast-back bond. -/
@[simp]
theorem castForm1L2_apply (h : n = n') (f : L2 hG (Fin 4 × Site n)) (b : Fin 4 × Site n') :
    castForm1L2 hG h f b = f ((Site.bondCastEquiv h).symm b) :=
  rfl

/-- The transport of the `0`-forms along `rfl` is the identity. -/
@[simp]
theorem castL2_rfl : castL2 hG (rfl : n = n) = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The transport of the `1`-forms along `rfl` is the identity. -/
@[simp]
theorem castForm1L2_rfl : castForm1L2 hG (rfl : n = n) = LinearIsometryEquiv.refl ℝ _ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The inverse of the transport of the `0`-forms is the transport back. -/
@[simp]
theorem castL2_symm (h : n = n') : (castL2 hG h).symm = castL2 hG h.symm := by
  subst h
  rfl

/-- The inverse of the transport of the `1`-forms is the transport back. -/
@[simp]
theorem castForm1L2_symm (h : n = n') : (castForm1L2 hG h).symm = castForm1L2 hG h.symm := by
  subst h
  rfl

/-- The transports of the `0`-forms compose. -/
@[simp]
theorem castL2_trans {n'' : ℕ} [NeZero n''] (h : n = n') (h' : n' = n'') :
    (castL2 hG h).trans (castL2 hG h') = castL2 hG (h.trans h') := by
  subst h h'
  rfl

/-- The transports of the `1`-forms compose. -/
@[simp]
theorem castForm1L2_trans {n'' : ℕ} [NeZero n''] (h : n = n') (h' : n' = n'') :
    (castForm1L2 hG h).trans (castForm1L2 hG h') = castForm1L2 hG (h.trans h') := by
  subst h h'
  rfl

/-- The transport of the `𝔤`-valued `0`-forms read on upstream's `0`-forms is `Form0.castₗ`. -/
theorem valL2_castL2 (h : n = n') (f : L2 hG (Site n)) :
    valL2 hG (Site n') (castL2 hG h f) = Form0.castₗ h (valL2 hG (Site n) f) := by
  subst h
  rfl

/-- The transport of the `𝔤`-valued `1`-forms read on upstream's `1`-forms is `Form1.castₗ`. -/
theorem valForm1L2_castForm1L2 (h : n = n') (f : L2 hG (Fin 4 × Site n)) :
    valForm1L2 hG n' (castForm1L2 hG h f) = Form1.castₗ h (valForm1L2 hG n f) := by
  subst h
  rfl

end GaugeGroup.LieSpace

namespace WilsonLoop

open GaugeGroup LieSpace

variable [NeZero n] [NeZero n'] (h : n = n')

/-- **The covariant derivative at a transported configuration is the transported one** (Core
`def:differences`): `D_{U.cast h} = T₁ D_U T₀⁻¹`, with `T₀`, `T₁` the transports of the
`𝔤`-valued `0`-forms and `1`-forms. -/
theorem covariantDerivative_cast (a : ℂ) (U : Config N n) :
    covariantDerivative hG a (U.cast h) =
      (castL2 hG h).toLinearEquiv.arrowCongr (castForm1L2 hG h).toLinearEquiv
        (covariantDerivative hG a U) := by
  subst h
  rfl

/-- **The Hessian at a transported configuration is the transported one** (Core `def:hessian`):
`𝐇(U.cast h) = T₁ 𝐇(U) T₁⁻¹`. -/
theorem levelHessian_cast [NeZero N] (U : Config N n) :
    levelHessian hG (U.cast h) = (castForm1L2 hG h).toLinearEquiv.conj (levelHessian hG U) := by
  subst h
  rfl

/-- **The gauge parameter at a transported configuration is the transported one** (Supplement
`S-sec:symbols`): `φ(U.cast h) = T₀ φ(U) T₁⁻¹`, `φ = D⁺`. -/
theorem gaugeParameter_cast (U : Config N n) :
    gaugeParameter hG (U.cast h) =
      (castForm1L2 hG h).toLinearEquiv.arrowCongr (castL2 hG h).toLinearEquiv
        (gaugeParameter hG U) := by
  subst h
  rfl

/-- **The gauge invariant Hessian at a transported configuration is the transported one**
(Supplement `S-eq:gauge-invariant-hessian`): `h(U.cast h) = T₁ h(U) T₁⁻¹`. -/
theorem gaugeInvariantHessian_cast [NeZero N] (U : Config N n) :
    gaugeInvariantHessian hG (U.cast h) =
      (castForm1L2 hG h).toLinearEquiv.conj (gaugeInvariantHessian hG U) := by
  subst h
  rfl

/-- **The Hessian difference at a transported configuration is the transported one** (Supplement
`S-eq:hessian-difference`): `K(U.cast h, j) = T₁ K(U, T₁⁻¹ j) T₁⁻¹`. -/
theorem hessianDifference_cast (U : Config N n) (j : LieSpace.L2 hG (Fin 4 × Site n')) :
    hessianDifference hG (U.cast h) j = (castForm1L2 hG h).toLinearEquiv.conj
      (hessianDifference hG U ((castForm1L2 hG h).symm j)) := by
  subst h
  rw [castForm1L2_rfl, Config.cast_rfl]
  rfl

end WilsonLoop

end CoreLean
