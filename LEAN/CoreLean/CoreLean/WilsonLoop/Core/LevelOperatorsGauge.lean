module

public import CoreLean.SFCovariance
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Ad
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.CompressionIsometry

/-!
# The operators of the levels are gauge covariant

Supplement `S-prop:bare-polarisation`, Step 4: "every operator of `F_0` is gauge covariant".  Under
a gauge transformation `u : Site n → G` of a configuration `U` of a torus,
`U^u(x, x + e_μ) = u(x) U(x, x + e_μ) u(x + e_μ)⁻¹` (`Config.gauge`), the covariant derivative,
the Hessian and its gauge invariant part are conjugated by the isometries `Ad_u` of the
`𝔤`-valued forms (`LieSpace.adL2`):

* `D_{U^u} Ad_u = Ad_u D_U` (Core `lem:covariance`(ii), upstream's `D0_gauge`);
* `𝐇(U^u) Ad_u = Ad_u 𝐇(U)` (Core `def:hessian`, upstream's `hessOp_gauge_of_mem_lieCStabilizer`);
* `h(U^u) Ad_u = Ad_u h(U)`, `h = (1 - Π_D) 𝐇 (1 - Π_D)`, since `Ad_u` carries `ran D_U` to
  `ran D_{U^u}`.

These hold at every configuration `U` with values in `GL(N, ℂ)`, not only at the gauge fields, and
`Ad_u` commutes with the translations under which `Ad_u` is invariant.

## Main statements

* `covariantDerivative_gauge`, `levelHessian_gauge`, `gaugeInvariantHessian_gauge`: **the gauge
  covariance of `D_U`, `𝐇` and `h`**.
* `isKerIntertwining_adL2_bond`, `isKerIntertwining_adL2_site`: `Ad_u` commutes with the
  translations `T_p = φ(ker ψ₀)` when `Ad_u` is invariant under them.

## References

* Supplement `S-prop:bare-polarisation` (Step 4), `S-eq:gauge-invariant-hessian`.
* Core `lem:covariance`(ii), `def:hessian`.
-/

@[expose] public section

open LinearMap
open CoreLean.SequenceOperators

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The covariant derivative is gauge covariant** (Core `lem:covariance`(ii), `D0_gauge`):
`D_{U^u} Ad_u = Ad_u D_U` on the `𝔤`-valued `ℓ²` forms, `Ad_u` acting on the bond `(μ, x)` by
`u(x)`. -/
theorem covariantDerivative_gauge (a : ℂ) (U : Config N n) (u : Site n → G.carrier)
    (f : LieSpace.L2 hG (Site n)) :
    covariantDerivative hG a (U.gauge fun x ↦ (u x : GLN)) (adL2 hG u f) =
      adL2 hG (fun b ↦ u b.2) (covariantDerivative hG a U f) := by
  refine compressForm01L2_adL2 (fun l ↦ ?_) f
  exact D0_gauge a U _ l

/-- **The Hessian is gauge covariant** (Core `def:hessian`, `hessOp_gauge_of_mem_lieCStabilizer`):
`𝐇(U^u) Ad_u = Ad_u 𝐇(U)` on the `𝔤`-valued `ℓ²` `1`-forms, for every configuration `U`, since
`A(U^u) = A(U)` and `U^u(∂p) = u(x) U(∂p) u(x)⁻¹` (Core `lem:action`(ii)). -/
theorem levelHessian_gauge [NeZero N] (U : Config N n) (u : Site n → G.carrier)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    levelHessian hG (U.gauge fun x ↦ (u x : GLN)) (adL2 hG (fun b ↦ u b.2) f) =
      adL2 hG (fun b ↦ u b.2) (levelHessian hG U f) := by
  refine compressForm1L2_adL2 (fun A ↦ ?_) f
  exact SFCov.hessOp_gauge_of_mem_lieCStabilizer 1 hG one_ne_zero A U _
    fun x ↦ carrier_le_lieCStabilizer (u x).2

/-- **The gauge invariant part of the Hessian is gauge covariant** (Supplement
`S-eq:gauge-invariant-hessian`): `h(U^u) Ad_u = Ad_u h(U)`, since `𝐇` is covariant and `Ad_u`
carries `ran D_U` onto `ran D_{U^u}` (`covariantDerivative_gauge`), hence `(ran D_U)ᗮ` onto
`(ran D_{U^u})ᗮ`. -/
theorem gaugeInvariantHessian_gauge [NeZero N] (U : Config N n) (u : Site n → G.carrier)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    gaugeInvariantHessian hG (U.gauge fun x ↦ (u x : GLN)) (adL2 hG (fun b ↦ u b.2) f) =
      adL2 hG (fun b ↦ u b.2) (gaugeInvariantHessian hG U f) :=
  projCompress_orthogonal_range_map_apply _ (fun f ↦ (levelHessian_gauge hG U u f).symm)
    (adL2 hG u).toLinearEquiv (LinearMap.ext (covariantDerivative_gauge hG 1 U u)) f

variable {hG}

/-- **`Ad_u` commutes with the translations `T_p` of the bonds** when `Ad_u` is invariant under
them: when `u` is, or more generally when the translations change `u` by central elements.  The
translations are those of a group `H` acting through `φ : H → Site n`, `T_p = φ(ker ψ₀)`. -/
theorem isKerIntertwining_adL2_bond {H : Type*} [AddCommGroup H] {φ : H →+ Site n}
    {ψ₀ : AddChar H ℂ} {u : Site n → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, adHom hG (u (x + φ t)) = adHom hG (u x)) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      ((adL2 hG fun b : Fin 4 × Site n ↦ u b.2).toLinearEquiv :
        LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n)) :=
  letI := bondAddAction φ
  isIntertwiningMap_adL2 _ fun k b ↦ by
    change adHom hG (u (φ (Multiplicative.toAdd k : ψ₀.ker) + b.2)) = adHom hG (u b.2)
    rw [add_comm]
    exact hu _ (Multiplicative.toAdd k).2 _

/-- **`Ad_u` commutes with the translations `T_p` of the sites** when `Ad_u` is invariant under
them, the translations acting through `φ : H → Site n`. -/
theorem isKerIntertwining_adL2_site {H : Type*} [AddCommGroup H] {φ : H →+ Site n}
    {ψ₀ : AddChar H ℂ} {u : Site n → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, adHom hG (u (x + φ t)) = adHom hG (u x)) :
    (siteTranslationRep φ hG).IsKerIntertwining (siteTranslationRep φ hG) ψ₀
      ((adL2 hG u).toLinearEquiv : LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Site n)) :=
  letI := siteAddAction φ
  isIntertwiningMap_adL2 _ fun k x ↦ by
    change adHom hG (u (φ (Multiplicative.toAdd k : ψ₀.ker) + x)) = adHom hG (u x)
    rw [add_comm]
    exact hu _ (Multiplicative.toAdd k).2 _

end CoreLean.WilsonLoop
