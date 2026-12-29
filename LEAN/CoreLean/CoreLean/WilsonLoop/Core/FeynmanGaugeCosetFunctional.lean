module

public import CoreLean.WilsonLoop.Core.CosetLogDetSymmetry
public import CoreLean.WilsonLoop.Core.FeynmanGaugePolarisation
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbolSymmetry

/-!
# The Feynman gauge functional on the cosets of a torus

Supplement `S-eq:feynman-functional`: the Feynman gauge functional
`B_F = -½ log det(𝐇 + D Dᵀ) + log det(Dᵀ D)`, whose polarisation is `Ψ_F`
(`feynmanGaugeSymbol`).  On the bare torus `(ℤ/K)^4` it is read, as the bare functional `-F_0`
(`bareCosetFunctional`), coset by coset on the cosets `𝒪 ≠ ℤp` of the momentum `p` of a label
`q`, through the Feynman gauge and ghost operators of the cosets `𝐇 + D Dᵀ + Q₀` and `Dᵀ D + P₀`
(`cosetFeynmanGaugeOperator`, `cosetGhostOperator`), at the fields `P_q b` of the cosets.  These
are the first and the last of the three terms of `-F_0` near `b = 0`
(`bareCosetFunctional_eventuallyEq_feynmanGauge`, `S-eq:one-determinant`), the middle one being the
factor `½ log det(1 + S_D 𝒲)`.

Its symbol at the plane wave of `q` is the sum over the fibres off `ℤψ_q` of the one-loop
integrand of `B_F` (`hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional`), which has the symbol
`feynmanGaugeIntegrandSymbol` on the momenta (`isTorusSymbolOf_feynmanGaugeIntegrandSymbol`); so
on the tori of large side it is the sum `Π^K(p_q)` of `S-lem:infinite-volume`
(`eventually_planeWaveSymbol_feynmanGaugeCosetFunctional_eq_finiteVolumeSum`), whose limit is
`Ψ_F(p)`.

## Main definitions

* `feynmanGaugeCosetFunctional hG q`: `B_F` on the cosets `𝒪 ≠ ℤp` of the label `q`.
* `feynmanGaugeIntegrand hG q χ`: its one-loop integrand at the fibre `χ`.

## Main statements

* `hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional`: the symbol of `B_F` at the plane wave of `q`
  is `K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_{B_F}(χ)`.
* `isTorusSymbolOf_feynmanGaugeIntegrandSymbol`: the integrand has the symbol
  `feynmanGaugeIntegrandSymbol`.
* `eventually_planeWaveSymbol_feynmanGaugeCosetFunctional_eq_finiteVolumeSum`: on the tori of
  large side the symbol of `B_F` at a label `q ≠ 0` is `Π^K(p_q)`.
* `feynmanGaugeCosetFunctional_comp_fieldEquiv`: `B_F` is invariant under the symmetries of the
  lattice, `B_F^{Rq} ∘ h = B_F^q` (`cosetLogDet_eq_of_isometry`, from the covariance of the
  operators of the cosets, `cosetFeynmanGaugeOperator_fieldEquiv` and
  `cosetGhostOperator_fieldEquiv`).

## References

* Supplement `S-eq:feynman-functional`, `S-eq:one-determinant`, `S-prop:bare-polarisation`
  (Steps 1–2), `S-sec:symbols` ("Cosets", "Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Representation CoreLean.MomentumSymbols
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-- **The Feynman gauge functional on the cosets `𝒪 ≠ ℤp` of the label `q`** (Supplement
`S-eq:feynman-functional`, read coset by coset as in `S-prop:bare-polarisation`, Step 1):
`B_F(b) = -½ Σ_𝒪 log det(𝐇 + D Dᵀ + Q₀)(P b)_𝒪 + Σ_𝒪 log det(Dᵀ D + P₀)(P b)_𝒪` at the
configuration `e^{i P b}`, `P` the average over the translations `T_p` which fix the plane wave
of `q` (`planeWaveAverage`): the combination of the coset sums of `log det` (`cosetLogDet`) of the
Feynman gauge and ghost operators of the cosets (`cosetFeynmanGaugeOperator`,
`cosetGhostOperator`). -/
def feynmanGaugeCosetFunctional (q : Site K) (x : Fin 4 × Site K → LieSpace hG) : ℝ :=
  (-1 / 2 : ℝ) * cosetLogDet hG (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (cosetFeynmanGaugeOperator hG (AddMonoidHom.id _) (planeWave q)) q x +
    cosetLogDet hG (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q)) q x

/-- **The one-loop integrand of the Feynman gauge functional** at the fibre `χ` (Supplement
`S-eq:feynman-functional`, `S-prop:bare-polarisation`, Step 2): `-½ 𝓜_{𝐇 + D Dᵀ + Q₀}(χ) +
𝓜_{Dᵀ D + P₀}(χ)`, the combination of the one-loop integrands (`blochFibreIntegrand`) of the
Feynman gauge and ghost families of the bare functional at the plane wave of `q`, with the
inverses of their values at `b = 0` as block inverses: the first and last terms of
`bareFeynmanGaugeIntegrand`. -/
def feynmanGaugeIntegrand (q : Site K) (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand (complexBondTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanGaugeFamily hG q 0)) (bareFeynmanGaugeFamily hG q) q χ +
    blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareGhostFamily hG q 0)) (bareGhostFamily hG q) q χ

/-- **The Feynman gauge functional has its one-loop integrand as sum over the fibres**
(Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"):
`Π̂_{B_F}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_{B_F}(χ)` (`IsCosetOperator.hasPlaneWaveFibreSum_cosetLogDet` for
the Feynman gauge and the ghost families). -/
theorem hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional (q : Site K) :
    HasPlaneWaveFibreSum (feynmanGaugeCosetFunctional hG q) q (feynmanGaugeIntegrand hG q) := by
  set φ := AddMonoidHom.id (Site K)
  have hF := isCosetOperator_cosetFeynmanGaugeOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_cosetLogDet hG (isComplexification_bondTranslationRep φ hG)
  have hΓ := isCosetOperator_cosetGhostOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_cosetLogDet hG (isComplexification_siteTranslationRep φ hG)
  exact (hF.const_mul (-1 / 2)).add hΓ

/-- **The one-loop integrand of the Feynman gauge functional has the symbol
`feynmanGaugeIntegrandSymbol`** (Supplement `S-prop:bare-polarisation`, Step 2, and
`S-sec:symbols`, "Symbols"): the combination of the symbols of the integrands of the Feynman
gauge and the ghost families (`isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFamily`,
`isTorusSymbolOf_blochFibreIntegrand_bareGhostFamily`). -/
theorem isTorusSymbolOf_feynmanGaugeIntegrandSymbol :
    IsTorusSymbolOf {-1, 0, 1} (fun _ q' q ↦ feynmanGaugeIntegrand hG q (planeWave q'))
      (feynmanGaugeIntegrandSymbol hG) :=
  ((isTorusSymbolOf_blochFibreIntegrand_bareFeynmanGaugeFamily hG).const_smul
    (-1 / 2 : ℝ)).add (isTorusSymbolOf_blochFibreIntegrand_bareGhostFamily hG)

/-- **On the tori of large side the symbol of the Feynman gauge functional is the sum `Π^K`**
(Supplement `S-sec:symbols`, "Symbols", `S-lem:infinite-volume`): at every label `q ≠ 0` of the
torus of side `K`, `Π̂_{B_F}(q) = K⁻⁴ Σ_{p' ∉ ℤp} 𝓜_{B_F}(p', p)` with the momentum `p` of `q` and
the integrand `feynmanGaugeIntegrandSymbol` (`finiteVolumeSum`), whose limit is `Ψ_F(p)`
(`feynmanGaugeSymbol`).  This is `hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional` with the
symbol of the integrand (`isTorusSymbolOf_feynmanGaugeIntegrandSymbol`,
`IsTorusSymbolOf.eventually_torusMean_eq`). -/
theorem eventually_planeWaveSymbol_feynmanGaugeCosetFunctional_eq_finiteVolumeSum :
    ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
      planeWaveSymbol (feynmanGaugeCosetFunctional hG q) q =
        finiteVolumeSum (feynmanGaugeIntegrandSymbol hG) K (torusMomentum q) :=
  (isTorusSymbolOf_feynmanGaugeIntegrandSymbol hG).eventually_torusMean_eq.mono fun K hK q hq ↦ by
    rw [(hasPlaneWaveFibreSum_feynmanGaugeCosetFunctional hG q).planeWaveSymbol_eq, ← hK q hq,
      finiteVolumeSum]

/-- **The Feynman gauge functional is invariant under the symmetries of the lattice** (Supplement,
the remark after `S-lem:angular-coefficient`: "`B_F` is invariant under the lattice symmetries";
Core `prop:polarisation`(ii)): for a symmetry `h : x ↦ R x + t` of the torus,
`B_F^{Rq}(h B) = B_F^q(B)` for every field `B`, `B_F^q` the functional on the cosets of the label
`q` (`feynmanGaugeCosetFunctional`) and `h B` the transported field (`LatticeSymm.fieldEquiv`).

The two coset sums of `log det` are invariant (`cosetLogDet_eq_of_isometry`): at a field `b`, the
Feynman gauge and ghost operators of the cosets at `e^{i P_{Rq} h b}` are conjugate to those at
`U = e^{i P_q b}` by the pull-backs of the forms along `h⁻¹` at `U`
(`cosetFeynmanGaugeOperator_fieldEquiv`, `cosetGhostOperator_fieldEquiv`), which carry the
translations of `ker ψ_q` to those of `ker ψ_{Rq}` along `R`
(`isKerIntertwining_formPullbackL2_inv`, `isKerIntertwining_sitePullbackL2_inv`), and
`ψ_{Rq} ∘ R = ψ_q` (`LatticeSymm.compAddMonoidHom_planeWave_linearPart`).  At `U ≠ 1` the isometry
of the `1`-forms has the weight `-Ad(U_b)⁻¹` on the bonds which `h` reverses; it is not
`fieldEquiv`. -/
theorem feynmanGaugeCosetFunctional_comp_fieldEquiv (h : LatticeSymm K) (q : Site K) :
    feynmanGaugeCosetFunctional hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q) ∘
        h.fieldEquiv (LieSpace hG) = feynmanGaugeCosetFunctional hG q := by
  funext b
  have hq := h.compAddMonoidHom_planeWave_linearPart q
  rw [Function.comp_apply, feynmanGaugeCosetFunctional, feynmanGaugeCosetFunctional,
    cosetLogDet_eq_of_isometry hG _ hq _ (isKerIntertwining_formPullbackL2_inv hG h q b)
      (cosetFeynmanGaugeOperator_fieldEquiv hG h q b),
    cosetLogDet_eq_of_isometry hG _ hq _ (isKerIntertwining_sitePullbackL2_inv hG h q)
      (cosetGhostOperator_fieldEquiv hG h q b)]

end CoreLean.WilsonLoop
