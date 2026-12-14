import CoreLean.WilsonLoop.Core.BareCosetFunctional
import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
import CoreLean.WilsonLoop.Core.CosetFeynmanGauge
import CoreLean.WilsonLoop.Core.FieldComplexification
import CoreLean.WilsonLoop.Core.InfiniteVolumeAtMomentum

/-!
# The one-loop integrand of the bare functional

Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols` ("Symbols"): on the bare torus
`(ℤ/K)^4`, at the label `q` of a momentum `p`, the bare functional `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{ib})`
(`bareCosetFunctional`) is, near `b = 0`, the combination

`-½ Σ_{𝒪 ≠ ℤp} log det Δ̃(b)_𝒪 + Σ_{𝒪 ≠ ℤp} log det Γ̃(b)_𝒪`

of coset sums of `log det` of the blocks of the Feynman and ghost operators of the cosets
(`cosetFeynmanOperator`, `cosetGhostOperator`) at `e^{ib}`, `b` averaged over the translations
`T_p` (`bareCosetFunctional_eventuallyEq`).

The operators of the cosets give families of operators of `b` on the bare torus, `b ↦ A(e^{ib})`
(`bareFamily`), analytic at `b = 0` when `A` is analytic along the analytic families of
configurations through `1`.  For such an `A`, invertible at `U = 1` and commuting with `T_p` at the
configurations fixed by `T_p`, the coset sum of `log det` of the family on the fields of the
cosets has its one-loop integrand as sum over the fibres (`hasPlaneWaveFibreSum_bareFamily`, from
`hasPlaneWaveFibreSum_sum_log_det`).  So the bare functional has the sum over the fibres
`χ ∉ ℤψ_q` of the combination `bareFibreIntegrand` of the integrands of the Feynman and ghost
families (`hasPlaneWaveFibreSum_bareCosetFunctional`).

The remaining claim of Steps 1–3, that these sums are the means over the momenta of the tori of
one function of the momenta with singularities of degree at most `3`, is
`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand` (**sorried**).

## Main definitions

* `bareFamily hG A b`: the family `b ↦ A(e^{ib})` of an operator `A` of the configurations.
* `bareFeynmanFamily hG q`, `bareGhostFamily hG q`: the families of the Feynman and ghost
  operators of the cosets of `q`.
* `bareFibreIntegrand hG q χ`: the one-loop integrand of the bare functional at the fibre `χ`, with
  the loop on the `1`-forms.

## Main statements

* `analyticAt_bareFamily`, `isUnit_bareFamily_zero`, `isKerIntertwining_bareFamily`,
  `eventually_isUnit_bareCosetConfig`: the analyticity, invertibility and covariance of a family.
* `hasPlaneWaveFibreSum_bareFamily`: the coset sum of `log det` of a family has its one-loop
  integrand as sum over the fibres.
* `bareCosetFunctional_eventuallyEq`: the closed form of the bare functional near `b = 0`.
* `hasPlaneWaveFibreSum_bareCosetFunctional`, `planeWaveSymbol_bareCosetFunctional_eq_sum`: its
  symbol is `K⁻⁴` times the sum of `bareFibreIntegrand` over the fibres off `ℤψ_q`.
* `planeWaveSymbol_bareCosetFunctional_eq_torusMean`: the same as a mean over the momenta, for any
  function on the momenta which restricts to `bareFibreIntegrand`.
* `exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`: **sorried**, on the tori
  of large side these sums are the means of one integrand with singularities of degree at most `3`.

## Implementation notes

* `bareFibreIntegrand` is the one-loop integrand of the `1`-form loop of `S-eq:two-brackets`, read
  off the Bloch forms of `Δ̃` and `Γ̃`, not symmetrised.  It is not the integrand of the source:
  the vertex of `Δ̃` contains `Π̃₁[B̄]ᵀ 𝐇 Π̃₁[B]` and `Π̃₁[B]ᵀ 𝐇 Π̃₁[B̄]`, with internal lines at
  `p' + p` and at `p' - p`.  By a hand computation, not checked in Lean, per fibre it then has
  singularities of degree `4` at `p' = 0` and `p' = -p`, `±c |p'|⁻⁴` and `∓c |p' + p|⁻⁴` with
  `c` a multiple of `tr(D₁[B]ᵀ 𝐇(-p) D₁[B̄])`, nonzero for a non-abelian `𝔤`, which cancel only in
  the sum over the fibres (`p' ↦ p' + p`).  The source's integrand (Step 1 of
  `S-prop:bare-polarisation`, the loop on the `0`-forms after the rewriting
  `B_F + ½ log det(1 + S_D 𝒲)`) has the same sum over the fibres and singularities of degree at
  most `3`; so the sorried statement is about the sums, not about the integrand fibre by fibre.

## References

* Supplement `S-prop:bare-polarisation` (Steps 1–3), `S-sec:symbols` ("Cosets", "Symbols"),
  `S-eq:two-brackets`, `S-lem:infinite-volume`.
-/

open Filter Finset Function Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The families of the bare torus -/

section Family

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The family of an operator of the configurations on the bare torus**: `b ↦ A(e^{ib})`, the
operator `A` at the configuration `e^{ib}` of the bare torus (`expField`), as a continuous linear
map.  The operators of the cosets of a plane wave (`cosetFeynmanOperator`, `cosetGhostOperator`,
`cosetFeynmanGaugeOperator`, `cosetFeynmanGaugeFactor`) give the families of the bare functional;
on the fields `P_q b` of the cosets this is `A` at `bareCosetConfig hG q b`. -/
def bareFamily (A : Config N K → Module.End ℝ V) (b : Fin 4 × Site K → LieSpace hG) :
    V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (A (expField hG 1 b).toConfig)

omit [NeZero N] [NeZero K] in
/-- The family of `A` at `b = 0` is `A(1)`. -/
theorem bareFamily_zero (A : Config N K → Module.End ℝ V) :
    bareFamily hG A 0 = LinearMap.toContinuousLinearMap (A 1) := by
  rw [bareFamily, expField_zero, GField.toConfig_one]

omit [NeZero N] in
/-- The family of an operator analytic along the analytic families of configurations through `1`
is analytic at `b = 0`. -/
theorem analyticAt_bareFamily {A : Config N K → Module.End ℝ V}
    (hA : ∀ U : (Fin 4 × Site K → LieSpace hG) → Config N K,
      (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) 0) → U 0 = 1 →
        ∀ f, AnalyticAt ℝ (fun p ↦ A (U p) f) 0) :
    AnalyticAt ℝ (bareFamily hG A) 0 :=
  analyticAt_toContinuousLinearMap_iff.2 <| hA _ (analyticAt_expField_apply hG 1 · · 0) (by simp)

omit [NeZero N] [NeZero K] in
/-- The family of an operator invertible at `U = 1` is invertible at `b = 0`. -/
theorem isUnit_bareFamily_zero {A : Config N K → Module.End ℝ V} (h1 : IsUnit (A 1)) :
    IsUnit (bareFamily hG A 0) := by
  rw [bareFamily_zero]
  exact h1.map (Module.End.toContinuousLinearMap _)

omit [NeZero N] in
/-- The family of an operator which commutes with `T_p` at the configurations fixed by `T_p`
commutes with `T_p` on the fields of the cosets (`translate_bareCosetConfig`). -/
theorem isKerIntertwining_bareFamily {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {q : Site K} {A : Config N K → Module.End ℝ V}
    (hA : ∀ U : Config N K, (∀ y ∈ (planeWave q).ker, StraightExtension.translate U y = U) →
      ρ.IsKerIntertwining ρ (planeWave q) (A U))
    (x : Fin 4 × Site K → LieSpace hG) :
    ρ.IsKerIntertwining ρ (planeWave q)
      (bareFamily hG A (planeWaveAverage (LieSpace hG) q x) : V →ₗ[ℝ] V) :=
  hA _ fun _ hy ↦ translate_bareCosetConfig hG q hy x

omit [NeZero N] in
/-- An operator analytic along the analytic families of configurations through `1` and invertible
at `U = 1` stays invertible at the configurations `e^{i P_q b}` of the cosets for `b` near `0`. -/
theorem eventually_isUnit_bareCosetConfig {A : Config N K → Module.End ℝ V}
    (hA : ∀ U : (Fin 4 × Site K → LieSpace hG) → Config N K,
      (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) 0) → U 0 = 1 →
        ∀ f, AnalyticAt ℝ (fun p ↦ A (U p) f) 0) (h1 : IsUnit (A 1))
    (q : Site K) : ∀ᶠ x in 𝓝 0, IsUnit (A (bareCosetConfig hG q x)) := by
  set P := planeWaveAverage (LieSpace hG) q
  have hc : ContinuousAt (fun x ↦ bareFamily hG A (P x)) 0 :=
    (analyticAt_bareFamily hG hA).continuousAt.comp_of_eq P.continuous.continuousAt (map_zero P)
  have hu : IsUnit (bareFamily hG A (P 0)) := by
    rw [map_zero]
    exact isUnit_bareFamily_zero hG h1
  filter_upwards [hc.eventually (Units.isOpen.mem_nhds hu)] with x hx
  exact (isUnit_map_iff (Module.End.toContinuousLinearMap _) _).1 hx

omit [NeZero N] in
/-- **The coset sum of `log det` of a family of the bare torus has its one-loop integrand as sum
over the fibres** (`hasPlaneWaveFibreSum_sum_log_det`): for an operator `A` analytic along the
analytic families of configurations through `1`, invertible at `U = 1` and commuting with `T_p`
at the configurations fixed by `T_p`, with the inverse of `A(1)` as block inverse. -/
theorem hasPlaneWaveFibreSum_bareFamily {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}
    (hρσ : e.IsComplexification ρ σ) {q : Site K} {A : Config N K → Module.End ℝ V}
    (hA : ∀ U : (Fin 4 × Site K → LieSpace hG) → Config N K,
      (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) 0) → U 0 = 1 →
        ∀ f, AnalyticAt ℝ (fun p ↦ A (U p) f) 0) (h1 : IsUnit (A 1))
    (hAk : ∀ U : Config N K, (∀ y ∈ (planeWave q).ker, StraightExtension.translate U y = U) →
      ρ.IsKerIntertwining ρ (planeWave q) (A U)) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q)
        (bareFamily hG A (planeWaveAverage (LieSpace hG) q x) : V →ₗ[ℝ] V) O))) q
      (blochFibreIntegrand σ e (Ring.inverse (bareFamily hG A 0)) (bareFamily hG A) q) := by
  have hu := isUnit_bareFamily_zero hG h1
  have hk := isKerIntertwining_bareFamily hG hAk 0
  rw [map_zero] at hk
  exact hasPlaneWaveFibreSum_sum_log_det hρσ (analyticAt_bareFamily hG hA).contDiffAt
    (.of_forall (isKerIntertwining_bareFamily hG hAk))
    (IsKerIntertwining.ringInverse_continuousLinearMap hk)
    fun j _ ↦ by rw [Ring.inverse_mul_cancel _ hu, blochBlockMapL_one]

end Family

/-- **The Feynman family of the bare functional at `q`**: `b ↦ Δ̃(e^{ib})`, the family of the
Feynman operator of the cosets of the plane wave of `q` (`cosetFeynmanOperator`). -/
abbrev bareFeynmanFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2B →L[ℝ] L2B :=
  bareFamily hG (cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave q))

/-- **The ghost family of the bare functional at `q`**: `b ↦ Γ̃(e^{ib})`, the family of the ghost
operator of the cosets of the plane wave of `q` (`cosetGhostOperator`). -/
abbrev bareGhostFamily (q : Site K) : (Fin 4 × Site K → LieSpace hG) → L2S →L[ℝ] L2S :=
  bareFamily hG (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q))

/-! ### The closed form near `b = 0` -/

/-- **The bare functional near `b = 0`** (Supplement `S-eq:two-brackets` on each coset
`𝒪 ≠ ℤp`): `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{ib}) = -½ Σ_𝒪 log det Δ̃(P b)_𝒪 + Σ_𝒪 log det Γ̃(P b)_𝒪`, `P`
the average over `T_p`.  Near `b = 0` the Feynman and ghost operators of the cosets stay
invertible (`eventually_isUnit_bareCosetConfig`), and `blochLevelFunctional_zero_eq_log_det`
applies on each coset. -/
theorem bareCosetFunctional_eventuallyEq (q : Site K) :
    bareCosetFunctional hG q =ᶠ[𝓝 0] (fun x ↦
      (-1 / 2 : ℝ) * ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareFeynmanFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2B →ₗ[ℝ] L2B) O))) +
      fun x ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det
        (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
          (bareGhostFamily hG q (planeWaveAverage (LieSpace hG) q x) : L2S →ₗ[ℝ] L2S) O)) := by
  filter_upwards [eventually_isUnit_bareCosetConfig hG
      (fun _ ↦ analyticAt_cosetFeynmanOperator_apply hG _ _)
      (isUnit_cosetFeynmanOperator_one hG (AddMonoidHom.id (Site K)) (planeWave q)) q,
    eventually_isUnit_bareCosetConfig hG
      (fun _ hU _ ↦ analyticAt_cosetGhostOperator_apply hG _ _ hU)
      (isUnit_cosetGhostOperator_one hG (AddMonoidHom.id (Site K)) (planeWave q)) q]
    with x hΔ hu
  have hV := fun y (hy : y ∈ (planeWave q).ker) ↦ translate_bareCosetConfig hG q hy x
  rw [bareCosetFunctional, bareLevelFunctional, sumBlochLevelFunctional,
    Finset.sum_congr rfl fun O hO ↦ blochLevelFunctional_zero_eq_log_det hG hV hu _
      ((planeWave q).mem_nonzeroBlochPairs.1 hO).1 ((LinearMap.isUnit_iff_isUnit_det _).1
        ((isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hΔ O)).ne_zero,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Pi.add_apply, bareFamily, LinearMap.coe_toContinuousLinearMap]
  ring

/-! ### The integrand -/

/-- **The one-loop integrand of the bare functional** at the plane wave of `q` and the fibre `χ`
(Supplement `S-prop:bare-polarisation`, Step 2, `S-eq:two-brackets`): `-½ 𝓜_{Δ̃}(χ) + 𝓜_{Γ̃}(χ)`,
the combination of the one-loop integrands (`blochFibreIntegrand`) of the Feynman and ghost
families, with the inverses of their values at `b = 0` as block inverses.

This is the representative of `S-eq:two-brackets` with the loop on the `1`-forms, not
symmetrised.  It agrees with the source's integrand (Step 1 of `S-prop:bare-polarisation`, with
the loop on the `0`-forms) only after summing over the fibres `χ ∉ ℤψ_q`: by a hand computation,
not checked in Lean, per fibre it has singularities of degree `4` at `p' = 0` and `p' = -p`, which
cancel in the sum (see the implementation notes of the module). -/
def bareFibreIntegrand (q : Site K) (χ : AddChar (Site K) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-1 / 2 : ℝ) • blochFibreIntegrand (complexBondTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareFeynmanFamily hG q 0)) (bareFeynmanFamily hG q) q χ +
    blochFibreIntegrand (complexSiteTranslationRep (AddMonoidHom.id _) hG)
      (RealForm.piLp (fun _ : Site K ↦ LieSpace.realForm hG) 2)
      (Ring.inverse (bareGhostFamily hG q 0)) (bareGhostFamily hG q) q χ

/-- **The bare functional has its one-loop integrand as sum over the fibres** (Supplement
`S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols":
`Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`): it is of class `C²` at `0`, and
`Π̂_{-F_0}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for `𝓜 = bareFibreIntegrand hG q`
(`hasPlaneWaveFibreSum_bareFamily` for both families, with the closed form
`bareCosetFunctional_eventuallyEq`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctional (q : Site K) :
    HasPlaneWaveFibreSum (bareCosetFunctional hG q) q (bareFibreIntegrand hG q) :=
  (((hasPlaneWaveFibreSum_bareFamily hG
      (isComplexification_bondTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun _ ↦ analyticAt_cosetFeynmanOperator_apply hG _ _) (isUnit_cosetFeynmanOperator_one ..)
      fun _ hU ↦ isKerIntertwining_cosetFeynmanOperator hG hU).const_mul (-1 / 2)).add
    (hasPlaneWaveFibreSum_bareFamily hG
      (isComplexification_siteTranslationRep (AddMonoidHom.id (Site K)) hG)
      (fun _ hU _ ↦ analyticAt_cosetGhostOperator_apply hG _ _ hU)
      (isUnit_cosetGhostOperator_one ..)
      fun _ hU ↦ isKerIntertwining_cosetGhostOperator hG hU)).congr
    (bareCosetFunctional_eventuallyEq hG q)

/-- **The symbol of the bare functional is the sum of its one-loop integrands over the fibres**
(`hasPlaneWaveFibreSum_bareCosetFunctional`): `Π̂_{-F_0}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜(χ)` for
`𝓜 = bareFibreIntegrand hG q`. -/
theorem planeWaveSymbol_bareCosetFunctional_eq_sum (q : Site K) :
    planeWaveSymbol (bareCosetFunctional hG q) q =
      ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
        bareFibreIntegrand hG q χ :=
  (hasPlaneWaveFibreSum_bareCosetFunctional hG q).planeWaveSymbol_eq

/-- **The symbol of the bare functional is the mean of its one-loop integrand over the momenta of
the torus** (Supplement `S-prop:bare-polarisation`, Step 2, and `S-sec:symbols`, "Symbols"): for
every `M` on the momenta which is `bareFibreIntegrand hG q (ψ_{q'})` at the momenta of the labels
`q' ∉ ℤq`, `Π̂_{-F_0}(q) = torusMean (ℤp + 2πℤ⁴) M K`
(`planeWaveSymbol_bareCosetFunctional_eq_sum`).
Per fibre `bareFibreIntegrand` has, by a hand computation not checked in Lean, singularities of
degree `4`, so such an `M` need not be an infinite-volume integrand of degree `3`; see
`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`. -/
theorem planeWaveSymbol_bareCosetFunctional_eq_torusMean (q : Site K)
    {M : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : ∀ q' ∉ AddSubgroup.zmultiples q,
      M (torusMomentum q') = bareFibreIntegrand hG q (planeWave q')) :
    planeWaveSymbol (bareCosetFunctional hG q) q =
      torusMean (momentumMultiples (torusMomentum q)) M K := by
  rw [planeWaveSymbol_bareCosetFunctional_eq_sum,
    inv_smul_sum_not_mem_zmultiples_planeWave_eq_torusMean q _ hM]

/-- **The sums of the one-loop integrand of the bare functional are the means of one
infinite-volume integrand** (Supplement `S-prop:bare-polarisation`, Steps 1–3, and
`S-sec:symbols`, "Symbols": `𝓜` is "the one-loop integrand of its Bloch form, with internal lines
at the quasi-momenta `p'` and `p' + p`", with singularities of degree at most `3` at `ℓ = 0` and
`ℓ = -ξ`): there is one function `M` of the internal momentum `ℓ` and the external momentum `ξ`,
an infinite-volume integrand with singularities at `ℓ ∈ {0, ±ξ}` of degree at most `3`, such that
on the tori of large side, at every label `q ≠ 0`,
`torusMean (ℤp + 2πℤ⁴) (M · p_q) K = K⁻⁴ Σ_{χ ∉ ℤψ_q} bareFibreIntegrand hG q χ`.

The source's integrand is that of the loop on the `0`-forms (Step 1: the rewriting
`B_F + ½ log det(1 + S_D 𝒲)`), and it agrees with `bareFibreIntegrand`, the loop on the
`1`-forms, only after summing over the fibres: `bareFibreIntegrand` itself has, by a hand
computation not checked in Lean, singularities of degree `4` fibre by fibre, so the statement is
about the sums.  Off the fibres of `ℤp` neither
integrand sees the regularisations `P₀`, `Q₀` of the operators of the cosets, and at `U = 1` the
blocks are the Fourier multipliers of translation invariant local operators, whose symbols do not
depend on `K`.

**Sorried**: the source's integrand, the identity of the sums and the bounds on the singularities
are not formalised. -/
theorem exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand (G : GaugeGroup N)
    [CompactSpace G.carrier] :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M ∧
      ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
        torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) K =
          ((K : ℂ) ^ 4)⁻¹ • ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
            bareFibreIntegrand G.lieInput_of_compactSpace q χ := by
  -- planned: the source's integrand of the loop on the `0`-forms, from the Feynman gauge
  -- determinant `F_{0,𝒪} = ½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 - ½ log det(1 + S_D 𝒲)_𝒪 - log det Γ̃_𝒪`
  -- on each coset
  have _ := @blochLevelFunctional_zero_eq_log_det_feynmanGauge.{0}
  -- the operators of the closed form are analytic in `b` near `0`, invertible at `b = 0`
  have _ := @isUnit_cosetFeynmanGaugeOperator_one.{0}
  have _ := @analyticAt_cosetFeynmanGaugeOperator_apply.{0, 0}
  have _ := @analyticAt_cosetFeynmanGaugeFactor_apply.{0, 0}
  -- and commute with the translations `T_p`, so are block-diagonal over the cosets
  have _ := @isKerIntertwining_cosetFeynmanGaugeOperator.{0}
  have _ := @isKerIntertwining_cosetFeynmanGaugeFactor.{0}
  sorry

end CoreLean.WilsonLoop
