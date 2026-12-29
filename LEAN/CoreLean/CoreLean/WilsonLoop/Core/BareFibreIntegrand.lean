module

public import CoreLean.WilsonLoop.Core.BareCosetFunctional
public import CoreLean.WilsonLoop.Core.ConfigFamily
public import CoreLean.WilsonLoop.Core.CosetFeynmanGauge
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.InfiniteVolumeAtMomentum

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
configurations fixed by `T_p`, the coset sum `Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪` of `log det`
of the family on the fields of the cosets (`cosetLogDet`) has its one-loop integrand as sum over
the fibres (`IsCosetOperator.hasPlaneWaveFibreSum_cosetLogDet`, from
`hasPlaneWaveFibreSum_sum_log_det_configFamily`).  So the bare functional has the sum over the
fibres `χ ∉ ℤψ_q` of the combination `bareFibreIntegrand` of the integrands of the Feynman and
ghost families (`hasPlaneWaveFibreSum_bareCosetFunctional`).

The remaining claim of Steps 1–3, that these sums are the means over the momenta of the tori of
one function of the momenta with singularities of degree at most `3`, is
`exists_isInfiniteVolumeIntegrand_torusMean_eq_sum_bareFibreIntegrand`
(`Core/BareFeynmanGaugeIntegrand.lean`), through a representative of the source's integrand with
the loop on the `0`-forms.

## Main definitions

* `bareMapFamily hG A b`, `bareFamily hG A b`: the family `b ↦ A(e^{ib})` of a map `A`, and of
  an operator `A`, of the configurations.
* `cosetLogDet hG ρ A q`: the coset sum `b ↦ Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪` of `log det`
  of the blocks of `A`.
* `bareFeynmanFamily hG q`, `bareGhostFamily hG q`: the families of the Feynman and ghost
  operators of the cosets of `q`.
* `bareFibreIntegrand hG q χ`: the one-loop integrand of the bare functional at the fibre `χ`, with
  the loop on the `1`-forms.

## Main statements

* `bareFamily_planeWaveAverage`: on the averaged fields the family is the operator at the
  configuration `bareCosetConfig hG q x` of the cosets.
* `IsCosetOperator.analyticAt_apply_expField`, `IsCosetOperator.analyticAt_bareFamily`,
  `isUnit_bareFamily_zero`,
  `IsCosetOperator.isKerIntertwining_bareFamily`,
  `IsCosetOperator.eventually_isUnit_bareCosetConfig`: the analyticity, invertibility and
  covariance of the family of an operator of the cosets.
* `IsCosetOperator.hasPlaneWaveFibreSum_cosetLogDet`: the coset sum of `log det` of an operator
  of the cosets has its one-loop integrand as sum over the fibres.
  `IsCosetOperator.hasPlaneWaveFibreSum_bareFamily_of_subset` for a sum over a set of pairs.
* `bareCosetFunctional_eventuallyEq`: the closed form of the bare functional near `b = 0`.
* `hasPlaneWaveFibreSum_bareCosetFunctional`, `planeWaveSymbol_bareCosetFunctional_eq_sum`: its
  symbol is `K⁻⁴` times the sum of `bareFibreIntegrand` over the fibres off `ℤψ_q`.
* `planeWaveSymbol_bareCosetFunctional_eq_torusMean`: the same as a mean over the momenta, for any
  function on the momenta which restricts to `bareFibreIntegrand`.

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

@[expose] public section

open Filter Finset Function Representation CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

/-! ### The families of the bare torus -/

section Family

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The family of a map of the configurations on the bare torus**: `b ↦ A(e^{ib})`, the map
`A` at the configuration `e^{ib}` of the bare torus (`expField`), as a continuous linear map.  The
factors of the operators of the cosets, such as the covariant derivative from the `0`-forms to
the `1`-forms, give families of maps between different spaces; the families of operators are
`bareFamily`.  It is the family `configFamily` along `b ↦ e^{ib}`, by definition. -/
def bareMapFamily (A : Config N K → V →ₗ[ℝ] W) (b : Fin 4 × Site K → LieSpace hG) :
    V →L[ℝ] W :=
  LinearMap.toContinuousLinearMap (A (expField hG 1 b).toConfig)

omit [NeZero N] [NeZero K] in
/-- The family of `A` at `b = 0` is `A(1)`. -/
theorem bareMapFamily_zero (A : Config N K → V →ₗ[ℝ] W) :
    bareMapFamily hG A 0 = LinearMap.toContinuousLinearMap (A 1) := by
  rw [bareMapFamily, expField_zero, GField.toConfig_one]

/-- **The family of an operator of the configurations on the bare torus**: `b ↦ A(e^{ib})`, the
operator `A` at the configuration `e^{ib}` of the bare torus (`expField`), as a continuous linear
map (`bareMapFamily`).  The operators of the cosets of a plane wave (`cosetFeynmanOperator`,
`cosetGhostOperator`, `cosetFeynmanGaugeOperator`, `cosetFeynmanGaugeFactor`) give the families of
the bare functional; on the fields `P_q b` of the cosets this is `A` at `bareCosetConfig hG q b`. -/
def bareFamily (A : Config N K → Module.End ℝ V) (b : Fin 4 × Site K → LieSpace hG) :
    V →L[ℝ] V :=
  bareMapFamily hG A b

omit [NeZero N] [NeZero K] in
/-- The family of `A` at `b = 0` is `A(1)`. -/
theorem bareFamily_zero (A : Config N K → Module.End ℝ V) :
    bareFamily hG A 0 = LinearMap.toContinuousLinearMap (A 1) :=
  bareMapFamily_zero hG A

omit [NeZero N] in
/-- On the fields `P_q b` of the cosets the family of `A` is `A` at `bareCosetConfig hG q b`. -/
theorem bareFamily_planeWaveAverage (A : Config N K → Module.End ℝ V) (q : Site K)
    (x : Fin 4 × Site K → LieSpace hG) :
    bareFamily hG A (planeWaveAverage (LieSpace hG) q x) =
      LinearMap.toContinuousLinearMap (A (bareCosetConfig hG q x)) :=
  rfl

variable {H : Type*} [AddCommGroup H] {φ : H →+ Site K} {ψ₀ : AddChar H ℂ}
  {ρ : Representation ℝ (Multiplicative H) V} {A : Config N K → Module.End ℝ V}

omit [NeZero N] [FiniteDimensional ℝ V] in
/-- An operator of the cosets is analytic along `b ↦ e^{ib}` at `b = 0`. -/
theorem IsCosetOperator.analyticAt_apply_expField (hA : IsCosetOperator φ ψ₀ ρ A) (v : V) :
    AnalyticAt ℝ (fun b ↦ A (expField hG 1 b).toConfig v) 0 :=
  hA.analyticAt_apply (U := fun b ↦ (expField hG 1 b).toConfig)
    (analyticAt_expField_apply hG 1 · · 0) (by simp) v

omit [NeZero N] in
/-- The family of an operator of the cosets is analytic at `b = 0` (`analyticAt_configFamily`). -/
theorem IsCosetOperator.analyticAt_bareFamily (hA : IsCosetOperator φ ψ₀ ρ A) :
    AnalyticAt ℝ (bareFamily hG A) 0 :=
  analyticAt_configFamily (hA.analyticAt_apply_expField hG)

omit [NeZero N] [NeZero K] in
/-- The family of an operator invertible at `U = 1` is invertible at `b = 0`. -/
theorem isUnit_bareFamily_zero (h1 : IsUnit (A 1)) : IsUnit (bareFamily hG A 0) := by
  rw [bareFamily_zero]
  exact h1.map (Module.End.toContinuousLinearMap _)

omit [NeZero N] in
/-- The family of an operator of the cosets of the plane wave of `q` commutes with `T_p` on the
fields of the cosets (`translate_bareCosetConfig`). -/
theorem IsCosetOperator.isKerIntertwining_bareFamily {q : Site K}
    {ρ : Representation ℝ (Multiplicative (Site K)) V}
    (hA : IsCosetOperator (AddMonoidHom.id (Site K)) (planeWave q) ρ A)
    (x : Fin 4 × Site K → LieSpace hG) :
    ρ.IsKerIntertwining ρ (planeWave q)
      (bareFamily hG A (planeWaveAverage (LieSpace hG) q x) : V →ₗ[ℝ] V) :=
  hA.isKerIntertwining fun _ hy ↦ translate_bareCosetConfig hG q hy x

omit [NeZero N] in
/-- An operator of the cosets stays invertible at the configurations `e^{i P_q b}` of the cosets
for `b` near `0` (`eventually_isUnit_comp_planeWaveAverage`). -/
theorem IsCosetOperator.eventually_isUnit_bareCosetConfig (hA : IsCosetOperator φ ψ₀ ρ A)
    (q : Site K) : ∀ᶠ x in 𝓝 0, IsUnit (A (bareCosetConfig hG q x)) :=
  eventually_isUnit_comp_planeWaveAverage (hA.analyticAt_apply_expField hG)
    (by simpa using hA.isUnit_one) q

omit [NeZero N] in
/-- **The coset sum of `log det` over a set of pairs of the family of an operator of the cosets has
its one-loop integrand on the characters of these pairs as sum over the fibres**
(`hasPlaneWaveFibreSum_sum_log_det_of_subset`), with the inverse of `A(1)` as block inverse. -/
theorem IsCosetOperator.hasPlaneWaveFibreSum_bareFamily_of_subset {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}
    (hρσ : e.IsComplexification ρ σ) {q : Site K}
    (hA : IsCosetOperator (AddMonoidHom.id (Site K)) (planeWave q) ρ A)
    {s : Finset (Finset (AddChar (Site K) ℂ ⧸ AddSubgroup.zmultiples (planeWave q)))}
    (hs : s ⊆ (planeWave q).nonzeroBlochPairs) :
    HasPlaneWaveFibreSum (fun x ↦ ∑ O ∈ s, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q)
        (bareFamily hG A (planeWaveAverage (LieSpace hG) q x) : V →ₗ[ℝ] V) O))) q
      ({χ | (planeWave q).blochPair χ ∈ s}.indicator
        (blochFibreIntegrand σ e (Ring.inverse (bareFamily hG A 0)) (bareFamily hG A) q)) := by
  have hu := isUnit_bareFamily_zero hG hA.isUnit_one
  have hk := hA.isKerIntertwining_bareFamily hG 0
  rw [map_zero] at hk
  exact hasPlaneWaveFibreSum_sum_log_det_of_subset hρσ (hA.analyticAt_bareFamily hG).contDiffAt
    (.of_forall (hA.isKerIntertwining_bareFamily hG))
    (IsKerIntertwining.ringInverse_continuousLinearMap hk) hs
    fun j _ ↦ by rw [Ring.inverse_mul_cancel _ hu, blochBlockMapL_one]

/-- **The coset sum of `log det` of an operator of the configurations at the label `q`**
(Supplement `S-sec:symbols`, "Cosets", and `S-prop:bare-polarisation`, Step 1):
`b ↦ Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪`, the sum over the pairs `{𝒪, -𝒪}` of the cosets
`𝒪 ≠ ℤp` of the plane wave of `q` (`AddChar.nonzeroBlochPairs`) of `log det` of the blocks
(`blochBlockMap`) of the family of `A` (`bareFamily`) on the fields `P_q b` of the cosets
(`planeWaveAverage`), that is of `A` at the configuration `bareCosetConfig hG q b`
(`cosetLogDet_apply`).  The bare functional and the Feynman gauge functional are combinations of
these sums near `b = 0` (`bareCosetFunctional_eventuallyEq`,
`bareCosetFunctional_eventuallyEq_feynmanGauge`, `feynmanGaugeCosetFunctional`). -/
def cosetLogDet (ρ : Representation ℝ (Multiplicative (Site K)) V)
    (A : Config N K → Module.End ℝ V) (q : Site K) (x : Fin 4 × Site K → LieSpace hG) : ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log (LinearMap.det (blochBlockMap ρ ρ (planeWave q)
    (bareFamily hG A (planeWaveAverage (LieSpace hG) q x) : V →ₗ[ℝ] V) O))

omit [NeZero N] in
/-- The coset sum of `log det` of `A` is that of the blocks of `A` at the configuration
`bareCosetConfig hG q x` of the cosets. -/
theorem cosetLogDet_apply (ρ : Representation ℝ (Multiplicative (Site K)) V)
    (A : Config N K → Module.End ℝ V) (q : Site K) (x : Fin 4 × Site K → LieSpace hG) :
    cosetLogDet hG ρ A q x = ∑ O ∈ (planeWave q).nonzeroBlochPairs, Real.log
      (LinearMap.det (blochBlockMap ρ ρ (planeWave q) (A (bareCosetConfig hG q x)) O)) :=
  rfl

omit [NeZero N] in
/-- **The coset sum of `log det` of an operator of the cosets has its one-loop integrand as sum
over the fibres** (`hasPlaneWaveFibreSum_sum_log_det_configFamily` along
`b ↦ e^{ib}`), with the inverse of `A(1)` as block
inverse. -/
theorem IsCosetOperator.hasPlaneWaveFibreSum_cosetLogDet {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative (Site K)) V}
    {σ : Representation ℂ (Multiplicative (Site K)) W} {e : RealForm V W}
    (hρσ : e.IsComplexification ρ σ) {q : Site K}
    (hA : IsCosetOperator (AddMonoidHom.id (Site K)) (planeWave q) ρ A) :
    HasPlaneWaveFibreSum (cosetLogDet hG ρ A q) q
      (blochFibreIntegrand σ e (Ring.inverse (bareFamily hG A 0)) (bareFamily hG A) q) :=
  hasPlaneWaveFibreSum_sum_log_det_configFamily hρσ (hA.analyticAt_apply_expField hG)
    (by simpa using hA.isUnit_one) (.of_forall (hA.isKerIntertwining_bareFamily hG))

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
invertible (`IsCosetOperator.eventually_isUnit_bareCosetConfig`), and
`blochLevelFunctional_zero_eq_log_det` applies on each coset. -/
theorem bareCosetFunctional_eventuallyEq (q : Site K) :
    bareCosetFunctional hG q =ᶠ[𝓝 0] (fun x ↦
      (-1 / 2 : ℝ) * cosetLogDet hG (bondTranslationRep (AddMonoidHom.id (Site K)) hG)
        (cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave q)) q x) +
      cosetLogDet hG (siteTranslationRep (AddMonoidHom.id (Site K)) hG)
        (cosetGhostOperator hG (AddMonoidHom.id _) (planeWave q)) q := by
  have hΔ₀ := isCosetOperator_cosetFeynmanOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  have hΓ₀ := isCosetOperator_cosetGhostOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
  filter_upwards [hΔ₀.eventually_isUnit_bareCosetConfig hG q,
    hΓ₀.eventually_isUnit_bareCosetConfig hG q] with x hΔ hu
  have hV := fun y (hy : y ∈ (planeWave q).ker) ↦ translate_bareCosetConfig hG q hy x
  rw [bareCosetFunctional, bareLevelFunctional, sumBlochLevelFunctional,
    Finset.sum_congr rfl fun O hO ↦ blochLevelFunctional_zero_eq_log_det hG hV hu _
      ((planeWave q).mem_nonzeroBlochPairs.1 hO).1 ((LinearMap.isUnit_iff_isUnit_det _).1
        ((isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hΔ O)).ne_zero,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Pi.add_apply, cosetLogDet_apply]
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
(`IsCosetOperator.hasPlaneWaveFibreSum_cosetLogDet` for both families, with the closed form
`bareCosetFunctional_eventuallyEq`). -/
theorem hasPlaneWaveFibreSum_bareCosetFunctional (q : Site K) :
    HasPlaneWaveFibreSum (bareCosetFunctional hG q) q (bareFibreIntegrand hG q) := by
  set φ := AddMonoidHom.id (Site K)
  have hΔ := isCosetOperator_cosetFeynmanOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_cosetLogDet hG (isComplexification_bondTranslationRep φ hG)
  have hΓ := isCosetOperator_cosetGhostOperator hG φ (planeWave q)
    |>.hasPlaneWaveFibreSum_cosetLogDet hG (isComplexification_siteTranslationRep φ hG)
  exact ((hΔ.const_mul (-1 / 2)).add hΓ).congr (bareCosetFunctional_eventuallyEq hG q)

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

end CoreLean.WilsonLoop
