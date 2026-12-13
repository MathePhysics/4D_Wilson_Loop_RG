import CoreLean.WilsonLoop.Core.BareCosetFunctional
import CoreLean.WilsonLoop.Core.BlochFibreIntegrand
import CoreLean.WilsonLoop.Core.InfiniteVolumeAtMomentum
import CoreLean.WilsonLoop.Core.OneLoopTotal
import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
import CoreLean.WilsonLoop.Core.WindowIdentity
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Curl
import CoreLean.WilsonLoop.ForMathlib.Topology.Instances.Matrix.Annihilates

/-!
# The bare polarisation

Supplement `S-prop:bare-polarisation`: the symbol `Ψ_0(ξ)` of the polarisation of the bare
functional `-F_0` on the bare lattice, its factorisation `Ψ_0 = d̂^* Ψ̃_0 d̂` through the curl
(Step 4), and the symbol `Ψ̃_0` of the `2`-forms, `Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0`
bounded.

On the bare torus `(ℤ/K)^4`, at the label `q` of a momentum `ξ`, the functional
`-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(e^{ib})` of `S-def:level-functionals` at the level `0` (the Hessian `h(U)`
compressed off the range of the covariant derivative `D_U`, and `D_U` itself) is formed at the
average of `b` over the translations `T_ξ` which fix the plane wave of `q`, as the parts of the
window identity are (`ZeroCouplingSetting.windowConfig`; `bareCosetFunctional`).  Its symbol at the
plane wave of `q` (`planeWaveSymbol`) is the coset sum `|T|⁻¹ Π^{(K)}_{-F_0}` of `S-sec:symbols`
(`bareCosetSymbol`), and `Ψ_0(ξ)` is its limit as the side `K` of the torus grows through the
sides of which `ξ` is a momentum (`torusSides`, `S-lem:infinite-volume`).

## Main definitions

* `bareSymbol G ξ`: `Ψ_0(ξ)`, the limit of `bareCosetSymbol G K ξ` along `torusSides {ξ}`.
* `bareCurlSymbol G ξ`: `Ψ̃_0(ξ)`, the factor of `Ψ_0` through the curl (`Matrix.curlFactor`),
  with `c ln(1/|ξ|²) · 1` on the complement of the range of the curl, and at the momenta
  `ξ ∉ ⋃_K (2π/K)ℤ⁴`.

## Main statements

* `exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean`: on the
  tori of large side the coset sums are the means over the momenta of one integrand with
  singularities of degree at most `3` (`S-sec:symbols`, "Symbols"; `S-prop:bare-polarisation`,
  Step 2); **sorried**.
* `tendsto_bareCosetSymbol`: the coset sums converge (`S-lem:infinite-volume` for `F_0`), from the
  last statement (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_limUnder`).
* `annihilates_bareSymbol`: Step 4 of `S-prop:bare-polarisation`, `Ψ_0 v = 0` and `v^* Ψ_0 = 0`,
  the limit of the same on each torus (`annihilates_bareCosetSymbol`).
* `half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix`: `Ψ_0 = ½ d̂^* Ψ̃_0 d̂`
  at every momentum `ξ ≠ 0` of a torus in `[-π, π]⁴`, from Step 4.
* `isBarePolarisationSymbol_bareCurlSymbol`: `S-prop:bare-polarisation`, `S-eq:bare-polarisation`;
  **sorried**.
* `inv_cellNum_pow_mul_symbolForm_levelField_zero`: the bare form of the fields `a_0 H_k B` is the
  alias sum `bareFromTopForm` (`S-prop:bare-from-top`, "The lift"), for every symbol `Ψ̃`.
* `inv_cellNum_pow_mul_symbolForm_bareSymbol_levelField_zero`: the same for `Ψ_0` and `Ψ̃_0`.

## Implementation notes

* **Phases.**  The source writes `Ψ_0` and `d̂` in midpoint phases (`1`-forms
  `e^{i⟨ℓ, x + e_μ/2⟩}`, `v̌_μ = 2i sin(ξ_μ/2)`), and `S-prop:bare-from-top` conjugates `Ψ̃_0` to
  the phases of the base corners, which `aliasCurvature` uses.  Here everything is in base phases
  from the start: `planeWaveSymbol` reads the plane waves `c e^{iξ·x}` on the bonds `(μ, x)`, and
  the curl is `Matrix.curlMatrix (d1sym ξ)` with `d1sym ξ = (e^{iξ_μ} - 1)_μ`.  With
  `M = diag(e^{iξ_μ/2})` and `U = diag(e^{i(ξ_μ + ξ_ν)/2})` one has `d1sym ξ = M v̌`,
  `d̂_base = U d̂_mid M^*`, and the base-phase symbols are `M Ψ_0 M^*` and `U Ψ̃_0 U^*`: the
  conjugated symbol of `S-prop:bare-from-top`.
* **Pairs.**  The `2`-forms are indexed by all pairs `(μ, ν)`, as in `bareFromTopForm`; on the
  antisymmetric arrays `Σ_{μ<ν} = ½ Σ_{μν}`, so the source's `Ψ_0 = d̂^* Ψ̃_0 d̂` reads
  `Ψ_0 = ½ d̂^* Ψ̃_0 d̂`.
* **Values off the tori.**  `bareSymbol` is a limit along `torusSides {ξ}`, which is the trivial
  filter at the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`; there `bareCurlSymbol` is `c ln(1/|ξ|²) · 1`, so that
  `IsBarePolarisationSymbol` can hold at every `ξ`.  At the momenta with a coordinate `-π` no label
  has the momentum `ξ` (`momentum` takes values in `(-π, π]`), so `Ψ_0(ξ) = 0` there, and
  `Ψ̃_0(ξ) = c ln(1/|ξ|²)(1 - P)`, `P` the projection onto the range of the curl, which is bounded
  since `|ξ| ≥ π`.  `bareFromTopForm` reads `Ψ̃_0` only at the momenta `a_0(p + l) ∈ (-π, π]^4` of
  the bare lattice, where none of these choices enters.

## References

* Supplement `S-prop:bare-polarisation` (Step 4, `S-eq:bare-polarisation`),
  `S-prop:bare-from-top`, `S-sec:symbols`, `S-lem:infinite-volume`,
  `S-def:level-functionals`.
-/

open Filter Finset Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N]

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The bare symbol `Ψ_0(ξ)`** (Supplement `S-prop:bare-polarisation`: the symbol of the
polarisation of `-F_0` on the bare lattice, the limit of the coset sums of `S-sec:symbols`): the
limit of `bareCosetSymbol G K ξ` as the side `K` grows through the sides of the tori of which `ξ`
is a momentum (`torusSides`), which exists (`tendsto_bareCosetSymbol`).  In base phases
(implementation notes). -/
def bareSymbol (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  limUnder (torusSides {WithLp.toLp 2 ξ}) fun K : ℕ+ ↦ bareCosetSymbol G K ξ

open Classical in
/-- **The bare symbol of the `2`-forms `Ψ̃_0(ξ)`** (Supplement `S-prop:bare-polarisation`,
`S-eq:bare-polarisation`, conjugated to base phases as in `S-prop:bare-from-top`): the factor of
`Ψ_0` through the curl `d̂ = curlMatrix (d1sym ξ)` (`Matrix.curlFactor`), which is
`(2 |v|⁴)⁻¹ d̂ Ψ_0 d̂^*` on the range of `d̂` and `c ln(1/|ξ|²)` on its orthogonal complement,
`c` the one-loop coefficient of `G`; `c ln(1/|ξ|²) · 1` at the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`
(implementation notes).  `Ψ_0 = ½ d̂^* Ψ̃_0 d̂`
(`half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix`). -/
def bareCurlSymbol (ξ : Fin 4 → ℝ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  if (torusSides {WithLp.toLp 2 ξ}).NeBot then
    curlFactor (bareSymbol G ξ) ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ)
      (d1sym ξ)
  else ((G.oneLoopCoefficient * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1

/-! ### The properties of the bare symbols -/

/-- **The coset sums of the bare functional are means over the momenta of one integrand**
(Supplement `S-sec:symbols`, "Symbols": "the second-order coefficient in `t` of each quantity of
this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜` is the one-loop
integrand of its Bloch form … For `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol … We put
`Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"; `S-prop:bare-polarisation`, Step 2: the terms of the
integrand of `-F_0` have singularities "of degree at most `3` at `ℓ = 0` and `ℓ = -ξ`", and "as
in Lemma `S-lem:infinite-volume`, with `Cr` in place of `Cr²`", the polarisation is the integral):
there is an integrand `𝓜` with singularities of degree at most `3` at the points `p' ≡ 0, ∓p`
(`IsInfiniteVolumeIntegrand {-1, 0, 1} 3`) such that, on the bare tori `(ℤ/K)^4` of large side,
the coset sum `K^{-4} W_q^* Π_{-F_0} W_q` at every label `q ≠ 0`, of momentum `p`, is the mean
`K^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)` over the momenta of the torus.

The planned proof: near `0` the functional on the cosets is the closed form
`-Σ_{𝒪 ≠ ℤξ} (½ log det Δ_F(U)_𝒪 - log det (D_Uᵀ D_U)_𝒪)` (`levelFunctional_id_eq_of_det_ne_zero`
on each block), with `U = e^{i P_q b}` and `Δ_F = h + D Dᵀ`, two coset sums of `log det` of
families of operators of class `C²` which commute with `T_ξ` on the fields of the cosets.  The
symbol of each is the mean over the momenta of the torus of its one-loop integrand
(`planeWaveSymbol_eq_torusMean_of_eventually_eq_sum_log_det`, with `r = -½` and `r = 1`, the
translations of the bond and of the site fields complexifying as in
`isComplexification_bondTranslationRep`), so that `𝓜` is
`-½ 𝓜_{Δ_F} + 𝓜_{DᵀD}` (`blochFibreIntegrand`) at the momenta of the torus off `ℤξ`, the
symbols and the means being linear (`planeWaveSymbol_add`, `torusMean_add`, `torusMean_smul`).
What remains is model-specific: the fibre integrands at `U = 1` are, for `K` large, the values of
one `𝓜` independent of the torus (the fibres at `U = 1` are the infinite-volume symbols of the
bare operators), and that `𝓜` has singularities of degree at most `3` at `0, -ξ` (Step 2 of
`S-prop:bare-polarisation`).  The labels with `2q = 0` are included: for the cosets
`S-sec:symbols` asks only `p ≢ 0`, and the symbol is sesquilinear, the mean over the phases of the
plane wave. -/
theorem exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean :
    ∃ M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
      IsInfiniteVolumeIntegrand {-1, 0, 1} 3 M ∧
      ∀ᶠ K : ℕ+ in atTop, ∀ q : Site K, q ≠ 0 →
        planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q =
          torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q)) K := by
  -- the symbol of each coset sum of `log det` of the closed form is the mean of its one-loop
  -- integrand over the momenta of the torus
  have _ := @planeWaveSymbol_eq_torusMean_of_eventually_eq_sum_log_det.{0, 0, 0}
  have _ := @isComplexification_bondTranslationRep.{0}
  have _ := @torusMean_add.{0, 0}
  have _ := @torusMean_smul.{0, 0, 0}
  have _ := @contDiffAt_bareCosetFunctional
  sorry

/-- **The coset sums of the bare functional converge** (Supplement `S-lem:infinite-volume` for
`F_0`, as used in `S-prop:bare-polarisation`): the coset sums `bareCosetSymbol G K ξ` tend to
`Ψ_0(ξ)` as the side `K` grows through the sides of the tori of which `ξ` is a momentum.  At the
momenta `ξ ≢ 0` of a label they are means over the momenta of one integrand
(`exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean`), which
converge (`IsInfiniteVolumeIntegrand.tendsto_atMomentum_momentum`); at the other momenta they
vanish; and the statement is empty at the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`, where the filter is
trivial.  The convergence needs neither the simplicity nor the connectedness of `G`. -/
theorem tendsto_bareCosetSymbol (ξ : Fin 4 → ℝ) :
    Tendsto (fun K : ℕ+ ↦ bareCosetSymbol G K ξ) (torusSides {WithLp.toLp 2 ξ})
      (𝓝 (bareSymbol G ξ)) := by
  obtain ⟨M, hM, hMeq⟩ :=
    exists_isInfiniteVolumeIntegrand_planeWaveSymbol_bareCosetFunctional_eq_torusMean G
  exact hM.tendsto_atMomentum_limUnder (by norm_num)
    (f := fun K q ↦ if q = 0 then 0 else
      planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q)
    (hMeq.mono fun K hK q hq ↦ (ite_eq_right hq).trans (hK q hq)) (fun _ ↦ ite_eq_left rfl) ξ

/-- **`Ψ_0` is transverse to the gradients** (Supplement `S-prop:bare-polarisation`, Step 4:
"`Ψ_0 v̌ = 0` and `Ψ_0` is Hermitian", by the gauge invariance of `F_0` under the gauge
transformations which commute with `T_ξ` and the simplicity of the Lie algebra, which removes the
first-order term): at every momentum `ξ` of a torus, `Ψ_0(ξ) v = 0` and `v^* Ψ_0(ξ) = 0` for
`v = d1sym ξ` (base phases): the limit of the coset sums (`tendsto_bareCosetSymbol`), each of
which annihilates `v` (`annihilates_bareCosetSymbol`), a closed condition. -/
theorem annihilates_bareSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {ξ : Fin 4 → ℝ} (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot) :
    (bareSymbol G ξ).Annihilates (d1sym ξ) :=
  (isClosed_setOf_annihilates (d1sym ξ)).mem_of_tendsto (tendsto_bareCosetSymbol G ξ)
    (.of_forall fun K ↦ annihilates_bareCosetSymbol G hsimple K ξ)

/-- **`Ψ_0 = ½ d̂^* Ψ̃_0 d̂`** (Supplement `S-prop:bare-polarisation`, Step 4, with the factor `½`
of the indexing by all pairs): at every momentum `ξ ≠ 0` of a torus in `[-π, π]^4`. -/
theorem half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {ξ : Fin 4 → ℝ}
    (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot) (hξπ : ∀ μ, |ξ μ| ≤ Real.pi) (hξ0 : ξ ≠ 0) :
    (2⁻¹ : ℂ) • ((curlMatrix (d1sym ξ))ᴴ * bareCurlSymbol G ξ * curlMatrix (d1sym ξ)) =
      bareSymbol G ξ := by
  simp only [bareCurlSymbol, hξ, ite_true]
  exact (annihilates_bareSymbol G hsimple hξ
    ).half_smul_conjTranspose_curlMatrix_mul_curlFactor_mul_curlMatrix
      (star_d1sym_dotProduct_d1sym_ne_zero hξπ hξ0) _

/-- **`Ψ_0 = ½ d̂^* Ψ̃_0 d̂` at the momenta `θ ≢ 0` of a torus**
(`half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix`). -/
theorem half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_momentum_mul_curlMatrix
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) {K : ℕ} [NeZero K] {θ : Site K}
    (hθ : θ ≠ 0) :
    (2⁻¹ : ℂ) • ((curlMatrix (d1sym (momentum θ)))ᴴ * bareCurlSymbol G (momentum θ) *
      curlMatrix (d1sym (momentum θ))) = bareSymbol G (momentum θ) :=
  half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix G hsimple
    (torusSides_momentum_neBot θ)
    (abs_momentum_le θ) fun h ↦ hθ (momentum_eq_zero_iff.1 h)

/-- **The bare polarisation** (Supplement `S-prop:bare-polarisation`, `S-eq:bare-polarisation`):
`Ψ̃_0(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with `R_0` bounded on `[-π, π]^4 \ 0`, `c` the one-loop
coefficient of `G`. -/
theorem isBarePolarisationSymbol_bareCurlSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    IsBarePolarisationSymbol G.oneLoopCoefficient (bareCurlSymbol G) := by
  have _ := @tendsto_bareCosetSymbol
  have _ := @half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_mul_curlMatrix
  sorry

/-! ### The bare form of the fields of the bare level -/

/-- The row `(μ, ν)` of the curl matrix of `∂¹(p) = d1sym p` is the curvature vector
`w^{μν}(p)`. -/
@[simp]
theorem curlMatrix_d1sym_apply (p : Fin 4 → ℝ) (μν : Fin 4 × Fin 4) :
    curlMatrix (d1sym p) μν = curvatureVector p μν.1 μν.2 :=
  rfl

/-- **The bare form of the field `a_0 H_k B` is the alias sum of `S-prop:bare-from-top`**
(Supplement `S-prop:bare-from-top`, "The lift"; `S-prop:one-loop-window`, Step 2): for every
symbol `Ψ̃` of the `2`-forms, the form `|T^{(k)}|⁻¹ R(V_0)` of the symbol `½ d̂^* Ψ̃ d̂` of the
bare lattice on the field `V_0` of the level `0` which the plane wave `c e^{ip·y}` of a label
`q ≠ 0` of `T^{(k)}` induces (`levelField`) is `Σ_l ½ ĉ(l)^* Ψ̃(a_0(p + l)) ĉ(l)`
(`bareFromTopForm`): the aliases `p + l` have distinct labels `θ(l)` on the bare lattice
(`injOn_aliasLabel`), of momenta `a_0(p + l)` (`momentum_aliasLabel`), and the curl of
`V̌_0(θ(l))` is `|T^{(0)}| a_0² ĉ(l)` (`curvatureVector_dotProduct_levelField`). -/
theorem inv_cellNum_pow_mul_symbolForm_levelField_zero (S : Scales) {k : ℕ}
    (hk : k ≤ S.mT + S.k)
    (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) {q : Site (S.cellNum k)}
    (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ((S.cellNum k : ℂ) ^ 4)⁻¹ * symbolForm (fun θ ↦ (2⁻¹ : ℂ) •
        ((curlMatrix (d1sym (momentum θ)))ᴴ * Ψ (momentum θ) * curlMatrix (d1sym (momentum θ))))
        (levelField S k 0 q c) =
      bareFromTopForm Ψ (Blocks.half S.L k) (momentum q) c := by
  set r := Blocks.half S.L k
  set W := levelField S k 0 q c
  set α := aliasLabel (S.cellNum 0) q
  have hr : 2 * r + 1 = S.L ^ k := Blocks.two_half_add_one S.odd_L k
  have hN : S.cellNum 0 = (2 * r + 1) * S.cellNum k := by
    rw [hr, ← S.L_pow_sub_mul_cellNum (Nat.zero_le k) hk, Nat.sub_zero]
  have hinj : Set.InjOn α (MomentumSymbols.box r) := injOn_aliasLabel hN.symm q
  -- the curl of the field at the label of an alias is `|T^{(0)}| a_0² ĉ(l)`
  set ℓ : ℂ := (S.cellNum 0 : ℂ) ^ 4 * ((((S.L : ℝ) ^ k)⁻¹ ^ 2 : ℝ) : ℂ)
  have hcurl (m : Fin 4 → ℤ) (hm : m ∈ box r) :
      curlMatrix (d1sym (momentum (α m))) *ᵥ W (α m) =
        ℓ • fun x : Fin 4 × Fin 4 ↦ aliasCurvature r (momentum q) c m x.1 x.2 := by
    have hfil : (MomentumSymbols.box r).filter (fun m' ↦ α m' = α m) = {m} := by
      ext m'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h ↦ hinj h.1 hm h.2, by rintro rfl; exact ⟨hm, rfl⟩⟩
    funext x
    rw [mulVec, curlMatrix_d1sym_apply,
      curvatureVector_dotProduct_levelField S (Nat.zero_le k) hk, hfil, sum_singleton]
    simp only [Nat.sub_zero, pow_zero, uk_one, vs_one, mul_one, ℓ]
    push_cast
    rw [← mul_assoc]
    rfl
  -- the field vanishes off the labels of the aliases, which are not `0`
  have hzero (θ : Site (S.cellNum 0)) (hθ : θ ∉ (MomentumSymbols.box r).image α) : W θ = 0 := by
    funext μ
    change levelField S k 0 q c θ μ = 0
    rw [levelField, filter_false_of_mem fun m hm h ↦ hθ (mem_image.2 ⟨m, hm, h⟩), sum_empty,
      mul_zero]
  have hsub : (MomentumSymbols.box r).image α ⊆ univ.filter (· ≠ 0) := fun θ hθ ↦ by
    obtain ⟨m, -, rfl⟩ := mem_image.1 hθ
    refine mem_filter.2 ⟨mem_univ _, fun h ↦ hq (funext fun ν ↦ ?_)⟩
    rw [← castHom_aliasLabel (S.cellNum_dvd_cellNum (Nat.zero_le k) hk) q m ν]
    simp [α, h]
  have hform (θ : Site (S.cellNum 0)) :
      star (W θ) ⬝ᵥ (((2⁻¹ : ℂ) • ((curlMatrix (d1sym (momentum θ)))ᴴ * Ψ (momentum θ) *
        curlMatrix (d1sym (momentum θ)))) *ᵥ W θ) =
      2⁻¹ * (star (curlMatrix (d1sym (momentum θ)) *ᵥ W θ) ⬝ᵥ
        (Ψ (momentum θ) *ᵥ (curlMatrix (d1sym (momentum θ)) *ᵥ W θ))) := by
    rw [smul_mulVec, dotProduct_smul, star_dotProduct_conjTranspose_mul_mul_mulVec, smul_eq_mul]
  rw [symbolForm, sum_congr rfl fun θ _ ↦ hform θ, ← sum_subset hsub fun θ _ hθ ↦ by
    rw [hzero θ hθ, mulVec_zero, star_zero, zero_dotProduct, mul_zero], sum_image hinj,
    bareFromTopForm, mul_sum, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [hcurl m hm, momentum_aliasLabel hN.symm q hm, aliasMomentum, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hℓ : star ℓ = ℓ := by simp [ℓ]
  have hK : (S.cellNum k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hL : (S.L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.L_pos.ne'
  have hN' : (S.cellNum 0 : ℂ) = (S.L : ℂ) ^ k * S.cellNum k := by
    rw [hN, hr]
    push_cast
    ring
  rw [hℓ]
  simp only [ℓ, hN', Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp

/-- **The bare form of the field `a_0 H_k B` is `Π_{-F_0}[c]`** (Supplement
`S-prop:bare-from-top`, "The lift", with `S-prop:bare-polarisation`, Step 4): the form
`|T^{(k)}|⁻¹ R(V_0)` of the bare symbol `Ψ_0` on the field `V_0` of the level `0` which the plane
wave `c e^{ip·y}` of a label `q ≠ 0` of `T^{(k)}` induces is the alias sum `bareFromTopForm` of
`Ψ̃_0`. -/
theorem inv_cellNum_pow_mul_symbolForm_bareSymbol_levelField_zero [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ((S.cellNum k : ℂ) ^ 4)⁻¹ * symbolForm (fun θ ↦ bareSymbol G (momentum θ))
        (levelField S k 0 q c) =
      bareFromTopForm (bareCurlSymbol G) (Blocks.half S.L k) (momentum q) c := by
  rw [← inv_cellNum_pow_mul_symbolForm_levelField_zero S hk _ hq, symbolForm, symbolForm,
    sum_congr rfl fun θ hθ ↦ by
      rw [← half_smul_conjTranspose_curlMatrix_mul_bareCurlSymbol_momentum_mul_curlMatrix G hsimple
        (mem_filter.1 hθ).2]]

end CoreLean.WilsonLoop
