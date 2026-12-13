import CoreLean.WilsonLoop.Core.FieldAverageLinear
import CoreLean.WilsonLoop.Core.OneLoopTotal
import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
import CoreLean.WilsonLoop.Core.WindowIdentity
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Curl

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
window identity are (`ZeroCouplingSetting.windowConfig`).  Its symbol at the plane wave of `q`
(`planeWaveSymbol`) is the coset sum `|T|⁻¹ Π^{(K)}_{-F_0}` of `S-sec:symbols`, and `Ψ_0(ξ)` is its
limit as the side `K` of the torus grows through the sides of which `ξ` is a momentum
(`torusSides`, `S-lem:infinite-volume`).

## Main definitions

* `bareCosetFunctional hG q b`: `-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(e^{ib})` on the bare torus.
* `bareCosetSymbol G K ξ`: its symbol at the plane wave of the label of `ξ` on `(ℤ/K)^4`.
* `bareSymbol G ξ`: `Ψ_0(ξ)`, the limit of `bareCosetSymbol G K ξ` along `torusSides {ξ}`.
* `bareCurlSymbol G ξ`: `Ψ̃_0(ξ)`, the factor of `Ψ_0` through the curl (`Matrix.curlFactor`),
  with `c ln(1/|ξ|²) · 1` on the complement of the range of the curl, and at the momenta
  `ξ ∉ ⋃_K (2π/K)ℤ⁴`.

## Main statements

* `tendsto_bareCosetSymbol`: the coset sums converge (`S-lem:infinite-volume` for `F_0`);
  **sorried**.
* `annihilates_bareSymbol`: Step 4 of `S-prop:bare-polarisation`, `Ψ_0 v = 0` and `v^* Ψ_0 = 0`;
  **sorried**.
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

/-! ### The bare functional on the cosets and its symbol -/

section Functional

variable {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

/-- **The bare configuration read on the fields of the cosets of `ξ`** (Supplement
`S-prop:bare-polarisation`, `S-sec:symbols`, "Cosets"): `e^{ib}` at the average of `b` over the
translations `T_ξ` which fix the plane wave of `q` (`planeWaveAverage`), as a configuration of the
bare torus. -/
abbrev bareCosetConfig (q : Site K) (b : Fin 4 × Site K → LieSpace hG) : Config N K :=
  (expField hG 1 (planeWaveAverage _ q b)).toConfig

/-- **The bare functional on the cosets `𝒪 ≠ ℤξ`** (Supplement `S-prop:bare-polarisation`:
"`-F_0` … on the bare lattice, coset by coset"; `S-def:level-functionals` at the level `0`):
`-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(e^{ib})` (`sumBlochLevelFunctional` at `j = 0`), with the Hessian
`h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` (`gaugeInvariantHessian`) and the covariant derivative `D_U`
(`covariantDerivative`) of the bare torus at `U = bareCosetConfig hG q b`, the translations of the
torus acting on itself.  At the level `0` the averages `Q̃_j` do not enter. -/
def bareCosetFunctional (q : Site K) (b : Fin 4 × Site K → LieSpace hG) : ℝ :=
  -sumBlochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
    (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
    (gaugeInvariantHessian hG (bareCosetConfig hG q b))
    (fun _ ↦ covariantDerivative hG 1 (bareCosetConfig hG q b)) (fun _ ↦ LinearMap.id) 0

end Functional

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The coset sum of the bare functional at the momentum `ξ`** (Supplement `S-sec:symbols`,
"Symbols": `|T|⁻¹ Π^{(K)}_{-F_0}(ξ)` on the bare torus `(ℤ/K)^4`): the symbol of
`bareCosetFunctional` at the plane wave of the label of momentum `ξ`; `0` at the momenta of no
label and at `ξ ≡ 0`, where no cosets are formed. -/
def bareCosetSymbol (K : ℕ) [NeZero K] (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (K := K) (fun q ↦ if q = 0 then 0 else
    planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q) ξ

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

/-- **The coset sums of the bare functional converge** (Supplement `S-lem:infinite-volume` for
`F_0`, as used in `S-prop:bare-polarisation` "for a simple group"): the coset sums
`bareCosetSymbol G K ξ` tend to `Ψ_0(ξ)` as the side `K` grows through the sides of the tori of
which `ξ` is a momentum (the statement is empty at the momenta `ξ ∉ ⋃_K (2π/K)ℤ⁴`, where the
filter is trivial). -/
theorem tendsto_bareCosetSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (ξ : Fin 4 → ℝ) :
    Tendsto (fun K : ℕ+ ↦ bareCosetSymbol G K ξ) (torusSides {WithLp.toLp 2 ξ})
      (𝓝 (bareSymbol G ξ)) := by
  sorry

/-- **`Ψ_0` is transverse to the gradients** (Supplement `S-prop:bare-polarisation`, Step 4:
"`Ψ_0 v̌ = 0` and `Ψ_0` is Hermitian", by the gauge invariance of `F_0` under the gauge
transformations which commute with `T_ξ` and the simplicity of the Lie algebra, which removes the
first-order term): at every momentum `ξ` of a torus, `Ψ_0(ξ) v = 0` and `v^* Ψ_0(ξ) = 0` for
`v = d1sym ξ` (base phases). -/
theorem annihilates_bareSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {ξ : Fin 4 → ℝ} (hξ : (torusSides {WithLp.toLp 2 ξ}).NeBot) :
    (bareSymbol G ξ).Annihilates (d1sym ξ) := by
  sorry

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
