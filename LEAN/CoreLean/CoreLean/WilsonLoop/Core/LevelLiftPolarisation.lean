module

public import CoreLean.WilsonLoop.Core.ChartAverage
public import CoreLean.WilsonLoop.Core.FineLiftCritical
public import CoreLean.WilsonLoop.Core.LevelLiftOrbit
public import CoreLean.WilsonLoop.Core.PolarisationComp

/-!
# The polarisations of the functions of the gauge fields, read on the levels

Supplement `S-lem:level-lift`(iv): a function `F` of the gauge fields of the fine lattice which is
invariant under the gauge transformations with values in `G` is read, at the configuration
`U_k(e^{iB})`, on every level `j ≤ k`: `F(U_k(e^{iB})) = 𝔣_j(B_j(B))` with
`𝔣_j(B') = F(U_j(e^{iB'}))`, and if `𝔣_j` is of class `C²` near `0`, with a vanishing derivative
at `0` and a second derivative `Π_j` which vanishes on the gradients, then
`Π_F(B₁, B₂) = Π_j(a_j Q_j H_k B₁, a_j Q_j H_k B₂)`.  This file proves it for the levels
`j + 1 ≤ n + 1` of the tori of the chain, for every complex field with the derivative
`D B'_{j+1}(0)` of the lift in place of `a_j Q_j H_k` (`polarisationForm_comp_chainMinimiser`), and
on the plane waves `B = c e^{ip·y}`, `p ≠ 0`, of `T^{(n+1)}` with the fields `a_j Q_j A_*` of the
levels (`polarisationForm_comp_chainMinimiser_planeWaveField`).  Both rest on Core
`lem:minimal-sums`(ii), proved in `Core/LevelLiftOrbit.lean`
(`eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`: `U_{n+1}(e^{iB})` is a gauge
transform of `U_{j+1}(e^{iB'_{j+1}(B)})`), and the plane waves also on:

* `exists_piExtend_linearFineLift_eq_minimiserField` (`S-lem:level-lift`(ii) with
  `S-lem:alias-summability`(i)): the derivative of the fine lift maps `B` to `a₀` times the
  minimiser `minimiserField B` of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B` (the source's `H_{n+1} B`, up
  to a gradient), up to a gradient; so it maps `B` to `a₀` times any minimiser, up to a gradient
  (`forall_isMinOn_exists_piExtend_linearFineLift_eq`).  On the plane waves it gives
  `exists_piExtend_linearFineLift_planeWaveField`, the derivative of the fine lift is `a₀ A_*` up
  to a gradient, with `S-lem:alias-summability`(ii) (`Core/FineMinimiser.lean`).  It is proved
  by a variational route, not by the source's fixed-point construction (Core `sec:variational`):
  from the constraint `(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id` and the criticality of
  `D B'_0(0)` under `Q_{n+1}`, `curvaturePairing_fderiv_fineLift_eq_zero`
  (`Core/FineLiftCritical.lean`), the linearised Euler–Lagrange equation of the moved minimiser.

## Main definitions

* `ZeroCouplingSetting.linearFineLift P n m`, `ZeroCouplingSetting.linearLevelLift P n m j`: the
  derivatives at `0` of the lifts `B'_0` and `B'_{j+1}` on one component of `𝔤`, linear maps of
  the real fields (the scalar parts of the derivatives).

## Main statements

* `Scales.exists_piExtend_piScalarPart_eq_minimiserField`,
  `Scales.exists_piExtend_piScalarPart_planeWaveField`: a linear lift with the constraint
  `(L^k Q_k - dΛ) T = id` whose values are critical under `Q_k` maps `B` to `L^{-k}` times the
  minimiser, and the plane wave of `q ≠ 0` to `L^{-k} A_*`, up to gradients.
* `forall_isMinOn_exists_piExtend_linearFineLift_eq`: `D B'_0(0) B = a₀ A + dω` for every
  minimiser `A` of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B`, from
  `exists_piExtend_linearFineLift_eq_minimiserField` and the discrete Poincaré lemma.
* `exists_piExtend_linearFineLift_planeWaveField`: on the plane wave `B = c e^{ip·y}`, `p ≠ 0`,
  `D B'_0(0) B = a₀ A_* + dω`.
* `exists_linearLevelLift_eq`: **`S-lem:level-lift`(iii) on one component**,
  `D B'_{j+1}(0) = (L^{j+1} Q_{j+1} - d λ) ∘ D B'_0(0)` on the real fields.
* `exists_piExtend_linearLevelLift_planeWaveField`: on the plane wave `B = c e^{ip·y}`,
  `D B'_{j+1}(0) B = V_{j+1} + dω` with the field `V_{j+1} = a_{j+1} Q_{j+1} A_*` of the level
  (`levelField`).
* `comp_chainMinimiser_eventuallyEq`: `F(U_{n+1}(e^{iB})) = 𝔣_{j+1}(B'_{j+1}(B))` near `0`, for `F`
  invariant under the gauge transformations with values in `G` at the minimal configurations.
* `polarisationForm_comp_chainMinimiser`: **`S-lem:level-lift`(iv)**,
  `Π_F(V^*, V) = Π_{j+1}((AV)^*, AV)` for every complex field `V`, with `A = D B'_{j+1}(0)`.
* `polarisationForm_comp_chainMinimiser_planeWaveField`: **`S-lem:level-lift`(iv) on the plane
  waves**, `Π_F(B^*, B) = Π_{j+1}(V_{j+1}^*, V_{j+1})`.

## Implementation notes

* **The lifts from the moved minimiser.**  As in `Core/LevelLiftField.lean`, the lifts are those
  of the moved minimiser `U_{n+1}(e^{iB}) = (e^{ia₀ℋ_{n+1}(B)})^{w_B}`, whose derivatives differ
  from the source's `a_j Q_j H_k - dΛ_j` by gradients, which the polarisations of the levels do
  not see.
* **The components.**  The source's plane waves have amplitudes in `(𝔤^c)^4`, and its operators
  act on the components of `𝔤` alike.  Here the derivatives of the lifts are read on one
  component: they are the extensions `A ⊗ id_𝔤` of their scalar parts `A`
  (`fderiv_eq_piExtend`, for a simple group), and the complex plane waves of one component are
  moved by the complexifications `LinearMap.piExtend ℂ A`.
* **The level `0`.**  `S-lem:level-lift`(iv) at `j = 0` (functions `F(e^{iB'})` of the fields of
  the fine lattice, read on `a₀ H_k B`) is not stated here; it is the same argument with the fine
  lift in place of `B'_{j+1}` and no gradient to drop.

## References

* Supplement `S-lem:level-lift`, `S-lem:alias-summability`, `S-lem:level-sums`, the proof of
  `S-prop:gaussian-total` ("The reduction").
* Core `lem:minimal-sums`(ii), `thm:minimiser`(ii), `thm:background-field`, `eq:moved-minimiser`,
  `def:background-field`, `prop:fixed-points`, `prop:linearising`, `def:second-operators`,
  `prop:polarisation`(iii), `def:polarisation`.
-/

@[expose] public section

open Filter LinearMap
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Linear lifts with the constraint and the criticality of a minimiser -/

namespace Scales

variable (S : Scales) {k : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Nontrivial F]

/-- **A linear lift with the constraint and the criticality of a minimiser is `a₀` times the
minimiser, up to a gradient** (Supplement `S-lem:level-lift`(ii) with
`S-lem:alias-summability`(i)): for a real linear map `T` from the `F`-valued fields of `T^{(k)}`
to those of the fine lattice which satisfies the constraint `(L^k Q_k - dΛ) T = id` and takes its
values among the critical fields of `⟨∂A, ∂A⟩` under `Q_k` (`curvaturePairing`), the
complexification of its scalar part (`LinearMap.piScalarPart`) maps every complex field `B` to
`L^{-k} A + dω`, `A` the minimiser `minimiserField B` of `⟨∂A, ∂A⟩` under `Q_k A = B`: both
properties pass to the scalar part and to the complex fields
(`LinearMap.piScalarPart_piExtend_comp`, `curvaturePairing_piScalarPart_eq_zero`,
`curvaturePairing_piExtend_eq_zero`), and a critical field with `Q_k(L^k X) = B` up to a gradient
is the minimiser up to a gradient (`exists_eq_minimiserField_add_bondGradient`).  The derivatives
of the lifts at `0` are such maps (`ZeroCouplingSetting.linearFineLift`). -/
theorem exists_piExtend_piScalarPart_eq_minimiserField (hk : k ≤ S.mT + S.k)
    {T : (Fin 4 × Site (S.cellNum k) → F) →ₗ[ℝ] (Fin 4 × Site S.size → F)}
    {Λ : (Fin 4 × Site S.size → F) →ₗ[ℝ] (Site (S.cellNum k) → F)}
    (hΛ : (((S.L ^ k : ℕ) : ℝ) • S.levelAverage F k hk - bondGradient F ∘ₗ Λ) ∘ₗ T =
      LinearMap.id)
    (hcrit : ∀ B δ, S.levelAverage F k hk δ = 0 → curvaturePairing F (T B) δ = 0)
    (B : Fin 4 × Site (S.cellNum k) → ℂ) :
    ∃ ω : Site S.size → ℂ,
      piExtend ℂ (piScalarPart T) B =
        (((S.L : ℝ) ^ k)⁻¹ : ℂ) • S.minimiserField k B + bondGradient ℂ ω := by
  set c : ℝ := ((S.L ^ k : ℕ) : ℝ) with hc_def
  have hc : c = (S.L : ℝ) ^ k := by simp [hc_def]
  -- the constraint on one component, then on the complex fields
  have hscal : (c • S.levelAverage ℝ k hk) ∘ₗ piScalarPart T -
      bondGradient ℝ ∘ₗ piScalarPart (Λ ∘ₗ T) = LinearMap.id := by
    have h := congrArg piScalarPart hΛ
    rwa [Scales.levelAverage_eq_piExtend, bondGradient_eq_piExtend, ← map_smul, sub_comp,
      comp_assoc, map_sub, piScalarPart_piExtend_comp, piScalarPart_piExtend_comp, ← piExtend_id,
      piScalarPart_piExtend] at h
  have hcx := LinearMap.congr_fun (congrArg (piExtend ℂ) hscal) B
  rw [map_sub, piExtend_comp, piExtend_comp, map_smul, ← Scales.levelAverage_eq_piExtend,
    ← bondGradient_eq_piExtend, piExtend_id, LinearMap.sub_apply, comp_apply, comp_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at hcx
  -- `c X` is critical, with `Q_k(c X) = B` up to a gradient, `X = T B` on the complex fields
  have hcritX : ∀ δ, S.levelAverage ℂ k hk δ = 0 →
      curvaturePairing ℂ (c • piExtend ℂ (piScalarPart T) B) δ = 0 := fun δ hδ ↦ by
    have h0 : curvaturePairing ℂ (piExtend ℂ (piScalarPart T) B) δ = 0 :=
      S.curvaturePairing_piExtend_eq_zero hk (S.curvaturePairing_piScalarPart_eq_zero hk hcrit) B hδ
    rw [map_smul, LinearMap.smul_apply, h0, smul_zero]
  obtain ⟨ω, hω⟩ := S.exists_eq_minimiserField_add_bondGradient hk hcritX
    (μ := piExtend ℂ (piScalarPart (Λ ∘ₗ T)) B) (by rw [map_smul]; exact eq_add_of_sub_eq hcx)
  have hc0 : c ≠ 0 := by
    rw [hc]; exact pow_ne_zero _ (Nat.cast_ne_zero.2 S.L_pos.ne')
  refine ⟨c⁻¹ • ω, ?_⟩
  rw [← inv_smul_smul₀ hc0 (piExtend ℂ (piScalarPart T) B), hω, smul_add, map_smul]
  congr 1
  funext b
  simp [hc, Complex.real_smul]

/-- **A linear lift with the constraint and the criticality of a minimiser maps the plane wave of
`q ≠ 0` to `a₀ A_*`, up to a gradient** (Supplement `S-lem:level-lift`(ii) with
`S-lem:alias-summability`(i),(ii)): `A_*` (`aliasMinimiserField`) is a minimiser under
`Q_k A = c e^{ip·y}` (`isMinOn_curvatureEnergy_aliasMinimiserField`), so it is the minimiser
`minimiserField` up to a gradient (`exists_eq_add_bondGradient_of_isMinOn`), and
`exists_piExtend_piScalarPart_eq_minimiserField` applies. -/
theorem exists_piExtend_piScalarPart_planeWaveField (hk : k ≤ S.mT + S.k)
    {T : (Fin 4 × Site (S.cellNum k) → F) →ₗ[ℝ] (Fin 4 × Site S.size → F)}
    {Λ : (Fin 4 × Site S.size → F) →ₗ[ℝ] (Site (S.cellNum k) → F)}
    (hΛ : (((S.L ^ k : ℕ) : ℝ) • S.levelAverage F k hk - bondGradient F ∘ₗ Λ) ∘ₗ T =
      LinearMap.id)
    (hcrit : ∀ B δ, S.levelAverage F k hk δ = 0 → curvaturePairing F (T B) δ = 0)
    {q : Site (S.cellNum k)} (hq : q ≠ 0) (c : Fin 4 → ℂ) :
    ∃ ω : Site S.size → ℂ,
      piExtend ℂ (piScalarPart T) (planeWaveField q c) =
        (((S.L : ℝ) ^ k)⁻¹ : ℂ) • S.aliasMinimiserField k q c + bondGradient ℂ ω := by
  obtain ⟨ω, he⟩ :=
    S.exists_piExtend_piScalarPart_eq_minimiserField hk hΛ hcrit (planeWaveField q c)
  obtain ⟨l, hl⟩ := S.exists_eq_add_bondGradient_of_isMinOn hk
    (S.levelAverage_minimiserField hk _) (S.levelAverage_aliasMinimiserField_self hk hq c)
    (S.isMinOn_curvatureEnergy_minimiserField hk _)
    (S.isMinOn_curvatureEnergy_aliasMinimiserField hk hq c)
  refine ⟨ω - (((S.L : ℝ) ^ k)⁻¹ : ℂ) • l, ?_⟩
  rw [he, hl, map_sub, bondGradient_smul, smul_add]
  abel

end Scales

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The derivative of the fine lift on one component**: the scalar part of `D B'_0(0)`
(`LinearMap.piScalarPart`), a linear map from the real fields of `T^{(n+1)}` to those of the fine
lattice.  For a simple group `D B'_0(0)` is its extension (`fderiv_fineLift_eq_piExtend`).  In the
source it is `a₀ H_{n+1}` (Supplement `S-lem:level-lift`(ii),(iii)), here up to the gradient from
`w_B`: it maps `B` to `a₀ minimiserField B + dω`
(`exists_piExtend_linearFineLift_eq_minimiserField`), and so to `a₀ A + dω` for every
minimiser `A` of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B`
(`forall_isMinOn_exists_piExtend_linearFineLift_eq`). -/
def linearFineLift (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ) →ₗ[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → ℝ) :=
  piScalarPart (fderiv ℝ (P.fineLift n m) 0 :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace))

/-- **The derivative of the lift to the level `j + 1` on one component**: the scalar part of
`D B'_{j+1}(0)` (`LinearMap.piScalarPart`), a linear map from the real fields of `T^{(n+1)}` to
those of `T^{(j+1)}`.  For a simple group `D B'_{j+1}(0)` is its extension
(`fderiv_levelLift_eq_piExtend`).  In the source it is `a_{j+1} Q_{j+1} H_{n+1} - dΛ_{j+1}`
(Supplement `S-lem:level-lift`(iii); `exists_linearLevelLift_eq`). -/
def linearLevelLift (n m : ℕ) (j : Fin (n + 1)) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ) →ₗ[ℝ]
      (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → ℝ) :=
  piScalarPart (fderiv ℝ (P.levelLift n m j) 0 :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
      (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace))

/-- **`D B'_0(0)` is the extension of its scalar part**, for a simple group, on a torus of the
chain (`fineLift_adField`, `fderiv_eq_piExtend`). -/
theorem fderiv_fineLift_eq_piExtend (hsimple : G.IsSimple) {n m : ℕ} :
    (fderiv ℝ (P.fineLift n m) 0 : _ →ₗ[ℝ] _) =
      piExtend (LieSpace G.lieInput_of_compactSpace) (P.linearFineLift n m) :=
  fderiv_eq_piExtend hsimple fun w ↦ Eventually.of_forall fun B ↦ P.fineLift_adField w B

/-- **`D B'_{j+1}(0)` is the extension of its scalar part**, for a simple group, on a torus of the
chain (`levelLift_adField`, `fderiv_eq_piExtend`). -/
theorem fderiv_levelLift_eq_piExtend (hsimple : G.IsSimple) {n m : ℕ} (j : Fin (n + 1)) :
    (fderiv ℝ (P.levelLift n m j) 0 : _ →ₗ[ℝ] _) =
      piExtend (LieSpace G.lieInput_of_compactSpace) (P.linearLevelLift n m j) :=
  fderiv_eq_piExtend hsimple fun w ↦ Eventually.of_forall fun B ↦ P.levelLift_adField j w B

end ZeroCouplingSetting

/-! ### The derivatives of the lifts on the plane waves -/

/-- **The derivative of the fine lift is `a₀` times the minimiser, up to a gradient** (Supplement
`S-lem:level-lift`(ii) with `S-lem:alias-summability`(i); Core `thm:background-field`(ii),(iii),
`def:background-field`, `prop:fixed-points`, `prop:linearising`(ii), `def:second-operators`,
`def:landau-operators`(ii)): in the regime, on every torus `𝕋_m` of the chain,
for every complex field `B` of `T^{(n+1)}`, if `𝔤 ≠ 0`, the derivative at `0` of the
fine lift `B'_0(B) = (1/i) log U_{n+1}(e^{iB})`, on one component
(`ZeroCouplingSetting.linearFineLift`) and extended to the complex fields
(`LinearMap.piExtend ℂ`), maps `B` to `a₀ A + dω`, `a₀ = L^{-(n+1)}`, with `A` the minimiser
`Scales.minimiserField B` of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B` and `ω` a complex function of the
sites of the fine lattice.

The source: `U_{n+1}(e^{iB}) = (e^{ia₀ℋ_{n+1}(B)})^{w_B}` (Core `thm:background-field`(ii),(iii),
`eq:moved-minimiser`), so `D B'_0(0) = a₀ Dℋ_{n+1}(0) - dΩ`, and `Dℋ_{n+1}(0) = H_{n+1}`
(`S-lem:level-lift`(ii)) maps `B` to a minimiser of `⟨∂A, ∂A⟩` under `Q_{n+1} A = B`
(`S-lem:alias-summability`(i)).  That identity comes from the construction of the background
field as a fixed point (Core `sec:variational`: `def:background-field`, `prop:fixed-points`,
`prop:linearising`).  The proof here is variational instead: `X = D B'_0(0)` satisfies the
constraint `(L^{n+1} Q_{n+1} - dΛ) X = id` (`exists_levelAverage_comp_fderiv_fineLift_eq`, from
the data `e^{iB}` of the moved minimiser) and takes its values among the critical fields of
`⟨∂A, ∂A⟩` under `Q_{n+1}` (`curvaturePairing_fderiv_fineLift_eq_zero`, the linearised
Euler–Lagrange equation of the moved minimiser), so that
`Scales.exists_piExtend_piScalarPart_eq_minimiserField` applies.

The hypothesis `𝔤 ≠ 0` is needed: for the trivial group the scalar part of every map is `0`
(`LinearMap.piScalarPart` normalises the trace by `dim 𝔤 = 0`), and `a₀ A + dω = 0` fails for the
minimiser `A = A_*` of a plane wave `B = c e^{ip·y}`, `p ≠ 0`, `Q_{n+1}` mapping `a₀ A_* + dω` to
`a₀ B` plus a gradient (for `c = (1, 0, 0, 0)` and `p₁ = 0 ≠ p₂`, say).  Simplicity is not
needed. -/
theorem exists_piExtend_linearFineLift_eq_minimiserField [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ,
        ∃ ω : Site (P.chainScales n m).size → ℂ,
          piExtend ℂ (P.linearFineLift n m) B =
            (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • (P.chainScales n m).minimiserField (n + 1) B +
              bondGradient ℂ ω := by
  filter_upwards [exists_levelAverage_comp_fderiv_fineLift_eq,
    curvaturePairing_fderiv_fineLift_eq_zero] with P hQ hcrit n m B
  obtain ⟨Λ, hΛ⟩ := hQ n m (P.admitsStep_chainScales n m)
  exact (P.chainScales n m).exists_piExtend_piScalarPart_eq_minimiserField _ hΛ (hcrit n m (P.admitsStep_chainScales n m)) B

/-- **The derivative of the fine lift is `a₀` times any minimiser, up to a gradient**: in the
regime, on every torus of the chain, for every complex field `B` of
`T^{(n+1)}` and every minimiser `A` of `⟨∂A, ∂A⟩` (`curvatureEnergy`) among the complex fields of
the fine lattice with `Q_{n+1} A = B`, if `𝔤 ≠ 0`, `D B'_0(0) B = a₀ A + dω` for a complex
function `ω` of the sites of the fine lattice (Supplement `S-lem:level-lift`(ii) with
`S-lem:alias-summability`(i)): `A` differs from the minimiser `minimiserField B`
(`Scales.levelAverage_minimiserField`, `Scales.isMinOn_curvatureEnergy_minimiserField`) by a
gradient (`Scales.exists_eq_add_bondGradient_of_isMinOn`, the discrete Poincaré lemma), and
`exists_piExtend_linearFineLift_eq_minimiserField` applies. -/
theorem forall_isMinOn_exists_piExtend_linearFineLift_eq [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ)
        (A : Fin 4 × Site (P.chainScales n m).size → ℂ),
        (P.chainScales n m).levelAverage ℂ (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) A = B →
          IsMinOn curvatureEnergy {A' | (P.chainScales n m).levelAverage ℂ (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) A' = B} A →
            ∃ ω : Site (P.chainScales n m).size → ℂ,
              piExtend ℂ (P.linearFineLift n m) B =
                (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • A + bondGradient ℂ ω := by
  filter_upwards [exists_piExtend_linearFineLift_eq_minimiserField] with P hP n m B A hA hmin
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  obtain ⟨ω, he⟩ := hP n m B
  obtain ⟨l, hl⟩ := (P.chainScales n m).exists_eq_add_bondGradient_of_isMinOn hk
    ((P.chainScales n m).levelAverage_minimiserField hk B) hA
    ((P.chainScales n m).isMinOn_curvatureEnergy_minimiserField hk B) hmin
  refine ⟨ω - (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) • l, ?_⟩
  rw [he, hl, map_sub, bondGradient_smul, smul_add]
  abel

/-- **The derivative of the fine lift on a plane wave is `a₀ A_*` up to a gradient** (Supplement
`S-lem:level-lift`(ii), with `S-lem:alias-summability`(i),(ii), the proof of `S-lem:top-taylor`
("The gauge parameter") and Core `thm:background-field`(iii), `def:background-field`,
`prop:fixed-points`, `prop:linearising`): in the regime, on every torus `𝕋_m` of the chain,
for every momentum `q ≠ 0` of `T^{(n+1)}` and every amplitude
`c ∈ ℂ^4`, if `𝔤 ≠ 0`, the derivative at `0` of the fine lift
`B'_0(B) = (1/i) log U_{n+1}(e^{iB})`, on one component (`ZeroCouplingSetting.linearFineLift`)
and extended to the complex fields (`LinearMap.piExtend ℂ`), maps the plane wave
`B = c e^{ip·y}` (`planeWaveField`) to `a₀ A_* + dω`: `a₀ = L^{-(n+1)}`, `A_*` the minimiser of
`⟨∂A, ∂A⟩` under `Q_{n+1} A = B` on the fibre of `p` (`Scales.aliasMinimiserField`), and `ω` a
complex function of the sites of the fine lattice.

The proof: `A_*` is a minimiser on the whole fine lattice (`S-lem:alias-summability`(ii),
`Scales.isMinOn_curvatureEnergy_aliasMinimiserField`), and `D B'_0(0) B = a₀ A + dω` for every
minimiser `A` (`forall_isMinOn_exists_piExtend_linearFineLift_eq`, from
`exists_piExtend_linearFineLift_eq_minimiserField`, which rests on the criticality of the
derivative of the fine lift, `curvaturePairing_fderiv_fineLift_eq_zero`). -/
theorem exists_piExtend_linearFineLift_planeWaveField [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
        ∃ ω : Site (P.chainScales n m).size → ℂ,
          piExtend ℂ (P.linearFineLift n m) (planeWaveField q c) =
            (((L : ℝ) ^ (n + 1))⁻¹ : ℂ) •
                (P.chainScales n m).aliasMinimiserField (n + 1) q c +
              bondGradient ℂ ω := by
  filter_upwards [forall_isMinOn_exists_piExtend_linearFineLift_eq] with P hP n m q hq c
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  exact hP n m _ _ ((P.chainScales n m).levelAverage_aliasMinimiserField_self hk hq c)
    ((P.chainScales n m).isMinOn_curvatureEnergy_aliasMinimiserField hk hq c)

/-- **`S-lem:level-lift`(iii) on one component**: in the regime, for a simple group, on every
torus of the chain and at every level `j + 1 ≤ n + 1`, there is a
linear map `λ` from the real fields of the fine lattice to the real functions of the sites of
`T^{(j+1)}` with `D B'_{j+1}(0) = (L^{j+1} Q_{j+1} - d λ) ∘ D B'_0(0)` on the real fields
(`ZeroCouplingSetting.linearLevelLift`, `ZeroCouplingSetting.linearFineLift`): the scalar part of
`exists_hasFDerivAt_levelLift`, `D B'_0(0)` acting on the components alike
(`ZeroCouplingSetting.fderiv_fineLift_smul`, `LinearMap.piScalarPart_comp`), as do the average
(`Scales.piScalarPart_levelAverage`) and the gradient (`bondGradient_eq_piExtend`,
`LinearMap.piScalarPart_piExtend_comp`). -/
theorem exists_linearLevelLift_eq [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        ∃ l : (Fin 4 × Site (P.chainScales n m).size → ℝ) →ₗ[ℝ]
            (Site ((P.chainScales n m).cellNum (j + 1)) → ℝ),
          P.linearLevelLift n m j =
            ((((P.chainScales n m).L ^ ((j : ℕ) + 1) : ℕ) : ℝ) •
                (P.chainScales n m).levelAverage ℝ ((j : ℕ) + 1)
                  (by have := P.succ_le_chainScales_k m j; omega) -
              bondGradient ℝ ∘ₗ l) ∘ₗ P.linearFineLift n m := by
  filter_upwards [exists_hasFDerivAt_levelLift] with P hP n m j
  obtain ⟨Λ, hΛ⟩ := hP n m j
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  refine ⟨piScalarPart Λ, ?_⟩
  rw [ZeroCouplingSetting.linearLevelLift, hΛ.fderiv, ZeroCouplingSetting.linearFineLift,
    ← Scales.piScalarPart_levelAverage (E := LieSpace G.lieInput_of_compactSpace),
    ← piScalarPart_piExtend_comp (bondGradient ℝ) Λ, ← bondGradient_eq_piExtend, ← map_smul,
    ← map_sub]
  exact piScalarPart_comp _ (P.fderiv_fineLift_smul hsimple)

/-- **The derivative of the lift to a level on a plane wave is the field of the level, up to a
gradient** (Supplement `S-lem:level-lift`(iii), as `S-lem:level-sums` reads it): in the regime,
for a simple group, on every torus `𝕋_m` of the chain, at every level
`j + 1 ≤ n + 1`, for every momentum `q ≠ 0` of `T^{(n+1)}` and every amplitude `c ∈ ℂ^4`,
`D B'_{j+1}(0)`, on one component and extended to the complex fields, maps the plane wave
`B = c e^{ip·y}` to `V_{j+1} + dω`, with the field `V_{j+1} = a_{j+1} Q_{j+1} A_*` of the level
(`bondField`, `levelField`, `Scales.bondField_levelField`) and a complex function `ω` of the sites
of `T^{(j+1)}`: `exists_linearLevelLift_eq` after `exists_piExtend_linearFineLift_planeWaveField`
(`Scales.exists_piExtend_comp_planeWaveField_eq` with `A₀` the derivative of the fine lift). -/
theorem exists_piExtend_linearLevelLift_planeWaveField [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
          ∃ ω : Site ((P.chainScales n m).cellNum (j + 1)) → ℂ,
            piExtend ℂ (P.linearLevelLift n m j) (planeWaveField q c) =
              bondField (levelField (P.chainScales n m) (n + 1) (j + 1) q c) +
                bondGradient ℂ ω := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  filter_upwards [exists_linearLevelLift_eq hsimple,
    exists_piExtend_linearFineLift_planeWaveField] with P hlev hfine n m j q hq c
  obtain ⟨l, hl⟩ := hlev n m j
  obtain ⟨ω₀, hω₀⟩ := hfine n m q hq c
  rw [hl]
  exact (P.chainScales n m).exists_piExtend_comp_planeWaveField_eq (Nat.succ_le_succ j.is_le)
    (Nat.le_add_left _ _) l hω₀

/-! ### `S-lem:level-lift`(iv) -/

/-- **`Z^{(j)}` is gauge invariant at the minimal configurations of its level** near `0`: on every
torus of the chain and at every level `j + 1 ≤ n + 1`, for the fields
`B'` of `T^{(j+1)}` near `0` and every gauge transformation `u` of the fine lattice with values in
`G`, `Z^{(j)}(U_{j+1}(e^{iB'})^u) = Z^{(j)}(U_{j+1}(e^{iB'}))`: the transports of the form of the
step are means there (`eventually_hasMeanTransports_levelUnitData_levelMinimiser`), and then
`Z^{(j)}` is gauge invariant (`gaussianNormalisation_gauge`).  The hypothesis on `F` of
`comp_chainMinimiser_eventuallyEq` for `F = log Z^{(j)}`. -/
theorem ZeroCouplingSetting.eventually_levelNormalisation_gauge_levelMinimiser
    (P : ZeroCouplingSetting G L) {n m : ℕ} (j : Fin (n + 1)) :
    ∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x, u x ∈ G.carrier) →
        P.levelNormalisation n m j j.is_le ((P.levelMinimiser n m j j.is_le B').gauge u) =
          P.levelNormalisation n m j j.is_le (P.levelMinimiser n m j j.is_le B') := by
  filter_upwards [eventually_hasMeanTransports_levelUnitData_levelMinimiser P m j.is_le]
    with B' hB' u hu
  exact gaussianNormalisation_gauge _ hB' hu

/-- **`F(U_{n+1}(e^{iB})) = 𝔣_{j+1}(B'_{j+1}(B))`** (Supplement `S-lem:level-lift`(iv), the first
step of its proof): in the regime, on every torus of the chain and
at every level `j + 1 ≤ n + 1`, for every function `F` of the configurations of the fine lattice
which is invariant under the gauge transformations with values in `G` at the minimal
configurations `U_{j+1}(e^{iB'})` of the level, `B'` near `0`: near `B = 0`, `F(U_{n+1}(e^{iB}))`
is `𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))` at the lift `B' = B'_{j+1}(B)`
(`eventually_exists_chainMinimiser_eq_gauge_levelMinimiser`; the lift is continuous at `0`,
`analyticAt_levelLift`, with `B'_{j+1}(0) = 0`). -/
theorem comp_chainMinimiser_eventuallyEq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1)) {α : Type*}
        (F : Config N (P.chainScales n m).size → α),
        (∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) → F ((P.levelMinimiser n m j j.is_le B').gauge u) =
            F (P.levelMinimiser n m j j.is_le B')) →
          (fun B ↦ F (P.chainMinimiser n m B)) =ᶠ[𝓝 0]
            (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) ∘ P.levelLift n m j := by
  filter_upwards [eventually_exists_chainMinimiser_eq_gauge_levelMinimiser, analyticAt_levelLift]
    with P hgauge hlift n m j α F hF
  have ht : Tendsto (P.levelLift n m j) (𝓝 0) (𝓝 0) := by
    simpa only [P.levelLift_zero m j] using (hlift n m j).continuousAt.tendsto
  filter_upwards [hgauge n m (P.admitsStep_chainScales n m) j, ht.eventually hF] with B ⟨u, hu, hB⟩ hF'
  rw [Function.comp_apply, hB, hF' u hu]

/-- **`B ↦ F(U_{n+1}(e^{iB}))` is of class `C²` at `0`** if `𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))`
is, for some level `j + 1 ≤ n + 1`, and `F` is invariant under the gauge transformations with
values in `G` at the minimal configurations of that level: it is `𝔣_{j+1}` after the lift
`B'_{j+1}`, which is analytic at `0` (`comp_chainMinimiser_eventuallyEq`, `analyticAt_levelLift`).
-/
theorem contDiffAt_comp_chainMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1))
        (F : Config N (P.chainScales n m).size → ℝ),
        (∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) → F ((P.levelMinimiser n m j j.is_le B').gauge u) =
            F (P.levelMinimiser n m j j.is_le B')) →
        ContDiffAt ℝ 2 (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) 0 →
          ContDiffAt ℝ 2 (fun B ↦ F (P.chainMinimiser n m B)) 0 := by
  filter_upwards [comp_chainMinimiser_eventuallyEq, analyticAt_levelLift]
    with P heq hlift n m j F hF hf
  refine ContDiffAt.congr_of_eventuallyEq ?_ (heq n m j F hF)
  rw [← P.levelLift_zero m j] at hf
  exact hf.comp 0 (hlift n m j).contDiffAt

/-- **`S-lem:level-lift`(iv)**: in the regime, for a simple group, on every torus `𝕋_m` of the
chain and at every level `j + 1 ≤ n + 1`, let `F` be a real function
of the configurations of the fine lattice which is invariant under the gauge transformations with
values in `G` at the minimal configurations `U_{j+1}(e^{iB'})` of the level, `B'` near `0`, and
suppose that `𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))` is of class `C²` at `0`.  Then the polarisation
`Π_F` of `B ↦ F(U_{n+1}(e^{iB}))` is `Π_F(V^*, V) = Π_{j+1}((AV)^*, AV)` for every complex field
`V` of `T^{(n+1)}`, with the derivative `A = D B'_{j+1}(0)` of the lift on one component
(`ZeroCouplingSetting.linearLevelLift`), extended to the complex fields (`LinearMap.piExtend ℂ`).
In the source `A = a_{j+1} Q_{j+1} H_{n+1} - dΛ_{j+1}` (`S-lem:level-lift`(iii),
`exists_linearLevelLift_eq`), and the gradient drops out when `Π_{j+1}` vanishes on the gradients
(`polarisationForm_comp_chainMinimiser_planeWaveField`).

The source assumes moreover that the derivative of `𝔣_{j+1}` at `0` vanishes; for a simple group
this follows from the invariance under the constant gauge transformations
(`fderiv_eq_zero_of_comp_adField`), as in the proof of `S-prop:gaussian-total`.  The proof is the
source's: `F(U_{n+1}(e^{iB})) = 𝔣_{j+1}(B'_{j+1}(B))` (`comp_chainMinimiser_eventuallyEq`) and the
chain rule of the second order (`polarisationForm_comp`). -/
theorem polarisationForm_comp_chainMinimiser [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1))
        (F : Config N (P.chainScales n m).size → ℝ),
        (∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) → F ((P.levelMinimiser n m j j.is_le B').gauge u) =
            F (P.levelMinimiser n m j j.is_le B')) →
        ContDiffAt ℝ 2 (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) 0 →
          ∀ V : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℂ,
            polarisationForm (fun B ↦ F (P.chainMinimiser n m B)) V =
              polarisationForm (fun B' ↦ F (P.levelMinimiser n m j j.is_le B'))
                (piExtend ℂ (P.linearLevelLift n m j) V) := by
  filter_upwards [comp_chainMinimiser_eventuallyEq, analyticAt_levelLift]
    with P heq hlift n m j F hF hf V
  have hfinv (w : G.carrier) : (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) ∘
      adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
        fun B' ↦ F (P.levelMinimiser n m j j.is_le B') := by
    filter_upwards [hF] with B' hB'
    rw [Function.comp_apply, P.levelMinimiser_adField j.is_le]
    exact hB' _ fun _ ↦ w.2
  rw [polarisationForm_congr (heq n m j F hF)]
  exact polarisationForm_comp hsimple hf (hlift n m j).contDiffAt (P.levelLift_zero m j) hfinv
    (fun w ↦ Eventually.of_forall fun B ↦ P.levelLift_adField j w B) V

/-- **`S-lem:level-lift`(iv) on the plane waves**: in the setting of
`polarisationForm_comp_chainMinimiser`, if moreover the polarisation `Π_{j+1}` of
`𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))` vanishes on the gradients (`VanishesOnGradients`), then, for
every momentum `q ≠ 0` of `T^{(n+1)}` and every amplitude `c ∈ ℂ^4`,
`Π_F(B^*, B) = Π_{j+1}(V_{j+1}^*, V_{j+1})` on the plane wave `B = c e^{ip·y}`
(`planeWaveField`), with the field `V_{j+1} = a_{j+1} Q_{j+1} A_*` of the level (`bondField`,
`levelField`; the source's `a_{j+1} Q_{j+1} H_{n+1} B` up to a gradient): the derivative of the
lift maps the plane wave to `V_{j+1}` plus a gradient
(`exists_piExtend_linearLevelLift_planeWaveField`), which drops out
(`polarisationForm_add_bondGradient`). -/
theorem polarisationForm_comp_chainMinimiser_planeWaveField [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1))
        (F : Config N (P.chainScales n m).size → ℝ),
        (∀ᶠ B' in 𝓝 0, ∀ u : Site (P.chainScales n m).size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ x, u x ∈ G.carrier) → F ((P.levelMinimiser n m j j.is_le B').gauge u) =
            F (P.levelMinimiser n m j j.is_le B')) →
        ContDiffAt ℝ 2 (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) 0 →
        VanishesOnGradients (fun B' ↦ F (P.levelMinimiser n m j j.is_le B')) →
          ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → ∀ c : Fin 4 → ℂ,
            polarisationForm (fun B ↦ F (P.chainMinimiser n m B)) (planeWaveField q c) =
              polarisationForm (fun B' ↦ F (P.levelMinimiser n m j j.is_le B'))
                (bondField (levelField (P.chainScales n m) (n + 1) (j + 1) q c)) := by
  filter_upwards [polarisationForm_comp_chainMinimiser hsimple,
    exists_piExtend_linearLevelLift_planeWaveField hsimple]
    with P hcomp hplane n m j F hF hf hgrad q hq c
  obtain ⟨ω, hω⟩ := hplane n m j q hq c
  rw [hcomp n m j F hF hf, hω]
  exact polarisationForm_add_bondGradient hf hgrad _ ω

end CoreLean.WilsonLoop
