module

public import CoreLean.WilsonLoop.Core.AliasForm
public import CoreLean.WilsonLoop.Core.BarePolarisation
public import CoreLean.WilsonLoop.Core.CoarseCosetFunctional
public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.CurrentWindowLimit
public import CoreLean.WilsonLoop.Core.LevelBlochCurrentAnalytic
public import CoreLean.WilsonLoop.Core.LevelBlochDilation
public import CoreLean.WilsonLoop.Core.LevelCurrentCovariance
public import CoreLean.WilsonLoop.Core.LevelLandauConfigAd
public import CoreLean.WilsonLoop.Core.LevelLandauConfigDilation
public import CoreLean.WilsonLoop.Core.LevelLandauConfigMeans
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeCovariance
public import CoreLean.WilsonLoop.Core.OmittedFibres
public import CoreLean.WilsonLoop.Core.PlaneWaveLift
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict

/-!
# The terms of the current and the bare part of the window identity, read on their levels

Supplement `S-prop:one-loop-window`, Step 2: "`𝒥^{(j)}` and `-F_0` are functionals of the fields
of the levels `j + 1` and `0` … by `S-lem:level-lift`(iv) their coefficients of the second order
along `U(τ)` are the forms of the second order of their levels evaluated on the lifts
`a_{j+1} Q_{j+1} H_k B` and `a_0 H_k B`, whose quasi-momenta are the aliases `p₀ + l` of `p₀`.
The fields of a level decompose under the translations of `T^{(k)}` … and the sum over the cosets
of `T^{(k)}` is the sum over `l` of the sums of the level at the external momentum `p₀ + l`, over
the quasi-momenta of the level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`.
Besides `ℤ(p₀ + l)` these sums omit a set of points which does not depend on `m` and avoids the
singular points of the integrands of the level … By `S-lem:infinite-volume`, as `m → ∞` these
sums converge to the alias sums of the symbols".

The argument is split, for each of the two parts, into the steps of the source:

* **the functionals of the levels** (this file): the term of the current and the bare functional
  formed with the cosets of `p`, as functions of the fields of their levels
  (`windowLevelCurrentTerm`, `windowBareLevelFunctional`), and their properties as functions of
  the levels;
* **the lift** (`S-lem:level-lift`(iv) on the cosets): on the torus `𝕋_m` of the chain of the step
  `k = n + 1`, the symbol at the plane wave of `q` of the coset sum is `|T^{(k)}|⁻¹` times the form
  of the level on the field `V` of the level which the plane wave induces (`levelField`), with
  the symbols of these functionals; this step is in `Core/WindowLift.lean`;
* **the omitted points and the convergence at the aliases**: in `Core/WindowLevelOmitted.lean`.

## Main definitions

* `ZeroCouplingSetting.windowLevelCurrentTerm P n m q j hj`:
  `B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U^L_{j+1}(⟨B'⟩_p))` on the fields of `T^{(j+1)}`, with the
  configuration `U^L_{j+1}` of the level in the Landau gauge (`levelLandauConfig`; the moved
  minimiser of the level in the axial gauge is written `U_{j+1}(e^{iB'})`) and the average
  `⟨B'⟩_p` over the translations `T_p` (`kerAverage`);
  `windowLevelCurrentSymbol P n m j hj p x`: its symbol at the momentum `x` of `T^{(j+1)}`, for the
  label of momentum `p`.
* `ZeroCouplingSetting.windowBareLevelFunctional P n m q`:
  `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨B'⟩_p})` on the fields of the fine lattice;
  `windowBareLevelSymbol P n m p x`: its symbol at the momentum `x`.

## Main statements

* `isLevelFunction_windowLevelCurrentTerm`: the term of the current, read on the level `j + 1`, is
  a function of the level which its symbols read (`IsLevelFunction`), from its regularity, its
  invariance under the constant gauge transformations, the vanishing of its polarisation on the
  gradients and its translation invariance (`eventually_contDiffAt_windowLevelCurrentTerm`,
  `windowLevelCurrentTerm_comp_adField`, `vanishesOnGradients_windowLevelCurrentTerm`,
  `isTranslationInvariantCoeff_windowLevelCurrentTerm`; the first proved through the change of
  chain (`Core/LevelBlochDilation.lean`) and the analyticity of the terms of the current
  (`Core/LevelBlochCurrentAnalytic.lean`), the third by the Ward identity from the covariance of
  `U^L_{j+1}` (`Core/LevelLandauGaugeCovariance.lean`, **sorried**), the second and the fourth
  from the covariance of the terms of the current (`Core/LevelCurrentCovariance.lean`) and of
  `U^L_{j+1}` (`Core/LevelLandauConfigAd.lean`, `Core/LevelLandauConfigMeans.lean`)).
* `windowBareLevelFunctional_eq_bareKerFunctional`: the bare level is `bareKerFunctional` along
  `fineTranslationHom`.
* `windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq`: on the fields invariant under the
  translations of a plane wave `θ` above `p`, the bare level is the bare functional at `θ` on the
  fine pairs above the cosets `𝒪 ≠ ℤp`; `analyticAt_windowBareLevelFunctional`: it is analytic.

## References

* Supplement `S-prop:one-loop-window` (Step 2), `S-lem:level-lift`(iv), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset Matrix
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The momentum of a transported label** is its momentum. -/
@[simp]
theorem Site.momentum_cast {n n' : ℕ} (h : n = n') (x : Site n) :
    momentum (x.cast h) = momentum x := by
  subst h
  rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

section Level

variable (P : ZeroCouplingSetting G L)

/-! ### The functionals of the levels on the cosets of `p` -/

/-- **A label of momentum `p` on every later torus of the chain**: for `m₀ ≤ m` and a label `q₀` of
the lattice `T^{(i)}` of `𝕋_{m₀}`, some label of `T^{(i)}` of `𝕋_m` has the momentum of `q₀`
(`Scales.exists_torusMomentum_eq_torusChain_of_le`). -/
theorem exists_momentum_eq_chainScales_of_le (n i : ℕ) {m₀ m : ℕ} (h : m₀ ≤ m)
    (q₀ : Site ((P.chainScales n m₀).cellNum i)) :
    ∃ q : Site ((P.chainScales n m).cellNum i), momentum q = momentum q₀ :=
  let ⟨q, hq⟩ := Scales.exists_torusMomentum_eq_torusChain_of_le i h q₀
  ⟨q, congrArg WithLp.ofLp hq⟩

/-- **A label of momentum `p` on each later torus of the chain**: for a label `q₀` of the lattice
`T^{(i)}` of `𝕋_{m₀}`, labels `q_m` of `T^{(i)}` of the tori `𝕋_m` which have the momentum of `q₀`
for `m₀ ≤ m` (`exists_momentum_eq_chainScales_of_le`). -/
theorem exists_forall_momentum_eq_chainScales (n i : ℕ) {m₀ : ℕ}
    (q₀ : Site ((P.chainScales n m₀).cellNum i)) :
    ∃ q : ∀ m, Site ((P.chainScales n m).cellNum i),
      ∀ m, m₀ ≤ m → momentum (q m) = momentum q₀ := by
  have h (m : ℕ) :
      ∃ q : Site ((P.chainScales n m).cellNum i), m₀ ≤ m → momentum q = momentum q₀ := by
    by_cases hm : m₀ ≤ m
    · obtain ⟨q, hq⟩ := P.exists_momentum_eq_chainScales_of_le n i hm q₀
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose q hq using h
  exact ⟨q, hq⟩

/-- **The term `𝒥^{(j)}` of the current on the cosets of `p`, read on the level `j + 1`**
(Supplement `S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv):
`𝔣_{j+1}(B') = F(U_{j+1}(e^{iB'}))`): on the torus `𝕋_m` of the chain of the step `n + 1`, for a
label `q` of `T^{(n+1)}` and a level `j ≤ n`, the function
`B' ↦ Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U^L_{j+1}(⟨B'⟩_p))` of the fields `B'` of `T^{(j+1)}`: the coset sum
`windowCurrentTerm` with the cosets of the characters of `T^{(n+1)}`, at the configuration
`U^L_{j+1}(⟨B'⟩_p)` in the Landau gauge of the data `e^{i⟨B'⟩_p}` of the level
(`levelLandauConfig`) in place of the configuration of the window, `⟨B'⟩_p` the average of `B'`
over the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`, read on the level (`kerAverage`).
At the last level `j = n` the configuration is that of the window (`chainLandauConfig`).

The source reads `F` at the moved minimiser `U_{j+1}(e^{iB'})` of the level in the axial gauge, of
which `U^L_{j+1}(B')` is a transform by a gauge transformation with values in `G`
(`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`), and `F` is invariant under these
in the source.  The coset sums are invariant only under the gauge transformations which commute
with `T_p`, and the configuration in the Landau gauge, unlike the minimiser in the axial gauge,
commutes with the translations of `T^{(j+1)}` (`levelLandauConfig_translate`), so that it is
invariant under `T_p` at the fields invariant under `T_p`, as the configuration of the window is
(`S-lem:top-taylor`(i)).  The source evaluates the functionals of the level only on the
configurations which the window induces, which are invariant under `T_p`; there the Bloch blocks of
the cosets of `p` are invariant subspaces of the operators of the level.  The average makes the
function see only the fields `⟨B'⟩_p` invariant under `T_p`, as the average over `T_p` in the
configuration of the window does (`windowConfig`); it fixes the plane waves above `p`, so that it
does not change their symbols (`planeWaveSymbol_comp_kerAverage`). -/
def windowLevelCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q)
      (P.levelLandauConfig n m j hj (kerAverage _ (P.levelTranslationHom n m j) (planeWave q) B))
      j O

/-- **The symbol of the term of the current on the cosets of `p`, read on the level `j + 1`**: the
symbol of `windowLevelCurrentTerm` at the plane wave of the label of momentum `x` of `T^{(j+1)}`,
for the label of momentum `p` of `T^{(n+1)}`; `0` at the momenta of no label. -/
def windowLevelCurrentSymbol (n m j : ℕ) (hj : j ≤ n) (p x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ atMomentum (fun θ ↦ planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ)
    x) p

@[simp]
theorem windowLevelCurrentSymbol_momentum (n m j : ℕ) (hj : j ≤ n)
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum (j + 1))) :
    P.windowLevelCurrentSymbol n m j hj (momentum q) (momentum θ) =
      planeWaveSymbol (P.windowLevelCurrentTerm n m q j hj) θ := by
  simp only [windowLevelCurrentSymbol, atMomentum_momentum]

/-- **The functional `-F_0` on the cosets of `p`, read on the bare level** (Supplement
`S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv) at `j = 0`:
`𝔣_0(B') = F(e^{iB'})`): on the torus `𝕋_m` of the chain of the step `n + 1`, for a label `q` of
`T^{(n+1)}`, the function `B' ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨B'⟩_p})` of the fields `B'` of the fine
lattice: the coset sum `windowBareFunctional` with the cosets of the characters of `T^{(n+1)}`, at
the configuration `e^{i⟨B'⟩_p}` in place of the configuration of the window, `⟨B'⟩_p` the average of
`B'` over the translations `T_p` of `T^{(n+1)}` with `e^{ip·τ} = 1`, read on the fine lattice
(`kerAverage` along `fineTranslationHom`).

As for `windowLevelCurrentTerm`, the average restricts the function to the configurations
invariant under `T_p`, which are those the window induces; off them the Bloch blocks of the cosets
of `p` are not invariant under the Hessian `h(U)`, whose kernel changes at `U = 1`, and the
function need not be of class `C²` at `0`. -/
def windowBareLevelFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  -∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave q)
      (expField G.lieInput_of_compactSpace 1
        (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig 0 O

/-- **The symbol of `-F_0` on the cosets of `p`, read on the bare level**: the symbol of
`windowBareLevelFunctional` at the plane wave of the label of momentum `x` of the fine lattice, for
the label of momentum `p` of `T^{(n+1)}`; `0` at the momenta of no label. -/
def windowBareLevelSymbol (n m : ℕ) (p x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ atMomentum (fun θ ↦ planeWaveSymbol (P.windowBareLevelFunctional n m q) θ)
    x) p

@[simp]
theorem windowBareLevelSymbol_momentum (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (θ : Site ((P.chainScales n m).cellNum 0)) :
    P.windowBareLevelSymbol n m (momentum q) (momentum θ) =
      planeWaveSymbol (P.windowBareLevelFunctional n m q) θ := by
  simp only [windowBareLevelSymbol, atMomentum_momentum]

/-- **The bare level on the cosets of `p` is the functional of the level `0` of the fine lattice**:
the functional of the level `0` of the chain is that of the fine lattice of the tower
(`levelBlochFunctional_zero`), whose translations of `T^{(n+1)}` are those of `fineTranslationHom`
read through the identification of the fine lattice with the lattice `T^{(0)}` of the tower
(`towerTranslationHom_zero_eq_comp`, `blochLevelFunctional_zero_cast`). -/
theorem windowBareLevelFunctional_eq (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum 0) → LieSpace G.lieInput_of_compactSpace) :
    P.windowBareLevelFunctional n m q B =
      -∑ O ∈ (planeWave q).nonzeroBlochPairs,
        blochLevelFunctional
          (fun _ ↦ bondTranslationRep (P.fineTranslationHom n m) G.lieInput_of_compactSpace)
          (fun _ ↦ siteTranslationRep (P.fineTranslationHom n m) G.lieInput_of_compactSpace)
          (planeWave q)
          (gaugeInvariantHessian G.lieInput_of_compactSpace (expField G.lieInput_of_compactSpace 1
            (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig)
          (fun _ ↦ covariantDerivative G.lieInput_of_compactSpace 1
            (expField G.lieInput_of_compactSpace 1
              (kerAverage _ (P.fineTranslationHom n m) (planeWave q) B)).toConfig)
          (fun _ ↦ LinearMap.id) 0 O := by
  rw [windowBareLevelFunctional]
  refine congrArg Neg.neg (sum_congr rfl fun O _ ↦ ?_)
  refine (P.levelBlochFunctional_zero n m _ _ _ O).trans ?_
  rw [towerTranslationHom_zero_eq_comp]
  exact blochLevelFunctional_zero_cast _ _ _ _ _ _ _ _

/-- **The bare level on the cosets of `p` is the bare functional of the cosets of `ψ_q`, the
translations of `T^{(n+1)}` acting on the fine lattice through `fineTranslationHom`**
(`windowBareLevelFunctional_eq`, `bareKerFunctional`). -/
theorem windowBareLevelFunctional_eq_bareKerFunctional (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.windowBareLevelFunctional n m q =
      bareKerFunctional G.lieInput_of_compactSpace (P.fineTranslationHom n m) (planeWave q) := by
  funext B
  rw [windowBareLevelFunctional_eq]
  rfl

/-- **The bare level on the cosets of `p` is real analytic at `0`**
(`windowBareLevelFunctional_eq_bareKerFunctional`, `analyticAt_bareKerFunctional`). -/
theorem analyticAt_windowBareLevelFunctional (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    AnalyticAt ℝ (P.windowBareLevelFunctional n m q) 0 := by
  rw [windowBareLevelFunctional_eq_bareKerFunctional]
  exact analyticAt_bareKerFunctional _ _ _

/-- **On the fields invariant under the translations `T_θ` of a plane wave above `p`, the bare level
on the cosets of `p` is the bare functional on the fine pairs above the cosets `𝒪 ≠ ℤp`**
(Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of fibres of that
level"): if `ψ_θ ∘ L^{n+1} = ψ_q`, near `0`, the bare level at the average `P_θ B` over `T_θ` is
`bareCosetFunctionalOn` at `θ` on the pairs of cosets of `ℤψ_θ` above the pairs `𝒪 ≠ ℤψ_q`
(`AddChar.blochPairsAbove`).  The average over `T_p` fixes `P_θ B` (`kerAverage_planeWaveAverage`),
the configuration `e^{i P_θ B}` is fixed by `T_θ` (`translate_bareCosetConfig`), and near `0` the
blocks of `Dᵀ D` and `h + D Dᵀ` on the pairs `𝒪' ≠ ℤψ_θ` are invertible
(`det_blochBlockMap_ne_zero_of_isUnit`), so that each coarse functional is the sum of the fine
functionals above it (`sum_blochLevelFunctional_zero_comp_eq_sum`). -/
theorem windowBareLevelFunctional_comp_planeWaveAverage_eventuallyEq (n m : ℕ)
    {q : Site ((P.chainScales n m).cellNum (n + 1))} {θ : Site ((P.chainScales n m).cellNum 0)}
    (hθ : (planeWave θ).compAddMonoidHom (P.fineTranslationHom n m) = planeWave q) :
    P.windowBareLevelFunctional n m q ∘ planeWaveAverage _ θ =ᶠ[𝓝 0]
      bareCosetFunctionalOn G.lieInput_of_compactSpace θ
        (AddChar.blochPairsAbove (P.fineTranslationHom n m) (planeWave θ)
          ((planeWave θ).compAddMonoidHom (P.fineTranslationHom n m)).nonzeroBlochPairs) := by
  set hG := G.lieInput_of_compactSpace
  have hΔ₀ := isCosetOperator_cosetFeynmanOperator hG (AddMonoidHom.id _) (planeWave θ)
  have hΓ₀ := isCosetOperator_cosetGhostOperator hG (AddMonoidHom.id _) (planeWave θ)
  filter_upwards [hΔ₀.eventually_isUnit_bareCosetConfig hG θ,
    hΓ₀.eventually_isUnit_bareCosetConfig hG θ] with x hΔ hu
  have hV := fun y (hy : y ∈ (planeWave θ).ker) ↦ translate_bareCosetConfig hG θ hy x
  rw [Function.comp_apply, windowBareLevelFunctional_eq, kerAverage_planeWaveAverage hθ,
    bareCosetFunctionalOn]
  refine congrArg Neg.neg ?_
  generalize planeWave q = ψ at hθ ⊢
  subst hθ
  exact sum_blochLevelFunctional_zero_comp_eq_sum hG _ hV _ _ fun j' hj' ↦
    det_blochBlockMap_ne_zero_of_isUnit hG hV hu hΔ ((planeWave θ).mem_nonzeroBlochPairs.1
      (AddChar.blochPairsAbove_nonzeroBlochPairs_subset hj')).1

end Level

/-! ### The term of the current, a function of the level which its symbols read -/

/-- **The term of the current, read on the level `j + 1`, is real analytic at `0`** (Supplement
`S-prop:current-total`, "The lift"; `S-sec:symbols`, "Cosets": "the operators are real-analytic
functions of the link variables"): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}` and every level `j ≤ n`.

Near `0` the configuration `U^L_{j+1}(B')` of the level is that of the last level of the torus
`𝕋_{m+n-j}` of the chain of the step `j + 1`, which has the same lattice `T^{(j+1)}`, transported
(`eventually_levelLandauConfig_eq_cast`), and the terms `𝒥^{(j)}_𝒪` of the two chains agree at the
transported configuration (`levelBlochCurrentTerm_cast`, with the translations of `T^{(n+1)}` read
through `levelTranslationHomCast`).  The average `⟨B'⟩_p` over the translations
`L^{n-j}(T_p)` is transported with the sites (`kerAverage_comp_bondCastEquiv`), so that near `0`
the function is a sum of terms of the current of the last level of `𝕋_{m+n-j}` along a continuous
linear family of fields fixed by `T_p` (`fieldEquiv_translation_kerAverage`), each real analytic at
`0` (`eventually_analyticAt_levelBlochCurrentTerm_chainLandauConfig`). -/
theorem eventually_analyticAt_windowLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        AnalyticAt ℝ (P.windowLevelCurrentTerm n m q j hj) 0 := by
  filter_upwards [eventually_levelLandauConfig_eq_cast,
    eventually_analyticAt_levelBlochCurrentTerm_chainLandauConfig] with P hL hA n m q j hj
  set E := LieSpace G.lieInput_of_compactSpace
  have hcell := Scales.cellNum_torusChain_add_sub (L := L) (hL := P.odd_L) (h3 := P.three_le_L)
    (e := P.e) (m := m) hj (j + 1)
  -- the average over `L^{n-j}(T_p)`, read on the top lattice of `𝕋_{m+n-j}`
  let ℓ : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → E) →L[ℝ]
      (Fin 4 × Site ((P.chainScales j (m + (n - j))).cellNum (j + 1)) → E) :=
    (kerAverage E (P.levelTranslationHomCast n m j hj) (planeWave q)).comp
      (ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.proj (Site.bondCastEquiv hcell b))
  have hℓ (x) : ℓ x = kerAverage E (P.levelTranslationHom n m j) (planeWave q) x ∘
      Site.bondCastEquiv hcell := (kerAverage_comp_bondCastEquiv E hcell _ _ x).symm
  -- the terms of the current of the last level of `𝕋_{m+n-j}` along `ℓ`
  have hA' : AnalyticAt ℝ (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
      P.levelBlochCurrentTerm j (m + (n - j))
        (fun i ↦ (P.levelTranslationHom j (m + (n - j)) i).comp
          (P.levelTranslationHomCast n m j hj))
        (fun i ↦ (P.towerTranslationHom j (m + (n - j)) i).comp
          (P.levelTranslationHomCast n m j hj)) (planeWave q)
        (P.chainLandauConfig j (m + (n - j)) (ℓ B)) j O) 0 :=
    Finset.analyticAt_fun_sum _ fun O hO ↦ hA j (m + (n - j)) ℓ
      (fun i ↦ (P.levelTranslationHom j (m + (n - j)) i).comp (P.levelTranslationHomCast n m j hj))
      (P.levelTranslationHomCast n m j hj) (planeWave q)
      (fun x y hy ↦ fieldEquiv_translation_kerAverage hy _) O hO j le_rfl
  -- near `0`, the change of chain, term by term
  have ht : Tendsto (kerAverage E (P.levelTranslationHom n m j) (planeWave q)) (𝓝 0) (𝓝 0) :=
    (kerAverage E _ _).continuous.tendsto' 0 0 (map_zero _)
  refine hA'.congr ?_
  filter_upwards [ht.eventually (hL n m j hj)] with B hB
  rw [windowLevelCurrentTerm, hB]
  refine sum_congr rfl fun O _ ↦ ?_
  rw [hℓ]
  simpa only [AddMonoidHom.comp_id] using
    (P.levelBlochCurrentTerm_cast (AddMonoidHom.id _) (planeWave q) O hj _).symm

/-- **The term of the current, read on the level `j + 1`, is of class `C²` at `0`** (Supplement
`S-prop:current-total`, "The lift", and `S-lem:level-lift`(iv), the hypothesis that `𝔣_{j+1}` is
twice continuously differentiable near `0`), being real analytic there
(`eventually_analyticAt_windowLevelCurrentTerm`). -/
theorem eventually_contDiffAt_windowLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        ContDiffAt ℝ 2 (P.windowLevelCurrentTerm n m q j hj) 0 := by
  filter_upwards [eventually_analyticAt_windowLevelCurrentTerm] with P hA n m q j hj
  exact (hA n m q j hj).contDiffAt

@[deprecated (since := "2026-12-18")]
alias contDiffAt_windowLevelCurrentTerm := eventually_contDiffAt_windowLevelCurrentTerm

/-- **The term of the current, read on the level `j + 1`, is invariant under the constant gauge
transformations** (Supplement `S-prop:current-total`, "The lift": "the functional `𝒥^{(j)}` is
invariant under the gauge transformations with values in `G`"; with step (c) of the proof of
`S-prop:current-terms`, so that its derivative at `0` vanishes): in the regime, on every torus of
the chain, at every label `q` of `T^{(n+1)}`, every level `j ≤ n` and
every `w ∈ G`, `𝔣_{j+1}(Ad_w B') = 𝔣_{j+1}(B')` for `B'` near `0`.

The average over `T_p` commutes with `Ad_w` (`kerAverage_adField`); the configuration of the
level in the Landau gauge is covariant, `U^L_{j+1}(Ad_w B') = U^L_{j+1}(B')^w` near `0`
(`eventually_levelLandauConfig_adField`); and the terms of the current on the cosets
are invariant under the constant gauge transformations
(`ZeroCouplingSetting.levelBlochCurrentTerm_gauge_const`: the operators of the levels at `U^w` are
conjugate to those at `U` by `Ad_w`, which commutes with `T_p`, where the steps read means,
`eventually_stepTransportsGood_levelLandauConfig`; and the restrictions of
`log Z^{(j)}` to the blocks are invariant, `levelBlochLogNormalisation_gauge_const`, from the
general `levelBlochLogNormalisation_gauge`). -/
theorem windowLevelCurrentTerm_comp_adField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n)
        (w : G.carrier),
        P.windowLevelCurrentTerm n m q j hj ∘ adField G.lieInput_of_compactSpace _ w =ᶠ[𝓝 0]
          P.windowLevelCurrentTerm n m q j hj := by
  filter_upwards [eventually_levelLandauConfig_adField,
    eventually_isRealRegime_levelUnitData_levelLandauConfig] with P hA hR n m q j hj w
  have hk := (kerAverage (LieSpace G.lieInput_of_compactSpace) (P.levelTranslationHom n m j)
    (planeWave q)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hk.eventually (hA n m j hj w), hk.eventually (hR n m j hj),
    hk.eventually (P.eventually_stepTransportsGood_levelLandauConfig n m j hj)] with B hB hRB hSB
  rw [Function.comp_apply, windowLevelCurrentTerm, windowLevelCurrentTerm, kerAverage_adField, hB]
  exact Finset.sum_congr rfl fun O _ ↦ P.levelBlochCurrentTerm_gauge_const _ _ _ hj w hSB O
    (P.levelBlochLogNormalisation_gauge_const hj _ _ w hRB.hasMeanTransports O)

/-- **The polarisation of the term of the current, read on the level `j + 1`, vanishes on the
gradients** (Supplement `S-prop:current-total`, "The lift": "its polarisation has the symbol
`Π^{(j)}_𝒥`, which annihilates the pure gauge fields, by steps (e) and (f)" of the proof of
`S-prop:current-terms`; `S-lem:level-lift`(iv), the hypothesis `Π_j(dλ, ·) = 0`): in the regime,
for a simple group, on every torus of the chain, at every label `q`
of `T^{(n+1)}` and every level `j ≤ n`.

The proof is that of the bare level (`vanishesOnGradients_bareKerFunctional`): the Ward identity
for the subgroup `T_p` of the translations of `T^{(j+1)}`
(`vanishesOnGradients_of_isLocallyGaugeInvariantOn`).  The function is `F ∘ ⟨·⟩_p` for the coset
sum `F` of the terms of the current at `U^L_{j+1}`, which is locally gauge invariant on `T_p`
(`eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm`, from the covariance of `U^L_{j+1}`
under the gauge transformations of the level, `eventually_levelLandauConfig_logField_gauge`,
**sorried**); it is of class `C²` at `0` (`eventually_contDiffAt_windowLevelCurrentTerm`) and
invariant under the constant gauge transformations (`windowLevelCurrentTerm_comp_adField`). -/
theorem vanishesOnGradients_windowLevelCurrentTerm [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        VanishesOnGradients (P.windowLevelCurrentTerm n m q j hj) := by
  filter_upwards [eventually_contDiffAt_windowLevelCurrentTerm, windowLevelCurrentTerm_comp_adField,
    eventually_isLocallyGaugeInvariantOn_levelBlochCurrentTerm] with P hC hw hinv n m q j hj
  -- the function is the coset sum of the terms of the current, read on the averages over `T_p`
  set F : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace G.lieInput_of_compactSpace) → ℝ := fun B ↦
    ∑ O ∈ (planeWave q).nonzeroBlochPairs, P.levelBlochCurrentTerm n m
      (fun i ↦ (P.levelTranslationHom n m i).comp (AddMonoidHom.id _))
      (fun i ↦ (P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) (planeWave q)
      (P.levelLandauConfig n m j hj B) j O
  have hF : IsLocallyGaugeInvariantOn G.lieInput_of_compactSpace
      ((planeWave q).ker.map ((P.levelTranslationHom n m j).comp (AddMonoidHom.id _))) F :=
    IsLocallyGaugeInvariantOn.sum fun O _ ↦
      hinv n m j hj (AddMonoidHom.id _) (planeWave q) O
  have e : P.windowLevelCurrentTerm n m q j hj = F ∘ fieldMatrixMap _
      (translationAverage ((planeWave q).ker.map
        ((P.levelTranslationHom n m j).comp (AddMonoidHom.id _)))) := by
    funext B
    simp only [F, AddMonoidHom.comp_id]
    rfl
  have hC' := hC n m q j hj
  have hw' := hw n m q j hj
  rw [e] at hC' hw' ⊢
  exact vanishesOnGradients_of_isLocallyGaugeInvariantOn hsimple hF hC' hw'

/-- **The coefficients of the term of the current, read on the level `j + 1`, are translation
invariant** (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level decompose under
the translations of `T^{(k)}`", and `S-sec:symbols`, where the polarisation of a level is
represented by its symbol): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}` and every level `j ≤ n`, the function `𝔣_{j+1}` is
invariant near `0` under the translations of `T^{(j+1)}`.

The proof is that of the bare level (`isTranslationInvariantCoeff_bareKerFunctional`): the average
over `T_p` commutes with the translations (`kerAverage_fieldEquiv_translation`), the configuration
of the level commutes with them near `0` (`levelLandauConfig_translate`), and the terms of the
current on the cosets are invariant under the lifts of the translations of `T^{(j+1)}`
(`ZeroCouplingSetting.levelBlochCurrentTerm_liftTranslate`: the operators of the
levels at the moved configuration are conjugate to those at the configuration by translations
which commute with `T_p`; and the restrictions of `log Z^{(j)}` to the blocks are invariant,
`levelBlochLogNormalisation_liftTranslate`). -/
theorem isTranslationInvariantCoeff_windowLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        IsTranslationInvariantCoeff (P.windowLevelCurrentTerm n m q j hj) := by
  filter_upwards [levelLandauConfig_translate] with P hT n m q j hj
  refine .of_comp_translateBond fun a ↦ ?_
  have hk := (kerAverage (LieSpace G.lieInput_of_compactSpace) (P.levelTranslationHom n m j)
    (planeWave q)).continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hk.eventually (hT n m j hj a),
    hk.eventually (P.eventually_isGField_levelLandauConfig n m j hj)]
    with B hB hUB
  rw [← LatticeSymm.fieldEquiv_translation, Function.comp_apply, windowLevelCurrentTerm,
    windowLevelCurrentTerm, kerAverage_fieldEquiv_translation, hB]
  exact Finset.sum_congr rfl fun O _ ↦
    P.levelBlochCurrentTerm_liftTranslate _ _ _ hj a _ O
      (P.levelBlochLogNormalisation_liftTranslate hj _ _ a hUB O)

/-- **The term of the current, read on the level `j + 1`, is a function of the level which its
symbols read** (Supplement `S-prop:current-total`, "The lift", the hypotheses of
`S-lem:level-lift`(iv); `IsLevelFunction`): in the regime, for a simple group, on every torus of the
chain, at every label `q` of `T^{(n+1)}` and every level `j ≤ n`
(`eventually_contDiffAt_windowLevelCurrentTerm`, `windowLevelCurrentTerm_comp_adField`,
`vanishesOnGradients_windowLevelCurrentTerm`,
`isTranslationInvariantCoeff_windowLevelCurrentTerm`). -/
theorem isLevelFunction_windowLevelCurrentTerm [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) (hj : j ≤ n),
        IsLevelFunction (P.windowLevelCurrentTerm n m q j hj) := by
  filter_upwards [eventually_contDiffAt_windowLevelCurrentTerm, windowLevelCurrentTerm_comp_adField,
    vanishesOnGradients_windowLevelCurrentTerm hsimple,
    isTranslationInvariantCoeff_windowLevelCurrentTerm] with P hC hinv hgrad hT n m q j hj
  exact ⟨hC n m q j hj, hinv n m q j hj, hgrad n m q j hj, hT n m q j hj⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
