import CoreLean.WilsonLoop.Core.LevelOperatorsComplex
import CoreLean.WilsonLoop.Core.TorusCharacters
import CoreLean.WilsonLoop.Core.ChainTorusSides
import CoreLean.WilsonLoop.Core.HessianDifference
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel
import CoreLean.WilsonLoop.Core.HessianStencil
import CoreLean.WilsonLoop.Core.LevelOperatorsOne
import CoreLean.WilsonLoop.Core.StepStencil

/-!
# The fibres of the operators of the levels do not depend on the torus

Supplement `S-sec:symbols`, "Symbols": the Bloch fibres of the operators of the levels at `U = 1`
are "the infinite-volume symbols", read at the quasi-momenta of the torus.  On the tori `𝕋_m` of
the chain, with the fundamental charts of the cells of the top lattice (`towerChart`,
`towerBondChart`), whose cells do not depend on `m`, the fibre of such an operator at the plane wave
of a label `q` is, for `m` large, a function `s(p)` of the momentum `p = 2πq̃/N_m` of `q` alone
(`torusMomentum`), the same on all the tori: the operators are local, with kernels which do not
depend on the torus once it is larger than their range, and the fibre at `q` is the finite sum
`Σ_h K(h) e^{ip·h}` over the translations `h` of `T^{(n+1)}` within that range.

`HasFibreSymbol l c c' T s` says this of a family `T` of operators on the fields of a family of
tori `(ℤ/K_m)^d`, eventually along a filter `l`.  The fibres compose
(`IsIntertwiningMap.blochFibre_comp`), so the symbols of the operators which commute with the
translations do (`HasFibreSymbol.comp`); they add (`HasFibreSymbol.add`), and the identity has the
identity symbol (`HasFibreSymbol.id`).

The symbol comes from the kernel: `HasLimitKernel l c c' T κ` says that eventually the kernel of
`T m` in the charts (`Representation.chartKernel`) is `κ` at the representatives
`h̃ ∈ (-K_m/2, K_m/2]^d` of the translations, and a finitely supported limit kernel has the symbol
`Σ_k e^{ip·k} κ(k)` (`HasLimitKernel.hasFibreSymbol`, `kernelSymbol`), a continuous function of the
momentum (`continuous_kernelSymbol`).

A stencil, an operator `(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)` of finite range with
coefficients which do not depend on the torus (`stencilOp`), has a finitely supported limit kernel
in charts which are affine in integer coordinates (`exists_hasLimitKernel_stencilOp`,
`Core/TorusStencil.lean`), as the charts of the levels are
(`exists_hasLimitKernel_towerBondChart_stencilOp`; from the sites to the bonds,
`exists_hasLimitKernel_towerChart_stencilOp_comp_funLeft_snd`).

For the complex extensions of the operators of the levels at `U = 1`, `Q̃_j(1)`, `D̄_j(1)` and
`h(1)`, with the actions of the top lattice of the scope `TowerAction`, the locality is the input.
For `h(1)` it is that of the Hessian `𝐇(1)`: `h(1) = 𝐇(1)`, since the current vanishes at `U = 1`
(`chainGaugeInvariantHessian_one_eq_levelHessian`), and `𝐇(1) = ∂^T ∂` is a stencil
(`extend_levelHessian_one`).  `D̄_j(1)` is the gradient of the level, a stencil too
(`chainLevelGaugeAction_one`, `extend_covariantDerivative_one`).  `Q̃_j(1)`, from one level to
the next, is `L²` times the straight average: a stencil of the level `j` read at the sites `Ly`
of the level `j + 1` (`complexChainLevelStep_one`, `extend_levelStep_inBall_one`), and the
decimation `y ↦ Ly` maps the cells of the level `j + 1` into those of the level `j` in integer
coordinates (`exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp`).

## Main definitions

* `HasFibreSymbol l c c' T s`: eventually along `l`, the fibre of `T m` at the plane wave of every
  label `q` of the torus is `s` at the momentum of `q`.
* `kernelSymbol S κ`: the trigonometric polynomial `p ↦ Σ_{k ∈ S} e^{ip·k} κ(k)`.

## Main statements

* `HasFibreSymbol.id`, `HasFibreSymbol.comp`, `HasFibreSymbol.add`, `HasFibreSymbol.smul`.
* `HasLimitKernel.hasFibreSymbol`: a finitely supported limit kernel gives a fibre symbol;
  `continuous_kernelSymbol`.
* `ZeroCouplingSetting.exists_hasLimitKernel_towerBondChart_stencilOp`,
  `ZeroCouplingSetting.exists_hasLimitKernel_towerChart_stencilOp_comp_funLeft_snd`: a stencil on
  the bonds of a level, or from its sites to its bonds, has a finitely supported limit kernel
  (`exists_hasLimitKernel_stencilOp`).
* `ZeroCouplingSetting.exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp`: so does a
  stencil of a level read at the sites `Ly` of the next.
* `ZeroCouplingSetting.chainLevelGaugeAction_one`: `D̄_j(1)` is the gradient of the level.
* `ZeroCouplingSetting.complexChainLevelStep_one`: `Q̃_j(1)` is a decimated stencil.
* `ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelStep_one`, … : the complex
  extensions of `Q̃_j(1)`, `D̄_j(1)` and `h(1)` commute with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.chainGaugeInvariantHessian_one_eq_levelHessian`: `h(1) = 𝐇(1)`.
* `ZeroCouplingSetting.exists_hasLimitKernel_chainLevelStep_one`,
  `ZeroCouplingSetting.exists_hasLimitKernel_chainLevelGaugeAction_one`,
  `ZeroCouplingSetting.exists_hasLimitKernel_levelHessian_one`: `Q̃_j(1)`, `D̄_j(1)` and
  `𝐇(1)` are local, with the same kernel on the large tori; so is `h(1)`
  (`ZeroCouplingSetting.exists_hasLimitKernel_chainGaugeInvariantHessian_one`).
* `ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one`,
  `ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelGaugeAction_one`,
  `ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one`: so their fibres are
  eventually the symbols of kernels of finite range, which do not depend on the torus.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-lem:infinite-volume`, `S-prop:top-level`.
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Fibre symbols along a family of tori -/

section HasFibreSymbol

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' D'' V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {X Y Z : ι → Type*}
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]

variable (l) in
/-- **A family of operators on tori has the fibre symbol `s`** (Supplement `S-sec:symbols`,
"Symbols"): for the tori `(ℤ/K_m)^d` acting on `X m`, `Y m` with fundamental charts `c m`, `c' m`
whose cells `D`, `D'` do not depend on `m`, eventually along `l` the Bloch fibre of `T m` at the
plane wave of every label `q` is `s` at the momentum `2πq̃/K_m` of `q` (`torusMomentum`). -/
def HasFibreSymbol (c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m))
    (c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m))
    (T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W))
    (s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)) : Prop :=
  ∀ᶠ m in l, ∀ q : Fin d → ZMod (K m),
    blochFibre (c m) (c' m) (planeWave q) (T m) = s (torusMomentum q)

variable {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
  {c'' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D'' (Z m)}

variable (l c) in
/-- **The identity has the identity symbol.** -/
theorem HasFibreSymbol.id :
    HasFibreSymbol l c c (fun _ ↦ (LinearMap.id : (X _ → V) →ₗ[ℂ] (X _ → V)))
      fun _ ↦ LinearMap.id :=
  Eventually.of_forall fun _ _ ↦ blochFibre_id _ _

/-- **The symbol of a composite of operators commuting with the translations is the composite of
the symbols** (`IsIntertwiningMap.blochFibre_comp`). -/
theorem HasFibreSymbol.comp {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {T' : ∀ m, (Y m → W) →ₗ[ℂ] (Z m → U)} {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {s' : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D'' → U)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c' c'' T' s')
    (hT : ∀ᶠ m in l, (translation ℂ V (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W (Fin d → ZMod (K m)) (Y m)) (T m)) :
    HasFibreSymbol l c c'' (fun m ↦ T' m ∘ₗ T m) fun p ↦ s' p ∘ₗ s p := by
  filter_upwards [h, h', hT] with m hm hm' hTm q
  rw [hTm.blochFibre_comp, hm, hm']

/-- **Symbols add** (`blochFibre_add`). -/
theorem HasFibreSymbol.add {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c c' T' s') :
    HasFibreSymbol l c c' (fun m ↦ T m + T' m) fun p ↦ s p + s' p := by
  filter_upwards [h, h'] with m hm hm' q
  rw [blochFibre_add, hm, hm']

/-- **Symbols scale** (`blochFibre_smul`). -/
theorem HasFibreSymbol.smul {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (a : ℂ) : HasFibreSymbol l c c' (fun m ↦ a • T m) fun p ↦ a • s p := by
  filter_upwards [h] with m hm q
  rw [blochFibre_smul, hm]

end HasFibreSymbol

/-! ### Limit kernels -/

section LimitKernel

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [Fintype D] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, DecidableEq (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]

/-- **The symbol of a kernel on `ℤ^d` supported in `S`**: the trigonometric polynomial
`p ↦ Σ_{k ∈ S} e^{ip·k} κ(k)`, `κ(k)` the operator on the functions on the cells with the kernel
`κ k` (`cellOperator`).  It is the infinite-volume form of the symbols `Σ_x K(x) e^{ip·x̃}` of the
kernels on a torus of `Core/KernelSymbol.lean`, for a kernel of finite range between cells. -/
def kernelSymbol (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) : (D → V) →ₗ[ℂ] (D' → W) :=
  ∑ k ∈ S, Complex.exp (Complex.I * ∑ i, (p i * k i : ℝ)) • cellOperator (κ k)

/-- **The symbol of a finitely supported kernel is continuous**, for every topology on the
operators on the cells for which the addition and the scalar multiplication are continuous (for
instance that of a finite-dimensional space). -/
theorem continuous_kernelSymbol [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((D → V) →ₗ[ℂ] (D' → W))] [ContinuousSMul ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W) :
    Continuous (kernelSymbol S κ) := by
  unfold kernelSymbol
  fun_prop

/-- **A finitely supported limit kernel gives a fibre symbol**: if the tori grow and the limit
kernel `κ` vanishes off a finite set `S`, the fibres of `T` at the plane waves are eventually the
symbol `Σ_{k ∈ S} e^{ip·k} κ(k)` of `κ` at the momenta (`blochFibre_eq_sum`,
`planeWave_apply_eq_exp_torusMomentum`, `ZMod.sum_comp_valMinAbs_eq_sum`). -/
theorem HasLimitKernel.hasFibreSymbol {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W}
    (h : HasLimitKernel l c c' T κ) (hK : Tendsto K l atTop) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, κ k = 0) : HasFibreSymbol l c c' T (kernelSymbol S κ) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ k ∈ S, ∀ i, |k i| ≤ R :=
    ⟨S.sup fun k : Fin d → ℤ ↦ ∑ i, (k i).natAbs, fun k hk i ↦ by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k : Fin d → ℤ ↦ ∑ i, (k i).natAbs) hk)⟩
  filter_upwards [h, hK.eventually_ge_atTop (2 * R + 1)] with m hm hKm q
  rw [blochFibre_eq_sum, kernelSymbol]
  refine (Fintype.sum_congr _ _ fun a ↦ ?_).trans (ZMod.sum_comp_valMinAbs_eq_sum
    (f := fun k ↦ Complex.exp (Complex.I * ∑ i, (torusMomentum q i * k i : ℝ)) •
      cellOperator (κ k)) (fun k hk i ↦ ?_) fun k hk ↦ by simp [hS k hk])
  · rw [planeWave_apply_eq_exp_torusMomentum,
      show chartKernel (c m) (c' m) (T m) a = κ _ from funext₂ (hm a)]
  · have := hR k hk i
    have : (2 * R + 1 : ℤ) ≤ K m := by exact_mod_cast hKm
    linarith

end LimitKernel

/-! ### The operators of the levels at `U = 1` -/

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The sides of the top lattices of the chain grow. -/
theorem tendsto_chainScales_cellNum (n i : ℕ) :
    Tendsto (fun m ↦ (P.chainScales n m).cellNum i) atTop atTop :=
  Scales.tendsto_cellNum_torusChain i

/-! #### They commute with the translations of the top lattice -/

section Translations

variable {n m : ℕ}

/-- **The complex extension of `Q̃_j(1)` commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_extendHom_chainLevelStep_one` at `θ = id`), for the actions of the scope
`TowerAction`. -/
theorem isIntertwiningMap_translation_complexChainLevelStep_one {j : ℕ} (hj : j ≤ n) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m (j + 1))))
      (P.complexChainLevelStep n m 1 j) :=
  P.isIntertwiningMap_extendHom_chainLevelStep_one (AddMonoidHom.id _) hj

/-- **The complex extension of `D̄_j(1)` commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_extendHom_chainLevelGaugeAction_one` at `θ = id`). -/
theorem isIntertwiningMap_translation_complexChainLevelGaugeAction_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Site (P.levelSize n m j))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m j)))
      (P.complexChainLevelGaugeAction n m 1 j) :=
  P.isIntertwiningMap_extendHom_chainLevelGaugeAction_one (AddMonoidHom.id _) hj

/-- **The complex extension of `h(1)` commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_extend_chainGaugeInvariantHessian_one` at `θ = id`). -/
theorem isIntertwiningMap_translation_complexChainGaugeInvariantHessian_one :
    (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).IsIntertwiningMap
      (translation ℂ (G.lieCSubmodule G.lieInput_of_compactSpace)
        (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0)))
      (P.complexChainGaugeInvariantHessian n m 1) :=
  P.isIntertwiningMap_extend_chainGaugeInvariantHessian_one (AddMonoidHom.id _)

end Translations

/-! #### Their kernels do not depend on the torus -/

/-- **At `U = 1` the complex extension of the step of the chain is a decimated stencil**: the
stencil of the shifts `stepShift` and the coefficients `stepCoeff` on the level `j`, read at the
bonds `(Ly, μ)` of the level `j + 1` (`extend_levelStep_inBall_one`). -/
theorem complexChainLevelStep_one {j : ℕ} (hj : j ≤ n + 1) (m : ℕ) :
    P.complexChainLevelStep n m 1 j =
      LinearMap.funLeft ℂ _ (Prod.map id (MultiscaleAverages.up (P.chainScales n m).blockRadius
        (P.chainScales n m).mT (P.chainScales n m).k j)) ∘ₗ
        scalarStencilOp ℂ (fun p σ ↦ (MultiscaleAverages.stepShift (P.chainScales n m).blockRadius
          p σ : ZMod (P.levelSize n m j))) (MultiscaleAverages.stepCoeff _) := by
  rw [complexChainLevelStep, chainLevelStep, towerConfig, Config.cast_one]
  exact extend_levelStep_inBall_one _ _ (P.le_chainScales_k m hj)

/-- **A stencil of a level read at the sites `Ly` of the next has a limit kernel of finite
range**, from the bonds of the level `j` to those of the level `j + 1 ≤ n + 1`
(`towerBondChart`): the decimation `y ↦ Ly` sends the point `o(t)` of a cell of the level
`j + 1` to the point `L o(t)` of the level `j` (`MultiscaleAverages.up_intCast`), and the kernel is
that of a decimated stencil (`exists_hasLimitKernel_funLeft_comp_stencilOp`). -/
theorem exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp (n j : ℕ) (hj : j ≤ n)
    {Q V W : Type*} [Fintype Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : Q → Fin 4 → ℤ) (A : Q → Fin 4 → Fin 4 → V →ₗ[ℂ] W) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ LinearMap.funLeft ℂ W (Prod.map id (MultiscaleAverages.up
          (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j)) ∘ₗ
          stencilOp (fun q μ ↦ (v q μ : ZMod (P.levelSize n m j))) A) κ := by
  refine exists_hasLimitKernel_funLeft_comp_stencilOp (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (by omega))
    (fun m ↦ P.towerChart_isAffineIntChart n m j (by omega))
    (c' := fun m ↦ P.towerBondChart n m (j + 1) (by omega)) _ (π := Prod.fst)
    (o' := fun b ν ↦ L * blockOffset _ (b.2 ν)) (fun m b ↦ ?_) (Set.finite_range _) v A
  rw [towerBondChart, FundamentalChart.prodSnd_equiv_apply,
    (P.towerChart_isAffineIntChart n m (j + 1) (by omega)).equiv_zero, Prod.map_apply,
    MultiscaleAverages.up_intCast (by rw [chainScales_k]; omega),
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  rfl

/-- **The step `Q̃_j(1)` is local, with the same kernel on all the large tori** (Supplement
`S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol").  Along the chain, the kernel of the
complex extension of `Q̃_j(1)` from the bonds of the level `j` to those of the level `j + 1`, read
on the cells of `T^{(n+1)}` (`towerBondChart`), is eventually that of one operator on the infinite
lattice, with finite range.

At `U = 1` the averaged configurations are `M^i(1) = 1`, and the step is `L²` times the straight
average over the centred blocks of side `L` (Supplement `S-sec:symbols`, (iii); Core
`prop:momentum-space`(i)); the parameter `P.r` is the radius of the logarithm (`Average.logU`),
which does not enter at `U = 1`.  So the kernel couples a bond `(y, μ)` of the level `j + 1` only
with the bonds `(x + t e_μ, μ)` of the level `j`, `x` in the block of side `L` centred at the
site `L y` of the level `j` and `0 ≤ t < L`: within `3(L - 1)/2` sites of `L y` along `e_μ` and
`(L - 1)/2` across, in a geometry which does not depend on the torus once its side exceeds that
range. -/
theorem exists_hasLimitKernel_chainLevelStep_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.complexChainLevelStep n m 1 j) κ := by
  simp only [P.complexChainLevelStep_one (show j ≤ n + 1 by omega)]
  -- the radius of the blocks is `(L - 1)/2` on every torus of the chain
  exact P.exists_hasLimitKernel_towerBondChart_funLeft_up_comp_stencilOp n j hj
    (MultiscaleAverages.stepShift ((L - 1) / 2))
    fun p μ' μ ↦ MultiscaleAverages.stepCoeff ((L - 1) / 2) p μ' μ • LinearMap.id

/-- **A stencil from the sites to the bonds of a level has a limit kernel of finite range**, in the
charts of the sites and of the bonds of the level (`towerChart`, `towerBondChart`): the stencil
acts on the fields `Unit × Site` with one component, read on the fields on the sites
(`HasLimitKernel.comp_funLeft_snd`, `exists_hasLimitKernel_stencilOp`). -/
theorem exists_hasLimitKernel_towerChart_stencilOp_comp_funLeft_snd (n j : ℕ) (hj : j ≤ n + 1)
    {Q V W : Type*} [Fintype Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : Q → Fin 4 → ℤ) (A : Q → Fin 4 → Unit → V →ₗ[ℂ] W) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ stencilOp (fun q μ ↦ (v q μ : ZMod (P.levelSize n m j))) A ∘ₗ
          LinearMap.funLeft ℂ V Prod.snd) κ := by
  obtain ⟨S, κ, hS, hκ⟩ := exists_hasLimitKernel_stencilOp
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj) v A
  exact ⟨S, _, fun k hk ↦ funext₂ fun _ _ ↦ by rw [hS k hk]; rfl, hκ.comp_funLeft_snd⟩

/-- **At `U = 1` the coarse gauge action of the level `j` is the gradient** of the `𝔤`-valued
`0`-forms of the level, at its spacing `L^j` (Supplement `S-eq:linear-setting`; Core
`prop:momentum-space`(i), `def:differences`(v)): the averaged configuration `M^j(1) = 1` is trivial
(`levelGaugeAction_inBall_one`). -/
theorem chainLevelGaugeAction_one {n j : ℕ} (hj : j ≤ n + 1) (m : ℕ) :
    P.chainLevelGaugeAction n m 1 j =
      covariantDerivative G.lieInput_of_compactSpace (((L : ℝ) ^ j : ℝ) : ℂ) 1 := by
  rw [chainLevelGaugeAction, towerConfig, Config.cast_one,
    levelGaugeAction_inBall_one _ _ (P.le_chainScales_k m hj),
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  push_cast
  rfl

/-- **The coarse gauge action `D̄_j(1)` is local, with the same kernel on all the large tori**
(Supplement `S-sec:symbols`, "Symbols"), from the sites to the bonds of the level `j ≤ n + 1`
(`towerChart`, `towerBondChart`): at `U = 1` it is the gradient `∂` of the `0`-forms of the level
at its spacing `L^j` (`chainLevelGaugeAction_one`), a stencil (`extend_covariantDerivative_one`),
which couples a site only with its nearest neighbours. -/
theorem exists_hasLimitKernel_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.complexChainLevelGaugeAction n m 1 j) κ := by
  simp only [complexChainLevelGaugeAction, P.chainLevelGaugeAction_one hj,
    extend_covariantDerivative_one]
  exact P.exists_hasLimitKernel_towerChart_stencilOp_comp_funLeft_snd n j hj _ _

/-- **At `U = 1` the gauge invariant Hessian of the chain is the Hessian**: `h(1) = 𝐇(1)`
(`gaugeInvariantHessian_one`), on the fine lattice of the tower. -/
theorem chainGaugeInvariantHessian_one_eq_levelHessian (n m : ℕ) :
    P.chainGaugeInvariantHessian n m 1 = levelHessian G.lieInput_of_compactSpace 1 := by
  rw [chainGaugeInvariantHessian, towerConfig, Config.cast_one, gaugeInvariantHessian_one]

/-- **A stencil on the bonds of a level has a limit kernel of finite range**, in the charts of the
bonds of the level (`towerBondChart`; `towerChart_isAffineIntChart`,
`exists_hasLimitKernel_stencilOp`). -/
theorem exists_hasLimitKernel_towerBondChart_stencilOp (n j : ℕ) (hj : j ≤ n + 1) {Q V W : Type*}
    [Fintype Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : Q → Fin 4 → ℤ) (A : Q → Fin 4 → Fin 4 → V →ₗ[ℂ] W) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ stencilOp (fun q μ ↦ (v q μ : ZMod (P.levelSize n m j))) A) κ :=
  exists_hasLimitKernel_stencilOp (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj) v A

/-- **The Hessian `𝐇(1)` is local, with the same kernel on all the large tori** (Supplement
`S-sec:symbols`, "Symbols"), on the bonds of the fine lattice (`towerBondChart` at the level `0`):
`𝐇(1) = ∂^T ∂` couples a bond only with the bonds of the plaquettes through it. -/
theorem exists_hasLimitKernel_levelHessian_one (n : ℕ) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extend
          (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)))) κ := by
  simp only [extend_levelHessian_one]
  exact P.exists_hasLimitKernel_towerBondChart_stencilOp n 0 (Nat.zero_le _) hessShift _

/-- **The gauge invariant Hessian `h(1)` is local, with the same kernel on all the large tori**
(Supplement `S-sec:symbols`, "Symbols"): `h(1) = 𝐇(1)`, because the difference `K(U, j)` is linear
in `j` and the current `J(1) = 0` vanishes, so that the projection `Π_D` drops out
(`chainGaugeInvariantHessian_one_eq_levelHessian`); and `𝐇(1)` is local
(`exists_hasLimitKernel_levelHessian_one`). -/
theorem exists_hasLimitKernel_chainGaugeInvariantHessian_one (n : ℕ) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasLimitKernel atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) κ := by
  simpa only [complexChainGaugeInvariantHessian, chainGaugeInvariantHessian_one_eq_levelHessian]
    using P.exists_hasLimitKernel_levelHessian_one n

/-! #### So their fibres do not depend on the torus -/

/-- **The fibres of the step `Q̃_j(1)` do not depend on the torus** (Supplement `S-sec:symbols`,
"Symbols": the fibres at `U = 1` are the infinite-volume symbols): along the chain, the fibre of
the complex extension of `Q̃_j(1)` at the plane wave of a label `q`, read on the cells of
`T^{(n+1)}`, is eventually the symbol `Σ_{k ∈ S} e^{ip·k} κ(k)` of a kernel `κ` of finite range at
the momentum `p` of `q` (`exists_hasLimitKernel_chainLevelStep_one`,
`HasLimitKernel.hasFibreSymbol`), a continuous function of `p` (`continuous_kernelSymbol`). -/
theorem exists_hasFibreSymbol_chainLevelStep_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.complexChainLevelStep n m 1 j) (kernelSymbol S κ) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasLimitKernel_chainLevelStep_one n j hj
  exact ⟨S, κ, hS, h.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS⟩

/-- **The fibres of the coarse gauge action `D̄_j(1)` do not depend on the torus** (Supplement
`S-sec:symbols`, "Symbols"), as in `exists_hasFibreSymbol_chainLevelStep_one`. -/
theorem exists_hasFibreSymbol_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ P.complexChainLevelGaugeAction n m 1 j) (kernelSymbol S κ) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasLimitKernel_chainLevelGaugeAction_one n j hj
  exact ⟨S, κ, hS, h.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS⟩

/-- **The fibres of the gauge invariant Hessian `h(1)` do not depend on the torus** (Supplement
`S-sec:symbols`, "Symbols"), as in `exists_hasFibreSymbol_chainLevelStep_one`. -/
theorem exists_hasFibreSymbol_chainGaugeInvariantHessian_one (n : ℕ) :
    ∃ (S : Finset (Fin 4 → ℤ)) (κ : (Fin 4 → ℤ) → _), (∀ k ∉ S, κ k = 0) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) (kernelSymbol S κ) := by
  obtain ⟨S, κ, hS, h⟩ := P.exists_hasLimitKernel_chainGaugeInvariantHessian_one n
  exact ⟨S, κ, hS, h.hasFibreSymbol (P.tendsto_chainScales_cellNum n (n + 1)) hS⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
