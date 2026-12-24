module

public import CoreLean.WilsonLoop.Core.CurrentTermSplit
public import CoreLean.WilsonLoop.Core.GaugeParameterOne
public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.HessianDifferenceOne
public import CoreLean.WilsonLoop.Core.OneLoopLipschitz
public import CoreLean.WilsonLoop.Core.CurrentTermDeterminant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

@[expose] public section

/-!
# The split of the term of the current through the determinant of the step

Supplement `S-prop:current-terms`, steps (b)–(c) of its proof, on the tori of the chain.  On the
torus `𝕋_m` of the chain for the step `n + 1`, at the level `j ≤ n`, the determinant of the step
with an independent real current `c` on the Bloch block `O` of a coset `𝒪 ≠ ℤp` is `𝓕_𝒪(U, c)`
(`levelCurrentLogDet`), with the gradient `Θ_𝒪(U)` and the second derivative `𝓕_{jj,𝒪}` at
`U = 1` along the currents invariant under `T_p` (`levelCurrentGradient`, `levelCurrentHessian`,
in `Core/LevelCurrents.lean`).  Read on the fields of the cosets of `p`, at `U(B)`:

* (b) on each coset `𝒪 ≠ ℤp` the term of the current is `𝓕_𝒪(U(B), J(U(B)))` up to a constant
  (`S-eq:current-term-determinant`, `eventually_levelBlochCurrentTerm_eq_levelCurrentLogDet_add`),
  hence the term summed over the cosets is `Σ_{𝒪 ≠ ℤp} 𝓕_𝒪(U(B), J(U(B)))` up to a constant
  (`eventually_windowCurrentTerm_eq_windowCurrentLogDet_add`);
* (c) the polarisation of `Σ_𝒪 𝓕_𝒪(U(B), J(U(B)))` is that of the vertex
  `B ↦ Σ_𝒪 ⟨j₁ B, Θ_𝒪(U(B))⟩` (`windowCurrentVertex`), whose second-order part is
  `⟨j₁, Θ₁ B⟩`, plus that of the loop `B ↦ ½ Σ_𝒪 𝓕_{jj,𝒪}[j₁ B, j₁ B]` (`windowCurrentLoop`),
  plus that of `B ↦ Σ_𝒪 ⟨J(U(B)), Θ_𝒪(1)⟩` (`windowCurrentDrift`, the term `⟨j₂, Θ(1)⟩`), with
  the leg `j₁ = ∂_B J(U(B))|_{B=0}` (`windowCurrentLeg`)
  (`eventually_polarisation_windowCurrentLogDet`, from the expansion of the second order along a
  slice, `fderiv_fderiv_comp_prodMk_eq_of_apply_zero`, the analyticity of `𝓕_𝒪(U(B), c)` along the
  invariant currents and of `J(U(B))`, and the invariance of `J(U(B))`); `Θ_𝒪(1) = 0`
  (`levelCurrentGradient_one`); and the leg is `j₁ = 𝐇(1) A₁` with the linearisation `A₁` of
  `U(B)` (`eventually_windowCurrentLeg_eq_hessLin`);
* (c)–(e) the limit along the chain of the coset sums of the symbols of the vertex and the loop
  (`currentStepSymbol`) has a split along the symbol of the minimal form
  (`exists_currentPolarisationSplit_currentStepSymbol`).

With these, the symbol of the term of the current is `currentStepSymbol`
(`eventually_currentTermSymbol_eq_currentStepSymbol`), and the split of
`exists_currentPolarisationSplit` is that of `currentStepSymbol`.

## Main definitions

* `ZeroCouplingSetting.windowCurrentLogDet`: `Σ_{𝒪 ≠ ℤp} 𝓕_𝒪(U(B), J(U(B)))`;
  `windowLevelCurrent`: `J(U(B))` as an invariant current.
* `ZeroCouplingSetting.windowCurrentLeg`, `windowCurrentVertex`, `windowCurrentLoop`,
  `windowCurrentDrift`: the leg `j₁` and the three parts of step (c); `windowLinearisation`: the
  linearisation `A₁` of `U(B)`.
* `ZeroCouplingSetting.currentStepSymbol`: the limit of the coset sums of the symbols of the
  vertex and the loop.

## Main statements

* `ZeroCouplingSetting.eventually_levelBlochCurrentTerm_eq_levelCurrentLogDet_add`:
  `S-eq:current-term-determinant` on a coset, from the open parts of step (b) in
  `Core/CurrentTermDeterminant.lean`.
* `ZeroCouplingSetting.eventually_windowCurrentTerm_eq_windowCurrentLogDet_add`: its sum over the
  cosets.
* `ZeroCouplingSetting.eventually_windowCurrentLeg_eq_hessLin`: `j₁ = 𝐇(1) A₁`; **sorried**.
* `ZeroCouplingSetting.eventually_analyticAt_levelCurrentLogDet_windowConfig`,
  `eventually_analyticAt_levelCurrent_windowConfig`: `𝓕_𝒪(U(B), c)`, along the invariant currents,
  and `J(U(B))` are real analytic at `0`; **sorried**.
* `ZeroCouplingSetting.eventually_coe_windowLevelCurrent`: near `B = 0`, `J(U(B))` is invariant.
* `ZeroCouplingSetting.eventually_polarisation_windowCurrentLogDet`: step (c), the expansion of
  the second order.
* `ZeroCouplingSetting.exists_currentPolarisationSplit_currentStepSymbol`: steps (c)–(e), the leg
  `S-eq:current-leg` and the bounds of the vertex and the loop; **sorried**.
* `ZeroCouplingSetting.eventually_currentTermSymbol_eq_currentStepSymbol`: the symbol of the term
  of the current is `currentStepSymbol`.

## Implementation notes

* **The currents are real and invariant.**  They live in the `ℓ²` space of the `𝔤`-valued
  `1`-forms of the fine lattice of the level (`LieSpace.L2`), as in `Core/CurrentDeterminant.lean`,
  and the expansion in `c` is along the subspace of the currents invariant under `T_p`, on which
  the source's `𝓕` lives (`X_𝒪`) and is analytic.  The slice `B ↦ J(U(B))` is taken through its
  orthogonal projection onto that subspace (`windowLevelCurrent`), which is `J(U(B))` near `B = 0`.
* **The step (c) is stated through functions of `B`**, whose polarisations are the parts of the
  second order of the source: the vertex `⟨j₁ B, Θ(U(B))⟩` has the polarisation
  `2 ⟨j₁ B, Θ₁ B⟩`, since `j₁` is linear, and the loop and the drift are those of the source.  The
  symbols are the symbols at the plane waves (`planeWaveSymbol`), as for `currentWindowSymbol`.
* **The split of the steps (c)–(e) is still existential** in its vertices and loop
  (`CurrentPolarisationSplit`); what is named is the symbol which it splits, that of the vertex and
  the loop of `𝓕`.  The source's `τ = Q_{j+1} Θ₁` and `R̃ = Q_{j+1} 𝓕_{jj} Q_{j+1}^T` come with the
  second equality `j₁ = Q_{j+1}^T Δ_{j+1} B` of `S-eq:current-leg`, which is not yet stated for
  `windowCurrentLeg`.
* **`K(U, j)` along the leg.**  `𝓕` is built with the symmetric `K(U, j)` of `stepUnitForm`.  At
  `U = 1` the antisymmetric part of the source's form vanishes on the currents `𝐇(1) A₁`
  (`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`, in
  `Core/HessianDifferenceOne.lean`), so that `𝓕_{jj}[j₁, j₁]` is the source's as soon as the leg is
  such a current, which is `eventually_windowCurrentLeg_eq_hessLin` (sorried).

## References

* Supplement `S-prop:current-terms` (steps (b)–(e) of its proof),
  `S-eq:current-term-determinant`, `S-eq:current-leg`, `S-eq:current-polarisation-split`.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The parts of step (c) on the fields of the cosets -/

/-- **`Σ_{𝒪 ≠ ℤp} 𝓕_𝒪(U(B), J(U(B)))`** (Supplement `S-eq:current-term-determinant`, summed over the
cosets `𝒪 ≠ ℤp` as `windowCurrentTerm`), at the level `j ≤ n`. -/
def windowCurrentLogDet (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
      (P.windowConfig n m q B) (P.levelCurrent n m j hj (P.windowConfig n m q B))

/-- **The current `J(U(B))` as an invariant current**: its orthogonal projection onto the currents
invariant under `T_p`, which is `J(U(B))` for `B` near `0`
(`eventually_coe_windowLevelCurrent`). -/
def windowLevelCurrent (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.invariantLevelCurrents n m j hj q :=
  (P.invariantLevelCurrents n m j hj q).orthogonalProjectionOnto
    (P.levelCurrent n m j hj (P.windowConfig n m q B))

/-- **The leg `j₁`** (Supplement `S-prop:current-terms`(c):
`J(U_{k+1}(e^{iB})) = j₁(B) + j₂(B) + ⋯`): the derivative at `B = 0` of the current `J(U(B))` of
the level, an invariant current. -/
def windowCurrentLeg (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      P.invariantLevelCurrents n m j hj q :=
  fderiv ℝ (P.windowLevelCurrent n m j hj q) 0

/-- **The linearisation `A₁` of `U(B)`** on the fine lattice of the level `j` (Supplement
`S-prop:current-terms`(c): "the linearisation `A₁` of `U_{k+1}(e^{iB})`"): in the chart
`U = e^{iηA}` about `U(0) = 1`, `A₁ B = (iη)⁻¹ ∂_B U(B)|_{B=0}`, with `η = a₀` the spacing of the
fine lattice. -/
def windowLinearisation (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj)) :=
  fun μ x ↦ (Complex.I * PairConcrete.aC (P.levelSeq n m j hj))⁻¹ •
    fderiv ℝ (fun B' ↦ (((P.levelUnitData n m j hj (P.windowConfig n m q B')).U μ x :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) 0 B

/-- **The vertex** (Supplement `S-prop:current-terms`(c), the term `⟨j₁, Θ₁ B⟩`):
`B ↦ Σ_{𝒪 ≠ ℤp} ⟨j₁ B, Θ_𝒪(U(B))⟩`, whose polarisation at `0` is `2 ⟨j₁ B, Θ₁ B⟩` (symmetrised),
`j₁` being linear. -/
def windowCurrentVertex (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelCurrentPairing n m j hj (P.windowCurrentLeg n m j hj q B)
      (P.levelCurrentGradient n m j hj q O (P.windowConfig n m q B))

/-- **The loop** (Supplement `S-prop:current-terms`(c), the term `½ 𝓕_{jj}[j₁, j₁]`):
`B ↦ ½ Σ_{𝒪 ≠ ℤp} 𝓕_{jj,𝒪}[j₁ B, j₁ B]`. -/
def windowCurrentLoop (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  2⁻¹ * ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelCurrentHessian n m j hj q O (P.windowCurrentLeg n m j hj q B)
      (P.windowCurrentLeg n m j hj q B)

/-- **The drift** (Supplement `S-prop:current-terms`(c), the term `⟨j₂, Θ(1)⟩`):
`B ↦ Σ_{𝒪 ≠ ℤp} ⟨J(U(B)), Θ_𝒪(1)⟩`, which vanishes with `Θ(1)` (`levelCurrentGradient_one`). -/
def windowCurrentDrift (n m j : ℕ) (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelCurrentPairing n m j hj (P.windowLevelCurrent n m j hj q B)
      (P.levelCurrentGradient n m j hj q O 1)

/-! ### The symbol of the vertex and the loop -/

/-- **The coset sum of the vertex and the loop of the level `j` on the torus `𝕋_m`, at the momentum
`θ`** (Supplement `S-prop:current-terms`(c), read as `currentWindowSymbol`): the symbol of the sum
of `windowCurrentVertex` and `windowCurrentLoop` at the plane wave of the label of momentum `θ` of
`T^{(j+1)}`; `0` at the momenta of no label and at `θ ≡ 0`. -/
def currentStepWindowSymbol (j m : ℕ) (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ if q = 0 then 0 else planeWaveSymbol
    (fun B ↦ P.windowCurrentVertex j m j le_rfl q B + P.windowCurrentLoop j m j le_rfl q B) q) θ

/-- **The symbol of the vertex and the loop of the level `j`** (Supplement
`S-prop:current-terms`(c): the symbol of `B ↦ ⟨Δ_{j+1} B, τ B⟩ + ½ ⟨Δ_{j+1} B, R̃ Δ_{j+1} B⟩`):
the limit along the chain of the coset sums `currentStepWindowSymbol`. -/
def currentStepSymbol (j : ℕ) (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  limUnder atTop fun m ↦ P.currentStepWindowSymbol j m θ

/-! ### Step (b): the term of the current as a determinant -/

/-- **The term of the current is the determinant of the step, up to a constant, on each coset**
(Supplement `S-prop:current-terms`(b), `S-eq:current-term-determinant`: "on each coset
`𝒪 ≠ ℤp`, `𝒥^{(k)}(U) = 𝓕(U, J(U)) + const`"): in the regime, on every torus of the chain which
admits the step `n + 1`, at every level `j ≤ n`, every label `q` of `T^{(n+1)}` and every coset
`𝒪 ≠ ℤp` of `q`, the term `𝒥^{(j)}_𝒪(U(B))` of the current (`levelBlochCurrentTerm`) is
`𝓕_𝒪(U(B), J(U(B)))` plus a constant, near `B = 0`.

The term of the current is `log Z_𝒪 - log Z_𝒪[h]` at the field `U(B)`, fixed by `T_p`
(`eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor`), and
`log Z_𝒪(U) = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, J(U))`
(`UnitFormData.blochLogNormalisation_eq_add_currentLogDet`), at the configuration `U(B)` with
values in `G` (`eventually_isGField_levelLandauConfig`), where the inverses of the step exist
(`eventually_landauInvertible_levelUnitData_chainLandauConfig`), `Γ` is positive definite
(`eventually_isRealRegime_levelUnitData_chainLandauConfig`) and so is the form of the step at the
current `0` on the block (`eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig`);
and `log Z_𝒪[Δ^{(k)}(U, 0)]` is `log Z_𝒪[h]` up to a constant
(`eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor`: the argument of
`S-lem:top-representation` and the Faddeev–Popov determinant of the axial slice). -/
theorem eventually_levelBlochCurrentTerm_eq_levelCurrentLogDet_add [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs, ∃ c : ℝ,
            (fun B ↦ P.levelBlochCurrentTerm n m (P.levelTranslationHom n m)
              (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O) =ᶠ[𝓝 0]
              fun B ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
                (P.windowConfig n m q B) (P.levelCurrent n m j hj (P.windowConfig n m q B)) +
                  c := by
  filter_upwards [eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor,
    eventuallyConst_levelStepBlochLogNormalisation_sub_log_levelBlochOneLoopFactor,
    eventually_isBlochPosDef_stepGamma_zero_levelUnitData_windowConfig,
    eventually_landauInvertible_levelUnitData_chainLandauConfig,
    eventually_isRealRegime_levelUnitData_chainLandauConfig, eventually_isGField_levelLandauConfig]
    with P hT hc hpos hL hR hU n m hm j hj q O hO
  obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.1 (hc n m hm j hj q O hO)
  refine ⟨c, ?_⟩
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  filter_upwards [ht.eventually (hT n m hm), hc, hpos n m hm j hj q O hO,
    ht.eventually (hL n m hm i), ht.eventually (hR n m hm i), ht.eventually (hU n m hm n le_rfl)]
    with B hTB hcB hposB hLB hRB hUB
  -- the term of the current is `log Z_𝒪 - log Z_𝒪[h]` on the coset, `U(B)` being fixed by `T_p`
  have e : P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q) (P.windowConfig n m q B) j O =
      P.levelBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
        (P.windowConfig n m q B) O - Real.log (P.levelBlochOneLoopFactor n m
          (P.towerTranslationHom n m) (planeWave q) (P.windowConfig n m q B) j O) :=
    hTB (AddMonoidHom.id _) (planeWave q)
      (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj
  -- `log Z_𝒪 = log Z_𝒪[Δ(U, 0)] + 𝓕_𝒪(U, J(U))`, the forms being positive definite
  have hd : P.levelBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
      (P.windowConfig n m q B) O =
      P.levelStepBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
        (P.windowConfig n m q B) O +
      P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
        (P.windowConfig n m q B) (P.levelCurrent n m j hj (P.windowConfig n m q B)) :=
    UnitFormData.blochLogNormalisation_eq_add_currentLogDet
      (P.levelUnitData_U_mem_complexified hj hUB) (P.levelUnitData_J n m j hj _) hLB
      (P.valForm1L2_levelCurrent hj hUB)
      (fun _ _ hv ↦ UnitFormData.inner_starGamma_pos hRB.posDef hv) hposB
  rw [e, hd, ← hcB]
  ring

/-- **`S-eq:current-term-determinant` summed over the cosets**: in the regime, on every torus of
the chain which admits the step `n + 1`, at every level `j ≤ n` and every label `q`, the term of
the current read on the fields of the cosets of `q` (`windowCurrentTerm`) is
`Σ_{𝒪 ≠ ℤp} 𝓕_𝒪(U(B), J(U(B)))` (`windowCurrentLogDet`) plus a constant, near `B = 0`
(`eventually_levelBlochCurrentTerm_eq_levelCurrentLogDet_add`). -/
theorem eventually_windowCurrentTerm_eq_windowCurrentLogDet_add [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))), ∃ c : ℝ,
          P.windowCurrentTerm n m q j =ᶠ[𝓝 0] fun B ↦ P.windowCurrentLogDet n m j hj q B + c := by
  filter_upwards [eventually_levelBlochCurrentTerm_eq_levelCurrentLogDet_add]
    with P hP n m hm j hj q
  choose! c hc using hP n m hm j hj q
  refine ⟨∑ O ∈ (planeWave q).nonzeroBlochPairs, c O, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hc] with B hB
  simp only [windowCurrentTerm, windowCurrentLogDet, ← sum_add_distrib]
  exact sum_congr rfl hB

/-! ### Step (c): the part of the second order -/

/-- **The leg is `j₁ = 𝐇(1) A₁`** (Supplement `S-prop:current-terms`(c), on the way to
`S-eq:current-leg`: "`j₁ = 𝐇(1)A₁`", since `∂J(1)[A₁] = 𝐇(1)A₁`): in the regime, at every level
`j ≤ n` on every torus of the chain, the leg `j₁ = ∂_B J(U(B))|_{B=0}` (`windowCurrentLeg`) is the
projection onto `𝔤` of `𝐇(1) A₁` (`hessLin` at `U = 1`), with `A₁` the linearisation of `U(B)`
(`windowLinearisation`).  Along such currents the antisymmetric part of the source's form of
`K(1, j)` vanishes (`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`).  The second
equality of the source, `j₁ = Q_{j+1}^T Δ_{j+1} B`, is not yet stated. -/
theorem eventually_windowCurrentLeg_eq_hessLin [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1)))
      (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace),
        (P.windowCurrentLeg n m j hj q B : P.LevelCurrents n m j hj) =
          LieSpace.projForm1L2 _ _ (hessLin (PairConcrete.aC (P.levelSeq n m j hj))
            G.lieInput_of_compactSpace (PairConcrete.aC_ne _) 1
            (P.windowLinearisation n m j hj q B)) := by
  have _ := @eventually_analyticAt_chainLandauConfig
  sorry

/-- **`𝓕_𝒪(U(B), c)` is real analytic in `(B, c)` at `(0, 0)` along the invariant currents**
(Supplement `S-prop:current-terms`(c): "On `X_𝒪`, `𝓕` is real-analytic in `(t, j)` near `(0, 0)`,
because the minimum in (b) is a Schur complement of a form which is positive on `ker Q` at
`(1, 0)`, where it is `G(1)⁻¹`, and `𝒫^*Δ^{(k)}(1, 0)𝒫 = C^{(k)}(1)⁻¹` is invertible";
`S-lem:coercive-step`): in the regime, on every torus of the chain which admits the step `n + 1`,
at every level `j ≤ n`, every label `q` and every coset `𝒪 ≠ ℤp` of `q`, for the currents `c`
invariant under `T_p` (`invariantLevelCurrents`).

The currents are restricted as in the source, where `𝓕` lives on the coset `X_𝒪`: along them the
operators of the step commute with `T_p`, and the block of `𝒪` sees only the blocks of `𝒪` of the
inverses, which are invertible near `(1, 0)`.  Along the other currents the block of `ℤp` of the
gauge parameter `φ(U)`, of order `|B|⁻¹` near `B = 0`, enters, and `𝓕` need not be analytic. -/
theorem eventually_analyticAt_levelCurrentLogDet_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ (P : ZeroCouplingSetting G L) in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ O ∈ (planeWave q).nonzeroBlochPairs,
            AnalyticAt ℝ (fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
                LieSpace G.lieInput_of_compactSpace) × P.invariantLevelCurrents n m j hj q ↦
              P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j) (planeWave q) O
                (P.windowConfig n m q p.1) p.2) 0 := by
  have _ := @eventually_analyticAt_chainLandauConfig
  have _ := @eventually_landauInvertible_levelUnitData_chainLandauConfig
  sorry

/-- **`J(U(B))` is real analytic in `B` at `0`** (Supplement `S-prop:current-terms`(c): "Expand
`J(U_{k+1}(e^{iB})) = j₁(B) + j₂(B) + ⋯`"): in the regime, at every level `j ≤ n` on every torus
of the chain.  The current is a real analytic function of the entries of the configuration, and
`U(B)` is real analytic in `B` at `0` (`eventually_analyticAt_chainLandauConfig`). -/
theorem eventually_analyticAt_levelCurrent_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1))),
        AnalyticAt ℝ (fun B ↦ P.levelCurrent n m j hj (P.windowConfig n m q B)) 0 := by
  have _ := @eventually_analyticAt_chainLandauConfig
  sorry

/-- **Near `B = 0` the projected current is `J(U(B))`**, the currents of the levels at `U(B)`
being invariant under `T_p` (`eventually_levelCurrent_windowConfig_mem`). -/
theorem eventually_coe_windowLevelCurrent [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          ∀ᶠ B in 𝓝 0, (P.windowLevelCurrent n m j hj q B : P.LevelCurrents n m j hj) =
            P.levelCurrent n m j hj (P.windowConfig n m q B) := by
  filter_upwards [eventually_levelCurrent_windowConfig_mem] with P hP n m hm j hj q
  filter_upwards [hP n m hm j hj q] with B hB
  exact congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨_, hB⟩ :
      P.invariantLevelCurrents n m j hj q))

/-- **The part of the second order** (Supplement `S-prop:current-terms`(c): "since `𝓕(U, 0) = 0`
and `J(1) = 0`, the part of second order of `𝒥^{(k)}` is
`⟨j₂, Θ(1)⟩ + ⟨j₁, Θ₁ B⟩ + ½ 𝓕_{jj}[j₁, j₁]`"): in the regime, on every torus of the chain which
admits the step `n + 1`, at every level `j ≤ n` and every label `q`, the polarisation at `0` of
`B ↦ Σ_{𝒪 ≠ ℤp} 𝓕_𝒪(U(B), J(U(B)))` is that of the sum of the vertex `⟨j₁ B, Θ(U(B))⟩`, the loop
`½ 𝓕_{jj}[j₁ B, j₁ B]` and the drift `⟨J(U(B)), Θ(1)⟩`.

It is the expansion of the second order along a slice (`fderiv_fderiv_comp_prodMk_eq_of_apply_zero`)
for `(B, c) ↦ 𝓕_𝒪(U(B), c)` on the invariant currents, which is real analytic at `0`
(`eventually_analyticAt_levelCurrentLogDet_windowConfig`) and vanishes at `c = 0`
(`levelCurrentLogDet_zero`), along `B ↦ J(U(B))`, which is an invariant current near `0`
(`eventually_coe_windowLevelCurrent`), real analytic at `0`
(`eventually_analyticAt_levelCurrent_windowConfig`) and vanishes there since `U(0) = 1`
(`eventually_analyticAt_chainLandauConfig`) and `J(1) = 0` (`levelCurrent_one`); the partial
derivatives in `c` are the pairings with `Θ` (`levelCurrentPairing_levelCurrentGradient`). -/
theorem eventually_polarisation_windowCurrentLogDet [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j (hj : j ≤ n) (q : Site ((P.chainScales n m).cellNum (n + 1))),
          polarisation (P.windowCurrentLogDet n m j hj q) =
            polarisation fun B ↦ P.windowCurrentVertex n m j hj q B +
              P.windowCurrentLoop n m j hj q B + P.windowCurrentDrift n m j hj q B := by
  filter_upwards [eventually_analyticAt_levelCurrentLogDet_windowConfig,
    eventually_analyticAt_levelCurrent_windowConfig, eventually_analyticAt_chainLandauConfig,
    eventually_coe_windowLevelCurrent] with P hF hJ hU hcoe n m hm j hj q
  have hU0 : P.windowConfig n m q 0 = 1 := by simpa [windowConfig] using (hU n m).1
  -- `B ↦ J(U(B))` as an invariant current: of class `C²` at `0`, where it vanishes
  set C := P.invariantLevelCurrents n m j hj q
  set g := P.windowLevelCurrent n m j hj q with hg_def
  have hg : ContDiffAt ℝ 2 g 0 :=
    (C.orthogonalProjectionOnto.analyticAt _).comp (hJ n m j hj q) |>.contDiffAt
  have hg0 : g 0 = 0 := by simp [g, windowLevelCurrent, hU0]
  set Θ := fun O U ↦ P.levelCurrentGradient n m j hj q O U
  set leg := P.windowCurrentLeg n m j hj q
  -- the three parts on a coset
  have key : ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      ContDiffAt ℝ 2 (fun B ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
        (planeWave q) O (P.windowConfig n m q B) (g B)) 0 ∧
      ContDiffAt ℝ 2 (fun B ↦
        P.levelCurrentPairing n m j hj (leg B) (Θ O (P.windowConfig n m q B)) +
          2⁻¹ * P.levelCurrentHessian n m j hj q O (leg B) (leg B) +
            P.levelCurrentPairing n m j hj (g B) (Θ O 1)) 0 ∧
      polarisation (fun B ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
        (planeWave q) O (P.windowConfig n m q B) (g B)) =
      polarisation (fun B ↦ P.levelCurrentPairing n m j hj (leg B) (Θ O (P.windowConfig n m q B)) +
        2⁻¹ * P.levelCurrentHessian n m j hj q O (leg B) (leg B) +
          P.levelCurrentPairing n m j hj (g B) (Θ O 1)) := by
    intro O hO
    -- `H(B, c) = 𝓕_𝒪(U(B), c)` on the invariant currents, real analytic at `0`
    set F := fun U (c : C) ↦ P.levelCurrentLogDet n m j hj (P.levelTranslationHom n m j)
      (planeWave q) O U c with hF_def
    set H := fun p : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) × C ↦ F (P.windowConfig n m q p.1) p.2 with hH_def
    have hH : ContDiffAt ℝ 3 H 0 := (hF n m hm j hj q O hO).contDiffAt
    have hH2 : ContDiffAt ℝ 2 H 0 := hH.of_le (by norm_num)
    have hH0 : ∀ᶠ B in 𝓝 0, H (B, 0) = 0 :=
      Eventually.of_forall fun B ↦ P.levelCurrentLogDet_zero n m j hj _ _ O _
    -- the slices `c ↦ F(U(B), c)` are differentiable at `0` near `B = 0`
    have hdiff : ∀ᶠ B in 𝓝 0, DifferentiableAt ℝ (F (P.windowConfig n m q B)) 0 := by
      have ht : Tendsto (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace ↦ (B, (0 : C))) (𝓝 0) (𝓝 0) :=
        (continuous_id.prodMk continuous_const).tendsto' 0 0 (by simp)
      filter_upwards [ht.eventually (hH2.eventually_differentiableAt (by norm_num))] with B hB
      exact hB.comp (0 : C) ((differentiableAt_const B).prodMk differentiableAt_id)
    have hF1 : (fun c ↦ H (0, c)) = F 1 := by
      funext c
      simp only [H, hU0]
    have hdiff1 : DifferentiableAt ℝ (F 1) 0 := by
      simpa only [hU0] using hdiff.self_of_nhds
    -- the vertex, the loop and the drift of `H` along `g` are those of `Θ` and `𝓕_{jj}`
    have heq : (fun B ↦ fderiv ℝ (fun c ↦ H (B, c)) 0 (fderiv ℝ g 0 B) +
        (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ fun c ↦ H (0, c)) 0 (fderiv ℝ g 0 B) (fderiv ℝ g 0 B) +
        fderiv ℝ (fun c ↦ H (0, c)) 0 (g B)) =ᶠ[𝓝 0] fun B ↦
          P.levelCurrentPairing n m j hj (leg B) (Θ O (P.windowConfig n m q B)) +
            2⁻¹ * P.levelCurrentHessian n m j hj q O (leg B) (leg B) +
              P.levelCurrentPairing n m j hj (g B) (Θ O 1) := by
      filter_upwards [hdiff] with B hB
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact (P.levelCurrentPairing_levelCurrentGradient hB (leg B)).symm
      · rw [hF1]
        rfl
      · rw [hF1]
        exact (P.levelCurrentPairing_levelCurrentGradient hdiff1 (g B)).symm
    have hHg : ContDiffAt ℝ 2 H ((0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace), g 0) := by
      rw [hg0]
      exact hH2
    exact ⟨hHg.comp (g := H) (f := fun B ↦ (B, g B)) 0 (contDiffAt_id.prodMk hg),
      (contDiffAt_vertex_add_loop_add_drift hH hg).congr_of_eventuallyEq heq.symm,
      (fderiv_fderiv_comp_prodMk_eq_of_apply_zero hH hH0 hg hg0).trans (polarisation_congr heq)⟩
  -- the sum over the cosets
  have hsum : (fun B ↦ P.windowCurrentVertex n m j hj q B + P.windowCurrentLoop n m j hj q B +
      P.windowCurrentDrift n m j hj q B) = fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
        (P.levelCurrentPairing n m j hj (leg B) (Θ O (P.windowConfig n m q B)) +
          2⁻¹ * P.levelCurrentHessian n m j hj q O (leg B) (leg B) +
            P.levelCurrentPairing n m j hj (g B) (Θ O 1)) := by
    funext B
    simp only [windowCurrentVertex, windowCurrentLoop, windowCurrentDrift, mul_sum,
      sum_add_distrib]
    rfl
  have hlog : P.windowCurrentLogDet n m j hj q =ᶠ[𝓝 0] fun B ↦
      ∑ O ∈ (planeWave q).nonzeroBlochPairs, P.levelCurrentLogDet n m j hj
        (P.levelTranslationHom n m j) (planeWave q) O (P.windowConfig n m q B) (g B) := by
    filter_upwards [hcoe n m hm j hj q] with B hB
    simp only [windowCurrentLogDet, g, hB]
  rw [hsum, polarisation_congr hlog, polarisation, polarisation,
    fderiv_fderiv_sum _ fun O hO ↦ (key O hO).1, fderiv_fderiv_sum _ fun O hO ↦ (key O hO).2.1]
  exact sum_congr rfl fun O hO ↦ (key O hO).2.2

/-! ### Steps (c)–(e): the split of the symbol -/

/-- **The split of the symbol of the vertex and the loop** (Supplement `S-prop:current-terms`,
steps (c)–(e) of its proof): there is a constant `C ≥ 0`, depending on `L` and `G` only, such that
in the regime, for every level `j`, the symbol of `B ↦ ⟨j₁ B, Θ₁ B⟩ + ½ 𝓕_{jj}[j₁ B, j₁ B]`
(`currentStepSymbol`) is `Δ̂_{j+1}^* τ + τ'^* Δ̂_{j+1} + Δ̂_{j+1}^* R̃ Δ̂_{j+1}` along the symbol of
the minimal form, with vertices and a loop which have the bounds of steps (d)–(e)
(`CurrentPolarisationSplit`).  In the source the leg is `j₁ = Q_{j+1}^T Δ_{j+1} B`
(`S-eq:current-leg`), the vertex `τ = Q_{j+1} Θ₁` and the loop `R̃ = Q_{j+1} 𝓕_{jj} Q_{j+1}^T`,
bounded by `S-lem:one-loop-lipschitz` and `S-lem:coercive-step`, and `τ` annihilates the
gradients because `Θ₁` does (step (e)).

The symmetric `K(U, j)` of `stepUnitForm` gives the source's `𝓕_{jj}[j₁, j₁]` because the leg is
`j₁ = 𝐇(1) A₁` (`eventually_windowCurrentLeg_eq_hessLin`, sorried) and the antisymmetric part of
the source's form vanishes at `U = 1` on such currents
(`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`). -/
theorem exists_currentPolarisationSplit_currentStepSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j,
      Nonempty (CurrentPolarisationSplit (P.currentStepSymbol j)
        (minimalSymbol (Blocks.half L (j + 1))) C) := by
  -- step (d): the one-loop integrals with singular factors of total degree at most `2`
  have _ := @IsOneLoopIntegrand.norm_integral_le.{0, 0}
  have _ := @IsOneLoopIntegrand.norm_integral_sub_integral_le.{0, 0}
  -- the Hessian difference `K(U, j)`, which is `𝐇 - h` at `j = J(U)` and the source's along the
  -- leg; the symbols are the limits of the coset sums
  have _ := @hessianDifference_current_of_connected
  have _ := @PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one
  have _ := @eventually_windowCurrentLeg_eq_hessLin
  have _ := @tendsto_currentWindowSymbol
  -- step (d): at `U = 1` the gauge parameter `φ` is the singular factor `(∂^T ∂)⁻¹ ∂^T` on the
  -- non-constant modes
  have _ := @PairConcrete.Data.eq_gaugeParameter_iff_of_U_eq_one
  sorry

/-- **The symbol of the term of the current is that of the vertex and the loop** (Supplement
`S-prop:current-terms`, steps (b)–(c)): in the regime, for a simple group, `Π^{(j)}_𝒥` is
`currentStepSymbol j` at every level, from `S-eq:current-term-determinant`
(`eventually_windowCurrentTerm_eq_windowCurrentLogDet_add`), the part of the second order
(`eventually_polarisation_windowCurrentLogDet`) and `Θ(1) = 0`
(`levelCurrentGradient_one`), on the tori of the chain which admit the step. -/
theorem eventually_currentTermSymbol_eq_currentStepSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j, P.currentTermSymbol j = P.currentStepSymbol j := by
  filter_upwards [eventually_windowCurrentTerm_eq_windowCurrentLogDet_add,
    eventually_polarisation_windowCurrentLogDet] with P hJ hpol j
  funext θ
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Scales.eventually_admitsStep_torusChain (L := L) (hL := P.odd_L)
    (h3 := P.three_le_L) (n := j) (e := P.e)] with m hm
  refine congrArg (atMomentum · θ) (funext fun q ↦ ?_)
  split_ifs with hq
  · rfl
  obtain ⟨c, hc⟩ := hJ j m hm j le_rfl q
  have hdrift : P.windowCurrentDrift j m j le_rfl q = 0 := by
    funext B
    simp [windowCurrentDrift, P.levelCurrentGradient_one hsimple, levelCurrentPairing]
  rw [planeWaveSymbol_congr hc, planeWaveSymbol_add_const,
    planeWaveSymbol_congr_polarisation (hpol j m hm j le_rfl q), hdrift]
  simp

end ZeroCouplingSetting

end CoreLean.WilsonLoop
