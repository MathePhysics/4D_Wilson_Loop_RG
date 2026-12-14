import CoreLean.WilsonLoop.Core.BarePolarisation
import CoreLean.WilsonLoop.Core.CurrentTermSplit
import CoreLean.WilsonLoop.Core.HessianDifference
import CoreLean.WilsonLoop.Core.OneLoopLipschitz
import CoreLean.WilsonLoop.Core.CurrentDeterminant
import CoreLean.WilsonLoop.Core.GaugeParameterOne

/-!
# The limit of the window identity along the chain

Supplement `S-prop:one-loop-window`, Step 2: the window identity `S-eq:window-identity`
(`ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window`), divided by `|T^{(k)}|`, has a
limit along the chain `𝔗_∞` part by part.  On the torus `𝕋_m` of the chain for the step
`k = n + 1`, at the label `q` of a momentum `p ≢ 0`, `2p ≢ 0`:

* the term of the cosets `ℤp` tends to `0`;
* the coset sum of the functional of the top level tends to its symbol `Π_{F_k}(p)`
  (`ZeroCouplingSetting.topLevelSymbol`);
* the coset sum of each term of the current `𝒥^{(j)}` is read on the fields
  `V_{j+1} = a_{j+1} Q_{j+1} H_k B` of the level `j + 1` (`S-lem:level-lift`(iv)), and tends to the
  form of the symbol `Π^{(j)}_𝒥` (`ZeroCouplingSetting.currentTermSymbol`) on them, so that the
  current tends to `currentTotalForm`;
* the coset sum of `-F_0` is read on the fields `V_0 = a_0 H_k B` of the bare level
  (`S-lem:level-lift`(iv) at `j = 0`), and tends to the form `bareFromTopForm` of the bare symbol
  `Ψ̃_0` (`bareCurlSymbol`).

These give Steps 1–2 in the form which Step 3 uses
(`exists_gaussianTotal_symbol_sub_windowForms_le`), with the symbols `Π_{F_k}(p)` and `Π^{(j)}_𝒥`
of the source.

## Main statements

* `ZeroCouplingSetting.exists_currentPolarisationSplit`: the split
  `S-eq:current-polarisation-split` of the symbol of each term of the current along the symbol of
  the minimal form, with abstract vertices and loop, equivalent up to constants to
  `S-prop:current-terms`; **sorried**.
* `ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`: `S-prop:current-terms`,
  from the split (step (f), `CurrentPolarisationSplit.isCurrentTermSymbol`).
* `ZeroCouplingSetting.exists_windowCosetTerm_symbol_le`: the term of `ℤp` tends to `0`;
  **sorried**.
* `ZeroCouplingSetting.exists_windowTopFunctional_symbol_sub_le`: the top level, from
  `tendsto_topWindowSymbol`.
* `ZeroCouplingSetting.exists_windowCurrentTerm_symbol_sub_symbolForm_le`: one term of the current,
  read on its level (`S-lem:level-lift`(iv), `S-lem:infinite-volume`); **sorried**.
* `ZeroCouplingSetting.exists_windowCurrent_symbol_sub_currentTotalForm_le`: the current, the sum
  over the levels.
* `ZeroCouplingSetting.exists_windowBareFunctional_symbol_sub_symbolForm_le`: the bare part, read
  on the bare level (`S-lem:level-lift`(iv) at `j = 0`, `S-lem:infinite-volume`); **sorried**.
* `exists_windowBareFunctional_symbol_sub_bareFromTopForm_le`: the limit of the bare part is the
  form of `Ψ̃_0`, from the former and `S-prop:bare-from-top`, "The lift".
* `exists_gaussianTotal_symbol_sub_windowForms_le`: **Steps 1–2**.

## Implementation notes

* The term of the current is read on its level as one statement,
  `exists_windowCurrentTerm_symbol_sub_symbolForm_le`, and so is the bare part
  (`exists_windowBareFunctional_symbol_sub_symbolForm_le`); each contains both
  `S-lem:level-lift`(iv) and the limit along the chain: on a torus the coset sum of `𝒥^{(j)}` (or
  of `-F_0`) over the cosets of `p` in `T^{(k)}` is the sum over the aliases `p + l` of the sums of
  the level over the cosets of `T^{(k)}` lying above the cosets `𝒪 ≠ ℤp`, which omit, besides
  `ℤ(p + l)`, a set of points of the level independent of `m` (Step 2); only in the limit is it the
  form of the symbol of the level.

## References

* Supplement `S-prop:one-loop-window` (Steps 1, 2), `S-prop:top-level`, `S-prop:current-terms`,
  `S-prop:current-total`, `S-prop:bare-polarisation`, `S-prop:bare-from-top`,
  `S-lem:level-lift`(iv), `S-lem:infinite-volume`.
-/

open Filter Finset Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup CoreLean.MomentumMinimal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-- **A split of the symbol of each term of the current** (Supplement `S-prop:current-terms`,
the form `S-eq:current-polarisation-split` of steps (c)–(e) of its proof): there is a constant
`C ≥ 0`, depending on `L` and `G` only, such that in the regime, for every level `j`, the symbol
`Π^{(j)}_𝒥` of the term of the current (`currentTermSymbol`) is
`Δ̂_{j+1}^* τ + τ'^* Δ̂_{j+1} + Δ̂_{j+1}^* R̃ Δ̂_{j+1}` along the symbol `Δ̂_{j+1}` of the minimal
form of the level `j + 1` (`minimalSymbol`, the leg of `S-eq:current-leg`), with vertices and a loop
which have the bounds of steps (d)–(e) (`CurrentPolarisationSplit`).

**What this statement carries.**  The leg is the source's; the vertices and the loop are
existential.  On `[-π, π]⁴ \ {0}`, `Δ̂_{j+1}(θ)` is invertible on `v(θ)^⊥` with an inverse of norm
`O(|θ|⁻²)` (the lower bound of `S-eq:coarse-action-bounds`), so a symbol with the conclusion of
`S-prop:current-terms` which vanishes off `(-π, π]⁴ \ {0}` has the split `τ = Δ̂_{j+1}^+ Π`,
`τ' = 0`, `R̃ = 0`: this statement is still equivalent, up to constants, to
`exists_isCurrentTermSymbol_currentTermSymbol`.  In the source the vertex is `τ = Q_{j+1} Θ₁` (the
derivative at `U = 1`, along the minimiser `A₁ = H(1)B`, of the gradient `Θ(U)` in the current of
the determinant `𝓕(U, j)` of `S-eq:current-term-determinant`) and the loop is
`R̃ = Q_{j+1} 𝓕_{jj} Q_{j+1}^T`.  The form of the step `S-eq:step-form` with an independent
current `j` is defined (`stepUnitForm`, through `PairConcrete.Data.stepG1`, with
`stepUnitForm_current`, `stepUnitForm_current_eq_unitForm`: it is the form of the unit lattice at
`j = J(U)` where the inverses exist, `PairConcrete.Data.LandauInvertible`), and so are the
determinant `𝓕_𝒪(U, j)` on the cosets, its gradient `Θ` and its second derivative `𝓕_{jj}`
(`UnitFormData.currentLogDet`, `currentGradient`, `currentHessian`), with
`log Z_𝒪(U) = log Z_𝒪[Δ^{(k)}(U, 0)] + 𝓕_𝒪(U, J(U))`
(`UnitFormData.blochLogNormalisation_eq_add_currentLogDet`, where the inverses exist).  The rest of
`S-eq:current-term-determinant` (the normalisation at `j = 0` against `F_{k+1} - F_k`) is not yet
proved, and the `sorry` moves down to the steps (a)–(e) proper only once the split is restated
with these named symbols.

The proof of the source: (a) the form of the step `S-eq:step-form`, (b) the term as the
determinant `S-eq:current-term-determinant` on each coset, (c) the part of the second order in `B`
through the leg `j₁ = Q_{j+1}^T Δ_{j+1} B` (`S-eq:current-leg`), (d) the loop integrals at `U = 1`
as one-loop integrals with singular factors of total degree at most `2`, bounded by
`S-lem:one-loop-lipschitz` (`IsOneLoopIntegrand.norm_integral_le`,
`IsOneLoopIntegrand.norm_integral_sub_integral_le`) and `S-lem:coercive-step`, (e) the vertex
annihilates the pure gauge fields.  The symbols are the limits of the coset sums
(`tendsto_currentWindowSymbol`). -/
theorem exists_currentPolarisationSplit [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j,
      Nonempty (CurrentPolarisationSplit (P.currentTermSymbol j)
        (minimalSymbol (Blocks.half L (j + 1))) C) := by
  -- the terms of the current are the defects of the one-loop factors of the steps
  have _ := @eventually_levelBlochCurrentTerm_eq_sub_log_levelBlochOneLoopFactor.{0}
  -- the symbols are the limits of the coset sums, and vanish at `θ = 0`
  have _ := @tendsto_currentWindowSymbol
  have _ := @currentTermSymbol_zero
  -- step (d): the one-loop integrals with singular factors of total degree at most `2`
  have _ := @IsOneLoopIntegrand.norm_integral_le.{0, 0}
  have _ := @IsOneLoopIntegrand.norm_integral_sub_integral_le.{0, 0}
  -- step (b): the Hessian difference `K(U, j)` of the step with an independent current, which is
  -- `𝐇 - h` at `j = J(U)` (`S-eq:hessian-difference`)
  have _ := @hessianDifference_current_of_connected
  -- steps (a), (b): the form `Δ^{(k)}(U, j)` of the step with an independent current, through
  -- `G₁(U, j)`, which is the form of the unit lattice at `j = J(U)` (`S-eq:g-one-inverse`) where
  -- the inverses exist
  have _ := @stepUnitForm_current
  have _ := @stepUnitForm_current_eq_unitForm
  -- the debt of step (b): the inverses of Core `def:landau-operators`(iv) exist at `U(B)` on the
  -- cosets (Supplement `S-prop:current-terms`(c), "`G(1)⁻¹` positive", and continuity)
  have _ := @PairConcrete.Data.LandauInvertible
  -- step (b): the determinant `𝓕_𝒪(U, j)` of the step on the cosets, with `log Z_𝒪` the
  -- normalisation at `j = 0` plus `𝓕_𝒪(U, J(U))` where the inverses exist (`LandauInvertible`);
  -- step (c): `Θ` and `𝓕_{jj}`
  have _ := @UnitFormData.blochLogNormalisation_eq_add_currentLogDet.{0}
  have _ := @UnitFormData.currentHessian.{0}
  have _ := @UnitFormData.re_pairForm1_currentGradient.{0}
  -- the antisymmetric part of the source's form, which the symmetric `K(U, j)` drops: zero at
  -- `j = J(U)`, and (informally) on the currents with `D^T j = 0`, such as the leg `j₁`
  have _ := @PairConcrete.Data.hessianDifferenceForm_apply_sub_apply_swap
  -- step (d): at `U = 1` the gauge parameter `φ` is the singular factor `(∂^T ∂)⁻¹ ∂^T` on the
  -- non-constant modes
  have _ := @PairConcrete.Data.eq_gaugeParameter_iff_of_U_eq_one
  sorry

/-- **The terms of the current** (Supplement `S-prop:current-terms`): there is a constant
`C ≥ 0`, depending on `L` and `G` only, such that in the regime, for every level `j`, the symbol
`Π^{(j)}_𝒥` of the term of the current (`currentTermSymbol`) annihilates the gradients on both
sides and has `‖Π^{(j)}_𝒥(θ)‖ ≤ C |θ|³` for `|θ| ≤ π` and `‖Π^{(j)}_𝒥(θ)‖ ≤ C` for all `θ`
(`IsCurrentTermSymbol`).  The source's constant comes from the constants of the propagators of
the core at `U = 1`, which depend on `L` and `G` only.  The proof is step (f) of the source
(`CurrentPolarisationSplit.isCurrentTermSymbol`) on a split along the symbol of the minimal form
(`exists_currentPolarisationSplit`, which is equivalent to this statement up to constants until
its vertex and loop are the source's named symbols), a leg by `isCurrentLeg_minimalSymbol`. -/
theorem exists_isCurrentTermSymbol_currentTermSymbol [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∀ j, IsCurrentTermSymbol (P.currentTermSymbol j) C := by
  obtain ⟨C, hC, h⟩ := exists_currentPolarisationSplit (L := L) hsimple
  set C' := max C (80 * minimalFormUpperConst)
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  exact ⟨currentTermSplitConst C', currentTermSplitConst_nonneg hC',
    h.mono fun P hP j ↦ ((hP j).some.mono (le_max_left _ _)).isCurrentTermSymbol
      ((isCurrentLeg_minimalSymbol _).mono (le_max_right _ _)) hC'⟩

/-! ### The parts of the window identity along the chain -/

/-- **The term of the cosets `ℤp` tends to `0`** (Supplement `S-prop:one-loop-window`, Step 2: "the
term of `ℤp₀` tends to zero … the block of the cosets `ℤp₀` is regular, its fibres are the points
of `ℤp₀` modulo `2π`, whose number does not depend on `m`, and its polarisation divided by
`|T^{(k)}|` is at most a constant times this number divided by `ℓ_{𝕋_m}^4`"): in the regime, for
every step `n + 1` and every momentum `p ≢ 0` modulo `2π`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{ℤp}(q) c| ≤ ε(m) |c|²` for the symbol at the plane wave of the term of `ℤp`
(`windowCosetTerm`) on every torus `𝕋_m` of the chain which admits the step, at the label `q` of
momentum `p`.  The argument of the source does not use `2p ≢ 0`, and the statement does not assume
it. -/
theorem exists_windowCosetTerm_symbol_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      (fun i ↦ (p i : Real.Angle)) ≠ 0 →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCosetTerm n m q) q *ᵥ c)‖ ≤ ε m * nsq c := by
  sorry

/-- **The top level tends to its symbol** (Supplement `S-prop:one-loop-window`, Step 2: "the proof
of `S-prop:top-level` shows that `|T^{(k)}|⁻¹ Π^{(m)}_{F_k}` converges to `Π_{F_k}(p₀)`"): in the
regime, for every step `n + 1` and every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`, there are numbers
`ε(m) → 0` with `‖Π̂_{F_k}(q) - Π_{F_k}(p)‖ ≤ ε(m)` for the symbol at the plane wave of the
functional of the top level (`windowTopFunctional`) at the label `q` of momentum `p` on every torus
`𝕋_m` of the chain (`tendsto_topWindowSymbol`). -/
theorem exists_windowTopFunctional_symbol_sub_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
            ‖planeWaveSymbol (P.windowTopFunctional n m q) q - P.topLevelSymbol n p‖ ≤ ε m := by
  filter_upwards [tendsto_topWindowSymbol hsimple] with P hP n p hp
  -- at the label `q` of momentum `p` the coset sum is the symbol at the plane wave of `q`
  have hval {m : ℕ} {q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : momentum q = p) :
      P.topWindowSymbol n m p = planeWaveSymbol (P.windowTopFunctional n m q) q := by
    have hq0 : q ≠ 0 := hp.label_ne_zero hq
    rw [topWindowSymbol, ← hq, atMomentum_momentum]
    simp [hq0]
  by_cases h : ∃ m₀, ∃ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p
  · obtain ⟨m₀, q₀, hq₀⟩ := h
    have ht := hP n m₀ q₀ (hp.label_ne_zero hq₀) (hp.two_nsmul_label_ne_zero hq₀)
    rw [hq₀] at ht
    refine ⟨fun m ↦ ‖P.topWindowSymbol n m p - P.topLevelSymbol n p‖,
      tendsto_iff_norm_sub_tendsto_zero.1 ht, fun m q hq ↦ ?_⟩
    dsimp only
    rw [hval hq]
  · refine ⟨0, tendsto_const_nhds, fun m q hq ↦ (h ⟨m, q, hq⟩).elim⟩

/-- **One term of the current, read on its level** (Supplement `S-prop:one-loop-window`, Step 2:
"`𝒥^{(j)}` … are functionals of the fields of the levels `j + 1` …; by `S-lem:level-lift`(iv) their
coefficients of the second order along `U(τ)` are the forms of the second order of their levels
evaluated on the lifts `a_{j+1} Q_{j+1} H_k B` …; by `S-lem:infinite-volume`, as `m → ∞` these
sums converge to the alias sums of the symbols of `S-prop:current-terms`"; `S-prop:current-total`,
"The lift"): in the regime, for every step `n + 1`, every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`
and every level `j ≤ n`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{𝒥^{(j)}}(q) c - |T^{(k)}|⁻¹ R_{j+1}(V_{j+1})| ≤ ε(m) |c|²`, for the symbol at the plane
wave of the coset sum of `𝒥^{(j)}` (`windowCurrentTerm`) at the label `q` of momentum `p` on every
torus `𝕋_m` of the chain which admits the step, and the form `R_{j+1}` (`symbolForm`) of the
symbol `Π^{(j)}_𝒥` (`currentTermSymbol`) read at the momenta `θ` of `T^{(j+1)}`, on the field
`V_{j+1}` of the level which the plane wave `c e^{ip·y}` induces (`levelField`).  The lattice
`T^{(j+1)}` of `𝕋_m` is the top lattice of the torus `𝕋_{m + n - j}` of the chain of the step
`j + 1`, on which `Π^{(j)}_𝒥` is the limit of the coset sums. -/
theorem exists_windowCurrentTerm_symbol_sub_symbolForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∀ j ≤ n, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) -
                  (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
                    symbolForm (fun θ ↦ P.currentTermSymbol j (momentum θ))
                      (levelField (P.chainScales n m) (n + 1) (j + 1) q c)‖ ≤ ε m * nsq c := by
  -- the symbol of the level is the limit of the coset sums of the chain of the step `j + 1`
  have _ := @tendsto_currentWindowSymbol
  sorry

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2:
"`-F_0` … by `S-lem:level-lift`(iv) … evaluated on the lifts `a_0 H_k B` …; by
`S-lem:infinite-volume`, as `m → ∞` these sums converge to the alias sums of the symbols of
`S-prop:bare-polarisation`"): in the regime, for every step `n + 1` and every momentum `p ≢ 0`,
`2p ≢ 0` modulo `2π`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{-F_0}(q) c - |T^{(k)}|⁻¹ R_0(V_0)| ≤ ε(m) |c|²`, for the symbol at the plane wave of the
bare part (`windowBareFunctional`) at the label `q` of momentum `p` on every torus `𝕋_m` of the
chain which admits the step, and the form `R_0` (`symbolForm`) of the bare symbol `Ψ_0`
(`bareSymbol`) read at the momenta `θ` of the bare lattice `T^{(0)}`, on the field `V_0` of the
level `0` which the plane wave `c e^{ip·y}` induces (`levelField`).  At the level `0` the lift of
`S-lem:level-lift`(iv) is exact on the Landau configuration, `U(B) = e^{i a_0 𝓗(B)}`; the coset sum
over the cosets of `p` in `T^{(k)}` is the sum over the aliases `p + l` of the sums of the bare
lattice over the cosets lying above the cosets `𝒪 ≠ ℤp`, which omit a set of points independent
of `m`, so that only the limit is the form of `Ψ_0`. -/
theorem exists_windowBareFunctional_symbol_sub_symbolForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
                  (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
                    symbolForm (fun θ ↦ bareSymbol G (momentum θ))
                      (levelField (P.chainScales n m) (n + 1) 0 q c)‖ ≤ ε m * nsq c := by
  -- the bare symbol is the limit of the coset sums of the bare tori
  have _ := @tendsto_bareCosetSymbol
  sorry

/-- **The current tends to the total of its symbols** (Supplement `S-prop:one-loop-window`, Step 2,
and `S-prop:current-total`, "The lift": "the sum over `j` is `Π_{𝒥_k}`"): in the regime, for every
step `n + 1` and every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{𝒥_k}(q) c - |T^{(k)}|⁻¹ Π_{𝒥_k}(B_+^*, B_+)| ≤ ε(m) |c|²` for the symbol at the plane wave
of the current (`windowCurrent`) at the label `q` of momentum `p` on every torus `𝕋_m` of the chain
which admits the step, with the form `currentTotalForm` of the symbols `Π^{(j)}_𝒥`
(`currentTermSymbol`): the sum over the levels `j ≤ n` of
`exists_windowCurrentTerm_symbol_sub_symbolForm_le`. -/
theorem exists_windowCurrent_symbol_sub_currentTotalForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCurrent n m q) q *ᵥ c) -
                  currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c‖ ≤
                ε m * nsq c := by
  filter_upwards [exists_windowCurrentTerm_symbol_sub_symbolForm_le hsimple,
    contDiffAt_windowCurrentTerm] with P hP hJ n p hp
  choose ε hε hbound using hP n p hp
  have hε' : Tendsto (fun m ↦ ∑ j : Fin (n + 1), ε j (Nat.lt_succ_iff.1 j.2) m) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (univ : Finset (Fin (n + 1)))
      fun j _ ↦ hε j (Nat.lt_succ_iff.1 j.2)
  refine ⟨_, hε', fun m hm q hq c ↦ ?_⟩
  have hsum : P.windowCurrent n m q = ∑ j ∈ range (n + 1), P.windowCurrentTerm n m q j := by
    funext B
    simp only [windowCurrent, Finset.sum_apply]
  have h₁ : star c ⬝ᵥ (planeWaveSymbol (P.windowCurrent n m q) q *ᵥ c) =
      ∑ j : Fin (n + 1), star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) := by
    rw [hsum, planeWaveSymbol_sum _ fun j hj ↦ hJ n m hm q j
      (Nat.lt_succ_iff.1 (mem_range.1 hj)), sum_mulVec, dotProduct_sum]
    exact Finset.sum_range fun j ↦ star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c)
  have h₂ : currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c =
      ∑ j : Fin (n + 1), (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ P.currentTermSymbol j (momentum θ))
          (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
    rw [currentTotalForm, Finset.mul_sum]
  rw [h₁, h₂, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hbound j _ m hm q hq c)

end ZeroCouplingSetting

/-- **The limit of the bare part** (Supplement `S-prop:one-loop-window`, Step 2: "`-F_0` … by
`S-lem:level-lift`(iv) … evaluated on the lifts `a_0 H_k B` …; by `S-lem:infinite-volume`, as
`m → ∞` these sums converge to the alias sums of the symbols of `S-prop:bare-polarisation`, which
are `|T^{(k)}|⁻¹` times the forms `Π_{-F_0}(B_+^*, B_+)` of `S-prop:bare-from-top`"): in the regime,
for every step `n + 1` and every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`, there are numbers
`ε(m) → 0` with `|c^* Π̂_{-F_0}(q) c - Π_{-F_0}[c]| ≤ ε(m) |c|²` for the symbol at the plane wave of
the bare part (`windowBareFunctional`) at the label `q` of momentum `p` on every torus `𝕋_m` of the
chain which admits the step, with the form `bareFromTopForm` of the bare symbol `Ψ̃_0`
(`bareCurlSymbol`), which has the properties of `S-prop:bare-polarisation`
(`isBarePolarisationSymbol_bareCurlSymbol`).

The proof reads the bare part on the bare level
(`ZeroCouplingSetting.exists_windowBareFunctional_symbol_sub_symbolForm_le`) and writes the form
of `Ψ_0 = ½ d̂^* Ψ̃_0 d̂` on the field `a_0 H_k B` as the alias sum (`S-prop:bare-from-top`, "The
lift": `inv_cellNum_pow_mul_symbolForm_bareSymbol_levelField_zero`). -/
theorem exists_windowBareFunctional_symbol_sub_bareFromTopForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
              ∀ c : Fin 4 → ℂ,
                ‖star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
                    bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c‖ ≤
                  ε m * nsq c := by
  filter_upwards [ZeroCouplingSetting.exists_windowBareFunctional_symbol_sub_symbolForm_le
    hsimple] with P hP n p hp
  obtain ⟨ε, hε, h⟩ := hP n p hp
  refine ⟨ε, hε, fun m hm q hq c ↦ ?_⟩
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  have e : (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ bareSymbol G (momentum θ))
          (levelField (P.chainScales n m) (n + 1) 0 q c) =
      bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) (momentum q) c :=
    inv_cellNum_pow_mul_symbolForm_bareSymbol_levelField_zero G hsimple _ hk
      (hp.label_ne_zero hq) c
  rw [← hq, ← e]
  exact h m hm q hq c

/-- **Steps 1–2 of the one-loop window** (Supplement `S-prop:one-loop-window`, Step 1:
`S-eq:window-identity` on each torus; Step 2: its limit along the chain), with the symbols of the
three functionals: there is a constant `C_𝒥 ≥ 0` such that in the regime the symbols `Π^{(j)}_𝒥`
of the terms of the current (`ZeroCouplingSetting.currentTermSymbol`) have the bounds of
`S-prop:current-terms` with `C_𝒥`, and for every compact set `𝒦` of momenta with `p ≢ 0` and
`2p ≢ 0` modulo `2π` there is a number `C_T` (`S-prop:top-level`) such that for every step
`n + 1` and `p ∈ 𝒦` the symbol `Π_{F_{n+1}}(p)` of the top level
(`ZeroCouplingSetting.topLevelSymbol`) has `‖Π_{F_{n+1}}(p)‖ ≤ C_T`, and there are numbers
`ε(m) → 0` with
`|c^* Π̂_ℒ(p) c - (c^* Π_{F_{n+1}}(p) c + Π_{-F_0}[c] + Π_{𝒥}[c])| ≤ ε(m) |c|²`
on every torus `𝕋_m` of the chain which admits the step and on which `p` is a momentum, for every
amplitude `c`, with the forms `bareFromTopForm` of the bare symbol `Ψ̃_0` (`bareCurlSymbol`) and
`currentTotalForm` of the source.  The properties of `Ψ̃_0` are those of
`S-prop:bare-polarisation` (`isBarePolarisationSymbol_bareCurlSymbol`).

The proof is the source's Steps 1–2: the window identity for the symbols at the plane waves
(`ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window`) and the limits of its four parts
(`ZeroCouplingSetting.exists_windowCosetTerm_symbol_le`,
`ZeroCouplingSetting.exists_windowTopFunctional_symbol_sub_le`,
`exists_windowBareFunctional_symbol_sub_bareFromTopForm_le`,
`ZeroCouplingSetting.exists_windowCurrent_symbol_sub_currentTotalForm_le`), with the properties of
the limits `S-prop:top-level` (`ZeroCouplingSetting.exists_norm_topLevelSymbol_le`),
and `S-prop:current-terms`
(`ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`). -/
theorem exists_gaussianTotal_symbol_sub_windowForms_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ CJ : ℝ, 0 ≤ CJ ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L,
        (∀ j, IsCurrentTermSymbol (P.currentTermSymbol j) CJ) ∧
        ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
          (∀ p ∈ 𝒦, IsWindowMomentum p) →
          ∃ CT : ℝ, 0 ≤ CT ∧ ∀ n : ℕ, ∀ p ∈ 𝒦, ‖P.topLevelSymbol n p‖ ≤ CT ∧
            ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
              ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
                ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
                  ∀ c : Fin 4 → ℂ,
                    ‖star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c) -
                        (star c ⬝ᵥ (P.topLevelSymbol n p *ᵥ c) +
                          bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c +
                          currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c)‖ ≤
                      ε m * nsq c := by
  obtain ⟨CJ, hCJ, hJ⟩ := ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol
    (L := L) hsimple
  refine ⟨CJ, hCJ, ?_⟩
  filter_upwards [hJ, exists_windowBareFunctional_symbol_sub_bareFromTopForm_le hsimple,
    ZeroCouplingSetting.polarisationSymbol_gaussianTotal_eq_window,
    ZeroCouplingSetting.exists_norm_topLevelSymbol_le hsimple,
    ZeroCouplingSetting.exists_windowCosetTerm_symbol_le hsimple,
    ZeroCouplingSetting.exists_windowTopFunctional_symbol_sub_le hsimple,
    ZeroCouplingSetting.exists_windowCurrent_symbol_sub_currentTotalForm_le hsimple]
    with P hR hB hwin hCT hZ hT hC
  refine ⟨hR, fun 𝒦 h𝒦 hp𝒦 ↦ ?_⟩
  obtain ⟨CT, hCT0, hCT⟩ := hCT 𝒦 h𝒦 hp𝒦
  refine ⟨CT, hCT0, fun n p hp ↦ ⟨hCT n p hp, ?_⟩⟩
  have hp0 := hp𝒦 p hp
  obtain ⟨εZ, hεZ, hZ⟩ := hZ n p hp0.coe_ne_zero
  obtain ⟨εT, hεT, hT⟩ := hT n p hp0
  obtain ⟨εB, hεB, hB⟩ := hB n p hp0
  obtain ⟨εC, hεC, hC⟩ := hC n p hp0
  refine ⟨fun m ↦ εZ m + εT m + εB m + εC m, by
    simpa using ((hεZ.add hεT).add hεB).add hεC, fun m hm q hq c ↦ ?_⟩
  rw [hwin n m hm q]
  set Z := planeWaveSymbol (P.windowCosetTerm n m q) q
  set A := planeWaveSymbol (P.windowTopFunctional n m q) q
  set T := P.topLevelSymbol n p
  have e : star c ⬝ᵥ ((Z + A + planeWaveSymbol (P.windowBareFunctional n m q) q +
        planeWaveSymbol (P.windowCurrent n m q) q) *ᵥ c) -
      (star c ⬝ᵥ (T *ᵥ c) + bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c +
        currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c) =
      star c ⬝ᵥ (Z *ᵥ c) + star c ⬝ᵥ ((A - T) *ᵥ c) +
        (star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
          bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c) +
        (star c ⬝ᵥ (planeWaveSymbol (P.windowCurrent n m q) q *ᵥ c) -
          currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c) := by
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub]
    ring
  have hA : ‖star c ⬝ᵥ ((A - T) *ᵥ c)‖ ≤ εT m * nsq c :=
    (norm_star_dotProduct_mulVec_le _ c).trans
      (mul_le_mul_of_nonneg_right (hT m q hq) (nsq_nonneg c))
  rw [e]
  calc _ ≤ ‖star c ⬝ᵥ (Z *ᵥ c)‖ + ‖star c ⬝ᵥ ((A - T) *ᵥ c)‖ +
        ‖star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
          bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c‖ +
        ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCurrent n m q) q *ᵥ c) -
          currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c‖ :=
        norm_add₄_le
    _ ≤ εZ m * nsq c + εT m * nsq c + εB m * nsq c + εC m * nsq c :=
        add_le_add (add_le_add (add_le_add (hZ m hm q hq c) hA) (hB m hm q hq c)) (hC m hm q hq c)
    _ = _ := by ring

end CoreLean.WilsonLoop
