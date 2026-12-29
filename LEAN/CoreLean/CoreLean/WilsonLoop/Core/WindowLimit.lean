module

public import CoreLean.WilsonLoop.Core.BarePolarisation
public import CoreLean.WilsonLoop.Core.CurrentStepOneLoop
public import CoreLean.WilsonLoop.Core.CurrentWindowLimit
public import CoreLean.WilsonLoop.Core.CurrentDeterminant
public import CoreLean.WilsonLoop.Core.WindowCosetTerm
public import CoreLean.WilsonLoop.Core.WindowLevelOmitted
public import CoreLean.WilsonLoop.Core.WindowLift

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
  the minimal form, from the steps (b)–(e) of `Core/CurrentSplit.lean`.
* `ZeroCouplingSetting.exists_isCurrentTermSymbol_currentTermSymbol`: `S-prop:current-terms`,
  from the split (step (f), `CurrentPolarisationSplit.isCurrentTermSymbol`).
* `ZeroCouplingSetting.exists_windowCosetTerm_symbol_le`: the term of `ℤp` tends to `0`;
  **sorried**.
* `ZeroCouplingSetting.exists_windowTopFunctional_symbol_sub_le`: the top level, from
  `tendsto_topWindowSymbol`.
* `ZeroCouplingSetting.exists_windowCurrentTerm_symbol_sub_symbolForm_le`: one term of the current,
  read on its level (`S-lem:level-lift`(iv), `S-lem:infinite-volume`), from the lift and the
  convergence at the aliases of `Core/WindowLevelOmitted.lean`.
* `ZeroCouplingSetting.exists_windowCurrent_symbol_sub_currentTotalForm_le`: the current, the sum
  over the levels.
* `ZeroCouplingSetting.exists_windowBareFunctional_symbol_sub_symbolForm_le`: the bare part, read
  on the bare level (`S-lem:level-lift`(iv) at `j = 0`, `S-lem:infinite-volume`), in the same way.
* `exists_windowBareFunctional_symbol_sub_bareFromTopForm_le`: the limit of the bare part is the
  form of `Ψ̃_0`, from the former and `S-prop:bare-from-top`, "The lift".
* `exists_gaussianTotal_symbol_sub_windowForms_le`: **Steps 1–2**.

## Implementation notes

* The term of the current read on its level,
  `exists_windowCurrentTerm_symbol_sub_symbolForm_le`, and the bare part
  (`exists_windowBareFunctional_symbol_sub_symbolForm_le`) each contain `S-lem:level-lift`(iv) and
  the limit along the chain: on a torus the coset sum of `𝒥^{(j)}` (or of `-F_0`) over the cosets
  of `p` in `T^{(k)}` is exactly the form of the level on the field of the level, with the symbols
  of the functional of the level on the cosets of `p` (the lift); at the aliases `p + l` these
  symbols omit, besides `ℤ(p + l)`, a set of points of the level independent of `m` (Step 2), so
  that only in the limit are they the symbol of the level.  The steps are the named statements of
  `Core/WindowLevelLift.lean` and `Core/WindowLevelOmitted.lean`, and the limit of the forms is
  `exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le` (`Core/AliasForm.lean`).

## References

* Supplement `S-prop:one-loop-window` (Steps 1, 2), `S-prop:top-level`, `S-prop:current-terms`,
  `S-prop:current-total`, `S-prop:bare-polarisation`, `S-prop:bare-from-top`,
  `S-lem:level-lift`(iv), `S-lem:infinite-volume`.
-/

@[expose] public section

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
`exists_isCurrentTermSymbol_currentTermSymbol`.  The proof follows the source through the named
symbols of `Core/CurrentSplit.lean`: by (b) and (c) the symbol is that of the vertex
`⟨j₁ B, Θ₁ B⟩` and the loop `½ 𝓕_{jj}[j₁ B, j₁ B]` of the determinant `𝓕_𝒪(U, j)` of the step
along the currents invariant under `T_p`
(`eventually_currentTermSymbol_eq_currentStepSymbol`), and (c)–(e) split that symbol
(`exists_currentPolarisationSplit_currentStepSymbol`). -/
theorem exists_currentPolarisationSplit [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j,
      Nonempty (CurrentPolarisationSplit (P.currentTermSymbol j)
        (minimalSymbol (Blocks.half L (j + 1))) C) := by
  obtain ⟨C, hC, h⟩ := exists_currentPolarisationSplit_currentStepSymbol (L := L) hsimple
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_currentTermSymbol_eq_currentStepSymbol hsimple] with P hP he j
  rw [he j]
  exact hP j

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
every step `n + 1` and every momentum `p`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{ℤp}(q) c| ≤ ε(m) |c|²` for the symbol at the plane wave of the term of `ℤp`
(`windowCosetTerm`) on every torus `𝕋_m` of the chain, at the label `q` of
momentum `p`.  The argument of the source uses neither `p ≢ 0` nor `2p ≢ 0` modulo `2π`, and the
statement assumes neither.  It follows from the bound of the source,
`exists_windowCosetTerm_polarisationForm_le`, as the side of the top lattice grows
(`exists_windowCosetTerm_symbol_le_of_polarisationForm_le`). -/
theorem exists_windowCosetTerm_symbol_le [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
            ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCosetTerm n m q) q *ᵥ c)‖ ≤ ε m * nsq c := by
  filter_upwards [exists_windowCosetTerm_polarisationForm_le (L := L)] with P hP n p
  obtain ⟨C, hC⟩ := hP n
  exact P.exists_windowCosetTerm_symbol_le_of_polarisationForm_le (hC p)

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
torus `𝕋_m` of the chain, and the form `R_{j+1}` (`symbolForm`) of the
symbol `Π^{(j)}_𝒥` (`currentTermSymbol`) read at the momenta `θ` of `T^{(j+1)}`, on the field
`V_{j+1}` of the level which the plane wave `c e^{ip·y}` induces (`levelField`).  The lattice
`T^{(j+1)}` of `𝕋_m` is the top lattice of the torus `𝕋_{m + n - j}` of the chain of the step
`j + 1`, on which `Π^{(j)}_𝒥` is the limit of the coset sums.

The proof is the source's: on each torus the coset sum is `|T^{(k)}|⁻¹` times the form of the level
with the symbols of `𝒥^{(j)}` on the cosets of `p`, read on the level `j + 1` (the lift,
`star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq`); these symbols converge to
`Π^{(j)}_𝒥` at the momenta of the aliases
(`tendsto_windowLevelCurrentSymbol_reducedAliasMomentum`), the only momenta at which the field of
the level lives, so that the forms converge uniformly on the amplitudes of norm one
(`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`). -/
theorem exists_windowCurrentTerm_symbol_sub_symbolForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∀ j ≤ n, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ,
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) -
                  (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
                    symbolForm (fun θ ↦ P.currentTermSymbol j (momentum θ))
                      (levelField (P.chainScales n m) (n + 1) (j + 1) q c)‖ ≤ ε m * nsq c := by
  filter_upwards [star_dotProduct_planeWaveSymbol_windowCurrentTerm_mulVec_eq hsimple,
    tendsto_windowLevelCurrentSymbol_reducedAliasMomentum hsimple] with P hlift hconv n p hp j hj
  by_cases h : ∃ m₀, ∃ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p
  · obtain ⟨m₀, q₀, hq₀⟩ := h
    -- the symbols of the level converge at the aliases, and so do the forms
    obtain ⟨ε, hε, hbound⟩ := exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le
      (L := L) (k := n + 1) (i := j + 1) (ρ := fun m ↦ P.windowLevelCurrentSymbol n m j hj p)
      (ρ' := P.currentTermSymbol j) fun l _ ↦ by
        simpa only [Nat.add_sub_add_right] using hconv n j hj p hp m₀ q₀ hq₀ l
    refine ⟨ε, hε, fun m q hq c ↦ ?_⟩
    have hb := hbound m (P.chainScales n m) rfl (Nat.succ_le_succ hj) (Nat.le_add_left _ _) q hq c
    subst hq
    simp only [windowLevelCurrentSymbol_momentum] at hb
    rwa [hlift n m q (hp.label_ne_zero rfl) j hj c]
  · exact ⟨0, tendsto_const_nhds, fun m q hq ↦ (h ⟨m, q, hq⟩).elim⟩

/-- **The bare part, read on the bare level** (Supplement `S-prop:one-loop-window`, Step 2:
"`-F_0` … by `S-lem:level-lift`(iv) … evaluated on the lifts `a_0 H_k B` …; by
`S-lem:infinite-volume`, as `m → ∞` these sums converge to the alias sums of the symbols of
`S-prop:bare-polarisation`"): in the regime, for every step `n + 1` and every momentum `p ≢ 0`,
`2p ≢ 0` modulo `2π`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{-F_0}(q) c - |T^{(k)}|⁻¹ R_0(V_0)| ≤ ε(m) |c|²`, for the symbol at the plane wave of the
bare part (`windowBareFunctional`) at the label `q` of momentum `p` on every torus `𝕋_m` of the
chain, and the form `R_0` (`symbolForm`) of the bare symbol `Ψ_0`
(`bareSymbol`) read at the momenta `θ` of the bare lattice `T^{(0)}`, on the field `V_0` of the
level `0` which the plane wave `c e^{ip·y}` induces (`levelField`).  At the level `0` the lift of
`S-lem:level-lift`(iv) is exact on the Landau configuration, `U(B) = e^{i a_0 𝓗(B)}`; the coset sum
over the cosets of `p` in `T^{(k)}` is the sum over the aliases `p + l` of the sums of the bare
lattice over the cosets lying above the cosets `𝒪 ≠ ℤp`, which omit a set of points independent
of `m`, so that only the limit is the form of `Ψ_0`.

The proof: the lift on each torus
(`star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq`), the convergence of the
symbols of the bare level at the aliases (`tendsto_windowBareLevelSymbol_reducedAliasMomentum`),
and the convergence of the forms
(`exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le`). -/
theorem exists_windowBareFunctional_symbol_sub_symbolForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ,
            ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p → ∀ c : Fin 4 → ℂ,
              ‖star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
                  (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
                    symbolForm (fun θ ↦ bareSymbol G (momentum θ))
                      (levelField (P.chainScales n m) (n + 1) 0 q c)‖ ≤ ε m * nsq c := by
  filter_upwards [star_dotProduct_planeWaveSymbol_windowBareFunctional_mulVec_eq hsimple,
    tendsto_windowBareLevelSymbol_reducedAliasMomentum] with P hlift hconv n p hp
  by_cases h : ∃ m₀, ∃ q₀ : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q₀ = p
  · obtain ⟨m₀, q₀, hq₀⟩ := h
    -- the symbols of the bare level converge at the aliases, and so do the forms
    obtain ⟨ε, hε, hbound⟩ := exists_tendsto_inv_cellNum_pow_mul_symbolForm_levelField_sub_le
      (L := L) (k := n + 1) (i := 0) (ρ := fun m ↦ P.windowBareLevelSymbol n m p)
      (ρ' := bareSymbol G) fun l _ ↦ by
        simpa only [Nat.sub_zero] using hconv n p hp m₀ q₀ hq₀ l
    refine ⟨ε, hε, fun m q hq c ↦ ?_⟩
    have hb := hbound m (P.chainScales n m) rfl (Nat.zero_le _) (Nat.le_add_left _ _) q hq c
    subst hq
    simp only [windowBareLevelSymbol_momentum] at hb
    rwa [hlift n m q (hp.label_ne_zero rfl) c]
  · exact ⟨0, tendsto_const_nhds, fun m q hq ↦ (h ⟨m, q, hq⟩).elim⟩

/-- **The current tends to the total of its symbols** (Supplement `S-prop:one-loop-window`, Step 2,
and `S-prop:current-total`, "The lift": "the sum over `j` is `Π_{𝒥_k}`"): in the regime, for every
step `n + 1` and every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`, there are numbers `ε(m) → 0` with
`|c^* Π̂_{𝒥_k}(q) c - |T^{(k)}|⁻¹ Π_{𝒥_k}(B_+^*, B_+)| ≤ ε(m) |c|²` for the symbol at the plane wave
of the current (`windowCurrent`) at the label `q` of momentum `p` on every torus `𝕋_m` of the chain,
with the form `currentTotalForm` of the symbols `Π^{(j)}_𝒥`
(`currentTermSymbol`): the sum over the levels `j ≤ n` of
`exists_windowCurrentTerm_symbol_sub_symbolForm_le`. -/
theorem exists_windowCurrent_symbol_sub_currentTotalForm_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ, ∀ p : Fin 4 → ℝ,
      IsWindowMomentum p →
        ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ m : ℕ,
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
  refine ⟨_, hε', fun m q hq c ↦ ?_⟩
  have hsum : P.windowCurrent n m q = ∑ j ∈ range (n + 1), P.windowCurrentTerm n m q j := by
    funext B
    simp only [windowCurrent, Finset.sum_apply]
  have h₁ : star c ⬝ᵥ (planeWaveSymbol (P.windowCurrent n m q) q *ᵥ c) =
      ∑ j : Fin (n + 1), star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c) := by
    rw [hsum, planeWaveSymbol_sum _ fun j hj ↦ hJ n m q j
      (Nat.lt_succ_iff.1 (mem_range.1 hj)), sum_mulVec, dotProduct_sum]
    exact Finset.sum_range fun j ↦ star c ⬝ᵥ (planeWaveSymbol (P.windowCurrentTerm n m q j) q *ᵥ c)
  have h₂ : currentTotalForm (P.chainScales n m) (n + 1) P.currentTermSymbol q c =
      ∑ j : Fin (n + 1), (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ P.currentTermSymbol j (momentum θ))
          (levelField (P.chainScales n m) (n + 1) (j + 1) q c) := by
    rw [currentTotalForm, Finset.mul_sum]
  rw [h₁, h₂, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hbound j _ m q hq c)

end ZeroCouplingSetting

/-- **The limit of the bare part** (Supplement `S-prop:one-loop-window`, Step 2: "`-F_0` … by
`S-lem:level-lift`(iv) … evaluated on the lifts `a_0 H_k B` …; by `S-lem:infinite-volume`, as
`m → ∞` these sums converge to the alias sums of the symbols of `S-prop:bare-polarisation`, which
are `|T^{(k)}|⁻¹` times the forms `Π_{-F_0}(B_+^*, B_+)` of `S-prop:bare-from-top`"): in the regime,
for every step `n + 1` and every momentum `p ≢ 0`, `2p ≢ 0` modulo `2π`, there are numbers
`ε(m) → 0` with `|c^* Π̂_{-F_0}(q) c - Π_{-F_0}[c]| ≤ ε(m) |c|²` for the symbol at the plane wave of
the bare part (`windowBareFunctional`) at the label `q` of momentum `p` on every torus `𝕋_m` of the
chain, with the form `bareFromTopForm` of the bare symbol `Ψ̃_0`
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
          ∀ m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
              ∀ c : Fin 4 → ℂ,
                ‖star c ⬝ᵥ (planeWaveSymbol (P.windowBareFunctional n m q) q *ᵥ c) -
                    bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) p c‖ ≤
                  ε m * nsq c := by
  filter_upwards [ZeroCouplingSetting.exists_windowBareFunctional_symbol_sub_symbolForm_le
    hsimple] with P hP n p hp
  obtain ⟨ε, hε, h⟩ := hP n p hp
  refine ⟨ε, hε, fun m q hq c ↦ ?_⟩
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  have e : (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ *
        symbolForm (fun θ ↦ bareSymbol G (momentum θ))
          (levelField (P.chainScales n m) (n + 1) 0 q c) =
      bareFromTopForm (bareCurlSymbol G) (Blocks.half L (n + 1)) (momentum q) c :=
    inv_cellNum_pow_mul_symbolForm_bareSymbol_levelField_zero G hsimple _ hk
      (hp.label_ne_zero hq) c
  rw [← hq, ← e]
  exact h m q hq c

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
on every torus `𝕋_m` of the chain and on which `p` is a momentum, for every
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
              ∀ m : ℕ, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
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
    ZeroCouplingSetting.exists_windowCosetTerm_symbol_le,
    ZeroCouplingSetting.exists_windowTopFunctional_symbol_sub_le hsimple,
    ZeroCouplingSetting.exists_windowCurrent_symbol_sub_currentTotalForm_le hsimple]
    with P hR hB hwin hCT hZ hT hC
  refine ⟨hR, fun 𝒦 h𝒦 hp𝒦 ↦ ?_⟩
  obtain ⟨CT, hCT0, hCT⟩ := hCT 𝒦 h𝒦 hp𝒦
  refine ⟨CT, hCT0, fun n p hp ↦ ⟨hCT n p hp, ?_⟩⟩
  have hp0 := hp𝒦 p hp
  obtain ⟨εZ, hεZ, hZ⟩ := hZ n p
  obtain ⟨εT, hεT, hT⟩ := hT n p hp0
  obtain ⟨εB, hεB, hB⟩ := hB n p hp0
  obtain ⟨εC, hεC, hC⟩ := hC n p hp0
  refine ⟨fun m ↦ εZ m + εT m + εB m + εC m, by
    simpa using ((hεZ.add hεT).add hεB).add hεC, fun m q hq c ↦ ?_⟩
  rw [hwin n m q]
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
        add_le_add (add_le_add (add_le_add (hZ m q hq c) hA) (hB m q hq c)) (hC m q hq c)
    _ = _ := by ring

end CoreLean.WilsonLoop
