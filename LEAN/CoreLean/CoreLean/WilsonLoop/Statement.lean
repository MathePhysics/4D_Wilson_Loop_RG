module

public import CoreLean.WilsonLoop.GaugeGroup.Killing
public import CoreLean.WilsonLoop.RGConstruction

/-!
# The statement of Theorem 1.5 of [WL] ("Uniform Bound and Limit")

The lattice expectation is evaluated with the bare coupling of the RG run. The loop
normalisation is the product of its step factors up to the stopping index. `BoundAndLimit`
states the uniform bound and summable cutoff differences for this expectation.
`Nonvanishing` states the separate lower bound for the same RG construction.

`ExistentialBoundAndLimit` records the statement in construction-free form: there are the
constants of the coupling window, bare couplings, a stopping index `j_q ≥ q`, and step
coefficients, and the normalisation is built from them by `Coefficients.ofSteps`.

The statements follow [WL] in the points which tie them to the lattice theory:

* the blocking factor satisfies `L ≥ L₀(Λ_*)` with the explicit function `L₀` of
  [WL] `eq:blocking-factor-condition` (`blockingThreshold`);
* the constants of the window of the bare coupling are those of [WL] `thm:coupling-flow`,
  `b = 2 c ln L - δ'` and `b' = 2 c ln L + δ'` with `0 ≤ δ' ≤ (2/5) c ln L`, where
  `c = 11 κ / (48 π²)` is the first coefficient of the `β`-function of `G`
  (`Constants.HasOneLoopRate`, `CoreLean.GaugeGroup.oneLoopCoefficient`), and in `BoundAndLimit`
  the running couplings satisfy the window `eq:coupling-window` of that theorem
  (`RGConstruction.CouplingFlow`);
* the bare couplings `g₀(K, ḡ)` and the coefficients of the normalisation depend neither on the
  torus nor on the loops ([WL] `eq:normalisation-product`, `def:construction`), and the
  coefficients see the representation of a loop only through its character;
* the coefficients of the normalisation are sums over the steps `k ≤ K - j_q` of step
  coefficients which do not depend on the level `q`, and `q` enters only through the stopping
  index `j_q ≥ q` ([WL] `eq:normalisation-product`, `eq:mass-and-corner`,
  `Coefficients.ofSteps`).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The blocking factor ([WL] `eq:blocking-factor-condition`) -/

/-- The constant `L₀^× = 1.5 · 10⁶ · 2⁸ K_D` of [WL] `eq:blocking-factor-condition`, with
`K_D = 2 · 9⁴ · 3⁸ · 1250` (dimension `d = 4`).  With the unit constant `u_⋆ = 2⁸ K_D Λ` of
[WL] `app:constants`, `4 Λ² L₀^× = 6 · 10⁶ Λ u_⋆` is the condition `L ≥ 6 · 10⁶ Λ̄ u_⋆` of
[WL] `eq:count-conditions`, from which [WL] derives `L₀`. -/
def blockingConstant : ℝ :=
  1500000 * 2 ^ 8 * (2 * 9 ^ 4 * 3 ^ 8 * 1250)

/-- `L₀^× = 4.132485216 · 10¹⁹` at `d = 4` ([WL] `eq:blocking-factor-condition`). -/
theorem blockingConstant_four : blockingConstant = 41324852160000000000 := by
  norm_num [blockingConstant]

/-- `L₀^× > 0`. -/
theorem blockingConstant_pos : 0 < blockingConstant := by
  unfold blockingConstant
  positivity

/-- The lower bound `L₀(Λ) = max(2^52, 4 Λ² L₀^×)` on the blocking factor for loops whose
chord–arc constant is at most `Λ` ([WL] `eq:blocking-factor-condition`).  The results hold for
every odd `L ≥ L₀(Λ_*)` ([WL] `sec:results`).  The dimension is `d = 4` in `L₀^×`
(`blockingConstant`) and not a parameter, because the lattice theory of [WL] is
four-dimensional. -/
def blockingThreshold (Λ : ℝ) : ℝ :=
  max (2 ^ 52) (4 * Λ ^ 2 * blockingConstant)

/-- `L₀(Λ) ≥ 2^52`. -/
theorem two_pow_le_blockingThreshold (Λ : ℝ) : 2 ^ 52 ≤ blockingThreshold Λ :=
  le_max_left _ _

/-- `L₀` is nondecreasing on `[0, ∞)`, in particular on `[2, ∞)` ([WL] `sec:results`: "an
increasing function `L₀` on `[2, ∞)`"). -/
theorem monotoneOn_blockingThreshold : MonotoneOn blockingThreshold (Set.Ici 0) :=
  fun _ hΛ _ _ hΛΛ' ↦ max_le_max le_rfl <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ hΛΛ' 2) (by norm_num))
    blockingConstant_pos.le

/-! ### The data of an ensemble -/

/-- The type of the data of an ensemble on which the numbers `K₀` and `B` of Theorem 1.5 may
depend ([WL] `thm:main`, last sentence): for each loop its character, the ratio
`P(Cᵢ)/r(Cᵢ)`, and the number `P_q(Cᵢ)` of its bonds.  The length of the list is the number of
the loops. -/
abbrev EnsembleData (G : GaugeGroup N) := List ((G.carrier → ℂ) × ℝ × ℕ)

/-- The data of an ensemble on which `K₀` and `B` may depend. -/
def Ensemble.data {n : ℕ} (E : Ensemble n G) : EnsembleData G :=
  E.loops.map fun p ↦ (p.2.character, p.1.isolationRatio, p.1.perimeter)

/-- The left side `∑ᵢ (P_q(Cᵢ)² + P(Cᵢ)/r(Cᵢ))` of [WL] `eq:nonvanishing-length`. -/
def Ensemble.lengthSum {n : ℕ} (E : Ensemble n G) : ℝ :=
  (E.loops.map fun p ↦ (p.1.perimeter : ℝ) ^ 2 + p.1.isolationRatio).sum

/-- The data of [WL] `prop:nonvanishing` at one level: "`ḡ₁ ∈ (0, γ₀]` and a function
`ℓ : [0, ∞) × (0, ḡ₁] → [0, ∞]`, nonincreasing in its first argument and with `ℓ(c, ḡ) → ∞` as
`ḡ → 0` for every `c`". -/
structure NonvanishingData (γ₀ : ℝ) where
  /-- The bound `ḡ₁` on the coupling. -/
  gbar₁ : ℝ
  /-- The bound `ℓ(c, ḡ)` on the lengths of the loops. -/
  ℓ : ℝ → ℝ → ℝ
  /-- `ḡ₁ > 0`. -/
  gbar₁_pos : 0 < gbar₁
  /-- `ḡ₁ ≤ γ₀`. -/
  gbar₁_le : gbar₁ ≤ γ₀
  /-- `ℓ` is nonincreasing in its first argument. -/
  ℓ_anti_left : ∀ c c' g, 0 ≤ c → c ≤ c' → 0 < g → g ≤ gbar₁ → ℓ c' g ≤ ℓ c g
  /-- `ℓ(c, ḡ) → ∞` as `ḡ → 0`, for every `c`. -/
  ℓ_tendsto : ∀ c M, 0 ≤ c → ∃ g₂, 0 < g₂ ∧ ∀ g, 0 < g → g ≤ g₂ → M ≤ ℓ c g

/-! ### The statement -/

/-- The conclusion [WL] `eq:main-bound` of Theorem 1.5 for the sequence `W = (W_K(𝒞))_K`:
`sup_{K ≥ K₀} |W_K| ≤ B` and `∑_{K ≥ K₀} |W_{K+1} - W_K| < ∞`. -/
def MainBound (W : ℕ → ℂ) (K₀ : ℕ) (B : ℝ) : Prop :=
  (∀ K, K₀ ≤ K → ‖W K‖ ≤ B) ∧ Summable fun K ↦ ‖W (K₀ + K + 1) - W (K₀ + K)‖

/-- Theorem 1.5 of [WL] for the specified RG construction.  Its running couplings have the
coupling flow of [WL] `thm:coupling-flow` for the first coefficient `c` of the `β`-function of
`G` (`RGConstruction.CouplingFlow`): the constants of the window are those of the theorem
(`Constants.HasOneLoopRate`), and for every `ḡ ∈ (0, γ₀]` and every cutoff `K` the run ends at
`g_K = ḡ` and satisfies the window `eq:coupling-window` for `0 ≤ k ≤ l ≤ K`, so that the bare
couplings `g₀(K, ḡ)` lie in the window `eq:bare-coupling-window`
(`RGConstruction.CouplingFlow.inWindow`).  For every `ḡ ∈ (0, γ₀]`, on every torus and at every
level, the renormalised expectations of the ensembles with admissible loops at a level
`q ≥ q_♯(c_𝒞, ḡ)` satisfy `eq:main-bound`.  The running couplings do not depend on the torus
(`RGConstruction.runningCoupling`).

In [WL] the running couplings are defined from the coefficients `β` of the construction
(`def:construction`, `eq:beta-definition`).  Here they are data of the `RGConstruction`,
constrained only by the coupling flow. -/
def BoundAndLimit {L : ℕ} [NeZero L] [CompactSpace G.carrier]
    (rg : RGConstruction G L) (Λstar : ℝ) : Prop :=
  rg.CouplingFlow G.oneLoopCoefficient ∧
  ∀ gbar : ℝ, 0 < gbar → gbar ≤ rg.constants.γ₀ →
    ∀ mT q : ℕ, 1 ≤ mT + q →
      ∃ (K₀ : EnsembleData G → ℕ) (B : EnsembleData G → ℝ),
        ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
          rg.constants.qsharp E.repConst gbar ≤ q →
          rg.stoppingIndex gbar q < K₀ E.data ∧
            MainBound (rg.renormExpect mT q gbar E) (K₀ E.data) (B E.data)

/-- The separate nonvanishing result of [WL] for the same RG construction. -/
def Nonvanishing {L : ℕ} [NeZero L] [CompactSpace G.carrier]
    (rg : RGConstruction G L) (Λstar : ℝ) : Prop :=
  ∀ mT : ℕ, ∃ nv : ℕ → NonvanishingData rg.constants.γ₀,
    ∀ (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ →
      ∀ q : ℕ, 1 ≤ mT + q → gbar ≤ (nv q).gbar₁ →
        ∃ K₀ : EnsembleData G → ℕ,
          ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar → E.SmallDiameter →
            E.lengthSum ≤ (nv q).ℓ E.repConst gbar →
            rg.constants.qsharp E.repConst gbar ≤ q ∧ rg.stoppingIndex gbar q < K₀ E.data ∧
              ∀ K, K₀ E.data ≤ K → 1 / 2 ≤ ‖rg.renormExpect mT q gbar E K‖

/-- The conclusions of [WL] Theorem 1.5 (`thm:main`) and of [WL] `prop:nonvanishing` for the
lattice theory of the gauge group `G`, in construction-free form.

For every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` (`blockingThreshold`) there are the constants
of the theorem, whose window is that of [WL] `thm:coupling-flow` for the first coefficient `c` of
the `β`-function of `G`, bare couplings `g₀(K, ḡ)` in this window, a stopping index `j_q ≥ q`, and
step coefficients, all independent of the torus and of the loops, the step coefficients also
independent of the level, such that on every torus the bound, the limit, and the nonvanishing of
[WL] hold for the normalisation `Coefficients.ofSteps` built from them. -/
def ExistentialBoundAndLimit (G : GaugeGroup N) [CompactSpace G.carrier] : Prop :=
  -- "there is an increasing function `L₀` on `[2, ∞)`, defined in
  -- `eq:blocking-factor-condition`, and we fix `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`" (`sec:results`);
  -- `L` is odd (`sec:lattice-theory`)
  ∀ (Λstar : ℝ) (L : ℕ) [NeZero L], 2 ≤ Λstar → Odd L → blockingThreshold Λstar ≤ L →
  -- "There are `γ₀ > 0` and a function `q_♯` …" (`thm:main`); the constants of the window
  -- (`eq:bare-coupling-window`), which are `b = 2 c ln L - δ'` and `b' = 2 c ln L + δ'`
  -- (`thm:coupling-flow`)
  ∃ c : Constants, c.HasOneLoopRate G.oneLoopCoefficient L ∧
  -- the bare couplings `g₀(K, ḡ)` (`eq:bare-coupling-window`), the stopping index `j_q ≥ q`
  -- (`def:stopping-index`), and the step coefficients of the normalisation
  -- (`eq:mass-and-corner`), which depend on `ḡ` and neither on the torus nor on the loops
  -- (`eq:normalisation-product`, `def:construction`); the step coefficients do not depend on the
  -- level either ("the step factors themselves do not depend on it", after
  -- `def:renormalised-expectation`)
  ∃ (g₀ : ℝ → ℕ → ℝ) (j : ℝ → ℕ → ℕ)
    (μ : ℝ → ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (ζ : ℝ → ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
    (∀ gbar : ℝ, 0 < gbar → gbar ≤ c.γ₀ → c.InWindow gbar (g₀ gbar) ∧ ∀ q, q ≤ j gbar q) ∧
  -- the torus `T = 2 L^{m_T} u` (`sec:lattice-theory`)
  ∀ mT : ℕ,
  -- "There are `ḡ₁ ∈ (0, γ₀]` and a function `ℓ` …, which depend only on the constants of the
  -- construction, `Λ_*`, `q`, and `T/u`" (`prop:nonvanishing`)
  ∃ nv : ℕ → NonvanishingData c.γ₀,
  -- "such that the following holds for every `ḡ ∈ (0, γ₀]`" (`thm:main`)
  ∀ gbar : ℝ, 0 < gbar → gbar ≤ c.γ₀ →
  -- a level: "an integer `q ≥ 0` with `m_T + q ≥ 1`" (`def:loop-ensemble`)
  ∀ q : ℕ, 1 ≤ mT + q →
  -- "`K₀` and `B` depend on …, on `ḡ`, `q`, and `T/u`, and on `𝒞` through `n`, the characters,
  -- the ratios `P(Cᵢ)/r(Cᵢ)`, and the numbers `P_q(Cᵢ)`" (`thm:main`)
  ∃ (K₀ : EnsembleData G → ℕ) (B : EnsembleData G → ℝ),
  -- "every loop ensemble `𝒞` at a level `q` … whose loops are admissible" (`thm:main`)
  ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
    -- Theorem 1.5: if `q ≥ q_♯(c_𝒞, ḡ)` (`eq:level-condition`), then `eq:main-bound` holds,
    -- for cutoffs `K ≥ K₀ > j_q` (`def:renormalised-expectation`)
    (c.qsharp E.repConst gbar ≤ q →
      j gbar q < K₀ E.data ∧
        MainBound (renormExpect L mT q (g₀ gbar) (.ofSteps L (j gbar) (μ gbar) (ζ gbar)) E)
          (K₀ E.data) (B E.data)) ∧
    -- `prop:nonvanishing`: if `ḡ ≤ ḡ₁`, the loops have small diameter, and
    -- `eq:nonvanishing-length` holds, then `q ≥ q_♯(c_𝒞, ḡ)` and `|W_K(𝒞)| ≥ 1/2` for
    -- `K ≥ K₀(𝒞)`
    (gbar ≤ (nv q).gbar₁ → E.SmallDiameter →
      E.lengthSum ≤ (nv q).ℓ E.repConst gbar →
      c.qsharp E.repConst gbar ≤ q ∧
      ∀ K, K₀ E.data ≤ K →
        1 / 2 ≤ ‖renormExpect L mT q (g₀ gbar) (.ofSteps L (j gbar) (μ gbar) (ζ gbar)) E K‖)

end WilsonLoop

end CoreLean
