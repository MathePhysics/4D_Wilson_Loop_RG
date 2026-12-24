module

public import CoreLean.WilsonLoop.Geometry
public import CoreLean.WilsonLoop.GaugeGroup

@[expose] public section

/-!
# RG construction data and Wilson loop normalisation

The bare coupling and the step factors of a single construction determine the
renormalised lattice expectation. The product of step factors satisfies the
perimeter-and-corner formula of [WL].

The running couplings and the coefficients of the normalisation depend neither on the loops nor
on the torus ([WL] `def:construction` and `eq:normalisation-product`), and the coefficients
depend on the representation of a loop only through its character: the running couplings of an
`RGConstruction` are functions of the cutoff `K`, the coupling `ḡ`, and the step, and the
coefficients (`Coefficients`, `RGConstruction.stepMass`, `RGConstruction.stepCorner`) are
indexed by the characters `χ : G → ℂ`.

`RGConstruction.CouplingFlow` is [WL] `thm:coupling-flow` for the running couplings of an
`RGConstruction`, and `RGConstruction.CouplingFlow.inWindow` derives from it the window
`eq:bare-coupling-window` of the bare coupling.

## Implementation notes

* [WL] `thm:coupling-flow` is stated for `K ≥ 1`.  `Constants.InWindow` asks for the window at
  every `K`, and `CouplingFlow` therefore includes `K = 0`, the run without steps, where it says
  that the coupling `g₀(0, ḡ)` is `ḡ`.
* `CouplingFlow c₁` is stated for a number `c₁`, the first coefficient of the `β`-function,
  because the proof of the coupling flow does not use its value.  [WL] `thm:coupling-flow` is
  `CouplingFlow c` with `c = 11 κ / (48 π²)` (`CoreLean.GaugeGroup.oneLoopCoefficient`).
-/

noncomputable section

open scoped BigOperators

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The normalisation ([WL] `prop:normalisation-structure`) -/

/-- Perimeter coefficients `m_{v,K}` and corner coefficients `z_{v,w,K}`.  They depend on the
cutoff `K`, the level `q`, the character `χ`, and the orientations, and neither on the loop nor
on the torus ([WL] `eq:mass-and-corner`, `eq:normalisation-product`).  They also depend on `ḡ`,
`L`, and the constants of the construction.  They are indexed by functions `χ : G → ℂ`, so that
they see a representation only through its character `Irrep.character`. -/
structure Coefficients (G : GaugeGroup N) where
  /-- `m K q χ v`: the coefficient of a bond of the lattice `𝕋_K` of orientation `v`. -/
  m : ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ
  /-- `z K q χ v w`: the coefficient of a corner with the incoming orientation `v` and the
  outgoing orientation `w`. -/
  z : ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ

/-- `log κ_K^{(q)}(C, χ) = ∑_v N_v^{(0)}(C) m_{v,K} + ∑_{c ∈ 𝒦(C)} z_{v_c,w_c,K}`
([WL] `eq:normalisation-structure`).  Here `N_v^{(0)}(C)` is the number of the bonds of
orientation `v` of `C` as a path of `𝕋_K`: each bond of `𝕋_q` consists of `L ^ (K - q)` bonds
of `𝕋_K`. -/
def Coefficients.logKappa (κ : Coefficients G) (L K q : ℕ) {n : ℕ} (C : Loop n)
    (χ : G.carrier → ℂ) : ℂ :=
  (C.orients.map fun v ↦ (L ^ (K - q) : ℂ) * κ.m K q χ v).sum +
    (C.corners.map fun c ↦ κ.z K q χ c.1 c.2).sum

/-- The normalisation `κ_K^{(q)}(C, χ)` of a loop at level `q` at the cutoff `K`
([WL] `eq:normalisation-product`, `def:normalisation`). -/
def Coefficients.kappa (κ : Coefficients G) (L K q : ℕ) {n : ℕ} (C : Loop n)
    (χ : G.carrier → ℂ) : ℂ :=
  Complex.exp (κ.logKappa L K q C χ)

/-- **The coefficients of the normalisation given by step coefficients** and a stopping index
`j` ([WL] `eq:mass-and-corner`): `m_{v,K} = ∑_{k=1}^{K - j_q} L^{-(k-1)} μ_{K,k}(χ, v)` and
`z_{v,w,K} = ∑_{k=1}^{K - j_q} ζ_{K,k}(χ, v, w)`.  The step coefficients `μ` and `ζ` do not depend
on the level `q`, which enters only through the stopping index `j_q`, the number of the steps
([WL] `eq:normalisation-product` and the remark after `def:renormalised-expectation`).

This form records the shape of the normalisation in [WL] (`eq:normalisation-product`,
`eq:level-change`), but it is equivalent in strength to coefficients which depend freely on `q`:
the step coefficients may depend on the cutoff `K`, and `j` is only bounded below.  Both forms
are faithful to `prop:normalisation-structure`. -/
def Coefficients.ofSteps (L : ℕ) (j : ℕ → ℕ) (μ : ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (ζ : ℕ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) : Coefficients G where
  m K q χ v := ∑ k ∈ Finset.range (K - j q), ((L : ℂ) ^ k)⁻¹ * μ K (k + 1) χ v
  z K q χ v w := ∑ k ∈ Finset.range (K - j q), ζ K (k + 1) χ v w

/-! ### The renormalised expectation ([WL] `def:renormalised-expectation`) -/

section RenormExpect

variable [CompactSpace G.carrier]

abbrev renormExpectWith (L mT q : ℕ) [NeZero L] (g₀ : ℕ → ℝ)
    (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ)
    (κ : Loop (2 * L ^ (mT + q)) → Irrep G → ℂ) : ℂ :=
  expect G (L ^ (K - q) * (2 * L ^ (mT + q))) ((g₀ K) ^ (-2 : ℤ))
      (E.observable (L ^ (K - q))) /
    (E.loops.map fun p ↦ κ p.1 p.2).prod

/-- The renormalised expectation `W_K(𝒞) = 𝔼_K[W_𝒞] / ∏ᵢ κ_K^{(q)}(Cᵢ, χᵢ)` of an ensemble at
level `q`, for `K ≥ q`.  The lattice `𝕋_q` has `2 * L ^ (m_T + q)` sites per side, the lattice
`𝕋_K` has `L ^ (K - q)` times as many, and `𝔼_K` is the expectation of the lattice theory on
`𝕋_K` at the bare coupling `g₀ K` ([WL] `sec:lattice-theory`). -/
def renormExpect (L mT q : ℕ) [NeZero L] (g₀ : ℕ → ℝ) (κ : Coefficients G)
    (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ) : ℂ :=
  renormExpectWith L mT q g₀ E K fun C π ↦ κ.kappa L K q C π.character

end RenormExpect

/-! ### The constants -/

/-- The constants of [WL] Theorem 1.5 and of the window of the bare coupling: `γ₀`, the
constants `b ≤ b'` and `C_W` of `eq:bare-coupling-window`, and the level threshold
`q_♯ : [0, ∞) × (0, γ₀] → ℕ`, which is "nondecreasing in each argument and, for every `c`, equal
to `0` for all sufficiently small `ḡ`" (`thm:main`). -/
structure Constants where
  /-- The bound `γ₀` on the coupling `ḡ`. -/
  γ₀ : ℝ
  /-- The constant `b` of the lower bound of the window. -/
  b : ℝ
  /-- The constant `b'` of the upper bound of the window. -/
  b' : ℝ
  /-- The constant `C_W` of the window. -/
  CW : ℝ
  /-- The level threshold `q_♯(c, ḡ)`. -/
  qsharp : ℝ → ℝ → ℕ
  /-- `γ₀ > 0`. -/
  γ₀_pos : 0 < γ₀
  /-- `b > 0`. -/
  b_pos : 0 < b
  /-- `b ≤ b'`. -/
  b_le : b ≤ b'
  /-- `C_W ≥ 0`. -/
  CW_nonneg : 0 ≤ CW
  /-- `q_♯` is nondecreasing in its first argument. -/
  qsharp_mono_left : ∀ c c' g, 0 ≤ c → c ≤ c' → 0 < g → g ≤ γ₀ → qsharp c g ≤ qsharp c' g
  /-- `q_♯` is nondecreasing in its second argument. -/
  qsharp_mono_right : ∀ c g g', 0 ≤ c → 0 < g → g ≤ g' → g' ≤ γ₀ → qsharp c g ≤ qsharp c g'
  /-- For every `c`, `q_♯(c, ḡ) = 0` for all sufficiently small `ḡ`. -/
  qsharp_eq_zero : ∀ c, 0 ≤ c → ∃ g₁, 0 < g₁ ∧ ∀ g, 0 < g → g ≤ g₁ → qsharp c g = 0

/-- The constants of the window are those of [WL] `thm:coupling-flow` for the first coefficient
`c₁` of the `β`-function and the blocking factor `L`: `b = 2 c₁ ln L - δ'` and
`b' = 2 c₁ ln L + δ'` with `0 ≤ δ' ≤ (2/5) c₁ ln L`.  In [WL] `c₁` is the number `c` of
`eq:one-loop-coefficient` (`CoreLean.GaugeGroup.oneLoopCoefficient`). -/
def Constants.HasOneLoopRate (c : Constants) (c₁ : ℝ) (L : ℕ) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 2 / 5 * (c₁ * Real.log L) ∧ c.b = 2 * c₁ * Real.log L - δ ∧
    c.b' = 2 * c₁ * Real.log L + δ

/-- The bare couplings `g₀ K = g₀(K, ḡ)` are positive and lie in the window
`ḡ⁻² + b K - C_W ≤ g₀(K, ḡ)⁻² ≤ ḡ⁻² + b' K + C_W` ([WL] `eq:bare-coupling-window`). -/
def Constants.InWindow (c : Constants) (gbar : ℝ) (g₀ : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, 0 < g₀ K ∧ gbar ^ (-2 : ℤ) + c.b * K - c.CW ≤ (g₀ K) ^ (-2 : ℤ) ∧
    (g₀ K) ^ (-2 : ℤ) ≤ gbar ^ (-2 : ℤ) + c.b' * K + c.CW

/-! ### The RG construction -/

/-- The data of the RG construction used by the Wilson loop results in [WL].
The step coefficients are the combined perimeter and corner coefficients of
`eq:step-factor`, including the contribution from the large-field operation at its steps. -/
structure RGConstruction (G : GaugeGroup N) (L : ℕ) where
  constants : Constants
  /-- `runningCoupling K gbar k` is the coupling `g_k` at step `k` of the run at cutoff `K` for
  the coupling `ḡ` at the unit scale.  It does not depend on the torus ([WL] `def:construction`). -/
  runningCoupling : ℕ → ℝ → ℕ → ℝ
  /-- The stopping index `j_q` for the given reference coupling and level. -/
  stoppingIndex : ℝ → ℕ → ℕ
  level_le_stoppingIndex : ∀ gbar q, 0 < gbar → gbar ≤ constants.γ₀ → q ≤ stoppingIndex gbar q
  /-- The coefficient per traversal of the preceding lattice, indexed by cutoff,
  reference coupling, step, normalised character, and orientation. -/
  stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ
  /-- The coefficient per corner, with the incoming and outgoing orientations. -/
  stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ

namespace RGConstruction

variable {L : ℕ} (rg : RGConstruction G L)

/-- The bare coupling `g₀(K, ḡ)`: the initial coupling of the run at cutoff `K`. -/
def bareCoupling (gbar : ℝ) (K : ℕ) : ℝ :=
  rg.runningCoupling K gbar 0

/-- The mass coefficient for step `j + 1` in units of one bond of the fine lattice. -/
def fineStepMass (K : ℕ) (gbar : ℝ) (j : ℕ) (χ : G.carrier → ℂ) (v : Fin 4 × Bool) : ℂ :=
  ((L : ℂ) ^ j)⁻¹ * rg.stepMass K gbar (j + 1) χ v

/-- The step factor for step `j + 1` of a loop read at level `q`. -/
def stepFactor (K q : ℕ) (gbar : ℝ) (j : ℕ) {n : ℕ} (C : Loop n) (π : Irrep G) : ℂ :=
  Complex.exp
    ((C.orients.map fun v ↦ (L ^ (K - q) : ℂ) * rg.fineStepMass K gbar j π.character v).sum +
      (C.corners.map fun c ↦ rg.stepCorner K gbar (j + 1) π.character c.1 c.2).sum)

/-- The product of step factors through step `K - j_q` ([WL] `def:normalisation`). -/
def normalisation (K q : ℕ) (gbar : ℝ) {n : ℕ} (C : Loop n) (π : Irrep G) : ℂ :=
  ∏ j ∈ Finset.range (K - rg.stoppingIndex gbar q), rg.stepFactor K q gbar j C π

/-- The sums of the step coefficients through step `K - j_q` in
[WL] `eq:mass-and-corner`. -/
def coefficients (gbar : ℝ) : Coefficients G :=
  .ofSteps L (rg.stoppingIndex gbar) (fun K ↦ rg.stepMass K gbar) (fun K ↦ rg.stepCorner K gbar)

private theorem sum_list_map_sum {α : Type*} (s : Finset ℕ) (xs : List α) (f : α → ℕ → ℂ) :
    (∑ j ∈ s, (xs.map (fun x ↦ f x j)).sum) =
      (xs.map (fun x ↦ ∑ j ∈ s, f x j)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

/-- The perimeter-and-corner formula for the product of step factors. -/
theorem normalisation_eq_kappa (K q : ℕ) (gbar : ℝ) {n : ℕ} (C : Loop n) (π : Irrep G) :
    rg.normalisation K q gbar C π = (rg.coefficients gbar).kappa L K q C π.character := by
  unfold normalisation stepFactor fineStepMass Coefficients.kappa Coefficients.logKappa coefficients
    Coefficients.ofSteps
  rw [← Complex.exp_sum]
  simp only [Finset.sum_add_distrib, sum_list_map_sum, Finset.mul_sum]

/-! ### The coupling flow ([WL] `thm:coupling-flow`) -/

section CouplingFlow

/-- The coupling flow, [WL] `thm:coupling-flow`, for the first coefficient `c₁` of the
`β`-function: the constants of the window are `b = 2 c₁ ln L - δ'` and `b' = 2 c₁ ln L + δ'` with
`0 ≤ δ' ≤ (2/5) c₁ ln L` (`Constants.HasOneLoopRate`), and for every `ḡ ∈ (0, γ₀]` and every
`K`, the running couplings `g₀, …, g_K` of the run at the cutoff `K` are positive, `g_K = ḡ`, and
for `0 ≤ k ≤ l ≤ K`

`ḡ⁻² + b (K - k) - C_W ≤ g_k⁻² ≤ ḡ⁻² + b' (K - k) + C_W` and `g_k⁻² ≥ g_l⁻² - C_W`

([WL] `eq:coupling-window`). -/
def CouplingFlow (c₁ : ℝ) : Prop :=
  rg.constants.HasOneLoopRate c₁ L ∧
  ∀ gbar : ℝ, 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ K : ℕ,
    rg.runningCoupling K gbar K = gbar ∧
    ∀ k : ℕ, k ≤ K →
      0 < rg.runningCoupling K gbar k ∧
      gbar ^ (-2 : ℤ) + rg.constants.b * (K - k : ℕ) - rg.constants.CW ≤
        (rg.runningCoupling K gbar k) ^ (-2 : ℤ) ∧
      (rg.runningCoupling K gbar k) ^ (-2 : ℤ) ≤
        gbar ^ (-2 : ℤ) + rg.constants.b' * (K - k : ℕ) + rg.constants.CW ∧
      ∀ l : ℕ, k ≤ l → l ≤ K →
        (rg.runningCoupling K gbar l) ^ (-2 : ℤ) - rg.constants.CW ≤
          (rg.runningCoupling K gbar k) ^ (-2 : ℤ)

variable {rg} {c₁ : ℝ}

/-- The constants of the window of a coupling flow are those of [WL] `thm:coupling-flow` for
`c₁`. -/
theorem CouplingFlow.hasOneLoopRate (h : rg.CouplingFlow c₁) :
    rg.constants.HasOneLoopRate c₁ L :=
  h.1

/-- The run at the cutoff `K` reaches the coupling `ḡ` at its last step: `g_K = ḡ`. -/
theorem CouplingFlow.runningCoupling_self (h : rg.CouplingFlow c₁) {gbar : ℝ}
    (hg : 0 < gbar) (hg' : gbar ≤ rg.constants.γ₀) (K : ℕ) :
    rg.runningCoupling K gbar K = gbar :=
  (h.2 gbar hg hg' K).1

/-- The window `eq:bare-coupling-window` of the bare coupling is the case `k = 0` of
[WL] `eq:coupling-window`. -/
theorem CouplingFlow.inWindow (h : rg.CouplingFlow c₁) {gbar : ℝ}
    (hg : 0 < gbar) (hg' : gbar ≤ rg.constants.γ₀) :
    rg.constants.InWindow gbar (rg.bareCoupling gbar) := by
  intro K
  obtain ⟨hpos, hlow, hupp, -⟩ := (h.2 gbar hg hg' K).2 0 (Nat.zero_le K)
  exact ⟨hpos, by simpa [bareCoupling] using hlow, by simpa [bareCoupling] using hupp⟩

end CouplingFlow

variable [NeZero L] [CompactSpace G.carrier]

/-- The renormalised expectation for the coupling and step factors of the same construction. -/
def renormExpect (mT q : ℕ) (gbar : ℝ) (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ) : ℂ :=
  renormExpectWith L mT q (rg.bareCoupling gbar) E K (rg.normalisation K q gbar)

theorem renormExpect_eq (mT q : ℕ) (gbar : ℝ) (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ) :
    rg.renormExpect mT q gbar E K =
      WilsonLoop.renormExpect L mT q (rg.bareCoupling gbar) (rg.coefficients gbar) E K := by
  simp only [renormExpect, WilsonLoop.renormExpect, renormExpectWith, normalisation_eq_kappa]

end RGConstruction

end WilsonLoop

end CoreLean
