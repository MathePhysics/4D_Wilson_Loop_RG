module

public import CoreLean.WilsonLoop.Proof.ConstructionConstants
public import CoreLean.WilsonLoop.Proof.CouplingFlow
public import CoreLean.WilsonLoop.Proof.CouplingWindow

/-!
# The coupling flow of the construction

The proof of [WL] `thm:coupling-flow` (Section 4.2) takes from the construction two results
about the coefficients `β_{k+1} + β^c_{k+1}` of the flow of the tube of a target `(K, ḡ)`, which
are functions on the histories `H_k` of the tube:

* [WL] `prop:coefficients`: they are continuous on `H_k` and differ from the coefficients
  `b_{k+1}` at zero coupling by at most `δ'`;
* [WL] `thm:one-loop-window`: `|∑_{j=m+1}^{n} b_j - 2 c (n - m) ln L| ≤ C_W` for `m < n`.

This file collects the constants of the construction and coefficients with these two properties
in a structure, `CoreLean.WilsonLoop.FlowData`.  From such data it *defines* the running
couplings as [WL] does (the flow of the coefficients which starts at the smallest bare coupling
for which it ends at `ḡ`), and it *proves* [WL] `thm:coupling-flow` for them, in the form
`RGConstruction.CouplingFlow`.

## Main definitions

* `CoreLean.WilsonLoop.FlowData`: the constants and the coefficients of the flow, for a given
  first coefficient `c₁` of the `β`-function, with `A = 2 c₁ ln L`, and given coefficients `b` at
  zero coupling.
* `CoreLean.WilsonLoop.FlowData.invSq`: the inverse squares `x_k = g_k⁻²` of the running
  couplings of the target `(K, ḡ)`.
* `CoreLean.WilsonLoop.FlowData.runningCoupling`: the running couplings `g_k = x_k^{-1/2}`.
* `CoreLean.WilsonLoop.FlowData.rgConstruction`: the `RGConstruction` with these couplings, the
  constants, the stopping index, and the level threshold of [WL], and given step coefficients.

## Main results

* `CoreLean.WilsonLoop.FlowData.isHistory_invSq`, `CoreLean.WilsonLoop.FlowData.invSq_self`,
  `CoreLean.WilsonLoop.FlowData.invSq_succ`: the numbers `x_k` form a history of the tube of the
  target, `x_K = ḡ⁻²`, and `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)`.
* `CoreLean.WilsonLoop.FlowData.hasOneLoopRate`: the constants of the window are
  `b = 2 c₁ ln L - δ'`, `b' = 2 c₁ ln L + δ'`.
* `CoreLean.WilsonLoop.FlowData.couplingFlow`: **[WL] `thm:coupling-flow`**, for every choice of
  the step coefficients.

## Implementation notes

The coefficients `β_{k+1} + β^c_{k+1}` of [WL] are those of the densities of its construction
(`eq:beta-definition`), which are not yet defined in Lean.  A `FlowData` contains coefficient
functions and the two properties of them which the proof of the coupling flow uses, and nothing
which ties them to the densities; in particular for constant `b_{k+1} = A`, constant coefficients
`β = A` form a `FlowData`.  The coefficients `b` at zero coupling are a parameter of the structure:
the construction defines them (`CoreLean.WilsonLoop.zeroCouplingCoeff`, `Core/ZeroCoupling.lean`),
and the root of the proof takes `FlowData` at those.  The theorems of this file hold for every
`FlowData` and every `b`.

The decrease per step at zero coupling is pinned: `A = 2 c₁ ln L` (the field `A_eq`), where
`c₁` is a parameter of the structure.  [WL] takes `c₁ = c = 11 κ / (48 π²)`
(`eq:one-loop-coefficient`, `CoreLean.GaugeGroup.oneLoopCoefficient`); the proof of the coupling
flow does not use its value.  The constants of `ConstructionConstants`, which the lemmas of
[WL] Section 3 use, keep `A` as a free number with `A > 0`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The data from which [WL] derives the coupling flow, for the first coefficient `c₁` of the
`β`-function, the blocking factor `L` and the coefficients `b k = b_{k+1}` at zero coupling
([WL] `eq:beta-split`; in the construction `zeroCouplingCoeff`): the constants of the
construction, with the decrease `A = 2 c₁ ln L` per step at zero coupling, the window of
[WL] `thm:one-loop-window` for `b` with the constant `C_W` of the constants, and, for every target
`(K, ḡ)` with `ḡ ∈ (0, γ₀]`, coefficients `β_{k+1} + β^c_{k+1}` on the histories of the tube of the
target with the two properties of [WL] `prop:coefficients`.  The coefficients `b` are a parameter:
they do not depend on the target, and the construction defines them. -/
structure FlowData (c₁ : ℝ) (L : ℕ) (b : ℕ → ℝ) extends ConstructionConstants L where
  /-- `A = 2 c₁ ln L`: the decrease of the inverse square of the coupling per step at zero
  coupling ([WL] `thm:coupling-flow`, `thm:one-loop-window`). -/
  A_eq : A = 2 * c₁ * Real.log L
  /-- `β K gbar k` is the coefficient `β_{k+1} + β^c_{k+1}` of the tube of the target `(K, ḡ)`,
  a function of the history `(x₀, …, x_k)` ([WL] `eq:beta-definition`). -/
  β : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ
  /-- [WL] `thm:one-loop-window`: `|∑_{j=m+1}^{n} b_j - 2 c (n - m) ln L| ≤ C_W` for
  `0 ≤ m < n`. -/
  abs_sum_b_sub_le : ∀ m n : ℕ, m < n →
    |∑ j ∈ Finset.Ico m n, b j - A * ((n : ℝ) - m)| ≤ CW
  /-- [WL] `prop:coefficients`(ii): the coefficient of the step `k + 1 ≤ K` is continuous on
  the histories `H_k` of the tube of the target. -/
  continuousOn_β : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ toConstructionConstants.γ₀)
    (k : ℕ), k < K →
    ContinuousOn (β K gbar k) ((ConstructionConstants.tube hg hle).histories K k)
  /-- [WL] `prop:coefficients`(i): `|β_{k+1}(h) + β^c_{k+1}(h) - b_{k+1}| ≤ δ'` for the
  histories `h ∈ H_k` of the tube of the target. -/
  abs_β_sub_le : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ toConstructionConstants.γ₀)
    (k : ℕ), k < K → ∀ x ∈ (ConstructionConstants.tube hg hle).histories K k,
    |β K gbar k x - b k| ≤ δ

namespace FlowData

open ConstructionConstants

variable {c₁ : ℝ} {L : ℕ} {b : ℕ → ℝ} (F : FlowData c₁ L b)

/-- The inverse squares `x_k = g_k⁻²` of the running couplings of the target `(K, ḡ)`, for
`ḡ ∈ (0, γ₀]`: the flow `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)` which starts at the inverse square
`g₀(K, ḡ)⁻²` of the bare coupling, the smallest initial value for which the flow is a history of
the tube of the target and ends at `ḡ⁻²` ([WL] `def:construction` and the proof of
`thm:coupling-flow`).  For other `ḡ` the value is `0`. -/
def invSq (K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ :=
  if h : 0 < gbar ∧ gbar ≤ F.γ₀ then
    flow (F.β K gbar) ((tube h.1 h.2).bareInvSq K (F.β K gbar)) k
  else 0

/-- The running coupling `g_k = x_k^{-1/2}` of the target `(K, ḡ)` ([WL] `def:construction`).
It does not depend on the torus. -/
def runningCoupling (K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ := (√(F.invSq K gbar k))⁻¹

section Target

variable {F} {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ F.γ₀)
include hg hle

theorem invSq_eq (K k : ℕ) :
    F.invSq K gbar k = flow (F.β K gbar) ((tube hg hle).bareInvSq K (F.β K gbar)) k := by
  unfold invSq
  split_ifs with h
  · rfl
  · exact absurd ⟨hg, hle⟩ h

/-- The inverse square of the bare coupling is a solution: its flow is a history of the tube of
the target and ends at `ḡ⁻²` ([WL] Section 4.2). -/
theorem bareInvSq_mem (K : ℕ) :
    (tube hg hle).bareInvSq K (F.β K gbar) ∈ (tube hg hle).flowSolutions K (F.β K gbar) :=
  (tube hg hle).bareInvSq_mem_of_oneLoop (A := F.A) (δ := F.δ) rfl rfl K (F.β K gbar) b
    (F.continuousOn_β K gbar hg hle) (F.abs_β_sub_le K gbar hg hle)
    fun m n hmn _ ↦ F.abs_sum_b_sub_le m n hmn

/-- The inverse squares of the running couplings of a target form a history of its tube: this is
the window [WL] `eq:coupling-window`. -/
theorem isHistory_invSq (K : ℕ) : (tube hg hle).IsHistory K K (F.invSq K gbar) := by
  have h : F.invSq K gbar = flow (F.β K gbar) ((tube hg hle).bareInvSq K (F.β K gbar)) :=
    funext fun k ↦ invSq_eq hg hle K k
  rw [h]
  exact (bareInvSq_mem hg hle K).1

/-- `x_K = ḡ⁻²`: the last running coupling is `ḡ`. -/
theorem invSq_self (K : ℕ) : F.invSq K gbar K = gbar ^ (-2 : ℤ) := by
  rw [invSq_eq hg hle]
  exact (bareInvSq_mem hg hle K).2

/-- `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)`: the running couplings are those of the flow
([WL] `def:construction`).  The coefficient is evaluated at the sequence
`(x₀, …, x_k, x_k, …)`. -/
theorem invSq_succ (K k : ℕ) :
    F.invSq K gbar (k + 1) = F.invSq K gbar k -
      F.β K gbar k (flowState (F.β K gbar) ((tube hg hle).bareInvSq K (F.β K gbar)) k) := by
  rw [invSq_eq hg hle, invSq_eq hg hle, flow_succ]

end Target

/-- The RG construction with the constants, the stopping index, and the level threshold of
[WL] for the bound `γ_♯` on the coupling of the stopping scale, the running couplings of the flow,
and the given step coefficients. -/
def rgConstruction {N : ℕ} (G : GaugeGroup N) (γs : StoppingCouplingBound)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    RGConstruction G L :=
  (F.toParameters γs).rgConstruction G F.runningCoupling stepMass stepCorner

/-- The constants of the window of the RG construction are `b = A - δ' = 2 c₁ ln L - δ'` and
`b' = A + δ' = 2 c₁ ln L + δ'`, with `0 ≤ δ' ≤ A / 5 = (2/5) c₁ ln L` ([WL] `thm:coupling-flow`,
`eq:flow-gamma`). -/
theorem hasOneLoopRate {N : ℕ} (G : GaugeGroup N) (γs : StoppingCouplingBound)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    (F.rgConstruction G γs stepMass stepCorner).constants.HasOneLoopRate c₁ L :=
  F.toConstructionConstants.hasOneLoopRate_constants F.A_eq γs

/-- **[WL] `thm:coupling-flow`**: the constants of the window are `b = 2 c₁ ln L - δ'`,
`b' = 2 c₁ ln L + δ'`, and for every `ḡ ∈ (0, γ₀]` and every `K` the running couplings of the
target `(K, ḡ)` are positive, `g_K = ḡ`, and they satisfy the window
[WL] `eq:coupling-window`.  The step coefficients do not enter. -/
theorem couplingFlow {N : ℕ} (G : GaugeGroup N) (γs : StoppingCouplingBound)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    (F.rgConstruction G γs stepMass stepCorner).CouplingFlow c₁ :=
  RGConstruction.couplingFlow_of_histories (F.hasOneLoopRate G γs stepMass stepCorner)
    fun gbar hg hle K ↦
    ⟨F.toTubeClass, tube hg hle, F.invSq K gbar, rfl, rfl, rfl, rfl, isHistory_invSq hg hle K,
      invSq_self hg hle K, fun _ _ ↦ rfl⟩

end FlowData

end WilsonLoop

end CoreLean
