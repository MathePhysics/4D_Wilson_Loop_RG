import CoreLean.WilsonLoop.Proof.ConstructionConstants
import CoreLean.WilsonLoop.Proof.CouplingFlow
import CoreLean.WilsonLoop.Proof.CouplingWindow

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

* `CoreLean.WilsonLoop.FlowData`: the constants and the coefficients of the flow.
* `CoreLean.WilsonLoop.FlowData.invSq`: the inverse squares `x_k = g_k⁻²` of the running
  couplings of the target `(K, ḡ)`.
* `CoreLean.WilsonLoop.FlowData.runningCoupling`: the running couplings `g_k = x_k^{-1/2}`.
* `CoreLean.WilsonLoop.FlowData.rgConstruction`: the `RGConstruction` with these couplings, the
  constants, the stopping index, and the level threshold of [WL], and given step coefficients.

## Main results

* `CoreLean.WilsonLoop.FlowData.isHistory_invSq`, `CoreLean.WilsonLoop.FlowData.invSq_self`,
  `CoreLean.WilsonLoop.FlowData.invSq_succ`: the numbers `x_k` form a history of the tube of the
  target, `x_K = ḡ⁻²`, and `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)`.
* `CoreLean.WilsonLoop.FlowData.couplingFlow`: **[WL] `thm:coupling-flow`**, for every choice of
  the step coefficients.

## Implementation notes

The coefficients of [WL] are those of the densities of its construction
(`eq:beta-definition`), which are not yet defined in Lean.  A `FlowData` contains coefficient
functions and the two properties of them which the proof of the coupling flow uses, and nothing
which ties them to the densities; in particular constant coefficients `β = b_{k+1} = A` form a
`FlowData`.  The theorems of this file hold for every `FlowData`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The data from which [WL] derives the coupling flow, for the blocking factor `L`: the
constants of the construction, the coefficients `b_{k+1}` at zero coupling with the window of
[WL] `thm:one-loop-window`, and, for every target `(K, ḡ)` with `ḡ ∈ (0, γ₀]`, coefficients
`β_{k+1} + β^c_{k+1}` on the histories of the tube of the target with the two properties of
[WL] `prop:coefficients`. -/
structure FlowData (L : ℕ) extends ConstructionConstants L where
  /-- `bz k` is the coefficient `b_{k+1}` at zero coupling ([WL] `eq:beta-split`).  It does not
  depend on the target. -/
  bz : ℕ → ℝ
  /-- `β K gbar k` is the coefficient `β_{k+1} + β^c_{k+1}` of the tube of the target `(K, ḡ)`,
  a function of the history `(x₀, …, x_k)` ([WL] `eq:beta-definition`, l.1069-1077). -/
  β : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ
  /-- [WL] `thm:one-loop-window`: `|∑_{j=m+1}^{n} b_j - 2 c (n - m) ln L| ≤ C_W` for
  `0 ≤ m < n`. -/
  abs_sum_bz_sub_le : ∀ m n : ℕ, m < n →
    |∑ j ∈ Finset.Ico m n, bz j - A * ((n : ℝ) - m)| ≤ CW
  /-- [WL] `prop:coefficients`(ii): the coefficient of the step `k + 1 ≤ K` is continuous on
  the histories `H_k` of the tube of the target. -/
  continuousOn_β : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ toConstructionConstants.γ₀)
    (k : ℕ), k < K →
    ContinuousOn (β K gbar k) ((ConstructionConstants.tube hg hle).histories K k)
  /-- [WL] `prop:coefficients`(i): `|β_{k+1}(h) + β^c_{k+1}(h) - b_{k+1}| ≤ δ'` for the
  histories `h ∈ H_k` of the tube of the target. -/
  abs_β_sub_le : ∀ (K : ℕ) (gbar : ℝ) (hg : 0 < gbar) (hle : gbar ≤ toConstructionConstants.γ₀)
    (k : ℕ), k < K → ∀ x ∈ (ConstructionConstants.tube hg hle).histories K k,
    |β K gbar k x - bz k| ≤ δ

namespace FlowData

open ConstructionConstants

variable {L : ℕ} (F : FlowData L)

/-- The inverse squares `x_k = g_k⁻²` of the running couplings of the target `(K, ḡ)`, for
`ḡ ∈ (0, γ₀]`: the flow `x_{k+1} = x_k - β_{k+1}(x₀, …, x_k)` which starts at the inverse square
`g₀(K, ḡ)⁻²` of the bare coupling, the smallest initial value for which the flow is a history of
the tube of the target and ends at `ḡ⁻²` ([WL] `def:construction` and l.1142).  For other `ḡ`
the value is `0`. -/
def invSq (K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ :=
  if h : 0 < gbar ∧ gbar ≤ F.γ₀ then
    flow (F.β K gbar) ((tube h.1 h.2).bareInvSq K (F.β K gbar)) k
  else 0

/-- The running coupling `g_k = x_k^{-1/2}` of the target `(K, ḡ)` ([WL] `def:construction`).
It does not depend on the torus, whose exponent is the first argument. -/
def runningCoupling (_mT K : ℕ) (gbar : ℝ) (k : ℕ) : ℝ := (√(F.invSq K gbar k))⁻¹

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
  (tube hg hle).bareInvSq_mem_of_oneLoop (A := F.A) (δ := F.δ) rfl rfl K (F.β K gbar) F.bz
    (F.continuousOn_β K gbar hg hle) (F.abs_β_sub_le K gbar hg hle)
    fun m n hmn _ ↦ F.abs_sum_bz_sub_le m n hmn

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
[WL], the running couplings of the flow, and the given step coefficients. -/
def rgConstruction {N : ℕ} (G : GaugeGroup N)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    RGConstruction G L :=
  F.toParameters.rgConstruction G F.runningCoupling stepMass stepCorner

/-- **[WL] `thm:coupling-flow`**: for every `ḡ ∈ (0, γ₀]` and every `K` the running couplings
of the target `(K, ḡ)` are positive, `g_K = ḡ`, and they satisfy the window
[WL] `eq:coupling-window`, with `b = 2 c ln L - δ'`, `b' = 2 c ln L + δ'`.  The step
coefficients do not enter. -/
theorem couplingFlow {N : ℕ} (G : GaugeGroup N)
    (stepMass : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
    (stepCorner : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ) :
    (F.rgConstruction G stepMass stepCorner).CouplingFlow :=
  RGConstruction.couplingFlow_of_histories fun _ gbar hg hle K ↦
    ⟨F.toTubeClass, tube hg hle, F.invSq K gbar, rfl, rfl, rfl, rfl, isHistory_invSq hg hle K,
      invSq_self hg hle K, fun _ _ ↦ rfl⟩

end FlowData

end WilsonLoop

end CoreLean
