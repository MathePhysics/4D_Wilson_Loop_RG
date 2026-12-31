module

public import CoreLean.WilsonLoop.Proof.CoreRunBridges
public import CoreLean.WilsonLoop.Proof.CoreRunMass

/-!
# The densities of a tube history on a single torus

## Main definitions

* `ROperationConstants`: the numbers of the operations which the construction fixes for all
  orders, histories and tori: `β`, `M₀`, `a_⋆`, the numbers `s₀` of the lumped terms (with the
  smallness of the boxes) and `c_⋆`.
* `ParameterConstants.TubeSetting.HistoryRun` records a run of the Core and two sequences of
  coefficients. `HistoryRun.IsWL` relates them to a history of the tube and to the constants of
  the construction.
* `HistoryRun.coeff` and `HistoryRun.IsFlow`: the exponent of the step factor along a history, and
  the flow condition `x_{j+1} = x_j − β_{j+1} − β^c_{j+1}` ([WL] `def:construction`).

## Main statements

* `HistoryRun.IsWL.isCoefficient` reads both coefficients from the constructed densities: each is
  a coefficient of the family that its density carries. `IsWL.isRefCoeff` gives the fine-lattice
  version under the block-size bound.
* `HistoryRun.IsWL.stepFactor_fresh`: the step factor of the Core is the exponent of
  [WL] `eq:history-factor` on a nonnegative history.
* `HistoryRun.isPositive` and `totalMass_ne_top` hold for every run. On a flow,
  `IsWL.totalMass_eq_initial_of_isFlow` uses Core `lem:r-integrals` for conservation of mass.

## Implementation notes

* The entries `β j` and `βc j` belong to step `j + 1`, as in [WL] `eq:history-factor` and
  `TubeSetting.historyCoeff`. A run need not follow the flow. All densities are read using the
  specifications of `StepFrame.Run`.
* **What `IsWL` pins.** The numbers of the steps (those of the history), the constants `κ`, `κ₀`,
  `E^c_0`, `c_θ`, `c_h` of `DensityConstructionConstants`, the numbers of the operations (the depth
  `N_j` of [WL] `def:depth`, the thresholds `δ'_j`, and `β`, `M₀`, `a_⋆` of `ROperationConstants`),
  the numbers `s₀` of the lumped terms (with the smallness of the boxes), the constant `c_⋆` of
  `thm:r-operation`(vi), and the reference
  length. These constants are parameters of `IsWL`, so that a statement which quantifies them
  before the history and the torus has them uniform, as [WL] `prop:construction-admissible` says.
* **What `IsWL` leaves open.** The coefficients `β`, `βc` are those of the fresh densities' own
  families; their identification with the infinite-volume limits of [WL] `eq:beta-definition` and
  with the families that the step makes is open. The range `r_m` of the mean ([WL]
  `def:construction`) is not pinned.
* **One set of step constants.** A run has one `StepConsts` for all its steps, as the step worlds of
  `exists_stepWorld_tori_uniform` do.

## References

[WL] `def:construction`, `thm:densities`, `prop:construction-admissible`, `def:depth`,
`eq:history-factor`. Core `thm:inductive`, `thm:step-density`, `thm:r-operation`, `def:admissible`,
`def:reference-coefficient`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

variable {C : CubeSystem} {Φ : StepFrame C G}

/-- Convert a frame coefficient to fine-lattice units (Core `def:reference-coefficient`).
Its witness supplies the old family. Only this conversion uses the inequality of
`def:block-size` which selects the rate `1/(4M)`. -/
theorem IsCoefficient.isRefCoeff_of_stepWorld
    {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    {j : ℕ} {hj : j + 1 ≤ C.k} {E₀ β : ℝ} (h : Φ.IsCoefficient E E₀ β (j + 1) hj)
    (𝒲 : StepWorld Φ) (hE : 0 < E₀) (hδ : (C.M : ℝ)⁻¹ ≤ Φ.ref.δ₆) :
    Φ.c.IsRefCoeff Φ.refCoeff ((C.L : ℝ) ^ C.k * Φ.ℓr) hj (E (j + 1) hj) E₀ β :=
  (DensityConstants.isRefCoeff_iff_isCoefficient 𝒲 hE hδ h.choose h.choose_spec.1 β).2 h

end StepFrame

/-- **The numbers of the operations fixed with the constants of the construction** (Core
`thm:r-operation`, `def:admissible`, `lem:box-cutoffs`; [WL] `prop:construction-admissible`): the
number `β` of the cascade, the cutoff `M₀`, the constant `a_⋆` of the regularity of the data, the
numbers `s₀` of the lumped terms (`LumpedNumbers`, among them the smallness of the boxes), and the
positive constant `c_⋆` of the mass of a component
(`thm:r-operation`(vi)). They are common to all orders, and chosen before the torus and the
history, as in `exists_construction`. The depth and the thresholds `δ'_j` of an order are not
constants: they are read off the numbers of the steps (`StepFrame.IsOperationNumbers`). -/
structure ROperationConstants where
  /-- The number `β` of the cascade (Core `def:cascade`). -/
  β : ℝ
  /-- The cutoff `M₀` of the boxes (Core `lem:box-cutoffs`). -/
  M₀ : ℝ
  /-- The constant `a_⋆` of the regularity of the data in the treated components. -/
  aStar : ℝ
  /-- The numbers of the lumped terms (Core `def:left-behind`), among them the smallness `s₀` of
  the boxes. -/
  s₀ : LumpedNumbers
  /-- The constant `c_⋆` of the bound `exp(-c_⋆ ℓ_n^{p_⋆} / 8)` of Core `thm:r-operation`(vi). -/
  cstar : ℝ
  cstar_pos : 0 < cstar

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

variable (G) in
/-- Data for [WL] `def:construction` on the torus of `S`, up to the order of `S`. The relation to a
history and to the constants of the construction is `HistoryRun.IsWL`. -/
structure HistoryRun (S : PC.TubeSetting) where
  /-- Frame of the Core on the torus of the tube. -/
  Φ : StepFrame S.cubeSystem G
  /-- Parameters of the operations by order. -/
  op : ℕ → ROperationParams
  /-- The bound `28 ≤ L` under which `StepFrame.Run` takes the operations. -/
  hL : 28 ≤ S.cubeSystem.L
  /-- The numbers of the lumped terms, among them the smallness of the boxes. -/
  s₀ : LumpedNumbers
  /-- Constants of the steps, one choice for all the steps of the run. -/
  K : StepConsts G
  /-- Both the fresh and the resulting densities, with the step and operation identities. -/
  run : Φ.Run op hL s₀ K S.k le_rfl
  /-- First coefficient of step `j + 1` at index `j`. -/
  β : ℕ → ℝ
  /-- Second coefficient of step `j + 1` at index `j`. -/
  βc : ℕ → ℝ

namespace HistoryRun

variable {S : PC.TubeSetting} (R : S.HistoryRun G)

/-- The density `ϱʰ_n` after the operation ([WL] `thm:densities`). -/
def density (n : ℕ) (hn : n ≤ S.k) : IndexedDensity S.cubeSystem G n hn :=
  R.run.after n hn

/-- The initial density is the bare density at the frame couplings ([WL] `thm:densities`). -/
@[simp] theorem density_zero (h : 0 ≤ S.k) :
    (R.density 0 h).density = Density.initial R.Φ.s.g :=
  R.run.zero

/-- The properties of a density of the construction (Core `thm:inductive`(ii)). -/
theorem isConstructed (n : ℕ) (hn : n ≤ S.k) :
    R.Φ.IsConstructed (StepFrame.operationWidth R.op n) (R.density n hn) :=
  R.run.after_isConstructed n hn

/-- Positivity term by term ([WL] `thm:densities`(i)). -/
theorem isPositive (n : ℕ) (hn : n ≤ S.k) :
    (R.density n hn).density.toDensityExpansion.IsPositive :=
  (R.isConstructed n hn).isPositive

/-- The total mass at every order is finite ([WL] `thm:densities`(i)). -/
theorem totalMass_ne_top (n : ℕ) (hn : n ≤ S.k) : (R.density n hn).density.totalMass ≠ ∞ :=
  (R.isConstructed n hn).totalMass_ne_top

/-- **The exponent `c_{j+1}` of the factor of the step `j + 1`** along `x` ([WL]
`eq:history-factor`): `x_j − x_{j+1} − β_{j+1} − β^c_{j+1}` with the coefficients of the run
(`TubeSetting.historyCoeff`). -/
def coeff (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  historyCoeff (fun i _ ↦ R.β i + R.βc i) x j

/-- **`x` follows the flow of the run up to the order `n`** ([WL] `def:construction`): the
exponents of the steps before `n` vanish. -/
def IsFlow (x : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ j < n, R.coeff x j = 0

/-- The flow condition in the form `x_{j+1} = x_j − β_{j+1} − β^c_{j+1}`
([WL] `def:construction`). -/
theorem isFlow_iff {x : ℕ → ℝ} {n : ℕ} :
    R.IsFlow x n ↔ ∀ j < n, x (j + 1) = x j - (R.β j + R.βc j) :=
  forall₂_congr fun j _ ↦ historyCoeff_eq_zero_iff _ x j

/-- **A run is a run of the construction on the history `x`** ([WL] `def:construction`,
`thm:densities`, `prop:construction-admissible`; Core `thm:r-operation`), with the constants `K` of
the densities and the constants `O` of the operations: the frame belongs to the numbers of the
steps of `x`, the operations have the numbers of Core `def:admissible` and the constants `O`, the
reference length is half the side of the torus, the two sequences are the coefficients of the
fresh densities, and every operation has the clauses of `thm:r-operation` with `c_⋆` of `O` and
`p_⋆ = 2p₁ − 14r`. The coefficients are not yet identified with the infinite-volume limits of
[WL] `eq:beta-definition` (see the module docstring). -/
structure IsWL (x : ℕ → ℝ) (K : DensityConstructionConstants) (O : ROperationConstants) :
    Prop where
  /-- The frame belongs to the numbers of the steps of `x` with the reference couplings of the
  tube, and to the constants of `K` (Core `thm:step-density`, `def:admissible`; [WL]
  `def:construction`, `prop:construction-admissible`). -/
  isFor : R.Φ.IsFor ((S.parameterSystem x).stepNumbers S.ref) K.κ K.terms.κ₀ K.terms.Ec₀ K.cθ K.ch
  /-- The operations have the depth `N_j` of [WL] `def:depth`, the thresholds `δ'_j` of Core
  `def:admissible`, and the constants `β`, `M₀`, `a_⋆` of `O` (Core `thm:r-operation`). -/
  isOperationNumbers :
    R.Φ.IsOperationNumbers R.op PC.admissibleConstants.thresholdData O.β O.M₀ O.aStar
  /-- The constants of the frame carry the operations of the run. -/
  op_eq : R.Φ.c.op = R.op
  /-- The constants of the frame carry the smallness of the boxes of the run. -/
  boxSmallness_eq : R.Φ.c.boxSmallness = R.s₀.smallness
  /-- The numbers of the lumped terms are those of the constants `O`. -/
  s₀_eq : R.s₀ = O.s₀
  /-- Half the side, in units of the last scale ([WL] `lem:infinite-volume`(i)). -/
  refLength_eq : R.Φ.ℓr = ellT L S.mT / 2
  /-- The first coefficient of the step `j + 1` is that of the fresh density ([WL]
  `eq:beta-split`). -/
  β_eq : ∀ j (hj : j < S.k), (R.run.fresh j hj).density.couplings.β (j + 1) = R.β j
  /-- The second coefficient of the step `j + 1` is that of the fresh density ([WL]
  `eq:beta-split`). -/
  βc_eq : ∀ j (hj : j < S.k), (R.run.fresh j hj).density.couplings.βc (j + 1) = R.βc j
  /-- Core `thm:r-operation` at every order, with the constant `c_⋆` of `O`. -/
  hasOperation : ∀ j (hj : j < S.k),
    R.Φ.HasOperation R.op R.hL R.s₀ R.K O.cstar (2 * PC.p₁ - 14 * PC.r)
      (R.run.fresh j hj) (R.density (j + 1) hj)

namespace IsWL

variable {R} {x : ℕ → ℝ} {K : DensityConstructionConstants} {O : ROperationConstants}
  (h : R.IsWL x K O)
include h

/-- The frame numbers are admissible with any common upper bound of the reference couplings
([WL] `prop:construction-admissible`). -/
theorem isAdmissible (hx : S.tube.IsHistory S.K S.k x) {γ : ℝ} (hγ : 0 < γ)
    (hle : ∀ j ≤ S.k, S.ref j ≤ γ) :
    R.Φ.s.IsAdmissible { PC.admissibleConstants.thresholdData with γ := γ, γ_pos := hγ }
      S.cubeSystem := by
  rw [h.isFor.s_eq]
  exact isAdmissible_stepNumbers_of_le hx hγ hle

/-- The couplings of every density are those of the history on the scales of the frame
([WL] `def:construction`). -/
theorem coupling_eq (n : ℕ) (hn : n ≤ S.k) (j : ℕ) (hj : j ≤ S.k) :
    (R.density n hn).density.couplings.coupling j = (S.parameterSystem x).coupling j := by
  rw [(R.isConstructed n hn).isStepDensity.coupling_eq j hj, h.isFor.s_eq,
    ParameterSystem.stepNumbers_g]

/-- **The factor of a step is that of [WL] `eq:history-factor`**: the number
`g_j⁻² − g_{j+1}⁻² − β_{j+1} − β^c_{j+1}` of the Core's step is the exponent `c_{j+1}` of the
history, where `x_j, x_{j+1} ≥ 0` (for a negative entry `g = x^{-1/2}` is `0`). -/
theorem stepFactor_fresh {j : ℕ} (hj : j < S.k) (hx₀ : 0 ≤ x j) (hx₁ : 0 ≤ x (j + 1)) :
    R.Φ.stepFactor (R.run.fresh j hj) = R.coeff x j := by
  rw [StepFrame.stepFactor, h.β_eq j hj, h.βc_eq j hj, h.isFor.s_eq, coeff, historyCoeff,
    ParameterSystem.stepNumbers_g, ParameterSystem.stepNumbers_g, parameterSystem_coupling,
    parameterSystem_coupling, inv_pow, inv_pow, inv_inv, inv_inv, Real.sq_sqrt hx₀,
    Real.sq_sqrt hx₁]
  ring

/-- **The two coefficients are coefficients of the families of the density after the operation**
(Core `thm:step-density`, `thm:r-operation`(ii)): `R.β j` and `R.βc j` are coefficients of the
two families of regular terms that `ϱ_{j+1}` carries at the scale `j + 1`. This holds because they
are the fresh density's own coefficients (`β_eq`, `βc_eq`), and the operation keeps the families
and the coefficients. It is not [WL] `lem:infinite-volume`(i): identifying `R.β j` with the
infinite-volume limit of [WL] `eq:beta-definition`, and the families with those that the step
makes, is open. -/
theorem isCoefficient {j : ℕ} (hj : j < S.k) :
    R.Φ.IsCoefficient (R.density (j + 1) hj).density.couplings.E R.Φ.c.E₀ (R.β j) (j + 1) hj ∧
    R.Φ.IsCoefficient (R.density (j + 1) hj).density.couplings.Ec (R.Φ.c.Ec (j + 1))
      (R.βc j) (j + 1) hj := by
  have hs := (R.run.fresh_isConstructed j hj).isStepDensity
  rw [density, (R.run.isOperationOf j hj).couplings_eq, ← h.β_eq j hj, ← h.βc_eq j hj]
  exact ⟨hs.coefficient _ le_rfl (Nat.le_add_left 1 j),
    hs.coefficientC _ le_rfl (Nat.le_add_left 1 j)⟩

/-- The frame reference length in units of the fine lattice ([WL] `lem:infinite-volume`(i)). -/
theorem refLength_mul : (L : ℝ) ^ S.k * R.Φ.ℓr = S.cubeSystem.size / 2 := by
  rw [h.refLength_eq, S.cast_size, mul_div_assoc]

/-- The lower bound of Core `thm:step-density` in fine-lattice units on an admitting torus. -/
theorem le_refLength_mul (ha : S.Admits) :
    32 * (S.cubeSystem.M : ℝ) * (L : ℝ) ^ S.k ≤ (L : ℝ) ^ S.k * R.Φ.ℓr :=
  ha.thirtyTwo_mul_le_half_size.trans_eq h.refLength_mul.symm

/-- Both coefficients in fine-lattice units, with the reference length half the side (Core
`def:reference-coefficient`; the form of [WL] `lem:infinite-volume`(i), for the coefficients of
`isCoefficient`). Use the world on the step sequence supplied by Core `exists_stepWorld_tori`.
The rate comparison of `def:block-size` is explicit since the world does not supply it. -/
theorem isRefCoeff {j : ℕ} (hj : j < S.k)
    (hD : R.Φ.SeqAgree (R.Φ.atStep hj).D₀) (𝒲 : StepWorld (R.Φ.atStep hj))
    (hδ : (S.cubeSystem.M : ℝ)⁻¹ ≤ R.Φ.ref.δ₆) :
    R.Φ.c.IsRefCoeff R.Φ.refCoeff (S.cubeSystem.size / 2) hj
        ((R.density (j + 1) hj).density.couplings.E (j + 1) hj) R.Φ.c.E₀ (R.β j) ∧
    R.Φ.c.IsRefCoeff R.Φ.refCoeff (S.cubeSystem.size / 2) hj
        ((R.density (j + 1) hj).density.couplings.Ec (j + 1) hj) (R.Φ.c.Ec (j + 1)) (R.βc j) := by
  rw [← h.refLength_mul]
  obtain ⟨hb, hc⟩ := h.isCoefficient hj
  exact ⟨(hb.withSeq hD).isRefCoeff_of_stepWorld 𝒲 𝒲.E₀_pos hδ,
    (hc.withSeq hD).isRefCoeff_of_stepWorld 𝒲 (𝒲.Ec_pos _ hj (Nat.le_add_left 1 j)) hδ⟩

/-- The mass on a nonnegative flow is the bare mass under Core `lem:r-integrals`
([WL] `thm:densities`(i), `sec:two-integrals`). -/
theorem totalMass_eq_initial_of_isFlow [ConnectedSpace G.carrier] {n : ℕ} (hn : n ≤ S.k)
    (hr : R.run.HasRIntegralsSteps n hn) (hx : ∀ j ≤ n, 0 ≤ x j) (hf : R.IsFlow x n) :
    (R.density n hn).density.totalMass =
      (Density.initial (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling).totalMass := by
  rw [density, R.run.totalMass_eq_initial hn hr, h.isFor.s_eq,
    funext (ParameterSystem.stepNumbers_g _ _)]
  intro j hj
  rw [h.stepFactor_fresh _ (hx j hj.le) (hx (j + 1) hj)]
  exact hf j hj

end IsWL

end HistoryRun

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
