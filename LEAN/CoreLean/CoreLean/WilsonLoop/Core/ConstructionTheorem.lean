module

public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Core.StepDensityTheorem

/-!
# The theorem on the operation

Core (`BALABAN_CORE.tex`), `thm:r-operation` with `thm:step-density` and `thm:inductive`(i), (ii). The proof of `thm:r-operation` proceeds jointly with `thm:inductive`: it uses the densities of all earlier orders with
the bounds of their components, and the frame of the step and that of the operation are the same. So the two are stated together, for a sequence of densities.

* `StepFrame.IsConstructed`: the properties which every density of the construction has.
* `StepFrame.Run`: a sequence `ϱ_0, …, ϱ_n` of densities, each formed from the one before by a step and an operation.
* `StepFrame.IsOperationNumbers`: the depths, the thresholds, and the widths of the operations.
* `StepFrame.HasOperation`: the conclusion of `thm:r-operation`.
* `exists_construction`: the theorem. Its proof is open.

## The clauses of `thm:r-operation`

(i) and (ii) are `StepFrame.IsOperationOf`; that `𝐑ϱ` is a density, with (iv), (vii), and the locality of `prop:operation-locality`, is `StepFrame.IsConstructed`; (iii) is `HasOperation.new_family`; the part of (iv) on the
terms which are kept is `HasOperation.kept_boundary`; the form of the measure in (v) is `StepFrame.IsOperationTermOf`; and (vi) is `HasOperation.component_mass`. The bound (vi) is stated for a component of the second class of a term.
Every small and old component is one for some choice, and the integral there has the further factors of the measure of the component, which are at most one.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The sum of a family of `𝐑`-terms and of one of a larger width** (Core, `def:other-terms`(i)): the terms of the first family are taken at the restrictions of the pairs. -/
def RTermFamily.addWide {n : ℕ} [NeZero n] {π : CubeGrid n} (R R' : RTermFamily N π) (h : R.width ≤ R'.width) : RTermFamily N π where
  width := R'.width
  domain X := {q | q ∈ R'.domain X ∧ q.restrict (π.unionSites_mono (enlargeIter_mono_left h X)) ∈ R.domain X}
  toFun X q := R X (q.restrict (π.unionSites_mono (enlargeIter_mono_left h X))) + R' X q

namespace StepFrame

variable (Φ : StepFrame C G)

/-- **A density of the construction** (Core, `thm:inductive`(ii)): a density of the class, invariant, whose terms have local states, and which is local with the width `w`; the marks which are not trivial belong to cubes
of the region of large fields. -/
structure IsConstructed {n : ℕ} {hn : n ≤ C.k} (w : ℕ) (ϱ : IndexedDensity C G n hn) : Prop where
  isStepDensity : Φ.IsStepDensity ϱ.rTerms ϱ.density
  isSymmetric : Φ.IsSymmetric ϱ.rTerms ϱ.density
  stateLocal : ∀ i, (ϱ.form i).StateLocal
  isLocal : ϱ.indexing.IsLocal Φ.c ϱ.form w
  index_eq : ∀ i (q : C.HistorySlot n hn), ¬ q.sites ⊆ (ϱ.density.term i).label.Z n → ϱ.index i q = .trivial

/-- The difference of the couplings and the coefficients of the step to the order `n + 1`, the number of the factor `F_{n+1}`. -/
def stepFactor {n : ℕ} {hn : n + 1 ≤ C.k} (ϱ : IndexedDensity C G (n + 1) hn) : ℝ :=
  (Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - ϱ.density.couplings.β (n + 1) - ϱ.density.couplings.βc (n + 1)

variable (op : ℕ → ROperationParams)

/-- The width of the density of the order `n` after its operation (the remark after `prop:operation-locality`). -/
def operationWidth : ℕ → ℕ
  | 0 => 3
  | n + 1 => max (3 * (op (n + 1)).width + 3) 101

/-- **The numbers of the operations** (Core, `def:admissible`, `thm:r-operation`): the depth and the threshold of each order, one choice of the other constants for all orders, and the widths, which are those of the fresh
densities (`prop:step-locality`). -/
structure IsOperationNumbers (D : ThresholdData) (β M₀ aStar : ℝ) : Prop where
  depth : ∀ j ≤ C.k, ∀ N₀ N, Φ.s.IsDepth D C j N₀ N → (op j).depth = N
  δ'_eq : ∀ j ≤ C.k, (op j).δ' = Φ.s.δ' D
  β_eq : ∀ j, (op j).β = β
  M₀_eq : ∀ j, (op j).M₀ = M₀
  aStar_eq : ∀ j, (op j).aStar = aStar
  width_eq : ∀ j < C.k, (op (j + 1)).width = max ⌈(operationWidth op j * C.R j : ℚ) / (C.L * C.R (j + 1))⌉₊ 10 + 2

variable (hL : 28 ≤ C.L) (s₀ : ℝ) (K : StepConsts G)

/-- **A sequence of densities of the construction** (Core, `thm:inductive`): `ϱ_0` is the initial density, and `ϱ_{j+1} = 𝐑 F_{j+1} T ϱ_j`, with the fresh density `F_{j+1} T ϱ_j`. -/
structure Run (n : ℕ) (hn : n ≤ C.k) where
  /-- The densities `ϱ_j`, after the operation. -/
  after : ∀ j (hj : j ≤ n), IndexedDensity C G j (hj.trans hn)
  /-- The fresh densities `F_{j+1} T ϱ_j`. -/
  fresh : ∀ j (hj : j < n), IndexedDensity C G (j + 1) (Nat.succ_le_of_lt (hj.trans_le hn))
  zero : (after 0 n.zero_le).density = Density.initial Φ.s.g
  index_zero : ∀ i q, (after 0 n.zero_le).index i q = .trivial
  isStepOf : ∀ j (hj : j < n), Φ.IsStepOf (hj.trans_le hn) K (Φ.stepFactor (fresh j hj)) (after j hj.le) (fresh j hj)
  isOperationOf : ∀ j (hj : j < n), Φ.IsOperationOf hL (op (j + 1)) s₀ (fresh j hj) (after (j + 1) hj)
  after_isConstructed : ∀ j (hj : j ≤ n), Φ.IsConstructed (operationWidth op j) (after j hj)
  fresh_isConstructed : ∀ j (hj : j < n), Φ.IsConstructed (op (j + 1)).width (fresh j hj)
  fresh_isFresh : ∀ j (hj : j < n), Φ.IsFresh (hj.trans_le hn) (fresh j hj).rTerms (fresh j hj).density

/-- The last density of a sequence. -/
abbrev Run.last {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : ℝ} {K : StepConsts G} {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) : IndexedDensity C G n hn := 𝓡.after n le_rfl

/-- **`ϱ` is the fresh density of the construction after the sequence** (Core, `thm:step-density`, `prop:step-locality`). -/
structure Run.IsNext {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : ℝ} {K : StepConsts G} {n : ℕ} (hk : n < C.k) (𝓡 : Φ.Run op hL s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk) : Prop where
  isStepOf : Φ.IsStepOf hk K (Φ.stepFactor ϱ) 𝓡.last ϱ
  isConstructed : Φ.IsConstructed (op (n + 1)).width ϱ
  isFresh : Φ.IsFresh hk ϱ.rTerms ϱ.density

/-- The value of the relic term of the region `r` at a field. -/
def _root_.CoreLean.WilsonLoop.CoreTerm.relicValue {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G) {r : ℕ × Finset (Site C.size)} (hr : r ∈ t.label.relics) (x : t.Field) : ℂ :=
  (t.relicTerm r hr).term {(t.relicTerm r hr).cube} (PairOn.ofCurrent (C.spacing 0) c.hG _ (t.backgroundConfig x)) (t.fluct x) (t.pending x) 1 fun i ↦ t.boundaryField x (i + 1)

/-- **The conclusion of `thm:r-operation`** for a fresh density `ϱ` of the order `n`: there is a density `ϱ' = 𝐑ϱ` of the construction with the clauses (i)–(vii). -/
structure HasOperation {n : ℕ} {hn : n ≤ C.k} (P : ROperationParams) (cstar pstar : ℝ) (ϱ ϱ' : IndexedDensity C G n hn) : Prop where
  /-- (i), (ii), (v) -/
  isOperationOf : Φ.IsOperationOf hL P s₀ ϱ ϱ'
  /-- `𝐑ϱ` is a density of the construction, with (iv), (vii), and the width of `prop:operation-locality`. -/
  isConstructed : Φ.IsConstructed (max (3 * P.width + 3) 101) ϱ'
  /-- (iii) The family at the scale `n` is the old one and a new one of the width `3` with the bound `½ϱ_n`. -/
  new_family : ∃ (R' : RTermFamily N (C.pi n hn)) (h : (ϱ.rTerms n hn).width ≤ R'.width), R'.width = 3 ∧ ϱ'.rTerms n hn = (ϱ.rTerms n hn).addWide R' h ∧
    R'.IsBounded G (fun X ↦ Φ.Sp.pairs n (R'.sites X) (Φ.c.fR * Φ.c.α₀ n) (Φ.c.fR * Φ.c.α₁ n)) (C.r n hn) (Φ.c.ϱ n / 2) Φ.c.κ
  /-- (iv) The boundary terms of the lower scales are those of the old term whose supports do not meet a treated component; the terms at the other domains vanish. -/
  kept_boundary : ∀ i' p, ϱ'.index i' = operationIndex ϱ P p → p.2.2.choice.first = ∅ → ∃ φ : (ϱ'.density.term i').Pending → (ϱ.density.term p.1).Pending,
    ∀ (j : Fin n), (j : ℕ) + 1 < n → ∀ X ∈ (ϱ'.density.term i').label.boundaryDomains j,
      if Disjoint (((ϱ.density.term p.1).bFamily j).support X) p.2.2.choice.region then
        X ∈ (ϱ.density.term p.1).label.boundaryDomains j ∧ ∀ x, ((ϱ.density.term p.1).bFamily j).SameTermAt ((ϱ'.density.term i').bFamily j) X X (φ x) x
      else ∀ q F x g h, (ϱ'.density.term i').bFamily j X q F x g h = 0
  /-- (vi) The mass of the measure of a component of the second class, with its relic term. -/
  component_mass : ∀ i' (X : (ϱ'.density.term i').label.largeComponents) (hr : (n, (C.pi n hn).unionSites X.1) ∈ (ϱ'.density.term i').label.relics) (x : (ϱ'.density.term i').Field),
    let f := ϱ'.form i'
    let y : f.Φ X → (ϱ'.density.term i').Field := fun ψ => f.split.symm ((f.split x).1, Function.update (f.split x).2 X ψ)
    ∫⁻ ψ, {ψ | y ψ ∈ (ϱ'.density.term i').history}.indicator (fun ψ => f.weight X ((ϱ'.density.term i').toBlock (y ψ)) ψ * ENNReal.ofReal (Real.exp ((ϱ'.density.term i').relicValue Φ.c hr (y ψ)).re)) ψ ∂f.τ X ≤
      ENNReal.ofReal (Real.exp (-(cstar * logInv (Φ.s.ĝ n) ^ pstar / 8)))

end StepFrame

/-- **The construction** (Core, `thm:step-density`, `thm:r-operation`, `thm:inductive`(i), (ii)). With the constants of `thm:step-density`, and the exponents `p₁ < p₀`, `p_⋆ = 2p₁ - 14r > 4r + 1` of the operation, there
are one frame and one choice of the numbers of the operations such that every sequence of densities of the construction of the order `n < k` has a fresh density of the order `n + 1`, and the operation carries every such
fresh density to a density of the construction with the clauses of `thm:r-operation`.

The proof is open. The step is `step_density`, together with the index and the measures of its terms and `prop:step-locality`; the operation is `thm:r-operation`. -/
theorem exists_construction (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ κ₁ : ℝ, ∀ κ κ₀ : ℝ, κ₁ ≤ κ → 8 < κ₀ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA β M₀ aStar s₀ : ℝ), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.A₁ ≤ cA * D.A₀ → D.p₁ < D.p₀ → 18 * D.r + 1 < 2 * D.p₁ → ∀ b : ℝ, 0 ≤ b →
    ∃ E₀c cθ ch cstar γ₅ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 < cstar ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
    ∃ (Φ : StepFrame C G) (op : ℕ → ROperationParams) (h28 : 28 ≤ C.L) (K : StepConsts G), Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.IsOperationNumbers op { D with γ := γ, γ_pos := hγ } β M₀ aStar ∧
      Nonempty (Φ.Run op h28 s₀ K 0 C.k.zero_le) ∧
      (∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le), ∃ ϱ, 𝓡.IsNext hk ϱ) ∧
      ∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk), 𝓡.IsNext hk ϱ → ∃ ϱ', Φ.HasOperation h28 s₀ (op (n + 1)) cstar (2 * D.p₁ - 14 * D.r) ϱ ϱ' := by
  sorry

end CoreLean.WilsonLoop

end
