module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Core.ComponentClock
public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.Core.ConstructionSequence
public import CoreLean.WilsonLoop.Core.RelativeFactor

/-!
# The factors of the regions of large fields along the construction

Core (`BALABAN_CORE.tex`), `prop:large-field-factors`, `prop:summed-factors`: the numbers of the credits, and the bounds of the relative factors of the components of the terms of a sequence of densities.

* `CreditData`: the numbers `c_⋆`, `p_⋆`, `C_𝖲`, `𝖾`, from which the credits are formed, with `c_j`, `ι_j`, `κ_j`, `ω_j`, `ρ_j`, `μ_j`, `N*_j`.
* `StepFrame.Run.clocks`: the clocks of the components of the densities of a sequence.
* `StepFrame.HasFactorBounds`: the bound `eq:large-field-factor` of one density.
* `StepFrame.HasSummedFactors`: the bound `eq:summed-factors` of one density.
* `StepFrame.Run.HasOldFactors`: the last statements of the two propositions, on the old region of a small and old component.
-/

@[expose] public section

open Finset

open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- The numbers of the credits (Core, `prop:large-field-factors`): `c_⋆`, `p_⋆`, `C_𝖲`, and `𝖾 = 4r + 1`. -/
structure CreditData where
  cstar : ℝ
  pstar : ℝ
  CS : ℝ
  e : ℝ

namespace CreditData

variable (𝔠 : CreditData) (C) (s : StepNumbers) (op : ℕ → ROperationParams) (j : ℕ)

/-- `c_j = c_⋆ ℓ_j^{p_⋆}`, with `ℓ_j = log ĝ_j^{-2}`. -/
def gain : ℝ := 𝔠.cstar * logInv (s.ĝ j) ^ 𝔠.pstar

/-- `ι_j = ¼ c_j`. -/
def reserve : ℝ := 𝔠.gain s j / 4

/-- `κ_j = 52⁴ C_𝖲 ℓ_j^𝖾`. -/
def cubeCost : ℝ := 52 ^ 4 * 𝔠.CS * logInv (s.ĝ j) ^ 𝔠.e

/-- `ω_j = 100⁴ C_𝖲 ℓ_j^𝖾`. -/
def stepCredit : ℝ := 100 ^ 4 * 𝔠.CS * logInv (s.ĝ j) ^ 𝔠.e

/-- The numbers `ρ_{k-m}`, by recursion on `m`. -/
def rareFactorFrom : ℕ → ℝ
  | 0 => 1
  | m + 1 => if C.IsRareStep (C.k - (m + 1)) then 24 else max 1 (7 / 12 * rareFactorFrom m + 7 / 24)

/-- **The number `ρ_j`**: `ρ_k = 1`, and `ρ_j` is `24` if the step from `j` is rare, and `max {1, 7/12 ρ_{j+1} + 7/24}` otherwise. -/
def rareFactor : ℝ := rareFactorFrom C (C.k - j)

/-- `μ_j = 2 ρ_j κ_j`. -/
def boxCredit : ℝ := 2 * rareFactor C j * 𝔠.cubeCost s j

/-- **The number `ν_i`**: the depth `N(i)` if it is defined at the order `i`, that is if the number `N₀` of `def:admissible` exists, and `log_L R_{i-1}` otherwise. -/
def stepsToTreatment (i : ℕ) : ℕ := if ∃ N₀, C.IsDepthStart i N₀ then (op i).depth else Nat.log C.L (C.R (i - 1))

/-- `N*_j = 3 + max ν_i`, over `max {j - 2, 1} ≤ i ≤ k`. -/
def maxClock : ℕ := 3 + (Icc (max (j - 2) 1) C.k).sup (stepsToTreatment C op)

variable {j} in
/-- **The credit of a component with the clock `b`** (Core, the right side of `eq:large-field-factor`): `μ_j D_j(Z) 1_big(Z) + ω_j (N*_j - b)_+ + ι_j`. -/
def credit (hj : j ≤ C.k) (Z : Finset (C.pi j hj).Idx) (b : ℕ) : ℝ :=
  C.componentCredit hj (𝔠.reserve s j) (𝔠.boxCredit C s j) (cover (C.pi j hj) (C.r j hj) Z) + 𝔠.stepCredit s j * (maxClock C op j - b : ℕ)

end CreditData

namespace StepFrame

variable (Φ : StepFrame C G) (op : ℕ → ROperationParams) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' : ℝ) (𝔠 : CreditData)

/-- The relative factor `𝔗^rel_n(X)` of a component of a term of the construction. -/
def factor {n : ℕ} (t : FormedTerm C G n) (X : t.1.label.largeComponents) : ℝ≥0∞ :=
  relativeFactor Φ.c Φ.s.g op K.𝔫.F.γr Φ.Sp heM₁ E₁ β' Φ.s.ĝ t.2 X

variable {n : ℕ} {hn : n ≤ C.k}

/-- **The bound of the factors of the components of a density** (Core, `prop:large-field-factors`, `eq:large-field-factor`), with the clocks `clk`: every component has a clock, and its relative factor is at most the
exponential of minus its credit for every clock which it has, whatever the data of the steps are from which the clock is formed. -/
def HasFactorBounds (ϱ : IndexedDensity C G n hn) (clk : Clocks ϱ) : Prop :=
  ∀ (i : ϱ.density.Index) (X : (ϱ.density.term i).label.largeComponents), (∃ b, clk i X b) ∧
    ∀ b, clk i X b → Φ.factor op K heM₁ E₁ β' (ϱ.formed i) X ≤ ENNReal.ofReal (Real.exp (-𝔠.credit C Φ.s op hn X b))

/-- **The bound of the sum of the factors over the histories** (Core, `prop:summed-factors`, `eq:summed-factors`): for every union `U` of cubes of `𝗋_n`, the sum over the terms with the region `U` of large fields of the products
of the numbers `V_n(Z; t)` is at most one. -/
def HasSummedFactors (ϱ : IndexedDensity C G n hn) (clk : Clocks ϱ) : Prop :=
  ∀ U : Finset (C.r n hn).Idx, ∑' i : {i // (ϱ.density.term i).label.Z n = (C.r n hn).unionSites U}, ∏ X : (ϱ.density.term i.1).label.largeComponents,
    Φ.factor op K heM₁ E₁ β' (ϱ.formed i.1) X * ENNReal.ofReal (Real.exp (𝔠.credit C Φ.s op hn X (sInf {b | clk i.1 X b}))) ≤ 1

/-- The term `i'` of `ϱ'` is formed from the term `i` of `ϱ` by the step. -/
def IsStepChild {hk : n < C.k} (a : ℝ) {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} (i : ϱ.density.Index) (i' : ϱ'.density.Index) : Prop :=
  ∃ p, Φ.IsStepTermOf hk K ϱ.density.couplings a (ϱ.formed i) p (ϱ'.formed i') ∧ ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i p

/-- The term `i'` of `ϱ'` is formed from the term `i` of `ϱ` by the operation. -/
def IsOperationChild (P : ROperationParams) {ϱ ϱ' : IndexedDensity C G n hn} (i : ϱ.density.Index) (i' : ϱ'.density.Index) : Prop :=
  ∃ p, p.1 = i ∧ p.2.2.choice.first = ∅ ∧ ϱ'.index i' = operationIndex ϱ P p

namespace Run

variable {Φ op K} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} (𝓡 : Φ.Run op hL s₀ K n hn)

/-- **The clocks of the components of the densities of a sequence** (Core, `def:component-sizes`(iv)). The density `ϱ_0` has no component. -/
def clocks : ∀ j (hj : j ≤ n), Clocks (𝓡.after j hj)
  | 0, _ => fun _ _ b => b = 0
  | j + 1, hj => IsOperationClock (op (j + 1)) (Φ.IsFreshClock K (Φ.stepFactor (𝓡.fresh j hj)) (clocks j (Nat.le_of_succ_le hj)) (𝓡.fresh j hj)) (𝓡.after (j + 1) hj)

/-- **The terms `i j` of the densities `ϱ_j` are formed from each other.** -/
def IsLineage (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) : Prop :=
  ∀ j (hj : j < n), ∃ i' : (𝓡.fresh j hj).density.Index, Φ.IsStepChild K (Φ.stepFactor (𝓡.fresh j hj)) (i j hj.le) i' ∧ IsOperationChild (op (j + 1)) i' (i (j + 1) hj)

variable {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le)

/-- **The old region of a small and old component** (Core, the last statements of `prop:large-field-factors` and `prop:summed-factors`). Let `X` be a small and old component of the term `i'` of the fresh density `ϱ` of the order `n + 1`,
and let the terms `i j` of the orders `j ≤ n` be those from which `i'` is formed. Then `Z_h ∩ X` is a component of the region of large fields of `i h`, its relative factor is at most `exp(-¼ c_⋆ ℓ_h^{p_⋆})`, and so is the sum of the relative
factors over the terms of `ϱ_h` whose region of large fields is `Z_h ∩ X`. -/
def HasOldFactors (ϱ : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index), 𝓡.IsLineage i → Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i' →
    ∀ X ∈ ϱ.oldComponents (op (n + 1)) i', ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n,
      let h := (op (n + 1)).oldOrder (n + 1)
      let Z := (ϱ.density.term i').label.Z h ∩ (C.pi (n + 1) hk).unionSites X
      (∃ Y : ((𝓡.after h hh).density.term (i h hh)).label.largeComponents, (C.pi h (hh.trans hk.le)).unionSites Y = Z ∧
        Φ.factor op K heM₁ E₁ β' ((𝓡.after h hh).formed (i h hh)) Y ≤ ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s h))) ∧
      ∑' l : {l // ((𝓡.after h hh).density.term l).label.Z h = Z}, ∏ Y : ((𝓡.after h hh).density.term l.1).label.largeComponents,
        Φ.factor op K heM₁ E₁ β' ((𝓡.after h hh).formed l.1) Y ≤ ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s h))

/-- **The conclusions of `prop:large-field-factors` and `prop:summed-factors`** for a sequence of densities of the order `n`: the bounds hold for the last density, and after its operation the clocks are at most `N*_n - 1`. -/
structure HasFactors {n : ℕ} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn) : Prop where
  bound : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl)
  clock_le : ∀ i (X : (𝓡.last.density.term i).label.largeComponents) b, 𝓡.clocks n le_rfl i X b → b + 1 ≤ CreditData.maxClock C op n
  summed : Φ.HasSummedFactors op K heM₁ E₁ β' 𝔠 𝓡.last (𝓡.clocks n le_rfl)

/-- **The conclusions of `prop:large-field-factors` and `prop:summed-factors`** for the fresh density `ϱ` after a sequence of densities. -/
structure HasFreshFactors (ϱ : IndexedDensity C G (n + 1) hk) : Prop where
  bound : Φ.HasFactorBounds op K heM₁ E₁ β' 𝔠 ϱ (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ)
  summed : Φ.HasSummedFactors op K heM₁ E₁ β' 𝔠 ϱ (Φ.IsFreshClock K (Φ.stepFactor ϱ) (𝓡.clocks n le_rfl) ϱ)
  old : 𝓡.HasOldFactors heM₁ E₁ β' 𝔠 ϱ

end Run

end StepFrame

end CoreLean.WilsonLoop

end
