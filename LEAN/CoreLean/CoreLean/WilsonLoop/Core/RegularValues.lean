module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.LayerCounts
public import CoreLean.WilsonLoop.Core.PairSettingNumbers

/-!
# The bound of the regular sums of a density — Core `eq:theorem-two`

Core `thm:inductive`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the sums of the regular
terms of a density at its backgrounds.  For the first family it is `eq:theorem-two`: for a scale
`1 ≤ j ≤ n`, a set `Ω` in `Λ_j^{∼-1}` and a cut-off function `φ` of `Ω`,

`|∑_{z ∈ Ω} [𝐄^{(j)}(Λ_j, U_n, z) − 𝐄^{(j)}(Λ_j, 1, z)] − β_j A(φ, U_n)|
  ≤ E₁(β') ∑_{i=j}^n (L^{−β'(i−j)} #(Γ_i ∩ Ω) + N_i(Ω^∼ ∖ Ω))`.

This file states the bound for a label and a configuration, and for a term of a density at its
backgrounds.  That the densities of the construction have it is in `Proof/RegularValues.lean`.

## Main definitions

* `Label.IsValueRegion`: the sets `Ω` of the bound.
* `IsCutoffBetween S T φ`: `φ` has values in `[0, 1]`, equals one on `S` and vanishes outside `T`.
* `CubeSystem.IsRegionCutoff`: the functions `φ` of the bound, for a set `Ω`.
* `DensityCouplings.HasRegularValues`: `eq:theorem-two` for shared data, a label and a
  configuration, with a number `E₁` and an exponent `β'`.
* `CoreTerm.HasRegularValues`: the bound at the backgrounds of a term of a density.
* `PairSpaceParams.HasNumbers`: the numbers of the spaces of pairs which the bound may depend on.

## Implementation notes

* **The operation `∼`** of the bound is that of the grid `𝗋_j` (`CubeGrid.enlargeSites`), as in
  `Λ_j^{∼-1}` (`Label.innerΛ`).
* **The function `φ_j` of a term need not be a cut-off function of `Λ_j^{∼-1}`.**  `φ_j` vanishes
  outside `Λ_j` (`Label.IsCutoff`), and the bound asks `φ = 0` outside `(Λ_j^{∼-1})^∼`, which is
  contained in `Λ_j` but smaller when a part of `Λ_j` is thin: a cube of `𝗋_j` of `Λ_j` none of
  whose neighbours lies in `Λ_j^{∼-1}` is not in it.  The proof of Core `cor:totals` applies the
  bound to `Λ_j^{∼-1}` and `φ_j` with `Ω^∼ ∖ Ω = Λ_j ∖ Λ_j^{∼-1}`, which holds when there are no
  such cubes; in general the rest of `A(φ_j, U_n)` is to be bounded separately.
* **The second family and the `𝐑`-terms** (the two other bounds of `thm:inductive`(iii)) are not
  stated here.  Their proof uses that the terms are defined and holomorphic along the families of
  the pairs of the constructions `𝔈_j(X; θρ)` (Core `cor:sets-second-family`,
  `prop:chain-membership`), which the predicate `Density.IsDensity` does not contain: the sets
  `𝔓_j(X)` and the classes of families are parameters of `DensitySpaces.core` (ledger #89), and
  the domains of the `𝐑`-terms are bounded from above only (`RTermFamily.IsBounded`).

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`, `cor:totals`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

/-- **The sets `Ω` of `eq:theorem-two`** at the scale `j` for a label of the order `n` (Core
`thm:inductive`(iii)): the unions of cubes of `π_n` in `Λ_j^{∼-1}`, and `Λ_j^{∼-1}` itself. -/
def Label.IsValueRegion (ℓ : Label C n) (j : ℕ) (hj : j ≤ C.k) (Ω : Finset (Site C.size)) : Prop :=
  Ω = ℓ.innerΛ j hj ∨ (C.pi n ℓ.ord_le).IsUnion Ω ∧ Ω ⊆ ℓ.innerΛ j hj

/-- **A cut-off function between two finite sets** `S` and `T`: a function with values in
`[0, 1]` which equals one on `S` and vanishes outside `T`. -/
structure IsCutoffBetween {ι : Type*} (S T : Finset ι) (φ : ι → ℝ) : Prop where
  /-- `φ ≥ 0`. -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- `φ ≤ 1`. -/
  le_one : ∀ x, φ x ≤ 1
  /-- `φ` equals one on `S`. -/
  eq_one : ∀ x ∈ S, φ x = 1
  /-- `φ` vanishes outside `T`. -/
  eq_zero : ∀ x, x ∉ T → φ x = 0

/-- The cut-off functions of a label (`Label.IsCutoff`) are those between `Λ_j^{∼-1}` and `Λ_j`. -/
theorem Label.isCutoff_iff_isCutoffBetween {ℓ : Label C n} {j : ℕ} {hj : j ≤ C.k}
    {φ : Site C.size → ℝ} : ℓ.IsCutoff j hj φ ↔ IsCutoffBetween (ℓ.innerΛ j hj) (ℓ.Λ j) φ :=
  ⟨fun h ↦ ⟨h.nonneg, h.le_one, h.eq_one, h.eq_zero⟩,
    fun h ↦ ⟨h.nonneg, h.le_one, h.eq_zero, h.eq_one⟩⟩

/-- **The functions `φ` of `eq:theorem-two`** for a set `Ω` at the scale `j` (Core
`thm:inductive`(iii)): `φ` has values in `[0, 1]`, equals one on `Ω` and vanishes outside `Ω^∼`,
with the operation of `𝗋_j`. -/
abbrev CubeSystem.IsRegionCutoff (C : CubeSystem) (j : ℕ) (hj : j ≤ C.k)
    (Ω : Finset (Site C.size)) (φ : Site C.size → ℝ) : Prop :=
  IsCutoffBetween Ω ((C.r j hj).enlargeSites 1 Ω) φ

/-- **The bound `eq:theorem-two` of the sums of the first family of regular terms** (Core
`thm:inductive`(iii)) for the shared data `D` of a density of the order `n`, a label `ℓ` and a
configuration `U`, with the number `E₁` and the exponent `β'`: for every scale `1 ≤ j ≤ n`, every
set `Ω` (`Label.IsValueRegion`) and every cut-off function `φ` of `Ω`
(`CubeSystem.IsRegionCutoff`),

`|∑_{z ∈ Ω} [𝐄^{(j)}(Λ_j, U, z) − 𝐄^{(j)}(Λ_j, 1, z)] − β_j A(φ, U)|
  ≤ E₁ ∑_{i=j}^n (L^{−β'(i−j)} #(Γ_i ∩ Ω) + N_i(Ω^∼ ∖ Ω))`,

the sum over the points `z` of `T^{(j)}` in `Ω`, with the sums `eq:regular-sum` over the domains in
`Λ_j`, the current formed at the spacing `a`, and the layers `Γ_i` of the label
(`DomainSeq.layerCount`, `DomainSeq.layerCellCount`). -/
def DensityCouplings.HasRegularValues {G : GaugeGroup N} (D : DensityCouplings N C)
    (ℓ : Label C n) (a : ℂ) (hG : G.LieInput) (E₁ β' : ℝ) (U : Config N C.size) : Prop :=
  ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ (Ω : Finset (Site C.size)) (φ : Site C.size → ℝ),
    ℓ.IsValueRegion j hj Ω → C.IsRegionCutoff j hj Ω φ →
      ‖(∑ z ∈ (C.cells j hj).pointsIn Ω,
            ((D.E j hj).sumIn a hG (ℓ.Λ j) U z - (D.E j hj).sumIn a hG (ℓ.Λ j) 1 z)) -
          (D.β j : ℂ) * weightedAction φ U‖ ≤
        E₁ * ∑ i ∈ univ.filter fun i : Fin (n + 1) ↦ j ≤ i,
          ((C.L : ℝ) ^ (-(β' * ((i : ℕ) - j : ℝ))) *
              ℓ.toDomainSeq.layerCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le) Ω +
            ℓ.toDomainSeq.layerCellCount ((Nat.lt_succ_iff.1 i.2).trans ℓ.ord_le)
              ((C.r j hj).enlargeSites 1 Ω \ Ω))

/-- The bound `eq:theorem-two` holds with every larger number `E₁`. -/
theorem DensityCouplings.HasRegularValues.mono {G : GaugeGroup N} {D : DensityCouplings N C}
    {ℓ : Label C n} {a : ℂ} {hG : G.LieInput} {E E' β' : ℝ} {U : Config N C.size}
    (h : D.HasRegularValues ℓ a hG E β' U) (hE : E ≤ E') :
    D.HasRegularValues ℓ a hG E' β' U := fun j hj hj₁ hjn Ω φ hΩ hφ ↦
  (h j hj hj₁ hjn Ω φ hΩ hφ).trans <| mul_le_mul_of_nonneg_right hE <|
    sum_nonneg fun _ _ ↦ by positivity

variable [NeZero N] {G : GaugeGroup N}

/-- **The spaces of pairs have the numbers `P₀`, `β_d`, `B_r` and `M_c = L^{mc}`** (Core
`def:pair-space`, `def:derived-minimiser`, `def:regular-pairs`): the numbers which the spaces
`pairSpace` read and which do not depend on the torus, the constants of the derived configurations
(upstream's `DerivedConstants.SameNumbers`), the exponent `β_d`, the number `B_r` and the exponent
of the block size `M_c` of the minimal sequences.  Statements with numbers which are uniform in the
torus fix them before it.  Every system of spaces has its own numbers (`hasNumbers_self`). -/
structure PairSpaceParams.HasNumbers (P : PairSpaceParams N C G) {hG : G.LieInput} {L : ℕ}
    (P₀ : RetainedSmallField.DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) : Prop where
  /-- The constants of the derived configurations. -/
  sameNumbers : P.setting.consts.SameNumbers P₀
  /-- The exponent `β_d`. -/
  βd_eq : P.βd = βd
  /-- The number `B_r`. -/
  Br_eq : P.Br = Br
  /-- The exponent of the block size `M_c`. -/
  mc_eq : P.setting.eMc = mc

theorem PairSpaceParams.hasNumbers_self (P : PairSpaceParams N C G) :
    P.HasNumbers P.setting.consts P.βd P.Br P.setting.eMc :=
  ⟨.refl _, rfl, rfl, rfl⟩

variable [CompactSpace G.carrier]

/-- **A term of a density of the order `n` has the bound `eq:theorem-two`** (Core
`thm:inductive`(iii)) with the constants `c` and the shared data `D`: the bound
`DensityCouplings.HasRegularValues` holds at the background `U_n` of every field of the term at
which the test function does not vanish ("the background `U_n` of data for which the test functions
of the term do not vanish"). -/
def CoreTerm.HasRegularValues (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (E₁ β' : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasRegularValues t.label (C.spacing 0) c.hG E₁ β' (t.backgroundConfig x)

/-- The bound `eq:theorem-two` of a term holds with every larger number `E₁`. -/
theorem CoreTerm.HasRegularValues.mono {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} {E E' β' : ℝ} (h : t.HasRegularValues c D E β') (hE : E ≤ E') :
    t.HasRegularValues c D E' β' := fun x hx hχ ↦ (h x hx hχ).mono hE

end WilsonLoop

end CoreLean
