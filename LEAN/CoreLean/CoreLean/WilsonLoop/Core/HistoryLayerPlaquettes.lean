module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.HistoryNumbersRegular
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LabelBackground

/-!
# The plaquettes of the background of data with a history — `prop:history-regular`(ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:history-regular`(ii)) bounds the minimal
configuration `U` for data with a history layer by layer.  For a gauge field `U` on the bonds of
`W⁺` it takes the supremum `A_j(U)` of `(a_j/a_0)² |U(∂p) - 1|` over the plaquettes `p` of `W⁺` for
which `j` is the lowest index of a layer of the label which contains one of their corners.  This
file states a bound of `A_j(U)`, `j ≤ m`, as a named property of the tests, as
`HistoryNumbers.HistoryRegular` does for the part (i).

The Core proves the bound by an induction on the formation of the label (`eq:history-induction`),
with a bound which grows along the formation: a step adds the increment of `lem:step-plaquettes`,
an operation that of `lem:join-plaquettes`.  This file states the two increments for families of
bounds indexed by the order of the label, and proves the induction which combines them.

## Main definitions

* `CoreLean.WilsonLoop.Label.LayerPlaquettesLE`: `A_j(U) ≤ β_j` for `j ≤ m`, for a gauge field `U`
  and a label of the order `m`.
* `CoreLean.WilsonLoop.HistoryNumbers.HistoryLayerPlaquettes`: `A_j(U) ≤ β_j` for `j ≤ m`, for the
  background `U` of every label of an order `m ≥ 1` at data with a history at which the test
  function of the label does not vanish; `HistoryLayerPlaquettes.mono`: with larger numbers.
* `CoreLean.WilsonLoop.HistoryNumbers.FormationLayerPlaquettes`: the same bound for the data with
  a history of one formation.
* `CoreLean.WilsonLoop.Label.Formation.blockStart`: the formation before the operations which end a
  formation.
* `CoreLean.WilsonLoop.HistoryNumbers.StepIncrement`,
  `CoreLean.WilsonLoop.HistoryNumbers.BlockIncrement`: a step, and an operation, keep the bound of
  the background with families `α`, `β` of bounds, `α_m` at the start of a block of operations of
  the order `m` and `β_m` after it.

## Main statements

* `CoreLean.WilsonLoop.HistoryNumbers.formationLayerPlaquettes_of_increment`: the induction on the
  formation (Core, the proof of `prop:history-regular`(ii)): under the two increments, the data
  with a history of a formation of a label of the order `m` have the bound `β_m`;
  `CoreLean.WilsonLoop.HistoryNumbers.historyLayerPlaquettes_of_increment`: so they have a bound
  `β'` which is at least `β_m` at every order.

## Implementation notes

* The background is `Label.backgroundField`: at the orders `m ≥ 1` the axial minimiser on `W⁺`,
  under the hypotheses of `thm:minimiser` (`Label.background_eq_axialMinimiser`).  Its values off
  `W⁺` are not read, the corners of `p` lying in `W⁺`.
* The index of the layer which contains a site `z` is `DomSeq.sc z`
  (`DomainSeq.cubeOf_mem_layer_iff`), and `a_j/a_0 = L^j`.
* The bound is asked at each plaquette, which says the same as for the supremum of a finite set.
* **Blocks of operations.**  A formation (`Label.Formation`, Core `def:history`) may have several
  consecutive operations of one order; the Core's proof says that there is at most one.  The
  increment of the operations (`BlockIncrement`) compares the background after an operation with
  that at the start of its block (`Label.Formation.blockStart`), so that a block of operations of
  one order adds one term to the bound, as one operation does in `eq:history-induction`.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `eq:background-layers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### The bound of the plaquettes in the layers -/

/-- **The plaquettes of a gauge field in the layers of a label** (Core, `prop:history-regular`(ii),
`eq:background-layers`), with numbers `β_j`: `A_j(U) ≤ β_j` for `j ≤ m`, that is
`(a_j/a_0)² |U(∂p) - 1| ≤ β_j` for every plaquette `p` of `W⁺` for which `j` is the lowest index of
a layer of the label `ℓ` of the order `m` which contains one of its corners. -/
def Label.LayerPlaquettesLE {m : ℕ} (ℓ : Label C m) (U : GField G C.size) (β : ℕ → ℝ) : Prop :=
  ∀ j ≤ m, ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus →
    (∀ z ∈ plaqCorners x μ ν, j ≤ ℓ.toDomainSeq.toDomSeq.sc z) →
    (∃ z ∈ plaqCorners x μ ν, ℓ.toDomainSeq.toDomSeq.sc z = j) →
      ((C.L : ℝ) ^ j) ^ 2 * plaqDev U (x, μ, ν) ≤ β j

/-- The bound of the plaquettes in the layers holds with larger numbers, asked at the layers
`j ≤ m` only. -/
theorem Label.LayerPlaquettesLE.mono {m : ℕ} {ℓ : Label C m} {U : GField G C.size}
    {β β' : ℕ → ℝ} (h : ℓ.LayerPlaquettesLE U β) (hβ : ∀ j ≤ m, β j ≤ β' j) :
    ℓ.LayerPlaquettesLE U β' :=
  fun j hj x μ ν hμν hW hj' hj'' ↦ (h j hj x μ ν hμν hW hj' hj'').trans (hβ j hj)

variable [CompactSpace G.carrier]

/-- **The plaquettes of the background of data with a history in the layers** (Core,
`prop:history-regular`(ii)), with numbers `β_j`: for every label `ℓ` of an order `m ≥ 1` and all
its data `V` with a history at which `χ_m(Ω_m)` does not vanish
(`HistoryNumbers.ForallHistories`), the minimal configuration `U` for
`V` on `W⁺` in the axial gauge (`Label.backgroundField`) satisfies `A_j(U) ≤ β_j` for `j ≤ m`:
`(a_j/a_0)² |U(∂p) - 1| ≤ β_j` for every plaquette `p` of `W⁺` for which `j` is the lowest index of
a layer of the label which contains one of its corners (`Label.LayerPlaquettesLE`).

The last sentence of the proposition (a label whose last formation is an operation, with only some
factors of `χ_m` nonvanishing) is not included, as in `HistoryRegular`. -/
def HistoryNumbers.HistoryLayerPlaquettes (H : HistoryNumbers C G) (β : ℕ → ℝ) : Prop :=
  H.ForallHistories fun _ ℓ V ↦ ℓ.LayerPlaquettesLE (ℓ.backgroundField H.cubeTest H.𝔱 V) β

/-- The bound of the plaquettes of the background holds with larger numbers, asked at the layers
`j ≤ k` only. -/
theorem HistoryNumbers.HistoryLayerPlaquettes.mono {H : HistoryNumbers C G} {β β' : ℕ → ℝ}
    (h : H.HistoryLayerPlaquettes β) (hβ : ∀ j ≤ C.k, β j ≤ β' j) :
    H.HistoryLayerPlaquettes β' :=
  fun _ ℓ F V hm hV hχ ↦
    (h ℓ F V hm hV hχ).mono fun j hj ↦ hβ j (hj.trans ℓ.ord_le)

/-! ### The blocks of operations of a formation -/

namespace Label.Formation

/-- **The start of the last block of operations of a formation**: the formation before the
operations which end it, all of the order of the label, or the formation itself if it does not end
with an operation (Core, `def:history`).  It is a formation of a label of the same order. -/
def blockStart : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Σ ℓ₀ : Label C n, ℓ₀.Formation
  | _, _, .zero => ⟨_, .zero⟩
  | _, _, .step f hk σ hLR => ⟨_, f.step hk σ hLR⟩
  | _, _, .operation f _ _ => f.blockStart

@[simp]
theorem blockStart_zero : (Formation.zero (C := C)).blockStart = ⟨_, .zero⟩ :=
  rfl

@[simp]
theorem blockStart_step {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (hk : n < C.k)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (f.step hk σ hLR).blockStart = ⟨_, f.step hk σ hLR⟩ :=
  rfl

@[simp]
theorem blockStart_operation {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice)
    (hLR : 27 < C.L * C.R n) : (f.operation ρ hLR).blockStart = f.blockStart :=
  rfl

end Label.Formation

/-! ### The induction on the formation -/

namespace HistoryNumbers

variable (H : HistoryNumbers C G)

/-- **The plaquettes of the background of the data with a history of a formation**, with numbers
`β_j`: if the label `ℓ` has an order `m ≥ 1`, then for all data `V` with a history along the
formation `F` at which `χ_m(Ω_m)` does not vanish, `A_j(U) ≤ β_j` for `j ≤ m`, for the background
`U` of `V` (`Label.LayerPlaquettesLE`).  `HistoryLayerPlaquettes` asks it of every formation
(`historyLayerPlaquettes_iff`). -/
def FormationLayerPlaquettes {m : ℕ} {ℓ : Label C m} (F : ℓ.Formation) (β : ℕ → ℝ) : Prop :=
  1 ≤ m → ∀ V : Data G C.toScales, F.HasOperationHistory H V → H.labelTest ℓ (V m) ≠ 0 →
    ℓ.LayerPlaquettesLE (ℓ.backgroundField H.cubeTest H.𝔱 V) β

/-- **A step keeps the bound of the background** (Core, the proof of `prop:history-regular`(ii), "a
step from an order `n`", with `lem:step-plaquettes` and `lem:old-tests`(ii)), for the families of
bounds `α_m` at the start of a block of operations of the order `m` and `β_m` after it: if the data
with a history of a formation of a label of the order `n` have the bound `β_n`, those of the
formation by a step from it have the bound `α_{n+1}`.  At `n = 0` the hypothesis is empty, and the
bound is that of the first step. -/
def StepIncrement (α β : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (hk : n < C.k) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)),
    H.FormationLayerPlaquettes f (β n) → H.FormationLayerPlaquettes (f.step hk σ hLR) (α (n + 1))

/-- **An operation keeps the bound of the background** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", with
`lem:join-plaquettes` and `thm:minimiser`(i)), for the families of bounds `α_m` at the start of a
block of operations of the order `m` and `β_m` after it: if the data with a history of a formation
of a label of the order `n` have the bound `β_n`, and those of the start of its last block of
operations (`Label.Formation.blockStart`) the bound `α_n`, those of the formation by an operation
of the order `n` from it have the bound `β_n`. -/
def BlockIncrement (α β : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n),
    H.FormationLayerPlaquettes f (β n) → H.FormationLayerPlaquettes f.blockStart.2 (α n) →
      H.FormationLayerPlaquettes (f.operation ρ hLR) (β n)

variable {H}

/-- The bound of the background of the data with a history is that of every formation. -/
theorem historyLayerPlaquettes_iff {β : ℕ → ℝ} :
    H.HistoryLayerPlaquettes β ↔
      ∀ ⦃m : ℕ⦄ (ℓ : Label C m) (F : ℓ.Formation), H.FormationLayerPlaquettes F β :=
  ⟨fun h _ ℓ F hm V hV hχ ↦ h ℓ F V hm hV hχ, fun h _ ℓ F V hm hV hχ ↦ h ℓ F hm V hV hχ⟩

/-- The bound of the background of the data with a history of a formation holds with larger
numbers, asked at the layers `j ≤ m` only. -/
theorem FormationLayerPlaquettes.mono {m : ℕ} {ℓ : Label C m} {F : ℓ.Formation} {β β' : ℕ → ℝ}
    (h : H.FormationLayerPlaquettes F β) (hβ : ∀ j ≤ m, β j ≤ β' j) :
    H.FormationLayerPlaquettes F β' :=
  fun hm V hV hχ ↦ (h hm V hV hχ).mono hβ

/-- A formation of a label of the order `0` has the bound with every numbers: it has no data with a
history of an order `m ≥ 1`. -/
theorem formationLayerPlaquettes_of_ord_eq_zero {ℓ : Label C 0} (F : ℓ.Formation) (β : ℕ → ℝ) :
    H.FormationLayerPlaquettes F β :=
  fun hm ↦ absurd hm (by norm_num)

/-- **The induction on the formation** (Core, the proof of `prop:history-regular`(ii), the
induction on the number of the steps and the operations, `eq:history-induction`): if the steps and
the operations keep the bounds (`StepIncrement`, `BlockIncrement`) and `α_m ≤ β_m` in the layers
`j ≤ m`, then the data with a history of a formation of a label of the order `m` have the bound
`β_m`, and those of the start of its last block of operations the bound `α_m`. -/
theorem formationLayerPlaquettes_of_increment {α β : ℕ → ℕ → ℝ} (hs : H.StepIncrement α β)
    (hb : H.BlockIncrement α β) (hαβ : ∀ m, ∀ j ≤ m, α m j ≤ β m j) {m : ℕ} {ℓ : Label C m}
    (F : ℓ.Formation) :
    H.FormationLayerPlaquettes F (β m) ∧ H.FormationLayerPlaquettes F.blockStart.2 (α m) := by
  induction F with
  | zero =>
    exact ⟨formationLayerPlaquettes_of_ord_eq_zero _ _,
      formationLayerPlaquettes_of_ord_eq_zero _ _⟩
  | step f hk σ hLR ih =>
    have h := hs f hk σ hLR ih.1
    exact ⟨h.mono (hαβ _), h⟩
  | operation f ρ hLR ih => exact ⟨hb f ρ hLR ih.1 ih.2, ih.2⟩

/-- **The bound of the background from the two increments** (Core, the proof of
`prop:history-regular`(ii)): if the steps and the operations keep the bounds (`StepIncrement`,
`BlockIncrement`), `α_m ≤ β_m`, and `β_m ≤ β'` in the layers `j ≤ m` at every order `m ≤ k`, then
the data with a history have the bound `β'` (`HistoryLayerPlaquettes`). -/
theorem historyLayerPlaquettes_of_increment {α β : ℕ → ℕ → ℝ} (hs : H.StepIncrement α β)
    (hb : H.BlockIncrement α β) (hαβ : ∀ m, ∀ j ≤ m, α m j ≤ β m j) {β' : ℕ → ℝ}
    (hβ : ∀ m ≤ C.k, ∀ j ≤ m, β m j ≤ β' j) : H.HistoryLayerPlaquettes β' :=
  historyLayerPlaquettes_iff.2 fun m ℓ F ↦
    (formationLayerPlaquettes_of_increment hs hb hαβ F).1.mono (hβ m ℓ.ord_le)

end HistoryNumbers

end WilsonLoop

end CoreLean
