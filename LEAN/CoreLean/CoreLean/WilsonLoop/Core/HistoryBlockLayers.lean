module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.InactiveOperation
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The plaquettes of the background after an operation, layer by layer — `prop:history-regular`(ii)

The Core's proof of `prop:history-regular`(ii), "an operation of an order `n`: the background",
bounds the plaquettes of the background `U` of the label which an operation of the order `n`
forms, with `h = n - N(n)`, in two kinds of layers:
* *the layers `h ≤ l ≤ n`*: the new data are regular with the constant `δ̄_n` (the part (i)), and
  `thm:minimiser`(i) gives `A_l(U) ≤ B₃ δ̄_n`, which is at most `B₃ ε̄_l` by
  `eq:cascade-factor-bounds`;
* *the layers `l < h`*: `lem:join-plaquettes` compares `U` with the background before the
  operation, and adds at most `L^{-16 max {h-l-2, 0}} θ_n ε_n` to `A_l`.

The bounds `eq:cascade-factor-bounds` hold at the orders at which some component can be small and
old (`OperationParams.IsActive`).  At the other orders an operation treats no component, so that it
does not change the label, its data or its background.

This file names the bounds of the two kinds of layers (`HistoryNumbers.OperationLayerBound`,
`HistoryNumbers.BlockLayerIncrement`), states that an operation at an order which is not active
keeps the bound of the background
(`HistoryNumbers.formationLayerPlaquettes_operation_of_not_isActive`), and proves that together
they give the increment of the operations (`HistoryNumbers.BlockIncrement`) for bounds `α`, `β`
related as the Core's `eq:history-induction` is (`HistoryNumbers.blockIncrement_of_layers`).

## Main definitions

* `HistoryNumbers.OperationLayerBound`: the bound `A_l(U) ≤ b_n` of the background after an
  operation of the order `n`, in every layer (in the Core `b_n = B₃ δ̄_n`, `thm:minimiser`(i)).
* `HistoryNumbers.BlockLayerIncrement`: the increment of the layers `l < h(n)` over the bound at
  the start of the block of operations, for a background there with `A_l ≤ a_n` in every layer
  (`lem:join-plaquettes`).

## Main statements

* `HistoryNumbers.formationLayerPlaquettes_operation_of_not_isActive`: at an order which is not
  active, an operation keeps the bound of the background.
* `HistoryNumbers.blockIncrement_of_layers`: the bounds of the layers give the increment of the
  operations.

## Implementation notes

* **Blocks of operations.**  The increment of the lower layers is taken over the bound at the start
  of the block of operations of the order `n` (`Label.Formation.blockStart`), as in
  `HistoryNumbers.BlockIncrement`: a block adds one term of the order `n` to the bound.
* **The uniform bound.**  `lem:join-plaquettes` asks of the first background a bound
  `|U(∂p) - 1| ≤ α (a₀/a_i)²` in every domain `Ω_i` with one number `α`; in the Core
  `α = K_b ε̄_n`.  `BlockLayerIncrement` asks the bound of the start of the block to be at most a
  number `a_n` in every layer `j ≤ n`.

## References

* Core, `prop:history-regular`(ii) and its proof, `lem:join-plaquettes`, `eq:join-plaquettes`,
  `thm:minimiser`(i), `lem:cascade-factor`, `eq:cascade-factor-bounds`, `eq:history-induction`,
  `def:treated-components`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryNumbers

variable (H : HistoryNumbers C G)

/-- **The plaquettes of the background after an operation** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", with
`thm:minimiser`(i)), with numbers `b_n`: for data `V` with a history along a formation by an
operation of the order `n ≥ 1`, at which `χ_n(Ω_n)` of the new label does not vanish, the
background `U` of the new label has `A_j(U) ≤ b_n` in every layer `j ≤ n`
(`FormationLayerPlaquettes` with the constant numbers `b_n`).  In the Core `b_n = B₃ δ̄_n`: the
new data are regular with the constant `δ̄_n`. -/
def OperationLayerBound (b : ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n),
    H.FormationLayerPlaquettes (f.operation ρ hLR) fun _ ↦ b n

/-- **The increment of the lower layers at an operation** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background", with
`lem:join-plaquettes`), with bounds `a_n` and increments `θ_n(j)`: for an operation of the order
`n` from a formation `f`, if the data with a history of the start of the last block of operations
of `f` (`Label.Formation.blockStart`) have backgrounds with `A_j ≤ β_j ≤ a_n` for `j ≤ n`
(`FormationLayerPlaquettes`), and `V` are data with a history along the operation at which
`χ_n(Ω_n)` of the new label does not vanish, then the background `U` of the new label has, at a
plaquette `p` of `W⁺` for which `j < h(n) = n - N(n)` is the lowest index of a layer of the new
label which contains one of its corners,

`(a_j/a_0)² |U(∂p) - 1| ≤ β_j + θ_n(j)`.

In the Core `a_n = K_b ε̄_n` and
`θ_n(j) = C₃₅ (K_b + B₃) e^{-¼ δ₂ M R_n} L^{-16 max {n-j-2, 0}} ε̄_n`
(`eq:join-plaquettes` with `D = M R_n`, `α = K_b ε̄_n` and `σ = (K_b + B₃) ε̄_n`). -/
def BlockLayerIncrement (a : ℕ → ℝ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (β : ℕ → ℝ), (∀ j ≤ n, β j ≤ a n) → H.FormationLayerPlaquettes f.blockStart.2 β →
    ∀ V : Data G C.toScales, (f.operation ρ hLR).HasOperationHistory H V →
      H.labelTest (ℓ.rLabel ρ hLR) (V n) ≠ 0 →
      ∀ j < n - (H.op n).depth, ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν →
        plaqCorners x μ ν ⊆ (ℓ.rLabel ρ hLR).supportPlus →
        (∀ z ∈ plaqCorners x μ ν, j ≤ (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc z) →
        (∃ z ∈ plaqCorners x μ ν, (ℓ.rLabel ρ hLR).toDomainSeq.toDomSeq.sc z = j) →
          ((C.L : ℝ) ^ j) ^ 2 *
              plaqDev ((ℓ.rLabel ρ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) ≤
            β j + θ n j

variable {H}

/-- **An operation at an order which is not active keeps the bound of the background** (Core,
`def:treated-components`, the last sentence: at an order `n` with `h(n) = 0` or with no start depth
`N₀`, no component is small and old).  The data with a history along an operation have treated
components which are small and old (`def:history`(iii), `Label.RChoice.TreatsSmallOld`), so the
operation treats no component (`Label.AreSmallOld.eq_empty_of_not_isActive`): its new label is the
old one (`Label.rLabel_eq_self_of_treated_eq_empty`), `𝒵^{∼-2} = ∅`, and the data `W` of
`def:history`(iii) equal `V` on the bonds of all the layers, so that they have the same background
(`Label.backgroundField_congr_of_univ`). -/
theorem formationLayerPlaquettes_operation_of_not_isActive {n : ℕ} {ℓ : Label C n}
    (f : ℓ.Formation) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)
    (hn : ¬ (H.op n).IsActive C n) {β : ℕ → ℝ} (h : H.FormationLayerPlaquettes f β) :
    H.FormationLayerPlaquettes (f.operation ρ hLR) β := by
  intro hm V hV hχ
  obtain ⟨⟨W, hW, hχW, hVW⟩, hρ, -⟩ := (f.hasOperationHistory_operation ρ hLR V).1 hV
  have h𝒳 : ρ.treated = ∅ := hρ.eq_empty_of_not_isActive hn
  rw [Label.rLabel_eq_self_of_treated_eq_empty h𝒳 hLR] at hχ hVW ⊢
  rw [Label.RChoice.shrunkRegion_eq_empty_of_treated_eq_empty h𝒳] at hVW
  have hWV : W.EqOnLayers ℓ.toDomainSeq Finset.univ V :=
    ⟨fun j hj b hb _ _ ↦ (hVW j hj b (by rwa [Scales.bondsMeeting_empty, Finset.sdiff_empty])).symm⟩
  rw [← Label.backgroundField_congr_of_univ H.cubeTest H.𝔱 hWV]
  exact h hm W hW hχW

/-- **The bounds of the layers give the increment of the operations** (Core, the proof of
`prop:history-regular`(ii), "an operation of an order `n`: the background"): at the active orders
`n` (`OperationParams.IsActive`), if the background after an operation has the bound `b_n` in
every layer (`OperationLayerBound`) with `b_n ≤ β_n(j)` for `h(n) ≤ j ≤ n`, the lower layers the
increment `θ_n(j)` over the bound at the start of the block (`BlockLayerIncrement`) with
`α_n(j) ≤ a_n` and `α_n(j) + θ_n(j) ≤ β_n(j)` for `j < h(n)`, then the operations keep the bounds
(`BlockIncrement`).  At the other orders an operation keeps every bound
(`formationLayerPlaquettes_operation_of_not_isActive`). -/
theorem blockIncrement_of_layers {a b : ℕ → ℝ} {θ α β : ℕ → ℕ → ℝ}
    (hup : H.OperationLayerBound b) (hlow : H.BlockLayerIncrement a θ)
    (hαa : ∀ n ≤ C.k, (H.op n).IsActive C n → ∀ j ≤ n, α n j ≤ a n)
    (hb : ∀ n ≤ C.k, (H.op n).IsActive C n → ∀ j ≤ n, n - (H.op n).depth ≤ j → b n ≤ β n j)
    (hθ : ∀ n ≤ C.k, (H.op n).IsActive C n → ∀ j < n - (H.op n).depth,
      α n j + θ n j ≤ β n j) :
    H.BlockIncrement α β := by
  intro n ℓ f ρ hLR hf hα
  by_cases hact : (H.op n).IsActive C n
  swap
  · exact formationLayerPlaquettes_operation_of_not_isActive f ρ hLR hact hf
  intro hm V hV hχ j hj x μ ν hμν hW hjz hjz'
  rcases lt_or_ge j (n - (H.op n).depth) with hjh | hjh
  · exact (hlow f ρ hLR (α n) (hαa n ℓ.ord_le hact) hα V hV hχ j hjh x μ ν hμν hW hjz
      hjz').trans (hθ n ℓ.ord_le hact j hjh)
  · exact (hup f ρ hLR hm V hV hχ j hj x μ ν hμν hW hjz hjz').trans
      (hb n ℓ.ord_le hact j hj hjh)

end HistoryNumbers

end WilsonLoop

end CoreLean
