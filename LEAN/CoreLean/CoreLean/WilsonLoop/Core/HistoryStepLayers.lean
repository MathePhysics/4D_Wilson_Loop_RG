module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The plaquettes of the background at a step, layer by layer — `prop:history-regular`(ii)

The Core's proof of `prop:history-regular`(ii) bounds the plaquettes of the background of the label
formed by a step from an order `n` in three kinds of layers:
* *the top layer* `n + 1`: `A_{n+1}(U) ≤ 2 B₃ ε_{n+1}` (`lem:old-tests`(ii));
* *the layers `j ≤ n` of a step from `n ≥ 1`*: the background of the old label has the bound of the
  induction, and `lem:step-plaquettes` adds `C₃₄ L^{-16 max {n-j-2, 0}} ε_n`;
* *the first step* (`n = 0`): `A_0(U) ≤ (1 + C₃₄) ε_0`, from the plaquette tests of `V₀`
  (`lem:old-tests`(i)) and `lem:step-plaquettes` at `j = 0`.

This file names the three bounds (`HistoryNumbers.StepTopLayer`,
`HistoryNumbers.StepLayerIncrement`, `HistoryNumbers.FirstStepLayer`) and proves that together they
give the increment of a step (`HistoryNumbers.StepIncrement`) for bounds `α`, `β` related as the
Core's `eq:history-induction` is (`HistoryNumbers.stepIncrement_of_layers`).

## Main definitions

* `HistoryNumbers.StepTopLayer`: the plaquettes of the new top layer.
* `HistoryNumbers.StepLayerIncrement`: the increment of the lower layers at a step from `n ≥ 1`,
  for old bounds at most a number `c` (in the Core, `c_p` of `lem:two-minimisers`).
* `HistoryNumbers.FirstStepLayer`: the plaquettes of the layer `0` after the first step.

## Main statements

* `HistoryNumbers.stepIncrement_of_layers`: the three bounds give the increment of a step.

## References

* Core, `prop:history-regular`(ii) and its proof, `lem:step-plaquettes`, `eq:step-plaquettes`,
  `lem:old-tests`, `eq:history-induction`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryNumbers

variable (H : HistoryNumbers C G)

/-- **The plaquettes of the top layer after a step** (Core, the proof of `prop:history-regular`(ii),
"the top layer", from `lem:old-tests`(ii)), with numbers `b_m`: for data `V` with a history along a
formation by a step from an order `n`, at which `χ_{n+1}(Ω_{n+1})` does not vanish, the background
`U` of the new label has `(a_{n+1}/a_0)² |U(∂p) - 1| ≤ b_{n+1}` at the plaquettes `p` of `W⁺` whose
corners lie in the layer `n + 1`.  In the Core `b_{n+1} = 2 B₃ ε_{n+1}`. -/
def StepTopLayer (b : ℕ → ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (hk : n < C.k) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (V : Data G C.toScales),
    (f.step hk σ hLR).HasOperationHistory H V → H.labelTest (ℓ.step σ hLR) (V (n + 1)) ≠ 0 →
    ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν → plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus →
      (∀ z ∈ plaqCorners x μ ν, n + 1 ≤ (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z) →
        ((C.L : ℝ) ^ (n + 1)) ^ 2 *
            plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) ≤ b (n + 1)

/-- **The increment of the lower layers at a step** (Core, the proof of
`prop:history-regular`(ii), "a step from an order `n ≥ 1`", with `lem:step-plaquettes`), with the
number `C₃₄` and a bound `c` of the old plaquettes: for a step from a formation of a label of an
order `n ≥ 1` whose data with a history have backgrounds with `A_j ≤ β_j ≤ c` for `j ≤ n`
(`FormationLayerPlaquettes`), and data `V` with a history along the step at which
`χ_{n+1}(Ω_{n+1})` does not vanish, the background `U` of the new label has, at a plaquette `p` of
`W⁺` for which `j ≤ n` is the lowest index of a layer of the new label which contains one of its
corners,

`(a_j/a_0)² |U(∂p) - 1| ≤ β_j + C₃₄ L^{-16 max {n-j-2, 0}} ε_n`.

In the Core `c = c_p` (`twoMinimisersThreshold`), the condition of `lem:step-plaquettes` on the
old plaquette. -/
def StepLayerIncrement (c C₃₄ : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ (f : ℓ.Formation) (hk : n < C.k) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (β : ℕ → ℝ), 1 ≤ n → (∀ j ≤ n, β j ≤ c) →
    H.FormationLayerPlaquettes f β → ∀ V : Data G C.toScales, (f.step hk σ hLR).HasOperationHistory H V →
      H.labelTest (ℓ.step σ hLR) (V (n + 1)) ≠ 0 →
      ∀ j ≤ n, ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν →
        plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus →
        (∀ z ∈ plaqCorners x μ ν, j ≤ (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z) →
        (∃ z ∈ plaqCorners x μ ν, (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z = j) →
          ((C.L : ℝ) ^ j) ^ 2 *
              plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) ≤
            β j + C₃₄ * oldLayerDecay C.L n j * (H.ε n).toReal

/-- **The plaquettes of the layer `0` after the first step** (Core, the proof of
`prop:history-regular`(ii), "the first step"), with a number `b₀`: for data `V` with a history
along a formation by a step from a label of the order `0`, at which `χ_1(Ω_1)` does not vanish, the
background `U` of the new label has `|U(∂p) - 1| ≤ b₀` at the plaquettes `p` of `W⁺` with a corner
in the layer `0`.  In the Core `b₀ = (1 + C₃₄) ε_0`: the plaquettes of `V₀` in `Ω^∼_1` are at most
`ε_0` (`lem:old-tests`(i)), the background of the order `0` is `V₀`, and `lem:step-plaquettes` at
`j = 0` adds `C₃₄ ε_0`.

The order of the new label is written `0 + 1`, as in `StepIncrement` at `n = 0`, so that the two
statements agree definitionally there (`stepIncrement_of_layers`). -/
def FirstStepLayer (b₀ : ℝ) : Prop :=
  ∀ ⦃ℓ : Label C 0⦄ (f : ℓ.Formation) (hk : 0 < C.k) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (0 + 1)) (V : Data G C.toScales),
    (f.step hk σ hLR).HasOperationHistory H V → H.labelTest (ℓ.step σ hLR) (V (0 + 1)) ≠ 0 →
    ∀ (x : Site C.size) (μ ν : Fin 4), μ ≠ ν → plaqCorners x μ ν ⊆ (ℓ.step σ hLR).supportPlus →
      (∃ z ∈ plaqCorners x μ ν, (ℓ.step σ hLR).toDomainSeq.toDomSeq.sc z = 0) →
        (plaqDev ((ℓ.step σ hLR).backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) : ℝ) ≤ b₀

variable {H}

/-- **The three bounds of the layers give the increment of a step** (Core, the proof of
`prop:history-regular`(ii)): if the top layer has the bound `b_{n+1} ≤ α_{n+1}(n + 1)`, the first
step the bound `b₀ ≤ α_1(0)`, and the lower layers at a step from `n ≥ 1` the increment
`β_n(j) + C₃₄ L^{-16 max {n-j-2, 0}} ε_n ≤ α_{n+1}(j)` from old bounds `β_n(j) ≤ c`, then a step
keeps the bounds (`StepIncrement`). -/
theorem stepIncrement_of_layers {c C₃₄ b₀ : ℝ} {b : ℕ → ℝ} {α β : ℕ → ℕ → ℝ}
    (hlow : H.StepLayerIncrement c C₃₄) (htop : H.StepTopLayer b) (hfirst : H.FirstStepLayer b₀)
    (hβ : ∀ n < C.k, 1 ≤ n → ∀ j ≤ n, β n j ≤ c)
    (hα : ∀ n < C.k, 1 ≤ n → ∀ j ≤ n,
      β n j + C₃₄ * oldLayerDecay C.L n j * (H.ε n).toReal ≤ α (n + 1) j)
    (hαtop : ∀ n < C.k, b (n + 1) ≤ α (n + 1) (n + 1)) (hα₀ : b₀ ≤ α 1 0) :
    H.StepIncrement α β := by
  intro n ℓ f hk σ hLR hf _ V hV hχ j hj x μ ν hμν hW hjz hjz'
  rcases hj.lt_or_eq with hjn | rfl
  · rw [Nat.lt_succ_iff] at hjn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : j = 0 := Nat.le_zero.1 hjn
      simpa using (hfirst f hk σ hLR V hV hχ x μ ν hμν hW hjz').trans hα₀
    · exact (hlow f hk σ hLR (β n) hn (hβ n hk hn) hf V hV hχ j hjn x μ ν hμν hW hjz
        hjz').trans (hα n hk hn j hjn)
  · exact (htop f hk σ hLR V hV hχ x μ ν hμν hW hjz).trans (hαtop n hk)

end HistoryNumbers

end WilsonLoop

end CoreLean
