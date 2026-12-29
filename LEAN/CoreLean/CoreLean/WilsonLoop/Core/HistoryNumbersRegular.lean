module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.LayerRegularData

/-!
# The clause on the histories for the numbers of a density (Core, `prop:history-regular`)
-/


@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace HistoryNumbers

variable (H : HistoryNumbers C G)

/-- **A property holds for all data with a history at which the test function does not vanish**, the
data of `prop:history-regular` (Core): for every label `ℓ` of an order `m ≥ 1` with a formation, and
every datum `V` of the label which has a history (`Label.Formation.HasOperationHistory`) and at which
`χ_m(Ω_m)` (`HistoryTests.labelTest`) does not vanish. -/
def ForallHistories (p : ∀ ⦃m : ℕ⦄, Label C m → Data G C.toScales → Prop) : Prop :=
  ∀ ⦃m : ℕ⦄ (ℓ : Label C m) (F : ℓ.Formation) (V : Data G C.toScales), 1 ≤ m →
    F.HasOperationHistory H V → H.labelTest ℓ (V m) ≠ 0 → p ℓ V

/-- **Data with a history are regular in the layers** (Core, `prop:history-regular`(i)), with the
numbers `δ̄_j` given by `δ`: for every label of an order `m ≥ 1` and all its data with a history at
which `χ_m(Ω_m)` does not vanish (`ForallHistories`), the plaquettes of the data of the layer `j`
(`DomainSeq.layerPlaquettes`, with the averages `M(V)` on the bonds with no end in `Ω_j`,
`dataPlaqField`) with their corners in `W⁺` are at most `δ̄_j`, for every `j` (`IsLayerRegularData`;
there are none for `j > m`).

The proposition is proved along the runs of the construction
(`MinimiserConstants.eventually_hasOperationHistoryRegularConstants`).  The Core's last sentence (a label
whose last formation is an operation, with only some factors of `χ_m` nonvanishing) is not
included. -/
def HistoryRegular (δ : ℕ → ℝ) : Prop :=
  H.ForallHistories fun _ ℓ V ↦
    IsLayerRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V δ

variable {H}

/-- **Data with a history are regular with the constant `δ̄_m`** (Core, `prop:history-regular`(i):
"so that the data is regular with the constant `δ̄_m`"), on `W⁺`, when `δ̄_j ≤ δ̄_m` for `j ≤ m`.
The layers above `m` have no plaquettes, `Ω_j` being empty there. -/
theorem HistoryRegular.isRegularData {δ : ℕ → ℝ} (h : H.HistoryRegular δ) {m : ℕ}
    (hm : 1 ≤ m) (hδ : ∀ j ≤ m, δ j ≤ δ m) {ℓ : Label C m} (F : ℓ.Formation)
    {V : Data G C.toScales} (hV : F.HasOperationHistory H V) (hχ : H.labelTest ℓ (V m) ≠ 0) :
    IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V (δ m) :=
  (h ℓ F V hm hV hχ).isRegularData fun j _ hΩ ↦ hδ j <| not_lt.1 fun hjm ↦
    hΩ.ne_empty (ℓ.Ω_of_lt j hjm)

end HistoryNumbers


namespace CoreTerm

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)

variable {t c}

end CoreTerm

end WilsonLoop

end CoreLean
