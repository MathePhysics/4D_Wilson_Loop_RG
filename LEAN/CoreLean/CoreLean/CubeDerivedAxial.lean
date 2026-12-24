module

public import CoreLean.CubeReal
public import CoreLean.LP3b
public import CoreLean.LP4p
public import CoreLean.LP4f
public import CoreLean.LP5c
public import CoreLean.P3B2

@[expose] public section

/-! # `prop:cube-gauge`, CG6c-1: the derived minimiser is in the axial gauge

Proof of `prop:cube-gauge`, "The factorisation of `w`": "By Definition `def:derived-minimiser` and Theorem
`thm:background-field`(iii), `𝐔₀` is in the axial gauge of the minimal configuration of `𝖲` for `D(U)` which is in the
axial gauge, for the rule `m`; so the mean transports of its averages along the chains are `id`, and `T(x₀) = id`."

Where a chart of `def:derived-minimiser` exists, the derived minimiser `𝐔₀` of a representative is the chart's
configuration `U(B)` (`cubeDerived_eq_moved`); the move clause puts it into the axial gauge of the chart's base `U₀`,
which is in the axial gauge, so that `𝐔₀` is in the axial gauge (`axial_of_inAxial`, `cubeDerived_axial`). Its
transports `W(y, x)` along the chains of the blocks of `T_□` are then `id`, also after the restriction to the bonds of
`□₀`, on which they depend only (`blockChainTransport_one_of_axial`, `cubeDerived_W_one`).
* `axial_of_inAxial`, `cubeDerived_eq_moved`, `cubeDerived_axial`, `blockChainTransport_one_of_axial`,
  `cubeDerived_W_one`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- A configuration in the axial gauge of a configuration which is in the axial gauge is in the axial gauge. -/
theorem axial_of_inAxial (T : SeqDom) {U₀ V : Config N (SequenceAverages.N0 T)} (h : InAxialGauge T .mean U₀ V)
    (h0 : IsAxialGauge T U₀) : IsAxialGauge T V :=
  WalkFamilies.isAxialGauge_of_inAxialGauge_oneC T (inAxialGauge_oneC_of_axial T h h0)

/-- `W(y, x) = id` for a configuration in the axial gauge. -/
theorem blockChainTransport_one_of_axial (T : SeqDom) {V : Config N (SequenceAverages.N0 T)}
    (hAx : IsAxialGauge T V) (x : Site (SequenceAverages.N0 T)) : blockChainTransport T V x = 1 :=
  chainTransport_one_of_axial T V V (determiningBlockOfFine T x) hAx (fun _ _ _ _ => rfl) x
    (mem_determiningBlockOfFine T x) _ (by rw [Nat.zero_add])

variable {S : SeqDom} {hG : G.LieInput}

/-- **The derived minimiser of a representative is the configuration `U(B)` of a chart.** -/
theorem cubeDerived_eq_moved (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)))) :
    cubeDerived Q n hn k q U = (Classical.choice hD).toSupport.moved
      (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))) := by
  classical
  unfold cubeDerived derivedMinimiser derivedMinimiserOn
  rw [dif_pos hD]
  exact DerivedChart.config_eq _

/-- **The derived minimiser of a representative is in the axial gauge.** -/
theorem cubeDerived_axial (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lieC) :
    IsAxialGauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U) := by
  rw [cubeDerived_eq_moved Q n hn k q U hD]
  set d := (Classical.choice hD).toSupport
  obtain ⟨-, -, hAll⟩ := d.move
  obtain ⟨-, -, -, -, -, -, hAx, -⟩ := hAll _ d.small hBl
  exact axial_of_inAxial _ hAx d.axial

/-- **`W(y, x) = id` for the derived minimiser on the bonds of `□₀`.** -/
theorem cubeDerived_W_one (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hAx : IsAxialGauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U)) (x : Site (SequenceAverages.N0 S)) :
    blockChainTransport (cubeT S Q n hn k)
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (cubeDerived (S := S) Q n hn k q U))) x = 1 := by
  rw [blockChainTransport_congr_support (cubeT S Q n hn k) (cube0 S n k)
    (derived_Ω_subset S Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) _ (cubeDerived (S := S) Q n hn k q U)
    (fun μ z hz hz' => support_config_value_on (cubeT S Q n hn k) _ _ μ z ⟨hz, hz'⟩) x]
  exact blockChainTransport_one_of_axial _ hAx x

end RetainedSmallField
end CoreLean

end
