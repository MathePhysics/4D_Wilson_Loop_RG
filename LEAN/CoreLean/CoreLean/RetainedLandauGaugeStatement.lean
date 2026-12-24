module

public import CoreLean.RetainedLandauGaugeData

@[expose] public section

/-! The endpoint of the Section 8 induction and the two estimates used in it. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
open SFBounds SmallFieldBlocks WalkBridge PairConcrete WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The equation of the Landau gauge for the retained scalar projection. -/
def InLandauGauge (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (A : Forms[S]) : Prop :=
  RsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U₀ 1 (S.ef ⁻¹' ΩD)
    (Ds1 (aC S) U₀ A) = 0

/-- The four regional bounds of `eq:landau-bounds`, all with the same constant. -/
def RegionalGaugeBounds (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (K : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j →
    let a := sp S.L S.k j
    a * ‖A μ x‖ ≤ K ∧
      (∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ K) ∧
      a ^ 3 * ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤ K ∧
      a ^ 3 * ‖Lap (aC S) U₀ (A μ) x‖ ≤ K

/-- All conclusions of `thm:landau-gauge` at a fixed pair of fields. -/
def RetainedLandauGaugeAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ U : Cfg[S]) (ε B₂ : ℝ) : Prop :=
  ∃ (u : Site (SequenceAverages.N0 S) → GLN) (A : Forms[S]),
    (∀ x, u x ∈ G.carrier) ∧ Admissible S .mean U₀ u ∧
      (∀ μ x, A μ x ∈ G.lie) ∧
      U.gauge (fun x => (u x)⁻¹) = AverageHolo.moveC U₀ (aC S • A) ∧
      InLandauGauge S hG ΩD U₀ A ∧ RegionalGaugeBounds S U₀ A (B₂ * ε) ∧
      relativeAverage S U₀ A = constraintField S .mean (layerData S U) (layerData S U₀)

/-- The uniform target for `thm:landau-gauge` with the standing
geometric hypotheses of the retained large-torus Landau theorem. -/
def RetainedLandauGaugeTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L M₁ R₁ : ℕ) (ϱb : ℝ) : Prop :=
  ∃ c₅ B₂ : ℝ, 0 < c₅ ∧ 0 ≤ B₂ ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
    ∀ (U₀ U : Cfg[S]) (α₀ α₁ : ℝ), 0 < α₀ → 0 ≤ α₁ →
      RegularField S hG U₀ α₀ → RegularField S hG U α₀ →
      (∀ m ≤ S.k, (S.truncate m).toDomSeq.RegWide G S.mM U₀ α₀ Set.univ) →
      InAxialGauge S .mean U₀ U →
      (∀ c : LBond S, ‖(layerData S U c * (layerData S U₀ c)⁻¹ : GLN).val - 1‖ ≤ α₁) →
      ((S.L : ℝ) ^ S.mM + 1) * α₀ + α₁ ≤ c₅ →
      RetainedLandauGaugeAt S hG ΩD U₀ U (α₀ + α₁) B₂

/-- The a priori estimate of part (i) of the Landau induction step. -/
def RetainedLandauAprioriAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (α₀ cₐ Cₐ B₂ : ℝ) : Prop :=
  ∀ (A : Forms[S]) (α₁ α₂ : ℝ),
    0 ≤ α₁ → 0 ≤ α₂ → α₁ ≤ cₐ → α₂ ≤ cₐ →
    (∀ μ x, A μ x ∈ G.lie) →
    RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀ →
    InLandauGauge S hG ΩD U₀ A →
    (∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂) →
    (∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ 480 * S.L * α₁) →
    Cₐ * (α₀ + α₂) * α₂ ≤ α₀ + α₁ →
    RegionalGaugeBounds S U₀ A (B₂ * (α₀ + α₁))

/-- The correction of part (ii) at active depth \(m\). Both prefixes have
the ambient fine lattice, so the input field can be reused directly. -/
def RetainedLandauCorrectionAt (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg[S]) (m : ℕ) (cₐ Cₐ : ℝ) : Prop :=
  let T := S.truncate m
  ∀ (A₁ : Forms[S]) (u₁ : Site (SequenceAverages.N0 S) → GLN) (β : ℝ),
    0 ≤ β → β ≤ cₐ →
    (∀ μ x, A₁ μ x ∈ G.lie) → (∀ x, u₁ x ∈ G.carrier) →
    (∀ j ≤ m, ∀ μ x, S.ef x ∈ S.Ω j →
      let a := sp S.L S.k (min j (m - 1))
      a * ‖A₁ μ x‖ ≤ β ∧ ∀ ν : Fin 4, a ^ 2 * ‖Dfw (aC S) U₀ ν (A₁ μ) x‖ ≤ β) →
    Admissible (S.truncate (m - 1)) .mean U₀ u₁ →
    InAxialGauge T .mean U₀ ((AverageHolo.moveC U₀ (aC S • A₁)).gauge u₁) →
    ∃ (lam : Form0 N (SequenceAverages.N0 S)) (A' : Forms[S]),
      let u' := fun x => expU (Complex.I • lam x)
      (∀ x, lam x ∈ G.lie) ∧ (∀ μ x, A' μ x ∈ G.lie) ∧
      Admissible T .mean U₀ (fun x => u₁ x * u' x) ∧
      (AverageHolo.moveC U₀ (aC S • A₁)).gauge (fun x => (u' x)⁻¹) =
        AverageHolo.moveC U₀ (aC S • A') ∧
      InLandauGauge T hG ΩD U₀ A' ∧
      (∀ x, ‖lam x‖ ≤ Cₐ * β) ∧
      (∀ μ x, vectorBlockSpacing T x * ‖D0 (aC S) U₀ lam μ x‖ ≤ Cₐ * β) ∧
      (∀ μ x, vectorBlockSpacing T x * ‖A' μ x‖ ≤ Cₐ * β)

end

end CoreLean.RetainedGauge
