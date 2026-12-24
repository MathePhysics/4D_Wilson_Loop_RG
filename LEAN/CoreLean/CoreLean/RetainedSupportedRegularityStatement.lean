module

public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedSupportInner
public import CoreLean.RetainedMinimiserRegularStatement

@[expose] public section

/-! Critical regularity and covering cubes of the variational problem on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The physical improvement of a supported critical configuration.
The collar is the one of the support theorem, with its radius at least
that of the local critical regularity result. -/
def RetainedSupportedCriticalRegularTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L m₁ R₁ : ℕ) : Prop :=
  ∃ (R₃ : ℕ) (cLC BLC : ℝ), R₁ ≤ R₃ ∧ 0 < cLC ∧ 1 ≤ BLC ∧
    ∀ (S : SeqDom), S.L = L → S.mM = m₁ → R₃ ≤ S.R →
    ∀ (W : Set (Torus[S])), RetainedSupportWideCollar S m₁ R₃ W →
    let D := S.ef ⁻¹' W
    ∀ (U : SupportedConfig S D N) (V : LBond S → Matˣ) (ε₀ ε₁ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ cLC → 0 ≤ ε₁ → BLC * ε₁ ≤ cLC →
      SupportedRegularData S D V ε₁ → U ∈ SupportedDataFibre S D V →
      SupportedCriticalField S hG D U → SupportedRegularField S hG D U ε₀ →
      SupportedRegularField S hG D U (max (BLC * ε₁) (ε₀ / 2)) ∧
        ∀ ε : ℝ, 0 < ε → BLC * ε₁ ≤ ε → SupportedRegularField S hG D U ε

/-- The two covering conclusions on the eligible cubes of the
support. The Hölder clause uses one additional grid cell of collar. -/
def RetainedSupportedMinimalOrbitCoverAt {G : GaugeGroup N} (S : SeqDom)
    (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (L m₁ R₂ : ℕ) (aV1 B₃ ε₁ : ℝ) (CInterior : ℝ → ℝ) : Prop :=
  let F := supportedConfigValue S (S.ef ⁻¹' W) U
  let M₁ := L ^ m₁
  ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
    let width := M₁ * L ^ j
    let a := sp S.L S.k j
    let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
    let margin := 2 * R₂ * width
    let region := S.Ω (j - 1) \ S.Ω (j + 1)
    2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε₁ ≤ 2 * aV1 * R₂ * M₁ * a →
    (∃ x ∈ minimalOrbitCoverBox (a0 S) B width 0, minimalOrbitCoverProjection S x ∈ S.Ω j) →
    (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
      minimalOrbitCoverProjection S x ∈ region) →
    ((∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
        minimalOrbitCoverProjection S x ∈ W) →
      ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S F B width j ((side / a) * (B₃ * ε₁ / 2)) A u) ∧
    (5 ≤ M₁ → (side + 2 * M₁ * a) * ε₁ ≤ 2 * aV1 * R₂ * M₁ * a →
      (∀ x ∈ minimalOrbitCoverBox (a0 S) B width (margin + width),
        minimalOrbitCoverProjection S x ∈ region ∩ W) →
      ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
        MinimalOrbitCubeGauge (G := G) S F B width j ((side / a) * B₃ * ε₁) A u ∧
          MinimalOrbitCubeHolder S B width j CInterior ((side / a) * B₃ * ε₁) A)

/-- The covering data used by the class-regularity corollary. -/
def RetainedSupportedMinimiserCoverData (G : GaugeGroup N) (S : SeqDom)
    (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (m₁ R₂ : ℕ) (aV1 B₃ ε₁ : ℝ) : Prop :=
  ∀ j ≤ S.k, ∀ B : CoverGridBox, (∀ i, B.cells i = B.cells 0) →
    let M₁ := S.L ^ m₁
    let width := M₁ * S.L ^ j
    let a := sp S.L S.k j
    let side : ℝ := (B.cells 0 : ℝ) * M₁ * a
    let margin := 2 * R₂ * width
    2 * (R₂ : ℝ) * M₁ * a ≤ side → side * ε₁ ≤ 2 * aV1 * R₂ * M₁ * a →
    (∃ x ∈ minimalOrbitCoverBox (a0 S) B width 0, minimalOrbitCoverProjection S x ∈ S.Ω j) →
    (∀ x ∈ minimalOrbitCoverBox (a0 S) B width margin,
      minimalOrbitCoverProjection S x ∈ (S.Ω (j - 1) \ S.Ω (j + 1)) ∩ W) →
    ∃ (u : CoverSite → Matˣ) (A : Fin 4 → CoverSite → Mat),
      MinimalOrbitCubeGauge (G := G) S (supportedConfigValue S (S.ef ⁻¹' W) U) B width j
        ((side / a) * (B₃ * ε₁ / 2)) A u

/-- The class of a support retains cubes with the full (26Ma_j) collar.
Here the class cube with integer lower corner (c) and side (s)
has real faces at (a_0(c_i-1/2)) and (a_0(c_i+s-1/2)). -/
def RetainedSupportedMinimiserRegularCorollary (G : GaugeGroup N) (S : SeqDom)
    (W : Set (Torus[S])) (U : SupportedConfig S (S.ef ⁻¹' W) N)
    (m₁ R₂ : ℕ) (aV1 B₃ ε₁ : ℝ) : Prop :=
  S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → 1 ≤ R₂ →
  0 ≤ ε₁ → ε₁ ≤ aV1 → 1 ≤ B₃ →
  40 * (S.L : ℝ)^S.mM * ε₁ ≤ aV1 * R₂ * (S.L : ℝ)^m₁ →
  RetainedSupportedMinimiserCoverData G S W U m₁ R₂ aV1 B₃ ε₁ →
  ∀ j ≤ S.k, ∀ (c : CoverSite) (s : ℕ),
    S.toDomSeq.LiftCube S.mM j (20 * S.L ^ S.mM * S.L ^ j) c s →
    (∀ x : Fin 4 → ℝ,
      (∀ i, a0 S * ((c i : ℝ) - 1/2) - 26 * (S.L : ℝ)^S.mM * sp S.L S.k j ≤ x i ∧
        x i ≤ a0 S * ((c i : ℝ) + s - 1/2) + 26 * (S.L : ℝ)^S.mM * sp S.L S.k j) →
      minimalOrbitCoverProjection S x ∈ W) →
    RetainedMinimiserRegularOnCube G S (supportedConfigValue S (S.ef ⁻¹' W) U) j c s (B₃ * ε₁)

end

end CoreLean.RetainedVariational
