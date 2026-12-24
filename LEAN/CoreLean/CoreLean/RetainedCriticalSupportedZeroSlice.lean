module

public import CoreLean.RetainedSupportInner
public import CoreLean.RetainedCriticalSupportedSliceReference

@[expose] public section

/-! The strict real zero-data slice at a supported critical reference. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  WalkLocal PairConcrete BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The real zero-data comparison uses the same physical linearising
map as the critical reconstruction. -/
def RetainedSupportedZeroSliceAt (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (a₄ rReal : ℝ) : Prop :=
  ∃ (r θ C₅ : ℝ) (D : Forms → Rows[Ω]),
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG Ω U J
    let K := retainedFunctionalGauge hG Ω U
    let E (A : Forms) := (action (AverageHolo.moveC U (aC S • (A - H (D A))))).re
    0 < rReal ∧ 2 * a₄ < r ∧ RetainedLinearisingAt hG Ω U 0 J r θ C₅ D ∧ D 0 = 0 ∧
    (∀ ν, (∀ c, ν c ∈ G.lie) → ∀ μ x, H ν μ x ∈ G.lie) ∧ K ∘ₗ H = 0 ∧
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' Ω) A = A → (∀ μ x, A μ x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A ≤ rReal → ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie) ∧
    (∀ X ∈ RetainedSupportedCriticalSlice hG Ω U a₄ 0, X ≠ 0 → E 0 < E X)

/-- The strict zero slice on the common grid of a supported minimiser. -/
def RetainedSupportedZeroSliceTheorem (hG : G.LieInput) (L m₁ R₁ Rzero : ℕ)
    (cZero a₄ rReal : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → S.mM = m₁ → Rzero ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ Rzero W →
    ∀ (U : SupportedConfig S (S.ef ⁻¹' W) N) (α : ℝ), 0 < α → α ≤ cZero →
      SupportedRegularField S hG (S.ef ⁻¹' W) U α →
      SupportedCriticalField S hG (S.ef ⁻¹' W) U →
      RetainedSupportedZeroSliceAt hG (retainedSupportInner S m₁ R₁ W)
        (supportedConfigValue S (S.ef ⁻¹' W) U) a₄ rReal


/-- The first physical fixed point is zero at the critical reference,
so its strict slice minimum is the actual zero form. -/
theorem retained_supported_zero_slice_of_reference (hG : G.LieInput) (hGc : IsClosed G.mats)
    (Ω : Set Torus) (U : Cfg) (D : Forms → Rows[Ω]) (F₁ : Lie[hG] → Forms)
    (hU : LatticeKappa.IsGField G U) (hAlg : RetainedCriticalSupportedOperatorAlgebra hG Ω U)
    {r θ C₅ a₄ rReal : ℝ} (ha₄ : 0 < a₄) (hr : 2*a₄ < r) (hrReal : 0 < rReal)
    (hWide : WideDom S (S.ef ⁻¹' Ω)) (hRM : 2*S.L ≤ S.R*S.L^S.mM) :
    let J := current (aC S) hG U
    let p := piF1 hG (S.ef ⁻¹' Ω)
    RetainedLinearisingAt hG Ω U 0 J r θ C₅ D →
    RetainedFunctionalAtBackground hG Ω U J r D →
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotentialPi hG Ω U J D A.val) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → landauValueNorm (fun _ => 1) (-1) A < r →
      ∀ c, D A c ∈ G.lie) →
    (∀ A : Forms, p A = A → ∀ c : retainedLayerBonds S Ω,
      Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val ∈ G.lieC) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c ∈ G.lie) →
    (∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG Ω U J D A) (F₁ A)) →
    retainedFluctuationCovariance hG Ω U J J = 0 →
    (∀ A : Forms, p A = A → (∀ i x, A i x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A ≤ rReal → ∀ c, retainedConstraintRemainder Ω U A c ∈ G.lie) →
    RetainedSupportedZeroSliceAt hG Ω U a₄ rReal := by
  intro J P hLin hFunc hPot hD hQ hQreal hFixed hCov hR
  have hrpos : 0 < r := (mul_pos (by norm_num : (0 : ℝ) < 2) ha₄).trans hr
  have hvZero : landauValueNorm (fun _ => 1) (-1) (0 : Forms) = 0 := by
    rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
  have hBounds := hLin.1 0 (fun _ _ => (G.lieCSubmodule hG).zero_mem) (hvZero.trans_le hrpos.le)
  have hDZero : D 0 = 0 := by
    have h := hBounds.2.2.2.2.2.1
    rw [hvZero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ← retainedLinearisingLayerScale_norm] at h
    exact (retainedLinearisingLayerScale Ω).injective
      ((norm_le_zero_iff.mp h).trans ((retainedLinearisingLayerScale Ω).map_zero).symm)
  have hnZero : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, (retainedDivergenceFixedFieldEquiv hG U).map_zero, norm_zero]
  have hFZero := (retained_critical_supported_first_zero hG Ω U D F₁ ha₄.le hCov hDZero hPot.2.2.2.1
    (hFixed 0 (hnZero.trans_le ha₄.le))).1
  let B := dirichletH1 hG Ω U J (retainedLayerExtendL Ω (0 : Rows[Ω]))
  have hB : B = 0 := by simp only [B, map_zero]
  have hBnorm : landauFieldNorm U (fun _ => 1) B ≤ a₄ := by
    rw [hB]
    exact hnZero.trans_le ha₄.le
  have hMin := retained_critical_supported_reference_slice_minimum hG hGc Ω U D F₁ 0
    (fun _ => G.zero_mem_lie) hU hAlg ha₄ hr hWide hRM hFunc hPot hD hQ hQreal hBnorm hFixed
  have hX : F₁ (retainedLieProjection hG B) + B = 0 := by rw [hB, map_zero, hFZero, add_zero]
  have hStrict := hMin.2
  change ∀ A ∈ RetainedSupportedCriticalSlice hG Ω U a₄ 0, A ≠ F₁ (retainedLieProjection hG B) + B → _ at hStrict
  rw [hX] at hStrict
  exact ⟨r, θ, C₅, D, hrReal, hr, hLin, hDZero, hAlg.liftPiReal,
    (retained_critical_supported_reference_gauge hG Ω U hAlg).1, hR, hStrict⟩

end

end CoreLean.RetainedVariational