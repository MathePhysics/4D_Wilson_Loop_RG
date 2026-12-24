module

public import CoreLean.RetainedComparisonCritical
public import CoreLean.RetainedComparisonSegment
public import CoreLean.RetainedSupportInner

@[expose] public section

/-! The physical comparison of the minimisers of nested sequences. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths RelativeAverage PairConcrete
  WalkLocal RetainedGauge BlockFormDirichlet BlockFormDirichlet.LayerBump SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local instance comparisonBackgroundDecEq (S : SeqDom) : DecidableEq (LBond S) := Classical.decEq _

/-- The physical supported background map evaluated with the second
fixed point and the actual principal constraint. -/
def retainedSupportedComparisonSolution {S : SeqDom} (hG : G.LieInput)
    (ΩD : Set (Torus[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → (retainedLayerBonds S ΩD → Mat))
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]) (B : LBond S → Mat) : Forms[S] :=
  retainedDivergenceFixedSolution hG ΩD U (current (aC S) hG U) D F₀
    (dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD)
    (fun c => retainedBackgroundConstraint V₀ B c.val)

/-- The supported background conclusions used by comparison. -/
def RetainedComparisonBackgroundAt {S : SeqDom} (hG : G.LieInput)
    (W : Set (Fine[S])) (ΩD : Set (Torus[S])) (U : Cfg[S]) (V₀ : LBond S → Matˣ)
    (D : Forms[S] → (retainedLayerBonds S ΩD → Mat))
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S])
    (α r δ βb B₆ B₆' : ℝ) : Prop :=
  let φ := retainedSupportedComparisonSolution hG ΩD U V₀ D F₀
  φ 0 = 0 ∧
  ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
    let A := φ B
    let Z := AverageHolo.moveC U (aC S • A)
    let w := principalAdmissibleTransformation S .mean U Z
    let U' := Z.gauge w
    AnalyticAt ℂ φ B ∧
    (∀ c : LBond S, ∀ b : Mat, b ∈ G.lieC →
      let ΔB : LBond S → Mat := Pi.single (M := fun _ : LBond S => Mat) c b
      RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖ΔB‖ (fderiv ℂ φ B ΔB)) ∧
    ((∀ c, B c ∈ G.lie) →
      SupportedMinimalField S hG W α (retainedBackgroundMovedData V₀ B) (restrictSupport S W U') ∧
        InAxialGauge S .mean U U')

private theorem comparison_supported_estimate {T : SeqDom} (hG : G.LieInput) (U : Cfg[T])
    (φ : (LBond T → Mat) → Forms[T]) (φZero : φ 0 = 0) (r δ βb B₆ B₆' : ℝ)
    (hr : 0 ≤ r) (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hRM : T.L ≤ T.R * T.L ^ T.mM)
    (hSum : (T.toContSeq).r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hAnalytic : ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r → AnalyticAt ℂ φ B)
    (hDerivative : ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
      ∀ c : LBond T, ∀ b ∈ G.lieC,
        let H := Pi.single (M := fun _ : LBond T => Mat) c b
        RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' ‖H‖ (fderiv ℂ φ B H))
    (B : LBond T → Mat) (hB : ∀ c, B c ∈ G.lieC) (hNorm : ‖B‖ ≤ r)
    (s : Finset (LBond T)) (hS : ∀ c ∉ s, B c = 0)
    (y : Bp T) (x : Fine[T]) (hx : bc T.toDomSeq x = y.val) :
    let K := φ B
    let a := sp T.L T.k (T.toDomSeq.sc y.val)
    let M := retainedComparisonMoment T δ s B y
    (a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ +
      (a^3 * ‖fun i => Ds2 (aC T) U (D1 (aC T) U K) i x‖ +
        a^3 * ‖fun i => Lap (aC T) U (K i) x‖) ≤ 2 * B₆ * M) ∧
    2 * B₆ * M ≤ 16 * B₆ * (T.toContSeq).c1 (1 / 2) δ *
      Real.exp (-(δ / 2) * retainedDirectionDistance T s y.val) * ‖B‖ := by
  have hr' : ‖(0 : LBond T → Mat)‖ ≤ r := by simpa only [norm_zero] using hr
  have hSupport : ∀ c ∉ s, (B - 0) c = 0 := by simpa only [sub_zero] using hS
  have h := retained_comparison_segment hG U φ hδ hB₆ hRM hSum hAnalytic hDerivative
    0 B (fun _ => (G.lieCSubmodule hG).zero_mem) hB hr' hNorm s hSupport y x hx
  dsimp only at h
  rw [φZero, sub_zero, sub_zero] at h
  obtain ⟨hFirst, hSecond, hShell⟩ := h
  refine ⟨(add_le_add hFirst hSecond).trans_eq ?_, hShell⟩
  ring

/-- Comparison at the physical supported background supplied by the
support and background-field theorems. -/
theorem retained_comparison_of_supported_background (S T : SeqDom) (hG : G.LieInput)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT = T.mT)
    (W₁ : Set (Fine[S])) (W : Set (Fine[T])) (U : Cfg[S])
    (hW₁ : SupportCollar S W₁) (hW : SupportCollar T W)
    (hRM₁ : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (α r δ βb B₆ B₆' : ℝ) (hr : 0 ≤ r) (hδ : 0 < δ) (hB₆ : 0 ≤ B₆)
    (hSum : (T.toContSeq).r1 (1 / 2) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hCritical : SupportedCriticalField S hG W₁ (restrictSupport S W₁ U))
    (hBounds : RetainedBaseFieldBounds hG W₁ U α)
    (hLinks : ∀ i x, x ∈ SequenceOperators.bondsOf W₁ i → U i x ∈ G.carrier) :
    let hN := retained_comparison_lattice_size S T hL hk hm
    let U' : Cfg[T] := hN ▸ U
    let V₀ := layerData T U'
    (∀ j (x : Fine[S]), T.ef (hN ▸ x) ∈ T.Ω j → S.ef x ∈ S.Ω j) →
    (∀ x : Fine[T], x ∈ W → (hN.symm ▸ x : Fine[S]) ∈ W₁) →
    (∀ U' : SupportedConfig T W N, U' ∈ SupportedDataFibre T W V₀ → SupportedRegularField T hG W U' α →
      SupportedCriticalField T hG W U' → SupportedMinimalField T hG W α V₀ U') →
    ∀ (ΩD : Set (Torus[T])) (U₀ : Cfg[T]) (m₁ R₁ : ℕ),
    restrictSupport T W U₀ = restrictSupport T W U' →
    let W₁' : Set (Fine[T]) := hN ▸ W₁
    ((RetainedBaseNeighbourhood T m₁ R₁ (T.ef '' W) W₁' → ΩD = T.ef '' W ∧ U₀ = U') ∧
      (¬ RetainedBaseNeighbourhood T m₁ R₁ (T.ef '' W) W₁' →
        ΩD = retainedSupportInner T m₁ R₁ (T.ef '' W))) →
    ∀ (D : Forms[T] → (retainedLayerBonds T ΩD → Mat))
      (F₀ : lieForms (n := SequenceAverages.N0 T) hG → Forms[T]),
    RetainedComparisonBackgroundAt hG W ΩD U₀ V₀ D F₀ α r δ βb B₆ B₆' →
    SupportedMinimalField T hG W α V₀ (restrictSupport T W U') ∧
    ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
      let φ := retainedSupportedComparisonSolution hG ΩD U₀ V₀ D F₀
      let K := φ B
      let Z := AverageHolo.moveC U₀ (aC T • K)
      let w := principalAdmissibleTransformation T .mean U₀ Z
      let C := restrictSupport T W (Z.gauge w)
      let s := Finset.univ.filter fun c => B c ≠ 0
      C = restrictSupport T W ((AverageHolo.moveC U' (aC T • K)).gauge w) ∧
      (∀ y : Bp T, ∀ x : Fine[T], bc T.toDomSeq x = y.val →
        let j := T.toDomSeq.sc y.val
        let a := sp T.L T.k j
        let M := retainedComparisonMoment T δ s B y
        (a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U₀ K i x‖ +
          (a^3 * ‖fun i => Ds2 (aC T) U₀ (D1 (aC T) U₀ K) i x‖ +
            a^3 * ‖fun i => Lap (aC T) U₀ (K i) x‖) ≤ 2 * B₆ * M) ∧
        2 * B₆ * M ≤ 16 * B₆ * (T.toContSeq).c1 (1 / 2) δ *
          Real.exp (-(δ / 2) * retainedDirectionDistance T s y.val) * ‖B‖) ∧
      ((∀ c, B c ∈ G.lie) → SupportedMinimalField T hG W α (retainedBackgroundMovedData V₀ B) C ∧
        InAxialGauge T .mean U₀ (Z.gauge w)) := by
  classical
  intro hN U' V₀ hNest hSub hMinimal ΩD U₀ m₁ R₁ hAgree W₁' _ D F₀ hBackground
  have hCrit := retained_comparison_restrict_critical S T hG hL hk hm W₁ W U
    hW₁ hW hRM₁ hRM hNest hCritical
  have hReg := retained_comparison_restrict_regular S T hG hL hk hm W₁ W U α hBounds hLinks hNest hSub
  have hData : restrictSupport T W U' ∈ SupportedDataFibre T W V₀ := by
    intro c hc
    exact supportSetting_restricted_data T W hW hRM U' c hc
  refine ⟨hMinimal _ hData hReg hCrit, ?_⟩
  intro B hB hNorm φ K Z w C s
  refine ⟨?_, ?_, ?_⟩
  · funext b
    have h₁ := congrFun hAgree b
    change (Z.gauge w) b.val.1 b.val.2 =
      ((AverageHolo.moveC U' (aC T • K)).gauge w) b.val.1 b.val.2
    simp only [Z, Config.gauge, AverageHolo.moveC]
    change U₀ b.val.1 b.val.2 = U' b.val.1 b.val.2 at h₁
    rw [h₁]
  · intro y x hx j a M
    obtain ⟨hZero, hBkg⟩ := hBackground
    have hSupport : ∀ c ∉ s, B c = 0 := by
      intro c hc
      by_contra! hn
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    exact comparison_supported_estimate hG U₀ φ hZero r δ βb B₆ B₆' hr hδ hB₆
      ((by omega : T.L ≤ 2 * T.L).trans hRM) hSum (fun b hb hn => (hBkg b hb hn).1)
      (fun b hb hn => (hBkg b hb hn).2.1) B hB hNorm s hSupport y x hx
  · intro hReal
    exact (hBackground.2 B hB hNorm).2.2 hReal

end

end CoreLean.RetainedVariational
