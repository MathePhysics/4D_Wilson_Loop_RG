module

public import CoreLean.PairDirichletBackgroundOperatorAnalytic
public import CoreLean.FluctuationPropagator

@[expose] public section

/-! The concrete statement of the retained fluctuation propagator theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds WalkBridge SmallFieldBlocks MeasureTheory PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "domain[" S "," Ω "]" => (SeqDom.ef S ⁻¹' Ω)

/-- The average as a map from supported fine fields to zero-extended
Lie-valued data on the retained bonds. -/
def retainedFluctuationQ {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Forms →ₗ[ℂ] LayerFields :=
  retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ
    retainedLayerRestrictL ΩD ∘ₗ Qseq S (fun _ => True) logM V ∘ₗ piF1 hG domain[S,ΩD]

/-- The gradient on the supported fine spaces, represented on ambient forms. -/
def retainedFluctuationD {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Scalars →ₗ[ℂ] Forms :=
  piF1 hG domain[S,ΩD] ∘ₗ D0L (aC S) V ∘ₗ piF0 hG domain[S,ΩD]

/-- The divergence on the supported fine spaces, represented on ambient forms. -/
def retainedFluctuationDs {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    Forms →ₗ[ℂ] Scalars :=
  piF0 hG domain[S,ΩD] ∘ₗ Ds1L (aC S) V ∘ₗ piF1 hG domain[S,ΩD]

/-- The retained fluctuation projection, extended to the ambient space. -/
def retainedFluctuationProjection {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let R := RsD S hG (fun _ => True) logM V 1 domain[S,ΩD]
  piF1 hG domain[S,ΩD] - dirichletH1 hG ΩD V J ∘ₗ retainedFluctuationQ hG ΩD V -
    dirichletG1 hG ΩD V J ∘ₗ retainedFluctuationD hG ΩD V ∘ₗ R ∘ₗ retainedFluctuationDs hG ΩD V

/-- The retained fluctuation covariance. -/
def retainedFluctuationCovariance {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let F := dirichletG1 hG ΩD V J
  let R := RsD S hG (fun _ => True) logM V 1 domain[S,ΩD]
  F - F ∘ₗ retainedFluctuationD hG ΩD V ∘ₗ R ∘ₗ retainedFluctuationDs hG ΩD V ∘ₗ F -
    dirichletH1 hG ΩD V J ∘ₗ retainedFluctuationQ hG ΩD V ∘ₗ F

/-- Real supported fields, as a real submodule of the complex ambient fields. -/
def retainedRealForms {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) : Submodule ℝ Forms where
  carrier := {A | piF1 hG domain[S,ΩD] A = A ∧ ∀ i x, A i x ∈ G.lie}
  zero_mem' := ⟨map_zero _, fun _ _ => G.zero_mem_lie⟩
  add_mem' {A B} hA hB :=
    ⟨by rw [map_add, hA.1, hB.1], fun i x => hG.add_mem _ (hA.2 i x) _ (hB.2 i x)⟩
  smul_mem' t A hA := by
    have ht : (t • A : Forms) = (t : ℂ) • A := by
      funext i x
      ext j k
      rfl
    refine ⟨?_, fun i x => ?_⟩
    · rw [ht, map_smul, hA.1]
    · rw [ht]
      exact G.smul_mem_lie (hA.2 i x) t

/-- The real fluctuation space with both constraints imposed. -/
def retainedRealFluctuations {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) : Submodule ℝ Forms :=
  retainedRealForms hG ΩD ⊓
    ((retainedFluctuationQ hG ΩD V).restrictScalars ℝ).ker ⊓
    (((RsD S hG (fun _ => True) logM V 1 domain[S,ΩD]) ∘ₗ
      retainedFluctuationDs hG ΩD V).restrictScalars ℝ).ker

/-- The precision in the manuscript's fluctuation density. The
constraint terms of the fine inverse vanish on the fluctuation space. -/
def retainedFluctuationPrecision {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, V, J, 1, domain[S,ΩD]⟩
  hessLin (aC S) hG (aC_ne S) V - PairConcrete.dirichletDeltaPi S hG d - dirichletDelta2pi hG ΩD V J

/-- The final claims at one pair. The three groups are the clauses of
the fluctuation propagator theorem. -/
def RetainedFluctuationClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (X J : Forms) (B₁ δ₁ : ℝ) : Prop :=
  let V (p : Forms × Forms) := AverageHolo.moveC U (truncD S domain[S,ΩD] p.1)
  let p₀ := (X, J)
  let V₀ := V p₀
  let F := dirichletG1 hG ΩD V₀ J
  let Gp₀ := Gp S hG (fun _ => True) logM V₀ 1 domain[S,ΩD]
  let Q := retainedFluctuationQ hG ΩD V₀
  let D := retainedFluctuationD hG ΩD V₀
  let Ds := retainedFluctuationDs hG ΩD V₀
  let R := RsD S hG (fun _ => True) logM V₀ 1 domain[S,ΩD]
  let P := retainedFluctuationProjection hG ΩD V₀ J
  let C := retainedFluctuationCovariance hG ΩD V₀ J
  let Pt := transpose (pairForm1 (aC S)) (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) P
  let B (A F : Forms) := (pairForm1 (aC S) A F).re
  let currentPair := J = current (aC S) hG V₀
  let block (y : Bp S) := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  let a (y : Bp S) := a0 S * aB S y
  let E (y y' : Bp S) := B₁ * Real.exp (-δ₁ * dB S y y')
  let Z := retainedRealFluctuations hG ΩD V₀
  letI : MeasurableSpace Z := borel Z
  let T := retainedFluctuationPrecision hG ΩD V₀ J
  -- (i)
  ((∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationProjection hG ΩD (V p) p.2 A) p₀) ∧
    (∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationCovariance hG ΩD (V p) p.2 A) p₀) ∧
    ∀ (y y' : Bp S) (x : Fine), x ∈ block y →
      ∀ (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ j z, ‖f j z‖ ≤ M) → (∀ j z, z ∉ block y' → f j z = 0) →
      ‖C f i x‖ ≤ E y y' * (a y ^ 2 * M) ∧
      ‖vectorSignedDiff b (aC S) V₀ κ (C f) i x‖ ≤ E y y' * (a y * M)) ∧
  -- (ii)
  (currentPair →
    R ∘ₗ Ds ∘ₗ F = R ∘ₗ Gp₀ ∘ₗ Ds ∧ F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R ∧
    R ∘ₗ Ds ∘ₗ F ∘ₗ D ∘ₗ R = R ∧ Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧
    P ∘ₗ P = P ∧
    (∀ A : Forms, piF1 hG domain[S,ΩD] A = A → Q A = 0 → R (Ds A) = 0 → P A = A) ∧
    C = P ∘ₗ F ∧ C = F ∘ₗ Pt) ∧
  -- (iii)
  (currentPair → LatticeKappa.IsGField G V₀ →
    (∀ A ∈ retainedRealForms hG ΩD, ∀ F ∈ retainedRealForms hG ΩD, B (C A) F = B A (C F)) ∧
    (∀ A ∈ retainedRealForms hG ΩD, 0 ≤ B A (C A)) ∧
    Set.range (fun A : retainedRealForms hG ΩD => C A.1) = (Z : Set Forms) ∧
    ∀ haar : Measure Z, haar.IsAddHaarMeasure →
      let density (A : Z) := ENNReal.ofReal (Real.exp (-(B A.1 (T A.1) / 2)))
      let normalizer := ∫⁻ A : Z, density A ∂haar
      let μ := haar.withDensity fun A => density A / normalizer
      IsProbabilityMeasure μ ∧ ∀ K ∈ retainedRealForms hG ΩD,
        (∫ A : Z, Real.exp (B A.1 K) ∂μ) = Real.exp (B K (C K) / 2))

/-- The retained fluctuation theorem with the constants of the Landau
theorem, quantified before the sequence and the pair. -/
def RetainedFluctuationTheorem {G : GaugeGroup N} (hG : G.LieInput)
    (L M₁ R₁ : ℕ) (ϱb a₂ B₁ δ₁ : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
    ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT →
    (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      S.IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ Set.univ →
    ∀ (X J : Form1 N (SequenceAverages.N0 S)) (α₁ γ : ℝ), 0 ≤ α₁ → 0 ≤ γ →
      (∀ i x, x ∈ nearD S domain[S,ΩD] → X i x ∈ G.lieC) →
      RegCovFieldOn S (nearD S domain[S,ΩD]) U X α₁ →
      (∀ i x, J i x ∈ G.lieC) →
      (∀ j ≤ S.k, ∀ (i : Fin 4) (x : Site (SequenceAverages.N0 S)),
        x ∈ SequenceOperators.bondsOf (S.toDomSeq.Ω j) i →
        (a0 S * (S.L : ℝ)^j)^3 * ‖J i x‖ ≤ γ) →
      (S.L : ℝ)^S.mM * α₀ + α₁ + γ ≤ a₂ →
      RetainedFluctuationClaims hG ΩD U X J B₁ δ₁

end

end CoreLean.WalkLocal
