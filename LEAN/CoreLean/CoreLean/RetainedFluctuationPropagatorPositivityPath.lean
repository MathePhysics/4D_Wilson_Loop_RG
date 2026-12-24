module

public import CoreLean.RetainedFluctuationPropagatorPositivity
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

@[expose] public section

/-! Positivity of the corrected retained precision from the weighted contraction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private theorem weightedNorm_real_smul_le
    (V : Config N (SequenceAverages.N0 S)) (ρ : ℝ) (base : Bp S) (A : Forms)
    (t : ℝ) (ht : 0 ≤ t) :
    dirichletWeightedFieldNorm V ρ base ((t : ℂ) • A) ≤
      t * dirichletWeightedFieldNorm V ρ base A := by
  let M := dirichletWeightedFieldNorm V ρ base A
  have hA := (dirichletWeightedFieldNorm_le_iff V ρ base A).mp (le_rfl : M ≤ M)
  apply (dirichletWeightedFieldNorm_le_iff V ρ base _).mpr
  constructor
  · intro p i x hx
    have h := hA.1 p i x hx
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    calc
      _ = t * (Real.exp (ρ * dB S p base) * (a0 S * aB S p) * ‖A i x‖) := by ring
      _ ≤ t * M := mul_le_mul_of_nonneg_left h ht
  · intro p b i κ x hx
    have h := hA.2 p b i κ x hx
    simp only [map_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    calc
      _ = t * (Real.exp (ρ * dB S p base) * (a0 S * aB S p)^2 *
        ‖vectorSignedDiff b (aC S) V κ A i x‖) := by ring
      _ ≤ t * M := mul_le_mul_of_nonneg_left h ht

private theorem retainedFluctuation_pos_path_unit {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (C : Module.End ℂ Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V) (base : Bp S)
    {ρ q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let data : Data S N := ⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩
    let Δ := DeltaAD S hG data.inN data.log V 1 data.ΩD (aC_ne S)
    let size := dirichletWeightedFieldNorm V ρ base
    (∀ A, P A = A → size (cinv P Δ (C A)) ≤ q * size A) →
    ∀ t : unitInterval, IsUnit (ckern P (Δ - ((t : ℝ) : ℂ) • C)) := by
  intro P data Δ size hC t
  have hP : ∀ A, P (P A) = P A := piF1_idem hG _
  have hSize := dirichletWeightedFieldNorm_nonneg V ρ base
  have hCt (A : Forms) (hA : P A = A) :
      size (cinv P Δ ((((t : ℝ) : ℂ) • C) A)) ≤ q * size A := by
    change size (cinv P Δ (((t : ℝ) : ℂ) • C A)) ≤ _
    rw [map_smul]
    calc
      _ ≤ (t : ℝ) * size (cinv P Δ (C A)) := weightedNorm_real_smul_le V ρ base _ _ t.2.1
      _ ≤ (t : ℝ) * (q * size A) := mul_le_mul_of_nonneg_left (hC A hA) t.2.1
      _ ≤ q * size A := mul_le_of_le_one_left (mul_nonneg hq (hSize A)) t.2.2
  exact (compressed_inverse_of_size_contraction P Δ _ hP hUnits.2.2 size hSize
    (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V ρ base)
    (dirichletWeightedFieldNorm_add_le V ρ base) hq hq' hCt).1

/-- The physical bilinear pairing on the real supported fine space. -/
def retainedFluctuation_physical_real_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) : LinearMap.BilinForm ℝ (retainedRealForms hG ΩD) :=
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  LinearMap.mk₂ ℝ (fun a b => (B a.1 b.1).re)
    (fun a a' b => by simp [LinearMap.add_apply])
    (fun t a b => by
      change (B ((t : ℂ) • a.1) b.1).re = t * (B a.1 b.1).re
      simp [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re])
    (fun a b b' => by simp)
    (fun t a b => by
      change (B a.1 ((t : ℂ) • b.1)).re = t * (B a.1 b.1).re
      simp [smul_eq_mul, Complex.mul_re])

private theorem affine_real_precision_positive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (T₀ T₁ : Module.End ℝ E)
    (hSym₀ : ∀ x y, B x (T₀ y) = B y (T₀ x))
    (hSym₁ : ∀ x y, B x (T₁ y) = B y (T₁ x))
    (hPos₀ : ∀ x ≠ 0, 0 < B x (T₀ x))
    (hSurj : ∀ t : unitInterval, Function.Surjective
      (((1 - (t : ℝ)) • T₀ + (t : ℝ) • T₁) : Module.End ℝ E)) :
    ∀ x ≠ 0, 0 < B x (T₁ x) := by
  let T (t : unitInterval) : Module.End ℝ E := (1 - (t : ℝ)) • T₀ + (t : ℝ) • T₁
  have htZero : ((0 : unitInterval) : ℝ) = 0 := rfl
  have htOne : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hSep (x : E) (hx : ∀ y, B x y = 0) : x = 0 := by
    by_contra h
    exact (hPos₀ x h).ne' (hx (T₀ x))
  have hSym (t : unitInterval) (x y : E) : B x (T t y) = B y (T t x) := by
    simp only [T, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      hSym₀ x y, hSym₁ x y]
  have hStart (x : E) (hx : x ≠ 0) : 0 < B x (T 0 x) := by
    simpa only [T, htZero, sub_zero, one_smul, zero_smul, add_zero] using hPos₀ x hx
  let T₀L : E →L[ℝ] E := LinearMap.toContinuousLinearMap T₀
  let T₁L : E →L[ℝ] E := LinearMap.toContinuousLinearMap T₁
  have hT : Continuous fun p : unitInterval × E => T p.1 p.2 := by
    change Continuous fun p : unitInterval × E =>
      (1 - (p.1 : ℝ)) • T₀L p.2 + (p.1 : ℝ) • T₁L p.2
    have ht : Continuous fun p : unitInterval × E => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (T₀L.continuous.comp continuous_snd)).add
      (ht.smul (T₁L.continuous.comp continuous_snd))
  let Bc : E →L[ℝ] E →L[ℝ] ℝ := B.toContinuousBilinearMap
  have hCont : Continuous fun p : unitInterval × E => B p.2 (T p.1 p.2) := by
    change Continuous fun p : unitInterval × E => Bc p.2 (T p.1 p.2)
    exact (Bc.continuous.comp continuous_snd).clm_apply hT
  intro x hx
  have h := retainedFluctuation_bilinear_posdef_path B T hSep hCont hSym hSurj hStart 1 x hx
  simpa only [T, htOne, sub_self, one_smul, zero_smul, zero_add] using h

/-- Positivity is preserved along an invertible affine path of supported real precisions. -/
theorem affine_compressed_precision_positive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] (X : Submodule ℝ E) (B : LinearMap.BilinForm ℝ X)
    (P T C : Module.End ℂ E) (hP : ∀ x, P (P x) = P x)
    (hPX : ∀ x : X, P x.1 = x.1)
    (hUnits : ∀ t : unitInterval, IsUnit (ckern P (T - ((t : ℝ) : ℂ) • C))) :
    let T₀ := P ∘ₗ T ∘ₗ P
    let T₁ := P ∘ₗ (T - C) ∘ₗ P
    ∀ (hReal₀ : ∀ x : X, T₀ x.1 ∈ X) (hReal₁ : ∀ x : X, T₁ x.1 ∈ X),
    let R₀ : Module.End ℝ X :=
      ((T₀.restrictScalars ℝ).comp X.subtype).codRestrict X hReal₀
    let R₁ : Module.End ℝ X :=
      ((T₁.restrictScalars ℝ).comp X.subtype).codRestrict X hReal₁
    (∀ x y, B x (R₀ y) = B y (R₀ x)) → (∀ x y, B x (R₁ y) = B y (R₁ x)) →
    (∀ x ≠ 0, 0 < B x (R₀ x)) → ∀ x ≠ 0, 0 < B x (R₁ x) := by
  intro T₀ T₁ hReal₀ hReal₁ R₀ R₁ hSym₀ hSym₁ hPos₀
  let R (t : unitInterval) : Module.End ℝ X := (1 - (t : ℝ)) • R₀ + (t : ℝ) • R₁
  have hSmul (t : ℝ) (x : E) : t • x = (t : ℂ) • x := by
    simpa using (smul_assoc t (1 : ℂ) x).symm
  have hPath (t : unitInterval) (x : X) :
      (R t x).1 = P ((T - ((t : ℝ) : ℂ) • C) (P x.1)) := by
    change (1 - (t : ℝ)) • P (T (P x.1)) + (t : ℝ) • P ((T - C) (P x.1)) =
      P ((T - ((t : ℝ) : ℂ) • C) (P x.1))
    rw [hSmul, hSmul]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, LinearMap.smul_apply, LinearMap.sub_apply,
      map_sub, map_smul]
    module
  have hSurj (t : unitInterval) : Function.Surjective (R t) := by
    apply LinearMap.injective_iff_surjective.1
    intro x y he
    let A := T - ((t : ℝ) : ℂ) • C
    let F := cinv P A
    have hL (z : X) : F (P (A (P z.1))) = z.1 := by
      have hFP (W : E) : F (P W) = F W := cinv_P (T := A) hP W
      rw [hFP, (cinv_T_P (T := A) hP (hUnits t) z.1), hPX]
    apply Subtype.ext
    have he' := congrArg (fun z : X => z.1) he
    change (R t x).1 = (R t y).1 at he'
    rw [hPath, hPath] at he'
    exact (hL x).symm.trans ((congrArg F he').trans (hL y))
  exact affine_real_precision_positive B R₀ R₁ hSym₀ hSym₁ hPos₀ hSurj

/-- Positivity of the supported fine precision along a contracting affine correction
whose endpoints preserve the real fields and are symmetric for the physical pairing. -/
theorem retainedFluctuation_corrected_precision_positive {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (C : Module.End ℂ Forms) (hUnits : RetainedPropagatorInvertible hG ΩD V) (base : Bp S)
    {ρ q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    let X := retainedRealForms hG ΩD
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let data : Data S N := ⟨fun _ => True, logM, V, 0, 1, S.ef ⁻¹' ΩD⟩
    let Δ := DeltaAD S hG data.inN data.log V 1 data.ΩD (aC_ne S)
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let T₀ := P ∘ₗ Δ ∘ₗ P
    let T₁ := P ∘ₗ (Δ - C) ∘ₗ P
    let size := dirichletWeightedFieldNorm V ρ base
    (∀ A, P A = A → size (cinv P Δ (C A)) ≤ q * size A) →
    (∀ A ∈ X, T₀ A ∈ X) → (∀ A ∈ X, T₁ A ∈ X) →
    (∀ A ∈ X, ∀ A' ∈ X, B A (T₁ A') = B A' (T₁ A)) →
    (∀ A ∈ X, A ≠ 0 → 0 < (B A (T₀ A)).re) →
    ∀ A ∈ X, A ≠ 0 → 0 < (B A (T₁ A)).re := by
  intro X P data Δ B T₀ T₁ size hC hT₀ hT₁ hSym₁ hPos₀
  let Bx := retainedFluctuation_physical_real_pair hG ΩD
  let Rx₀ : Module.End ℝ X :=
    ((T₀.restrictScalars ℝ).comp X.subtype).codRestrict X (fun x => hT₀ x.1 x.2)
  let Rx₁ : Module.End ℝ X :=
    ((T₁.restrictScalars ℝ).comp X.subtype).codRestrict X (fun x => hT₁ x.1 x.2)
  have hPX (x : X) : P x.1 = x.1 := x.2.1
  have hUnit := retainedFluctuation_pos_path_unit hG ΩD V C hUnits base (ρ := ρ) hq hq' hC
  have hSym₀x (x y : X) : Bx x (Rx₀ y) = Bx y (Rx₀ x) := by
    change (B x.1 (P (Δ (P y.1)))).re = (B y.1 (P (Δ (P x.1)))).re
    apply congrArg Complex.re
    rw [← CriticalSequence.piF1_symm, ← CriticalSequence.piF1_symm, hPX, hPX]
    exact (pairForm1_symm _ _ _).trans (DAD_symm S hG data hUnits.1 hUnits.2.1 _ _ (hPX y) (hPX x))
  have hSym₁x (x y : X) : Bx x (Rx₁ y) = Bx y (Rx₁ x) :=
    congrArg Complex.re (hSym₁ x.1 x.2 y.1 y.2)
  have hPos₀x (x : X) (hx : x ≠ 0) : 0 < Bx x (Rx₀ x) :=
    hPos₀ x.1 x.2 (fun he => hx (Subtype.ext he))
  intro A hA hA0
  let x : X := ⟨A, hA⟩
  have h := affine_compressed_precision_positive X Bx P Δ C (piF1_idem hG (S.ef ⁻¹' ΩD))
    hPX hUnit (fun x => hT₀ x.1 x.2) (fun x => hT₁ x.1 x.2)
    hSym₀x hSym₁x hPos₀x
  exact h x
    (fun he => hA0 (congrArg (fun u : X => u.1) he))

/-- Positivity of the full retained precision under the same weighted contraction
used to construct the corrected Green operator. -/
theorem retainedFluctuationFinePrecision_positive {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V) (base : Bp S)
    {ρ q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    let X := retainedRealForms hG ΩD
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let data : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let Δ := DeltaAD S hG data.inN data.log V 1 data.ΩD (aC_ne S)
    let D := dirichletDeltaPi S hG data + dirichletDelta2pi hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let T₀ := P ∘ₗ Δ ∘ₗ P
    let T₁ := retainedFluctuationFinePrecision hG ΩD V J
    let size := dirichletWeightedFieldNorm V ρ base
    (∀ A, P A = A → size (cinv P Δ (D A)) ≤ q * size A) →
    (∀ A ∈ X, T₀ A ∈ X) → (∀ A ∈ X, T₁ A ∈ X) →
    (∀ A ∈ X, A ≠ 0 → 0 < (B A (T₀ A)).re) →
    ∀ A ∈ X, A ≠ 0 → 0 < (B A (T₁ A)).re := by
  intro X P data Δ D B T₀ T₁ size hC hT₀ hT₁ hPos₀
  have h₁fine : IsUnit (ckern P (dirichletG1Operator hG ΩD V J)) := by
    have ht : ((1 : unitInterval) : ℝ) = 1 := rfl
    have h := retainedFluctuation_pos_path_unit hG ΩD V D hUnits base (ρ := ρ) hq hq' hC 1
    simpa only [ht, Complex.ofReal_one, one_smul, P, dirichletG1Operator] using h
  have hSym₁ (A : Forms) (_ : A ∈ X) (A' : Forms) (_ : A' ∈ X) :
      B A (T₁ A') = B A' (T₁ A) :=
    (pairForm1_symm _ _ _).trans
      (retainedFluctuationFinePrecision_symm hG ΩD V J hUnits h₁fine A' A)
  -- the fine precision is the corrected precision `P(Δ - D)P`, by definition
  dsimp only [X, P, data, Δ, D, B, T₀, T₁, size] at hC hT₀ hT₁ hSym₁ hPos₀ ⊢
  simp only [retainedFluctuationFinePrecision, dirichletG1Operator] at hT₁ hSym₁ ⊢
  exact retainedFluctuation_corrected_precision_positive hG ΩD V
    (dirichletDeltaPi S hG ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ + dirichletDelta2pi hG ΩD V J)
    hUnits base (ρ := ρ) hq hq' hC hT₀ hT₁ hSym₁ hPos₀

end

end CoreLean.WalkLocal
