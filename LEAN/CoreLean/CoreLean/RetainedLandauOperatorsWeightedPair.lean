import CoreLean.RetainedLandauOperatorsInverse
import CoreLean.PairDirichletG1Layer

/-! The common weighted fine and layer data for the two Landau corrections. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  CompressedInverse BlockFormDirichlet SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
set_option quotPrecheck false in
local notation "Layer[" hG "," ΩD "," V "," F "]" =>
  kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD))

/-- The weighted data used by the physical Landau and fluctuation estimates.
The reference physical propagator supplies the uncorrected projection bounds. -/
structure RetainedLandauWeightedPairData {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (ρ θ B C BH CQ : ℝ) : Prop where
  units : RetainedPropagatorInvertible hG ΩD V
  firstUnit : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
    (DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
      dirichletDeltaPi S hG data[V,J,ΩD]))
  fullUnit : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))
  firstLayer : let Y := Layer[hG,ΩD,V,dirichletGpi S hG data[V,J,ΩD]]
    IsUnit Y ∧ ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse Y (single p Z)).ofLp b‖ ≤
        C * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖
  fullLayer : let Y := Layer[hG,ΩD,V,dirichletG1 hG ΩD V J]
    IsUnit Y ∧ ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse Y (single p Z)).ofLp b‖ ≤
        C * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖
  fineWeighted : ∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
    (∀ i x, fineAveragingWeight S σ 3 base x * ‖A i x‖ ≤ M) →
      dirichletWeightedFieldNorm V σ base (dirichletGpi S hG data[V,J,ΩD] A) ≤ B * M ∧
      dirichletWeightedFieldNorm V σ base (dirichletG1 hG ΩD V J A) ≤ B * M
  relative : ∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms),
    dirichletWeightedFieldNorm V σ base (dirichletG1 hG ΩD V J A) ≤
      2 * dirichletWeightedFieldNorm V σ base (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A)
  layerWeighted : ∀ σ : ℝ, 0 ≤ σ → σ ≤ θ / 2 → ∀ (base : Bp S) (ν : LBond S → Mat) (M : ℝ),
    0 ≤ M → (∀ p, layerAveragingWeight S σ 1 base p * ‖ν p‖ ≤ M) →
      dirichletWeightedFieldNorm V σ base (dirichletHpi hG ΩD V J ν) ≤ BH * M ∧
      dirichletWeightedFieldNorm V σ base (dirichletH1 hG ΩD V J ν) ≤ BH * M
  quadraticInput : ∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms),
    piF1 hG (S.ef ⁻¹' ΩD) A = A → ∀ i x,
      fineAveragingWeight S σ 3 base x *
        ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG data[V,J,ΩD] A) i x‖ ≤
        CQ * dirichletWeightedFieldNorm V σ base A
  firstRelative : ∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms),
    dirichletWeightedFieldNorm V σ base (dirichletGpi S hG data[V,J,ΩD] A) ≤
      2 * dirichletWeightedFieldNorm V σ base (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A)
  series : let d := data[V,J,ΩD]
    let G₀ := GsD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
    ∀ A : Forms, HasSum (fun n : ℕ => (G₀ * (Cπ * G₀)^n) A) (dirichletGpi S hG d A) ∧
      HasSum (fun n : ℕ => (G₀ * (C₁ * G₀)^n) A) (dirichletG1 hG ΩD V J A)

set_option maxRecDepth 4096 in
-- Combine the two already checked pointwise orders into one weighted fine norm.
/-- The common field norm bound for the uncorrected wide Green operator. -/
theorem retained_landau_reference_green_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c : ℝ}
    (hP : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hB₀ : 0 ≤ B₀)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (base : Bp S) (A : Forms) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) :
    dirichletWeightedFieldNorm V ρ base (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * M := by
  let G₀ := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
  have hs (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hAw (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
      wt[ρ,p,base] * ‖A i x‖ ≤ spacing[p] ^ (-3 : ℝ) * M := by
    have hh := hA i x
    rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_ofNat] at hh
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hs p).le, Real.rpow_natCast]
    apply (le_inv_mul_iff₀ (pow_pos (hs p) 3)).2
    convert hh using 1 <;> ring
  have hOut (y : Bp S) (x : Fine) (hx : x ∈ block[y]) (i : Fin 4) :=
    retained_vector_plain_weighted_pointwise hG hP.vector hρ hρr hScale (by norm_num : |(-3 : ℝ)| ≤ 4)
      hB₀ y base x hx (hSum y) A hM hAw i
  apply (dirichletWeightedFieldNorm_le_iff V ρ base (G₀ A)).2
  constructor
  · intro y i x hx
    have hh := (hOut y x hx i).1
    change wt[ρ,y,base] * ‖G₀ A i x‖ ≤ B * spacing[y] ^ ((-3 : ℝ) + 2) * M at hh
    rw [show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one] at hh
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hh (hs y).le).trans_eq ?_)
    · ring
    · change spacing[y] * (B * spacing[y]⁻¹ * M) = B * M
      rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (hs y).ne', mul_one]
  · intro y b i κ x hx
    have hh := (hOut y x hx i).2 b κ
    change wt[ρ,y,base] * ‖vectorSignedDiff b (aC S) V κ (G₀ A) i x‖ ≤
      B * spacing[y] ^ ((-3 : ℝ) + 1) * M at hh
    rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hs y).le, Real.rpow_natCast] at hh
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hh (pow_nonneg (hs y).le 2)).trans_eq ?_)
    · ring
    · change spacing[y]^2 * (B * (spacing[y]^2)⁻¹ * M) = B * M
      rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (pow_pos (hs y) 2).ne', mul_one]

/-- A truncated regular move has the path transport bound needed for the current estimates. -/
theorem retained_landau_vector_transports_at_regular_move {G : GaugeGroup N}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 3 * (S.L : ℝ) ≤ RM) (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) (X : Forms) {α : ℝ} (hα : 0 ≤ α)
    (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α) :
    ∀ y : Bp S, VectorBlockTransports S (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) y 2 := by
  let Y := truncD S (S.ef ⁻¹' ΩD) X
  have hY := regCovField_truncD G hU hα hWide hReg
  have hA : RegA S.toDomSeq Y α := by
    intro j _ i x hx hx'
    apply (le_div_iff₀ (pow_pos (by exact_mod_cast S.Lpos : (0 : ℝ) < S.L) _)).2
    rw [mul_comm]
    exact hY.value j i x trivial (S.mem_toDomSeq_Ω.1 hx) (S.mem_toDomSeq_Ω.1 hx')
  have hMove : expMul 1 Y U = AverageHolo.moveC U Y := by
    funext i x
    simp [expMul, AverageHolo.moveC]
  intro y
  rw [← hMove]
  exact vectorBlockTransports_expMul hRM Y U hU.gauge hαs hA y

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4100000 in
-- Reuse the layer perturbation for both corrected operators and the same decay rates.
/-- Assemble the physical weighted pair data once the two corrections have
the uniform contraction needed by the reference layer inverse. -/
theorem retained_landau_weighted_pair_of_contractions {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    {ρ θ K B C CQ η qπ q₁ : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hθρ : θ / 2 ≤ ρ)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hqπ : 0 ≤ qπ) (hqπ' : qπ ≤ 1 / 2) (hDiffπ : 2 * qπ * B ≤ η)
    (hq₁ : 0 ≤ q₁) (hq₁' : q₁ ≤ 1 / 2) (hDiff₁ : 2 * q₁ * B ≤ η)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hSum : S.toContSeq.r1 1 (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRow : ∀ (A : Forms) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let d := data[V,J,ΩD]
    let P := piF1 hG d.ΩD
    let G₀ := GsD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S σ 3 base x * ‖A i x‖ ≤ M) →
        dirichletWeightedFieldNorm V σ base (G₀ A) ≤ B * M) →
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms), P A = A →
      dirichletWeightedFieldNorm V σ base (G₀ (Cπ A)) ≤ qπ * dirichletWeightedFieldNorm V σ base A ∧
      dirichletWeightedFieldNorm V σ base (G₀ (C₁ A)) ≤ q₁ * dirichletWeightedFieldNorm V σ base A) →
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ ρ → ∀ (base : Bp S) (A : Forms), P A = A → ∀ i x,
      fineAveragingWeight S σ 3 base x * ‖dirichletDelta2 hG ΩD V J (dirichletPcal hG d A) i x‖ ≤
        CQ * dirichletWeightedFieldNorm V σ base A) →
    (∀ F : Module.End ℂ Forms,
      (∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
        (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          dirichletWeightedFieldNorm V ρ base (F A - G₀ A) ≤ η * M) →
      let Y := Layer[hG,ΩD,V,F]
      IsUnit Y ∧ ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
        ‖(Ring.inverse Y (single p Z)).ofLp b‖ ≤
          C * Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    RetainedLandauWeightedPairData hG ΩD V J ρ θ (2 * B) C
      (2 * B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N)) CQ := by
  intro d P G₀ Cπ C₁ hG₀ hContract hQuad hLayer c₁
  let Fπ := dirichletGpi S hG d
  let F₁ := dirichletG1 hG ΩD V J
  let base₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hπ (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) :=
    retained_landau_inverse_and_series hG hUnits Cπ p hσ hqπ hqπ'
      (fun A hA => (hContract σ hσ hσρ p A hA).1) (hG₀ σ hσ hσρ p)
  have h₁ (σ : ℝ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ) (p : Bp S) :=
    retained_landau_inverse_and_series hG hUnits C₁ p hσ hq₁ hq₁'
      (fun A hA => (hContract σ hσ hσρ p A hA).2) (hG₀ σ hσ hσρ p)
  have hRefπ := hLayer Fπ fun p A M hM hA =>
    (((hπ ρ hρ le_rfl p).2.2 A M hM hA).2).trans (mul_le_mul_of_nonneg_right hDiffπ hM)
  have hRef₁ := hLayer F₁ fun p A M hM hA =>
    (((h₁ ρ hρ le_rfl p).2.2 A M hM hA).2).trans (mul_le_mul_of_nonneg_right hDiff₁ hM)
  refine ⟨hUnits, (hπ ρ hρ le_rfl base₀).1, (h₁ ρ hρ le_rfl base₀).1, hRefπ, hRef₁,
    ?_, ?_, ?_, hQuad, ?_, ?_⟩
  · intro σ hσ hσρ p A M hM hA
    exact ⟨((hπ σ hσ hσρ p).2.2 A M hM hA).1, ((h₁ σ hσ hσρ p).2.2 A M hM hA).1⟩
  · intro σ hσ hσρ p A
    let n := dirichletWeightedFieldNorm V σ p
    let T := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    exact (compressed_inverse_of_size_contraction P T C₁ (piF1_idem hG d.ΩD) hUnits.2.2 n
      (dirichletWeightedFieldNorm_nonneg V σ p)
      (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V σ p)
      (dirichletWeightedFieldNorm_add_le V σ p) hq₁ hq₁'
      (fun A hA => (hContract σ hσ hσρ p A hA).2)).2 A |>.1
  · intro σ hσ hσθ p ν M hM hν
    have hσρ := hσθ.trans hθρ
    have hFirst := retained_layer_response_weighted hG V Fπ p hσ hθ hσθ hC hM hK hRM hSum hRow ν hν
      hRefπ.1 hRefπ.2 (fun A M hM hA => ((hπ σ hσ hσρ p).2.2 A M hM hA).1)
    have hFull := retained_layer_response_weighted hG V F₁ p hσ hθ hσθ hC hM hK hRM hSum hRow ν hν
      hRef₁.1 hRef₁.2 (fun A M hM hA => ((h₁ σ hσ hσρ p).2.2 A M hM hA).1)
    have hLoss : averagingWeightLoss S σ ≤ averagingWeightLoss S ρ := by
      unfold averagingWeightLoss
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hσρ (by positivity))) (by positivity)
    have hC₁ : 0 ≤ c₁ := by dsimp only [c₁, Summation.ContSeq.c1]; positivity
    have hCoeff := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoss (by positivity : 0 ≤ 24 * (N : ℝ) * K))
          (by positivity : 0 ≤ 2 * B)) (by positivity : 0 ≤ C * c₁ * Real.sqrt N)) hM
    exact ⟨hFirst.trans hCoeff, hFull.trans hCoeff⟩
  · intro σ hσ hσρ p A
    let n := dirichletWeightedFieldNorm V σ p
    let T := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    exact (compressed_inverse_of_size_contraction P T Cπ (piF1_idem hG d.ΩD) hUnits.2.2 n
      (dirichletWeightedFieldNorm_nonneg V σ p)
      (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V σ p)
      (dirichletWeightedFieldNorm_add_le V σ p) hqπ hqπ'
      (fun A hA => (hContract σ hσ hσρ p A hA).1)).2 A |>.1
  · intro d' G₀ Cπ' C₁' A
    exact ⟨(hπ ρ hρ le_rfl base₀).2.1 A, (h₁ ρ hρ le_rfl base₀).2.1 A⟩

end

end CoreLean.WalkLocal
