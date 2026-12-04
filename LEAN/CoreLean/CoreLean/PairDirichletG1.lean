import CoreLean.PairDirichletLevelData
import CoreLean.PairDirichletGaugeProjection

/-! Inverting the supported vector operator with both corrections. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds
  SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete SequenceSymmetry CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "Fine" => Site (SequenceAverages.N0 S)
set_option hygiene false in
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
set_option hygiene false in
local notation "a₀" => SequenceAverages.a0 S
set_option hygiene false in
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option hygiene false in
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option hygiene false in
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
set_option hygiene false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
set_option quotPrecheck false in
set_option hygiene false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- The second correction paired with the supported gauge projections. -/
def dirichletDelta2pi {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let d := data[V,J,ΩD]
  dirichletPcalT hG d ∘ₗ dirichletDelta2 hG ΩD V J ∘ₗ dirichletPcal hG d

/-- The supported operator for the fluctuation Green function. -/
def dirichletG1Operator {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  let d := data[V,J,ΩD]
  DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S) -
    (dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J)

/-- The Dirichlet Green inverse of the vector operator with both corrections. -/
def dirichletG1 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  cinv (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)

set_option maxRecDepth 4096 in
/-- A contraction in the physical field norm gives the supported inverse,
its Neumann series, and the two weighted Green estimates. -/
theorem retained_dirichlet_perturbed_vector_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V) (D : Module.End ℂ Forms)
    (base : Bp S) {ρ B q : ℝ} (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hSmall : q ≤ 1 / 2) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let T := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let G₀ := Green[hG,V,ΩD]
    let size := dirichletWeightedFieldNorm V ρ base
    let F := cinv P (T - D)
    (∀ A : Forms, P A = A → size (G₀ (D A)) ≤ q * size A) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) → size (G₀ A) ≤ B * M) →
    IsUnit (ckern P (T - D)) ∧
    (∀ A : Forms, HasSum (fun n : ℕ => ((G₀ * D)^n) (G₀ A)) (F A)) ∧
    ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size (F A) ≤ 2 * B * M ∧ size (F A - G₀ A) ≤ (2 * q * B) * M := by
  intro P T G₀ size F hD hGreen
  have hP := piF1_idem hG (S.ef ⁻¹' ΩD)
  obtain ⟨hInv, hDiff⟩ := compressed_inverse_of_size_contraction P T D hP hUnit.2.2 size
    (dirichletWeightedFieldNorm_nonneg V ρ base)
    (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V ρ base)
    (dirichletWeightedFieldNorm_add_le V ρ base) hq hSmall hD
  have hSeries (A : Forms) : HasSum (fun n : ℕ => ((G₀ * D)^n) (G₀ A)) (F A) := by
    refine compressed_inverse_hasSum_of_size_contraction P T D hP hUnit.2.2 hInv size (C := a₀⁻¹)
      (inv_nonneg.mpr (a0_pos S).le) hq (lt_of_le_of_lt hSmall (by norm_num)) ?_ hD A
    intro Y
    simpa only [div_eq_mul_inv, mul_comm] using
      norm_le_dirichletWeightedFieldNorm_div_spacing V ρ hρ base Y
  refine ⟨hInv, hSeries, fun A M hM hA => ?_⟩
  obtain ⟨hBound, hChange⟩ := hDiff A
  have hSource := hGreen A M hM hA
  exact ⟨(hBound.trans (mul_le_mul_of_nonneg_left hSource (by norm_num))).trans_eq (by ring),
    (hChange.trans (mul_le_mul_of_nonneg_left hSource (by positivity))).trans_eq (by ring)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- The norm of the projected quadratic correction uses both physical source orders.
/-- The combined first-order and projected second-order correction
is a contraction on supported fields under the weighted bounds. -/
theorem retained_dirichlet_G1_correction_contraction {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (J : Forms) (hV : ∀ i x, V i x ∈ G.complexified)
    (base : Bp S) {ρ Cπ C₂ CP CT : ℝ}
    (hC₂ : 0 ≤ C₂) (hCP : 0 ≤ CP) :
    let d := data[V,J,ΩD]
    let size := dirichletWeightedFieldNorm V ρ base
    let q := Cπ + CT * (Real.sqrt N * C₂ * CP)
    (∀ A : Forms, piF1 hG d.ΩD A = A →
      size (Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)) ≤ Cπ * size A) →
    (∀ A : Forms, piF1 hG d.ΩD A = A → ∀ i x,
      fineAveragingWeight S ρ 1 base x * ‖dirichletPcal hG d A i x‖ ≤ CP * size A) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ C₂ * M) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M → (∀ i x, A i x ∈ G.lieC) →
      (∀ (p : Bp S) i x, x ∈ block[p] → weight[ρ,p,base] * ‖A i x‖ ≤ spacing[p]^(-3 : ℤ) * M) →
      size (Green[hG,V,ΩD] (dirichletPcalT hG d A)) ≤ CT * M) →
    ∀ A : Forms, piF1 hG d.ΩD A = A →
      size (Green[hG,V,ΩD] ((dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J) A)) ≤
        q * size A := by
  intro d size q hFirst hP hSecond hPT
  let P := piF1 hG d.ΩD
  let Pfull : Module.End ℂ Forms := piF1 hG Set.univ
  let G₀ := Green[hG,V,ΩD]
  let D₁ := dirichletDeltaPi S hG d
  let D₂ := dirichletDelta2pi hG ΩD V J
  have hNorm := dirichletWeightedFieldNorm_nonneg V ρ base
  have hProjected (A : Forms) (hPA : P A = A) :
      size (G₀ (D₂ A)) ≤ (CT * (Real.sqrt N * C₂ * CP)) * size A := by
    let F := dirichletDelta2 hG ΩD V J (dirichletPcal hG d A)
    let M := Real.sqrt N * (C₂ * (CP * size A))
    change size (G₀ (dirichletPcalT hG d F)) ≤ _
    rw [← dirichlet_G_PcalT_compress_source hG d hUnit.1 hUnit.2.1 hUnit.2.2 hV F]
    have hF (p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[p]) :
        weight[ρ,p,base] * ‖Pfull F i x‖ ≤ spacing[p]^(-3 : ℤ) * M := by
      have hRaw := hSecond (dirichletPcal hG d A) (CP * size A)
        (mul_nonneg hCP (hNorm A)) (hP A hPA) i x
      change fineAveragingWeight S ρ 3 base x * ‖F i x‖ ≤ C₂ * (CP * size A) at hRaw
      rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_ofNat] at hRaw
      have hComp : ‖Pfull F i x‖ ≤ Real.sqrt N * ‖F i x‖ := by
        change ‖piF1 hG Set.univ F i x‖ ≤ _
        rw [piF1_univ_apply S hG]
        exact opNorm_proj_le hG _
      have hs : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
      rw [zpow_neg]
      apply (le_inv_mul_iff₀ (pow_pos hs 3)).mpr
      calc
        _ ≤ spacing[p]^3 * (weight[ρ,p,base] * (Real.sqrt N * ‖F i x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hComp (Real.exp_pos _).le)
            (pow_nonneg hs.le 3)
        _ = Real.sqrt N * (weight[ρ,p,base] * spacing[p]^3 * ‖F i x‖) := by ring
        _ ≤ M := mul_le_mul_of_nonneg_left hRaw (Real.sqrt_nonneg _)
    exact (hPT (Pfull F) M (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hC₂ (mul_nonneg hCP (hNorm A))))
      (QLieC.piF1_mem hG Set.univ F) hF).trans_eq (by dsimp only [M]; ring)
  have hSum (A : Forms) (hPA : P A = A) : size (G₀ ((D₁ + D₂) A)) ≤ q * size A := by
    rw [LinearMap.add_apply, map_add]
    calc
      _ ≤ size (G₀ (D₁ A)) + size (G₀ (D₂ A)) :=
        dirichletWeightedFieldNorm_add_le V ρ base _ _
      _ ≤ Cπ * size A + (CT * (Real.sqrt N * C₂ * CP)) * size A :=
        add_le_add (hFirst A hPA) (hProjected A hPA)
      _ = _ := by dsimp only [q]; ring
  exact hSum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- The norm of the projected quadratic correction uses both orders of the physical weights.
/-- Join the projected quadratic and first-order estimates and invert
the resulting supported operator in the weighted field norm. -/
theorem retained_dirichlet_G1_of_weighted_corrections {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (J : Forms) (hV : ∀ i x, V i x ∈ G.complexified)
    (base : Bp S) {ρ B Cπ C₂ CP CT : ℝ}
    (hρ : 0 ≤ ρ) (hCπ : 0 ≤ Cπ) (hC₂ : 0 ≤ C₂) (hCP : 0 ≤ CP) (hCT : 0 ≤ CT) :
    let d := data[V,J,ΩD]
    let size := dirichletWeightedFieldNorm V ρ base
    let q := Cπ + CT * (Real.sqrt N * C₂ * CP)
    q ≤ 1 / 2 →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size (Green[hG,V,ΩD] A) ≤ B * M) →
    (∀ A : Forms, piF1 hG d.ΩD A = A →
      size (Green[hG,V,ΩD] (dirichletDeltaPi S hG d A)) ≤ Cπ * size A) →
    (∀ A : Forms, piF1 hG d.ΩD A = A → ∀ i x,
      fineAveragingWeight S ρ 1 base x * ‖dirichletPcal hG d A i x‖ ≤ CP * size A) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ C₂ * M) →
    (∀ (A : Forms) (M : ℝ), 0 ≤ M → (∀ i x, A i x ∈ G.lieC) →
      (∀ (p : Bp S) i x, x ∈ block[p] → weight[ρ,p,base] * ‖A i x‖ ≤ spacing[p]^(-3 : ℤ) * M) →
      size (Green[hG,V,ΩD] (dirichletPcalT hG d A)) ≤ CT * M) →
    IsUnit (ckern (piF1 hG d.ΩD) (dirichletG1Operator hG ΩD V J)) ∧
    (∀ A : Forms, HasSum
      (fun n : ℕ => ((Green[hG,V,ΩD] * (dirichletDeltaPi S hG d +
        dirichletDelta2pi hG ΩD V J))^n) (Green[hG,V,ΩD] A))
      (dirichletG1 hG ΩD V J A)) ∧
    ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size (dirichletG1 hG ΩD V J A) ≤ 2 * B * M ∧
      size (dirichletG1 hG ΩD V J A - Green[hG,V,ΩD] A) ≤ (2 * q * B) * M := by
  intro d size q hSmall hGreen hFirst hP hSecond hPT
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  exact retained_dirichlet_perturbed_vector_weighted hG hUnit
    (dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J) base hρ hq hSmall
    (retained_dirichlet_G1_correction_contraction hG hUnit J hV base hC₂ hCP hFirst hP hSecond hPT)
    hGreen


private def dirichletGaugeValueCoefficient (S : SeqDom) (ρ B C : ℝ) : ℝ :=
  1 + B * (1 + B) * (4 * C * (S.L : ℝ)^2 *
    Real.exp ((2 * (Real.log S.L / RM) + ρ) * (S.L + 4)))

private def dirichletGaugeGreenCoefficient (S : SeqDom) (ρ B C Bβ B'₀ c α : ℝ) : ℝ :=
  let Zβ := 2 ^ 15 * (S.L : ℝ)^2
  let Bcut := (1 + C * Zβ) * (S.L : ℝ)^2 + C^2 * (S.L : ℝ)^3
  let H := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + Zβ)) * c
  let Kψ := (1 + 12 * (S.L : ℝ) * α) * (Real.exp (ρ * (8 * S.L + 2)) * Bcut * B^2 + H)
  let Cg := (S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + Zβ)) (2 * B'₀) * c
  B + Cg * Kψ

/-- Coefficient of the combined first-order and projected quadratic
correction in the supported weighted field norm. -/
def dirichletG1ContractionCoefficient (S : SeqDom) (N : ℕ)
    (ρ α C B₀ Bβ B'₀ c K γ γ₂ : ℝ) : ℝ :=
  let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
  let Cπ := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
  let CP := dirichletGaugeValueCoefficient S ρ B C
  let CT := dirichletGaugeGreenCoefficient S ρ B C Bβ B'₀ c α
  Cπ + CT * (Real.sqrt N * (48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ₂) * CP)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
-- Assemble the checked first-order, quadratic and gauge projection estimates at a common background.
/-- The supported fluctuation Green inverse has weighted bounds under
the combined contraction threshold. The quadratic coefficient is
uniform over the wide sequences with the prescribed lattice ratio. -/
theorem retained_dirichlet_G1_of_small_current (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ (S : SeqDom), S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ ρ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X ρ x ∈ G.lieC) →
      ∀ α : ℝ, 0 ≤ α → 32 * (S.L : ℝ) * α ≤ 1 →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α →
        (S.L : ℝ) ^ S.mM * α₀ + α ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      ∀ {r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ γ₂ : ℝ},
        PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β →
        RetainedPropagatorInvertible hG ΩD V →
        0 ≤ r → 0 ≤ ρ → ρ ≤ (r / 2) / 8 →
        4 * Real.log S.L ≤ ((r / 2) / 8) * RM →
        (∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c) →
        8 * (S.L : ℝ)^2 ≤ RM → (∀ p : Bp S, VectorBlockTransports S V p C) →
        1 ≤ C → 0 ≤ B₀ → 0 ≤ Bβ → 0 ≤ B'₀ →
        0 ≤ ε → ε ≤ β₀ → ε ≤ 1 →
      ∀ (J : Form1 N (SequenceAverages.N0 S)), 0 ≤ γ → 0 ≤ γ₂ →
        (∀ i x, V i x ∈ G.complexified) → (∀ i x, J i x ∈ G.lieC) →
        (∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ) →
        (∀ b : LBond S, b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ γ₂) →
      let q := dirichletG1ContractionCoefficient S N ρ α C B₀ Bβ B'₀ c K γ γ₂
      let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
      q ≤ 1 / 2 →
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)) ∧
        (∀ A : Form1 N (SequenceAverages.N0 S), HasSum
          (fun n : ℕ => ((Green[hG,V,ΩD] * (dirichletDeltaPi S hG data[V,J,ΩD] +
            dirichletDelta2pi hG ΩD V J))^n) (Green[hG,V,ΩD] A))
          (dirichletG1 hG ΩD V J A)) ∧
        ∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J A) ≤ 2 * B * M ∧
          dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J A - Green[hG,V,ΩD] A) ≤
            (2 * q * B) * M := by
  obtain ⟨a, K, ha, hK, hQuadratic⟩ :=
    dirichletDelta2_weighted_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, K, ha, hK, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg₀ X hXc α hα hαs hReg hSmall V
    r ρ β₀ ε B₀ Bβ B'₀ B'β c C γ γ₂ hPBounds hUnit hr hρ hρr hScale hSum hRM hTrans
    hC hB₀ hBβ hB'₀ hε hε₀ hε₁ J hγ hγ₂ hV hJ hJw hJ₂ q B hSmallSum
  let d := data[V,J,ΩD]
  let Cπ := dirichletFirstOrderCoefficient S ρ α C B₀ Bβ B'₀ c * γ
  let C₂ := 48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ₂
  let CP := dirichletGaugeValueCoefficient S ρ B C
  let CT := dirichletGaugeGreenCoefficient S ρ B C Bβ B'₀ c α
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hSum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hCπ : 0 ≤ Cπ := mul_nonneg
    (dirichletFirstOrderCoefficient_nonneg S hα (zero_le_one.trans hC) hB₀ hBβ hB'₀ hc) hγ
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCP : 0 ≤ CP := by dsimp only [CP, dirichletGaugeValueCoefficient]; positivity
  have hCT : 0 ≤ CT := by
    dsimp only [CT, dirichletGaugeGreenCoefficient]
    have hMax : 0 ≤ max (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀) :=
      (mul_nonneg (by norm_num) hB'₀).trans (le_max_right _ _)
    positivity
  have hBoth (base : Bp S) := retained_dirichlet_G1_of_weighted_corrections hG hUnit J hV base (ρ := ρ) (B := B)
    hρ hCπ hC₂ hCP hCT hSmallSum
  have hReady (base : Bp S) :
      IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)) ∧
      (∀ A : Form1 N (SequenceAverages.N0 S), HasSum
        (fun n : ℕ => ((Green[hG,V,ΩD] * (dirichletDeltaPi S hG data[V,J,ΩD] +
          dirichletDelta2pi hG ΩD V J))^n) (Green[hG,V,ΩD] A))
        (dirichletG1 hG ΩD V J A)) ∧
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
        (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
        dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J A) ≤ 2 * B * M ∧
        dirichletWeightedFieldNorm V ρ base
          (dirichletG1 hG ΩD V J A - Green[hG,V,ΩD] A) ≤ (2 * q * B) * M := by
    refine hBoth base ?_ ?_ ?_ ?_ ?_
    · intro A M hM hA
      apply dirichletWeightedFieldNorm_of_pointwise
      intro p i x hx
      have hρ' : ρ ≤ r / 8 := hρr.trans (by linarith)
      have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
        (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
      have hSum' : (∑ z : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S p z))) ≤ c := by
        refine (Finset.sum_le_sum fun z _ => ?_).trans (hSum p)
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S p z)))
      have hSrc (z : Bp S) (i : Fin 4) (y : Fine) (hy : y ∈ block[z]) :
          weight[ρ,z,base] * ‖A i y‖ ≤ spacing[z]^(-3 : ℝ) * M := by
        have h := hA i y
        rw [fineAveragingWeight_eq_of_mem_block hy, Real.rpow_ofNat] at h
        have hs : 0 < spacing[z] := mul_pos (a0_pos S) (aB_pos S z)
        rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_ofNat]
        apply (le_inv_mul_iff₀ (pow_pos hs 3)).mpr
        exact (le_of_eq (by ring)).trans h
      have hAt := retained_vector_plain_weighted_pointwise hG hPBounds.vector hρ hρ' hScale'
        (by norm_num : |(-3 : ℝ)| ≤ 4) hB₀ p base x hx hSum' A hM hSrc i
      rw [show (-3 : ℝ) + 2 = -1 by norm_num] at hAt
      exact ⟨hAt.1.trans_eq (by dsimp only [B]; ring), fun b κ =>
        (hAt.2 b κ).trans_eq (by rw [show (-3 : ℝ) + 1 = -2 by norm_num]; dsimp only [B]; ring)⟩
    · exact retained_dirichlet_first_order_contraction hG hPBounds hUnit hr hρ hρr hScale hSum hRM
        hTrans hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg rfl J hγ hV hJ _ hJw
    · intro A hPA i x
      let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      have hx : x ∈ block[y] := mem_blk_bc S x
      have hLie (j : Fin 4) (z : Fine) : A j z ∈ G.lieC := by
        rw [← hPA]
        exact QLieC.piF1_mem hG _ _ j z
      rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
      exact retained_dirichlet_Pcal_weighted_value hG hPBounds hr hρ hρr hScale hSum hTrans hC
        hB₀ hV _ A J (dirichletWeightedFieldNorm_nonneg V ρ _ A) hLie le_rfl y i x hx
    · exact hQuadratic S hSL hR hn hWide U α₀ hα₀ hU hReg₀ X hXc α hα hReg hSmall J hγ₂ hρ hJ₂ _
    · intro A M hM hLie hA
      exact retained_dirichlet_G_PcalT_weighted hG hPBounds hr hρ hρr hScale hSum hRM hTrans
        hC hB₀ hBβ hB'₀ hε hε₀ hε₁ hWide hU X hα hαs hReg rfl _ A J hM hLie hA
  let centre : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  exact ⟨(hReady centre).1, (hReady centre).2.1, fun base => (hReady base).2.2⟩

set_option maxRecDepth 4096 in
/-- The supported fluctuation Green inverse is symmetric in the physical
bilinear pairing. -/
theorem dirichletG1_symm {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V) (J A B : Forms)
    (hG1 : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    pairForm1 (aC S) (dirichletG1 hG ΩD V J A) B =
      pairForm1 (aC S) A (dirichletG1 hG ΩD V J B) := by
  let d := data[V,J,ΩD]
  let D₂ := dirichletDelta2 hG ΩD V J
  let P := dirichletPcal hG d
  have hQuad (X Y : Forms) :
      pairForm1 (aC S) (dirichletDelta2pi hG ΩD V J X) Y =
        pairForm1 (aC S) X (dirichletDelta2pi hG ΩD V J Y) := by
    have hPT := dirichletPcalT_transpose hG d hUnit.1 hUnit.2.1
    change pairForm1 (aC S) (dirichletPcalT hG d (D₂ (P X))) Y =
      pairForm1 (aC S) X (dirichletPcalT hG d (D₂ (P Y)))
    calc
      _ = pairForm1 (aC S) (D₂ (P X)) (P Y) := hPT _ _
      _ = pairForm1 (aC S) (P X) (D₂ (P Y)) := symOp_symm (pairForm1_symm _) _ _
      _ = pairForm1 (aC S) (D₂ (P Y)) (P X) := pairForm1_symm _ _ _
      _ = pairForm1 (aC S) (dirichletPcalT hG d (D₂ (P Y))) X := (hPT _ _).symm
      _ = _ := pairForm1_symm _ _ _
  refine cinv_symm _ (piF1_idem hG d.ΩD) (CriticalSequence.piF1_symm hG d.ΩD _)
    (fun X Y hX hY => ?_) hG1 A B
  simp only [dirichletG1Operator, LinearMap.sub_apply, LinearMap.add_apply, map_sub,
    map_add, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add]
  rw [DAD_symm S hG d hUnit.1 hUnit.2.1 X Y hX hY, hQuad X Y, dirichletDeltaPi,
    deltaPiFor_symm]

end

end CoreLean.WalkLocal
