module

public import CoreLean.WalkBlockDirichletFar
public import CoreLean.WalkBlockDirichletComm

@[expose] public section

/-! Order-four block kernels for the scalar projection comparison. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The order-four coefficient after removing the fourth power of the
fine spacing. -/
noncomputable def projectionBlockCoefficient (S : SeqDom) (N : ℕ) (c b : ℝ) : ℝ :=
  4 * (Real.sqrt N) ^ 2 * c * (S.L : ℝ) ^ 2 * b ^ 2
/-- The global block kernel has a coefficient uniform in the fine spacing
and the scalar remainder ratio as long as the ratio is at most one half. -/
theorem retained_projection_global_block_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {c : ℝ} (hc : 0 ≤ c)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 64 * dsf0 S)
    (hSum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(7 / 64 * dsf0 S * dB S y z)) ≤ c) :
    let B := 96 * Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S)
    BB (aB S) (dB S) (blockSiteOp hG S (S.ef ⁻¹' ΩD) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ
      (SequenceAverages.a0 S ^ 4 * projectionBlockCoefficient S N c B) 4 (7 / 32 * dsf0 S) := by
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let δ := dsf0 S
  let a := SequenceAverages.a0 S
  let v := max 0 (scalarValueCoeff S N δ)
  let C := (S.toContSeq).c1 (7 / 16) δ
  let k := Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * C
  let B := 96 * Real.sqrt N * v * C
  have hδ := dsf0_pos S
  have hC : 0 ≤ C := by dsimp only [C, Summation.ContSeq.c1]; positivity
  have hr : r ≤ 1 / 2 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hp : 0 < 1 - r := by linarith only [hr]
  have hB : 0 ≤ B := by dsimp only [B, v]; positivity
  have hCoef : (a ^ 2 * Real.sqrt N) * (48 * v * C / (1 - r)) ≤ a ^ 2 * B := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hn : 0 ≤ a ^ 2 * B := by positivity
    have hh := mul_le_mul_of_nonneg_left hr hn
    dsimp only [B] at hh ⊢
    nlinarith only [hh]
  have hF (f : Fine → Mat) (y : Bp S) :=
    block_scalar_green_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
      hsum hframe hK (hsmall.trans_lt (by norm_num)) hcomm f y
  have hLocal (f : Fine → Mat) (y : Bp S) :
      nrmB S (F f) y ≤ (a ^ 2 * B) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
        ∑ z : Bp S, Real.exp (-(7 / 16 * δ * S.dF y.1 z.1)) * nrmB S f z :=
    (hF f y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity))
      (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)))
  have he : (1 / 2 : ℝ) * (7 / 16 * δ) / 2 = 7 / 64 * δ := by ring
  have h := block_site_kernel_bound hG S D U F hW (B := a ^ 2 * B) (ρ := 7 / 16 * δ)
    (by positivity) (by positivity) hc hLocal (by rwa [he]) (by rwa [he])
  have hRate : (1 - 1 / 2 : ℝ) * (7 / 16 * δ) = 7 / 32 * δ := by ring
  rw [hRate, show 2 * Real.sqrt N * (c * (S.L : ℝ) ^ 2 * ((a ^ 2 * B) * (a ^ 2 * B)) * 2) *
    Real.sqrt N = a ^ 4 * projectionBlockCoefficient S N c B by unfold projectionBlockCoefficient; ring] at h
  exact h

/-- The corresponding clipped block estimate uses the local scalar
Green kernel directly. -/
theorem retained_projection_clipped_block_bound
    (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    {α δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (frame : ClippedScalarFrame T D U α δ)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hε : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ 7 / 32 * δ)
    (hSum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(7 / 32 * δ * dB T y z)) ≤ c) :
    let B := Real.sqrt N * max 0 (scalarValueCoeff T N δ)
    BB (aB T) (dB T) (blockSiteOp hG T D U)
      (nrmD T) (nrmD T) Finset.univ Finset.univ
      (SequenceAverages.a0 T ^ 4 * projectionBlockCoefficient T N c B) 4 (7 / 16 * δ) := by
  dsimp only
  let a := SequenceAverages.a0 T
  let B := Real.sqrt N * max 0 (scalarValueCoeff T N δ)
  let F := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hLocal (f : Site (SequenceAverages.N0 T) → Mat) (y : Bp T) :
      nrmB T (F f) y ≤ (a ^ 2 * B) * (T.L : ℝ) ^ (2 * T.toDomSeq.sc y.1) *
        ∑ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) * nrmB T f z := by
    simpa only [B, a, ← mul_assoc] using
      clipped_block_scalar_green_kernel hG T U D frame hcomm hK f y
  have he : (1 / 2 : ℝ) * (7 / 8 * δ) / 2 = 7 / 32 * δ := by ring
  have h := block_site_kernel_bound hG T D U F hW (B := a ^ 2 * B) (ρ := 7 / 8 * δ)
    (by positivity) (by positivity) hc hLocal (by rwa [he]) (by rwa [he])
  have hRate : (1 - 1 / 2 : ℝ) * (7 / 8 * δ) = 7 / 16 * δ := by ring
  rw [hRate, show 2 * Real.sqrt N * (c * (T.L : ℝ) ^ 2 * ((a ^ 2 * B) * (a ^ 2 * B)) * 2) *
    Real.sqrt N = a ^ 4 * projectionBlockCoefficient T N c B by
      unfold projectionBlockCoefficient
      ring] at h
  exact h

end WalkLocal
end CoreLean
