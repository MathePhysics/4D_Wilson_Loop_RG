module

public import CoreLean.WalkScalarDirichletTerms
public import CoreLean.WalkBlockDirichletUniformSeries
public import CoreLean.WalkVectorDirichletWideContraction
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

@[expose] public section

/-! Convergence of the three Dirichlet Neumann series in finite-dimensional operator norms. -/

noncomputable section

namespace CoreLean.WalkLocal

open Filter
open scoped Topology

private theorem seminorm_le_mul_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (p : Seminorm ℂ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℂ X
  let c i := (b.coord i).toContinuousLinearMap
  have hSum (s : Finset (Fin (Module.finrank ℂ X))) (f : Fin (Module.finrank ℂ X) → X) :
      p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (map_add_le_add p _ _).trans (add_le_add_right ih _)
  refine ⟨∑ i, ‖c i‖ * p (b i), Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
  intro x
  calc
    p x = p (∑ i, (b.repr x i) • b i) := congrArg p (b.sum_repr x).symm
    _ ≤ ∑ i, p ((b.repr x i) • b i) := hSum Finset.univ _
    _ ≤ ∑ i, (‖c i‖ * p (b i)) * ‖x‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul_eq_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((c i).le_opNorm x) (apply_nonneg p _)
    _ = (∑ i, ‖c i‖ * p (b i)) * ‖x‖ := Finset.sum_mul .. |>.symm

/-- Convergence of ordinary partial sums measured by a seminorm, together with
absolute summability of the terms in that seminorm. -/
def SummableIn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (p : Seminorm ℂ X) (term : ℕ → X) (limit : X) : Prop :=
  Summable (fun n => p (term n)) ∧
    Tendsto (fun n => p ((∑ m ∈ Finset.range n, term m) - limit)) atTop (𝓝 0)

theorem summableIn_of_hasSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {term : ℕ → X} {limit : X} (h : HasSum term limit)
    (habs : Summable (fun n => ‖term n‖)) (p : Seminorm ℂ X) :
    SummableIn p term limit := by
  obtain ⟨C, _, hC⟩ := seminorm_le_mul_norm p
  refine ⟨Summable.of_nonneg_of_le (fun _ => apply_nonneg p _) (fun n => hC (term n))
    (habs.mul_left C), ?_⟩
  have hNorm : Tendsto (fun n => ‖(∑ m ∈ Finset.range n, term m) - limit‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 h.tendsto_sum_nat
  have hBound : Tendsto (fun n => C * ‖(∑ m ∈ Finset.range n, term m) - limit‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hNorm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => apply_nonneg p _) (fun _ => hC _)

private theorem summable_norm_neumann_terms {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {R : X →L[ℂ] X} (hR : ‖R‖ < 1) (A B : X →L[ℂ] X) :
    Summable (fun n : ℕ => ‖A * R ^ n * B‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (((summable_geometric_of_lt_one (norm_nonneg R) hR).mul_left ‖A‖).mul_right ‖B‖)
  intro n
  have hn : ‖R ^ n‖ ≤ ‖R‖ ^ n := by
    cases n with
    | zero =>
      rw [pow_zero, pow_zero]
      change ‖ContinuousLinearMap.id ℂ X‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ n => exact norm_pow_le' R (Nat.succ_pos n)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
    (norm_nonneg _))

private theorem summableIn_neumann {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] {R : X →L[ℂ] X} (hR : ‖R‖ < 1)
    (A : X →L[ℂ] X) (p : Seminorm ℂ (X →L[ℂ] X)) :
    SummableIn p (fun n => A * R ^ n) (A * ∑' n : ℕ, R ^ n) := by
  refine summableIn_of_hasSum ((summable_geometric_of_norm_lt_one hR).hasSum.mul_left A) ?_ p
  simpa only [mul_one] using summable_norm_neumann_terms hR A 1

private theorem summableIn_neumann_two_sided {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {R : X →L[ℂ] X} (hR : ‖R‖ < 1) (A B : X →L[ℂ] X) {L : X →L[ℂ] X}
    (hL : HasSum (fun n : ℕ => A * R ^ n * B) L) (p : Seminorm ℂ (X →L[ℂ] X)) :
    SummableIn p (fun n => A * R ^ n * B) L :=
  summableIn_of_hasSum hL (summable_norm_neumann_terms hR A B) p

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SFBounds SequenceOperators
  SmallFieldDecay SFBox CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Sites" => Site (SequenceAverages.N0 S) → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "clm" => LinearMap.toContinuousLinearMap

open Classical in
/-- The three concrete Neumann expansions converge absolutely in every seminorm
of their operator spaces. The block series is carried to the sites as in
`block_inverse_dirichlet_series_of_cube_smallness`. -/
theorem dirichlet_walk_series_converge (U : Config N (SequenceAverages.N0 S)) :
    let D := S.ef ⁻¹' ΩD
    let H := hCDir (N := N) S hM hR hD
    let Pₛ : Module.End ℂ Sites := piD D
    let Δₛ := DeltaS S.toDomSeq U (Wf S U)
    let Gₛ := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Aₛ := WalksG.G0 H Gₛ
    let Rₛ := clm (Pₛ * WalksG.Rp Δₛ H Gₛ * Pₛ)
    let E := clm (blockSiteCorner hG S D)
    let Lq := blockDirichletLocalInv hM hR hme heM hD hG U
    let ABlock := clm (WalkIdentities.G0 H Lq) * E
    let RBlock := clm (-∑ q, WalkIdentities.RCterm' (blockSiteOp hG S D U)
      (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (Lq q)) * E
    let Pᵥ : Module.End ℂ Forms := piF1 hG D
    let Δᵥ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    let Hᵥ := fun q => HL (hWDir S hM hR hD q)
    let Gᵥ := vectorCubeGreen hM hR hme heM hD hG U
    let Aᵥ := WalkIdentities.G0 Hᵥ Gᵥ
    let Rᵥ := clm (Pᵥ * WalkIdentities.RG (Asop S hG U) (Asop S hG U - Δᵥ)
      (vectorCubeProjectionPart hM hR hme heM hD hG U) Hᵥ Gᵥ * Pᵥ)
    ‖Rₛ‖ < 1 → cinv Pₛ Δₛ = Aₛ * ((∑' n : ℕ, Rₛ ^ n : Sites →L[ℂ] Sites) : Module.End ℂ Sites) →
    ‖RBlock‖ < 1 → HasSum (fun n : ℕ => ABlock * RBlock ^ n * E) (clm (blockSiteInverse hG S D U)) →
    ‖Rᵥ‖ < 1 → cinv Pᵥ Δᵥ = Aᵥ * ((∑' n : ℕ, Rᵥ ^ n : Forms →L[ℂ] Forms) : Module.End ℂ Forms) →
    (∀ p, SummableIn p (fun n => clm Aₛ * Rₛ ^ n) (clm (cinv Pₛ Δₛ))) ∧
    (∀ p, SummableIn p (fun n => ABlock * RBlock ^ n * E) (clm (blockSiteInverse hG S D U))) ∧
    (∀ p, SummableIn p (fun n => clm Aᵥ * Rᵥ ^ n) (clm (cinv Pᵥ Δᵥ))) := by
  intro D H Pₛ Δₛ Gₛ Aₛ Rₛ E Lq ABlock RBlock Pᵥ Δᵥ Hᵥ Gᵥ Aᵥ Rᵥ
    hₛ hInvₛ hBlock hInvBlock hᵥ hInvᵥ
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hInvₛ]
    change SummableIn p (fun n => clm Aₛ * Rₛ ^ n) (clm Aₛ * ∑' n : ℕ, Rₛ ^ n)
    exact summableIn_neumann (R := Rₛ) hₛ (clm Aₛ) p
  · exact summableIn_neumann_two_sided (X := Sites) hBlock ABlock E hInvBlock p
  · rw [hInvᵥ]
    change SummableIn p (fun n => clm Aᵥ * Rᵥ ^ n) (clm Aᵥ * ∑' n : ℕ, Rᵥ ^ n)
    exact summableIn_neumann (R := Rᵥ) hᵥ (clm Aᵥ) p

end CoreLean.WalkLocal
