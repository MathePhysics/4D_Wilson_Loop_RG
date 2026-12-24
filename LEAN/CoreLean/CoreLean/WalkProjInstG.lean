/-
The block bounds of `G'`, `G'𝒟`, and `𝒟G'` on the fine model (the hypotheses `hGp`, `hGr`, `hDG` of
`lem:projection-difference` in BALABAN_CORE.tex), from the kernel bounds of `Δ'_𝖺(𝐔)^{-1}`, `Δ'_𝖺(𝐔)^{-1}𝒟`, and
`𝒟Δ'_𝖺(𝐔)^{-1}` (`Gp_ker`, `Gp_ker_Dsrc`, `Gp_ker_D`): the operator `G'` of the concrete layer is `a₀²π_𝔤Δ'_𝖺(𝐔)^{-1}`
(`pi_facts_univ`), `‖π_𝔤Z‖ ≤ √N‖Z‖` (`opNorm_proj_le`), and the differences commute with `π_𝔤` for links in `G^c`
(`Dfw_comm_pi`, `Dbw_comm_pi`).

* `BB_univ_of`, `nrmB_Gp_le`, `Dd_comm_pi`, `Dd_smul'`;
* `Gp_BB_of`, `GpD_BB_of`, `DGp_BB_of`.
-/
module

public import CoreLean.WalkProjIIIOut
public import CoreLean.WalkKerDsrc
public import CoreLean.WalkPiFacts
public import CoreLean.WalkUnitsL2SW2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A kernel bound on all points is the block bound from all points to all points.** -/
lemma BB_univ_of {β V₁ V₂ : Type*} [Fintype β] [DecidableEq β] {a : β → ℝ} {d : β → β → ℝ} {T : V₁ → V₂}
    {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} {b δ : ℝ} {p : ℤ}
    (h : ∀ f y, nrm₂ (T f) y ≤ b * a y ^ p * ∑ y', Real.exp (-(δ * d y y')) * nrm₁ f y') :
    BB a d T nrm₁ nrm₂ Finset.univ Finset.univ b p δ :=
  fun f y => ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => h f y⟩

variable {S : SeqDom}

/-- **The block norm of `a₀²π_𝔤v`**: at most `a₀²√N` times that of `v`. -/
lemma nrmB_Gp_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (v : Site (SequenceAverages.N0 S) → Mat)
    (y : Bp S) :
    nrmB S (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ v) y ≤
      (SequenceAverages.a0 S) ^ 2 * Real.sqrt N * nrmB S v y := by
  have hsN := Real.sqrt_nonneg (N : ℝ)
  refine nrmB_le_of (by have := nrmB_nonneg v y; positivity) fun x hx => ?_
  show ‖((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • (piF0 hG Set.univ v) x‖ ≤ _
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpx : (piF0 hG Set.univ v) x = piProj hG (v x) := by simp [piF0, Set.indicator_apply]
  rw [hpx, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((opNorm_proj_le hG _).trans
    (mul_le_mul_of_nonneg_left (norm_le_nrmB v y hx) hsN)) (sq_nonneg _)

/-- **The differences commute with `π_𝔤`** for links in `G^c`. -/
lemma Dd_comm_pi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (b : Bool) (κ : Fin 4) (f : Site (SequenceAverages.N0 S) → Mat) :
    Dd b U κ (piF0 hG Set.univ f) = piF0 hG Set.univ (Dd b U κ f) := by
  funext x
  have hpx : (piF0 hG Set.univ (Dd b U κ f)) x = piProj hG (Dd b U κ f x) := by
    simp [piF0]
  rw [hpx]
  cases b
  · exact SFBounds.Dbw_comm_pi S hG U hU κ f x
  · exact SFBounds.Dfw_comm_pi S hG U hU κ f x

lemma Dd_smul' {n : ℕ} [NeZero n] (b : Bool) (U : Config N n) (κ : Fin 4) (c : ℂ) (w : Site n → Mat) :
    Dd b U κ (c • w) = c • Dd b U κ w :=
  (DdL b U κ).map_smul c w

/-- **The block bound of `G'`** from the kernel bound of `Δ'_𝖺(𝐔)^{-1}`. -/
theorem Gp_BB_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    {K δ : ℝ} (hk : ∀ μ (y : Bp S), nrmB S (Ring.inverse (DeltaC S U) μ) y ≤
      K * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ∑ y' : Bp S, Real.exp (-(δ * S.dF y.1 y'.1)) * nrmB S μ y') :
    BB (aB S) (dB S) (GpS hG U) (nrmB S) (nrmB S) Finset.univ Finset.univ
      ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 2 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  show nrmB S (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ μ) y ≤ _
  rw [hGpS]
  refine (nrmB_Gp_le hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans (le_of_eq ?_))
  unfold aB dB
  rw [show ((S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ (2 : ℤ) = (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) by
    rw [zpow_ofNat, ← pow_mul, mul_comm]]
  ring

/-- **The block bound of `G'𝒟`** from the kernel bound of `Δ'_𝖺(𝐔)^{-1}𝒟`. -/
theorem GpD_BB_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (b : Bool) (κ : Fin 4)
    {K δ : ℝ} (hk : ∀ μ (y : Bp S), nrmB S (Ring.inverse (DeltaC S U) (Dd b U κ μ)) y ≤
      K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * ∑ y' : Bp S, Real.exp (-(δ * S.dF y.1 y'.1)) * nrmB S μ y') :
    BB (aB S) (dB S) (fun g => GpS hG U (DdL b U κ g)) (nrmB S) (nrmB S) Finset.univ Finset.univ
      ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 1 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  show nrmB S (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (Dd b U κ μ)) y ≤ _
  rw [hGpS]
  refine (nrmB_Gp_le hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans (le_of_eq ?_))
  unfold aB dB
  rw [zpow_one]
  ring

/-- **The block bound of `𝒟G'`** from the kernel bound of `𝒟Δ'_𝖺(𝐔)^{-1}`, for links in `G^c`. -/
theorem DGp_BB_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (b : Bool) (κ : Fin 4)
    {K δ : ℝ} (hk : ∀ μ (y : Bp S), nrmB S (Dd b U κ (Ring.inverse (DeltaC S U) μ)) y ≤
      K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * ∑ y' : Bp S, Real.exp (-(δ * S.dF y.1 y'.1)) * nrmB S μ y') :
    BB (aB S) (dB S) (fun g => DdL b U κ (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ
      ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K) 1 δ := by
  refine BB_univ_of fun μ y => ?_
  have hsN := Real.sqrt_nonneg (N : ℝ)
  show nrmB S (Dd b U κ (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ μ)) y ≤ _
  rw [hGpS, Dd_smul', Dd_comm_pi hG U hU]
  refine (nrmB_Gp_le hG _ y).trans ((mul_le_mul_of_nonneg_left (hk μ y) (by positivity)).trans (le_of_eq ?_))
  unfold aB dB
  rw [zpow_one]
  ring

end WalkLocal
end CoreLean

end
