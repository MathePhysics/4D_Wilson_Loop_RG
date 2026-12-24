module

public import CoreLean.RetainedVectorSchauder
public import CoreLean.RetainedGlobalBounds

@[expose] public section

/-! The projection term of the vector Schauder remainder at quarter decay rate. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceAverages SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "a" => a0 S
local notation "spacing[" y "]" => (a * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
-- The input is at order zero, so the convolution spends only one quarter of the rate.
/-- The physical vector projection term from the gradient profile of the
response, with the quarter decay rate of the vector Schauder estimate. -/
theorem retained_vector_schauder_projection_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r B₀ M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hV : ∀ i x, V i x ∈ G.complexified)
    (y p : Bp S) (v : Forms) (hv : piF1 hG (S.ef ⁻¹' ΩD) v = v)
    (hGrad : ∀ (q : Bp S) i z, z ∈ block[q] →
      ‖Dbw (a : ℂ) V i (v i) z‖ ≤ M * Real.exp (-(r * dB S q p)))
    (κ : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
    ‖vectorDirichletDP hG S V (S.ef ⁻¹' ΩD) v κ x‖ ≤
      4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2) * spacing[y]⁻¹ *
        Real.exp (-(r / 4 * dB S y p)) * M := by
  classical
  let D := S.ef ⁻¹' ΩD
  let P := PsD S hG (fun _ => True) logM V 1 D
  let T : Module.End ℂ Scalars := LinearMap.proj κ ∘ₗ D0L (a : ℂ) V ∘ₗ P
  let f := Ds1L (a : ℂ) V v
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let fp (q : Bp S) (z : Fine) := if center z = q then f z else 0
  let A (q : Bp S) := 4 * M * Real.exp (-(r * dB S q p))
  let C (q : Bp S) := B₀ * spacing[y]⁻¹ * Real.exp (-(r / 2 * dB S y q))
  let E := 4 * B₀ * spacing[y]⁻¹ * Real.exp (-(r / 4 * dB S y p)) * M
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  have hs : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hA (q : Bp S) : 0 ≤ A q := by dsimp only [A]; positivity
  have hC (q : Bp S) : 0 ≤ C q :=
    mul_nonneg (mul_nonneg hB₀ (inv_nonneg.mpr hs.le)) (Real.exp_pos _).le
  have hE : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hFixed : piF0 hG D f = f := Ds1L_piF1_fixed hG S V hV _ D hv
  have hf (z : Fine) : f z ∈ G.lieC := by
    have h := congrFun hFixed z
    change D.indicator (fun x => piProj hG (f x)) z = f z at h
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz] at h
      exact h ▸ proj_mem hG _
    · rw [Set.indicator_of_notMem hz] at h
      exact h ▸ (G.lieCSubmodule hG).zero_mem
  have hVal (q : Bp S) (z : Fine) (hz : z ∈ block[q]) : ‖f z‖ ≤ A q := by
    change ‖∑ i, Dbw (a : ℂ) V i (v i) z‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hGrad q i z hz)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    dsimp only [A]
    push_cast
    ring
  have hBlock (q : Bp S) (z : Fine) (hz : center z = q) : z ∈ block[q] := by
    have he := congrArg Subtype.val hz
    simpa only [show bc S.toDomSeq z = q.1 from he] using mem_blk_bc S z
  have hRow (q : Bp S) : ‖T (fp q) x‖ ≤ C q * A q := by
    refine scalar_block_row_of_physical_entries (G := G) T q x (hC q) (hA q) ?_
      (fp q) ?_ ?_ ?_
    · intro z hz Z hZ
      have h := (hP.2 y q Z hZ (fun _ => 0)
        (fun _ => (G.lieCSubmodule hG).zero_mem) x hx z hz).2.1
      have hκ := (norm_le_pi_norm _ κ).trans h
      change ‖((a ^ (-4 : ℤ) : ℝ) : ℂ) • T (Pi.single z Z) x‖ ≤ _ at hκ
      exact hκ.trans_eq (by dsimp only [C]; rw [zpow_neg_one]; ring)
    · intro z
      by_cases hz : center z = q
      · simpa only [fp, ite_eq_left hz] using hf z
      · rw [show fp q z = 0 by simp only [fp, ite_eq_right hz]]
        exact (G.lieCSubmodule hG).zero_mem
    · intro z hz
      exact ite_eq_right fun he => hz (hBlock q z he)
    · intro z
      by_cases hz : center z = q
      · simpa only [fp, ite_eq_left hz] using hVal q z (hBlock q z hz)
      · simpa only [fp, ite_eq_right hz, norm_zero] using hA q
  have hSplit : f = ∑ q, fp q := by
    funext z
    rw [Finset.sum_apply]
    symm
    exact Finset.sum_eq_single_of_mem (center z) (Finset.mem_univ _)
      (fun q _ h => ite_eq_right (Ne.symm h)) |>.trans (ite_eq_left rfl)
  have hPoint (q : Bp S) : C q * A q ≤ E * Real.exp (-(r / 4 * dB S y q)) := by
    have hDecay : Real.exp (-(r / 2 * dB S y q)) * Real.exp (-(r * dB S q p)) ≤
        Real.exp (-(r / 4 * dB S y p)) * Real.exp (-(r / 4 * dB S y q)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hTri := mul_le_mul_of_nonneg_left (S.dF_triangle y.1 q.1 p.1)
        (by positivity : 0 ≤ r / 4)
      change r / 4 * dB S y p ≤ r / 4 * (dB S y q + dB S q p) at hTri
      linarith only [hTri, mul_nonneg hr.le (dB_nonneg S q p)]
    calc
      _ = (4 * B₀ * spacing[y]⁻¹ * M) *
          (Real.exp (-(r / 2 * dB S y q)) * Real.exp (-(r * dB S q p))) := by
        dsimp only [A, C]; ring
      _ ≤ (4 * B₀ * spacing[y]⁻¹ * M) *
          (Real.exp (-(r / 4 * dB S y p)) * Real.exp (-(r / 4 * dB S y q))) :=
        mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = _ := by dsimp only [E]; ring
  have hShell : (∑ q : Bp S, Real.exp (-(r / 4 * dB S y q))) ≤ c := by
    have h := retained_global_row_sum hr hSum (δ := r / 2) le_rfl y
    simpa only [show r / 2 - 2 * (r / 8) = r / 4 by ring] using h
  change ‖T f x‖ ≤ _
  calc
    _ = ‖∑ q, T (fp q) x‖ := by
      conv_lhs => rw [hSplit]
      rw [map_sum, Finset.sum_apply]
    _ ≤ ∑ q, ‖T (fp q) x‖ := norm_sum_le _ _
    _ ≤ ∑ q, E * Real.exp (-(r / 4 * dB S y q)) :=
      Finset.sum_le_sum fun q _ => (hRow q).trans (hPoint q)
    _ ≤ E * c := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hShell hE
    _ = _ := by dsimp only [E, c]; ring

end

end CoreLean.WalkLocal
