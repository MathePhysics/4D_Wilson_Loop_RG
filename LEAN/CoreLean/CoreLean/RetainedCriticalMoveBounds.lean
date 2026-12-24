module

public import CoreLean.RetainedLandauDivergenceInverse
public import CoreLean.RetainedCriticalCurrentTorus
public import CoreLean.NearbyCriticalArith
public import CoreLean.MovedPlaquette

@[expose] public section

/-! Plaquette and current bounds for a small real move from a regular field. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths LatticeKappa
  PairConcrete SequenceOperators WalkLocal BlockHolonomies BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

private theorem nearbyCritical_sample_value (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    {j : ℕ} {x : Fine[S]} (hx : S.ef x ∈ S.Ω j) (i : Fin 4) :
    sp S.L S.k j * ‖A i x‖ ≤ landauFieldNorm U (fun _ => 1) A := by
  have hsc : j ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x j).mp (S.mem_toDomSeq_Ω.mpr hx)
  have hSp : sp S.L S.k j ≤ vectorBlockSpacing S x := by
    simpa only [vectorBlockSpacing, sp, mul_comm] using S.sp_mono hsc
  have hv := landauValue_sample_le (fun _ => 1) (-1) A i x
  simp only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] at hv
  exact (mul_le_mul_of_nonneg_right hSp (norm_nonneg _)).trans
    (hv.trans (le_max_left _ _))

private theorem nearbyCritical_sample_gradient (S : SeqDom) (U : Cfg[S]) (A : Forms[S])
    {j : ℕ} {x : Fine[S]} (hx : S.ef x ∈ S.Ω j) (i ν : Fin 4) :
    sp S.L S.k j ^ 2 * ‖Dfw (aC S) U i (A ν) x‖ ≤ landauFieldNorm U (fun _ => 1) A := by
  have hsc : j ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x j).mp (S.mem_toDomSeq_Ω.mpr hx)
  have hSp : sp S.L S.k j ≤ vectorBlockSpacing S x := by
    simpa only [vectorBlockSpacing, sp, mul_comm] using S.sp_mono hsc
  let grad : (Fin 4 × Fin 4) → Fine[S] → Mat := fun p => Dfw (aC S) U p.1 (A p.2)
  have hv := landauValue_sample_le (fun _ => 1) (-2) grad (i, ν) x
  simp only [landauSiteWeight, neg_neg, Real.rpow_two, one_mul] at hv
  have hSq := pow_le_pow_left₀ (Lattices.sp_pos S.Lpos j).le hSp 2
  exact (mul_le_mul_of_nonneg_right hSq (norm_nonneg _)).trans
    (hv.trans (le_max_right _ _))

/-- The quantitative bound on the moved plaquettes uses exactly the
unweighted field norm in the critical-configuration theorem. -/
theorem nearbyCritical_moved_plaquettes {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U : Cfg[S]) (A : Forms[S]) {α ρ : ℝ}
    (hα : 0 ≤ α) (hReg : RegularField S hG U α)
    (hρ : 0 ≤ ρ) (hA : landauFieldNorm U (fun _ => 1) A ≤ ρ)
    (hαSmall : Real.sqrt N * α ≤ 1 / 512) (hρSmall : ρ ≤ 1 / 512) :
    ∀ j ≤ S.k, PlaqBoundHS (AverageHolo.moveC U (aC S • A)) (S.toDomSeq.Ω j)
      ((α + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2) := by
  intro j hj i ν x hx
  let W := MovedPlaquette.move U A (a0 S)
  have hW : W = AverageHolo.moveC U (aC S • A) := rfl
  rw [← hW]
  by_cases hDir : i = ν
  · subst ν
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  have hLoc : PlaqIn (S.ef ⁻¹' S.Ω j) i ν x :=
    ⟨S.mem_toDomSeq_Ω.mp hx.1, S.mem_toDomSeq_Ω.mp hx.2.1, S.mem_toDomSeq_Ω.mp hx.2.2.1,
      S.mem_toDomSeq_Ω.mp hx.2.2.2⟩
  have hP := (hReg.2 j hj).1 i ν x hDir hLoc
  have hScale : a0 S ≤ sp S.L S.k j := by
    have h := S.sp_mono (Nat.zero_le j)
    simpa only [sp, a0, pow_zero, one_mul] using h
  have hDiff := MovedPlaquette.moved_plaquette G (NeZero.pos N) U hReg.1 A i ν x (a0_pos S)
    hScale hα hρ hP
    ((nearbyCritical_sample_value S U A hLoc.1 i).trans hA)
    ((nearbyCritical_sample_value S U A hLoc.2.1 ν).trans hA)
    ((nearbyCritical_sample_value S U A hLoc.2.2.1 i).trans hA)
    ((nearbyCritical_sample_value S U A hLoc.1 ν).trans hA)
    ((nearbyCritical_sample_gradient S U A hLoc.1 i ν).trans hA)
    ((nearbyCritical_sample_gradient S U A hLoc.1 ν i).trans hA) hαSmall hρSmall
  let P : Mat := plaq U i ν x
  let P' : Mat := plaq W i ν x
  have hSplit : P' - 1 = (P' - P) + (P - 1) := by abel
  have hBound : hs (P' - P) ≤ 10 * ρ * (a0 S / sp S.L S.k j)^2 :=
    hDiff.1.trans hDiff.2
  change hs (P' - 1) ≤ (α + 10 * ρ) * (a0 S / sp S.L S.k j)^2
  rw [hSplit]
  exact (hs_add_le _ _).trans ((add_le_add hBound hP).trans_eq (by ring))

/-- The checked critical-current estimate completes the regularity bounds
of a critical field once its scaled plaquette bounds are available. -/
theorem retained_regularField_of_critical_plaquettes {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cb CJ : ℝ, 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), IsGField G U → CriticalField S hG U →
    ∀ β : ℝ, 0 ≤ β → β ≤ cb →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (β * (a0 S / sp S.L S.k j)^2)) →
      RegularField S hG U ((1 + CJ) * β) := by
  obtain ⟨cb, CJ, hcb, _, hCJ, hCurrent⟩ := retained_critical_current_torus hG hGc L hL
  refine ⟨cb, CJ, hcb, hCJ, ?_⟩
  intro S hSL hRM U hU hCritical β hβ hSmall hP
  obtain ⟨hPβ, hJβ⟩ := NearbyCriticalArith.class_constant hCJ hβ
  refine ⟨hU, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x _ hx
    have hLocal : PlaqIn (S.toDomSeq.Ω j) i k x :=
      ⟨S.mem_toDomSeq_Ω.mpr hx.1, S.mem_toDomSeq_Ω.mpr hx.2.1, S.mem_toDomSeq_Ω.mpr hx.2.2.1,
        S.mem_toDomSeq_Ω.mpr hx.2.2.2⟩
    exact (hP j hj i k x hLocal).trans (mul_le_mul_of_nonneg_right hPβ (sq_nonneg _))
  · intro i x hx hx'
    have hLocal : x ∈ bondsOf (S.toDomSeq.Ω j) i :=
      ⟨S.mem_toDomSeq_Ω.mpr hx, S.mem_toDomSeq_Ω.mpr hx'⟩
    exact (hCurrent S hSL hRM U hU hβ hSmall hP hCritical j hj i x hLocal).trans
      (div_le_div_of_nonneg_right hJβ (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))

end

end CoreLean.RetainedVariational
