module

public import CoreLean.ParamFieldM
public import CoreLean.ParamLocA

@[expose] public section

/-!
# `prop:parameter-field`(iv): the field norm of a glued form

If no bond with an end in `Z` crosses the boundary of `C` (`hsep`) and the second configuration agrees with the first
on the bonds with both ends in `C` (`hV`), the field norm at the second configuration of the form glued from the
`C`-part of `A` and the rest of `B` is at most the larger of the field norms of `A` at the first and of `B` at the
second configuration (`landauFieldNorm_glue_le`): its samples are samples of `A` or of `B`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **The field norm of a glued form.** -/
theorem landauFieldNorm_glue_le {hG : G.LieInput} {Z : Set Torus} (C : Set Torus)
    (V V' : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hsep : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4),
      (S.ef x ∈ C ↔ S.ef (x + unit _ i) ∈ C) ∨ (S.ef x ∉ Z ∧ S.ef (x + unit _ i) ∉ Z))
    (hV : ∀ (x : Site (SequenceAverages.N0 S)) (i : Fin 4), S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x)
    (A B : retainedTripleFineSpace hG Z) :
    landauFieldNorm V' w (formP C A.val + formQ C B.val) ≤
      max (landauFieldNorm V w A.val) (landauFieldNorm V' w B.val) := by
  have hA0 : ∀ (j : Fin 4) (y : Site (SequenceAverages.N0 S)), S.ef y ∉ Z → A.val j y = 0 :=
    fun j y hy => by by_contra h; exact hy (space_ne_zero_mem A h)
  have hB0 : ∀ (j : Fin 4) (y : Site (SequenceAverages.N0 S)), S.ef y ∉ Z → B.val j y = 0 :=
    fun j y hy => by by_contra h; exact hy (space_ne_zero_mem B h)
  have hnA := landauValueNorm_nonneg w hw (-1) A.val
  have hn0 : 0 ≤ max (landauFieldNorm V w A.val) (landauFieldNorm V' w B.val) :=
    (hnA.trans (le_max_left _ _)).trans (le_max_left _ _)
  unfold landauFieldNorm
  refine max_le ?_ ?_
  · refine landauValueNorm_le w (-1) _ fun i x => ?_
    by_cases h : S.ef x ∈ C
    · have e : (formP C A.val + formQ C B.val) i x = A.val i x := by simp [formP, formQ, h]
      rw [e]
      exact (landauValue_sample_le _ _ A.val i x).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have e : (formP C A.val + formQ C B.val) i x = B.val i x := by simp [formP, formQ, h]
      rw [e]
      exact (landauValue_sample_le _ _ B.val i x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine landauValueNorm_le w (-2) _ fun ij x => ?_
    obtain ⟨i, j⟩ := ij
    have hc : 0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-2 : ℝ)) :=
      mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    rcases hsep x i with hiff | ⟨hx, hxi⟩
    · by_cases h : S.ef x ∈ C
      · have h' := hiff.1 h
        have e : Dfw (aC S) V' i ((formP C A.val + formQ C B.val) j) x = Dfw (aC S) V i (A.val j) x := by
          simp only [Dfw, Pi.add_apply, formP, formQ, h, h', ite_true, add_zero, hV x i h h']
        rw [e]
        exact (landauValue_sample_le w (-2) (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (A.val q.2)) (i, j) x).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have h' : S.ef (x + unit _ i) ∉ C := fun hh => h (hiff.2 hh)
        have e : Dfw (aC S) V' i ((formP C A.val + formQ C B.val) j) x = Dfw (aC S) V' i (B.val j) x := by
          simp only [Dfw, Pi.add_apply, formP, formQ, h, h', ite_false, zero_add]
        rw [e]
        exact (landauValue_sample_le w (-2) (fun q : Fin 4 × Fin 4 => Dfw (aC S) V' q.1 (B.val q.2)) (i, j) x).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    · have e : Dfw (aC S) V' i ((formP C A.val + formQ C B.val) j) x = 0 := by
        have h1 : (formP C A.val + formQ C B.val) j x = 0 := by
          simp only [Pi.add_apply, formP, formQ, hA0 j x hx, hB0 j x hx]; split_ifs <;> simp
        have h2 : (formP C A.val + formQ C B.val) j (x + unit _ i) = 0 := by
          simp only [Pi.add_apply, formP, formQ, hA0 j _ hxi, hB0 j _ hxi]; split_ifs <;> simp
        simp only [Dfw, h1, h2, Ad, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero]
      rw [e, norm_zero, mul_zero]
      exact hn0

end WalkFamilies
end CoreLean
