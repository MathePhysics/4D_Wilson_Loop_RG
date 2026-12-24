module

public import CoreLean.LocalUnitsFinal
public import CoreLean.CriticalSequence

@[expose] public section

/-! # `lem:block-inverse-walks`, (P1): the block form lives on the `𝔤^c`-valued data

The data are matrix-valued (`LBond S → Mat`), the core's are `𝔤^c`-valued. For `u ∈ G^c`, `Ad_u` commutes with the
projection `π` onto `𝔤^c` (`piProj_Ad`: `Ad_u` preserves `𝔤^c` and its complement for the trace form, `𝔤^c` being
`*`-closed). If `Q` maps the compressed `1`-forms (`π_F`, `piF1`) to `𝔤^c`-valued data, then `Y = Q∘G∘Q^*` with
`G = cinv(π_F, Δ)` (`GsD`) has its values in `𝔤^c` (`yact_proj_left`) and kills the data with values in the
complement (`yact_kill`): their `Q^*` pairs to `0` against `Qπ_F`, so `π_FQ^*ν = 0` (the pairing is nondegenerate), and
`cinv` kills `ker π_F` (`cinv_of_P_zero`). Hence `Y∘π = Y` (`yact_proj_right`). -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The values with `πX = 0` are orthogonal to `𝔤^c` for the trace form. -/
lemma ntr_mul_of_proj_zero {X : Mat} (hX : piProj hG X = 0) {Z : Mat} (hZ : Z ∈ G.lieC) : ntr (Z * X) = 0 := by
  have h : ∀ Z ∈ G.lieC, ntr (Zᴴ * X) = 0 := fun Z hZ => by
    have := proj_orth hG X hZ
    rwa [hX, sub_zero] at this
  exact (orth_iff G).mp h Z hZ

/-- **`π` commutes with `Ad_u`, `u ∈ G^c`.** -/
theorem piProj_Ad {u : GLN} (hu : u ∈ G.complexified) (X : Mat) :
    piProj hG (Ad u X) = Ad u (piProj hG X) := by
  refine proj_eq hG (GaugeGroup.Ad_mem_lieC hG hu (proj_mem hG X)) fun Z hZ => ?_
  -- `Ad_uX - Ad_uπX = Ad_u(X - πX)` is orthogonal to `𝔤^c`
  refine (orth_iff G).mpr (fun Z hZ => ?_) Z hZ
  have hZ' : Ad u⁻¹ Z ∈ G.lieC := GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem hu) hZ
  have e : ntr (Z * (Ad u X - Ad u (piProj hG X))) = ntr (Ad u⁻¹ Z * (X - piProj hG X)) := by
    rw [← Ad_sub]
    simp only [Ad]
    rw [inv_inv, show (Z * (↑u * (X - piProj hG X) * ↑u⁻¹) : Mat) = (Z * ↑u * (X - piProj hG X)) * ↑u⁻¹ by
      simp only [Matrix.mul_assoc], ntr_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e, Matrix.mul_sub, ntr_sub, ntr_mul_proj hG hZ', sub_self]

/-- The data projection `π` on the functions on the bonds of the layers. -/
def projD (S : SeqDom) : (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap (piFun hG (LBond S))

lemma projD_apply (S : SeqDom) (f : LBond S → Mat) (c : LBond S) : projD hG S f c = piProj hG (f c) := rfl

lemma projD_idem (S : SeqDom) (f : LBond S → Mat) : projD hG S (projD hG S f) = projD hG S f := by
  funext c
  simp only [projD_apply, piProj_idem]

omit [NeZero N] in
/-- **`cinv` kills the kernel of the projection.** -/
lemma cinv_of_P_zero {V : Type*} [AddCommGroup V] [Module ℂ V] (P T : Module.End ℂ V) {x : V} (hx : P x = 0) :
    cinv P T x = 0 := by
  rw [cinv_apply]
  by_cases hu : IsUnit (ckern P T)
  · have hk : ckern P T x = x := by rw [ckern_apply, hx, map_zero, map_zero, zero_add, sub_zero]
    have : Ring.inverse (ckern P T) x = x := by
      conv_lhs => rw [← hk]
      rw [← Module.End.mul_apply, Ring.inverse_mul_cancel _ hu, Module.End.one_apply]
    rw [this, hx]
  · rw [Ring.inverse_non_unit _ hu, LinearMap.zero_apply, map_zero]

variable (S : SeqDom) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
  (D : Set (Site (SequenceAverages.N0 S))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)

/-- **The values of `Y` lie in `𝔤^c`**, if `Q` maps the compressed forms to `𝔤^c`-valued data. -/
lemma yact_proj_left (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S), Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (μ : LBond S → Mat) :
    projD hG S (Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U μ))) =
      Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U μ)) := by
  funext c
  rw [projD_apply]
  refine RelativeAverage.piProj_self hG ?_
  show Qseq S inN lg U (cinv (piF1 hG D) _ _) c ∈ G.lieC
  rw [cinv_apply]
  exact hQ _ c

/-- **`Y` kills the data with values in the complement of `𝔤^c`.** -/
lemma yact_kill (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S), Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (ν : LBond S → Mat) (hν : projD hG S ν = 0) :
    Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U ν)) = 0 := by
  have hc : ∀ c, piProj hG (ν c) = 0 := fun c => by
    have := congrFun hν c
    rwa [projD_apply] at this
  -- `π_FQ^*ν` pairs to `0` with every form
  have hpair : ∀ A : Form1 N (SequenceAverages.N0 S),
      pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (piF1 hG D (QseqStar S inN lg U ν)) A = 0 := fun A => by
    rw [CriticalSequence.piF1_symm hG D, QseqStar_spec, pairLB_apply']
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ntr_mul_comm, ntr_mul_of_proj_zero hG (hc c) (hQ A c), mul_zero]
  have hzero : piF1 hG D (QseqStar S inN lg U ν) = 0 :=
    (pairForm1_nondegenerate (a0_pos S)).1 _ hpair
  show Qseq S inN lg U (cinv (piF1 hG D) _ (QseqStar S inN lg U ν)) = 0
  rw [cinv_of_P_zero _ _ hzero, map_zero]

/-- **`Y∘π = Y`.** -/
lemma yact_proj_right (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S), Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (μ : LBond S → Mat) :
    Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U (projD hG S μ))) =
      Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U μ)) := by
  have h := yact_kill hG S inN lg U aa D ha hQ (μ - projD hG S μ) (by
    rw [map_sub, projD_idem, sub_self])
  simp only [map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-! ### The same on a set of bonds

At the chart of `block_extension` the averages map the compressed forms to `𝔤^c`-valued data at the retained bonds only
(`vectorAverage`); the values of `Y` there, and its action on data supported there, are as above. -/

/-- **The values of `Y` at the bonds of `T` lie in `𝔤^c`**, if `Q` maps the compressed forms to `𝔤^c` at `T`. -/
lemma yact_mem_on {T : Set (LBond S)}
    (hQT : ∀ (x : Form1 N (SequenceAverages.N0 S)), ∀ c ∈ T, Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (μ : LBond S → Mat) {c : LBond S} (hc : c ∈ T) :
    Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U μ)) c ∈ G.lieC := by
  show Qseq S inN lg U (cinv (piF1 hG D) _ _) c ∈ G.lieC
  rw [cinv_apply]
  exact hQT _ c hc

/-- **`Y` kills the data supported on `T` with values in the complement of `𝔤^c`**, if `Q` maps the compressed forms to
`𝔤^c` at `T`. -/
lemma yact_kill_on {T : Set (LBond S)}
    (hQT : ∀ (x : Form1 N (SequenceAverages.N0 S)), ∀ c ∈ T, Qseq S inN lg U (piF1 hG D x) c ∈ G.lieC)
    (ν : LBond S → Mat) (hνT : ∀ c ∉ T, ν c = 0) (hν : ∀ c, piProj hG (ν c) = 0) :
    Qseq S inN lg U (SFBounds.GsD S hG inN lg U aa D ha (QseqStar S inN lg U ν)) = 0 := by
  have hpair : ∀ A : Form1 N (SequenceAverages.N0 S),
      pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (piF1 hG D (QseqStar S inN lg U ν)) A = 0 := fun A => by
    rw [CriticalSequence.piF1_symm hG D, QseqStar_spec, pairLB_apply']
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hcT : c ∈ T
    · rw [ntr_mul_comm, ntr_mul_of_proj_zero hG (hν c) (hQT A c hcT), mul_zero]
    · rw [hνT c hcT]
      simp [ntr]
  have hzero : piF1 hG D (QseqStar S inN lg U ν) = 0 :=
    (pairForm1_nondegenerate (a0_pos S)).1 _ hpair
  show Qseq S inN lg U (cinv (piF1 hG D) _ (QseqStar S inN lg U ν)) = 0
  rw [cinv_of_P_zero _ _ hzero, map_zero]

end WalkFamilies
end CoreLean

end
