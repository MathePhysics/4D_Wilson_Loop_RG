module

public import CoreLean.RealWalkFamiliesII
public import CoreLean.KindSeminorm
public import CoreLean.DataKindBlockNorm
public import CoreLean.ULPH
public import CoreLean.PresLieInv

@[expose] public section

/-! # The real versions of the families of data

`lem:real-walk-families` for families of operators of data, used by `def:fluctuation-activities`(iii).
* `dataConj`: the pointwise adjoint on the data, with the data with values in `𝔤^c`;
* `realTerm_lie`, `realTerm_restr`, `realTerm_herm`: the real versions keep `𝔤^c`, the relations with the restriction
  to a set of bonds, and, at a real quadruple, the Hermitean data;
* `real_pair_ge`: a lower bound `a‖μ‖² ≤ Re⟨μ, Σ_J𝒦_ι(q)μ⟩_h` at `q` and at `q̄` gives the same bound for the partial
  sum of the real versions at `q` (step A of the proof of `lem:activity-term`). -/

open scoped Matrix Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal PartitionUnity ConjAlgebra

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The adjoint on the data**, with the data with values in `𝔤^c`. -/
def dataConj (hG : G.LieInput) (S : SeqDom) : (dataKind (N := N) S).ConjStr where
  star f c := (f c)ᴴ
  lieC :=
    { carrier := {f | ∀ c, f c ∈ G.lieC}
      add_mem' := fun hf hg c => (G.lieCSubmodule hG).add_mem (hf c) (hg c)
      zero_mem' := fun _ => (G.lieCSubmodule hG).zero_mem
      smul_mem' := fun a _ hf c => (G.lieCSubmodule hG).smul_mem a (hf c) }
  star_star f := funext fun c => Matrix.conjTranspose_conjTranspose _
  star_add f g := funext fun c => Matrix.conjTranspose_add _ _
  star_smul a f := funext fun c => by
    show (a • f c)ᴴ = starRingEnd ℂ a • (f c)ᴴ
    rw [Matrix.conjTranspose_smul]; rfl
  cont := continuous_pi fun c => (continuous_apply c).matrix_conjTranspose
  blk_star U f y := by simp only [dataKind, Matrix.l2_opNorm_conjTranspose]
  rest_star X f := funext fun c => by
    simp only [dataKind]
    split_ifs
    · rfl
    · exact (Matrix.conjTranspose_zero).symm
  act_star u f := funext fun c => by
    simp only [dataKind]
    exact Ad_conjU _ _
  lieC_star f hf c := CoreLean.GaugeGroup.conjTranspose_mem_lieC (hf c)

@[simp] lemma dataConj_star (hG : G.LieInput) (f : LBond S → Mat) (c : LBond S) :
    (dataConj hG S).star f c = (f c)ᴴ := rfl

lemma dataConj_lieC (hG : G.LieInput) {f : LBond S → Mat} : f ∈ (dataConj hG S).lieC ↔ ∀ c, f c ∈ G.lieC := Iff.rfl

-- the type is written out: the notation `Mat` does not elaborate in a `variable` command
variable {I : Type*}
  (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))

/-- **The real version of a family of operators of data** (`lem:real-walk-families`(ii)). -/
def realD (hG : G.LieInput) (ι : I) (Φ : Quad S N) : (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  realTerm (dataConj hG S) (dataConj hG S) K ι Φ

lemma realD_apply (hG : G.LieInput) (ι : I) (Φ : Quad S N) (f : LBond S → Mat) (c : LBond S) :
    realD K hG ι Φ f c = (1 / 2 : ℂ) • (K ι Φ f c + (K ι Φ.conj (fun c' => (f c')ᴴ) c)ᴴ) := by
  unfold realD
  rw [realTerm_apply]
  rfl

/-- The real version preserves `𝔤^c`. -/
lemma realD_lie (hG : G.LieInput) (hK : ∀ ι Φ, PresLie G (K ι Φ)) (ι : I) (Φ : Quad S N) :
    PresLie G (realD K hG ι Φ) := fun f hf c => by
  rw [realD_apply]
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem (hK ι Φ f hf c)
    (CoreLean.GaugeGroup.conjTranspose_mem_lieC (hK ι Φ.conj _ (fun c' => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hf c')) c)))

/-- The real version of a family which reads and writes on a set of bonds. -/
lemma realD_restr (hG : G.LieInput) (R : Set (LBond S))
    (hK : ∀ ι Φ, (restrBonds R).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds R) = K ι Φ) (ι : I) (Φ : Quad S N) :
    (restrBonds R).comp (realD K hG ι Φ) = realD K hG ι Φ ∧ (realD K hG ι Φ).comp (restrBonds R) = realD K hG ι Φ := by
  have h1 : ∀ Φ' f c, c ∉ R → K ι Φ' f c = 0 := fun Φ' f c hc => by
    rw [← (hK ι Φ').1]
    simp [restr_apply, hc]
  have h2 : ∀ Φ' f, K ι Φ' (restrBonds R f) = K ι Φ' f := fun Φ' f => DFunLike.congr_fun (hK ι Φ').2 f
  constructor
  · ext1 f
    funext c
    simp only [ContinuousLinearMap.comp_apply, restr_apply]
    by_cases hc : c ∈ R
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      rw [realD_apply, h1 _ _ _ hc, h1 _ _ _ hc]
      simp
  · ext1 f
    funext c
    simp only [ContinuousLinearMap.comp_apply]
    rw [realD_apply, realD_apply, h2]
    have e : (fun c' => (restrBonds R f c')ᴴ) = restrBonds R fun c' => (f c')ᴴ := by
      funext c'
      simp only [restr_apply]
      split_ifs
      · rfl
      · exact Matrix.conjTranspose_zero
    rw [e, h2]

/-- At a real quadruple the real version maps Hermitean data to Hermitean data. -/
lemma realD_herm (hG : G.LieInput) (ι : I) {Φ : Quad S N} (hΦ : Φ.conj = Φ) {f : LBond S → Mat}
    (hf : ∀ c, (f c)ᴴ = f c) (c : LBond S) : (realD K hG ι Φ f c)ᴴ = realD K hG ι Φ f c := by
  have e : (fun c' => (f c')ᴴ) = f := funext hf
  rw [realD_apply, hΦ, e, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
    add_comm (K ι Φ f c)ᴴ]
  congr 1
  simp

omit [NeZero N] in
/-- `Re⟨μ, (Yμ^*)^*⟩_h = Re⟨μ^*, Yμ^*⟩_h` at one bond. -/
lemma re_ntr_star (X Y : Mat) : (ntr (Xᴴ * Yᴴ)).re = (ntr (X * Y)).re := by
  rw [← Matrix.conjTranspose_mul, ntr_conjTranspose, Complex.conj_re, ntr_mul_comm]

/-- **The positivity of the real versions** (step A of the proof of `lem:activity-term`). -/
theorem real_pair_ge (hG : G.LieInput) (J : Set I) (Φ : Quad S N) (R : Set (LBond S)) {a : ℝ}
    (h1 : Summable fun ι : J => K ι.1 Φ) (h2 : Summable fun ι : J => K ι.1 Φ.conj)
    (hp1 : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ R → μ c = 0) →
      a * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ R), ntr ((μ c)ᴴ * (∑' ι : J, K ι.1 Φ) μ c)).re)
    (hp2 : ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ R → μ c = 0) →
      a * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ R), ntr ((μ c)ᴴ * (∑' ι : J, K ι.1 Φ.conj) μ c)).re) :
    Summable (fun ι : J => realD K hG ι.1 Φ) ∧
    (∀ (μ : LBond S → Mat) (c : LBond S), (∑' ι : J, realD K hG ι.1 Φ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) μ c = (1 / 2 : ℂ) • ((∑' ι : J, K ι.1 Φ) μ c +
      ((∑' ι : J, K ι.1 Φ.conj) (fun c' => (μ c')ᴴ) c)ᴴ)) ∧
    ∀ μ : LBond S → Mat, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ R → μ c = 0) →
      a * ∑ c, hs2 (μ c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ R), ntr ((μ c)ᴴ * (∑' ι : J, realD K hG ι.1 Φ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) μ c)).re := by
  have hs : HasSum (fun ι : J => realD K hG ι.1 Φ) ((1 / 2 : ℂ) • ((∑' ι : J, K ι.1 Φ) +
      conjOp (dataConj hG S) (dataConj hG S) (∑' ι : J, K ι.1 Φ.conj))) :=
    (h1.hasSum.add ((conjOp (dataConj hG S) (dataConj hG S)).hasSum h2.hasSum)).const_smul _
  have hv : ∀ (μ : LBond S → Mat) (c : LBond S), (∑' ι : J, realD K hG ι.1 Φ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) μ c = (1 / 2 : ℂ) • ((∑' ι : J, K ι.1 Φ) μ c +
      ((∑' ι : J, K ι.1 Φ.conj) (fun c' => (μ c')ᴴ) c)ᴴ) := fun μ c => by
    rw [hs.tsum_eq]; rfl
  refine ⟨hs.summable, hv, fun μ hμ hμR => ?_⟩
  have k1 := hp1 μ hμ hμR
  have k2 := hp2 (fun c => (μ c)ᴴ) (fun c => CoreLean.GaugeGroup.conjTranspose_mem_lieC (hμ c)) fun c hc => by
    rw [hμR c hc, Matrix.conjTranspose_zero]
  simp only [CoreLean.SFBounds.hs2_conjTranspose, Matrix.conjTranspose_conjTranspose, Complex.re_sum] at k1 k2 ⊢
  have e : ∀ c, (ntr ((μ c)ᴴ * (∑' ι : J, realD K hG ι.1 Φ : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) μ c)).re =
      1 / 2 * ((ntr ((μ c)ᴴ * (∑' ι : J, K ι.1 Φ) μ c)).re +
        (ntr (μ c * (∑' ι : J, K ι.1 Φ.conj) (fun c' => (μ c')ᴴ) c)).re) := fun c => by
    rw [hv, Matrix.mul_smul, ntr_smul, Matrix.mul_add, ntr_add',
      ← re_ntr_star (μ c) ((∑' ι : J, K ι.1 Φ.conj) (fun c' => (μ c')ᴴ) c)]
    simp [Complex.mul_re]
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, Finset.sum_add_distrib]
  linarith only [k1, k2]

end WalkFamilies
end CoreLean

end
