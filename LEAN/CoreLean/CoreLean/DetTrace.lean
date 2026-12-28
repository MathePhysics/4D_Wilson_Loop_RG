module

public import CoreLean.ParametrixIII
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.JacReal
public import CoreLean.SRForm

@[expose] public section

/-!
# `lem:determinant-polymers`(iii): the trace over the functions on `S` with values in `𝔤`

The `𝔤`-valued functions on a finite set `S` of bonds are `∏_{b ∈ S} 𝔤` (`realOnEquiv`). The trace of a real linear map
of this space which is the restriction of a complex linear map `T` of the data is the sum over `b ∈ S` of the traces of
its diagonal entries `A ↦ (T(A1_b))(b)`, real linear maps of `𝔤` (`trace_blocks`): in the basis of the product formed
from a basis of `𝔤`, the diagonal entries of the matrix are those of the matrices of the diagonal entries.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal JacReal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "E" => (LBond S → Mat)

/-- **The `𝔤`-valued functions on `S` as `∏_{b ∈ S} 𝔤`.** -/
def realOnEquiv (Sfin : Finset (LBond S)) : realOn hG (Sfin : Set (LBond S)) ≃ₗ[ℝ] (Sfin → VR hG) where
  toFun μ := fun b => ⟨μ.1 b.1, (GaugeGroup.mem_lieSubmodule hG).2 (μ.2.2 b.1)⟩
  invFun f := ⟨fun c => if h : c ∈ Sfin then ((f ⟨c, h⟩ : VR hG) : Mat) else 0, by
    refine ⟨?_, fun c => ?_⟩
    · funext c
      rw [restr_apply]
      by_cases h : c ∈ Sfin
      · simp [h]
      · simp [h]
    · by_cases h : c ∈ Sfin
      · simp only [h, ↓reduceDIte]
        exact (GaugeGroup.mem_lieSubmodule hG).1 (f ⟨c, h⟩).2
      · simp only [h, ↓reduceDIte]
        exact G.zero_mem_lie⟩
  map_add' μ ν := by funext b; rfl
  map_smul' r μ := by funext b; rfl
  left_inv μ := by
    apply Subtype.ext
    funext c
    by_cases h : c ∈ Sfin
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have := congrFun μ.2.1 c
      rw [restr_apply] at this
      simp only [Finset.mem_coe, h, ↓reduceIte] at this
      exact this
  right_inv f := by
    funext b
    apply Subtype.ext
    simp [b.2]

/-- The diagonal entry `Z ↦ (T(Z1_b))(b)` of an operator of the data. -/
def entryAt (T : E →L[ℂ] E) (b : LBond S) : Mat →L[ℂ] Mat :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) b).comp
    (T.comp (ContinuousLinearMap.single ℂ (fun _ : LBond S => Mat) b))

omit [NeZero N] in
lemma entryAt_apply (T : E →L[ℂ] E) (b : LBond S) (Z : Mat) :
    entryAt T b Z = T (Pi.single (M := fun _ => Mat) b Z) b := rfl

/-- The diagonal entries at the bonds of `S` of an operator which preserves the `𝔤`-valued functions on `S` preserve
`𝔤`. -/
lemma entryAt_lie {Sfin : Finset (LBond S)} (T : E →L[ℂ] E)
    (hV : ∀ μ ∈ realOn hG (Sfin : Set (LBond S)), T μ ∈ realOn hG (Sfin : Set (LBond S))) {b : LBond S}
    (hb : b ∈ Sfin) : ∀ A ∈ G.lie, entryAt T b A ∈ G.lie := fun A hA => by
  have hmem : Pi.single (M := fun _ => Mat) b A ∈ realOn hG (Sfin : Set (LBond S)) := by
    refine ⟨?_, fun c => ?_⟩
    · funext c
      rw [restr_apply]
      by_cases h : c = b
      · subst h; simp [hb]
      · by_cases hc : c ∈ (Sfin : Set (LBond S))
        · simp [hc]
        · simp [hc, Pi.single_eq_of_ne h]
    · by_cases h : c = b
      · subst h; rw [Pi.single_eq_same]; exact hA
      · rw [Pi.single_eq_of_ne h]; exact G.zero_mem_lie
  exact (hV _ hmem).2 b

/-- **The trace over the `𝔤`-valued functions on `S` is the sum of the traces of the diagonal entries.** -/
theorem trace_blocks {Sfin : Finset (LBond S)} (T : E →L[ℂ] E)
    (hV : ∀ μ ∈ realOn hG (Sfin : Set (LBond S)), T μ ∈ realOn hG (Sfin : Set (LBond S))) :
    LinearMap.trace ℝ _ (restrictReal (realOn hG (Sfin : Set (LBond S))) T hV) =
      ∑ b : Sfin, LinearMap.trace ℝ (VR hG) (restrR hG (entryAt T b) (entryAt_lie hG T hV b.2)) := by
  set e := realOnEquiv hG Sfin
  rw [← LinearMap.trace_conj' _ e, LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : Sfin => basisR hG),
    Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.trace_eq_matrix_trace ℝ (basisR hG), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr]
  congr 2
  apply Subtype.ext
  show ((e (restrictReal _ T hV (e.symm (Pi.single b (basisR hG j))))) b : Mat) = entryAt T b (basisR hG j)
  rw [entryAt_apply]
  have hs : ((e.symm (Pi.single b (basisR hG j)) : realOn hG (Sfin : Set (LBond S))) : E) =
      Pi.single (M := fun _ => Mat) b.1 ((basisR hG j : VR hG) : Mat) := by
    funext c
    show (if h : c ∈ Sfin then ((Pi.single (M := fun _ : Sfin => VR hG) b (basisR hG j) ⟨c, h⟩ : VR hG) : Mat)
      else 0) = _
    by_cases h : c ∈ Sfin
    · simp only [h, ↓reduceDIte]
      by_cases hcb : c = b.1
      · subst hcb; simp
      · have hne : (⟨c, h⟩ : Sfin) ≠ b := fun he => hcb (congrArg Subtype.val he)
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hcb]; rfl
    · have hcb : c ≠ b.1 := fun he => h (he ▸ b.2)
      simp only [h, ↓reduceDIte, Pi.single_eq_of_ne hcb]
  show T ((e.symm (Pi.single b (basisR hG j)) : realOn hG (Sfin : Set (LBond S))) : E) b.1 = _
  rw [hs]

end WalkFamilies

end CoreLean
