module

public import CoreLean.WalkLemmaStatements
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.ULPG
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `lem:square-root-walks`: the real form on the `𝔤`-valued functions on `S`

`formB μ ν = Σ_c Re ntr(μ(c)^*ν(c))`, the real Hilbert–Schmidt inner product, on the real subspace
`realOn hG Sset` of the functions `μ` with `1_Sμ = μ` and values in `𝔤` (the Hermitian generators `G.lie`):
symmetric, bilinear (`formBL`), positive definite (`formB_self_pos`). An operator which preserves the subspace is a
real linear map of it (`restrictReal`). -/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

local notation "E" => (LBond S → Mat)

/-- **The real Hilbert–Schmidt form** `Σ_c Re ntr(μ(c)^*ν(c))`. -/
def formB (μ ν : LBond S → Mat) : ℝ := ∑ c, (ntr ((μ c)ᴴ * ν c)).re

omit [NeZero N] in
lemma formB_symm (μ ν : LBond S → Mat) : formB μ ν = formB ν μ := by
  unfold formB
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (ν c)ᴴ * μ c = ((μ c)ᴴ * ν c)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h]
  unfold ntr
  rw [Matrix.trace_conjTranspose]
  simp [Complex.mul_re]

omit [NeZero N] in
lemma formB_add_left (μ μ' ν : LBond S → Mat) : formB (μ + μ') ν = formB μ ν + formB μ' ν := by
  unfold formB ntr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, mul_add]

omit [NeZero N] in
lemma formB_smul_left (r : ℝ) (μ ν : LBond S → Mat) : formB (r • μ) ν = r * formB μ ν := by
  unfold formB ntr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (r • μ) c = ((r : ℂ) • μ c) := by
    rw [Pi.smul_apply]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (μ c)
  rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp [Complex.mul_re]
  ring

omit [NeZero N] in
lemma formB_self_pos {μ : LBond S → Mat} (hμ : μ ≠ 0) : 0 < formB μ μ := by
  have h0 : ∀ c, 0 ≤ (ntr ((μ c)ᴴ * μ c)).re := fun c => hs2_nonneg (μ c)
  obtain ⟨c, hc⟩ : ∃ c, μ c ≠ 0 := by
    by_contra h
    exact hμ (funext fun c => by_contra fun hc => h ⟨c, hc⟩)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun c _ => h0 c) (Finset.mem_univ c))
  refine lt_of_le_of_ne (h0 c) fun h => hc ?_
  exact eq_zero_of_hs2_eq_zero h.symm

include hG in
/-- **The `𝔤`-valued functions on `S`** as a real subspace. -/
def realOn (Sset : Set (LBond S)) : Submodule ℝ E where
  carrier := {μ | restrBonds (N := N) Sset μ = μ ∧ ∀ c, μ c ∈ G.lie}
  zero_mem' := ⟨map_zero _, fun _ => G.zero_mem_lie⟩
  add_mem' := fun {μ ν} hμ hν => ⟨by rw [map_add, hμ.1, hν.1], fun c =>
    (GaugeGroup.mem_lieSubmodule hG).1 ((G.lieSubmodule hG).add_mem
      ((GaugeGroup.mem_lieSubmodule hG).2 (hμ.2 c)) ((GaugeGroup.mem_lieSubmodule hG).2 (hν.2 c)))⟩
  smul_mem' := fun r μ hμ => ⟨by rw [ContinuousLinearMap.map_smul_of_tower, hμ.1], fun c =>
    (GaugeGroup.mem_lieSubmodule hG).1 ((G.lieSubmodule hG).smul_mem r
      ((GaugeGroup.mem_lieSubmodule hG).2 (hμ.2 c)))⟩

omit [NeZero N] in
lemma mem_realOn {Sset : Set (LBond S)} {μ : E} :
    μ ∈ realOn hG Sset ↔ restrBonds (N := N) Sset μ = μ ∧ ∀ c, μ c ∈ G.lie := Iff.rfl

/-- `formB` as a real bilinear form on a real subspace. -/
def formBL (V : Submodule ℝ E) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun μ ν => formB (μ : E) (ν : E))
    (fun μ μ' ν => by simp only [Submodule.coe_add]; exact formB_add_left _ _ _)
    (fun r μ ν => by simp only [Submodule.coe_smul, smul_eq_mul]; exact formB_smul_left _ _ _)
    (fun μ ν ν' => by
      simp only [Submodule.coe_add]
      rw [formB_symm, formB_add_left, formB_symm (ν : E), formB_symm (ν' : E)])
    (fun r μ ν => by
      simp only [Submodule.coe_smul, smul_eq_mul]
      rw [formB_symm, formB_smul_left, formB_symm])

/-- An operator preserving a real subspace, as a real linear map of it. -/
def restrictReal (V : Submodule ℝ E) (A : E →L[ℂ] E) (hA : ∀ μ ∈ V, A μ ∈ V) : V →ₗ[ℝ] V where
  toFun μ := ⟨A μ, hA μ μ.2⟩
  map_add' μ ν := Subtype.ext (by simp)
  map_smul' r μ := Subtype.ext (by simp [ContinuousLinearMap.map_smul_of_tower])

end WalkFamilies
end CoreLean

end
