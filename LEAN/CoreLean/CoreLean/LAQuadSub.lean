module

public import CoreLean.ParamFieldA

@[expose] public section

/-! # The subspace of the `𝔤^c`-valued quadruples and holomorphic families in it

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the holomorphy statements of the field with
parameters and of the terms of `lem:remainder-local` are made along linear families `w ↦ Quad.move U (v + φw)` whose
members are `𝔤^c`-valued with antisymmetric second form (`LieCQuad`). A holomorphic family `t ↦ v(t)` of such quadruples
is one of them after a change of the parameter: `lieCQuadSub` is the `ℂ`-subspace of the `𝔤^c`-valued quadruples with
antisymmetric `K`, finite-dimensional, `φ` its inclusion, and `t ↦ v(t) − v₀` is holomorphic with values in it
(`analyticAt_submodule_of_val`).
* `lieCQuadSub`, `mem_lieCQuadSub`, `lieCQuadSub_family_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **The subspace of the `𝔤^c`-valued quadruples with antisymmetric second form.** -/
def lieCQuadSub (G : GaugeGroup N) (hG : G.LieInput) : Submodule ℂ Q4 where
  carrier := {v | LieCQuad (S := S) G v ∧ ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x}
  zero_mem' := by
    refine ⟨⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩, fun μ ν x => ?_⟩
    · exact (G.lieCSubmodule hG).zero_mem
    · exact (G.lieCSubmodule hG).zero_mem
    · exact (G.lieCSubmodule hG).zero_mem
    · exact (G.lieCSubmodule hG).zero_mem
    · simp
  add_mem' := by
    rintro v w ⟨⟨hv1, hv2, hv3, hv4⟩, hva⟩ ⟨⟨hw1, hw2, hw3, hw4⟩, hwa⟩
    refine ⟨⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩, fun μ ν x => ?_⟩
    · exact (G.lieCSubmodule hG).add_mem (hv1 μ x) (hw1 μ x)
    · exact (G.lieCSubmodule hG).add_mem (hv2 μ ν x) (hw2 μ ν x)
    · exact (G.lieCSubmodule hG).add_mem (hv3 x) (hw3 x)
    · exact (G.lieCSubmodule hG).add_mem (hv4 μ x) (hw4 μ x)
    · show v.2.1 μ ν x + w.2.1 μ ν x = -(v.2.1 ν μ x + w.2.1 ν μ x)
      rw [hva, hwa, neg_add]
  smul_mem' := by
    rintro c v ⟨⟨hv1, hv2, hv3, hv4⟩, hva⟩
    refine ⟨⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩, fun μ ν x => ?_⟩
    · exact (G.lieCSubmodule hG).smul_mem c (hv1 μ x)
    · exact (G.lieCSubmodule hG).smul_mem c (hv2 μ ν x)
    · exact (G.lieCSubmodule hG).smul_mem c (hv3 x)
    · exact (G.lieCSubmodule hG).smul_mem c (hv4 μ x)
    · show c • v.2.1 μ ν x = -(c • v.2.1 ν μ x)
      rw [hva, smul_neg]

theorem mem_lieCQuadSub {G : GaugeGroup N} {hG : G.LieInput} {v : Q4} :
    v ∈ lieCQuadSub (S := S) G hG ↔ LieCQuad (S := S) G v ∧ ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x := Iff.rfl

/-- **A holomorphic family of `𝔤^c`-valued quadruples with antisymmetric `K` is a holomorphic family in
`lieCQuadSub`**, after subtracting a member `v₀`. -/
theorem lieCQuadSub_family_analyticAt {G : GaugeGroup N} {hG : G.LieInput} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (vf : E → Q4) (v₀ : Q4) (hmem : ∀ t, vf t - v₀ ∈ lieCQuadSub (S := S) G hG) {t₀ : E}
    (hv : AnalyticAt ℂ vf t₀) :
    AnalyticAt ℂ (fun t => (⟨vf t - v₀, hmem t⟩ : lieCQuadSub (S := S) G hG)) t₀ :=
  analyticAt_submodule_of_val (g := fun t => (⟨vf t - v₀, hmem t⟩ : lieCQuadSub (S := S) G hG))
    (hv.sub analyticAt_const)

end WalkFamilies
end CoreLean
