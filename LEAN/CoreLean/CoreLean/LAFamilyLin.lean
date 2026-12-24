module

public import CoreLean.LAQuadSub

@[expose] public section

/-! # From linear families of quadruples to holomorphic families

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the functions formed at the quadruples are
holomorphic along linear families `w ↦ Quad.move U (v₀ + w)`, `w` in the subspace `lieCQuadSub` of the `𝔤^c`-valued
quadruples with antisymmetric `K` (`remainder_local`(ii), `cons_term_rows` with `φ` the inclusion). `analyticAt_quad_family`:
then they are holomorphic along every holomorphic family `t ↦ Quad.move U (v(t))` with `v(t) − v₀ ∈ lieCQuadSub`, jointly
with a second variable; the membership is needed near the base point only.
* `analyticAt_quad_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **Holomorphy along the linear family in `lieCQuadSub` gives holomorphy along a holomorphic family** (see the module
documentation). The membership `v(t) − v₀ ∈ lieCQuadSub` is needed near `t₀` only: a continuous linear projection onto the
subspace, the identity on it, carries `v(t) − v₀` into it. -/
theorem analyticAt_quad_family {G : GaugeGroup N} {hG : G.LieInput} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : Quad S N → X → ℂ)
    (U : Config N (SequenceAverages.N0 S)) (v₀ : Q4) (vf : E → Q4) {t₀ : E}
    (hmem : ∀ᶠ t in nhds t₀, vf t - v₀ ∈ lieCQuadSub (S := S) G hG) (hv : AnalyticAt ℂ vf t₀) (A₀ : X)
    (h : AnalyticAt ℂ (fun p : lieCQuadSub (S := S) G hG × X => Φ (Quad.move U (v₀ + (p.1 : Q4))) p.2)
      (⟨vf t₀ - v₀, hmem.self_of_nhds⟩, A₀)) :
    AnalyticAt ℂ (fun p : E × X => Φ (Quad.move U (vf p.1)) p.2) (t₀, A₀) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (lieCQuadSub (S := S) G hG)
  set P : Q4 →L[ℂ] lieCQuadSub (S := S) G hG :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto (lieCQuadSub (S := S) G hG) q hq) with hPd
  have hP : ∀ x (hx : x ∈ lieCQuadSub (S := S) G hG), P x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hq ⟨x, hx⟩
  have hw : AnalyticAt ℂ (fun t => P (vf t - v₀)) t₀ := (P.analyticAt _).comp (hv.sub analyticAt_const)
  have hin : AnalyticAt ℂ (fun p : E × X => (P (vf p.1 - v₀), p.2)) (t₀, A₀) :=
    (AnalyticAt.comp_of_eq (g := fun t => P (vf t - v₀)) hw analyticAt_fst rfl).prod analyticAt_snd
  have hc := AnalyticAt.comp_of_eq h hin (by rw [hP _ hmem.self_of_nhds])
  refine hc.congr ((continuousAt_fst.eventually hmem).mono fun p hp => ?_)
  simp only [Function.comp_apply, hP _ hp, add_sub_cancel]

end WalkFamilies
end CoreLean
