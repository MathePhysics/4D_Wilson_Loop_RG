import CoreLean.PairConcrete
import CoreLean.PropagatorsCor

/-! The real Hilbert--Schmidt positivity argument for the torus walk inverse. -/

namespace CoreLean.BlockFormDirichlet

noncomputable section

open Lattices SequenceAverages ConcretePairing PairConcrete
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The real Lie-algebra forms on the full torus. -/
def realTorusForms (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    Submodule ℝ (Form1 N (SequenceAverages.N0 S)) where
  carrier := {f | ∀ i z, f i z ∈ G.lie}
  zero_mem' := fun _ _ => G.zero_mem_lie
  add_mem' := fun hf hg i z => hG.add_mem _ (hf i z) _ (hg i z)
  smul_mem' := fun t _ hf i z => G.smul_mem_lie (hf i z) t

-- This type carries the Hilbert--Schmidt topology in the proof below.
private def RealTorusForm (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) : Type :=
  ↥(realTorusForms S hG)

private instance (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    AddCommGroup (RealTorusForm S hG) := inferInstanceAs (AddCommGroup ↥(realTorusForms S hG))

private instance (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    Module ℝ (RealTorusForm S hG) := inferInstanceAs (Module ℝ ↥(realTorusForms S hG))

private instance (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    FiniteDimensional ℝ (RealTorusForm S hG) := inferInstanceAs (FiniteDimensional ℝ ↥(realTorusForms S hG))

private def RealTorusForm.val {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    (f : RealTorusForm S hG) : Form1 N (SequenceAverages.N0 S) :=
  (show ↥(realTorusForms S hG) from f).1

private theorem RealTorusForm.property {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    (f : RealTorusForm S hG) : ∀ i z, f.val i z ∈ G.lie :=
  (show ↥(realTorusForms S hG) from f).2

private theorem RealTorusForm.ext {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {f g : RealTorusForm S hG} (h : f.val = g.val) : f = g := Subtype.ext h

omit [NeZero N] in
/-- The diagonal of the physical real pairing is the squared
Hilbert--Schmidt norm used in the vector walk contraction. -/
theorem real_torus_pair_diagonal (S : SeqDom) {G : GaugeGroup N}
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ i z, f i z ∈ G.lie) :
    (pairForm1 (aC S) f f).re = ∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z) := by
  rw [pairForm1_apply', Complex.re_sum]
  simp only [wpair_apply, aC, ← Complex.ofReal_pow, Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (a0 S ^ 4 * ·) (by rw [hs2, (hf i z).1])

set_option maxRecDepth 3400 in
set_option maxHeartbeats 4100000 in
-- The Hilbert structure is built from the physical pairing rather than the supremum norm.
/-- The positive local Green approximation and the physical remainder
contraction imply strict positivity of the full Green operator. -/
theorem torus_vector_walk_green_positive (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (K K₀ R : Module.End ℂ (Form1 N (SequenceAverages.N0 S)))
    (hKreal : ∀ f, (∀ i z, f i z ∈ G.lie) → ∀ i z, K f i z ∈ G.lie)
    (hRreal : ∀ f, (∀ i z, f i z ∈ G.lie) → ∀ i z, R f i z ∈ G.lie)
    (hK₀real : ∀ f, (∀ i z, f i z ∈ G.lie) → ∀ i z, K₀ f i z ∈ G.lie)
    (hSym : ∀ f g, (∀ i z, f i z ∈ G.lie) → (∀ i z, g i z ∈ G.lie) →
      pairForm1 (aC S) (K f) g = pairForm1 (aC S) f (K g))
    (hFirst : ∀ f, (∀ i z, f i z ∈ G.lie) → K (f - R f) = K₀ f)
    (hK₀pos : ∀ f, (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (pairForm1 (aC S) f (K₀ f)).re)
    (hRhalf : ∀ f, (∀ i z, f i z ∈ G.lie) →
      √(∑ z, a0 S ^ 4 * ∑ i, hs2 (R f i z)) ≤ (1 / 2) * √(∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z)))
    (f : Form1 N (SequenceAverages.N0 S)) (hf : ∀ i z, f i z ∈ G.lie) (hf0 : f ≠ 0) :
    0 < (pairForm1 (aC S) f (K f)).re := by
  classical
  let V := Form1 N (SequenceAverages.N0 S)
  let E := RealTorusForm S hG
  let p (u v : E) := (pairForm1 (aC S) u.val v.val).re
  have hp (u : E) : p u u = ∑ z, a0 S ^ 4 * ∑ i, hs2 (u.val i z) :=
    real_torus_pair_diagonal S u.val u.property
  have ha : 0 < a0 S ^ 4 := pow_pos (a0_pos S) _
  have hp₀ (u : E) : 0 ≤ p u u := by
    rw [hp]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
  have hpDef (u : E) (hu : p u u = 0) : u = 0 := by
    rw [hp] at hu
    apply RealTorusForm.ext
    funext i z
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg ha.le (Finset.sum_nonneg fun i _ => hs2_nonneg (u.val i z)))).mp hu z (Finset.mem_univ z)
    have hs := (mul_eq_zero.mp hz).resolve_left ha.ne'
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hs2_nonneg (u.val i z))).mp hs i (Finset.mem_univ i)
    change u.val i z = 0
    apply eq_zero_of_hs
    rw [CoreLean.hs, hi, Real.sqrt_zero]
  let pre : PreInnerProductSpace.Core ℝ E := {
    inner := p
    conj_inner_symm := fun u v => by
      change p v u = p u v
      exact congrArg Complex.re (pairForm1_symm (aC S) v.val u.val)
    re_inner_nonneg := hp₀
    add_left := fun u v w => by
      change (pairForm1 (aC S) (u.val + v.val) w.val).re = p u w + p v w
      rw [map_add, LinearMap.add_apply, Complex.add_re]
    smul_left := fun u v c => by
      change (pairForm1 (aC S) ((c : ℂ) • u.val) v.val).re = c * p u v
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] }
  let core : InnerProductSpace.Core ℝ E := { pre with definite := hpDef }
  letI : InnerProductSpace.Core ℝ E := core
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore pre
  have hn (u : E) : ‖u‖ = √(∑ z, a0 S ^ 4 * ∑ i, hs2 (u.val i z)) := by
    change √(p u u) = _
    rw [hp]
  let lift (T : Module.End ℂ V)
      (hT : ∀ v : V, (∀ i z, v i z ∈ G.lie) → ∀ i z, T v i z ∈ G.lie) :
      E →ₗ[ℝ] E := {
    toFun := fun u => (show ↥(realTorusForms S hG) from ⟨T u.val, hT u.val u.property⟩)
    map_add' := fun u v => RealTorusForm.ext (T.map_add u.val v.val)
    map_smul' := fun c u => RealTorusForm.ext ((T.restrictScalars ℝ).map_smul c u.val) }
  let Kc := LinearMap.toContinuousLinearMap (lift K hKreal)
  let K₀c := LinearMap.toContinuousLinearMap (lift K₀ hK₀real)
  let Rc := LinearMap.toContinuousLinearMap (lift R hRreal)
  have hSymc : (Kc : E →ₗ[ℝ] E).IsSymmetric := by
    intro u v
    exact congrArg Complex.re (hSym u.val v.val u.property v.property)
  have hFirstc : Kc * (1 - Rc) = K₀c := by
    apply ContinuousLinearMap.ext
    intro u
    apply RealTorusForm.ext
    exact hFirst u.val u.property
  have hPosc (u : E) (hu : u ≠ 0) : 0 < ⟪u, K₀c u⟫_ℝ :=
    hK₀pos u.val u.property (fun he => hu (RealTorusForm.ext he))
  have hRc : ‖Rc‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound Rc (by norm_num : 0 ≤ (1 / 2 : ℝ)) fun u => ?_
    rw [hn, hn]
    exact hRhalf u.val u.property
  let u : E := (show ↥(realTorusForms S hG) from ⟨f, hf⟩)
  have hu : u ≠ 0 := fun he => hf0 (congrArg RealTorusForm.val he)
  exact PropagatorsCor.G_pos_def Kc K₀c Rc hSymc hFirstc hPosc (hRc.trans_lt (by norm_num)) u hu

end

end CoreLean.BlockFormDirichlet
