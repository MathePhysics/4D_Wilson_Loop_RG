import CoreLean.PairDirichletMinimiser

/-! Physical right inverses, symmetry and positivity of the retained layer response. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SequenceIndex ConcretePairing
  PairConcrete SFBounds SequenceSymmetry CompressedInverse BlockFormDirichlet
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" V "]" => Qseq S (fun _ => True) logM V
local notation "Qs[" V "]" => QseqStar S (fun _ => True) logM V
set_option quotPrecheck false in
local notation "LayerUnit[" hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The physical layer average of the supported lift equals its data. -/
theorem retained_landau_layer_rightInverse {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hY : LayerUnit[hG,ΩD,V,F])
    (hLie : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) (F A) = F A)
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Q[V] A c.val ∈ G.lieC)
    (ν : retainedLayerBonds S ΩD → Mat) (hν : ∀ c, ν c ∈ G.lieC)
    (c : retainedLayerBonds S ΩD) :
    Q[V] (F (Qs[V] (retainedLayerInverseL hG ΩD V F (extendLayerData S ν)))) c.val = ν c := by
  let μ := retainedLayerInverseL hG ΩD V F (extendLayerData S ν)
  have hRet : (fun b : retainedLayerBonds S ΩD => extendLayerData S ν b.val) = ν := by
    funext b
    simp [extendLayerData, b.property]
  have hμ : μ = extendLayerData S (retainedLayerGreenSolve hG V F ν) := by
    funext w
    dsimp only [μ]
    rw [retainedLayerInverseL_apply, hRet]
  have hp := retainedLayerGreenSolve_projected hG V F ν hY c
  rw [← hμ] at hp
  rwa [RelativeAverage.piProj_self hG (hQ _ (hLie _) c), RelativeAverage.piProj_self hG (hν c)] at hp

omit [NeZero N] in
/-- The layer response inherits the fine Green symmetry in the physical pairing. -/
theorem retained_landau_layer_symm
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms)
    (hSym : ∀ A B, pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B))
    (ν η : retainedLayerBonds S ΩD → Mat) :
    let Y := Q[V] ∘ₗ F ∘ₗ Qs[V]
    pairLB S N (Y (extendLayerData S ν)) (extendLayerData S η) =
      pairLB S N (extendLayerData S ν) (Y (extendLayerData S η)) := by
  intro Y
  let u := extendLayerData S ν
  let v := extendLayerData S η
  calc
    _ = pairLB S N v (Q[V] (F (Qs[V] u))) := pairLB_symm S N _ _
    _ = pairForm1 (aC S) (Qs[V] v) (F (Qs[V] u)) := (QseqStar_spec S _ _ V _ _).symm
    _ = pairForm1 (aC S) (F (Qs[V] u)) (Qs[V] v) := pairForm1_symm _ _ _
    _ = pairForm1 (aC S) (Qs[V] u) (F (Qs[V] v)) := hSym _ _
    _ = _ := QseqStar_spec S _ _ V _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Invertibility of the scaled layer block gives injectivity of the
physical layer-to-fine Green response on retained complex Lie data. -/
theorem retained_landau_layer_source_ne_zero {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hY : LayerUnit[hG,ΩD,V,F])
    (ν : retainedLayerBonds S ΩD → Mat) (hν : ∀ c, ν c ∈ G.lieC) (hne : ν ≠ 0) :
    F (Qs[V] (extendLayerData S ν)) ≠ 0 := by
  classical
  let K := retainedLayerGreenKernel hG V F (ΩD := ΩD)
  let Kₗ := kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) K
  let μ : L2 (retainedLayerBonds S ΩD) (lieCE hG) := WithLp.toLp 2 fun c =>
    ⟨flat (((c.val.ac ^ 3 : ℝ) : ℂ) • ν c),
      (mem_lieCE hG).mpr ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hν c))⟩
  have hu : retainedLayerUnscale hG μ = ν := by
    funext c
    change (((c.val.ac ^ 3)⁻¹ : ℝ) : ℂ) •
      flat.symm (flat (((c.val.ac ^ 3 : ℝ) : ℂ) • ν c)) = ν c
    rw [LinearEquiv.symm_apply_apply, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero _ c.val.ac_pos.ne'), Complex.ofReal_one, one_smul]
  intro hz
  have hK : Kₗ μ = Kₗ 0 := by
    rw [map_zero]
    apply PiLp.ext
    intro c
    change (kerApply K μ).ofLp c = 0
    rw [retainedLayerGreenKernel_apply, hu, hz, map_zero, Pi.zero_apply, smul_zero, map_zero]
  have hk : LinearMap.ker Kₗ = ⊥ := by
    rw [← LinearMap.isUnit_iff_ker_eq_bot]
    exact hY
  have hμ : μ = 0 := (LinearMap.ker_eq_bot.mp hk) hK
  exact hne (by rw [← hu]; change retainedLayerUnscaleL hG μ = 0; rw [hμ, map_zero])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- A real supported positive precision has a positive real supported inverse. -/
theorem retained_landau_fine_inverse_positive {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site (SequenceAverages.N0 S))) (T : Module.End ℂ Forms) :
    let P := piF1 hG D
    let F := cinv P T
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    IsUnit (ckern P T) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → ∀ i x, F A i x ∈ G.lie) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B A (T A)).re) →
    ∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B (F A) A).re := by
  intro P F B hT hReal hPos A hA ha hne
  have hP := piF1_idem hG D
  have hf : P (F A) = F A := P_cinv (T := T) hP A
  have htf : P (T (F A)) = A := (P_T_cinv hP hT A).trans hA
  have hfn : F A ≠ 0 := by
    intro hz
    rw [hz, map_zero T, map_zero P] at htf
    exact hne htf.symm
  have hPair : B (F A) (T (F A)) = B (F A) A := by
    calc
      _ = B (P (F A)) (T (F A)) := by rw [hf]
      _ = B (F A) (P (T (F A))) := CriticalSequence.piF1_symm hG D (aC S) _ _
      _ = _ := by rw [htf]
  exact hPair ▸ hPos (F A) hf (hReal A hA ha) hfn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- The physical layer block is strictly positive on nonzero real retained data. -/
theorem retained_landau_layer_positive {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (hY : LayerUnit[hG,ΩD,V,F]) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    (∀ A : Forms, P (F A) = F A) → (∀ A : Forms, F (P A) = F A) →
    (∀ A : Forms, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B (F A) A).re) →
    (∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ i x, (P (Qs[V] (extendLayerData S ν))) i x ∈ G.lie) →
    ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) → ν ≠ 0 →
      0 < (pairLB S N (Q[V] (F (Qs[V] (extendLayerData S ν)))) (extendLayerData S ν)).re := by
  intro D P B hFP hPF hPos hQs ν hν hNe
  let f := Qs[V] (extendLayerData S ν)
  have hf : P f ≠ 0 := by
    intro hz
    apply retained_landau_layer_source_ne_zero hG ΩD V F hY ν
      (fun c => GaugeGroup.lie_subset_lieC (hν c)) hNe
    change F f = 0
    rw [← hPF f, hz, map_zero]
  have hEq : pairLB S N (Q[V] (F f)) (extendLayerData S ν) = B (F (P f)) (P f) := by
    calc
      _ = pairLB S N (extendLayerData S ν) (Q[V] (F f)) := pairLB_symm S N _ _
      _ = B f (F f) := (QseqStar_spec S _ _ V _ _).symm
      _ = B f (P (F f)) := by rw [hFP]
      _ = B (P f) (F f) := (CriticalSequence.piF1_symm hG D (aC S) f (F f)).symm
      _ = B (F (P f)) (P f) := by rw [hPF f]; exact pairForm1_symm _ _ _
  rw [hEq]
  exact hPos (P f) (piF1_idem hG D f) (hQs ν hν) hf

end

end CoreLean.WalkLocal
