import CoreLean.RetainedLandauDivergence

/-! The vertex for a retained divergence-form pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds
  PairConcrete ConcretePairing CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

private theorem retainedScalarBrk_fixed {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site (SequenceAverages.N0 S))) (ψ lam : Scalars)
    (hlam : piF0 hG D lam = lam) (hψ : ∀ x, ψ x ∈ G.lieC) :
    piF0 hG D (fun x => brk (ψ x) (lam x)) = fun x => brk (ψ x) (lam x) := by
  funext x
  have hl := congrFun hlam x
  change D.indicator (fun z => piProj hG (lam z)) x = lam x at hl
  change D.indicator (fun z => piProj hG (brk (ψ z) (lam z))) x = _
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx] at hl ⊢
    exact RelativeAverage.piProj_self hG
      (GaugeGroup.commutator_mem_lieC hG (hψ x) (hl ▸ proj_mem hG (lam x)))
  · rw [Set.indicator_of_notMem hx] at hl ⊢
    rw [← hl]
    simp [brk]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
-- Pair the two checked vertex identities with the actual supported gauge solution.
/-- The divergence-form vertex on the supported Dirichlet domain. -/
theorem dirichletDeltaPi_divergence_vertex {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hQ : ∀ f : Scalars, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f)
    (K : TwoForms) (hK : ∀ μ ν x, K ν μ x = -K μ ν x)
    (ψ : Scalars) (hψ : ∀ x, ψ x ∈ G.lieC) (p : Forms)
    (hJ : d.J = landauDivergenceCurrent d.U K ψ p) (A : Forms) :
    let lam := dirichletGaugeFunction S hG d A
    dirichletDeltaPi S hG d A =
      Ds2 (aC S) d.U (fun ν μ x => Complex.I • brk (K ν μ x) (lam x)) +
      D0L (aC S) d.U (landauDivergencePsi hG d K ψ p A) +
      (1 / 2 : ℂ) • mTilde (aC S) d.U K ψ p d.J lam := by
  intro lam
  let a := aC S
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
  let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
  let L := dirichletGaugeFunction S hG d
  let grad := D0L a d.U
  let div := Ds1L a d.U
  let w : Scalars := fun x => brk (ψ x) (lam x)
  let k := k0V a d.U A lam K ψ p + div (kV a d.U A lam K ψ p)
  let raw := currentVertexSource S d A lam
  let m := mTilde a d.U K ψ p d.J lam
  let T := Ds2 a d.U (fun ν μ x => Complex.I • brk (K ν μ x) (lam x))
  have hw : piF0 hG d.ΩD w = w :=
    retainedScalarBrk_fixed hG d.ΩD ψ lam (dirichletGaugeFunction_supported hG d A) hψ
  have hRw : R w = w - P w := by
    change piF0 hG d.ΩD w - P w = _
    rw [hw]
  have hL (B : Forms) : piF0 hG d.ΩD (Lap a d.U (L B)) = R (div B) :=
    dirichletGaugeFunction_compressed_lap hG d hK0 hKD hQ B
  have hPairLap (B : Forms) :
      pairForm0 a (Lap a d.U (L B)) w = pairForm0 a (R (div B)) w := by
    calc
      _ = pairForm0 a (Lap a d.U (L B)) (piF0 hG d.ΩD w) := by rw [hw]
      _ = pairForm0 a (piF0 hG d.ΩD (Lap a d.U (L B))) w := (piF0_symm hG d.ΩD a _ _).symm
      _ = _ := by rw [hL]
  have hMove (B : Forms) (f : Scalars) : pairForm0 a (L B) f =
      pairForm1 a B (grad (R (F f))) := by
    change pairForm0 a (F (R (div B))) f = _
    rw [Gp_symm S hG d hK0, RsD_symm S hG d hK0 hKD, pairForm0_symm,
      ← D0L_transpose, pairForm1_symm]
  have hMoveLap (B : Forms) : pairForm0 a (R (div B)) w = pairForm1 a B (grad (R w)) := by
    rw [RsD_symm S hG d hK0 hKD, pairForm0_symm, ← D0L_transpose, pairForm1_symm]
  have hXi (B : Forms) : pairForm1 a (XiW a d.U A (L B) lam) d.J = pairForm0 a (L B) raw := by
    let k₀ : Scalars := fun x => ∑ i, brk (Xv a d.U A lam i x) (d.J i x)
    let k₁ : Forms := fun i x => brk (Yv a A lam i x) (d.J i x)
    have hDeriv : (∑ i, pair0 a (Dfw a d.U i (L B)) (k₁ i)) =
        pairForm0 a (L B) (Ds1L a d.U k₁) := by
      rw [← D0L_transpose, pairForm1_apply']
      rfl
    rw [pairForm1_apply, pair_XiW]
    change pair0 a (L B) k₀ + (∑ i, pair0 a (Dfw a d.U i (L B)) (k₁ i)) = _
    rw [hDeriv, ← wpair_form0, ← map_add]
    rfl
  have hWeak (B : Forms) : pairForm0 a (L B) raw =
      -Complex.I * pairForm0 a (R (div B)) w + pairForm0 a (L B) k := by
    have hDeriv : (∑ i, pair0 a (Dfw a d.U i (L B)) (kV a d.U A lam K ψ p i)) =
        pairForm0 a (L B) (div (kV a d.U A lam K ψ p)) := by
      rw [← D0L_transpose, pairForm1_apply']
      rfl
    have h := vertex_weak a (aC_ne S) d.U A (L B) lam K hK ψ p
    change pair1 a (XiW a d.U A (L B) lam) (landauDivergenceCurrent d.U K ψ p) = _ at h
    rw [← pairForm1_apply, ← hJ, hXi B, hDeriv] at h
    change pairForm0 a (L B) raw =
      -Complex.I * pairForm0 a (Lap a d.U (L B)) w +
        pairForm0 a (L B) (k0V a d.U A lam K ψ p) +
        pairForm0 a (L B) (div (kV a d.U A lam K ψ p)) at h
    rw [hPairLap, add_assoc, ← map_add] at h
    exact h
  have hM : mVert a d.U d.J lam = (2 : ℂ) • T + grad ((2 * Complex.I) • w) + m := by
    have hScale : Ds2 a d.U (fun ν μ x => (2 * Complex.I) • brk (K ν μ x) (lam x)) =
        (2 : ℂ) • T := by
      dsimp only [T]
      rw [← Ds2_smul]
      congr 1
      funext ν μ x
      exact (smul_smul (2 : ℂ) Complex.I _).symm
    have hm : m = mTilde a d.U K ψ p (landauDivergenceCurrent d.U K ψ p) lam :=
      congrArg (fun J => mTilde a d.U K ψ p J lam) hJ
    rw [hm, hJ, landauDivergenceCurrent, mVert_decomp a (aC_ne S), hScale]
    rfl
  have hTwice : (2 : ℂ) • dirichletDeltaPi S hG d A =
      mVert a d.U d.J lam + grad (-Complex.I • R w + R (F k)) := by
    apply sub_eq_zero.mp
    apply (pairForm1_nondegenerate (a0_pos S)).2
    intro B
    rw [map_sub, sub_eq_zero, dirichletDeltaPi_current_vertex S hG d hK0 hKD A]
    change pairForm1 a B (mVert a d.U d.J lam + grad (R (F raw))) = _
    rw [map_add, map_add, ← hMove, hWeak, hMoveLap, hMove]
    simp only [map_add, map_smul, smul_eq_mul]
    rfl
  have hHalf : dirichletDeltaPi S hG d A =
      (1 / 2 : ℂ) • (mVert a d.U d.J lam + grad (-Complex.I • R w + R (F k))) := by
    rw [← hTwice, smul_smul]
    norm_num
  rw [hHalf, hM, hRw]
  change (1 / 2 : ℂ) • ((2 : ℂ) • T + grad ((2 * Complex.I) • w) + m +
    grad (-Complex.I • (w - P w) + R (F k))) =
    T + grad ((Complex.I / 2) • w + (Complex.I / 2) • P w + (1 / 2 : ℂ) • R (F k)) +
      (1 / 2 : ℂ) • m
  simp only [map_add, map_smul, map_sub, smul_add, smul_sub]
  module

end

end CoreLean.WalkLocal
