import CoreLean.RetainedVertexStatement
import CoreLean.RetainedLandauDivergenceLap

/-! The divergence identity with the compressed Laplacian replaced by its physical source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds PairConcrete SequenceSymmetry
  CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)

/-- The value coefficient with the scalar Laplacian in the gauge equation
already replaced by its supported source. -/
def retainedVertexKzero (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam lap : Scalars) : Scalars := fun x =>
  k0K (aC S) V A lam K x +
    brk ((2 * Complex.I) • Ds1L (aC S) V A x - Complex.I • lap x) (ψ x) +
      ∑ i, brk (Xv (aC S) V A lam i x) (p i x)

/-- The abstract value coefficient at a scalar gauge function, before
using its equation. -/
theorem retainedVertexKzero_lap (V : Config N (SequenceAverages.N0 S))
    (K : TwoForms) (ψ : Scalars) (p A : Forms) (lam : Scalars) :
    retainedVertexKzero V K ψ p A lam (Lap (aC S) V lam) = k0V (aC S) V A lam K ψ p := by
  funext x
  have h : k0psi (aC S) V A lam ψ x =
      brk ((2 * Complex.I) • Ds1L (aC S) V A x - Complex.I • Lap (aC S) V lam x) (ψ x) := by
    unfold k0psi
    rw [← brk_sum_left']
    congr 1
    have hX (i : Fin 4) : Dbw (aC S) V i (Xv (aC S) V A lam i) x =
        (2 * Complex.I) • Dbw (aC S) V i (A i) x -
          Complex.I • Dbw (aC S) V i (Dfw (aC S) V i lam) x := by
      simp only [Xv, Dbw, Ad_sub, Ad_smul, smul_sub, smul_smul]
      module
    simp only [hX, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rfl
  simp only [retainedVertexKzero, k0V, h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
-- A change to the value coefficient off the domain is absorbed by the scalar inverse.
/-- The exact physical divergence identity with the local coefficients. -/
theorem retained_vertex_identity {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (hK0 : UnitG' S hG d) (hKD : UnitMD S hG d)
    (hQ : ∀ f : Scalars, piF0 hG d.ΩD f = f →
      piB S hG d.ΩD (Qpseq S d.inN d.log d.U f) = Qpseq S d.inN d.log d.U f)
    (hU : ∀ i x, d.U i x ∈ G.complexified)
    (K : TwoForms) (hK : ∀ i j x, K j i x = -K i j x) (ψ : Scalars)
    (hψ : ∀ x, ψ x ∈ G.lieC) (p A : Forms) :
    let J := landauDivergenceCurrent d.U K ψ p
    let δ := {d with J := J}
    let lam := dirichletGaugeFunction S hG d A
    let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
    let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
    let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
    let lap := R (Ds1L (aC S) d.U A)
    let w : Scalars := fun x => brk (ψ x) (lam x)
    let k₀ := retainedVertexKzero d.U K ψ p A lam lap
    let k := kV (aC S) d.U A lam K ψ p
    let ψs := (Complex.I / 2) • w + (Complex.I / 2) • P w +
      (1 / 2 : ℂ) • R (F (k₀ + Ds1L (aC S) d.U k))
    dirichletDeltaPi S hG δ A =
      Ds2 (aC S) d.U (fun i j x => Complex.I • brk (K i j x) (lam x)) +
        D0L (aC S) d.U ψs + (1 / 2 : ℂ) • mTilde (aC S) d.U K ψ p J lam := by
  intro J δ lam R P F lap w k₀ k ψs
  have h := dirichletDeltaPi_divergence_vertex hG δ hK0 hKD hQ K hK ψ hψ p rfl A
  let k₀' := k0V (aC S) d.U A lam K ψ p
  let C := piF0 hG d.ΩD
  have hk : C k₀' = C k₀ := by
    funext x
    change d.ΩD.indicator (fun y => piProj hG (k₀' y)) x =
      d.ΩD.indicator (fun y => piProj hG (k₀ y)) x
    by_cases hx : x ∈ d.ΩD
    · simp only [Set.indicator_of_mem hx]
      congr 1
      have he := congrFun (retainedVertexKzero_lap d.U K ψ p A lam) x
      change retainedVertexKzero d.U K ψ p A lam (Lap (aC S) d.U lam) x = k₀' x at he
      rw [← he]
      simp only [k₀, retainedVertexKzero]
      rw [dirichletGaugeFunction_lap_on_domain hG d hK0 hKD hQ hU A x hx]
    · simp only [Set.indicator_of_notMem hx]
  have hF (f : Scalars) : F (C f) = F f :=
    cinv_P (T := DeltaP S d.inN d.log d.U d.aa) (piF0_idem hG d.ΩD) f
  have hF' : F (k₀' + Ds1L (aC S) d.U k) = F (k₀ + Ds1L (aC S) d.U k) := by
    rw [← hF (k₀' + Ds1L (aC S) d.U k), ← hF (k₀ + Ds1L (aC S) d.U k), map_add C, map_add C, hk]
  rw [h]
  have hψs : landauDivergencePsi hG δ K ψ p A = ψs := by
    change (Complex.I / 2) • w + (Complex.I / 2) • P w +
      (1 / 2 : ℂ) • R (F (k₀' + Ds1L (aC S) d.U k)) = _
    rw [hF']
  rw [hψs]
  rfl

end

end CoreLean.WalkLocal
