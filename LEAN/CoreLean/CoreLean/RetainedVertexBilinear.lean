import CoreLean.RetainedVertexNormalForm
import CoreLean.SFLocalSetup

/-! Bilinear dependence of the physical vertex coefficients. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SFBounds Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "Sources" => (TwoForms × Scalars × Forms)
local notation "Coefficient" => Sources →ₗ[ℂ] Forms →ₗ[ℂ] Mat
local notation "a" => aC S
local notation "ad" => SFLocal.AdL

private def brk₂ : Mat →ₗ[ℂ] Mat →ₗ[ℂ] Mat :=
  LinearMap.mk₂ ℂ brk brk_add_left brk_smul_left brk_add_right brk_smul_right

private abbrev leftBrk (s : Sources →ₗ[ℂ] Mat) (f : Forms →ₗ[ℂ] Mat) : Coefficient :=
  (brk₂ (N := N)).compl₁₂ s f

private abbrev rightBrk (f : Forms →ₗ[ℂ] Mat) (s : Sources →ₗ[ℂ] Mat) : Coefficient :=
  (brk₂ (N := N)).flip.compl₁₂ s f

private def sourceAt (u : RetainedVertexInputKind) (i j : Fin 4) (x : Fine) : Sources →ₗ[ℂ] Mat where
  toFun q := retainedVertexInput q.1 q.2.1 q.2.2 u i j x
  map_add' q q' := by cases u <;> rfl
  map_smul' t q := by cases u <;> rfl

private theorem vertex_add_fw (V : Config N (SequenceAverages.N0 S)) (i : Fin 4)
    (f g : Scalars) (x : Fine) : Dfw a V i (f + g) x = Dfw a V i f x + Dfw a V i g x :=
  Dfw_add'' a V i f g x

private theorem vertex_smul_fw (V : Config N (SequenceAverages.N0 S)) (i : Fin 4)
    (t : ℂ) (f : Scalars) (x : Fine) : Dfw a V i (t • f) x = t • Dfw a V i f x :=
  Dfw_smul' a V i t f x

private def fieldAt {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (v : RetainedVertexFieldKind) (i j : Fin 4) (x : Fine) : Forms →ₗ[ℂ] Mat where
  toFun A := retainedVertexField d.U A (dirichletGaugeFunction S hG d A)
    (RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L a d.U A)) v i j x
  map_add' A B := by
    cases v <;> simp only [retainedVertexField, map_add, Pi.add_apply, smul_add, vertex_add_fw]
  map_smul' t A := by
    cases v <;> simp only [retainedVertexField, map_smul, Pi.smul_apply, vertex_smul_fw, smul_comm a t, RingHom.id_apply]

private def curvatureAt {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (i j : Fin 4) (x : Fine) : Forms →ₗ[ℂ] Mat where
  toFun A := D1 a d.U (D0L a d.U (dirichletGaugeFunction S hG d A)) i j x
  map_add' A B := by simp only [map_add, D1_add]
  map_smul' t A := by simp only [map_smul, D1_smul, RingHom.id_apply]

private def kappaAt (V : Config N (SequenceAverages.N0 S)) (i j : Fin 4) (x : Fine) : Mat →ₗ[ℂ] Mat :=
  let z := x - unit _ i - unit _ j
  (a ^ 2)⁻¹ • (ad (V j z * V i (z + unit _ j))⁻¹ ∘ₗ (ad (plaq V i j z)⁻¹ - LinearMap.id))

private def vertexVector {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (i : Fin 4) (x : Fine) : Coefficient :=
  let z := x + unit _ i
  let L := fieldAt hG d
  let D := L .gaugeDiff i 0 x
  I • (leftBrk (sourceAt .vector i 0 x) (L .gauge 0 0 x) +
    leftBrk (sourceAt .vector i 0 x) (ad (d.U i x) ∘ₗ L .gauge 0 0 z) +
    (∑ j, if j ≠ i then
      let y := x - unit _ j
      let W := ad (d.U j y)⁻¹
      let K := W ∘ₗ sourceAt .tensor j i y
      (2 : ℂ) • leftBrk K (W ∘ₗ L .gaugeDiff j 0 y) +
        leftBrk K D - leftBrk (sourceAt .tensor j i x) D else 0) -
    leftBrk (ad (d.U i x) ∘ₗ sourceAt .potential 0 0 z) D -
    leftBrk (sourceAt .potential 0 0 x) D)

private def vertexGradient {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (i : Fin 4) (x : Fine) : Coefficient :=
  let z := x + unit _ i
  let L := fieldAt hG d
  let A := L .field i 0 x
  (∑ j, if i ≠ j then
    rightBrk (ad (d.U i x) ∘ₗ ((2 * I) • L .field j 0 z - I • L .gaugeDiff j 0 z))
      (sourceAt .tensor i j x) else 0) +
  (∑ j, if j ≠ i then
    let y := x - unit _ j
    let W := ad (d.U j y)⁻¹
    let K := W ∘ₗ sourceAt .tensor j i y
    I • (rightBrk A K + rightBrk (W ∘ₗ L .gaugeDiff j 0 y) K -
      rightBrk A (sourceAt .tensor j i x)) else 0) +
  I • (leftBrk (sourceAt .potential 0 0 x) A +
    leftBrk (ad (d.U i x) ∘ₗ sourceAt .potential 0 0 z) A) +
  rightBrk ((I * a) • A + I • L .gauge 0 0 x) (sourceAt .vector i 0 x)

private def vertexValue {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (x : Fine) : Coefficient :=
  let L := fieldAt hG d
  (∑ i, ∑ j, if i ≠ j then
    let z := x - unit _ i - unit _ j
    let K := sourceAt .tensor i j x
    rightBrk ((2 * I) • L .fieldDiff i j x) K +
      (1 / 2 : ℂ) • rightBrk (-I • curvatureAt hG d i j x) K +
      (1 / 2 : ℂ) • (rightBrk (I • L .gauge 0 0 z) (sourceAt .tensor i j z)).compr₂
        (kappaAt d.U i j x) else 0) +
  rightBrk ((2 * I) • ((LinearMap.proj x) ∘ₗ Ds1L a d.U) - I • L .remainder 0 0 x)
    (sourceAt .potential 0 0 x) +
  ∑ i, rightBrk ((2 * I) • L .field i 0 x - I • L .gaugeDiff i 0 x) (sourceAt .vector i 0 x)

/-- The physical vertex coefficients as a complex bilinear map. -/
def retainedVertexBilinear {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N) :
    Sources →ₗ[ℂ] Forms →ₗ[ℂ] (Forms × Scalars × Forms) :=
  LinearMap.mk₂ ℂ
    (fun q A => (fun i x => vertexVector hG d i x q A,
      fun x => vertexValue hG d x q A, fun i x => vertexGradient hG d i x q A))
    (by
      intro q q' A
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
      all_goals simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply])
    (by
      intro t q A
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
      all_goals simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] <;> rfl)
    (by
      intro q A B
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
      all_goals simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply])
    (by
      intro t q A
      refine Prod.ext (funext fun i => funext fun x => ?_)
        (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
      all_goals simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] <;> rfl)

private theorem vertex_eval_if (P : Prop) [Decidable P] (B : Coefficient) (q : Sources) (A : Forms) :
    (if P then B else 0) q A = if P then B q A else 0 := by split_ifs <;> rfl

theorem retainedVertexBilinear_apply {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)
    (K : TwoForms) (ψ : Scalars) (p A : Forms) :
    let lam := dirichletGaugeFunction S hG d A
    let lap := RsD S hG d.inN d.log d.U d.aa d.ΩD (Ds1L a d.U A)
    retainedVertexBilinear hG d (K, ψ, p) A =
      (mTilde a d.U K ψ p (landauDivergenceCurrent d.U K ψ p) lam,
        retainedVertexKzero d.U K ψ p A lam lap, kV a d.U A lam K ψ p) := by
  intro lam lap
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun i => funext fun x => ?_))
  · change vertexVector hG d i x (K, ψ, p) A =
      mTilde a d.U K ψ p (landauDivergenceCurrent d.U K ψ p) lam i x
    rw [retained_vertex_mTilde]
    simp only [vertexVector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.sum_apply, vertex_eval_if]
    rfl
  · change vertexValue hG d x (K, ψ, p) A = retainedVertexKzero d.U K ψ p A lam lap x
    simp only [vertexValue, retainedVertexKzero, k0K, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, vertex_eval_if, Xv, LinearMap.compr₂_apply]
    rfl
  · change vertexGradient hG d i x (K, ψ, p) A = kV a d.U A lam K ψ p i x
    rw [kV, retained_vertex_kK1, retained_vertex_kK2, retained_vertex_kpsi]
    simp only [vertexGradient, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.sum_apply, vertex_eval_if]
    rfl

end

end CoreLean.WalkLocal
