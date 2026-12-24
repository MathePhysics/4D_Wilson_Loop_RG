module

public import CoreLean.RetainedCriticalCurrentProof
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.ComplexCurrent

@[expose] public section

/-! The complex current of Section 9 on the physical test-field and averaging spaces. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  BlockFormDirichlet LayerBump SFBounds BlockHolonomies ConcretePairing PairConcrete
  SmallFieldBlocks WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer[" S "]" => LBond S → Mat
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" S "," V "]" => Qseq S (fun _ => True) logUnit V

/-- The transported test field regarded as a linear map on layer data. -/
def complexCurrentTestField (S : SeqDom) (U : Cfg[S]) : Layer[S] →ₗ[ℂ] Forms[S] where
  toFun := field S U
  map_add' ν ξ := by
    funext i x
    simp only [field, Pi.add_apply, Ad_add, smul_add, Finset.sum_add_distrib]
  map_smul' a ν := by
    funext i x
    simp only [RingHom.id_apply, field, Pi.smul_apply, Ad_smul]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_comm _ _ _

/-- The complex current is the transpose of the test-field projection
applied to the current of the moved field. -/
def retainedComplexCurrent (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (T : Module.End ℂ Layer[S]) (A : Forms[S]) : Forms[S] :=
  let V := AverageHolo.moveC U (aC S • A)
  let P := QseqStar S (fun _ => True) logUnit V
  let Tt := transpose (pairLB S N) (pairLB S N) (pairLB_nondegenerate S N) T
  let Ft := transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
    (complexCurrentTestField S U)
  piF1 hG Set.univ (P (Tt (Ft (current (aC S) hG V))))

/-- The Section 9 current near a real gauge field. The inverse acts on
complexified Lie data and the estimate uses the weighted physical norms. -/
def RetainedComplexCurrentTheorem (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) : Prop :=
  ∃ r θ C : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ C ∧ r ≤ blockFormPlaquetteThresholdFor hG hGc L hL ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]), LatticeKappa.IsGField G U →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ r →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
      ∃ T : lieCForms S hG → Module.End ℂ Layer[S],
        let F := complexCurrentTestField S U
        let Jhat (A : lieCForms S hG) := retainedComplexCurrent S hG U (T A) A.val
        let good (A : lieCForms S hG) := landauFieldNorm U (fun _ => 1) A.val ≤ r
        (∀ A : lieCForms S hG, good A →
          let V := AverageHolo.moveC U (aC S • A.val)
          (∀ ν : Layer[S], (∀ c, ν c ∈ G.lieC) →
            (∀ c, Q[S,V] (F ν) c ∈ G.lieC) ∧ (∀ c, T A ν c ∈ G.lieC) ∧
            Q[S,V] (F (T A ν)) = ν ∧ T A (Q[S,V] (F ν)) = ν) ∧
          AnalyticAt ℂ Jhat A ∧
          ((∀ δ : Forms[S], (∀ i x, δ i x ∈ G.lieC) → Q[S,V] δ = 0 →
              pairForm1 (aC S) δ (current (aC S) hG V) = 0) →
            Jhat A = current (aC S) hG V)) ∧
        (∀ w : Bp S → ℝ, landauWeightOfRate θ w →
          ∀ A A' : lieCForms S hG, good A → good A' →
            landauValueNorm w (-3) (Jhat A' - Jhat A) ≤
              C * landauFieldNorm U w (A'.val - A.val))

private theorem complexCurrentProjection_mem (S : SeqDom) (hG : G.LieInput)
    (A : Forms[S]) (i : Fin 4) (x : Fine[S]) :
    piF1 hG Set.univ A i x ∈ G.lieC := by
  rw [piF1_apply_mem S hG A (Set.mem_univ x) (Set.mem_univ _)]
  exact proj_mem hG _

private theorem complexCurrentProjection_fix (S : SeqDom) (hG : G.LieInput)
    (A : Forms[S]) (hA : ∀ i x, A i x ∈ G.lieC) : piF1 hG Set.univ A = A := by
  funext i x
  rw [piF1_apply_mem S hG A (Set.mem_univ x) (Set.mem_univ _)]
  exact RelativeAverage.piProj_self hG (hA i x)

/-- The transposed current takes values in the complexified Lie algebra. -/
theorem retainedComplexCurrent_mem (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (T : Module.End ℂ Layer[S]) (A : Forms[S]) (i : Fin 4) (x : Fine[S]) :
    retainedComplexCurrent S hG U T A i x ∈ G.lieC := by
  unfold retainedComplexCurrent
  exact complexCurrentProjection_mem S hG _ i x

/-- The transported tests at the real gauge field preserve the complexified
Lie algebra. -/
theorem complexCurrentTestField_mem (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (hU : LatticeKappa.IsGField G U) (ν : Layer[S]) (hν : ∀ c, ν c ∈ G.lieC)
    (i : Fin 4) (x : Fine[S]) :
    complexCurrentTestField S U ν i x ∈ G.lieC := by
  change (∑ c, (coefficient S c i x : ℂ) • Ad (U.hol (transportPath S c x)) (ν c)) ∈ G.lieC
  refine (G.lieCSubmodule hG).sum_mem fun c _ => (G.lieCSubmodule hG).smul_mem _ ?_
  exact RelativeAverage.Ad_mem_lieC_of_mem G (hU.hol_mem _) (hν c)

/-- The current of the actual complex perturbation takes values in the
complexified Lie algebra. This uses conjugation by the real link and by
the exponential separately, so disconnected real gauge groups are allowed. -/
theorem complexCurrent_moved_mem (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (hU : LatticeKappa.IsGField G U) (A : Forms[S]) (hA : ∀ i x, A i x ∈ G.lieC)
    (i : Fin 4) (x : Fine[S]) :
    current (aC S) hG (AverageHolo.moveC U (aC S • A)) i x ∈ G.lieC := by
  let V := AverageHolo.moveC U (aC S • A)
  let F := curv (aC S) hG V
  let P := G.lieCSubmodule hG
  have hF (i j : Fin 4) (z : Fine[S]) : F i j z ∈ P := P.smul_mem _ (proj_mem hG _)
  change (∑ j, if j ≠ i then Dbw (aC S) V j (F j i) x else 0) ∈ P
  apply P.sum_mem
  intro j _
  by_cases hji : j = i
  · rw [ite_eq_right (not_not_intro hji)]
    exact P.zero_mem
  rw [ite_eq_left hji, Dbw]
  apply P.smul_mem
  apply P.sub_mem _ (hF j i x)
  let z := x - unit (SequenceAverages.N0 S) j
  have hz : -((aC S • A) j z) ∈ P := P.neg_mem (P.smul_mem _ (hA j z))
  change Ad ((expU (Complex.I • (aC S • A) j z) * U j z)⁻¹) (F j i z) ∈ P
  rw [_root_.mul_inv_rev, expU_inv, ← smul_neg, Ad_mul]
  exact RelativeAverage.Ad_mem_lieC_of_mem G (G.carrier.inv_mem (hU j z))
    (GaugeGroup.Ad_expU_mem hG hz (hF j i z))

/-- Testing the transposed current applies the actual test-field projection
to the variation in the physical pairing. -/
theorem retainedComplexCurrent_pair (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (T : Module.End ℂ Layer[S]) (A B : Forms[S]) (hB : ∀ i x, B i x ∈ G.lieC) :
    let V := AverageHolo.moveC U (aC S • A)
    pairForm1 (aC S) (retainedComplexCurrent S hG U T A) B =
      pairForm1 (aC S) (current (aC S) hG V) (complexCurrentTestField S U (T (Q[S,V] B))) := by
  unfold retainedComplexCurrent
  dsimp only
  rw [CriticalSequence.piF1_symm, complexCurrentProjection_fix S hG B hB, QseqStar_spec,
    transpose_spec, transpose_spec]

/-- When the current annihilates the kernel, its transposed test-field
representation equals the current at the complex configuration. -/
theorem retainedComplexCurrent_eq_of_kernel (S : SeqDom) (hG : G.LieInput) (U : Cfg[S])
    (hU : LatticeKappa.IsGField G U) (T : Module.End ℂ Layer[S]) (A : Forms[S]) :
    let V := AverageHolo.moveC U (aC S • A)
    let J := current (aC S) hG V
    (∀ i x, J i x ∈ G.lieC) →
    (∀ B : Forms[S], (∀ i x, B i x ∈ G.lieC) → ∀ c, Q[S,V] B c ∈ G.lieC) →
    (∀ ν : Layer[S], (∀ c, ν c ∈ G.lieC) → ∀ c, T ν c ∈ G.lieC) →
    (∀ ν : Layer[S], (∀ c, ν c ∈ G.lieC) → Q[S,V] (complexCurrentTestField S U (T ν)) = ν) →
    (∀ δ : Forms[S], (∀ i x, δ i x ∈ G.lieC) → Q[S,V] δ = 0 →
      pairForm1 (aC S) δ J = 0) →
    retainedComplexCurrent S hG U T A = J := by
  intro V J hJ hQ hT hRight hcrit
  let K := retainedComplexCurrent S hG U T A
  let F := complexCurrentTestField S U
  let π := piF1 hG (Set.univ : Set Fine[S])
  have hJfix : π J = J := complexCurrentProjection_fix S hG J hJ
  have hKfix : π K = K := by
    apply complexCurrentProjection_fix
    intro i x
    unfold K retainedComplexCurrent
    exact complexCurrentProjection_mem S hG _ i x
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S) (a0_pos S)).1
  intro B
  let C := π B
  have hC (i : Fin 4) (x : Fine[S]) : C i x ∈ G.lieC := complexCurrentProjection_mem S hG B i x
  have hTC (i : Fin 4) (x : Fine[S]) : F (T (Q[S,V] C)) i x ∈ G.lieC :=
    complexCurrentTestField_mem S hG U hU _ (hT _ (hQ C hC)) i x
  have hd (i : Fin 4) (x : Fine[S]) : (C - F (T (Q[S,V] C))) i x ∈ G.lieC :=
    (G.lieCSubmodule hG).sub_mem (hC i x) (hTC i x)
  have hzero : Q[S,V] (C - F (T (Q[S,V] C))) = 0 := by
    rw [map_sub, hRight _ (hQ C hC), sub_self]
  have htest := hcrit _ hd hzero
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at htest
  have hpair : pairForm1 (aC S) K C = pairForm1 (aC S) J C := by
    rw [retainedComplexCurrent_pair S hG U T A C hC]
    rw [pairForm1_symm (aC S) J (F (T (Q[S,V] C))), ← htest, pairForm1_symm (aC S) C J]
  have hKpair : pairForm1 (aC S) K B = pairForm1 (aC S) K C := by
    calc
      _ = pairForm1 (aC S) (π K) B := by rw [hKfix]
      _ = _ := CriticalSequence.piF1_symm hG Set.univ (aC S) K B
  have hJpair : pairForm1 (aC S) J B = pairForm1 (aC S) J C := by
    calc
      _ = pairForm1 (aC S) (π J) B := by rw [hJfix]
      _ = _ := CriticalSequence.piF1_symm hG Set.univ (aC S) J B
  rw [map_sub, LinearMap.sub_apply, hKpair, hJpair, hpair, sub_self]

end

end CoreLean.RetainedVariational
