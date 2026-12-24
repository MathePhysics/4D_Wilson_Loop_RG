module

public import CoreLean.RetainedUnitForm

@[expose] public section

/-! # `thm:unit-lattice`(i), step 2: the first term at the background (A6 of `SECTION10_PLAN.md`) -/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices MultiscaleAverages RetainedGauge SequenceAverages SequenceIndex BlockPaths AverageHolo
open CompressedInverse SequenceOperators ConcretePairing

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The split of `Δ_𝖺`** at a configuration `U`: `⟨u, Δ_𝖺v⟩ = ⟨u, Δ(U)v⟩ + ⟨RD^*v, D^*u⟩ + ⟨𝖺Qv, Qu⟩`. -/
lemma DeltaAD_split (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (u v : Form1 N (SequenceAverages.N0 S)) :
    ConcretePairing.pairForm1 (PairConcrete.aC S) u
      (SFBounds.DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S) v) =
      ConcretePairing.pairForm1 (PairConcrete.aC S) u
          (CoreLean.hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG (PairConcrete.aC_ne S) U v) +
        SequenceOperators.pairForm0 (PairConcrete.aC S)
          (SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
            (SequenceOperators.Ds1L (PairConcrete.aC S) U v))
          (SequenceOperators.Ds1L (PairConcrete.aC S) U u) +
        SequenceIndex.pairLB S N (ConcretePairing.mulW
          (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
          (Qseq S (fun _ => True) logM U v)) (Qseq S (fun _ => True) logM U u) := by
  simp only [SFBounds.DeltaAD, LinearMap.add_apply, map_add]
  have h2 := SequenceOperators.D0L_transpose (PairConcrete.aC S) U
    (SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) U v)) u
  rw [ConcretePairing.pairForm1_symm] at h2
  have h3 := QseqStar_spec S (fun _ => True) logM U
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM U v)) u
  rw [ConcretePairing.pairForm1_symm] at h3
  simp only [LinearMap.comp_apply, SequenceAverages.constraintOp]
  rw [h2]
  change _ + ConcretePairing.pairForm1 (PairConcrete.aC S) u (QseqStar S (fun _ => True) logM U
    (ConcretePairing.mulW (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
      (Qseq S (fun _ => True) logM U v))) = _
  rw [h3]


/-- **Step 2a of `thm:unit-lattice`(i), the first term at a pair**: with `A = H₁μ`, if `A` has values in `𝔤`,
`QA = μ` on the retained bonds, `μ` vanishes off them, and the remainder `RD^*A` is Hermitian, then
`re⟨A, (Δ(U) − Δ'_π − Δ^{(2)}_π)A⟩ ≤ re(⟨μ, (QG₁Q^*)^{-1}μ⟩ − ⟨μ, 𝖺μ⟩)`. -/
theorem first_bound_at (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD U)
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (WalkLocal.dirichletG1Operator hG ΩD U J)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U (WalkLocal.dirichletG1 hG ΩD U J) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0)
    (hQA : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U (WalkLocal.dirichletH1 hG ΩD U J μ) c = μ c)
    (hQH : ∀ c, (Qseq S (fun _ => True) logM U (WalkLocal.dirichletH1 hG ΩD U J μ) c)ᴴ =
      Qseq S (fun _ => True) logM U (WalkLocal.dirichletH1 hG ΩD U J μ) c)
    (hRH : ∀ x, (SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) U (WalkLocal.dirichletH1 hG ΩD U J μ)) x)ᴴ =
      SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) U (WalkLocal.dirichletH1 hG ΩD U J μ)) x) :
    (ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletH1 hG ΩD U J μ)
        (CoreLean.hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG (PairConcrete.aC_ne S) U
            (WalkLocal.dirichletH1 hG ΩD U J μ) -
          (PairConcrete.dirichletDeltaPi S hG ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩
              (WalkLocal.dirichletH1 hG ΩD U J μ) +
            WalkLocal.dirichletDelta2pi hG ΩD U J (WalkLocal.dirichletH1 hG ΩD U J μ)))).re ≤
      (SequenceIndex.pairLB S N μ (WalkLocal.retainedLayerInverseL hG ΩD U (WalkLocal.dirichletG1 hG ΩD U J) μ) -
        SequenceIndex.pairLB S N μ (ConcretePairing.mulW
          (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re := by
  classical
  let d : PairConcrete.Data S N := ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩
  set A := WalkLocal.dirichletH1 hG ΩD U J μ with hA
  have h1 := unit_first_term hG S ΩD U J hK hL μ
  rw [h1]
  dsimp only [WalkLocal.dirichletG1Operator]
  rw [← hA]
  rw [LinearMap.sub_apply]
  conv_rhs => rw [map_sub, DeltaAD_split hG S ΩD U A A]
  -- the term of `R` is nonnegative
  set g := SequenceOperators.Ds1L (PairConcrete.aC S) U A with hg
  set Rg := SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) g with hRg
  have hidem : SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) Rg = Rg :=
    Rop_idem (piF0_idem hG _) (P_cinv (piF0_idem hG _)) (cinv_P (piF0_idem hG _)) (SFBounds.piB_idem S hG _)
      hInv.2.1 g
  have hsym := SFBounds.RsD_symm S hG d hInv.1 hInv.2.1 Rg g
  have hR : 0 ≤ (SequenceOperators.pairForm0 (PairConcrete.aC S) Rg g).re := by
    have e : SequenceOperators.pairForm0 (PairConcrete.aC S) Rg g =
        SequenceOperators.pairForm0 (PairConcrete.aC S) Rg Rg :=
      (congrArg (fun x => SequenceOperators.pairForm0 (PairConcrete.aC S) x g) hidem.symm).trans hsym
    rw [e]
    have e2 : SequenceOperators.pairForm0 (N := N) (n := SequenceAverages.N0 S) (PairConcrete.aC S) =
        ConcretePairing.wpair (fun _ => (((SequenceAverages.a0 S) ^ 4 : ℝ) : ℂ)) := by
      rw [SequenceOperators.pairForm0]; congr 1; funext; push_cast; rfl
    rw [e2]
    exact wpair_self_re_nonneg _ (fun _ => by have := SequenceAverages.a0_pos S; positivity) _ hRH
  -- the constraint terms
  have hc1 := pairLB_mulW_re S _ _ hQH rfl
  have hc2 : (SequenceIndex.pairLB S N μ (ConcretePairing.mulW
      (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re = ∑ c, c.ac ^ 2 * hs2 (μ c) := by
    rw [SequenceIndex.pairLB_symm]; exact pairLB_mulW_re S _ _ (fun c => (hμ c).1) rfl
  have hc : ∑ c, c.ac ^ 2 * hs2 (μ c) ≤
      ∑ c, c.ac ^ 2 * hs2 (Qseq S (fun _ => True) logM U A c) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD
    · rw [hQA c hc]
    · rw [hsupp c hc]
      simp only [hs2, Matrix.conjTranspose_zero, ntr, Matrix.trace_zero, mul_zero, Complex.zero_re]
      exact mul_nonneg (sq_nonneg _) (hs2_nonneg _)
  simp only [Complex.sub_re, Complex.add_re, map_sub, LinearMap.sub_apply, LinearMap.add_apply] at hR hc1 ⊢
  rw [hc1, hc2]
  linarith

/-- **Step 2b of `thm:unit-lattice`(i)**: at the current `J = J(U)`, for `A` supported in `Ω_D`,
`⟨A, (Δ(U) − Δ'_π − Δ^{(2)}_π)A⟩ = ⟨𝒫A, Δ(U)𝒫A⟩ − ⟨𝒫A, Δ^{(2)}𝒫A⟩`, by the Landau clause and
`Δ^{(2)}_π = 𝒫ᵀΔ^{(2)}𝒫`. -/
theorem landau_first_identity (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD U)
    (hC : WalkLocal.RetainedLandauCurrentClauses hG ΩD U (current (PairConcrete.aC S) hG U))
    (A : Form1 N (SequenceAverages.N0 S)) (hPA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    let d : PairConcrete.Data S N := ⟨fun _ => True, logM, U, current (PairConcrete.aC S) hG U, 1, S.ef ⁻¹' ΩD⟩
    ConcretePairing.pairForm1 (PairConcrete.aC S) A
        (CoreLean.hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG (PairConcrete.aC_ne S) U A -
          (PairConcrete.dirichletDeltaPi S hG d A +
            WalkLocal.dirichletDelta2pi hG ΩD U (current (PairConcrete.aC S) hG U) A)) =
      ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletPcal hG d A)
          (CoreLean.hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG (PairConcrete.aC_ne S) U
            (WalkLocal.dirichletPcal hG d A)) -
        ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletPcal hG d A)
          (WalkLocal.dirichletDelta2 hG ΩD U (current (PairConcrete.aC S) hG U) (WalkLocal.dirichletPcal hG d A)) := by
  intro d
  have h1 := (hC rfl).1 A A hPA hPA
  have h2 : ConcretePairing.pairForm1 (PairConcrete.aC S) A
      (WalkLocal.dirichletDelta2pi hG ΩD U (current (PairConcrete.aC S) hG U) A) =
      ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletPcal hG d A)
        (WalkLocal.dirichletDelta2 hG ΩD U (current (PairConcrete.aC S) hG U) (WalkLocal.dirichletPcal hG d A)) := by
    change ConcretePairing.pairForm1 (PairConcrete.aC S) A (WalkLocal.dirichletPcalT hG d
      (WalkLocal.dirichletDelta2 hG ΩD U (current (PairConcrete.aC S) hG U) (WalkLocal.dirichletPcal hG d A))) = _
    rw [ConcretePairing.pairForm1_symm, WalkLocal.dirichletPcalT_transpose hG d hInv.1 hInv.2.1,
      ConcretePairing.pairForm1_symm]
  rw [← sub_sub, map_sub, map_sub, ← h2]
  simp only [LinearMap.sub_apply, map_sub] at h1
  linear_combination h1

end RetainedUnit
end CoreLean
