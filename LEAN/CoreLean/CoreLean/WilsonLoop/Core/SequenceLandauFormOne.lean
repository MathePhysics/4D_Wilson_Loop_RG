module

public import CoreLean.SequenceSymmetry
public import CoreLean.WilsonLoop.Lattice.TrivialGradient
public import CoreLean.WilsonLoop.Core.LandauOperatorsStar
public import CoreLean.WilsonLoop.Core.WeightedPairingStar

/-!
# The form of `Δ_𝖺(1)` of a sequence on `(A^*, A)`

At the trivial configuration the three terms of `Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` (Core
`def:operators`(iv)) are nonnegative on `(A^*, A)`:

* `⟨A^*, 𝐇(1)A⟩ = ⟨(D_1A)^*, D_1A⟩`, the pairing of `2`-forms of the curl
  (`RetainedUnit.pair_hessLin_oneC`, `D1_one_star`);
* `⟨A^*, DRD^*A⟩ = ⟨(Rλ)^*, Rλ⟩` for `λ = D^*A`, as `R(1)` is a symmetric idempotent commuting with
  the conjugate transpose (`SequenceSymmetry.Rs_symm`, `Rs_idem`, `Rs_one_star`);
* `⟨A^*, Q^*𝖺QA⟩ = Σ_c a_c⁴𝖺a_c^{-2}tr((QA)(c)^*(QA)(c))` (`QseqStar_spec`, `Qseq_one_star`).

So `⟨A^*, Δ_𝖺(1)A⟩ = 0` forces the curl `D_1A`, the average `Q(1)A` and `R(1)D^*A` to vanish
(`SequenceOperators.D1_Qseq_Rs_eq_zero_of_pairForm1_star_DeltaA_one`).  This is the first half of
the proof of the definiteness of `Δ_𝖺(1)` (Supplement `S-prop:current-terms`(c): "`G(1)⁻¹`
positive"); the second is that the three operators have no common kernel on the compressed forms.

## Main statements

* `CoreLean.SequenceOperators.pairForm1_star_DeltaA_one`: the form of `Δ_𝖺(1)` on `(A^*, A)`.
* `CoreLean.SequenceOperators.D1_Qseq_Rs_eq_zero_of_pairForm1_star_DeltaA_one`: its vanishing.

## References

* Core `def:operators`(iv), `thm:landau-operators`(iv).
* Supplement `S-prop:current-terms`(c), `S-lem:coercive-step`.
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- The weights `a_c⁴ · 𝖺a_c^{-2}` of the constraint part of `⟨A^*, Δ_𝖺A⟩`. -/
abbrev constraintWeight (aa : ℝ) (c : LBond S) : ℂ :=
  ((c.ac ^ 4 : ℝ) : ℂ) * ((aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)

theorem constraintWeight_pos (ha : 0 < aa) (c : LBond S) : 0 < constraintWeight S aa c := by
  have := LBond.ac_pos c
  unfold constraintWeight
  exact_mod_cast (by positivity : (0 : ℝ) < c.ac ^ 4 * (aa * (c.ac ^ 2)⁻¹))

/-- **The form of `Δ_𝖺(1)` on `(A^*, A)`** (Core `def:operators`(iv), `eq:constraint-forms`), for
`log 1 = 0`, when `G'(1)` and the inverse of `Q'G'(1)²Q'^*` exist:
`⟨A^*, Δ_𝖺(1)A⟩ = ⟨(D_1A)^*, D_1A⟩ + ⟨(Rλ)^*, Rλ⟩ + Σ_c a_c⁴𝖺a_c^{-2}tr((QA)(c)^*(QA)(c))` with
`λ = D^*A`. -/
theorem pairForm1_star_DeltaA_one (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (hKM : IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ)
      (Qpseq S inN log 1) (QpseqStar S inN log 1)))) (A : Form1 N (SequenceAverages.N0 S)) :
    pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (star A)
        (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) A) =
      pair2 ((SequenceAverages.a0 S : ℝ) : ℂ) (star (D1 ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A))
          (D1 ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A) +
        pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ)
          (star (Rs S hG inN log 1 aa Set.univ (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A)))
          (Rs S hG inN log 1 aa Set.univ (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A)) +
        wpair (constraintWeight S aa) (star (SequenceAverages.Qseq S inN log 1 A))
          (SequenceAverages.Qseq S inN log 1 A) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set d : PairConcrete.Data S N := ⟨inN, log, 1, 0, aa, Set.univ⟩
  set R := Rs S hG inN log 1 aa Set.univ
  set l := Ds1L a 1 A
  have h1 : pairForm1 a (star A) (hessLin a hG (PairConcrete.aC_ne S) 1 A) =
      pair2 a (star (D1 a 1 A)) (D1 a 1 A) := by
    rw [← D1_one_star]
    exact RetainedUnit.pair_hessLin_oneC hG (PairConcrete.aC_ne S) (star A) A
  have h2 : pairForm1 a (star A) (D0L a 1 (R l)) = pairForm0 a (star (R l)) (R l) :=
    calc pairForm1 a (star A) (D0L a 1 (R l))
        = pairForm0 a (R l) (star l) := by
          rw [pairForm1_symm, D0L_transpose, Ds1L_one_star]
      _ = pairForm0 a (R (R l)) (star l) := by rw [Rs_idem S hG 1 aa Set.univ inN log hKM l]
      _ = pairForm0 a (R l) (R (star l)) := SequenceSymmetry.Rs_symm S hG d hK hKM _ _
      _ = pairForm0 a (star (R l)) (R l) := by
          rw [Rs_one_star S hG hlog hK hKM, SequenceSymmetry.pairForm0_symm]
  have h3 : pairForm1 a (star A) (SequenceAverages.QseqStar S inN log 1
      (mulW (fun c : LBond S ↦ (aa : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
        (SequenceAverages.Qseq S inN log 1 A))) =
      wpair (constraintWeight S aa) (star (SequenceAverages.Qseq S inN log 1 A))
        (SequenceAverages.Qseq S inN log 1 A) := by
    rw [pairForm1_symm, SequenceAverages.QseqStar_spec, SequenceAverages.Qseq_one_star S hlog]
    simp only [pairLB, CriticalConcrete.pairF, wpair_apply, mulW, LinearMap.coe_mk,
      AddHom.coe_mk, smul_mul_assoc, ntr_smul, mul_assoc]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ntr, ntr, Matrix.trace_mul_comm]
  change pairForm1 a (star A) (hessLin a hG (PairConcrete.aC_ne S) 1 A + D0L a 1 (R l) +
    SequenceAverages.QseqStar S inN log 1 (mulW _ (SequenceAverages.Qseq S inN log 1 A))) = _
  rw [map_add, map_add, h1, h2, h3]

/-- **`⟨A^*, Δ_𝖺(1)A⟩ = 0` forces the curl `D_1A`, the average `Q(1)A` and `R(1)D^*A` to vanish**
(the three terms of `pairForm1_star_DeltaA_one` are nonnegative), for `log 1 = 0` and `𝖺 > 0`,
when `G'(1)` and the inverse of `Q'G'(1)²Q'^*` exist. -/
theorem D1_Qseq_Rs_eq_zero_of_pairForm1_star_DeltaA_one (hlog : log 1 = 0) (ha : 0 < aa)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (hKM : IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ)
      (Qpseq S inN log 1) (QpseqStar S inN log 1)))) {A : Form1 N (SequenceAverages.N0 S)}
    (h : pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (star A)
      (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) A) = 0) :
    D1 ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A = 0 ∧ SequenceAverages.Qseq S inN log 1 A = 0 ∧
      Rs S hG inN log 1 aa Set.univ (Ds1L ((SequenceAverages.a0 S : ℝ) : ℂ) 1 A) = 0 := by
  rw [pairForm1_star_DeltaA_one S hG hlog hK hKM] at h
  have hw0 : ∀ _ : Site (SequenceAverages.N0 S), (0 : ℂ) < ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4 :=
    fun _ ↦ by exact_mod_cast pow_pos (SequenceAverages.a0_pos S) 4
  obtain ⟨h12, h3⟩ := (add_eq_zero_iff_of_nonneg
    (add_nonneg (pair2_star_self_nonneg _ _) (wpair_star_self_nonneg (fun x ↦ (hw0 x).le) _))
    (wpair_star_self_nonneg (fun c ↦ (constraintWeight_pos S ha c).le) _)).1 h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (pair2_star_self_nonneg _ _)
    (wpair_star_self_nonneg (fun x ↦ (hw0 x).le) _)).1 h12
  exact ⟨(D1_eq_zero_iff_forall_lt _ _ _).2
      ((pair2_star_self_eq_zero_iff (SequenceAverages.a0_pos S)).1 h1),
    (wpair_star_self_eq_zero_iff (constraintWeight_pos S ha)).1 h3,
    (wpair_star_self_eq_zero_iff hw0).1 h2⟩

end SequenceOperators

end CoreLean
