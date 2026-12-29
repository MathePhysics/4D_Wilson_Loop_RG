module

public import CoreLean.WilsonLoop.Core.SequenceBondAverageOne

/-!
# The operators of the Landau gauge at `U = 1` commute with the conjugate transpose

At the trivial configuration the differences `D_1`, `D_1^*` on `1`- and `2`-forms have real
coefficients, the Hessian is `𝐇(1) = D^*D` (upstream's `RetainedUnit.hessLin_oneC`), and the
averages `Q(1)`, `Q'(1)` are means with real weights (`SequenceOperatorsStar`,
`SequenceBondAverageOne`).  So all the operators of Core `def:operators` at `U = 1` commute with
the pointwise conjugate transpose: `𝐇(1)`, the projection `R(1)` (formed from `G'(1)`, `Q'(1)`,
`Q'(1)^*` and the compressed inverse of `Q'G'(1)²Q'^*`, `CompressedInverse.cinv_commutes`), the
constraint operator `Q^*𝖺Q`, and `Δ_𝖺(1)`.

## Main statements

* `CoreLean.SequenceOperators.D1_one_star`, `Ds2_one_star`, `hessLin_one_star`: `D_1`, `D_1^*` on
  `2`-forms and `𝐇(1)` commute with the conjugate transpose.
* `CoreLean.SequenceOperators.Mop_one_star`, `Rs_one_star`: so do `Q'G'(1)²Q'^*` and `R(1)`.
* `CoreLean.SequenceAverages.constraintOp_one_star`: so does `Q^*𝖺Q` at `U = 1`.
* `CoreLean.SequenceOperators.DeltaA_one_star_of_isUnit`: so does `Δ_𝖺(1)`, when `G'(1)` and the
  inverse of `Q'G'(1)²Q'^*` exist.

## References

* Core `def:differences`, `def:operators`, `thm:landau-operators`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace SequenceOperators

section Differences

variable {n : ℕ}

/-- **`D_1` on `1`-forms commutes with the conjugate transpose** at a real spacing
(`D1_one_map`). -/
theorem D1_one_star (a : ℝ) (A : Form1 N n) : D1 (a : ℂ) 1 (star A) = star (D1 (a : ℂ) 1 A) :=
  D1_one_map a starRealLinear A

/-- **`D_1^*` on `2`-forms commutes with the conjugate transpose** at a real spacing
(`Ds2_one_map`). -/
theorem Ds2_one_star (a : ℝ) (F : Form2 N n) : Ds2 (a : ℂ) 1 (star F) = star (Ds2 (a : ℂ) 1 F) :=
  Ds2_one_map a starRealLinear F

variable [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **`𝐇(1) = D^*D` commutes with the conjugate transpose** at a real spacing
(`hessLin_one_map`). -/
theorem hessLin_one_star {a : ℝ} (ha : (a : ℂ) ≠ 0) (A : Form1 N n) :
    hessLin (a : ℂ) hG ha 1 (star A) = star (hessLin (a : ℂ) hG ha 1 A) :=
  hessLin_one_map hG ha starRealLinear A

end Differences

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- **`Q'G'(1)²Q'^*` commutes with the conjugate transpose**, when `G'(1)` exists. -/
theorem Mop_one_star (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa))) (μ : BPt S → Mat) :
    Mop (Gp S hG inN log 1 aa Set.univ) (Qpseq S inN log 1) (QpseqStar S inN log 1) (star μ) =
      star (Mop (Gp S hG inN log 1 aa Set.univ) (Qpseq S inN log 1) (QpseqStar S inN log 1) μ) := by
  change Qpseq S inN log 1 (Gp S hG inN log 1 aa Set.univ (Gp S hG inN log 1 aa Set.univ
    (QpseqStar S inN log 1 (star μ)))) = star (Qpseq S inN log 1 (Gp S hG inN log 1 aa Set.univ
      (Gp S hG inN log 1 aa Set.univ (QpseqStar S inN log 1 μ))))
  rw [QpseqStar_one_star S hlog, Gp_one_star S hG hlog hK, Gp_one_star S hG hlog hK,
    Qpseq_one_star S hlog]

/-- **`R(1)` commutes with the conjugate transpose**, when `G'(1)` and the inverse of
`Q'G'(1)²Q'^*` exist (`CompressedInverse.cinv_commutes`). -/
theorem Rs_one_star (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (hKM : IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ)
      (Qpseq S inN log 1) (QpseqStar S inN log 1)))) (l : Form0 N (SequenceAverages.N0 S)) :
    Rs S hG inN log 1 aa Set.univ (star l) = star (Rs S hG inN log 1 aa Set.univ l) := by
  change piF0 hG Set.univ (star l) - Xop _ _ _ _ (star l) =
    star (piF0 hG Set.univ l - Xop _ _ _ _ l)
  rw [Xop_apply, Xop_apply, Gp_one_star S hG hlog hK, Qpseq_one_star S hlog,
    cinv_commutes _ _ star (piFun_idem hG _) hKM (piFun_star hG _) (Mop_one_star S hG hlog hK),
    QpseqStar_one_star S hlog, Gp_one_star S hG hlog hK, piF0_star, star_sub]

/-- **`Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` commutes with the conjugate transpose**, when `G'(1)` and
the inverse of `Q'G'(1)²Q'^*` exist. -/
theorem DeltaA_one_star_of_isUnit (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (hKM : IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ)
      (Qpseq S inN log 1) (QpseqStar S inN log 1)))) (A : Form1 N (SequenceAverages.N0 S)) :
    DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) (star A) =
      star (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) A) := by
  change hessLin _ hG _ 1 (star A) + D0L _ 1 (Rs S hG inN log 1 aa Set.univ (Ds1L _ 1 (star A))) +
      SequenceAverages.QseqStar S inN log 1 (mulW _ (SequenceAverages.Qseq S inN log 1 (star A))) =
    star (hessLin _ hG _ 1 A + D0L _ 1 (Rs S hG inN log 1 aa Set.univ (Ds1L _ 1 A)) +
      SequenceAverages.QseqStar S inN log 1 (mulW _ (SequenceAverages.Qseq S inN log 1 A)))
  rw [hessLin_one_star, Ds1L_one_star, Rs_one_star S hG hlog hK hKM, D0L_one_star,
    SequenceAverages.Qseq_one_star S hlog, star_add, star_add,
    ← SequenceAverages.QseqStar_one_star S hlog]
  congr 2
  funext c
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, star_smul, star_mul',
    star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]

end SequenceOperators

end CoreLean
