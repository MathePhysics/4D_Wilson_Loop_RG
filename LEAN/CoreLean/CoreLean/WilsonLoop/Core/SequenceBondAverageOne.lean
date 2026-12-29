module

public import CoreLean.RelativeAverageTrivial
public import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne

/-!
# The average `Q(1)` of `1`-forms of a sequence at the trivial configuration

At the trivial configuration the average of a `1`-form over the paths of a block is a mean of its
values with real weights (`RelativeAverage.Qlin_oneC`: `L·Q(1)B = L⁻⁴Σ_x B([x, x'])`), and so is
every composite `Q_j(1)` (Core `def:operators`(i), `eq:composite-linear-part`), for a logarithm
with `log 1 = 0`.  So `Q(1)` commutes with the pointwise real-linear maps: with the compression `π`
and with the conjugate transpose, and so does its transpose `Q(1)^*`.

## Main statements

* `CoreLean.MultiscaleAverages.Qcomp_one_map`, `CoreLean.SequenceAverages.Qseq_one_map`: `Q_j(1)`
  and `Q(1)` commute with the pointwise real-linear maps.
* `CoreLean.SequenceAverages.Qseq_one_star`, `QseqStar_one_star`, `Qseq_one_piF1`: `Q(1)` and
  `Q(1)^*` commute with the conjugate transpose, and `Q(1)` with the compressions.

That `Q(1)` is onto is `CoreLean.SequenceAverages.surjective_Qseq_one`
(`SequenceBondAverageOnto.lean`).

## References

* Core `def:operators`(i), `eq:composite-linear-part`, `prop:relative-average`(v).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex ConcretePairing

namespace RelativeAverage

variable {n : ℕ} [NeZero n] (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
  (B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ)

omit [NeZero n] in
/-- The value on a bond commutes with the pointwise real-linear maps. -/
theorem bondL_map (b : Bond n) : bondL b (fun μ x ↦ f (B μ x)) = f (bondL b B) := by
  unfold bondL
  split_ifs <;> simp [evalL]

/-- The sum along a path commutes with the pointwise real-linear maps. -/
theorem BsumL_map : ∀ γ : List (Bond n), BsumL γ (fun μ x ↦ f (B μ x)) = f (BsumL γ B)
  | [] => by simp [BsumL]
  | b :: γ => by rw [BsumL_cons, add_apply,
      add_apply, map_add, bondL_map, BsumL_map γ]

/-- **The average of `1`-forms at the trivial configuration commutes with the pointwise real-linear
maps** (`Qlin_oneC`: it is a mean of path sums). -/
theorem Qlin_oneC_map (y : Site n) (μ : Fin 4) (h : ℕ) :
    Qlin (oneC (N := N)) y μ h (fun ν x ↦ f (B ν x)) = f (Qlin (oneC (N := N)) y μ h B) := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e (B' : Fin 4 → Site n → Mat) : Qlin (oneC (N := N)) y μ h B' =
      ((2 * h + 1 : ℕ) : ℂ)⁻¹ • TsumL y μ h B' := by
    rw [← Qlin_oneC, smul_apply, smul_smul, inv_mul_cancel₀ hL, one_smul]
  rw [e, e, TsumL, smul_apply, smul_apply,
    sum_apply, sum_apply, ← Nat.cast_pow,
    inv_natCast_smul_eq ℂ ℝ, inv_natCast_smul_eq ℂ ℝ, inv_natCast_smul_eq ℂ ℝ,
    inv_natCast_smul_eq ℂ ℝ, map_smul, map_smul, map_sum]
  simp only [BsumL_map]

end RelativeAverage

namespace MultiscaleAverages

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)

/-- **`Q_j(1)` commutes with the pointwise real-linear maps**, for `log 1 = 0`
(`RelativeAverage.Qlin_oneC_map`). -/
theorem Qcomp_one_map (hlog : log 1 = 0) (A : Form1 N (nn h m k 0)) :
    ∀ j, Qcomp h m k inN log 1 j (fun μ x ↦ f (A μ x)) =
      fun μ y ↦ f (Qcomp h m k inN log 1 j A μ y)
  | 0 => rfl
  | j + 1 => by
    rw [Qcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, Mpow_one hlog,
      Qcomp_one_map hlog A j]
    funext μ y
    exact RelativeAverage.Qlin_oneC_map f _ _ μ h

end MultiscaleAverages

namespace SequenceAverages

open MultiscaleAverages

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q(1)` of a sequence commutes with the pointwise real-linear maps**, for `log 1 = 0`. -/
theorem Qseq_one_map (hlog : log 1 = 0) (f : Mat →ₗ[ℝ] Mat) (A : Form1 N (N0 S)) :
    Qseq S inN log 1 (fun μ x ↦ f (A μ x)) = fun c ↦ f (Qseq S inN log 1 A c) := by
  funext c
  rw [Qseq_apply, Qcomp_one_map f hlog]
  rfl

/-- **`Q(1)` of a sequence commutes with the conjugate transpose**, for `log 1 = 0`. -/
theorem Qseq_one_star (hlog : log 1 = 0) (A : Form1 N (N0 S)) :
    Qseq S inN log 1 (star A) = star (Qseq S inN log 1 A) :=
  Qseq_one_map S hlog starRealLinear A

/-- The pairing of `1`-forms is real for a real spacing. -/
theorem pairForm1_star_star {n : ℕ} [NeZero n] (a : ℝ) (A A' : Form1 N n) :
    pairForm1 (a : ℂ) (star A) (star A') = star (pairForm1 (a : ℂ) A A') := by
  simp only [pairForm1_apply', star_sum]
  exact Finset.sum_congr rfl fun μ _ ↦
    SequenceOperators.pairForm0_star_star a (A μ) (A' μ)

/-- The pairing of the functions on the bonds of the layers is real. -/
theorem pairLB_star_star (μ ν : LBond S → Mat) :
    pairLB S N (star μ) (star ν) = star (pairLB S N μ ν) :=
  wpair_star_star (fun _ ↦ by rw [Complex.star_def, Complex.conj_ofReal]) _ _

/-- **`Q(1)^*` commutes with the conjugate transpose**, for `log 1 = 0`
(`ConcretePairing.transpose_star`). -/
theorem QseqStar_one_star (hlog : log 1 = 0) (μ : LBond S → Mat) :
    QseqStar S inN log 1 (star μ) = star (QseqStar S inN log 1 μ) :=
  transpose_star _ (pairForm1_star_star _) (pairLB_star_star S) (Qseq_one_star S hlog) μ

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- **`Q(1)` commutes with the compressions**, on the whole torus (`Qseq_one_map`). -/
theorem Qseq_one_piF1 (hlog : log 1 = 0) (A : Form1 N (N0 S)) :
    Qseq S inN log 1 (SequenceOperators.piF1 hG Set.univ A) =
      SequenceOperators.piFun hG (LBond S) (Qseq S inN log 1 A) := by
  have e : SequenceOperators.piF1 hG Set.univ A = fun μ x ↦ piProj hG (A μ x) := by
    funext μ x
    simp [SequenceOperators.piF1, SequenceOperators.bondsOf]
  rw [e]
  exact Qseq_one_map S hlog ((SequenceOperators.piProjL hG).restrictScalars ℝ) A

end SequenceAverages

end CoreLean
