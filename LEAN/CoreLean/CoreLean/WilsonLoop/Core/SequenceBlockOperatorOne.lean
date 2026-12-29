module

public import CoreLean.WilsonLoop.Core.SequenceBlockSurjective

/-!
# The block operator `Q'G'²Q'^*` of a sequence at the trivial configuration

At the trivial configuration the operators of a sequence (Core `def:operators`) commute with the
pointwise conjugate transpose (`SequenceOperatorsStar`), and so do their transposes for the real
trace pairings (`ConcretePairing.transpose_star`) and the compressed inverse
`G'(1) = (Δ'_𝖺(1))^{-1}` (`CompressedInverse.cinv_commutes`).  The pairing of `Q'G'(1)²Q'^*`
on `(μ^*, μ)` is then `⟨(G'Q'^*μ)^*, G'Q'^*μ⟩ ≥ 0`, which vanishes only when `G'Q'^*μ = 0`, that
is when `πQ'^*μ = 0`.  As `Q'(1)` commutes with `π` and is onto (`surjective_Qpseq_one`), this
forces `μ = 0` for `μ` with values in `𝔤^c`
(`ConcretePairing.pair_star_self_eq_zero_of_proj_transpose`), so that the compressed
`Q'G'(1)²Q'^*` is invertible (Core `def:operators`(iii)).

## Main statements

* `CoreLean.SequenceOperators.Qpseq_one_piF0`: `Q'(1)π = πQ'(1)`.
* `CoreLean.SequenceOperators.QpseqStar_one_star`, `DeltaP_one_star`, `Gp_one_star`: `Q'(1)^*`,
  `Δ'_𝖺(1)` and `G'(1)` commute with the conjugate transpose.
* `CoreLean.SequenceOperators.eq_zero_of_pairB_star_Mop_one`: `Q'G'(1)²Q'^*` is definite on the
  functions with values in `𝔤^c`.

## References

* Core `def:operators`(ii)–(iii), `eq:cells`.
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex CompressedInverse ConcretePairing

namespace SequenceOperators

open MultiscaleAverages SequenceAverages

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

variable (S : SeqDom)

/-! ### The conjugate transpose -/

/-- The pairing of `0`-forms is real for a real spacing. -/
theorem pairForm0_star_star {n : ℕ} [NeZero n] (a : ℝ) (l l' : Form0 N n) :
    pairForm0 (a : ℂ) (star l) (star l') = star (pairForm0 (a : ℂ) l l') :=
  wpair_star_star (fun _ ↦ by rw [← Complex.ofReal_pow, Complex.star_def, Complex.conj_ofReal])
    _ _

/-- The pairing of the functions on `𝐁` is real. -/
theorem pairB_star_star (μ ν : BPt S → Mat) :
    pairB S N (star μ) (star ν) = star (pairB S N μ ν) :=
  wpair_star_star (fun _ ↦ by rw [Complex.star_def, Complex.conj_ofReal]) _ _

/-- **`Q'(1)^*` commutes with the conjugate transpose**, for `log 1 = 0`
(`ConcretePairing.transpose_star`). -/
theorem QpseqStar_one_star (hlog : log 1 = 0) (μ : BPt S → Mat) :
    QpseqStar S inN log 1 (star μ) = star (QpseqStar S inN log 1 μ) :=
  transpose_star _ (pairForm0_star_star _) (pairB_star_star S) (Qpseq_one_star S hlog) μ

/-- **`D_1^*` commutes with the conjugate transpose** at a real spacing (`Ds1L_one_map`). -/
theorem Ds1L_one_star {n : ℕ} (a : ℝ) (A : Form1 N n) :
    Ds1L (a : ℂ) 1 (star A) = star (Ds1L (a : ℂ) 1 A) :=
  Ds1L_one_map a starRealLinear A

/-- **`Δ'_𝖺(1)` commutes with the conjugate transpose**, for `log 1 = 0`. -/
theorem DeltaP_one_star (hlog : log 1 = 0) (aa : ℝ) (l : Form0 N (SequenceAverages.N0 S)) :
    DeltaP S inN log 1 aa (star l) = star (DeltaP S inN log 1 aa l) := by
  change Ds1L _ 1 (D0L _ 1 (star l)) + QpseqStar S inN log 1 (mulW _ (Qpseq S inN log 1 (star l))) =
    star (Ds1L _ 1 (D0L _ 1 l) + QpseqStar S inN log 1 (mulW _ (Qpseq S inN log 1 l)))
  rw [D0L_one_star, Ds1L_one_star, Qpseq_one_star S hlog, star_add, ← QpseqStar_one_star S hlog]
  congr 2
  funext y
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Pi.star_apply, star_smul, star_mul',
    star_inv₀, star_pow, Complex.star_def, Complex.conj_ofReal]

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The projection `π` onto `𝔤^c` as a linear map. -/
def piProjL : Mat →ₗ[ℂ] Mat where
  toFun := piProj hG
  map_add' := proj_add hG
  map_smul' := proj_smul hG

omit [NeZero N] in
/-- The compression of the `0`-forms on the whole torus is `π` at every site. -/
@[simp]
theorem piF0_univ_apply {n : ℕ} [NeZero n] (l : Form0 N n) (x : Site n) :
    piF0 hG Set.univ l x = piProj hG (l x) := by
  simp [piF0]

omit [NeZero N] in
/-- The compression of the `1`-forms on the whole torus is `π` at every bond. -/
@[simp]
theorem piF1_univ_apply {n : ℕ} [NeZero n] (B : Form1 N n) (μ : Fin 4) (x : Site n) :
    piF1 hG Set.univ B μ x = piProj hG (B μ x) := by
  simp [piF1, bondsOf]

omit [NeZero N] in
/-- **`Q'(1)` commutes with the compressions**, on the whole torus (`Qpseq_one_map`). -/
theorem Qpseq_one_piF0 (hlog : log 1 = 0) (l : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log 1 (piF0 hG Set.univ l) = piFun hG (BPt S) (Qpseq S inN log 1 l) := by
  have e : piF0 hG Set.univ l = fun x ↦ piProjL hG (l x) := funext (piF0_univ_apply hG l)
  rw [e]
  exact Qpseq_one_map S hlog ((piProjL hG).restrictScalars ℝ) l

/-- **The compression of functions commutes with the conjugate transpose**
(`proj_conjTranspose`). -/
theorem piFun_star (ι : Type*) (f : ι → Mat) : piFun hG ι (star f) = star (piFun hG ι f) := by
  funext i
  simp [piFun, Matrix.star_eq_conjTranspose, proj_conjTranspose]

variable {aa : ℝ}

/-- **`G'(1)` commutes with the conjugate transpose**, when `Δ'_𝖺(1)` is invertible on the
compressed forms (`CompressedInverse.cinv_commutes`). -/
theorem Gp_one_star (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)))
    (l : Form0 N (SequenceAverages.N0 S)) :
    Gp S hG inN log 1 aa Set.univ (star l) = star (Gp S hG inN log 1 aa Set.univ l) :=
  cinv_commutes _ _ star (piF0_idem hG _) hK (piF0_star hG _) (DeltaP_one_star S hlog aa) l

/-- **`Q'G'(1)²Q'^*` is definite on the functions with values in `𝔤^c`** (Core
`def:operators`(iii)), for `log 1 = 0` and `Δ'_𝖺(1)` invertible on the compressed forms:
`(μ^*, Q'G'²Q'^*μ) = ⟨(G'Q'^*μ)^*, G'Q'^*μ⟩` vanishes only when `πQ'^*μ = 0`, and then
`(μ^*, μ) = (μ, Q'πλ) = ⟨πQ'^*μ, λ⟩ = 0` for `Q'λ = μ^*` (`surjective_Qpseq_one`). -/
theorem eq_zero_of_pairB_star_Mop_one (hlog : log 1 = 0)
    (hK : IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa))) {μ : BPt S → Mat}
    (hμ : piFun hG (BPt S) μ = μ)
    (h : pairB S N (star μ) (Mop (Gp S hG inN log 1 aa Set.univ) (Qpseq S inN log 1)
      (QpseqStar S inN log 1) μ) = 0) : μ = 0 := by
  have hw0 : ∀ _ : Site (SequenceAverages.N0 S), (0 : ℂ) < ((a0 S : ℝ) : ℂ) ^ 4 := fun _ ↦ by
    exact_mod_cast pow_pos (a0_pos S) 4
  have hwB : ∀ y : BPt S, (0 : ℂ) < ((y.ay ^ 4 : ℝ) : ℂ) := fun y ↦ by
    have := BPt.ay_pos y
    exact_mod_cast pow_pos this 4
  -- `G'Q'^*μ = 0`
  have h1 : Gp S hG inN log 1 aa Set.univ (QpseqStar S inN log 1 μ) = 0 := by
    refine (wpair_star_self_eq_zero_iff hw0).1 ?_
    change pairB S N (star μ) (Qpseq S inN log 1 (Gp S hG inN log 1 aa Set.univ
      (Gp S hG inN log 1 aa Set.univ (QpseqStar S inN log 1 μ)))) = 0 at h
    rw [← QpseqStar_spec, QpseqStar_one_star S hlog, 
      ← SequenceSymmetry.Gp_symm S hG ⟨inN, log, 1, 0, aa, Set.univ⟩ hK,
      Gp_one_star S hG hlog hK] at h
    exact h
  -- `(μ^*, μ) = 0`
  refine (wpair_star_self_eq_zero_iff hwB).1 <|
    pair_star_self_eq_zero_of_proj_transpose _ (pairB S N) (fun _ _ ↦ wpair_symm _ _ _)
      (QpseqStar_spec S inN log 1) (SequenceSymmetry.piF0_symm hG _ _)
      (surjective_Qpseq_one S hlog)
      (fun l ↦ by rw [Qpseq_one_piF0 S hG hlog]) (by rw [piFun_star, hμ])
      (P_eq_zero_of_cinv_eq_zero (piF0_idem hG _) hK h1)

end SequenceOperators

end CoreLean
