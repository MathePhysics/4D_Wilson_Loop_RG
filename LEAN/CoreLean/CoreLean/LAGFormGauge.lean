module

public import CoreLean.SmallPlaquettes
public import CoreLean.LATransBound

@[expose] public section

/-! # The size of a function at a gauge transform with values in `G`

BALABAN_CORE.tex, `eq:localised-action-invariance`: `(Ad_wA)(b) = Ad_{w(b_-)}A(b)`. For `w` with values in `G` every
`Ad_{w(x)}` is an isometry (`norm_Ad_unitary`), so `‖gAd_wA‖ ⩽ ‖gA‖`, and the conditions of the fourth term on `3‖gA‖`
hold at `Ad_wA`.
* `gFormNorm_AdF_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`‖gAd_wA‖ ⩽ ‖gA‖`** for `w` with values in `G` (see the module documentation). -/
theorem gFormNorm_AdF_le (G : GaugeGroup N) (S : SeqDom) (n : ℕ) {k : Site (SequenceAverages.N0 S) → Matˣ}
    (hk : ∀ x, k x ∈ G.carrier) (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    gFormNorm S n g (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) ≤ gFormNorm S n g A := by
  unfold gFormNorm
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y => ?_
  have e : ((g : ℂ) • RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) μ y =
      Ad ((k ∘ SFCov.ups (hS S) S.mT S.k n) y) (((g : ℂ) • A) μ y) := by
    show (g : ℂ) • Ad _ (A μ y) = Ad _ ((g : ℂ) • A μ y)
    rw [Ad_smul]
  rw [e, Function.comp_apply, SmallPlaquettes.norm_Ad_unitary G (hk _)]
  exact (norm_le_pi_norm (((g : ℂ) • A) μ) y).trans (norm_le_pi_norm ((g : ℂ) • A) μ)

end RetainedUnit
end CoreLean
