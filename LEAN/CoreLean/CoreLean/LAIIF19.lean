module

public import CoreLean.LACritDefs
public import CoreLean.LALevelTransport

@[expose] public section

/-! # The size of the transported function `A^T`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the function `A^T = Ad_T A` of the fourth term
(`transA`) and its smallness enter the bounds of the data `𝔟` at the rows (`rows_quad_data`), through the sup norm over
the sites of the lattice of level `n`. At the transported data of the second setting, `τ_*A` (`transportNL`) is `A` at the
images of the sites of `X̂` and `0` at the other sites, and the transported transports `T_t` are `T` at those images; so
every value of `τ_*A^{T_t}` is a value of `A^T` or `0`, and `‖g·(τ_*A)^{T_t}‖ ⩽ ‖g·A^T‖` (`norm_transA_transport_le`).
The smallness hypotheses of the fourth term in the second setting at the transported data are therefore those of the
first setting; no assumption on `A` or `T` off `X̂` enters.
* `norm_transA_transport_le`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N]

namespace WGrid

variable {G : WGrid}

/-- **`‖g·(τ_*A)^{T_t}‖ ⩽ ‖g·A^T‖`** (see the module documentation). -/
theorem norm_transA_transport_le (g : ℝ) (Tr : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Trt : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hTr : ∀ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
      Trt (SFCov.ups (hS G.S') G.S'.mT G.S'.k G.n (G.τn z)) = Tr (SFCov.ups (hS G.S) G.S.mT G.S.k G.n z))
    (A : Form1 N (nn (hS G.S) G.S.mT G.S.k G.n)) :
    ‖(g : ℂ) • transA G.S' G.n Trt (G.transportNL A)‖ ≤ ‖(g : ℂ) • transA G.S G.n Tr A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ' => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    fun z' => ?_
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  show ‖(g : ℂ) • Ad (Trt (SFCov.ups (hS G.S') G.S'.mT G.S'.k G.n z')) (G.transportN A (G.τ.σ μ) z')‖ ≤ _
  by_cases hz : ∃ z, upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X ∧ G.τn z = z'
  · obtain ⟨z, hzX, rfl⟩ := hz
    rw [G.transportN_τn A hzX μ, hTr z hzX]
    have h1 := norm_le_pi_norm (((g : ℂ) • transA G.S G.n Tr A) μ) z
    have h2 := norm_le_pi_norm ((g : ℂ) • transA G.S G.n Tr A) μ
    exact h1.trans h2
  · have e : G.transportN A (G.τ.σ μ) z' = 0 := by
      unfold transportN
      rw [dif_neg hz]
    rw [e, BlockAverageTransports.Ad_zero, smul_zero, norm_zero]
    exact norm_nonneg _

end WGrid

end GridMaps
end CoreLean
