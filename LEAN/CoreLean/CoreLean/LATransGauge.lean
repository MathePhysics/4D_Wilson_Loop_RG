module

public import CoreLean.LACritDefs

@[expose] public section

/-! # The transported function at a gauge transform

BALABAN_CORE.tex, `eq:localised-action-invariance`: `(Ad_wA)(b) = Ad_{w(b_-)}A(b)` for a function `A` of the bonds of
the lattice of the scale `n`, whose sites are sites of the fine lattice (`SFCov.ups`). For transports
`T'(x) = u(x)T(x)k(x)⁻¹` (`lem:layer-pair`(ii)) the transported function of `Ad_kA` is that of `A` with the transports
`uT`: `A^{T'}` at `Ad_kA` is `Ad_{T'}Ad_kA = Ad_{uT}A` (`transA_gauge`).
* `transA_gauge`. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`A^{T'}` at `Ad_kA` for `T' = uTk⁻¹`** (see the module documentation). -/
theorem transA_gauge (S : SeqDom) (n : ℕ) {Tr Tr' u k : Site (SequenceAverages.N0 S) → Mat ˣ}
    (h : ∀ x, Tr' x = u x * Tr x * (k x)⁻¹) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    transA S n Tr' (RelativeAverage.AdF (k ∘ SFCov.ups (hS S) S.mT S.k n) A) =
      transA S n (fun x => u x * Tr x) A := by
  funext μ z
  simp only [transA, RelativeAverage.AdF, Function.comp_apply, h]
  rw [← Ad_mul, inv_mul_cancel_right]

end RetainedUnit
end CoreLean
