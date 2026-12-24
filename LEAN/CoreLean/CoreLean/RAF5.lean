module

public import CoreLean.RAF4
public import CoreLean.SupportContinuation
public import CoreLean.LP5a
public import CoreLean.RelativeAverageG

@[expose] public section

/-! # `prop:action-fluctuation`, RAF5: a plaquette under a small real move

For a plaquette whose four bonds are in `G` and a real form `B` with `‖B‖ ≤ b ≤ 1`:
`|(e^{iB}D)(∂p) − D(∂p)| ≤ 8b` (core: `‖e^{iB'(b)} − id‖ ≤ 2‖B'‖_∞` at each of the four bonds and `lem:norms`; in the
library `|·| ≤ ‖·‖`, so no factor `√N`).
* `hs_moved_bond_le`, `hs_plaq_moved_le`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem hs_moved_bond_le {G : GaugeGroup N} [NeZero N] {d : GLN} (hd : d ∈ G.carrier) {X : Mat}
    (hX1 : ‖X‖ ≤ 1) : hs (((expU (Complex.I • X) * d : GLN) : Mat) - (d : Mat)) ≤ 2 * ‖X‖ := by
  have hu := G.unitary d hd
  have hI : ‖Complex.I • X‖ = ‖X‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have e : ((expU (Complex.I • X) * d : GLN) : Mat) - (d : Mat) =
      1 * (((expU (Complex.I • X) : GLN) : Mat) - 1) * (d : Mat) := by
    rw [Units.val_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [e, hs_unitary_mul _ _ _ (Submonoid.one_mem _) hu]
  calc hs (((expU (Complex.I • X) : GLN) : Mat) - 1) ≤ ‖((expU (Complex.I • X) : GLN) : Mat) - 1‖ :=
        hs_le_opNorm (NeZero.pos N) _
    _ ≤ 2 * ‖Complex.I • X‖ := by
        rw [expU_val]; exact RetainedSmallField.norm_exp_sub_one_le_two (hI ▸ hX1)
    _ = 2 * ‖X‖ := by rw [hI]

/-- **A plaquette under a small real move.** -/
theorem hs_plaq_moved_le {G : GaugeGroup N} [NeZero N] {n : ℕ} [NeZero n] (D : Config N n)
    (B : Fin 4 → Site n → Mat) (μ ν : Fin 4) (x : Site n)
    (hD : ∀ W ∈ [D μ x, D ν (x + unit n μ), D μ (x + unit n ν), D ν x], W ∈ G.carrier)
    (hB : ∀ ρ z, B ρ z ∈ G.lie) {b : ℝ} (hb : ∀ ρ z, ‖B ρ z‖ ≤ b) (hb1 : b ≤ 1) :
    hs (((plaq (AverageHolo.moveC D B) μ ν x : GLN) : Mat) - ((plaq D μ ν x : GLN) : Mat)) ≤ 8 * b := by
  have hmem : ∀ ρ z, D ρ z ∈ G.carrier → AverageHolo.moveC D B ρ z ∈ G.carrier := fun ρ z h =>
    G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hB ρ z)) h
  have d1 := hD (D μ x) (by simp); have d2 := hD (D ν (x + unit n μ)) (by simp)
  have d3 := hD (D μ (x + unit n ν)) (by simp); have d4 := hD (D ν x) (by simp)
  have h := SupportCont.hs_plaq_sub_le (AverageHolo.moveC D B) D μ ν x
    (fun W hW => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl | rfl
      · exact G.unitary _ (hmem _ _ d1)
      · exact G.unitary _ (hmem _ _ d2)
      · exact G.unitary _ (hmem _ _ d3)
      · exact G.unitary _ (hmem _ _ d4))
    (fun W hW => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl | rfl
      · exact G.unitary _ d1
      · exact G.unitary _ d2
      · exact G.unitary _ d3
      · exact G.unitary _ d4)
  have b1 := (hs_moved_bond_le d1 ((hb μ x).trans hb1)).trans (mul_le_mul_of_nonneg_left (hb μ x) (by norm_num))
  have b2 := (hs_moved_bond_le d2 ((hb ν (x + unit n μ)).trans hb1)).trans (mul_le_mul_of_nonneg_left (hb ν (x + unit n μ)) (by norm_num))
  have b3 := (hs_moved_bond_le d3 ((hb μ (x + unit n ν)).trans hb1)).trans (mul_le_mul_of_nonneg_left (hb μ (x + unit n ν)) (by norm_num))
  have b4 := (hs_moved_bond_le d4 ((hb ν x).trans hb1)).trans (mul_le_mul_of_nonneg_left (hb ν x) (by norm_num))
  refine h.trans ?_
  change hs (((expU (Complex.I • B μ x) * D μ x : GLN) : Mat) - (D μ x : Mat)) +
    hs (((expU (Complex.I • B ν (x + unit n μ)) * D ν (x + unit n μ) : GLN) : Mat) - (D ν (x + unit n μ) : Mat)) +
    hs (((expU (Complex.I • B μ (x + unit n ν)) * D μ (x + unit n ν) : GLN) : Mat) - (D μ (x + unit n ν) : Mat)) +
    hs (((expU (Complex.I • B ν x) * D ν x : GLN) : Mat) - (D ν x : Mat)) ≤ 8 * b
  linarith

end

end RetainedUnit
end CoreLean
