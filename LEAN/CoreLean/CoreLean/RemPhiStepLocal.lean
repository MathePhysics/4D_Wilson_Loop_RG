import CoreLean.RemPhiCube
import CoreLean.CubicNorms

/-! # `Φ_□` reads the configuration and the form on `Y_c(□)`

`lem:remainder-local`(ii): `Φ_□(𝐀) = Σ_pζ_□(x_p)(a(e^{ia₀𝐀}𝐔(∂p)) − a(𝐔(∂p)))` reads `𝐔` and `𝐀` at the bonds of the
plaquettes `p` with `ζ_□(x_p) ≠ 0` (`phiBox_congr_UA`), whose corners `x`, `x + e_μ`, `x + e_ν`, `x + e_μ + e_ν` lie
within `a₀` of `x` (`dinf_add_two`, `dist_ef_add_two`), hence in the cells of `Y_c(□)` (`corner_near`,
`mem_stepCells_of_near`). So `Φ_□` agrees for two pairs `(𝐔, 𝐀)` which agree at the bonds with both ends in `Y_c(□)`
(`phiBox_step_local`).
* `dinf_add_two`, `dist_ef_add_two`, `phiBox_congr_UA`, `phiBox_step_local`. -/

open Metric

noncomputable section

namespace CoreLean

lemma dinf_add_two {n : ℕ} [NeZero n] (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) :
    Blocks.dinf (x + unit n μ + unit n ν) x ≤ 1 := by
  unfold Blocks.dinf
  refine Finset.sup_le fun κ _ => ?_
  have e : (x + unit n μ + unit n ν) κ - x κ = unit n μ κ + unit n ν κ := by
    simp only [Pi.add_apply]; ring
  rw [e]
  simp only [unit, Pi.single_apply]
  by_cases h1 : κ = μ
  · subst h1
    simp only [↓reduceIte, h, add_zero]
    simpa using Blocks.cd_intCast_le (N := n) (1 : ℤ)
  · simp only [h1, ↓reduceIte, zero_add]
    split_ifs
    · simpa using Blocks.cd_intCast_le (N := n) (1 : ℤ)
    · simp [Blocks.cd_zero]

namespace StepCubes

open Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] (S : SeqDom)

lemma dist_ef_add_two (x : Site (SequenceAverages.N0 S)) {μ ν : Fin 4} (h : μ ≠ ν) :
    dist (S.ef (x + unit _ μ + unit _ ν)) (S.ef x) ≤ a0 S := by
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT (x + unit _ μ + unit _ ν) - emb S.L S.k S.mT x‖ ≤ eta S.L S.k
  rw [norm_emb_sub S.Lpos (N0_eq S)]
  have h1 : (Blocks.dinf (x + unit _ μ + unit _ ν) x : ℝ) ≤ 1 := by exact_mod_cast dinf_add_two x h
  have := eta_pos (k := S.k) S.Lpos
  nlinarith

end StepCubes

namespace DirectAction

variable {N n : ℕ} [NeZero n]

/-- **`Φ_□` reads `𝐔` and `𝐀` at the bonds of the plaquettes `p` with `ζ(x_p) ≠ 0`.** -/
theorem phiBox_congr_UA (ζ : Site n → ℝ) (U U' : Config N n) (η : ℝ) (A A' : Form1 N n)
    (h : ∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      (U μ x = U' μ x ∧ U ν (x + unit n μ) = U' ν (x + unit n μ) ∧ U μ (x + unit n ν) = U' μ (x + unit n ν) ∧
        U ν x = U' ν x) ∧
      (A μ x = A' μ x ∧ A ν (x + unit n μ) = A' ν (x + unit n μ) ∧ A μ (x + unit n ν) = A' μ (x + unit n ν) ∧
        A ν x = A' ν x)) :
    phiBox ζ U η A = phiBox ζ U' η A' := by
  have key : ∀ V V' : Config N n, (∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      V μ x = V' μ x ∧ V ν (x + unit n μ) = V' ν (x + unit n μ) ∧ V μ (x + unit n ν) = V' μ (x + unit n ν) ∧
        V ν x = V' ν x) → actionW ζ V = actionW ζ V' := by
    intro V V' hV
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hμν : μ < ν
    · simp only [hμν, ↓reduceIte]
      by_cases hζ : ζ x = 0
      · rw [hζ]; simp
      · obtain ⟨h1, h2, h3, h4⟩ := hV x hζ μ ν hμν
        have hp : plaq V μ ν x = plaq V' μ ν x := by
          rw [plaq_eq, plaq_eq, h1, h2, h3, h4]
        unfold actionTerm
        rw [hp]
    · simp only [hμν, ↓reduceIte]
  unfold phiBox
  rw [key (expMul (η : ℂ) A U) (expMul (η : ℂ) A' U') fun x hζ μ ν hμν => ?_,
    key U U' fun x hζ μ ν hμν => (h x hζ μ ν hμν).1]
  obtain ⟨⟨u1, u2, u3, u4⟩, ⟨a1, a2, a3, a4⟩⟩ := h x hζ μ ν hμν
  simp only [expMul, u1, u2, u3, u4, a1, a2, a3, a4]
  exact ⟨trivial, trivial, trivial, trivial⟩

end DirectAction

namespace StepCubes

open Lattices SeqDom SequenceAverages

variable {N : ℕ} [NeZero N] (S : SeqDom)

/-- **`Φ_□` agrees for two pairs `(𝐔, 𝐀)` which agree at the bonds with both ends in `Y_c(□)`.** -/
theorem phiBox_step_local [NeZero (SequenceAverages.N0 S)] (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ}
    (k : Fin 4 → Fin (stepQ S n)) (U U' : Config N (SequenceAverages.N0 S)) (η : ℝ)
    (A A' : Form1 N (SequenceAverages.N0 S))
    (hUA : ∀ κ z, S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c →
      S.ef (z + unit _ κ) ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c → U κ z = U' κ z ∧ A κ z = A' κ z) :
    DirectAction.phiBox (stepZeta S n k) U η A = DirectAction.phiBox (stepZeta S n k) U' η A' := by
  have h6 := a0_le_stepSide S hM6 n
  have hin : ∀ x z : Site (SequenceAverages.N0 S), stepZeta S n k x ≠ 0 → dist (S.ef z) (S.ef x) ≤ a0 S →
      S.ef z ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c := fun x z hζ hz => by
    obtain ⟨c, hc, hzc⟩ := mem_stepCells_of_near S n k (S.ef z) (corner_near S k x z hζ hz h6)
    exact Set.mem_biUnion hc hzc
  refine DirectAction.phiBox_congr_UA _ U U' η A A' fun x hζ μ ν hμν => ?_
  have hne : μ ≠ ν := ne_of_lt hμν
  have h0 := hin x x hζ (by rw [dist_self]; exact (a0_pos S).le)
  have hμ := hin x _ hζ (WalkFamilies.dist_ef_add_unit x μ)
  have hν := hin x _ hζ (WalkFamilies.dist_ef_add_unit x ν)
  have hμν' := hin x _ hζ (dist_ef_add_two S x hne)
  have hνμ : S.ef (x + unit _ ν + unit _ μ) ∈ ⋃ c ∈ stepCells S n k, cell (stepSide S n) c := by
    rw [add_right_comm]; exact hμν'
  obtain ⟨u1, a1⟩ := hUA μ x h0 hμ
  obtain ⟨u2, a2⟩ := hUA ν (x + unit _ μ) hμ hμν'
  obtain ⟨u3, a3⟩ := hUA μ (x + unit _ ν) hν hνμ
  obtain ⟨u4, a4⟩ := hUA ν x h0 hν
  exact ⟨⟨u1, u2, u3, u4⟩, ⟨a1, a2, a3, a4⟩⟩

end StepCubes
end CoreLean
