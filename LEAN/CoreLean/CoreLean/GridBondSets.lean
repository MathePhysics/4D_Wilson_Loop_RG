module

public import CoreLean.RetainedUnitForm
public import CoreLean.LocalisedActionStatement

@[expose] public section

/-! # The bonds of `𝖻^*(Λ)` and the lattice of the scale `n + 1`

BALABAN_CORE.tex, `prop:activity-locality`: a grid map carries the bonds of `𝖻^*(Λ)` with both ends in its domain to the
bonds of `𝖻^*(Λ')` with both ends in the image. A bond `(ν, z)` with an end in `𝒪` is a central bond if and only if the fine
site of `z - h e_ν` lies on the lattice of the scale `n + 1`, and a grid map keeps this property (`WGrid.inLat_ofs_iff`).
* `centre_mem_O`: a point of `T^{(n)}` in `𝒪` has the centre of its block in `𝒪`;
* `central_iff_lat`, `mem_bStarΛ_iff`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths MultiscaleAverages SequenceAverages Blocks RetainedUnit RetainedGauge WalkFamilies

variable {N : ℕ}

/-- **A point of `T^{(n)}` in `𝒪` in the block of `y ∈ T^{(n+1)}` has `y ∈ 𝒪`**: `𝒪` is a union of cells of `T^{(n+1)}`. -/
lemma centre_mem_O (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (y : Site (nn (hS S) S.mT S.k (n + 1))) {d : Fin 4 → ℤ}
    (hd : AxialReference.InM (hS S) d) (h : levelPoint S n (ofs (up (hS S) S.mT S.k n y) d) ∈ S.Ω (n + 1)) :
    levelPoint S (n + 1) y ∈ S.Ω (n + 1) := by
  have hT := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S (Nat.le_of_succ_le hn) (ofs (up (hS S) S.mT S.k n y) d))
  rw [S.Ω_eq_cells hn] at h
  obtain ⟨y', ⟨hyT, hyΩ⟩, hzy⟩ := Set.mem_iUnion₂.1 h
  obtain ⟨q, _, hU⟩ := S.unique_cell hn hT
  have h1 := hU y' ⟨hyT, hzy⟩
  have h2 := hU _ ⟨levelPoint_mem_lattice S hn y, child_mem_parent_cell S hn y d hd⟩
  rw [← h2.trans h1.symm] at hyΩ
  exact hyΩ

/-- **A bond with its first end in `𝒪` is a central bond iff `z - h e_ν` lies on the lattice of the scale `n + 1`.** -/
theorem central_iff_lat (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (b : Fin 4 × Site (nn (hS S) S.mT S.k n))
    (hb : levelPoint S n b.2 ∈ stepO S n) : b ∈ centralBond S n '' cO S n ↔
      InLat S.L (n + 1) (ofs (upN (hS S) S.mT S.k n b.2)
        (fun σ => ((2 * hS S + 1) ^ n : ℕ) * (-(Pi.single b.1 ((hS S : ℕ) : ℤ)) : Fin 4 → ℤ) σ)) := by
  obtain ⟨ν, w⟩ := b
  rw [← upN_ofs (hS S) S.mT S.k n (Nat.le_of_succ_le hn) w, ← range_up_iff S hn]
  constructor
  · rintro ⟨c, hc, he⟩
    exact ((central_iff_ends S hn ν w).1 ⟨c, hc, he⟩).1
  · rintro ⟨y, hy⟩
    have hm : AxialReference.InM (hS S) (Pi.single ν ((hS S : ℕ) : ℤ)) := fun σ => by
      by_cases hσ : σ = ν
      · subst hσ; simp
      · simp [Pi.single_eq_of_ne hσ]
    have e : ofs (up (hS S) S.mT S.k n y) (Pi.single ν ((hS S : ℕ) : ℤ)) = w := by
      rw [hy, ofs_ofs, neg_add_cancel, ofs_zero]
    have h1 := centre_mem_O S hn y hm (by rw [e]; exact hb)
    obtain ⟨c, hc, he⟩ := (central_iff_ends S hn ν w).2 ⟨⟨y, hy⟩, Or.inl (by
      rw [← hy, levelPoint_up S hn y]; exact h1)⟩
    exact ⟨c, hc, he⟩

/-- **The bonds of `𝖻^*(Λ)`** among the bonds with both ends in `Λ ⊆ 𝒪`. -/
theorem mem_bStarΛ_iff (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) {Λ : Set (Tor (ellT S.L S.mT))} (hΛ : Λ ⊆ stepO S n)
    (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) (h1 : levelPoint S n b.2 ∈ Λ) (h2 : levelPoint S n (b.2 + unit _ b.1) ∈ Λ) :
    b ∈ bStarΛ S n Λ ↔ ¬ InLat S.L (n + 1) (ofs (upN (hS S) S.mT S.k n b.2)
        (fun σ => ((2 * hS S + 1) ^ n : ℕ) * (-(Pi.single b.1 ((hS S : ℕ) : ℤ)) : Fin 4 → ℤ) σ)) := by
  rw [← central_iff_lat S hn b (hΛ h1)]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨Or.inl (hΛ h1), h⟩, h1, h2⟩⟩

end GridMaps
end CoreLean
