module

public import CoreLean.LPV1a
public import CoreLean.P3B16
public import CoreLean.LP5e

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4y: the plaquettes and the current of a gauge transform on `X^{∼−2}`

Let `W₀ = 𝐔^g` on the bonds of a set `X`, with `g ∈ G^c` and `‖Ad_{g(x)}Z‖ ≤ 2‖Z‖`. At a plaquette of `X^{∼−2}` (the
operation of `π_n`) the plaquette of `W₀` is `Ad_{g(x)}` of that of `𝐔` (`plaq_congr`, `plaq_gauge`), so that
`|W₀(∂p) − id| ≤ 2√N|𝐔(∂p) − id|` (`hs_le_opNorm`, `opNorm_le_sqrt_mul_hs`); at a bond of `X^{∼−2}` the six plaquettes
of the bond lie in `X` (`neighbour_mem_of_tildeNeg`), so that `J(W₀) = Ad_g J(𝐔)` there (`current_local`,
`current_gauge`) and `‖J(W₀)‖ ≤ 2‖J(𝐔)‖`.
* `interior_of_tildeNeg_two`, `gauge_bounds_tildeNeg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  SupportCont

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A bond of `X^{∼−2}` is an interior bond of `X`. -/
theorem interior_of_tildeNeg_two (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (hmM : 1 ≤ S.mM)
    (X : Set (Tor (ellT S.L S.mT))) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ) :
    IsInteriorBond S (fineSet S X) μ x := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have h1 : ∀ y : Site (SequenceAverages.N0 S), S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X →
      S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 X :=
    fun y hy => tilde_tildeNeg_two S hsM hM0 hp X (Or.inl hy)
  have hx0 := h1 x hx.1
  have hx1 := h1 _ hx.2
  have hnear (z y : Site (SequenceAverages.N0 S)) (hy : S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 X)
      (hd : dist (S.ef z) (S.ef y) ≤ a0 S) : z ∈ fineSet S X := neighbour_mem_of_tildeNeg S hnk hmM hy hd
  have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
    support_neighbor_dist S y ν
  have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
    have h := support_neighbor_dist S (y - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hxX : x ∈ fineSet S X := tildeNeg_subset S hsM hM0 hp X hx0
  have hx1X : x + unit _ μ ∈ fineSet S X := tildeNeg_subset S hsM hM0 hp X hx1
  refine ⟨⟨hxX, hx1X⟩, fun ν hν => ⟨⟨hxX, hx1X, hnear _ x hx0 (hnb x ν), ?_⟩, ⟨hnear _ x hx0 (hnb' x ν), ?_, ?_, ?_⟩⟩⟩
  · exact hnear _ _ hx1 (hnb _ ν)
  · have e : x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν := by abel
    rw [e]; exact hnear _ _ hx1 (hnb' _ ν)
  · rw [sub_add_cancel]; exact hxX
  · have e : x - unit _ ν + unit _ μ + unit _ ν = x + unit _ μ := by abel
    rw [e]; exact hx1X

/-- **The plaquettes and the current of a gauge transform on `X^{∼−2}`** (see the module documentation). -/
theorem gauge_bounds_tildeNeg (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (hmM : 1 ≤ S.mM)
    (X : Set (Tor (ellT S.L S.mT))) (W₀ UY : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hgc : ∀ x, g x ∈ G.complexified)
    (hAd : ∀ x (Z : Mat), ‖Ad (g x) Z‖ ≤ 2 * ‖Z‖)
    (hW : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → W₀ μ x = (UY.gauge g) μ x) :
    (∀ μ ν x, PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ ν x →
      PlaqIn (fineSet S X) μ ν x ∧
      hs ((plaq W₀ μ ν x : Mat) - 1) ≤ 2 * Real.sqrt N * hs ((plaq UY μ ν x : Mat) - 1)) ∧
    (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X)) μ →
      x ∈ bondsOf (fineSet S X) μ ∧
      ‖current (aC S) hG W₀ μ x‖ ≤ 2 * ‖current (aC S) hG UY μ x‖) := by
  have hsM := gridSide_pos S S.mM n
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 X) →
      y ∈ fineSet S X := fun y hy =>
    tildeNeg_subset S hsM hM0 hp X (tilde_tildeNeg_two S hsM hM0 hp X (Or.inl hy))
  refine ⟨fun μ ν x hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hP
    have hPX : PlaqIn (fineSet S X) μ ν x := ⟨hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
    refine ⟨hPX, ?_⟩
    obtain ⟨k0, k1, k2, k3⟩ := hPX
    have hν3 : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have e : plaq W₀ μ ν x = plaq (UY.gauge g) μ ν x :=
      SmallPlaquettes.plaq_congr _ _ μ ν x (hW μ x ⟨k0, k1⟩) (hW ν _ ⟨k1, k3⟩) (hW μ _ ⟨k2, hν3⟩) (hW ν x ⟨k0, k2⟩)
    rw [e, plaq_gauge]
    have e2 : ((g x * plaq UY μ ν x * (g x)⁻¹ : Matˣ) : Mat) - 1 = Ad (g x) ((plaq UY μ ν x : Mat) - 1) := by
      simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one]
      rw [← Units.val_mul, Units.mul_inv]
    rw [e2]
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    calc hs (Ad (g x) ((plaq UY μ ν x : Mat) - 1)) ≤ ‖Ad (g x) ((plaq UY μ ν x : Mat) - 1)‖ := hs_le_opNorm hN _
      _ ≤ 2 * ‖(plaq UY μ ν x : Mat) - 1‖ := hAd x _
      _ ≤ 2 * (Real.sqrt N * hs ((plaq UY μ ν x : Mat) - 1)) :=
          mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs _) (by norm_num)
      _ = 2 * Real.sqrt N * hs ((plaq UY μ ν x : Mat) - 1) := by ring
  · have hint := interior_of_tildeNeg_two S hnk hmM X μ x hx
    refine ⟨hint.1, ?_⟩
    have hsix := six_of_interior (U₁ := W₀) (U₂ := UY.gauge g) hW hint
    rw [current_local (aC S) hG W₀ (UY.gauge g) μ x hsix, current_gauge (aC S) hG UY hgc]
    exact hAd x _

end RetainedSmallField
end CoreLean

end
