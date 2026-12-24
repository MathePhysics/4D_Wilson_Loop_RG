module

public import CoreLean.GridCellsPi
public import CoreLean.GridDG30

@[expose] public section

/-! # `lem:derived-grid-maps`, DG12c: the grid map carries the cubes of `Z^{∼-n}`

For the grid `π` of side `s = L^{a+b}a₀` (`piSide a b`) with `a + b ≤ m_𝕋 + k`, a union `Z` of its cubes with its fine
sites in `X`, and the union `Z'` of the cubes of the second setting whose fine sites are the images: a cube of the grid
with its centre in `X` lies in `Z^{∼-n}` iff the cube of the image of its centre lies in `Z'^{∼-n}`
(`WGrid.cell_tildeNeg_map`). Both conditions are a ball of fine sites about the centre lying in `Z`, resp. `Z'`
(`cell_sub_tildeNeg_iff`, `cells_sub_iff_ball`), and the grid map carries such balls (`GridMap.ball_iff`).
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex

/-- The side of the grid `π`: `L^{a+b}a₀`. -/
lemma piSide_eq_a0 (T : SeqDom) (a b : ℕ) :
    piSide (S := T) a b = ((T.L ^ (a + b) : ℕ) : ℝ) * SequenceAverages.a0 T :=
  WalkFamilies.piSide_eq (S := T) a b

/-- The period of the torus is a multiple of the side of the grid `π`. -/
lemma ellT_eq_piSide (T : SeqDom) {a b : ℕ} (hab : a + b ≤ T.mT + T.k) :
    ellT T.L T.mT = ((2 * T.L ^ (T.mT + T.k - (a + b)) : ℕ) : ℝ) * piSide (S := T) a b := by
  rw [piSide_eq_a0, ellT_eq_N T.Lpos (SequenceAverages.N0_eq T)]
  rw [SequenceAverages.N0_eq]
  have e : T.L ^ (T.mT + T.k) = T.L ^ (T.mT + T.k - (a + b)) * T.L ^ (a + b) := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [e]
  push_cast
  ring

namespace WGrid

variable (G : WGrid)

/-- **The vector of the grid map is a multiple of `L^{a+b}`** for `a + b ≤ m_M + n + 1` (`GridMap.v_dvd`). -/
lemma vd_of_le {a b : ℕ} (habM : a + b ≤ G.T.mM + G.n + 1) :
    G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
  (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ habM)).trans (G.τ.v_dvd h μ)

/-- **The grid map carries the cubes of `Z^{∼-n}`** (see the module documentation). -/
theorem cell_tildeNeg_map {a b hZ : ℕ} (hZo : 2 * hZ + 1 = G.S.L ^ (a + b))
    (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b))
    (hZX : G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C ⊆ G.X)
    (hZZ : G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') a b) C' =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) a b) C))
    (n : ℕ) (hR : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T)
    (hR' : 2 * ((2 * hZ + 1) * n + hZ) < SequenceAverages.N0 G.T')
    {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b))
    (hcX : crd G.T 0 c ∈ G.X) :
    cell (piSide (S := G.T) a b) c ⊆ tildeNeg G.T (piSide (S := G.T) a b) n (cubesOf G.T (piSide (S := G.T) a b) C) ↔
      cell (piSide (S := G.T') a b) (G.cellMap c) ⊆
        tildeNeg G.T' (piSide (S := G.T') a b) n (cubesOf G.T' (piSide (S := G.T') a b) C') := by
  -- the sides as odd multiples of `a₀`
  have hs : piSide (S := G.T) a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T := by
    rw [piSide_eq_a0, hZo]; rfl
  have hs' : piSide (S := G.T') a b = ((2 * hZ + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0, hZo, show G.T'.L = G.S.L from G.hL]
  have hpos : 0 < piSide (S := G.T) a b := by
    rw [hs]; have := CoreLean.SequenceAverages.a0_pos G.T; positivity
  have hpos' : 0 < piSide (S := G.T') a b := by
    rw [hs']; have := CoreLean.SequenceAverages.a0_pos G.T'; positivity
  have hM : 0 < 2 * G.T.L ^ (G.T.mT + G.T.k - (a + b)) := by have := G.T.Lpos; positivity
  have hM' : 0 < 2 * G.T'.L ^ (G.T'.mT + G.T'.k - (a + b)) := by have := G.T'.Lpos; positivity
  have hc' : G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b) := by
    have hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
      hvd h μ
    have hdN : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T := by
      rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab) _
    have hdN' : G.S.L ^ (a + b) ∣ SequenceAverages.N0 G.T' := by
      rw [SequenceAverages.N0_eq, show G.T'.L = G.S.L from G.hL]; exact Dvd.dvd.mul_left (pow_dvd_pow _ hab') _
    exact G.cellMap_lat hv hdN hdN' hc hcX
  have hp := ellT_eq_piSide G.T hab
  have hp' := ellT_eq_piSide G.T' hab'
  rw [cell_sub_tildeNeg_iff G.T hpos hM hp hc n, cell_sub_tildeNeg_iff G.T' hpos' hM' hp' hc' n]
  have hx0 : crd G.T' 0 (G.cellMap c) = G.τ.map (crd G.T 0 c) := crd_ef0 (S := G.T') _
  rw [hs] at hC hc hZX hZZ ⊢
  rw [hs'] at hC' hc' hZZ ⊢
  rw [cells_sub_iff_ball G.T hC hc n, cells_sub_iff_ball G.T' hC' hc' n, hx0]
  have hb := G.τ.ball_iff hZX hcX hR hR'
  rw [← hZZ] at hb
  exact hb

end WGrid

end GridMaps
end CoreLean
