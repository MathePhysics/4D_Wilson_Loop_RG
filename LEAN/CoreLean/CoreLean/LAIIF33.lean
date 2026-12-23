import CoreLean.LAIIF32
import CoreLean.LAFourthGeom

/-! # The rows of the second setting at transported data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the smallness of the data `𝔟` at the rows enters
the fourth term through the rows of sets `Z'` in `τ(Y)^{∼−2}` (`VpairQ_fourth_concrete4`, `hBbR`). For a quadruple `Φ'`
of the second setting carried from a quadruple `Φ` of the first on `X̂` and the function `τ_*B`, the rows of `Z'` are the
transported rows of the set `Z = τ⁻¹(Z') ∩ Y^{∼−2}` (`rowsQ_rows_transport`: the rows of the layer `n` in the cells of
`Y` lie deep in `X̂`, `rowsY_of_region`), so each weighted row of `Z'` is bounded by the norm of the rows of `Z` in the
first setting (`layerNorm_ge`, `layerNorm_zRowMap_le`).
* `rows_bound_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths

/-- **The fine sites of `Z(σ)` lie in `Y(σ)`**: a point of `Z(σ)` is a site of a cube `□̃⁴ ⊂ □̃⁹ ⊂ Y(σ)`. -/
lemma ef_ZSigma_sub {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (m n : ℕ) (Yc σ : Set (Tor (ellT S.L S.mT))) :
    S.ef ⁻¹' ZSigma hD m n Yc σ ⊆ YSigma (S := S) m n Yc σ := by
  rintro y ⟨q, -, h9, x, hx4, hxe⟩
  have hx : x ∈ YSigma (S := S) m n Yc σ := h9 (enl_mono q (by norm_num) hx4)
  simp only [YSigma, Set.mem_preimage] at hx ⊢
  rw [← hxe]
  exact hx

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **A weighted row of `Z' ⊆ τ(Y)^{∼−2}` at transported data is bounded by the rows of its preimage** (see the module
documentation). -/
theorem rows_bound_grid (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hUτ : ∀ x ∈ G.X, ∀ μ, Φ'.U μ (G.τ.map x) = Φ.U μ x)
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
    (hT2X : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZ' : G.T'.ef ⁻¹' Z' ⊆ G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
        (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
    (c' : retainedTripleSetRows (S := G.T') Z') :
    c'.val.ac * ‖rowsOf (S := G.T') Z' (rowsQ G.S' G.n G.mw G.hmw' G.hC' hG cset' bset' rM g Φ' (G.transportNL B)) c'‖ ≤
      retainedTripleSetLayerNorm (S := G.T)
        (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩
          G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z'))) (fun _ => 1)
        (rowsOf (S := G.T) (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2
          (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩ G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z')))
          (rowsQ G.S G.n G.mw G.hmw G.hC hG cset bset rM g Φ B)) := by
  -- the preimage `Z` of `Z'` in `Y^{∼−2}`
  have hinj : Function.Injective G.T.ef := fun _ _ h => ef_inj h
  have hpre : G.T.ef ⁻¹' (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2
      (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩ G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z'))) =
      G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩
        G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z') := Set.preimage_image_eq _ hinj
  have hZX : G.T.ef ⁻¹' (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2
      (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩ G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z'))) ⊆ G.X := by
    rw [hpre]
    exact fun x hx => hT2X hx.1
  have hZZ : G.τ.map '' (G.T.ef ⁻¹' (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2
      (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩ G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z')))) = G.T'.ef ⁻¹' Z' := by
    rw [hpre, Set.image_inter_preimage, ← hT2]
    exact Set.inter_eq_right.2 hZ'
  -- the rows of the layer `n` in `Z` lie deep in `X̂`
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hST : hS G.T = hS G.S := rfl
  have hQ0 : (0 : ℤ) ≤ (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) := Int.natCast_nonneg _
  have hT0 : (0 : ℤ) ≤ ((hS G.T : ℕ) : ℤ) := Int.natCast_nonneg _
  have hDP' : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (28 * ((hS G.T : ℕ) : ℤ) + 7) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : ((28 * hS G.S + 7 : ℕ) : ℤ) = 28 * ((hS G.T : ℕ) : ℤ) + 7 := by rw [hST]; push_cast; ring
    rw [← e]; exact hDP
  have h6 : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm3
  have h6' : 2 * (3 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast hsm3'
  have hQh : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsN : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
    linarith only [hQh, h6, hP0]
  have hsN' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((hS G.T : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
    linarith only [hQh, h6', hP0]
  have hQD : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) ≤
      2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    have e : (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ) = 17 * ((hS G.T : ℕ) : ℤ) + 4 := by rw [hST]; push_cast; ring
    rw [e]; exact (mul_le_mul_of_nonneg_left (by linarith only [hT0]) hQ0).trans hDP'
  have hsD : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T : ℤ) := by linarith only [hQD, h6, hP0]
  have hsD' : 2 * ((((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) <
      (SequenceAverages.N0 G.T' : ℤ) := by linarith only [hQD, h6', hP0]
  have hrowsY := rowsY_of_region hR hUτ hDP hsm3 hsm3'
  have hWY := RetainedUnit.tildeNeg_two_sub_walk G.S G.n G.mw G.hmw G.hC hmn (centreYc G.S G.n G.mw G.hmw G.hC Y)
  have hdeep : ∀ c : retainedTripleSetRows (S := G.T) (G.T.ef '' (G.T.ef ⁻¹' tildeNeg G.T
      (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ∩ G.τ.map ⁻¹' (G.T'.ef ⁻¹' Z'))),
      c.val.scale = G.n →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (((17 * hS G.S + 4 : ℕ) : ℕ) : ℤ)) →
        upN (hS G.T) G.T.mT G.T.k G.n (ofs (crd G.T G.n c.val.1.2.1) v) ∈ G.X) ∧
      AgreeOn Φ.U Φ'.U (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.val.1.2.1))
        (G.τ.map (upN (hS G.T) G.T.mT G.T.k G.n (crd G.T G.n c.val.1.2.1))) (radL (hS G.T) G.n (16 * hS G.S + 4)) := by
    intro c hc
    obtain ⟨y, hy, he⟩ := c.property
    exact hrowsY c.val (he ▸ hWY hy.1) hc
  -- the row of `Z'` is a transported row of `Z`
  refine (layerNorm_ge (S := G.T') Z' _ c').trans (le_of_eq_of_le ?_ (layerNorm_zRowMap_le hZX hZZ _))
  rw [rowsQ_rows_transport hG hZX hZZ cset bset cset' bset' hbset hcset hsN hsN' rM g Φ Φ' hRn hRn'
    (17 * hS G.S + 4) le_rfl hsD hsD' hdeep B]

/-- **The constant `c₁` of the summation bound is the same in the two settings**: `c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴`
depends on `L` only, and `L' = L`. -/
theorem c1_T'_eq (G : WGrid) (α δ : ℝ) : G.T'.toContSeq.c1 α δ = G.T.toContSeq.c1 α δ := by
  show 2 ^ 21 * ((G.T'.L : ℕ) : ℝ) ^ 8 * _ * _ = 2 ^ 21 * ((G.T.L : ℕ) : ℝ) ^ 8 * _ * _
  rw [show G.T'.L = G.T.L from G.hL]

end WGrid

end GridMaps
end CoreLean
