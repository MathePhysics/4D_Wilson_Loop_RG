module

public import CoreLean.DetSetup
public import CoreLean.GridLayerBonds
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The cells of `π_{n+1}` under a grid map (`cor:determinant-locality`, D1)

The cells of the side `L^{m+n}a₀` (the cubes of `π_{n+1}` for `L^m = M`) are centred at the points of the lattice
`(L^{m+n}a₀ℤ/ℓℤ)⁴`, which are fine sites (`latPt_spec`). A grid map whose vector is a multiple of `L^{m+n}`
(`def:grid-maps`(i), `v ∈ (Ma_{n+1}ℤ)⁴`) keeps the coordinates modulo `L^{m+n}` (`GridMap.val_modEq'`), so it maps the
centres of the cells in `X` to centres of cells (`cellMap`), and it preserves the `ℓ^∞`-distances of the points of `X`,
so that a point of `X` lies in a cell whose centre lies in `X` if and only if its image lies in the image cell
(`mem_cell_map`).
* `latPt`, `latPt_spec`, `GridMap.val_modEq'`, `WGrid.cellMap`, `WGrid.cellMap_lat`, `WGrid.mem_cell_map`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages

/-- **A grid map keeps the coordinates modulo `d`** when its vector is a multiple of `d` and `d` divides both
periods. -/
theorem GridMap.val_modEq' {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {d : ℕ} (hv : τ.isId = false → ∀ μ, (d : ℤ) ∣ τ.v μ) (hdN : d ∣ SequenceAverages.N0 S)
    (hdN' : d ∣ SequenceAverages.N0 S') {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X) (μ : Fin 4) :
    ((τ.map x (τ.σ μ)).val : ℤ) ≡ ((x μ).val : ℤ) [ZMOD d] := by
  cases hτ : τ.isId
  · have h1 : ((τ.map x (τ.σ μ)).val : ℤ) ≡ τ.lift x μ + τ.v (τ.σ μ) [ZMOD d] := by
      rw [τ.map_spec hτ x hx μ, ZMod.val_intCast]
      exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hdN')
    have h2 : ((x μ).val : ℤ) ≡ τ.lift x μ [ZMOD d] := by
      rw [← τ.lift_spec hτ x hx μ, ZMod.val_intCast]
      exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 hdN)
    have h3 : τ.lift x μ + τ.v (τ.σ μ) ≡ τ.lift x μ [ZMOD d] := by
      calc τ.lift x μ + τ.v (τ.σ μ) ≡ τ.lift x μ + 0 [ZMOD d] :=
            Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd).2 (hv hτ _))
        _ = τ.lift x μ := add_zero _
    exact h1.trans (h3.trans h2.symm)
  · rw [(τ.id_spec hτ).2 x hx μ]

/-- **A lattice point of the cells is a fine site.** -/
lemma latPt_spec (T : SeqDom) {m n : ℕ} {c : Tor (ellT T.L T.mT)} (hc : c ∈ Lat (ellT T.L T.mT) (piSide (S := T) m n)) :
    T.ef (crd T 0 c) = c := by
  refine BlockFormDirichlet.LayerBump.ef_crd0 T ?_
  show c ∈ Lat (ellT T.L T.mT) (sp T.L T.k 0)
  have h0 : sp T.L T.k 0 = eta T.L T.k := by simp [sp]
  rw [h0]
  rw [WalkFamilies.piSide_eq] at hc
  exact lat_mul_sub _ hc

namespace WGrid

variable (G : WGrid)

/-- **The image of a cell centre**: the image of its fine site. -/
def cellMap (c : Tor (ellT G.T.L G.T.mT)) : Tor (ellT G.T'.L G.T'.mT) := G.T'.ef (G.τ.map (crd G.T 0 c))

/-- **A point of `X` lies in a cell whose centre lies in `X` iff its image lies in the image cell.** -/
theorem mem_cell_map {m n : ℕ} {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n))
    (hcX : crd G.T 0 c ∈ G.X) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (a : ℝ) :
    G.T'.ef (G.τ.map x) ∈ cell a (G.cellMap c) ↔ G.T.ef x ∈ cell a c := by
  have hd1 := WalkFamilies.dist_ef_eq (S := G.T') (G.τ.map x) (G.τ.map (crd G.T 0 c))
  have hd2 := WalkFamilies.dist_ef_eq (S := G.T) x (crd G.T 0 c)
  rw [G.τ.dinf_map hx hcX] at hd1
  have ha : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := by
    show eta G.S'.L G.S'.k = eta G.S.L G.S.k
    rw [G.hL, G.hk]
  rw [ha] at hd1
  rw [mem_cell, mem_cell, ← dist_eq_norm, ← dist_eq_norm]
  unfold cellMap
  rw [hd1, ← hd2, latPt_spec G.T hc]

end WGrid

/-- The cells' lattice is the lattice `T^{(m+n)}`. -/
lemma lat_piSide_eq (T : SeqDom) (m n : ℕ) :
    Lat (ellT T.L T.mT) (piSide (S := T) m n) = Lattices.T T.L T.k T.mT (m + n) := by
  rw [WalkFamilies.piSide_eq]
  show Lat _ _ = Lat _ (sp T.L T.k (m + n))
  congr 1
  simp only [sp]
  push_cast
  ring

/-- **The lattice point of a fine site with coordinates multiples of `L^{m+n}`.** -/
lemma mem_lat_of_inLat (T : SeqDom) {m n : ℕ} {x : Site (SequenceAverages.N0 T)}
    (hx : Blocks.InLat T.L (m + n) x) : T.ef x ∈ Lat (ellT T.L T.mT) (piSide (S := T) m n) := by
  rw [lat_piSide_eq]
  exact (inLat_iff T.Lpos (SequenceAverages.N0_eq T) x).1 hx

lemma inLat_of_mem_lat (T : SeqDom) {m n : ℕ} {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ Lat (ellT T.L T.mT) (piSide (S := T) m n)) : Blocks.InLat T.L (m + n) x := by
  rw [lat_piSide_eq] at hx
  exact (inLat_iff T.Lpos (SequenceAverages.N0_eq T) x).2 hx

/-- `IsMul d u` from the value: `d ∣ u.val`, `d ∣ N`. -/
lemma isMul_of_dvd_val {N d : ℕ} [NeZero N] {u : ZMod N} (h : (d : ℤ) ∣ (u.val : ℤ)) : Blocks.IsMul d u := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← hr]
  simp

namespace WGrid

variable (G : WGrid)

/-- **The image of a cell centre in `X` is a cell centre**, the vector of the grid map being a multiple of the side. -/
theorem cellMap_lat {m n : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (m + n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (m + n) ∣ SequenceAverages.N0 G.T')
    {c : Tor (ellT G.T.L G.T.mT)} (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n))
    (hcX : crd G.T 0 c ∈ G.X) : G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m n) := by
  have hin := inLat_of_mem_lat G.T (by rw [latPt_spec G.T hc]; exact hc)
  refine mem_lat_of_inLat G.T' fun μ' => ?_
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  have hmod := G.τ.val_modEq' hv hdN hdN' hcX μ
  have h0 : ((G.S.L ^ (m + n) : ℕ) : ℤ) ∣ ((crd G.T 0 c μ).val : ℤ) := Int.natCast_dvd_natCast.2 (dvd_val_of_isMul hdN (hin μ))
  have h1 : ((G.S.L ^ (m + n) : ℕ) : ℤ) ∣ ((G.τ.map (crd G.T 0 c) (G.τ.σ μ)).val : ℤ) :=
    (Int.ModEq.dvd_iff hmod).2 h0
  have hL : G.T'.L = G.S.L := G.hL
  rw [hL]
  exact isMul_of_dvd_val h1

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The cell of the image bond is the image cell**: `k_{τb} = τk_b`, for a bond whose first end and the centre of
whose cell lie in `X`. -/
theorem kb_lbMap {m n : ℕ} (hmn' : m + n ≤ G.T'.mT + G.T'.k)
    (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (m + n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (m + n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (m + n) ∣ SequenceAverages.N0 G.T')
    (b : SequenceIndex.LBond G.T) (hb : BlockFormDirichlet.LayerBump.initialFine G.T b ∈ G.X)
    (hkX : crd G.T 0 (WalkFamilies.kb m n b) ∈ G.X) :
    WalkFamilies.kb (S := G.T') m n (G.lbMap b hb) = G.cellMap (WalkFamilies.kb m n b) := by
  obtain ⟨hk1, hk2⟩ := WalkFamilies.kb_spec (S := G.T') m n (G.lbMap b hb)
  obtain ⟨hb1, hb2⟩ := WalkFamilies.kb_spec (S := G.T) m n b
  refine WalkFamilies.cell_unique hmn' hk1 (G.cellMap_lat hv hdN hdN' hb1 hkX) hk2 ?_
  show G.T'.ef (BlockFormDirichlet.LayerBump.initialFine G.T' (G.lbMap b hb)) ∈ _
  rw [G.initialFine_lbMap]
  have hps : WalkFamilies.piSide (S := G.T') m n = WalkFamilies.piSide (S := G.T) m n := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    show ((G.S'.L ^ (m + n) : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (m + n) : ℕ) : ℝ) * eta G.S.L G.S.k
    rw [G.hL, G.hk]
  rw [hps]
  exact (G.mem_cell_map hb1 hkX hb _).2 hb2

end WGrid

end GridMaps
end CoreLean
