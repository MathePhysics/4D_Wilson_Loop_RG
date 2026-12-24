module

public import CoreLean.NearActionV
public import CoreLean.LALevelTop
public import CoreLean.LADomLocIff

@[expose] public section

/-! # The old terms of the first kind in the region under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "in both settings the constituents with centres in `Y` are
indexed by the terms with `X_τ ⊂ Y`, all of the level `n + 1`, … and by the rule of `def:old-terms`(iii) with this
level, which refers to the scale and the diameter only; the numbers `N_t` … agree". For a domain `X ⊂ Ω_{j+1}` the
conditions of `𝒯` (`def:old-terms`) reduce to `z ∈ T^{(j)}`, `X ∈ 𝐃_j`, `z ∈ X`: `T^{(j)} ∩ Ω_{j+1} ⊂ 𝒵_j ⊂ T^{(j)}`
and `Ω_{j+1} ⊂ Λ_j` (`mem_triple_region`). For a union of cells of `π_j` with centres in `X̂` contained in `Ω_{j+1}`,
whose image lies in `Ω'_{j+1}`, and a fine site `z` with its preimage in `X̂`, the term `(j, X, z)` lies in `𝒯` iff
`(j, τ(X), τ(z))` lies in `𝒯'` (`mem_triple_map`: the lattice by `inLat_map_iff`, the domain by
`isLocDomain_domMap_iff`, `z ∈ X` by `mem_domMap`). If the margins of `X` and `τ(X)` give the level `n + 1` in both
settings (`level_eq_top`) and `N_t = N'_t`, then the term is treated by its box iff its image is
(`treated_triple_map`: the scales agree, `Ma_n` is the same number in both settings (`stepSide_corr`), and the
diameters agree, `diam_domMap_iff`).
For the action terms `(j, z)`, `z ∈ Ω_{j+1}`, the conditions reduce to `1 ⩽ j ⩽ n` and `z ∈ T^{(j)}`
(`mem_pair_region`, `φ_jh^{(j)}_z(z) = 1`), carried by `inLat_map_iff` (`mem_pair_map`); their sets are single cells of
the side `2a_j`, whose diameter `2a_j` is the same number in both settings (`diam_cell_iff`, `treated_pair_map`).
* `mem_triple_region`, `stepSide_corr`, `mem_triple_map`, `treated_triple_map`, `mem_pair_region`, `diam_cell_iff`,
  `mem_pair_map`, `treated_pair_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

/-- **The membership of a term of the first kind in `𝒯` in `Ω_{j+1}`** (see the module documentation). -/
lemma mem_triple_region {S : SeqDom} {n : ℕ} (D : OldTermData S n) {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {z : Tor (ellT S.L S.mT)} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hXΩ : X ⊆ S.Ω (j + 1)) :
    (OldTerm.triple j X z).Mem D ↔ z ∈ S.TL j ∧ IsLocDomain S j X ∧ z ∈ X := by
  constructor
  · rintro ⟨-, -, hz, hX, hzX, -⟩
    exact ⟨(D.Zs_sub j hz).1, hX, hzX⟩
  · rintro ⟨hz, hX, hzX⟩
    exact ⟨hj1, hjn, D.Zs_contains j ⟨hz, hXΩ hzX⟩, hX, hzX,
      fun x hx => (D.Λ_sub j hj1 hjn).1 (hXΩ hx)⟩

end RetainedSmallField

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

variable {G : WGrid}

/-- `Ma_m` is the same number in the two settings. -/
lemma stepSide_corr (hmM : G.S'.mM = G.S.mM) (m : ℕ) : stepSide G.S' m = stepSide G.S m := by
  rw [CoreLean.RetainedSmallField.stepSide_eq, CoreLean.RetainedSmallField.stepSide_eq, hmM, G.hL]
  congr 1
  exact a0_eq_real

variable (hmM : G.S'.mM = G.S.mM) {j : ℕ}
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T')
  (hsm : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) (hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k)

include hmM hvd hdN hdN' hsm hsm' hmj hmj' in
/-- **A term of the first kind lies in `𝒯` iff its image lies in `𝒯'`** (see the module documentation). -/
theorem mem_triple_map {n : ℕ} (D : OldTermData G.S n) (D' : OldTermData G.S' n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j))
    (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X) {X : Set (Tor (ellT G.T.L G.T.mT))}
    (hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) (hXΩ : X ⊆ G.S.Ω (j + 1))
    (hXΩ' : G.domMap j X ⊆ G.S'.Ω (j + 1))
    {z : Tor (ellT G.T.L G.T.mT)} (hz0 : G.T.ef (crd G.T 0 z) = z) (hzX : crd G.T 0 z ∈ G.X) :
    (OldTerm.triple (S := G.S') j (G.domMap j X) (G.cellMap z)).Mem D' ↔
      (OldTerm.triple (S := G.S) j X z).Mem D := by
  have hL : ∀ (hab : 0 + j ≤ G.T.mT + G.T.k) (hab' : 0 + j ≤ G.T'.mT + G.T'.k), z ∈ G.T.TL j ↔ G.cellMap z ∈ G.T'.TL j :=
    fun hab hab' => by
      have hv0 : G.τ.isId = false → ∀ μ, ((G.S.L ^ (0 + j) : ℕ) : ℤ) ∣ G.τ.v μ := fun h μ =>
        (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (by omega))).trans (hvd h μ)
      have e1 : z ∈ G.T.TL j ↔ Blocks.InLat G.T.L (0 + j) (crd G.T 0 z) := by
        constructor
        · intro h
          refine inLat_of_mem_lat G.T ?_
          rw [hz0, lat_piSide_eq, zero_add]; exact h
        · intro h
          have := mem_lat_of_inLat G.T h
          rw [hz0, lat_piSide_eq, zero_add] at this; exact this
      have e2 : G.cellMap z ∈ G.T'.TL j ↔ Blocks.InLat G.T'.L (0 + j) (G.τ.map (crd G.T 0 z)) := by
        constructor
        · intro h
          refine inLat_of_mem_lat G.T' ?_
          rw [lat_piSide_eq, zero_add]; exact h
        · intro h
          have := mem_lat_of_inLat G.T' h
          rw [lat_piSide_eq, zero_add] at this; exact this
      rw [e1, e2]
      exact G.inLat_map_iff hab hab' hv0 hzX
  have hzmem : G.cellMap z ∈ G.domMap j X ↔ z ∈ X := by
    have := mem_domMap hmj hC hCX hzX
    rw [hz0] at this
    rw [hXC]; exact this
  have hdom : IsLocDomain G.S' j (G.domMap j X) ↔ IsLocDomain G.S j X := by
    rw [hXC]; exact isLocDomain_domMap_iff hmM hsm hsm' hvd hdN hdN' hmj hmj' hC hCX
  refine (mem_triple_region D' hj1 hjn hXΩ').trans ((mem_triple_region D hj1 hjn hXΩ).trans ?_).symm
  exact and_congr (hL (by omega) (by omega)) (and_congr hdom.symm hzmem.symm)

include hmM hmj in
/-- **A term of the first kind is treated by its box iff its image is** (see the module documentation). -/
theorem treated_triple_map {n : ℕ} (hn : n ≤ G.S.k) (hn' : n ≤ G.S'.k) (D : OldTermData G.S n)
    (D' : OldTermData G.S' n) (hNt : D'.Nt = D.Nt) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X)
    {X : Set (Tor (ellT G.T.L G.T.mT))} (hXC : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c)
    (hlev : ∀ y : Tor (ellT G.T.L G.T.mT), (∃ x ∈ X,
      ‖y - x‖ ≤ 2 * stepSide G.S n) → ∀ w : Tor (ellT G.T.L G.T.mT), w ∉ G.S.Ω (n + 1) →
        10 * stepSide G.S n ≤ ‖y - w‖)
    (hlev' : ∀ y : Tor (ellT G.T'.L G.T'.mT), (∃ x ∈ G.domMap j X,
      ‖y - x‖ ≤ 2 * stepSide G.S' n) → ∀ w : Tor (ellT G.T'.L G.T'.mT), w ∉ G.S'.Ω (n + 1) →
        10 * stepSide G.S' n ≤ ‖y - w‖)
    (hs : stepSide G.S n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S n < ellT G.T'.L G.T'.mT / 2)
    (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT)) :
    TreatedByBox G.S' D' (OldTerm.triple (S := G.S') j (G.domMap j X) z') ↔
      TreatedByBox G.S D (OldTerm.triple (S := G.S) j X z) := by
  have h1 : level G.S' n (G.domMap j X) = n + 1 := level_eq_top hn' hlev'
  have h2 : level G.S n X = n + 1 := level_eq_top hn hlev
  unfold TreatedByBox
  simp only [OldTerm.set, OldTerm.scale]
  rw [h1, h2, hNt, Nat.add_sub_cancel, stepSide_corr hmM]
  have hd : (∀ x ∈ G.domMap j X, ∀ y ∈ G.domMap j X, ‖x - y‖ ≤ stepSide G.S n) ↔
      ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ stepSide G.S n := by
    rw [hXC]; exact diam_domMap_iff hmj hC hCX hs hs'
  exact and_congr Iff.rfl hd

end WGrid
end GridMaps

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

/-- **The membership of an action term in `𝒯` in `Ω_{j+1}`**: `φ_jh^{(j)}_z` does not vanish at `z`
(`hBase_self`, `φ_j = 1` on `Ω_{j+1}`). -/
lemma mem_pair_region {S : SeqDom} {n : ℕ} (D : OldTermData S n) {j : ℕ} {z : Site (SequenceAverages.N0 S)}
    (hz : S.ef z ∈ S.Ω (j + 1)) :
    (OldTerm.pair j z).Mem D ↔ 1 ≤ j ∧ j ≤ n ∧ Blocks.InLat S.L j z := by
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, z, ?_⟩
    rw [D.φ_one j z hz, hBase_self, one_mul]
    exact one_ne_zero

/-- The diameter of a single cell of a side `a` below half the period is `a`. -/
lemma diam_cell_iff {p : ℝ} [Fact (0 < p)] {a s : ℝ} (ha : 0 ≤ a) (hs : s < p / 2) (c : Tor p) :
    (∀ x ∈ cell a c, ∀ y ∈ cell a c, ‖x - y‖ ≤ s) ↔ a ≤ s := by
  have h := diam_cells_iff (p := p) ha hs (C := {c})
  simp only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left, forall_eq, sub_self, norm_zero, zero_add] at h
  exact h

end RetainedSmallField

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

variable {G : WGrid}

/-- **An action term lies in `𝒯` iff its image lies in `𝒯'`**, for a base site of `X̂` in `Ω_{j+1}` with its image in
`Ω'_{j+1}`, the vector of the grid map being a multiple of `L^j`. -/
theorem mem_pair_map {n j : ℕ} (D : OldTermData G.S n) (D' : OldTermData G.S' n)
    (hab : 0 + j ≤ G.T.mT + G.T.k) (hab' : 0 + j ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (0 + j) : ℕ) : ℤ) ∣ G.τ.v μ) {z : Site (SequenceAverages.N0 G.T)}
    (hzX : z ∈ G.X) (hzΩ : G.S.ef z ∈ G.S.Ω (j + 1)) (hzΩ' : G.S'.ef (G.τ.map z) ∈ G.S'.Ω (j + 1)) :
    (OldTerm.pair (S := G.S') j (G.τ.map z)).Mem D' ↔ (OldTerm.pair (S := G.S) j z).Mem D := by
  rw [mem_pair_region D' hzΩ', mem_pair_region D hzΩ]
  have h := G.inLat_map_iff hab hab' hvd hzX
  rw [zero_add] at h
  exact and_congr Iff.rfl (and_congr Iff.rfl h.symm)

/-- **An action term is treated by its box iff its image is**, the level being `n + 1` in both settings. -/
theorem treated_pair_map {n j : ℕ} (hmM : G.S'.mM = G.S.mM) (hn : n ≤ G.S.k) (hn' : n ≤ G.S'.k)
    (D : OldTermData G.S n) (D' : OldTermData G.S' n) (hNt : D'.Nt = D.Nt) (z : Site (SequenceAverages.N0 G.T))
    (z' : Site (SequenceAverages.N0 G.T'))
    (hlev : ∀ y : Tor (ellT G.S.L G.S.mT), (∃ x ∈ cell (2 * sp G.S.L G.S.k j) (G.S.ef z),
      ‖y - x‖ ≤ 2 * stepSide G.S n) → ∀ w : Tor (ellT G.S.L G.S.mT), w ∉ G.S.Ω (n + 1) →
        10 * stepSide G.S n ≤ ‖y - w‖)
    (hlev' : ∀ y : Tor (ellT G.S'.L G.S'.mT), (∃ x ∈ cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef z'),
      ‖y - x‖ ≤ 2 * stepSide G.S' n) → ∀ w : Tor (ellT G.S'.L G.S'.mT), w ∉ G.S'.Ω (n + 1) →
        10 * stepSide G.S' n ≤ ‖y - w‖)
    (hs : stepSide G.S n < ellT G.T.L G.T.mT / 2) (hs' : stepSide G.S n < ellT G.T'.L G.T'.mT / 2) :
    TreatedByBox G.S' D' (OldTerm.pair (S := G.S') j z') ↔ TreatedByBox G.S D (OldTerm.pair (S := G.S) j z) := by
  have h1 : level G.S' n (cell (2 * sp G.S'.L G.S'.k j) (G.S'.ef z')) = n + 1 := level_eq_top hn' hlev'
  have h2 : level G.S n (cell (2 * sp G.S.L G.S.k j) (G.S.ef z)) = n + 1 := level_eq_top hn hlev
  unfold TreatedByBox
  simp only [OldTerm.set, OldTerm.scale]
  rw [h1, h2, hNt, Nat.add_sub_cancel, stepSide_corr hmM]
  have ha : (0 : ℝ) ≤ 2 * sp G.S.L G.S.k j := by
    have := Lattices.sp_pos (k := G.S.k) G.S.Lpos j; positivity
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have ha' : (0 : ℝ) ≤ 2 * sp G.S'.L G.S'.k j := by rw [hsp]; exact ha
  have e1 := diam_cell_iff (p := ellT G.T'.L G.T'.mT) ha' hs' (G.S'.ef z')
  have e2 := diam_cell_iff (p := ellT G.T.L G.T.mT) ha hs (G.S.ef z)
  exact and_congr Iff.rfl (e1.trans (by rw [hsp]; exact e2.symm))

end WGrid
end GridMaps

end CoreLean
