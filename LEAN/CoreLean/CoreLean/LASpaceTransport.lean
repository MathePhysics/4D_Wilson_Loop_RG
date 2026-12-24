module

public import CoreLean.GridOps
public import CoreLean.KindsData
public import CoreLean.LATripleTransport
public import CoreLean.GridDetLoc1

@[expose] public section

/-! # The supported forms and the rows of a set under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. For a bundled setting `G` with the grid map `τ`
of `X`, a set `Z` of points of the first torus whose fine sites lie in `X`, and the set `Z'` of the second torus whose
fine sites are their images (`τ(𝐞⁻¹Z) = 𝐞⁻¹Z'`):
* a site `x ∈ X` is the first end of a bond of `Z` iff `τx` is one of `Z'` (`bondsOf_map_iff`): `τ` keeps the offsets
  of the sites of `X` (`GridMap.map_ofs`, `GridMap.ofs_mem_image_iff`);
* the transport `τ_*` of the `1`-forms sends the supported forms of `Z` to those of `Z'` (`spaceMap`, a linear map,
  `spaceMap_val`, `spaceMap_apply`);
* the rows of `Z'` are the images `(j, τc₋, μ)` of the rows of `Z` (`lbMap_mem_rows`, `rows_surj`), and the transport
  of data on the bonds of the layers sends data on the rows of `Z` to data on those of `Z'` (`zRowMap`,
  `zRowMap_apply`);
* two sums over the sites of the two tori agree when the summands vanish outside a set `W ⊂ X` and its image and agree at
  corresponding sites (`sum_transport`).
* `two_lt_N0`, `map_add_unitZ`, `bondsOf_map_iff`, `spaceMap`, `zRowMap`, `sum_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths

namespace WGrid

variable (G : WGrid) {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- `2 < N₀` in both settings. -/
lemma two_lt_N0 : (2 : ℤ) < (SequenceAverages.N0 G.T : ℤ) ∧ (2 : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have h1 := G.hsm40
  have h2 := G.hsm40'
  have hp : 1 ≤ G.S.L ^ (G.mw + G.n) := Nat.one_le_pow _ _ G.S.Lpos
  constructor
  · have : 2 < SequenceAverages.N0 G.T := by
      show 2 < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast this
  · have : 2 < SequenceAverages.N0 G.T' := by
      show 2 < SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC'); omega
    exact_mod_cast this

lemma single_smallN (μ i : Fin 4) :
    2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) ∧
      2 * |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := by
  have h := G.two_lt_N0
  have h1 : |(Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := by
    by_cases hi : i = μ
    · subst hi; simp
    · simp [Pi.single_apply, hi]
  constructor <;> omega

/-- **`τ` carries the steps `e_μ` to the steps `e_{σμ}`** at sites of `X` whose neighbours lie in `X`. -/
lemma map_add_unitZ {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {μ : Fin 4}
    (hx' : x + unit (SequenceAverages.N0 G.T) μ ∈ G.X) :
    G.τ.map (x + unit (SequenceAverages.N0 G.T) μ) = G.τ.map x + unit (SequenceAverages.N0 G.T') (G.τ.σ μ) := by
  rw [add_unit_eq_ofs, add_unit_eq_ofs]
  rw [add_unit_eq_ofs] at hx'
  exact (G.τ.map_ofs hx hx' (fun i => (G.single_smallN μ i).1) (fun i => (G.single_smallN μ i).2)).trans
    (congrArg (ofs (G.τ.map x)) (single_comp_symm G.τ.σ μ 1))

variable {G} {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))}

/-- A site of `X` lies in `𝐞⁻¹Z` iff its image lies in `𝐞⁻¹Z'`. -/
lemma mem_Z_map_iff (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.τ.map x ∈ G.T'.ef ⁻¹' Z' ↔ x ∈ G.T.ef ⁻¹' Z := by
  rw [← hZZ]
  exact G.τ.injOn.mem_image_iff hZX hx

/-- **The bonds of `Z` and of `Z'` correspond.** -/
lemma bondsOf_map_iff (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (μ : Fin 4) :
    G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' Z') (G.τ.σ μ) ↔ x ∈ bondsOf (G.T.ef ⁻¹' Z) μ := by
  show (G.τ.map x ∈ G.T'.ef ⁻¹' Z' ∧ G.τ.map x + unit _ (G.τ.σ μ) ∈ G.T'.ef ⁻¹' Z') ↔
    (x ∈ G.T.ef ⁻¹' Z ∧ x + unit _ μ ∈ G.T.ef ⁻¹' Z)
  have e : ofs (G.τ.map x) (Pi.single (G.τ.σ μ) 1) = ofs (G.τ.map x) (Pi.single μ 1 ∘ G.τ.σ.symm) :=
    congrArg (ofs (G.τ.map x)) (single_comp_symm G.τ.σ μ 1).symm
  rw [mem_Z_map_iff hZX hZZ hx, add_unit_eq_ofs, add_unit_eq_ofs, e, ← hZZ,
    G.τ.ofs_mem_image_iff hZX hx (fun i => (G.single_smallN μ i).1) (fun i => (G.single_smallN μ i).2)]

/-- A site of the image of `𝐞⁻¹Z` is the image of a site of `𝐞⁻¹Z`. -/
lemma exists_of_mem_Z' (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    {y : Site (SequenceAverages.N0 G.T')} (hy : y ∈ G.T'.ef ⁻¹' Z') :
    ∃ x, x ∈ G.T.ef ⁻¹' Z ∧ G.τ.map x = y := by
  rw [← hZZ] at hy
  exact hy

/-- The supported transport of a supported form. -/
lemma transportF1_piF1 (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : Form1 N (SequenceAverages.N0 G.T))
    (hA : piF1 hG (G.T.ef ⁻¹' Z) A = A) :
    piF1 hG (G.T'.ef ⁻¹' Z') (G.τ.transportF1 (G.T.ef ⁻¹' Z) A) = G.τ.transportF1 (G.T.ef ⁻¹' Z) A := by
  classical
  funext μ' y
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  show (bondsOf (G.T'.ef ⁻¹' Z') (G.τ.σ μ)).indicator
      (fun x => piProj hG (G.τ.transportF1 (G.T.ef ⁻¹' Z) A (G.τ.σ μ) x)) y =
    G.τ.transportF1 (G.T.ef ⁻¹' Z) A (G.τ.σ μ) y
  rw [GridMap.transportF1_apply]
  by_cases hex : ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxZ, hxX⟩, rfl⟩ := hex
    have hAx := congrFun (congrFun hA μ) x
    rw [G.τ.transportL_map_mem _ hxX hxZ]
    by_cases hb : x ∈ bondsOf (G.T.ef ⁻¹' Z) μ
    · have hb' := (bondsOf_map_iff hZX hZZ hxX μ).2 hb
      rw [Set.indicator_of_mem hb', G.τ.transportL_map_mem _ hxX hxZ]
      show piProj hG (A μ x) = A μ x
      have e : piF1 hG (G.T.ef ⁻¹' Z) A μ x = piProj hG (A μ x) :=
        Set.indicator_of_mem (f := fun x => piProj hG (A μ x)) hb
      rw [← e, hAx]
    · have hb' : G.τ.map x ∉ bondsOf (G.T'.ef ⁻¹' Z') (G.τ.σ μ) := fun h => hb ((bondsOf_map_iff hZX hZZ hxX μ).1 h)
      rw [Set.indicator_of_notMem hb']
      have e : piF1 hG (G.T.ef ⁻¹' Z) A μ x = 0 :=
        Set.indicator_of_notMem (f := fun x => piProj hG (A μ x)) hb
      rw [← hAx, e]
  · rw [G.τ.transportL_nmem _ hex]
    have hb' : y ∉ bondsOf (G.T'.ef ⁻¹' Z') (G.τ.σ μ) := by
      intro h
      obtain ⟨x, hxZ, hxy⟩ := exists_of_mem_Z' hZZ h.1
      exact hex ⟨x, ⟨hxZ, hZX hxZ⟩, hxy⟩
    exact Set.indicator_of_notMem hb' _

/-- **The transport of the supported forms** of `Z` to those of `Z'`. -/
def spaceMap (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') :
    retainedTripleFineSpace (S := G.T) hG Z →ₗ[ℂ] retainedTripleFineSpace (S := G.T') hG Z' where
  toFun A := ⟨G.τ.transportF1 (G.T.ef ⁻¹' Z) A.val, ⟨G.τ.transportF1 (G.T.ef ⁻¹' Z) A.val,
    transportF1_piF1 hG hZX hZZ A.val (by obtain ⟨B, hB⟩ := A.2; rw [← hB]; exact piF1_idem hG _ B)⟩⟩
  map_add' A B := by
    apply Subtype.ext
    funext μ
    exact (G.τ.transportL (G.T.ef ⁻¹' Z)).map_add (A.val (G.τ.σ.symm μ)) (B.val (G.τ.σ.symm μ))
  map_smul' c A := by
    apply Subtype.ext
    funext μ
    exact (G.τ.transportL (G.T.ef ⁻¹' Z)).map_smul c (A.val (G.τ.σ.symm μ))

lemma spaceMap_val (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) :
    (spaceMap hG hZX hZZ A).val = G.τ.transportF1 (G.T.ef ⁻¹' Z) A.val := rfl

/-- The transported form at the image of a site of `𝐞⁻¹Z`. -/
lemma spaceMap_apply (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) (μ : Fin 4)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.T.ef ⁻¹' Z) :
    (spaceMap hG hZX hZZ A).val (G.τ.σ μ) (G.τ.map x) = A.val μ x :=
  (congrFun (GridMap.transportF1_apply G.τ _ A.val μ) (G.τ.map x)).trans (G.τ.transportL_map_mem _ (hZX hx) hx)

/-- The transported form vanishes at the sites which are not images of sites of `𝐞⁻¹Z`. -/
lemma spaceMap_apply_nmem (hG : GG.LieInput) (hZX : G.T.ef ⁻¹' Z ⊆ G.X)
    (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z') (A : retainedTripleFineSpace (S := G.T) hG Z) (μ : Fin 4)
    {y : Site (SequenceAverages.N0 G.T')} (hy : ¬ ∃ x, x ∈ G.T.ef ⁻¹' Z ∩ G.X ∧ G.τ.map x = y) :
    (spaceMap hG hZX hZZ A).val μ y = 0 :=
  G.τ.transportL_nmem _ hy

/-- **The image of a row of `Z` is a row of `Z'`.** -/
lemma lbMap_mem_rows (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (c : retainedTripleSetRows (S := G.T) Z) (hc : initialFine G.T c.val ∈ G.X) :
    G.lbMap c.val hc ∈ retainedTripleSetRows (S := G.T') Z' := by
  show (G.lbMap c.val hc).1.2.1 ∈ Z'
  have h1 : (G.lbMap c.val hc).1.2.1 = G.T'.ef (initialFine G.T' (G.lbMap c.val hc)) :=
    (ef_initialFine G.T' _).symm
  rw [h1, G.initialFine_lbMap]
  show G.τ.map (initialFine G.T c.val) ∈ G.T'.ef ⁻¹' Z'
  rw [mem_Z_map_iff hZX hZZ hc]
  show G.T.ef (initialFine G.T c.val) ∈ Z
  rw [ef_initialFine]
  exact c.2

/-- The first end of a row of `Z` lies in `X`. -/
lemma initialFine_row_mem (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (c : retainedTripleSetRows (S := G.T) Z) :
    initialFine G.T c.val ∈ G.X :=
  hZX (show G.T.ef (initialFine G.T c.val) ∈ Z by rw [ef_initialFine]; exact c.2)

/-- **Every row of `Z'` is the image of a row of `Z`.** -/
lemma rows_surj (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (hZZ : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (c' : retainedTripleSetRows (S := G.T') Z') :
    ∃ c : retainedTripleSetRows (S := G.T) Z, G.lbMap c.val (initialFine_row_mem hZX c) = c'.val := by
  have hy : initialFine G.T' c'.val ∈ G.T'.ef ⁻¹' Z' := by
    show G.T'.ef (initialFine G.T' c'.val) ∈ Z'
    rw [ef_initialFine]; exact c'.2
  obtain ⟨x, hxZ, hxy⟩ := exists_of_mem_Z' hZZ hy
  obtain ⟨c, hc, hcc⟩ := G.lbMap_surj c'.val (hZX hxZ) hxy.symm
  have hcx : initialFine G.T c = x := by
    have h1 := congrArg (initialFine G.T') hcc
    rw [G.initialFine_lbMap, ← hxy] at h1
    exact G.τ.injOn hc (hZX hxZ) h1
  have hcZ : c ∈ retainedTripleSetRows (S := G.T) Z := by
    show c.1.2.1 ∈ Z
    rw [← ef_initialFine G.T c, hcx]
    exact hxZ
  exact ⟨⟨c, hcZ⟩, hcc⟩

/-- **The transport of data on the rows** of `Z` to the rows of `Z'`. -/
def zRowMap (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ) :
    retainedTripleSetRows (S := G.T') Z' → Matrix (Fin N) (Fin N) ℂ :=
  fun c' => G.transportD (extRows Z ν) c'.val

/-- The transported data at the image of a row are the data at the row. -/
lemma zRowMap_apply (hZX : G.T.ef ⁻¹' Z ⊆ G.X) (ν : retainedTripleSetRows (S := G.T) Z → Matrix (Fin N) (Fin N) ℂ)
    (c : retainedTripleSetRows (S := G.T) Z) (c' : retainedTripleSetRows (S := G.T') Z')
    (h : G.lbMap c.val (initialFine_row_mem hZX c) = c'.val) :
    zRowMap (Z' := Z') ν c' = ν c := by
  unfold zRowMap
  rw [← h, G.transportD_map]
  unfold extRows
  rw [dite_cond_eq_true (eq_true c.2)]

/-- **Sums over the two tori** of summands vanishing outside `W ⊂ X` and its image and agreeing at corresponding
sites. -/
lemma sum_transport {M : Type*} [AddCommMonoid M] {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (f : Site (SequenceAverages.N0 G.T) → M) (f' : Site (SequenceAverages.N0 G.T') → M)
    (hf : ∀ x, f x ≠ 0 → x ∈ W) (hf' : ∀ y, f' y ≠ 0 → y ∈ G.τ.map '' W)
    (hff : ∀ x ∈ W, f' (G.τ.map x) = f x) :
    ∑ y, f' y = ∑ x, f x := by
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => G.τ.map x) (fun _ _ _ => Finset.mem_univ _)
    (fun x₁ _ h₁ x₂ _ h₂ h => G.τ.injOn (hW (hf x₁ h₁)) (hW (hf x₂ h₂)) h) (fun y _ hy => ?_)
    (fun x _ hx => (hff x (hf x hx)).symm)
  obtain ⟨x, hxW, rfl⟩ := hf' y hy
  exact ⟨x, Finset.mem_univ _, by rw [← hff x hxW]; exact hy, rfl⟩

end WGrid
end GridMaps
end CoreLean
