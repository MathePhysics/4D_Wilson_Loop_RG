module

public import CoreLean.RemStepCells
public import CoreLean.RemCountCubes
public import CoreLean.LAStepZeta

@[expose] public section

/-! # The cells of a cube of the step under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The map `τ` carries ... the cubes of the step
whose centres lie in `Z`". The `4⁴` cells of `π_n` of the cube of the step with the corner index `k` have the centres
`s(k + j − 1)`, `j ∈ {0, …, 3}⁴` (`stepCells`), which are the points of the fine sites `y₀ + P(j − 1)` with `y₀` the fine
site of `sk` and `s = Pa₀`, `P = L^{m_M+n}` (`ef_ofs`). A grid map carries these fine sites to `τ(y₀) + P(j − 1)`
(`GridMap.map_ofs`, `cellMap_ofs`), so the cells of the cube with the corner index `k'`, `sk' = τ(sk)`, are the images of
the cells of the cube `k` (`stepCells_map`), when the fine sites of the cell centres lie in `X̂`.
* `ef_ofs`, `cellMap_ofs`, `stepCells_map`. -/

open Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **The point of a shifted fine site.** -/
lemma ef_ofs (S : SeqDom) (y : Site (SequenceAverages.N0 S)) (w : Fin 4 → ℤ)
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 S : ℤ)) (ν : Fin 4) :
    S.ef (ofs y w) ν = S.ef y ν + (((w ν : ℝ) * SequenceAverages.a0 S : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have h := ef_sub_vma S (ofs y w) y ν
  rw [vma_ofs_sub y w hw ν] at h
  rw [← h]
  abel

/-- An image over the maps `Fin 4 → Fin 4` is the image over the permuted maps. -/
lemma image_comp_perm {β : Type*} [DecidableEq β] {q : ℕ} (σ : Equiv.Perm (Fin 4)) (F : (Fin 4 → Fin q) → β) :
    Finset.image F Finset.univ = Finset.image (fun j => F (j ∘ σ.symm)) Finset.univ := by
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ => ⟨j ∘ σ, ?_⟩, fun ⟨j, hj⟩ => ⟨_, hj⟩⟩
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]; exact hj

namespace WGrid

variable {G : WGrid}

/-- **The image of the point of a shifted fine site of `X̂`.** -/
lemma cellMap_ofs {y : Site (SequenceAverages.N0 G.T)} (hy : y ∈ G.X) {w : Fin 4 → ℤ} (hyw : ofs y w ∈ G.X)
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.cellMap (G.T.ef (ofs y w)) = G.T'.ef (ofs (G.τ.map y) (w ∘ G.τ.σ.symm)) := by
  unfold cellMap
  rw [crd_ef0, G.τ.map_ofs hy hyw hw hw']

/-- **The cells of the image cube are the images of the cells** (see the module documentation). -/
theorem stepCells_map (hmM : G.S'.mM = G.S.mM) {m : ℕ} (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m))
    (k' : Fin 4 → Fin (stepQ (oldSeq G.S' G.n) m)) (y₀ : Site (SequenceAverages.N0 G.T)) (hy₀ : y₀ ∈ G.X)
    (hk : ∀ ν, G.T.ef y₀ ν = ((stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T.L G.T.mT)))
    (hk' : ∀ ν, G.T'.ef (G.τ.map y₀) ν =
      ((stepSide (oldSeq G.S' G.n) m * ((k' ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)))
    (hX : ∀ j : Fin 4 → Fin 4, ofs y₀ (fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j ν : ℕ) : ℤ) - 1)) ∈ G.X)
    (hsm : 2 * (2 * G.S.L ^ (G.S.mM + m)) < SequenceAverages.N0 G.T)
    (hsm' : 2 * (2 * G.S.L ^ (G.S.mM + m)) < SequenceAverages.N0 G.T') :
    stepCells (oldSeq G.S' G.n) m k' = (stepCells (oldSeq G.S G.n) m k).image G.cellMap := by
  set P : ℕ := G.S.L ^ (G.S.mM + m) with hP
  have hs : stepSide (oldSeq G.S G.n) m = (P : ℝ) * SequenceAverages.a0 G.T := by
    unfold stepSide sp
    show (G.S.L : ℝ) ^ G.S.mM * ((G.S.L : ℝ) ^ m * eta G.S.L G.S.k) = _
    rw [hP]; push_cast; rw [pow_add, mul_assoc]; rfl
  have hs' : stepSide (oldSeq G.S' G.n) m = (P : ℝ) * SequenceAverages.a0 G.T := by
    unfold stepSide sp
    show (G.S'.L : ℝ) ^ G.S'.mM * ((G.S'.L : ℝ) ^ m * eta G.S'.L G.S'.k) = _
    rw [G.hL, G.hk, hmM, hP]; push_cast; rw [pow_add, mul_assoc]; rfl
  have ha0 : SequenceAverages.a0 G.T' = SequenceAverages.a0 G.T := a0_eq_real
  -- the offsets of the cells
  set wj : (Fin 4 → Fin 4) → Fin 4 → ℤ := fun j ν => (P : ℤ) * (((j ν : ℕ) : ℤ) - 1) with hwj
  have hsmall : ∀ j i, 2 * |wj j i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |wj j i| < (SequenceAverages.N0 G.T' : ℤ) :=
    fun j i => by
      have hj := (j i).2
      have hb : |wj j i| ≤ 2 * (P : ℤ) := by
        simp only [hwj, abs_mul, Nat.abs_cast]
        have : |(((j i : ℕ) : ℤ) - 1)| ≤ 2 := by rw [abs_le]; constructor <;> omega
        have hP0 : (0 : ℤ) ≤ P := Int.natCast_nonneg _
        have := mul_le_mul_of_nonneg_left this hP0
        linarith only [this]
      have h1 : (2 * (2 * P) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hsm
      have h2 : (2 * (2 * P) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hsm'
      constructor <;> omega
  -- the cells as the points of the shifted fine sites, in both settings
  have hc1 : ∀ j, (fun ν => ((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S G.n) m :
      AddCircle (ellT G.T.L G.T.mT))) = G.T.ef (ofs y₀ (wj j)) := fun j => by
    funext ν
    rw [ef_ofs G.T y₀ (wj j) (fun i => (hsmall j i).1) ν, hk ν, ← AddCircle.coe_add]
    congr 1
    simp only [hwj]
    rw [hs]
    push_cast
    ring
  have hc2 : ∀ j, (fun ν => ((((k' ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S' G.n) m :
      AddCircle (ellT G.T'.L G.T'.mT))) = G.T'.ef (ofs (G.τ.map y₀) (wj j)) := fun j => by
    funext ν
    rw [ef_ofs G.T' (G.τ.map y₀) (wj j) (fun i => (hsmall j i).2) ν, hk' ν, ← AddCircle.coe_add]
    congr 1
    simp only [hwj]
    rw [hs', ha0]
    push_cast
    ring
  unfold stepCells
  show Finset.image (fun j : Fin 4 → Fin 4 => fun ν => (((((k' ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) *
      stepSide (oldSeq G.S' G.n) m : ℝ) : AddCircle (ellT G.T'.L G.T'.mT))) Finset.univ =
    Finset.image G.cellMap (Finset.image (fun j : Fin 4 → Fin 4 => fun ν => (((((k ν : ℕ) : ℝ) +
      ((j ν : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S G.n) m : ℝ) : AddCircle (ellT G.T.L G.T.mT))) Finset.univ)
  rw [Finset.image_image]
  refine (image_comp_perm G.τ.σ _).trans (Finset.image_congr fun j _ => ?_)
  rw [Function.comp_apply]
  beta_reduce
  rw [hc1 j, hc2 (j ∘ G.τ.σ.symm), cellMap_ofs hy₀ (hX j) (fun i => (hsmall j i).1) (fun i => (hsmall j i).2)]
  rfl

end WGrid

end GridMaps
end CoreLean
