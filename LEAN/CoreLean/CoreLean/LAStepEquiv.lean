module

public import CoreLean.LAStepCells
public import CoreLean.LACellEquiv
public import CoreLean.LAStepIdx

@[expose] public section

/-! # The cubes of the step in a union of cells and in its image

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the gauge-fixing terms of `𝐕_g(Y)` are indexed by
the cubes of the step whose `4⁴` cells lie in `Y` (`Vg`, the filter `Y_c(□) ⊆ Y`). For a finite set `Y` of cells of
`π_n` whose fine sites lie in `X̂`, these cubes are in bijection with the cubes of the second setting whose cells lie in
the image `Y'` of `Y` (`stepCubesEquiv`): the cube `k` goes to the cube `k'` with `sk' = τ(sk)` (`stepFwd`), whose cells
are the images of the cells of `k` (`stepCells_map`); conversely, for a cube `k'` with its cells in `Y'`, the cell
`sk' = τ(c)`, `c ∈ Y`, is `sk` for a cube `k` (`stepIdxOf`), and the fine site of each cell `sk' + s(j − 1)` is the image
of a fine site of `X̂`, which is then the fine site of the cell `sk + s(j − 1)` (`GridMap.ofs_mem_image_iff`), so that the
cells of `k` are the cells of `Y` with these images.
* `stepCell_ef`, `stepSide_eq_piSide`, `stepSide_eq_P`, `c0`, `c0_mem`, `c0_image_lat`, `stepFwd`, `stepFwd_spec`, `stepFwd_cells`, `stepCubesEquiv`,
  `stepCubesEquiv_apply`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A cell of a cube of the step is the point of a shifted fine site.** -/
lemma stepCell_ef (T : SeqDom) (P : ℕ) (s : ℝ) (hs : s = (P : ℝ) * SequenceAverages.a0 T) (k : Fin 4 → ℕ)
    (y₀ : Site (SequenceAverages.N0 T)) (hk : ∀ ν, T.ef y₀ ν = ((s * (k ν : ℝ) : ℝ) : AddCircle (ellT T.L T.mT)))
    (hsm : 2 * (2 * P) < SequenceAverages.N0 T) (j : Fin 4 → Fin 4) :
    (fun ν => ((((k ν : ℝ) + ((j ν : ℕ) : ℝ) - 1) * s : ℝ) : AddCircle (ellT T.L T.mT))) =
      T.ef (ofs y₀ (fun ν => (P : ℤ) * (((j ν : ℕ) : ℤ) - 1))) := by
  have hsmall : ∀ i, 2 * |(P : ℤ) * (((j i : ℕ) : ℤ) - 1)| < (SequenceAverages.N0 T : ℤ) := fun i => by
    have hj := (j i).2
    have h1 : |(((j i : ℕ) : ℤ) - 1)| ≤ 2 := by rw [abs_le]; constructor <;> omega
    have hP0 : (0 : ℤ) ≤ P := Int.natCast_nonneg _
    have h2 : |(P : ℤ) * (((j i : ℕ) : ℤ) - 1)| ≤ (P : ℤ) * 2 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 hP0
    have h3 : (2 * (2 * P) : ℤ) < (SequenceAverages.N0 T : ℤ) := by exact_mod_cast hsm
    linarith only [h2, h3]
  funext ν
  rw [ef_ofs T y₀ _ hsmall ν, hk ν, ← AddCircle.coe_add]
  congr 1
  rw [hs]
  push_cast
  ring

namespace WGrid

variable {G : WGrid}

/-- `s = Ma_m` is the side of the cubes of `π_m`, in the second setting with the same `M`. -/
lemma stepSide_eq_piSide (hmM : G.S'.mM = G.S.mM) (m : ℕ) :
    stepSide (oldSeq G.S' G.n) m = piSide (S := G.T') G.S.mM m := by
  unfold stepSide piSide gridSide
  show (G.S'.L : ℝ) ^ G.S'.mM * sp G.S'.L G.S'.k m = ((G.S'.L ^ G.S.mM : ℕ) : ℝ) * sp G.S'.L G.S'.k m
  rw [hmM]; push_cast; rfl

/-- `s = Pa₀`, `P = L^{m_M+m}`. -/
lemma stepSide_eq_P (S : SeqDom) (n m : ℕ) :
    stepSide (oldSeq S n) m = ((S.L ^ (S.mM + m) : ℕ) : ℝ) * SequenceAverages.a0 (oldSeq S n) := by
  unfold stepSide sp
  show (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ m * eta S.L S.k) = _
  push_cast; rw [pow_add, mul_assoc]; rfl

variable (hmM : G.S'.mM = G.S.mM) {m : ℕ} (hm : m ≤ G.S.k)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + m) ∣ SequenceAverages.N0 G.T')
  (hsm : 2 * (2 * G.S.L ^ (G.S.mM + m)) < SequenceAverages.N0 G.T)
  (hsm' : 2 * (2 * G.S.L ^ (G.S.mM + m)) < SequenceAverages.N0 G.T')
  (Y : Finset (Tor (ellT G.T.L G.T.mT)))
  (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM m) ∧ crd G.T 0 c ∈ G.X)

/-- The cell `sk` of a cube of the step. -/
def c0 (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) : Tor (ellT G.T.L G.T.mT) :=
  fun ν => ((stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T.L G.T.mT))

/-- The cell `sk` is a cell of the cube `k`. -/
lemma c0_mem (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) : c0 k ∈ stepCells (oldSeq G.S G.n) m k := by
  unfold stepCells
  refine Finset.mem_image.2 ⟨fun _ => 1, Finset.mem_univ _, ?_⟩
  funext ν
  show (((((k ν : ℕ) : ℝ) + (((1 : Fin 4) : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S G.n) m : ℝ) :
    AddCircle (ellT G.T.L G.T.mT)) = _
  congr 1
  simp only [Fin.val_one, Nat.cast_one]
  ring

include hmM hvd hdN hdN' hY in
/-- The image of the cell `sk` of a cube with its cells in `Y` lies on the lattice of the cells of the image. -/
lemma c0_image_lat (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) (hk : stepCells (oldSeq G.S G.n) m k ⊆ Y) :
    G.cellMap (c0 k) ∈ Lat (ellT G.T'.L G.T'.mT) (stepSide (oldSeq G.S' G.n) m) := by
  rw [stepSide_eq_piSide hmM]
  obtain ⟨h1, h2⟩ := hY _ (hk (c0_mem k))
  exact G.cellMap_lat hvd hdN hdN' h1 h2

/-- **The cube of the image** of a cube with its cells in `Y`. -/
def stepFwd (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) (hk : stepCells (oldSeq G.S G.n) m k ⊆ Y) :
    Fin 4 → Fin (stepQ (oldSeq G.S' G.n) m) :=
  stepIdxOf (oldSeq G.S' G.n) (G.cellMap (c0 k)) (c0_image_lat hmM hvd hdN hdN' Y hY k hk)

/-- `s = Ma_m` as the side of the cubes of `π_m` in the first setting. -/
lemma stepSide_eq_piSide₁ (m : ℕ) : stepSide (oldSeq G.S G.n) m = piSide (S := G.T) G.S.mM m := by
  unfold stepSide piSide gridSide
  show (G.S.L : ℝ) ^ G.S.mM * sp G.S.L G.S.k m = ((G.S.L ^ G.S.mM : ℕ) : ℝ) * sp G.S.L G.S.k m
  push_cast; rfl

include hm in
/-- **The image of the corner cell is the corner cell of the image cube.** -/
lemma stepFwd_spec (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) (hk : stepCells (oldSeq G.S G.n) m k ⊆ Y) (ν : Fin 4) :
    G.T'.ef (G.τ.map (crd G.T 0 (c0 k))) ν =
      ((stepSide (oldSeq G.S' G.n) m * ((stepFwd hmM hvd hdN hdN' Y hY k hk ν : ℕ) : ℝ) : ℝ) :
        AddCircle (ellT G.T'.L G.T'.mT)) :=
  stepIdxOf_spec (oldSeq G.S' G.n) (by show m ≤ G.S'.k; rw [G.hk]; exact hm) (G.cellMap (c0 k)) _ ν

include hsm hsm' hm in
/-- **The cells of the image cube are the images of the cells.** -/
lemma stepFwd_cells (k : Fin 4 → Fin (stepQ (oldSeq G.S G.n) m)) (hk : stepCells (oldSeq G.S G.n) m k ⊆ Y) :
    stepCells (oldSeq G.S' G.n) m (stepFwd hmM hvd hdN hdN' Y hY k hk) =
      (stepCells (oldSeq G.S G.n) m k).image G.cellMap := by
  obtain ⟨hl, hX0⟩ := hY _ (hk (c0_mem k))
  have hk0 : ∀ ν, G.T.ef (crd G.T 0 (c0 k)) ν =
      ((stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T.L G.T.mT)) := fun ν => by
    rw [ef_crd_of_lat G.T (k := G.S.L ^ (G.S.mM + m)) (by have := hl; rw [piSide_eq_a0] at this; exact this)]
    rfl
  refine stepCells_map hmM k _ (crd G.T 0 (c0 k)) hX0 hk0 (stepFwd_spec hmM hm hvd hdN hdN' Y hY k hk) (fun j => ?_)
    hsm hsm'
  have he := stepCell_ef G.T (G.S.L ^ (G.S.mM + m)) (stepSide (oldSeq G.S G.n) m) (stepSide_eq_P G.S G.n m)
    (fun ν => (k ν : ℕ)) (crd G.T 0 (c0 k)) hk0 hsm j
  have hmem : (fun ν => (((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S G.n) m : ℝ) :
      AddCircle (ellT G.T.L G.T.mT))) ∈ Y := hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [he] at hmem
  have := (hY _ hmem).2
  rwa [crd_ef0] at this

include hm hsm hsm' in
/-- **The cubes of the step with their cells in `Y` and in its image** (see the module documentation). -/
def stepCubesEquiv :
    {k // k ∈ (Finset.univ : Finset (Fin 4 → Fin (stepQ (oldSeq G.S G.n) m))).filter
      (fun k => stepCells (oldSeq G.S G.n) m k ⊆ Y)} ≃
    {k' // k' ∈ (Finset.univ : Finset (Fin 4 → Fin (stepQ (oldSeq G.S' G.n) m))).filter
      (fun k' => stepCells (oldSeq G.S' G.n) m k' ⊆ Y.image G.cellMap)} :=
  Equiv.ofBijective (fun k => ⟨stepFwd hmM hvd hdN hdN' Y hY k.1 (Finset.mem_filter.1 k.2).2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [stepFwd_cells hmM hm hvd hdN hdN' hsm hsm' Y hY]
        exact Finset.image_subset_image (Finset.mem_filter.1 k.2).2⟩⟩)
    ⟨fun k₁ k₂ h => by
      have hk₁ := (Finset.mem_filter.1 k₁.2).2
      have hk₂ := (Finset.mem_filter.1 k₂.2).2
      have h' : stepFwd hmM hvd hdN hdN' Y hY k₁.1 hk₁ = stepFwd hmM hvd hdN hdN' Y hY k₂.1 hk₂ :=
        congrArg Subtype.val h
      obtain ⟨hl₁, hX₁⟩ := hY _ (hk₁ (c0_mem k₁.1))
      obtain ⟨hl₂, hX₂⟩ := hY _ (hk₂ (c0_mem k₂.1))
      have hc : G.cellMap (c0 k₁.1) = G.cellMap (c0 k₂.1) := by
        funext ν
        have e₁ := stepFwd_spec hmM hm hvd hdN hdN' Y hY k₁.1 hk₁ ν
        have e₂ := stepFwd_spec hmM hm hvd hdN hdN' Y hY k₂.1 hk₂ ν
        show G.T'.ef (G.τ.map (crd G.T 0 (c0 k₁.1))) ν = G.T'.ef (G.τ.map (crd G.T 0 (c0 k₂.1))) ν
        rw [e₁, e₂, h']
      have h0 := G.cellMap_injOnL hl₁ hl₂ hX₁ hX₂ hc
      exact Subtype.ext (stepIdx_unique (oldSeq G.S G.n) hm k₁.1 k₂.1 fun ν => congrFun h0 ν),
    fun k' => by
      have hk' := (Finset.mem_filter.1 k'.2).2
      have hm' : m ≤ (oldSeq G.S' G.n).k := by show m ≤ G.S'.k; rw [G.hk]; exact hm
      obtain ⟨c, hcY, hce⟩ := Finset.mem_image.1 (hk' (by
        have := StepCubes.corner_mem_stepCells (oldSeq G.S' G.n) m k'.1
        simp only [mul_comm] at this
        exact this))
      obtain ⟨hcl, hcX⟩ := hY c hcY
      have hcl' : c ∈ Lat (ellT (oldSeq G.S G.n).L (oldSeq G.S G.n).mT) (stepSide (oldSeq G.S G.n) m) := by
        rw [stepSide_eq_piSide₁]; exact hcl
      set k := stepIdxOf (oldSeq G.S G.n) c hcl' with hkdef
      have hck : c0 k = c := by
        funext ν; exact (stepIdxOf_spec (oldSeq G.S G.n) hm c hcl' ν).symm
      set y₀ := crd G.T 0 c with hy₀
      have hk0 : ∀ ν, G.T.ef y₀ ν =
          ((stepSide (oldSeq G.S G.n) m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T.L G.T.mT)) := fun ν => by
        rw [hy₀, ef_crd_of_lat G.T (k := G.S.L ^ (G.S.mM + m)) (by have := hcl; rw [piSide_eq_a0] at this; exact this)]
        exact (stepIdxOf_spec (oldSeq G.S G.n) hm c hcl' ν)
      have hk0' : ∀ ν, G.T'.ef (G.τ.map y₀) ν =
          ((stepSide (oldSeq G.S' G.n) m * ((k'.1 ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) := fun ν => by
        show G.cellMap c ν = _
        rw [hce]
        rfl
      have hs' : stepSide (oldSeq G.S' G.n) m = ((G.S.L ^ (G.S.mM + m) : ℕ) : ℝ) * SequenceAverages.a0 G.T' := by
        rw [stepSide_eq_P G.S' G.n m, G.hL, hmM]; rfl
      -- the cells of `k` lie in `Y`
      have hcells : stepCells (oldSeq G.S G.n) m k ⊆ Y := fun x hx => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
        have he := stepCell_ef G.T (G.S.L ^ (G.S.mM + m)) (stepSide (oldSeq G.S G.n) m) (stepSide_eq_P G.S G.n m)
          (fun ν => (k ν : ℕ)) y₀ hk0 hsm j
        have he' := stepCell_ef G.T' (G.S.L ^ (G.S.mM + m)) (stepSide (oldSeq G.S' G.n) m) hs'
          (fun ν => (k'.1 ν : ℕ)) (G.τ.map y₀) hk0' hsm' (j ∘ G.τ.σ.symm)
        obtain ⟨cj, hcjY, hcje⟩ := Finset.mem_image.1 (hk' (Finset.mem_image_of_mem _ (Finset.mem_univ (j ∘ G.τ.σ.symm))))
        have hcje2 : G.cellMap cj = G.T'.ef (ofs (G.τ.map y₀) ((fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) *
            (((j ν : ℕ) : ℤ) - 1)) ∘ G.τ.σ.symm)) := hcje.trans he'
        obtain ⟨hcjl, hcjX⟩ := hY cj hcjY
        have hτ : G.τ.map (crd G.T 0 cj) = ofs (G.τ.map y₀) ((fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) *
            (((j ν : ℕ) : ℤ) - 1)) ∘ G.τ.σ.symm) := ef_inj (S := G.T') hcje2
        have hsmall : ∀ i, 2 * |((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j i : ℕ) : ℤ) - 1)| <
            (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j i : ℕ) : ℤ) - 1)| <
            (SequenceAverages.N0 G.T' : ℤ) := fun i => by
          have hj := (j i).2
          have h1 : |(((j i : ℕ) : ℤ) - 1)| ≤ 2 := by rw [abs_le]; constructor <;> omega
          have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) := Int.natCast_nonneg _
          have h2 : |((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j i : ℕ) : ℤ) - 1)| ≤
              ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * 2 := by
            rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left h1 hP0
          have h3 : 2 * (2 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T : ℤ) := by
            exact_mod_cast hsm
          have h4 : 2 * (2 * ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ)) < (SequenceAverages.N0 G.T' : ℤ) := by
            exact_mod_cast hsm'
          constructor <;> linarith only [h2, h3, h4]
        have hmemX : ofs y₀ (fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j ν : ℕ) : ℤ) - 1)) ∈ G.X :=
          (G.τ.ofs_mem_image_iff (A := G.X) subset_rfl hcX (fun i => (hsmall i).1) (fun i => (hsmall i).2)).1
            ⟨_, hcjX, hτ⟩
        have heq : ofs y₀ (fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * (((j ν : ℕ) : ℤ) - 1)) = crd G.T 0 cj :=
          G.τ.injOn hmemX hcjX (by rw [G.τ.map_ofs hcX hmemX (fun i => (hsmall i).1) (fun i => (hsmall i).2), hτ])
        show (fun ν => (((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide (oldSeq G.S G.n) m : ℝ) :
          AddCircle (ellT G.T.L G.T.mT))) ∈ Y
        rw [he, heq, ef_crd_of_lat G.T (k := G.S.L ^ (G.S.mM + m))
          (by have := hcjl; rw [piSide_eq_a0] at this; exact this)]
        exact hcjY
      refine ⟨⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcells⟩⟩, Subtype.ext ?_⟩
      show stepFwd hmM hvd hdN hdN' Y hY k hcells = k'.1
      refine stepIdx_unique (oldSeq G.S' G.n) hm' _ _ fun ν => ?_
      have X : G.T'.ef (G.τ.map (crd G.T 0 (c0 k))) ν =
          ((stepSide (oldSeq G.S' G.n) m * ((k'.1 ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) := by
        rw [hck]; exact hk0' ν
      exact (stepFwd_spec hmM hm hvd hdN hdN' Y hY k hcells ν).symm.trans X⟩

end WGrid

end GridMaps
end CoreLean
