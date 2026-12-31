module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.ScalesShift
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# Two runs at equal data: the average, the sequences of domains and the data

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `def:equal-data`) compares
run A, the Core on the lattices `T^{(0)}, …, T^{(k)}` with a sequence of domains `Ω_0, …, Ω_k`, and
run B, the Core on `T^{(-1)}, T^{(0)}, …, T^{(k)}` with the sequence `𝕋, 𝕋, Ω_1, …, Ω_k`, at the
same data `V`.  Here the scales of run B are counted from `0`, so the scale `j + 1` of run B is the
scale `j` of run A.  The relation of the lattices is `Scales.IsShift` (`Core/ScalesShift.lean`).
This file defines the relation of the two runs for the sequences and the data, and proves the three
facts stated after the definition:

* the plaquettes of the data of the two runs are the same, so `V` is regular for run B iff it is
  regular for run A (`DomainSeq.IsShift.isRegularData_shift_iff`);
* `M^{j+1}_B = M^j_A ∘ M` for the average `M` from `T^{(-1)}` to `T^{(0)}`
  (`Scales.IsShift.fieldAverage_succ`), so `M` maps `𝔙(V)` of run B into `𝔙(V)` of run A
  (`DomainSeq.IsShift.mem_fieldsWithData_shift_iff`, an equivalence);
* `M(X^w) = M(X)^{w'}`, with `w'` the values of `w` at the centres of the blocks
  (`Scales.IsShift.average_gauge`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.IsShift.average`: the average `M` from the fine lattice of run B to
  that of run A.
* `CoreLean.WilsonLoop.DomainSeq.IsShift h D D'`: the domains of `D'` at the scales `j + 1` are the
  preimages of those of `D` at the scales `j`; `DomainSeq.shift h D` is such a sequence.
* `CoreLean.WilsonLoop.Data.shift h X V`: the data of run B which are `V` at the shared scales and
  `X` on the finest lattice, whose layer is empty.
* `CoreLean.WilsonLoop.MinimiserConstants.EqualData`: the hypotheses (H1), (H2) of the comparison.

## Main statements

* `CoreLean.WilsonLoop.DistGE.blockPreimage`: the separation of two sets, lifted to a finer
  lattice.
* `DomainSeq.IsShift.sc_eq`: `j_B(x) = j_A(φ x) + 1`, for the block `φ x` of a site `x`.
* `MinimiserConstants.EqualData.minimalOrbit`, `.minimalOrbit_shift`: `thm:minimiser` applies to
  both runs.
* `MinimiserConstants.exists_equalData`: the hypotheses (H1), (H2) can be met, for every number of
  steps.

## Implementation notes

* **Relations.**  The two runs of an application are given (for instance by two cube systems), so
  the relations take both; a statement is proved by replacing `S'` with `S.succ`.
* **Casts.**  `S'.cellNum (j + 1) = S.cellNum j` (`Scales.IsShift.cellNum_succ`) is not a
  definitional equality.  Fields are transported by `GField.cast` and sites by `Site.cast`, and sets
  of fine sites are lifted by `blockPreimage`, as for labels (`Core/GridLift.lean`).
* **The extra layer.**  The layer of run B at its scale `0` is empty, so its datum `X` enters no
  condition; it is a parameter of `Data.shift`.

## References

* Supplement, `def:equal-data` and the three facts after it, (H1), (H2).
* Core, `def:lattices`, `def:sequence`, `def:regular-data`, `def:average`, `lem:average`(iii),
  `thm:minimiser`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Distances and unions of cubes on a finer lattice -/

section Blocking

variable {n m s : ℕ} [NeZero n]

open Blocks in
/-- **Distances under the blocking**: `s |φ x - φ y|_∞ ≤ |x - y|_∞ + (s - 1)` for the blocks `φ x`,
`φ y` of side `s` of two sites. -/
theorem mul_dinf_blockSite_le (h : s * m = n) (hs : Odd s) (x y : Site n) :
    s * dinf (blockSite s m x) (blockSite s m y) ≤ dinf x y + (s - 1) := by
  let g : CubeGrid n := CubeGrid.ofMul s m hs h
  have hc : dinf (g.centre (g.cubeOf x)) (g.centre (g.cubeOf y)) =
      s * dinf (blockSite s m x) (blockSite s m y) := g.dinf_centre_centre _ _
  have hx : dinf x (g.centre (g.cubeOf x)) ≤ (s - 1) / 2 := g.dinf_centre_cubeOf_le x
  have hy : dinf y (g.centre (g.cubeOf y)) ≤ (s - 1) / 2 := g.dinf_centre_cubeOf_le y
  have h₁ := dinf_triangle (g.centre (g.cubeOf x)) x (g.centre (g.cubeOf y))
  have h₂ := dinf_triangle x y (g.centre (g.cubeOf y))
  rw [dinf_comm _ x] at h₁
  omega

/-- **A separation lifts to a finer lattice**: if the cells of `A` and `B` have a distance greater
than `D`, those of their preimages under the blocking by blocks of side `s` have a distance greater
than `s D` (`eq:separation` for the sequence of run B, Supplement `def:equal-data`). -/
theorem DistGE.blockPreimage (h : s * m = n) (hs : Odd s) {D : ℕ} {A B : Finset (Site m)}
    (hAB : DistGE (D + 1) A B) :
    DistGE (s * D + 1) (blockPreimage s n A) (blockPreimage s n B) := fun x hx y hy ↦ by
  have h₁ := hAB _ (mem_blockPreimage.1 hx) _ (mem_blockPreimage.1 hy)
  have h₂ := mul_dinf_blockSite_le h hs x y
  have h₃ : s * (D + 2) ≤ s * Blocks.dinf (blockSite s m x) (blockSite s m y) :=
    Nat.mul_le_mul_left s (by omega)
  have h₄ := hs.pos
  rw [mul_add] at h₃
  omega

/-- The preimage under the blocking of a union of cubes is a union of cubes of the lifted grid. -/
theorem CubeGrid.IsLift.isUnion_blockPreimage [NeZero m] {g : CubeGrid m} {g' : CubeGrid n}
    (h : CubeGrid.IsLift s g g') {X : Finset (Site m)} (hX : g.IsUnion X) :
    g'.IsUnion (WilsonLoop.blockPreimage s n X) := fun x hx y hy ↦ by
  rw [h.cubeOf, h.mem_sites_cubeEquiv] at hy
  exact mem_blockPreimage.2 (hX _ (mem_blockPreimage.1 hx) hy)

/-- The preimage of the whole lattice is the whole lattice. -/
@[simp]
theorem blockPreimage_univ [NeZero m] : blockPreimage s n (univ : Finset (Site m)) = univ := by
  ext x
  simp

end Blocking

/-! ### The average from the fine lattice of run B to that of run A -/

section Average

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)

/-- The average of the order `j + 1`, in the sizes of two shifted scales. -/
private theorem averagePow_succ_cast {L m m' p p' j : ℕ} [NeZero L] [NeZero m] [NeZero m']
    [NeZero p] [NeZero p'] (em : m = m') (e : p' = L * p) (hm : p = fineSize L m j)
    (hm' : p' = fineSize L m' (j + 1)) (U : GField G p') :
    averagePow G hr L (j + 1) (U.cast hm') =
      (averagePow G hr L j ((blockAverage G hr L (U.cast e)).cast hm)).cast em := by
  subst em hm e
  rfl

namespace Scales.IsShift

variable {S S' : Scales} (h : S.IsShift S')

/-- **The average `M` from `T^{(-1)}`, the fine lattice of run B, to `T^{(0)}`**, that of run A
(Supplement, `def:equal-data`; Core, `def:average`). -/
def average (U : GField G S'.size) : GField G S.size :=
  blockAverage G hr S.L (U.cast h.size_eq)

theorem average_def (U : GField G S'.size) :
    h.average hr U = blockAverage G hr S.L (U.cast h.size_eq) := rfl

/-- The average of the trivial field is trivial. -/
@[simp]
theorem average_one : h.average hr (1 : GField G S'.size) = 1 := by
  rw [average_def, GField.cast_one, blockAverage_one]

/-- **`M^{j+1}_B = M^j_A ∘ M`** (Supplement, the second fact after `def:equal-data`): the average
of the order `j + 1` of run B is the average of the order `j` of run A applied to `M`. -/
theorem fieldAverage_succ {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) (U : GField G S'.size) :
    fieldAverage S' hr (j + 1) hj' U =
      (fieldAverage S hr j hj (h.average hr U)).cast (h.cellNum_succ j).symm := by
  obtain rfl := h.eq_succ
  exact averagePow_succ_cast (L := S.L) hr _ _ _ _ U

/-- `M^{j+1}_B = M^j_A ∘ M` at a bond. -/
theorem fieldAverage_succ_apply_cast {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k)
    (U : GField G S'.size) (μ : Fin 4) (y : Site (S.cellNum j)) :
    fieldAverage S' hr (j + 1) hj' U μ (y.cast (h.cellNum_succ j).symm) =
      fieldAverage S hr j hj (h.average hr U) μ y := by
  rw [h.fieldAverage_succ hr hj, GField.cast_apply_cast]

/-- **The covariance of `M`** (Supplement, the third fact after `def:equal-data`; Core,
`lem:average`(iii)): `M(U^w) = M(U)^{w'}`, with `w'` the restriction of `w` to `T^{(0)}`, the
centres of the blocks. -/
theorem average_gauge (U : GField G S'.size) (w : Site S'.size → G.carrier) :
    h.average hr (U.gauge w) =
      (h.average hr U).gauge fun y ↦ w ((scaleSite S.L y).cast h.size_eq.symm) := by
  rw [average_def, GField.cast_gauge, blockAverage_gauge]
  rfl

end Scales.IsShift

end Average

/-! ### The sequences of domains of the two runs -/

namespace DomainSeq

variable {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT} {R R' : ℕ}

/-- **`D'` is the sequence of run B for the sequence `D` of run A** (Supplement,
`def:equal-data`): `𝕋 ⊃ 𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_k`, its domain of the scale `j + 1` being the domain `Ω_j`
of `D`, read on the finer lattice.  The block sizes and separations are not compared. -/
structure IsShift {he' : e' ≤ S'.mT} (h : S.IsShift S') (D : DomainSeq S e he R)
    (D' : DomainSeq S' e' he' R') : Prop where
  /-- The domain of the scale `j + 1` of run B is `Ω_j`. -/
  Ω_succ : ∀ j, D'.Ω (j + 1) = blockPreimage S.L S'.size (D.Ω j)

/-- **The sequence of run B** for `D`, with the same block size and separation (`isShift_shift`):
the separation at its scale `1` is empty, since `Ω_0 = 𝕋`. -/
def shift (h : S.IsShift S') (D : DomainSeq S e he R) :
    DomainSeq S' e (he.trans_eq h.mT_eq.symm) R where
  Ω
    | 0 => univ
    | j + 1 => blockPreimage S.L S'.size (D.Ω j)
  Ω_zero := rfl
  Ω_succ_subset
    | 0 => subset_univ _
    | j + 1 => (blockPreimage_subset_blockPreimage_iff h.size_eq.symm S.odd_L).2 (D.Ω_succ_subset j)
  Ω_eq_empty
    | 0, hj => absurd hj (Nat.not_lt_zero _)
    | j + 1, hj => by
      rw [h.k_eq] at hj
      change blockPreimage S.L S'.size (D.Ω j) = ∅
      rw [D.Ω_eq_empty j (by omega), blockPreimage_empty]
  isUnion
    | 0, _ => fun _ _ ↦ subset_univ _
    | j + 1, hj => (h.isLift_grid (by have := h.succ_le_k_iff.1 hj; omega) _
        (Nat.add_assoc e j 1).symm).isUnion_blockPreimage (D.isUnion j (h.succ_le_k_iff.1 hj))
  sep
    | 0, h0, _ => absurd h0 (by omega)
    | 1, _, _ => by
      change DistGE _ (blockPreimage S.L S'.size (D.Ω 0))ᶜ _
      rw [D.Ω_zero, blockPreimage_univ, compl_univ]
      exact distGE_empty_left _ _
    | j + 2, _, hj => by
      change DistGE _ (blockPreimage S.L S'.size (D.Ω (j + 1)))ᶜ
        (blockPreimage S.L S'.size (D.Ω (j + 2)))
      rw [← blockPreimage_compl, h.L_eq,
        show R * S.L ^ e * S.L ^ (j + 2) = S.L * (R * S.L ^ e * S.L ^ (j + 1)) by ring]
      exact (D.sep (j + 1) (by omega) (by have := h.k_eq; omega)).blockPreimage
        h.size_eq.symm S.odd_L

theorem isShift_shift (h : S.IsShift S') (D : DomainSeq S e he R) : D.IsShift h (D.shift h) :=
  ⟨fun _ ↦ rfl⟩

namespace IsShift

variable {he' : e' ≤ S'.mT} {h : S.IsShift S'} {D : DomainSeq S e he R}
  {D' : DomainSeq S' e' he' R'} (hD : D.IsShift h D') {j : ℕ}
include hD

/-- The domain of the scale `a_0` of run B is the torus. -/
theorem Ω_one : D'.Ω 1 = univ := by
  rw [hD.Ω_succ, D.Ω_zero, blockPreimage_univ]

/-- A site lies in the domain of the scale `j + 1` of run B iff its block lies in `Ω_j`. -/
theorem mem_Ω_succ_iff {x : Site S'.size} :
    x ∈ D'.Ω (j + 1) ↔ blockSite S.L S.size x ∈ D.Ω j := by
  rw [hD.Ω_succ, mem_blockPreimage]

/-- **The scale of a site**: `j_B(x) = j_A(φ x) + 1`, with the block `φ x` of `x`; so the largest
`j` with `x ∈ Ω_j`, in the numbering of run A, is the scale of the block (Supplement,
`def:equal-data`). -/
theorem sc_eq (x : Site S'.size) :
    D'.toDomSeq.sc x = D.toDomSeq.sc (blockSite S.L S.size x) + 1 := by
  refine (D'.mem_sdiff_iff_eq_sc.1 ?_).symm
  have hx := D.mem_sdiff_sc (blockSite S.L S.size x)
  rw [mem_sdiff] at hx ⊢
  rwa [hD.mem_Ω_succ_iff, hD.mem_Ω_succ_iff]

/-- The centre of the block of a site `y` of the layer `j` lies in the layer `j + 1` of run B. -/
theorem sc_cast_scaleSite (y : Site S.size) :
    D'.toDomSeq.sc ((scaleSite S.L y).cast h.size_eq.symm) = D.toDomSeq.sc y + 1 := by
  have key {m : ℕ} (e : m = S.L * S.size) :
      blockSite S.L S.size ((scaleSite S.L y).cast e.symm) = y := by
    subst e
    exact blockSite_scaleSite S.odd_L y
  rw [hD.sc_eq, key h.size_eq]

/-! ### The layers and the data -/

/-- **The layer of the scale `a_{-1}` is empty**: it has no bonds. -/
theorem layerBonds_zero (h0 : 0 ≤ S'.k) : D'.layerBonds 0 h0 = ∅ :=
  eq_empty_of_forall_notMem fun _ hb ↦
    (D'.mem_layerBonds.1 hb).2.1 (hD.Ω_one ▸ mem_univ _)

/-- The layer of the scale `a_{-1}` has no plaquettes of the data. -/
theorem layerPlaquettes_zero (h0 : 0 ≤ S'.k) : D'.layerPlaquettes 0 h0 = ∅ :=
  eq_empty_of_forall_notMem fun p hp ↦ by
    obtain ⟨-, ⟨x, hx, -⟩, hx'⟩ := D'.mem_layerPlaquettes.1 hp
    exact hx' x hx (hD.Ω_one ▸ mem_univ _)

/-- **The layer of run B of the scale `a_j` is the layer `Γ_j`** (Supplement, the first fact after
`def:equal-data`): its bonds are the bonds of `Γ_j`. -/
theorem cast_mem_layerBonds_succ_iff (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) {μ : Fin 4}
    {y : Site (S.cellNum j)} :
    (μ, y.cast (h.cellNum_succ j).symm) ∈ D'.layerBonds (j + 1) hj' ↔
      (μ, y) ∈ D.layerBonds j hj := by
  simp only [mem_layerBonds, hD.mem_Ω_succ_iff, h.blockSite_centre_cast hj hj',
    h.blockSite_centre_cast_add_unit hj hj']

/-- **The plaquettes of the data of the two runs are the same** (Supplement, the first fact after
`def:equal-data`). -/
theorem cast_mem_layerPlaquettes_succ_iff (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k)
    {y : Site (S.cellNum j)} {μ ν : Fin 4} :
    (y.cast (h.cellNum_succ j).symm, μ, ν) ∈ D'.layerPlaquettes (j + 1) hj' ↔
      (y, μ, ν) ∈ D.layerPlaquettes j hj := by
  simp only [mem_layerPlaquettes, hD.mem_Ω_succ_iff, ← h.image_plaqCornerSites_cast hj hj',
    exists_mem_image, forall_mem_image]

end IsShift

end DomainSeq

/-- **The data of run B** (Supplement, `def:equal-data`: "data `V` on the layers of `S` are data of
both runs"): the datum of the scale `j + 1` is `V_j`, and that of the finest lattice, whose layer is
empty, is `X`. -/
def Data.shift {G : GaugeGroup N} {S S' : Scales} (h : S.IsShift S') (X : GField G (S'.cellNum 0))
    (V : Data G S) : Data G S'
  | 0 => X
  | j + 1 => (V j).cast (h.cellNum_succ j).symm

section Data

variable {G : GaugeGroup N} {S S' : Scales} (h : S.IsShift S') (X : GField G (S'.cellNum 0))
  (V : Data G S)

@[simp]
theorem Data.shift_zero : V.shift h X 0 = X := rfl

@[simp]
theorem Data.shift_succ (j : ℕ) : V.shift h X (j + 1) = (V j).cast (h.cellNum_succ j).symm := rfl

/-- Trivial data of run A, continued by the trivial field, are the trivial data of run B. -/
@[simp]
theorem Data.shift_one : (1 : Data G S).shift h 1 = 1 := by
  funext j
  cases j with
  | zero => rfl
  | succ j => exact GField.cast_one _

end Data

namespace DomainSeq.IsShift

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S S' : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT} {R R' : ℕ}
  {h : S.IsShift S'} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}

/-- The average of a transported field, in the sizes of the two runs. -/
private theorem blockAverage_cast_apply_cast {L m m' p p' : ℕ} [NeZero L] [NeZero m] [NeZero m']
    [NeZero p] [NeZero p'] (ep : p = p') (em : m = m') (hm : p = L * m) (hm' : p' = L * m')
    (F : GField G p) (μ : Fin 4) (y : Site m) :
    blockAverage G hr L ((F.cast ep).cast hm') μ (y.cast em) =
      blockAverage G hr L (F.cast hm) μ y := by
  subst em ep hm
  rfl

variable (hD : D.IsShift h D') (X : GField G (S'.cellNum 0)) (V : Data G S)
include hD

/-- **The data on the plaquettes of the two runs are the same** (Supplement, the first fact after
`def:equal-data`): `V_j` on the bonds which meet `Ω_j`, and the average `M(V_{j-1})` on the
others. -/
theorem dataPlaqField_shift_succ {j : ℕ} (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) :
    dataPlaqField hr D' (V.shift h X) (j + 1) hj' =
      (dataPlaqField hr D V j hj).cast (h.cellNum_succ j).symm := by
  funext μ y
  obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_succ j).symm y
  rw [GField.cast_apply_cast]
  cases j with
  | zero =>
    exact (dataPlaqField_apply_of_mem hr D' _ hj' (b := (μ, _))
      (Or.inl (hD.Ω_one ▸ mem_univ _))).trans (GField.cast_apply_cast _ _ _ _)
  | succ i =>
    obtain rfl := h.eq_succ
    simp only [dataPlaqField, hD.mem_Ω_succ_iff, h.blockSite_centre_cast hj hj',
      h.blockSite_centre_cast_add_unit hj hj']
    split_ifs
    · exact GField.cast_apply_cast _ _ _ _
    · exact blockAverage_cast_apply_cast (L := S.L) hr _ _ _ _ (V i) μ y

/-- **The data `V` are regular for run B with a constant iff they are regular for run A with it**
(Supplement, the first fact after `def:equal-data`), on every support `W` of run A and its
preimage. -/
theorem isRegularData_shift_iff {W : Finset (Site S.size)} {ε : ℝ} :
    IsRegularData hr D' (blockPreimage S.L S'.size W) (V.shift h X) ε ↔
      IsRegularData hr D W V ε := by
  have key : ∀ (j : ℕ) (hj : j ≤ S.k) (hj' : j + 1 ≤ S'.k) (y : Site (S.cellNum j)) (μ ν : Fin 4),
      (DomainSeq.plaqCornerSites (j + 1) hj' (y.cast (h.cellNum_succ j).symm, μ, ν) ⊆
          blockPreimage S.L S'.size W ↔ DomainSeq.plaqCornerSites j hj (y, μ, ν) ⊆ W) ∧
        plaqDev (dataPlaqField hr D' (V.shift h X) (j + 1) hj')
            (y.cast (h.cellNum_succ j).symm, μ, ν) =
          plaqDev (dataPlaqField hr D V j hj) (y, μ, ν) := fun j hj hj' y μ ν ↦ by
    refine ⟨?_, ?_⟩
    · rw [← h.image_plaqCornerSites_cast hj hj', image_subset_iff]
      simp only [subset_iff, mem_blockPreimage]
    · rw [hD.dataPlaqField_shift_succ hr X V hj]
      ext
      rw [coe_plaqDev, coe_plaqDev, GField.toConfig_cast, plaq_cast]
  constructor
  · rintro H j hj ⟨y, μ, ν⟩ hp hpW
    have hj' := h.succ_le_k_iff.2 hj
    obtain ⟨h₁, h₂⟩ := key j hj hj' y μ ν
    rw [← h₂]
    exact H (j + 1) hj' _ ((hD.cast_mem_layerPlaquettes_succ_iff hj hj').2 hp) (h₁.2 hpW)
  · rintro H (_ | j) hj' ⟨y, μ, ν⟩ hp hpW
    · simp [hD.layerPlaquettes_zero] at hp
    · have hj := h.succ_le_k_iff.1 hj'
      obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_succ j).symm y
      obtain ⟨h₁, h₂⟩ := key j hj hj' y μ ν
      rw [h₂]
      exact H j hj _ ((hD.cast_mem_layerPlaquettes_succ_iff hj hj').1 hp) (h₁.1 hpW)

/-- The regularity of the data of the two runs on the torus. -/
theorem isRegularData_shift_univ_iff {ε : ℝ} :
    IsRegularData hr D' univ (V.shift h X) ε ↔ IsRegularData hr D univ V ε := by
  rw [← hD.isRegularData_shift_iff hr X V, blockPreimage_univ]

/-- **`U ∈ 𝔙(V)` of run B iff `M(U) ∈ 𝔙(V)` of run A** (Supplement, the second fact after
`def:equal-data`: `M^j(M(U)) = M^{j+1}(U) = V` on `Γ_j`). -/
theorem mem_fieldsWithData_shift_iff {B : GField G S'.size} {U : SupportField G univ} :
    U ∈ fieldsWithData hr D' univ (V.shift h X) ↔
      SupportField.restrict univ (h.average hr (U.extend B)) ∈ fieldsWithData hr D univ V := by
  have hU (B' : GField G S'.size) : U.extend B' = U.extend B :=
    SupportField.extend_congr_background (fun b hb ↦ absurd (by simp [bondsIn_univ]) hb) U
  simp only [fieldsWithData, Set.mem_ofPred_eq, SupportField.extend_restrict_univ, mem_univ,
    true_implies, hU]
  constructor
  · rintro H j hj ⟨μ, y⟩ hb
    have hj' := h.succ_le_k_iff.2 hj
    have := H (j + 1) hj' _ ((hD.cast_mem_layerBonds_succ_iff hj hj').2 hb)
    rwa [h.fieldAverage_succ_apply_cast hr hj, Data.shift_succ, GField.cast_apply_cast] at this
  · rintro H (_ | j) hj' ⟨μ, y⟩ hb
    · simp [hD.layerBonds_zero] at hb
    · have hj := h.succ_le_k_iff.1 hj'
      obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_succ j).symm y
      rw [h.fieldAverage_succ_apply_cast hr hj, Data.shift_succ, GField.cast_apply_cast]
      exact H j hj _ ((hD.cast_mem_layerBonds_succ_iff hj hj').1 hb)

end DomainSeq.IsShift

/-! ### The hypotheses of the comparison -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The hypotheses (H1), (H2) of the comparison of two runs at equal data** (Supplement, after
`def:equal-data`), at the numbers `K` of `thm:minimiser`, for a sequence of domains `D` of run A
with the block size `M = L^e` and the separation `R`, and data `V`.  The condition `M₁ ≥ 5` of (H1)
holds for every `K` (`MinimiserConstants.ten_le_M₁`). -/
structure EqualData (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (V : Data G S) (ε₁ : ℝ) : Prop where
  /-- The blocking factor is that of the numbers `K`. -/
  L_eq : S.L = L
  /-- (H1): `M ≥ L (R₂ + 1) M₁`. -/
  le_M : L * (K.R₂ + 1) * K.M₁ ≤ L ^ e
  /-- (H1): `R ≥ 27`. -/
  le_R : 27 ≤ R
  /-- (H1): `20 M a_k < ℓ_𝕋`, with `ℓ_𝕋 = 2 L^{m_𝕋}` and `a_k = 1`. -/
  ten_mul_lt : 10 * L ^ e < L ^ S.mT
  /-- (H2): the data are regular with the constant `ε₁`. -/
  isRegularData : IsRegularData hr D univ V ε₁
  /-- (H2): `ε₁ ≤ 1`. -/
  le_one : ε₁ ≤ 1
  /-- (H2): `3 ε₁ ≤ a^v_1`. -/
  three_mul_le : 3 * ε₁ ≤ K.a₁v
  /-- (H2): `40 M ε₁ ≤ a^v_1 R₂ M₁`. -/
  forty_mul_le : 40 * (L : ℝ) ^ e * ε₁ ≤ K.a₁v * K.R₂ * K.M₁

namespace EqualData

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {S S' : Scales}
  {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT} {R : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S' e he' R} {V : Data G S} {ε₁ : ℝ}

theorem nonneg (E : K.EqualData hr D V ε₁) : 0 ≤ ε₁ := E.isRegularData.nonneg

theorem neZero_R (E : K.EqualData hr D V ε₁) : NeZero R := ⟨by have := E.le_R; omega⟩

theorem le_a₁v (E : K.EqualData hr D V ε₁) : ε₁ ≤ K.a₁v := by
  linarith [E.three_mul_le, E.nonneg]

/-- **The separation in the form `eq:equal-data-separation`**: `R M ≥ 27 L (R₂ + 1) M₁`. -/
theorem separation (E : K.EqualData hr D V ε₁) : 27 * (L * (K.R₂ + 1) * K.M₁) ≤ R * L ^ e :=
  Nat.mul_le_mul E.le_R E.le_M

/-- (H1) contains `L R₂M₁ ≤ M` for the block size `M = L^e`. -/
theorem L_mul_le (E : K.EqualData hr D V ε₁) : L * (K.R₂ * K.M₁) ≤ L ^ e := by
  refine le_trans ?_ E.le_M
  rw [← mul_assoc]
  gcongr
  exact Nat.le_succ _

/-- The sequence of run A fits the numbers of `thm:minimiser` (Supplement, after (H2)). -/
theorem fits (E : K.EqualData hr D V ε₁) : K.Fits D := by
  have hL := K.L_pos
  have h₁ : K.R₂ * K.M₁ ≤ L * (K.R₂ + 1) * K.M₁ :=
    Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hL))
  have h₂ : K.eM₁ ≤ e := K.eM₁_le_of_mul_le (h₁.trans E.le_M)
  refine ⟨E.L_eq, h₂, ?_, ?_⟩
  · rw [E.L_eq]
    exact (h₁.trans (Nat.le_mul_of_pos_left _ (by norm_num))).trans E.separation
  · rw [E.L_eq]
    exact (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hL h₂)).trans_lt E.ten_mul_lt

/-- The sequence of run B fits the numbers of `thm:minimiser` (Supplement, after (H2)). -/
theorem fits_shift (E : K.EqualData hr D V ε₁) (h : S.IsShift S') : K.Fits D' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := E.fits
  exact ⟨h.L_eq.trans h₁, h₂, by rwa [h.L_eq], by rwa [h.L_eq, h.mT_eq]⟩

/-- **`thm:minimiser` applies to run A** (Supplement, after (H2)): for the data `V` the minimal
field `U^A` exists in `𝔘(B₃ ε₁)`, and the minimal fields form one orbit. -/
theorem minimalOrbit [NeZero R] (E : K.EqualData hr D V ε₁) (hK : K.IsMinimalOrbit hr hG) :
    MinimalOrbit hr D univ hG K.a₀v K.a₁v K.B₃ :=
  hK.minimalOrbit_univ E.fits

/-- **`thm:minimiser` applies to run B** (Supplement, after (H2)), for every sequence of run B with
the block size and the separation of `D`. -/
theorem minimalOrbit_shift [NeZero R] (E : K.EqualData hr D V ε₁) (hK : K.IsMinimalOrbit hr hG)
    (h : S.IsShift S') : MinimalOrbit hr D' univ hG K.a₀v K.a₁v K.B₃ :=
  hK.minimalOrbit_univ (E.fits_shift h)

/-- **The configurations `U^A`, `U^B` and `Ũ = M(U^B)`** (Supplement, `def:equal-data`, after
(H2)): both runs have minimal fields at the data `V`, in the sets `𝔘(B₃ ε₁)` of their runs, and
`Ũ` lies in the set `𝔙(V)` of run A. -/
theorem exists_isMinimal_pair (E : K.EqualData hr D V ε₁) (hK : K.IsMinimalOrbit hr hG)
    {h : S.IsShift S'} (hD : D.IsShift h D') (X : GField G (S'.cellNum 0)) :
    (∃ UA ∈ regularFields D univ hG (K.B₃ * ε₁), IsMinimal hr D univ hG K.a₀v V UA) ∧
      ∃ UB ∈ regularFields D' univ hG (K.B₃ * ε₁),
        IsMinimal hr D' univ hG K.a₀v (V.shift h X) UB ∧
          SupportField.restrict univ (h.average hr (UB.extend 1)) ∈
            fieldsWithData hr D univ V := by
  have := E.neZero_R
  refine ⟨(E.minimalOrbit hK).criticalOrbit.minimiserExists V ε₁ E.nonneg E.le_a₁v
    E.isRegularData, ?_⟩
  obtain ⟨UB, hU, hmin⟩ := (E.minimalOrbit_shift hK h).criticalOrbit.minimiserExists
    (V.shift h X) ε₁ E.nonneg E.le_a₁v ((hD.isRegularData_shift_univ_iff hr X V).2 E.isRegularData)
  exact ⟨UB, hU, hmin, (hD.mem_fieldsWithData_shift_iff hr X V).1 hmin.1.2⟩

end EqualData

/-- **The hypotheses (H1), (H2) can be met**: for all numbers `K` of `thm:minimiser` with an odd
`L ≥ 3` and every number of steps `k` there are a sequence of domains with the separation `27` and
an `ε₁ > 0` for which the trivial data satisfy them; the domains are the whole torus. -/
theorem exists_equalData (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hodd : Odd L)
    (h3 : 3 ≤ L) (k : ℕ) :
    ∃ (S : Scales) (e : ℕ) (he : e ≤ S.mT) (D : DomainSeq S e he 27) (ε₁ : ℝ),
      S.k = k ∧ 0 < ε₁ ∧ (∀ j ≤ k, D.Ω j = univ) ∧ K.EqualData hr D (1 : Data G S) ε₁ := by
  obtain ⟨e, he⟩ : ∃ e, L * (K.R₂ + 1) * K.M₁ ≤ L ^ e :=
    ⟨_, (Nat.lt_pow_self (n := L * (K.R₂ + 1) * K.M₁) (by omega : 1 < L)).le⟩
  have hR : (0 : ℝ) < K.R₂ := by exact_mod_cast K.R₂_pos
  have hM : (0 : ℝ) < K.M₁ := by exact_mod_cast K.M₁_pos
  have hLe : (0 : ℝ) < (L : ℝ) ^ e := pow_pos (by exact_mod_cast K.L_pos) _
  have ha := K.a₁v_pos
  obtain ⟨ε₁, hε, h₁, h₂, h₃⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ε₁ ≤ K.a₁v / 3 ∧
      ε₁ ≤ K.a₁v * K.R₂ * K.M₁ / (40 * (L : ℝ) ^ e) :=
    ⟨min 1 (min (K.a₁v / 3) (K.a₁v * K.R₂ * K.M₁ / (40 * (L : ℝ) ^ e))), by positivity,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨⟨L, hodd, h3, k, e + 3, by omega⟩, e, Nat.le_add_right e 3,
    DomainSeq.torus _ e _ 27 k le_rfl, ε₁, rfl, hε, fun j hj ↦ DomainSeq.torus_Ω_of_le hj, ?_⟩
  exact
    { L_eq := rfl
      le_M := he
      le_R := le_rfl
      ten_mul_lt := by
        have h0 : 0 < L ^ e := pow_pos K.L_pos _
        have : 27 ≤ L ^ 3 := Nat.pow_le_pow_left h3 3
        change 10 * L ^ e < L ^ (e + 3)
        rw [pow_add]
        nlinarith
      isRegularData := (isRegularData_one hr _ _).mono hε.le
      le_one := h₁
      three_mul_le := by linarith
      forty_mul_le := by
        rw [le_div_iff₀ (by positivity)] at h₃
        linarith }

end MinimiserConstants

end WilsonLoop

end CoreLean
