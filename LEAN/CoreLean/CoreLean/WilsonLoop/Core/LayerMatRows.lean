module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.LandauMoveFamily
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# Matrix fields on the layers as upstream's rows — the variables of `thm:background-field`

The background field of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:background-field`) is a function of the rows `B` on the bonds of the layers, with values in
`𝔤` or `𝔤^c`.  Upstream's rows are functions `LBond D.toSeqDom → M_N(ℂ)` on its bonds of the
layers; our fields are functions on the bonds of the lattices `T^{(j)}`.  This file reads a field
of matrices once, as a complex linear map, and the fields of `𝔤` (`DomainSeq.lieRows`,
`DomainSeq.layerRows`) and of `𝔤^c` (`DomainSeq.layerRowsC`) through it.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.matRows`: a matrix field on the lattices `T^{(j)}` as upstream's
  rows: the row at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`.
* `CoreLean.WilsonLoop.DomainSeq.layerMatRows`: the rows of a matrix field of one lattice `T^{(j)}`,
  `0` on the other lattices.
* `CoreLean.WilsonLoop.DomainSeq.layerRowsC`: the rows of a field of `𝔤^c` of one lattice.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.layerMatRows_toLBond_self`, `layerMatRows_toLBond_of_ne`: the rows
  at the bonds of the layer of the field, and of the other layers.
* `CoreLean.WilsonLoop.DomainSeq.norm_layerMatRows_le`: the rows are bounded by the field.
* `CoreLean.WilsonLoop.DomainSeq.layerRows_eq_layerMatRows`: the rows of a field of `𝔤` are those of
  its matrices; `layerRowsC_toLieC`: so are the complex rows of a real field.

## Implementation notes

The rows of fields of `𝔤` (`lieRows`, real linear) are defined in
`Core/BackgroundFieldAnalytic.lean` by the same formula, and are bridged here
(`lieRows_eq_matRows`) rather than redefined, the file having many users.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **Matrix fields on the lattices `T^{(j)}` as upstream's rows** on the bonds of the layers of
`D.toSeqDom`: the row at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`, read as
`Data.toLayer` reads data; a complex linear map. -/
def matRows : ((j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) →ₗ[ℂ] (LBond D.toSeqDom → Mat) where
  toFun B c := B c.scale (c.1.2.2, D.lbondSite c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The rows of a matrix field of the lattice `T^{(j)}`**: the rows (`matRows`) of the field which
is `B` on `T^{(j)}` and `0` on the other lattices; a continuous complex linear map. -/
def layerMatRows (j : ℕ) : (Fin 4 × Site (S.cellNum j) → Mat) →L[ℂ] (LBond D.toSeqDom → Mat) :=
  LinearMap.toContinuousLinearMap
    (D.matRows ∘ₗ LinearMap.single ℂ (fun i ↦ Fin 4 × Site (S.cellNum i) → Mat) j)

variable {D}

@[simp]
theorem matRows_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) (c : LBond D.toSeqDom) :
    D.matRows B c = B c.scale (c.1.2.2, D.lbondSite c) :=
  rfl

theorem layerMatRows_apply (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → Mat) :
    D.layerMatRows j B =
      D.matRows (Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → Mat) j B) :=
  rfl

/-- The row of `B` at the bond `(μ, y)` of the layer `Γ_j` is `B_j(μ, y)`. -/
theorem matRows_toLBond (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → Mat) {j : ℕ} (hj : j ≤ S.k)
    (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.matRows B (D.toLBond hj b hb) = B j b := by
  rw [matRows_apply, D.lbondSite_toLBond]
  rfl

/-- The rows of a field of the lattice `T^{(j)}` at the bond `(μ, y)` of the layer `Γ_j` are
`B(μ, y)`. -/
theorem layerMatRows_toLBond_self {j : ℕ} (hj : j ≤ S.k) (B : Fin 4 × Site (S.cellNum j) → Mat)
    (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    D.layerMatRows j B (D.toLBond hj b hb) = B b := by
  rw [layerMatRows_apply, matRows_toLBond, Pi.single_eq_same]

/-- The rows of a field of the lattice `T^{(j)}` vanish on the bonds of the other layers. -/
theorem layerMatRows_toLBond_of_ne {j i : ℕ} (hi : i ≤ S.k) (hij : i ≠ j)
    (B : Fin 4 × Site (S.cellNum j) → Mat) (b : Fin 4 × Site (S.cellNum i))
    (hb : b ∈ D.layerBonds i hi) : D.layerMatRows j B (D.toLBond hi b hb) = 0 := by
  rw [layerMatRows_apply, matRows_toLBond, Pi.single_eq_of_ne hij]
  rfl

/-- **Each row of a field of one lattice is `0` or a value of the field.** -/
theorem layerMatRows_apply_eq_zero_or (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → Mat)
    (c : LBond D.toSeqDom) : D.layerMatRows j B c = 0 ∨ ∃ b, D.layerMatRows j B c = B b := by
  have key : ∀ i (z : Fin 4 × Site (S.cellNum i)),
      Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → Mat) j B i z = 0 ∨
        ∃ b, Pi.single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → Mat) j B i z = B b :=
    fun i z ↦ by
      rcases eq_or_ne i j with rfl | h
      · exact .inr ⟨z, by rw [Pi.single_eq_same]⟩
      · exact .inl (by rw [Pi.single_eq_of_ne h]; rfl)
  exact key _ _

/-- Each row of a field of one lattice is a value of the field or `0`. -/
theorem layerMatRows_mem {j : ℕ} {s : Set Mat} (hs : 0 ∈ s) {B : Fin 4 × Site (S.cellNum j) → Mat}
    (hB : ∀ b, B b ∈ s) (c : LBond D.toSeqDom) : D.layerMatRows j B c ∈ s := by
  obtain h | ⟨b, h⟩ := D.layerMatRows_apply_eq_zero_or j B c <;> rw [h]
  exacts [hs, hB b]

/-- **The rows of a field of one lattice are bounded by the field**, in the supremum norms. -/
theorem norm_layerMatRows_le (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → Mat) :
    ‖D.layerMatRows j B‖ ≤ ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ ?_
  obtain h | ⟨b, h⟩ := D.layerMatRows_apply_eq_zero_or j B c <;> rw [h]
  exacts [norm_zero.trans_le (norm_nonneg B), norm_le_pi_norm B b]

/-! ### Fields of `𝔤` and of `𝔤^c` -/

/-- The rows of a field of `𝔤` (`lieRows`) are the rows of its matrices. -/
theorem lieRows_eq_matRows (hG : G.LieInput)
    (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.lieRows hG B = D.matRows fun j b ↦ LieSpace.val (B j b) :=
  rfl

/-- The rows of a field of `𝔤` of one lattice (`layerRows`) are the rows of its matrices. -/
theorem layerRows_eq_layerMatRows (hG : G.LieInput) (j : ℕ)
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRows hG j B = D.layerMatRows j fun b ↦ LieSpace.val (B b) := by
  funext c
  rw [layerRows_apply, lieRows_eq_matRows, layerMatRows_apply, matRows_apply, matRows_apply]
  exact congrFun (Pi.apply_single (M := fun i ↦ Fin 4 × Site (S.cellNum i) → LieSpace hG)
    (N := fun i ↦ Fin 4 × Site (S.cellNum i) → Mat) (fun _ B b ↦ LieSpace.val (B b))
    (fun _ ↦ funext fun _ ↦ map_zero _) j B c.scale) _

variable (D) (hG : G.LieInput)

/-- **A field of `𝔤^c` of the lattice `T^{(j)}` as upstream's complex rows** (the variables `B` of
`thm:background-field` with values in `𝔤^c`): the rows (`layerMatRows`) of its matrices; a
continuous complex linear map. -/
def layerRowsC (j : ℕ) :
    (Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) →L[ℂ] (LBond D.toSeqDom → Mat) :=
  (D.layerMatRows j).comp
    (ContinuousLinearMap.pi fun b ↦ (G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj b))

variable {D hG}

theorem layerRowsC_apply (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG) :
    D.layerRowsC hG j B = D.layerMatRows j fun b ↦ (B b : Mat) :=
  rfl

/-- The rows of a field of `𝔤^c` of one lattice lie in the polydisc of the radius of the field. -/
theorem layerRowsC_mem_rowPolydiscC (j : ℕ) {B : Fin 4 × Site (S.cellNum j) → G.lieCSubmodule hG}
    {ρ : ℝ} (hB : ‖B‖ ≤ ρ) : D.layerRowsC hG j B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ := by
  refine ⟨D.layerMatRows_mem (G.lieCSubmodule hG).zero_mem fun b ↦ (B b).2, ?_⟩
  refine (D.norm_layerMatRows_le j _).trans (le_trans ?_ hB)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b ↦ norm_le_pi_norm B b

/-- **The complex rows of a real field are its real rows** (`layerRows`, `𝔤 ⊆ 𝔤^c`). -/
theorem layerRowsC_toLieC (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRowsC hG j (fun b ↦ LieSpace.toLieC hG (B b)) = D.layerRows hG j B := by
  simp only [layerRowsC_apply, layerRows_eq_layerMatRows, LieSpace.coe_toLieC]

end DomainSeq

end CoreLean.WilsonLoop
