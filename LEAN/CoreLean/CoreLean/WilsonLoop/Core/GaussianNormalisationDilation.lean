module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationLatticeSymm
public import CoreLean.WilsonLoop.Core.TorusSequenceDilation
public import CoreLean.WilsonLoop.Core.UnitDataDilation

/-!
# `Z^{(n)}` of a torus in two readings of its lattices

Two readings `S`, `S'` of the same lattices (`Scales.IsDilation`: the same blocking factor and the
same fine lattice, every length multiplied by `λ = L^{k-k'}`) give the torus two descriptions, in
the units `a_k = 1` and `a_{k'} = 1`.  The data of the form of the unit lattice of the step `n` on
the torus (`torusUnitData`) at a configuration `U` and at the same configuration read in `S'` are
dilations of each other (`UnitFormData.IsDilation`), once the block lattice of the first is
transported to that of the second (`UnitFormData.cast`): the old sequences are dilations of each
other, the current `J(U) = D^*_U F(U)` of the fine spacing is multiplied by `λ⁻³`, and the sets
of the coordinates and the layer `Γ_{n+1}` are those of the whole torus in both readings.  The
form being invariant (`UnitFormData.IsDilation.unitForm_eq`), the normalisation
`Z^{(n)}(U)` of [WL] `eq:gaussian-normalisation` is the same number in both readings.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsDilation.layer_eq`: the layers `Γ_j` of two related sequences of
  domains are transported.
* `CoreLean.WilsonLoop.Scales.IsDilation.isDilation_torusUnitData`: the data of the step `n` on the
  torus in the second reading are the dilation of those in the first.
* `CoreLean.WilsonLoop.Scales.IsDilation.gaussianNormalisation_cast`: **`Z^{(n)}(U)` is the same in
  the two readings.**

## References

* [WL] `eq:gaussian-normalisation`, the proof of `lem:infinite-volume` (the change of units).
* Core, `def:unit-form`, `def:step-setting`, `eq:current`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices

/-! ### The layers of two related sequences of domains -/

namespace DomainSeq.IsDilation

variable {S S' : Scales} {h : S.IsDilation S'} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S'.mT}
  {R R' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e' he' R'}

/-- **A point of `T^{(j)}` lies in the layer `Γ_j` iff its transport lies in `Γ'_j`**
(`eq:layers`), for `j ≤ k, k'`. -/
@[simp]
theorem cast_mem_layer_iff (hD : D.IsDilation h D') {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    {y : Site (S.cellNum j)} :
    (y.cast (h.cellNum_eq j) : (S'.cells j hj').Idx) ∈ D'.layer j hj' ↔
      (y : (S.cells j hj).Idx) ∈ D.layer j hj := by
  refine (D'.mem_layer (c := y.cast (h.cellNum_eq j))).trans
    (Iff.trans ?_ (D.mem_layer (c := y)).symm)
  erw [h.centre_cells_cast hj hj']
  rw [mem_sdiff, mem_sdiff, hD.cast_mem_Ω_iff, hD.cast_mem_Ω_iff]

/-- **The layers `Γ_j = Ω_j^{(j)} \ Ω_{j+1}` of two related sequences of domains are transported**
(`eq:layers`), for `j ≤ k, k'`. -/
theorem layer_eq (hD : D.IsDilation h D') {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    D'.layer j hj' = (D.layer j hj).map (Site.castEquiv (h.cellNum_eq j)).toEmbedding := by
  ext y
  obtain ⟨y, rfl⟩ := Site.cast_surjective (h.cellNum_eq j) y
  erw [Site.cast_mem_map_castEquiv]
  exact hD.cast_mem_layer_iff hj hj'

end DomainSeq.IsDilation

/-! ### The data of the form and `Z^{(n)}` in two readings -/

namespace Scales.IsDilation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S S' : Scales} (h : S.IsDilation S')
  {e : ℕ} (he : e ≤ S.mT) (he' : e ≤ S'.mT) (R : ℕ) [NeZero R] (r : ℝ) {n : ℕ} (hn : n + 1 ≤ S.k)
  (hn' : n + 1 ≤ S'.k)

omit [NeZero N] in
/-- **The data of the step `n` on the torus in the second reading are the dilation of those in the
first** (Core, `def:unit-form`, `def:step-setting`; [WL], the proof of `lem:infinite-volume`, the
change of units): at the configuration `U` read in `S'`, the old sequence is the dilated one
(`DomainSeq.isDilation_torus_toSeqDom`), the current `J(U)` of the fine spacing is multiplied by
`λ⁻³` (`current_mul_spacing`), and the sets of the coordinates and the sites of `𝐆^{(2)}` are
transported, once the block lattice of the first reading is transported to the second. -/
theorem isDilation_torusUnitData (U : Config N S.size) :
    ((torusUnitData hG S e he R r n hn U).cast h.L_eq.symm (h.cellNum_eq (n + 1))).IsDilation
      (torusUnitData hG S' e he' R r n hn' (U.cast h.size_eq)) where
  isDilation := (DomainSeq.isDilation_torus_toSeqDom h he he' R hn hn').oldSeq n
  r_eq := rfl
  U_eq := by
    simp only [torusUnitData, UnitFormData.cast_U, DomainSeq.stepData_U]
    exact (Config.cast_cast _ _ _).trans (Config.cast_cast _ _ _).symm
  J_eq := by
    have hD := DomainSeq.isDilation_torus_toSeqDom h he he' R hn hn'
    change Form1.cast (DomainSeq.size_eq_N0_oldSeq _ n)
        (current (S'.spacing 0 : ℂ) hG (U.cast h.size_eq)) =
      (((RetainedUnit.oldSeq (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n).dilationFactor
        (RetainedUnit.oldSeq (DomainSeq.torus S' e he' R (n + 1) hn').toSeqDom n) : ℂ) ^ 3)⁻¹ •
        Form1.cast (hD.oldSeq n).N0_eq
          (Form1.cast (DomainSeq.size_eq_N0_oldSeq _ n) (current (S.spacing 0 : ℂ) hG U))
    have hfac : (RetainedUnit.oldSeq (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n
        ).dilationFactor (RetainedUnit.oldSeq (DomainSeq.torus S' e he' R (n + 1) hn').toSeqDom n) =
          S.dilationFactor S' :=
      DomainSeq.dilationFactor_toSeqDom hD
    rw [hfac, h.spacing_eq, Complex.ofReal_mul, current_mul_spacing, ← Form1.castₗ_apply, map_smul,
      Form1.castₗ_apply, Form1.cast_cast]
    simp only [Form1.cast_current, Config.cast_cast]
  aa_eq := rfl
  n_eq := rfl
  n_le := by
    change n ≤ S.k
    omega
  n_le' := by
    change n ≤ S'.k
    omega
  sets_eq := by
    ext b <;> simp only [UnitFormData.cast_sets, CoordinateSets.mem_coarse_cast,
      CoordinateSets.mem_fine_cast, coarse_torusUnitData, fine_torusUnitData, mem_univ]
  gaugeSites_eq := (DomainSeq.isDilation_torus h he he' R R hn hn').layer_eq hn hn'

/-- **`Z^{(n)}(U)` is the same number in the two readings of the torus** ([WL]
`eq:gaussian-normalisation`, the proof of `lem:infinite-volume`: the change of units): the data
of the second reading are the dilation of those of the first (`isDilation_torusUnitData`), the
form of the unit lattice is of degree `0` under a dilation
(`UnitFormData.IsDilation.unitGaussianNormalisation_eq`), and the transport of the block lattice
changes nothing (`unitGaussianNormalisation_cast`). -/
theorem gaussianNormalisation_cast (U : Config N S.size) :
    gaussianNormalisation hG S' e he' R r n hn' (U.cast h.size_eq) =
      gaussianNormalisation hG S e he R r n hn U :=
  ((h.isDilation_torusUnitData hG he he' R r hn hn' U).unitGaussianNormalisation_eq hG).trans
    (unitGaussianNormalisation_cast hG _ _ _)

end Scales.IsDilation

end WilsonLoop

end CoreLean
