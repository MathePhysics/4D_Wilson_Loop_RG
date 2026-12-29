module

public import CoreLean.WilsonLoop.Core.BlochNormalisation
public import CoreLean.WilsonLoop.Core.GaussianNormalisationDilation

/-!
# The normalisation of a step on the Bloch cosets under a change of units

The restriction `log Z_𝒪` of the logarithm of the normalisation of a step to a Bloch block
(`UnitFormData.blochLogNormalisation`, Supplement `S-prop:one-loop-window`, Step 1) is formed with
the map of the central bonds `ν ↦ (L q_c ν(c))_c` and the form `Γ = C^* Δ C` of the star bonds.
Both read the data through the radius, the average `V^{(n)}`, the sets of the coordinates and the
form of the unit lattice only (`blochLogNormalisation_congr`), as the Gaussian normalisation `Z`
does (`unitGaussianNormalisation_congr`).  So `log Z_𝒪` is invariant under a dilation of the data
(`UnitFormData.IsDilation.blochLogNormalisation_eq`: the form is of degree `0`) and under the
transport of the block lattice with the translations (`blochLogNormalisation_cast`).  On the
torus of the chain, `log Z^{(j)}_𝒪` of the step `j + 1 ≤ n + 1` on `𝕋_m` is that of the step
`j + 1` on `𝕋_{m+n-j}`, which has the same lattice `T^{(j+1)}`
(`Scales.IsDilation.blochLogNormalisation_torusUnitData`): the change of units of [WL], the proof
of `lem:infinite-volume`, block by block.

## Main statements

* `UnitFormData.blochLogNormalisation_congr`: `log Z_𝒪` reads the data through the radius, the
  average, the sets and the form only.
* `UnitFormData.blochLogNormalisation_cast`: it is invariant under the transport of the block
  lattice and of the translations.
* `UnitFormData.IsDilation.blochLogNormalisation_eq`: **it is invariant under a dilation.**
* `Scales.IsDilation.blochLogNormalisation_torusUnitData`: **`log Z^{(n)}_𝒪` is the same in the two
  readings of the torus.**

## References

* Supplement `S-prop:one-loop-window` (Step 1), `S-sec:symbols` ("Cosets").
* [WL] `eq:gaussian-normalisation`, the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)
  (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

/-- **`log Z_𝒪` reads the data through the radius, the average, the sets and the form only**
(the analogue on the blocks of `unitGaussianNormalisation_congr`): data with the same radius,
average `V^{(n)}`, sets of coordinates and form of the unit lattice have the same restrictions of
`log Z` to the Bloch blocks. -/
theorem blochLogNormalisation_congr {d d' : UnitFormData N L m} (hr : d'.r = d.r)
    (hcfg : d'.config = d.config) (hsets : d'.sets = d.sets)
    (hform : unitForm hG d' = unitForm hG d) (hS : d.sets.IsTranslationInvariant)
    (hS' : d'.sets.IsTranslationInvariant) :
    d'.blochLogNormalisation hG hS' φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O := by
  simp only [blochLogNormalisation, centralMap, starGamma, starGammaOf, proj]
  rw [hr, hcfg, hform]
  obtain ⟨S', r', U', J', aa', n', e', sets', gs'⟩ := d'
  dsimp only at hsets hS' ⊢
  subst hsets
  rfl

/-- **`log Z_𝒪` is invariant under the transport of the block lattice** along equalities of sizes
(`UnitFormData.cast`), with the translations transported along (the analogue on the blocks of
`unitGaussianNormalisation_cast`). -/
theorem blochLogNormalisation_cast {L' m' : ℕ} [NeZero m'] [NeZero (L' * m')] (eL : L = L')
    (e : m = m') (d : UnitFormData N L m) (hS : d.sets.IsTranslationInvariant)
    (hS' : (d.cast eL e).sets.IsTranslationInvariant) {φ' : H →+ Site m'}
    (hφ : ∀ a, φ' a = (φ a).cast e) :
    (d.cast eL e).blochLogNormalisation hG hS' φ' ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O := by
  subst eL e
  obtain rfl : φ' = φ := AddMonoidHom.ext hφ
  have h := cast_rfl d
  exact blochLogNormalisation_congr hG _ ψ₀ O (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]) hS hS'

/-- **`log Z_𝒪` is invariant under a dilation of the data** ([WL], the proof of
`lem:infinite-volume`, the change of units, on the Bloch blocks): the radius, the average, the sets
and the form of the unit lattice are the same (`IsDilation.unitForm_eq`, degree `0`). -/
theorem IsDilation.blochLogNormalisation_eq {d d' : UnitFormData N L m} (hd : d.IsDilation d')
    (hS : d.sets.IsTranslationInvariant) (hS' : d'.sets.IsTranslationInvariant) :
    d'.blochLogNormalisation hG hS' φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O :=
  blochLogNormalisation_congr hG φ ψ₀ O hd.r_eq hd.config_eq hd.sets_eq (hd.unitForm_eq hG) hS hS'

end UnitFormData

namespace Scales.IsDilation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S S' : Scales} (h : S.IsDilation S')
  {e : ℕ} (he : e ≤ S.mT) (he' : e ≤ S'.mT) (R : ℕ) [NeZero R] (r : ℝ) {n : ℕ}
  (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k) {H : Type*} [AddCommGroup H] [Fintype H]
  (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))

/-- **`log Z^{(n)}_𝒪` is the same number in the two readings of the torus** ([WL], the proof of
`lem:infinite-volume`, the change of units, on the Bloch blocks; the analogue of
`gaussianNormalisation_cast`): at the configuration `U` read in `S'` and with the translations
`φ` of `T^{(n+1)}` read in `S'`, the restriction of `log Z^{(n)}` to a block is that of the first
reading.  The data of the second reading are the dilation of those of the first
(`isDilation_torusUnitData`), under which `log Z_𝒪` is invariant
(`UnitFormData.IsDilation.blochLogNormalisation_eq`), and the transport of the block lattice
changes nothing (`UnitFormData.blochLogNormalisation_cast`). -/
theorem blochLogNormalisation_torusUnitData (U : Config N S.size)
    (φ : H →+ Site (S.cellNum (n + 1))) {φ' : H →+ Site (S'.cellNum (n + 1))}
    (hφ : ∀ a, φ' a = (φ a).cast (h.cellNum_eq (n + 1))) :
    (torusUnitData hG S' e he' R r n hn' (U.cast h.size_eq)).blochLogNormalisation hG
        (isTranslationInvariant_sets_torusUnitData hG _) φ' ψ₀ O =
      (torusUnitData hG S e he R r n hn U).blochLogNormalisation hG
        (isTranslationInvariant_sets_torusUnitData hG U) φ ψ₀ O := by
  have hd := h.isDilation_torusUnitData hG he he' R r hn hn' U
  rw [hd.blochLogNormalisation_eq hG φ' ψ₀ O
    (hd.sets_eq ▸ isTranslationInvariant_sets_torusUnitData hG _)]
  exact UnitFormData.blochLogNormalisation_cast hG φ ψ₀ O _ _ _ _ _ hφ

end Scales.IsDilation

end WilsonLoop

end CoreLean
