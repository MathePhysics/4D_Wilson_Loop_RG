module

public import CoreLean.WilsonLoop.Core.SecondOrderDilation
public import CoreLean.WilsonLoop.Core.SequenceOperatorsCast
public import CoreLean.WilsonLoop.Core.UnitFormDataCast
public import CoreLean.WilsonLoop.Core.UnitFormWith
public import CoreLean.WilsonLoop.Core.UnitGaussianNormalisation

/-!
# The form of the unit lattice under a change of units

The form `Δ^{(n)}` of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`, `eq:unit-form`; `unitForm`) reads its data through three terms:

`⟨B, ((Q G_1 Q^*)^{-1} - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`.

This file proves that the form is invariant under a change of variables which carries each term
to itself, and applies this to a change of units: on a sequence `S'` which is the sequence `S` in
other units (`Lattices.SeqDom.IsDilation`, every length multiplied by `λ`), with the dilated pair
(`IsDilation.data`, `J ↦ λ⁻³J`), the form is the same (degree `0`).  The first term has the degree
`4 - 1 - 2 - 1 = 0` (the pairing `Σ_c a_c⁴`, the embedding `a_n⁻¹B`, the operator
`(QG_1Q^*)⁻¹ - 𝖺`, the embedding again), the second `4 + 0 - 1 + 0 - 3 = 0` (the pairing `Σ a₀⁴`,
`H_1`, the embedding, the dimensionless `h C̃^{(2)}`, the current), and the third reads the unit
lattice only.  So the Gaussian normalisation `Z` of [WL] `eq:gaussian-normalisation` is the same.

## Main definitions

* `CoreLean.WilsonLoop.UnitFormData.IsDilation d d'`: the data `d'` are the data `d` on the
  dilated sequence, with the dilated pair and the same sets.

## Main statements

* `CoreLean.WilsonLoop.unitFormBlock_apply_map`, `unitFormCurrent_apply_map`,
  `unitForm_apply_map`: a linear map of the forms of the unit lattices, with a linear equivalence
  of the functions on the bonds of the layers and one of the `1`-forms of the fine lattices which
  carry the pairings, the operators and the embeddings of `d` to those of `d'` up to factors
  whose product is `1`, preserves the terms of the form, hence the form (the instances of
  `unitFormWith_apply_map` and its companions, `Core/UnitFormWith.lean`).
* `CoreLean.Lattices.SeqDom.IsDilation.layerEmbed_eq`: the embedding `B ↦ a_n⁻¹B` is of degree
  `-1` under a dilation.
* `CoreLean.WilsonLoop.UnitFormData.IsDilation.config_eq`, `embed_eq`, `pair_eq`: the average
  `V^{(n)}` is the same, the embedding is of degree `-1`, and the pair is the dilated pair.
* `CoreLean.WilsonLoop.UnitFormData.IsDilation.unitForm_eq`: **the form is invariant under a
  dilation** (degree `0`).
* `CoreLean.WilsonLoop.UnitFormData.IsDilation.unitGaussianNormalisation_eq`: so is `Z`.
* `CoreLean.WilsonLoop.unitGaussianNormalisation_congr`, `unitGaussianNormalisation_cast`: `Z`
  depends on the data through the radius, the average, the sets and the form only, and it is
  invariant under the transport of the block lattice along an equality of sizes.

## Implementation notes

* **Generality.**  The transport lemmas of the terms (`unitFormBlock_apply_map`, …) take any
  linear map `φ` of the forms of the unit lattices and any linear equivalences `ψ`, `χ` of the
  functions on the bonds of the layers and of the `1`-forms, with the factors by which they scale
  the pairings, the operators and the embeddings.  The change of units takes `φ = id`, `ψ` the
  transport of the bonds (`IsDilation.lbondFunEquiv`) and `χ` the transport of the fine lattice
  (`Form1.castₗ`).  The symmetries of the lattice use the same lemmas, with the pull-backs and
  factors `1` (`unitForm_torusUnitData_act`).
* **The relation.**  The dilated data are described by a relation (`UnitFormData.IsDilation`)
  rather than a function: the scale `n` of the data must lie below the number of steps of both
  sequences for the averages `M^n` to be comparable (`Mpow_cast`), and the data of a step on a
  second reading of the lattices are given, not constructed.

## References

* Core, `def:unit-form`, `eq:unit-form`, `def:landau-operators`(ii)–(iv), `def:current`.
* [WL] `eq:gaussian-normalisation`, the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The embedding of the forms of the unit lattice under a dilation -/

namespace Lattices.SeqDom.IsDilation

variable {S S' : SeqDom} (h : S.IsDilation S')

include h in
/-- **The embedding `B ↦ a_n⁻¹B` of the forms of the unit lattice in the functions on the bonds of
the layers is of degree `-1` under a dilation** (Core, `def:unit-form`): the spacing `a_n` is
multiplied by `λ` (`sp_eq`), and the site of a bond in the units of its scale is transported
(`crd_lbondEquiv`). -/
theorem layerEmbed_eq {L m n : ℕ} (e : nn (hS S) S.mT S.k n = L * m)
    (e' : nn (hS S') S'.mT S'.k n = L * m) (B : Form1 N (L * m)) :
    WilsonLoop.layerEmbed S' n e' B =
      (S.dilationFactor S' : ℂ)⁻¹ • h.lbondFunEquiv Mat (WilsonLoop.layerEmbed S n e B) := by
  funext c'
  obtain ⟨c, rfl⟩ := h.lbondEquiv.surjective c'
  rw [Pi.smul_apply, lbondFunEquiv_apply, Equiv.symm_apply_apply]
  by_cases hc : c.1.1 = n
  · subst hc
    have hcrd : crd S' c.1.1 (S.dilation S' c.1.2.1) = (crd S c.1.1 c.1.2.1).cast _ :=
      h.crd_lbondEquiv c
    rw [WilsonLoop.layerEmbed_apply_of_scale_eq (n := c.1.1) (e := e') (c := h.lbondEquiv c) B rfl,
      WilsonLoop.layerEmbed_apply_of_scale_eq (n := c.1.1) (e := e) (c := c) B rfl, h.sp_eq,
      smul_smul]
    simp only [lbondEquiv_val, hcrd, Site.cast_cast]
    congr 1
    push_cast
    rw [mul_inv]
  · rw [WilsonLoop.layerEmbed_apply_of_scale_ne (c := h.lbondEquiv c) _ hc,
      WilsonLoop.layerEmbed_apply_of_scale_ne (c := c) _ hc, smul_zero]

end Lattices.SeqDom.IsDilation

namespace WilsonLoop

/-! ### The terms of the form under a change of variables -/

section Map

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L L' m m' : ℕ} [NeZero (L * m)]
  [NeZero (L' * m')] {d : UnitFormData N L m} {d' : UnitFormData N L' m'}
  (φ : Form1 N (L * m) →ₗ[ℂ] Form1 N (L' * m'))

omit [NeZero (L * m)] [NeZero (L' * m')] in
/-- **The first term of the form under a change of variables** (Core, `eq:unit-form`): if a linear
equivalence `ψ` of the functions on the bonds of the layers multiplies the pairing by `c₁`, the
operator `(QG_1Q^*)⁻¹ - 𝖺` of `d'` is `c₂` times the conjugate by `ψ` of that of `d`, and `ψ`
carries the embedding of `d` to that of `d'` along `φ` up to the factor `c₃`, with `c₁c₂c₃² = 1`,
then
`⟨φB, ((Q'G'_1Q'^*)⁻¹ - 𝖺') φB'⟩' = ⟨B, ((QG_1Q^*)⁻¹ - 𝖺) B'⟩`. -/
theorem unitFormBlock_apply_map (ψ : (LBond d.S → Mat) ≃ₗ[ℂ] (LBond d'.S → Mat)) {c₁ c₂ c₃ : ℂ}
    (hpair : ∀ f g, pairLB d'.S N (ψ f) (ψ g) = c₁ * pairLB d.S N f g)
    (hop : blockOperator hG d'.S d'.pair = c₂ • ψ.conj (blockOperator hG d.S d.pair))
    (hembed : ∀ B, d'.embed (φ B) = c₃ • ψ (d.embed B)) (hc : c₁ * c₂ * c₃ ^ 2 = 1)
    (B B' : Form1 N (L * m)) : unitFormBlock hG d' (φ B) (φ B') = unitFormBlock hG d B B' :=
  unitFormBlockWith_apply_map φ ψ hpair hop hembed hc B B'

/-- **The second term of the form under a change of variables** (Core, `eq:unit-form`): if a linear
equivalence `χ` of the `1`-forms of the fine lattices multiplies the pairing with the current by
`c₁`, `H_1` of `d'` is that of `d` conjugated by `ψ` and `χ`, and the embedding of
`h C̃^{(2)}(φB, φB')` for `d'` is `c₂` times the transport by `ψ` of that of `h C̃^{(2)}(B, B')`
for `d`, with `c₁c₂ = 1`, then `⟨H'_1 h' C̃'^{(2)}(φB, φB'), 𝐉'⟩ = ⟨H_1 h C̃^{(2)}(B, B'), 𝐉⟩`. -/
theorem unitFormCurrent_apply_map (ψ : (LBond d.S → Mat) ≃ₗ[ℂ] (LBond d'.S → Mat))
    (χ : Form1 N (SequenceAverages.N0 d.S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 d'.S)) {c₁ c₂ : ℂ}
    (hpair : ∀ A, pairForm1 (aC d'.S) (χ A) d'.J = c₁ * pairForm1 (aC d.S) A d.J)
    (hH : H1 d'.S hG d'.pair = ψ.arrowCongr χ (H1 d.S hG d.pair))
    (hC : ∀ B B', d'.embed (unitH d'.r L' d'.config d'.sets.coarse
        (unitC2Bilin d'.r L' d'.config (φ B) (φ B'))) =
      c₂ • ψ (d.embed (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B'))))
    (hc : c₁ * c₂ = 1) (B B' : Form1 N (L * m)) :
    unitFormCurrent hG d' (φ B) (φ B') = unitFormCurrent hG d B B' :=
  unitFormCurrentWith_apply_map φ ψ χ hpair hH hC hc B B'

/-- **The form of the unit lattice under a change of variables** (Core, `def:unit-form`): a linear
map of the forms of the unit lattices which preserves the three terms of `eq:unit-form` preserves
the form. -/
theorem unitForm_apply_map
    (hblock : ∀ B B', unitFormBlock hG d' (φ B) (φ B') = unitFormBlock hG d B B')
    (hcur : ∀ B B', unitFormCurrent hG d' (φ B) (φ B') = unitFormCurrent hG d B B')
    (hgauge : ∀ B B', unitGaugeForm L' d'.config d'.gaugeSites (φ B) (φ B') =
      unitGaugeForm L d.config d.gaugeSites B B')
    (B B' : Form1 N (L * m)) : unitForm hG d' (φ B) (φ B') = unitForm hG d B B' :=
  unitFormWith_apply_map φ hblock hcur hgauge B B'

end Map

/-! ### The Gaussian normalisation and the data it reads -/

section Normalisation

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]

/-- **`Z` reads the data through the radius, the average, the sets and the form only** ([WL]
`eq:gaussian-normalisation`): data with the same radius, average `V^{(n)}`, sets of coordinates and
form of the unit lattice have the same Gaussian normalisation. -/
theorem unitGaussianNormalisation_congr {d d' : UnitFormData N L m} (hr : d'.r = d.r)
    (hcfg : d'.config = d.config) (hsets : d'.sets = d.sets)
    (hform : unitForm hG d' = unitForm hG d) :
    unitGaussianNormalisation hG d' = unitGaussianNormalisation hG d := by
  have key : ∀ d : UnitFormData N L m, unitGaussianNormalisation hG d =
      (compressForms hG d.sets.fine d.sets.coarse
        (((L : ℂ) • unitQ d.r L d.config).toLinearMap.restrictScalars ℝ)
        ).constrainedGaussianIntegral (lieQuadForm hG (unitForm hG d) LinearMap.id d.sets.fine) :=
    fun _ ↦ rfl
  rw [key, key, hr, hcfg, hsets, hform]

/-- **`Z` is invariant under the transport of the block lattice** along equalities of sizes
(`UnitFormData.cast`). -/
theorem unitGaussianNormalisation_cast {L' m' : ℕ} [NeZero (L' * m')] (eL : L = L') (e : m = m')
    (d : UnitFormData N L m) :
    unitGaussianNormalisation hG (d.cast eL e) = unitGaussianNormalisation hG d := by
  subst eL e
  rw [UnitFormData.cast_rfl]

end Normalisation

/-! ### The data of the form under a dilation -/

namespace UnitFormData

variable {L m : ℕ}

/-- **The data `d'` are the data `d` in other units** (Core, `def:unit-form`; [WL], the proof of
`lem:infinite-volume`, the change of units): the sequence of `d'` is a dilation of that of `d`
(`Lattices.SeqDom.IsDilation`, every length multiplied by `λ`), the pair of `d'` is the dilated pair
(the transported configuration and the current multiplied by `λ⁻³`, `IsDilation.data`), the radius,
the constant `𝖺`, the scale, the sets of the coordinates and the sites of `𝐆^{(2)}` are the same,
and the scale lies below the numbers of steps of both sequences. -/
structure IsDilation (d d' : UnitFormData N L m) : Prop where
  /-- The sequence of `d'` is a dilation of that of `d`. -/
  isDilation : d.S.IsDilation d'.S
  /-- The same radius of the logarithm of the averages. -/
  r_eq : d'.r = d.r
  /-- The transported configuration. -/
  U_eq : d'.U = d.U.cast isDilation.N0_eq
  /-- The current, transported and multiplied by `λ⁻³`. -/
  J_eq : d'.J = ((d.S.dilationFactor d'.S : ℂ) ^ 3)⁻¹ • Form1.cast isDilation.N0_eq d.J
  /-- The same constant `𝖺`. -/
  aa_eq : d'.aa = d.aa
  /-- The same scale. -/
  n_eq : d'.n = d.n
  /-- The scale lies below the number of steps of the sequence of `d`. -/
  n_le : d.n ≤ d.S.k
  /-- The scale lies below the number of steps of the sequence of `d'`. -/
  n_le' : d.n ≤ d'.S.k
  /-- The same sets of the coordinates. -/
  sets_eq : d'.sets = d.sets
  /-- The same sites of `𝐆^{(2)}`. -/
  gaugeSites_eq : d'.gaugeSites = d.gaugeSites

namespace IsDilation

variable {d d' : UnitFormData N L m} (hd : d.IsDilation d')
include hd

/-- **The pair of the dilated data is the dilated pair** (`Lattices.SeqDom.IsDilation.data`). -/
theorem pair_eq : d'.pair = hd.isDilation.data d.pair := by
  simp only [UnitFormData.pair, pairData, Lattices.SeqDom.IsDilation.data, hd.r_eq, hd.U_eq,
    hd.J_eq, hd.aa_eq, Set.image_univ_of_surjective (Site.cast_surjective _)]

/-- **The average `V^{(n)} = M^n(𝐔)` of the dilated data is the same** (Core, `def:unit-form`): the
averages are dimensionless (`Mpow_cast`). -/
theorem config_eq : d'.config = d.config := by
  obtain ⟨S', r', U', J', aa', n', e', sets', gs'⟩ := d'
  obtain ⟨h, hr, hU, hJ, haa, hnn, hn, hn', hsets, hgs⟩ := hd
  dsimp only at h hr hU hnn hn'
  subst hr hnn
  change (Mpow (hS S') S'.mT S'.k (Average.InBall d.r) Average.logU U' d.n).cast e' =
    (Mpow (hS d.S) d.S.mT d.S.k (Average.InBall d.r) Average.logU d.U d.n).cast d.nn_eq
  rw [hU, Mpow_cast h.hS_eq.symm h.mT_add_k.symm _ _ d.U hn hn', Config.cast_cast]

/-- **The embedding `B ↦ a_n⁻¹B` of the dilated data is of degree `-1`**
(`Lattices.SeqDom.IsDilation.layerEmbed_eq`). -/
theorem embed_eq (B : Form1 N (L * m)) :
    d'.embed B = (d.S.dilationFactor d'.S : ℂ)⁻¹ • hd.isDilation.lbondFunEquiv Mat (d.embed B) := by
  obtain ⟨S', r', U', J', aa', n', e', sets', gs'⟩ := d'
  obtain ⟨h, hr, hU, hJ, haa, hnn, hn, hn', hsets, hgs⟩ := hd
  dsimp only at h hnn
  subst hnn
  exact h.layerEmbed_eq d.nn_eq e' B

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) [NeZero (L * m)]

/-- **The form of the unit lattice is invariant under a dilation** (Core, `def:unit-form`,
`eq:unit-form`; [WL], the proof of `lem:infinite-volume`, the change of units): the first term has
the degree `4 - 1 - 2 - 1 = 0` (`pairLB_eq`, `embed_eq`, `blockOperator_eq`), the second the degree
`4 + 0 - 1 + 0 - 3 = 0` (`pairForm1_eq`, `H1_eq`, `embed_eq`, the current multiplied by `λ⁻³`), and
the gauge fixing `𝐆^{(2)}` reads the average `V^{(n)}` only, which is the same (`config_eq`). -/
theorem unitForm_eq : unitForm hG d' = unitForm hG d := by
  set h := hd.isDilation
  have hf := d.S.ofReal_dilationFactor_ne_zero d'.S
  refine LinearMap.ext₂ fun B B' ↦ unitForm_apply_map hG LinearMap.id
    (unitFormBlock_apply_map hG _ (h.lbondFunEquiv Mat)
      (c₁ := (d.S.dilationFactor d'.S : ℂ) ^ 4) (c₂ := ((d.S.dilationFactor d'.S : ℂ) ^ 2)⁻¹)
      (fun f g ↦ ?_) (by rw [hd.pair_eq]; exact h.blockOperator_eq hG d.pair) hd.embed_eq
      (by field_simp))
    (unitFormCurrent_apply_map hG _ (h.lbondFunEquiv Mat) (Form1.castₗ h.N0_eq)
      (c₁ := (d.S.dilationFactor d'.S : ℂ)) (fun A ↦ ?_)
      (by rw [hd.pair_eq]; exact h.H1_eq hG d.pair) (fun B B' ↦ ?_) (mul_inv_cancel₀ hf))
    (fun B B' ↦ ?_) B B'
  · rw [h.pairLB_eq, LinearMap.smul_apply, LinearMap.smul_apply, BilinForm.congr_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, smul_eq_mul]
  · rw [aC, aC, h.pairForm1_eq, hd.J_eq]
    simp only [LinearMap.smul_apply, BilinForm.congr_apply, map_smul, Form1.castₗ_symm,
      Form1.castₗ_apply, Form1.cast_cast, Form1.cast_rfl, smul_eq_mul]
    field_simp
  · rw [hd.r_eq, hd.config_eq, hd.sets_eq, hd.embed_eq]
    rfl
  · rw [hd.config_eq, hd.gaugeSites_eq]
    rfl

/-- **The form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` is invariant under a dilation** (Core,
`def:unit-form`(iii)): the form of the unit lattice is (`unitForm_eq`), and the projection `C` reads
the radius, the average and the sets of the coordinates, which are the same. -/
theorem unitRealForm_eq (T : Finset (Fin 4 × Site (L * m))) :
    unitRealForm hG d' T = unitRealForm hG d T := by
  have key : ∀ d : UnitFormData N L m, unitRealForm hG d T =
      lieQuadForm hG (unitForm hG d) (unitProj d.r L d.config d.sets.coarse) T := fun _ ↦ rfl
  rw [key, key, hd.unitForm_eq hG, hd.config_eq, hd.r_eq, hd.sets_eq]

/-- **The Gaussian normalisation is invariant under a dilation** ([WL] `eq:gaussian-normalisation`,
the proof of `lem:infinite-volume`): the radius, the average, the sets and the form are the same
(`unitForm_eq`). -/
theorem unitGaussianNormalisation_eq :
    unitGaussianNormalisation hG d' = unitGaussianNormalisation hG d :=
  unitGaussianNormalisation_congr hG hd.r_eq hd.config_eq hd.sets_eq (hd.unitForm_eq hG)

end IsDilation

end UnitFormData

end WilsonLoop

end CoreLean
