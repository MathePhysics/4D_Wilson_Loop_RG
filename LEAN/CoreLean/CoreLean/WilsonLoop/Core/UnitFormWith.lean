module

public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The form of the unit lattice for given operators and a given current

The form `eq:unit-form` of the unit lattice (Core `def:unit-form`(ii); `unitForm`),

`⟨B, ((Q G_1 Q^*)⁻¹ - 𝖺) B⟩ - 2 ⟨H_1 h C̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`,

reads the pair `(𝐔, 𝐉)` through three objects only: the operator `(Q G_1 Q^*)⁻¹ - 𝖺` on the
functions on the bonds of the layers, the operator `H_1` from them to the fine `1`-forms, and the
current `𝐉`; the rest (`h`, `C̃^{(2)}`, the embedding and `𝐆^{(2)}`) depends on the pair through
the average `V^{(n)} = M^n(𝐔)` only.  This file defines the form for arbitrary such operators and
current (`unitFormWith`), of which the form of the unit lattice (`unitForm_eq_unitFormWith`) and
the form `Δ^{(k)}(U, j)` of a step with an independent current (`stepUnitForm`,
`Core/StepForm.lean`) are instances, and proves once that a change of variables which carries each
of its three terms to itself preserves it (`unitFormWith_apply_map`).  The changes of units
(`Core/UnitDataDilation.lean`), the symmetries of the lattice
(`Core/GaussianNormalisationLatticeSymm.lean`) and the gauge action
(`Core/UnitFormCovariance.lean`) are its instances.

## Main definitions

* `CoreLean.WilsonLoop.unitFormWith d Bop H₁ j`: the symmetric bilinear form whose diagonal is
  `⟨B, Bop B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`, with `h`, `C̃^{(2)}`, the embedding and
  `𝐆^{(2)}` read at the data `d`.

## Main statements

* `CoreLean.WilsonLoop.unitForm_eq_unitFormWith`: the form of the unit lattice is `unitFormWith` at
  `(Q G_1 Q^*)⁻¹ - 𝖺`, `H_1` and `𝐉`.
* `CoreLean.WilsonLoop.unitFormWith_self`, `isSymm_unitFormWith`: its diagonal; it is symmetric.
* `CoreLean.WilsonLoop.unitFormWith_zero_current`: at the current `0` it does not depend on `H₁`.
* `CoreLean.WilsonLoop.unitFormBlockWith_apply_map`, `unitFormCurrentWith_apply_map`,
  `unitFormWith_apply_map`: a map of the forms of the unit lattices, with linear equivalences of
  the functions on the bonds of the layers and of the fine `1`-forms which carry the pairings, the
  operators and the embeddings up to factors whose product is `1`, preserves the terms of the
  form, hence the form.

## References

* Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(ii)–(iv).
* Supplement `S-prop:current-terms`(b), `S-eq:step-form`.
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages PairConcrete

section Def

variable {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
  (Bop : Module.End ℂ (LBond d.S → Matrix (Fin N) (Fin N) ℂ))
  (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S))
  (j : Form1 N (SequenceAverages.N0 d.S))

/-- The bilinear form `(B, B') ↦ ⟨B, Bop B'⟩` of the first term of `eq:unit-form` for an operator
`Bop` on the functions on the bonds of the layers, with their pairing `Σ_c a_c⁴ tr μ(c) μ'(c)`. -/
def unitFormBlockWith : BilinForm ℂ (Form1 N (L * m)) :=
  (pairLB d.S N).compl₁₂ d.embed (Bop ∘ₗ d.embed)

/-- The bilinear form `(B, B') ↦ ⟨H₁ h C̃^{(2)}(B, B'), j⟩` of the second term of `eq:unit-form`
for an operator `H₁` and a current `j`, with the pairing `eq:pairing` of the fine `1`-forms and
the polar form of `C̃^{(2)}`. -/
def unitFormCurrentWith : BilinForm ℂ (Form1 N (L * m)) :=
  (unitC2Bilin d.r L d.config).compr₂
    ((pairForm1 (aC d.S)).flip j ∘ₗ H₁ ∘ₗ d.embed ∘ₗ
      (unitH d.r L d.config d.sets.coarse).toLinearMap)

/-- The bilinear form `β` whose diagonal is `⟨B, Bop B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`;
`unitFormWith` is its symmetrisation. -/
def unitFormSumWith : BilinForm ℂ (Form1 N (L * m)) :=
  unitFormBlockWith d Bop - (2 : ℂ) • unitFormCurrentWith d H₁ j +
    unitGaugeForm L d.config d.gaugeSites

/-- **The form of the unit lattice for operators `Bop`, `H₁` and a current `j`** (Core
`def:unit-form`(ii), `eq:unit-form`; Supplement `S-eq:step-form`): the symmetric bilinear form
whose diagonal is `⟨B, Bop B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)` (`unitFormWith_self`), with
`h`, `C̃^{(2)}`, the embedding and `𝐆^{(2)}` read at the data.  At `(Q G_1 Q^*)⁻¹ - 𝖺`, `H_1` and
`𝐉` of the pair it is the form of the unit lattice (`unitForm_eq_unitFormWith`). -/
def unitFormWith : BilinForm ℂ (Form1 N (L * m)) :=
  (2 : ℂ)⁻¹ • (unitFormSumWith d Bop H₁ j + (unitFormSumWith d Bop H₁ j).flip)

variable {d Bop H₁ j}

omit [NeZero (L * m)] in
/-- The value of the first term. -/
theorem unitFormBlockWith_apply (B B' : Form1 N (L * m)) :
    unitFormBlockWith d Bop B B' = pairLB d.S N (d.embed B) (Bop (d.embed B')) :=
  rfl

/-- The value of the second term. -/
theorem unitFormCurrentWith_apply (B B' : Form1 N (L * m)) :
    unitFormCurrentWith d H₁ j B B' = pairForm1 (aC d.S)
      (H₁ (d.embed (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B')))) j :=
  rfl

/-- The value of the form: the mean of `β(B, B')` and `β(B', B)`. -/
theorem unitFormWith_apply (B B' : Form1 N (L * m)) :
    unitFormWith d Bop H₁ j B B' =
      (2 : ℂ)⁻¹ * (unitFormSumWith d Bop H₁ j B B' + unitFormSumWith d Bop H₁ j B' B) := by
  simp [unitFormWith, LinearMap.BilinForm.flip_apply, mul_add]

/-- **`eq:unit-form`** for operators `Bop`, `H₁` and a current `j`:
`⟨B, Δ B⟩ = ⟨B, Bop B⟩ - 2 ⟨H₁ h C̃^{(2)}(B), j⟩ + 𝐆^{(2)}(B)`. -/
theorem unitFormWith_self (B : Form1 N (L * m)) :
    unitFormWith d Bop H₁ j B B =
      pairLB d.S N (d.embed B) (Bop (d.embed B)) -
        2 * pairForm1 (aC d.S)
          (H₁ (d.embed (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config B)))) j +
        unitGaugeForm L d.config d.gaugeSites B B := by
  rw [unitFormWith_apply, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
  simp only [unitFormSumWith, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    unitFormBlockWith_apply, unitFormCurrentWith_apply, unitC2Bilin_self, smul_eq_mul]

/-- **At the current `0` the form does not depend on `H₁`**: its second term vanishes. -/
theorem unitFormWith_zero_current (Bop) (H₁ H₁' : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 d.S)) :
    unitFormWith d Bop H₁ 0 = unitFormWith d Bop H₁' 0 := by
  have h (H : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S)) :
      unitFormCurrentWith d H 0 = 0 := by
    ext B B'
    simp [unitFormCurrentWith_apply]
  simp only [unitFormWith, unitFormSumWith, h]

/-- `unitFormWith` is symmetric: `Δ(B, B') = Δ(B', B)`. -/
theorem unitFormWith_comm (B B' : Form1 N (L * m)) :
    unitFormWith d Bop H₁ j B B' = unitFormWith d Bop H₁ j B' B := by
  rw [unitFormWith_apply, unitFormWith_apply, add_comm]

/-- `unitFormWith` is symmetric. -/
theorem isSymm_unitFormWith : (unitFormWith d Bop H₁ j).IsSymm :=
  ⟨fun B B' ↦ unitFormWith_comm B B'⟩

end Def

/-! ### The form of the unit lattice as an instance -/

section UnitForm

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m)

omit [NeZero (L * m)] in
/-- The first term of the form of the unit lattice is that of `unitFormWith`. -/
theorem unitFormBlock_eq_unitFormBlockWith :
    unitFormBlock hG d = unitFormBlockWith d (blockOperator hG d.S d.pair) :=
  rfl

/-- The second term of the form of the unit lattice is that of `unitFormWith`. -/
theorem unitFormCurrent_eq_unitFormCurrentWith :
    unitFormCurrent hG d = unitFormCurrentWith d (H1 d.S hG d.pair) d.J :=
  rfl

/-- **The form of the unit lattice is `unitFormWith`** at the operators `(Q G_1 Q^*)⁻¹ - 𝖺` and
`H_1` and the current `𝐉` of the pair. -/
theorem unitForm_eq_unitFormWith :
    unitForm hG d = unitFormWith d (blockOperator hG d.S d.pair) (H1 d.S hG d.pair) d.J :=
  rfl

end UnitForm

/-! ### The terms of the form under a change of variables -/

section Map

variable {L L' m m' : ℕ} [NeZero (L * m)] [NeZero (L' * m')] {d : UnitFormData N L m}
  {d' : UnitFormData N L' m'} (φ : Form1 N (L * m) → Form1 N (L' * m'))
  (ψ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond d'.S → Matrix (Fin N) (Fin N) ℂ))
  (χ : Form1 N (SequenceAverages.N0 d.S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 d'.S))
  {Bop : Module.End ℂ (LBond d.S → Matrix (Fin N) (Fin N) ℂ)}
  {Bop' : Module.End ℂ (LBond d'.S → Matrix (Fin N) (Fin N) ℂ)}
  {H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S)}
  {H₁' : (LBond d'.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d'.S)}
  {j : Form1 N (SequenceAverages.N0 d.S)} {j' : Form1 N (SequenceAverages.N0 d'.S)}

omit [NeZero (L * m)] [NeZero (L' * m')] in
/-- **The first term of the form under a change of variables** (Core, `eq:unit-form`): if a linear
equivalence `ψ` of the functions on the bonds of the layers multiplies the pairing by `c₁`, the
operator `Bop'` is `c₂` times the conjugate of `Bop` by `ψ`, and `ψ` carries the embedding of `d`
to that of `d'` along `φ` up to the factor `c₃`, with `c₁c₂c₃² = 1`, then
`⟨φB, Bop' φB'⟩' = ⟨B, Bop B'⟩`. -/
theorem unitFormBlockWith_apply_map {c₁ c₂ c₃ : ℂ}
    (hpair : ∀ f g, pairLB d'.S N (ψ f) (ψ g) = c₁ * pairLB d.S N f g)
    (hop : Bop' = c₂ • ψ.conj Bop) (hembed : ∀ B, d'.embed (φ B) = c₃ • ψ (d.embed B))
    (hc : c₁ * c₂ * c₃ ^ 2 = 1) (B B' : Form1 N (L * m)) :
    unitFormBlockWith d' Bop' (φ B) (φ B') = unitFormBlockWith d Bop B B' := by
  simp only [unitFormBlockWith_apply, hembed, hop, LinearMap.smul_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, LinearEquiv.symm_apply_apply, hpair,
    smul_eq_mul]
  linear_combination pairLB d.S N (d.embed B) (Bop (d.embed B')) * hc

/-- **The second term of the form under a change of variables** (Core, `eq:unit-form`): if a linear
equivalence `χ` of the fine `1`-forms multiplies the pairing with the current by `c₁`, `H₁'` is
`H₁` conjugated by `ψ` and `χ`, and the embedding of `h C̃^{(2)}(φB, φB')` for `d'` is `c₂` times
the transport by `ψ` of that of `h C̃^{(2)}(B, B')` for `d`, with `c₁c₂ = 1`, then
`⟨H₁' h' C̃'^{(2)}(φB, φB'), j'⟩ = ⟨H₁ h C̃^{(2)}(B, B'), j⟩`. -/
theorem unitFormCurrentWith_apply_map {c₁ c₂ : ℂ}
    (hpair : ∀ A, pairForm1 (aC d'.S) (χ A) j' = c₁ * pairForm1 (aC d.S) A j)
    (hH : H₁' = ψ.arrowCongr χ H₁)
    (hC : ∀ B B', d'.embed (unitH d'.r L' d'.config d'.sets.coarse
        (unitC2Bilin d'.r L' d'.config (φ B) (φ B'))) =
      c₂ • ψ (d.embed (unitH d.r L d.config d.sets.coarse (unitC2Bilin d.r L d.config B B'))))
    (hc : c₁ * c₂ = 1) (B B' : Form1 N (L * m)) :
    unitFormCurrentWith d' H₁' j' (φ B) (φ B') = unitFormCurrentWith d H₁ j B B' := by
  simp only [unitFormCurrentWith_apply, hC, hH, LinearEquiv.arrowCongr_apply, map_smul,
    LinearEquiv.symm_apply_apply, LinearMap.smul_apply, hpair, smul_eq_mul]
  linear_combination (pairForm1 (aC d.S) (H₁ (d.embed (unitH d.r L d.config
    d.sets.coarse (unitC2Bilin d.r L d.config B B')))) j) * hc

/-- **The form under a change of variables** (Core, `def:unit-form`): a map of the forms of the
unit lattices which preserves the three terms of `eq:unit-form` preserves the form. -/
theorem unitFormWith_apply_map
    (hblock : ∀ B B', unitFormBlockWith d' Bop' (φ B) (φ B') = unitFormBlockWith d Bop B B')
    (hcur : ∀ B B', unitFormCurrentWith d' H₁' j' (φ B) (φ B') = unitFormCurrentWith d H₁ j B B')
    (hgauge : ∀ B B', unitGaugeForm L' d'.config d'.gaugeSites (φ B) (φ B') =
      unitGaugeForm L d.config d.gaugeSites B B')
    (B B' : Form1 N (L * m)) :
    unitFormWith d' Bop' H₁' j' (φ B) (φ B') = unitFormWith d Bop H₁ j B B' := by
  simp only [unitFormWith_apply, unitFormSumWith, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hblock, hcur, hgauge]

end Map

end WilsonLoop

end CoreLean
