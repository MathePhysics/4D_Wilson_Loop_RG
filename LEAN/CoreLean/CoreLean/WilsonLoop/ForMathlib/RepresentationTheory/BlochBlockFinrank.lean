import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibre
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace

/-!
# The dimensions of the real Bloch blocks

Let a finite abelian group `H` act freely on a finite set `X` (the translations of a coarse lattice
on the bonds of a fine one), and let `E` be a real inner product space with a complexification `V`.
The real Bloch block `X_j` of a pair `j = {𝒪, -𝒪}` of cosets of `ℤψ₀` for the translations of the
`ℓ²` functions `X → E` (`Representation.translationL2`) has the dimension

`dim X_j · |H| = |𝒪 ∪ (-𝒪)| · |X| · dim E`

(`Representation.finrank_blochBlock_translationL2_mul_card`): its complexification is the sum of
the isotypic components of the characters of `𝒪 ∪ (-𝒪)` (`Representation.finrank_blochBlock_eq_sum`,
through the traces of the blocks, `Representation.IsKerIntertwining.ofReal_trace_blochBlockMap`),
and the isotypic component of each character consists of the Bloch waves, one for each function on
a cell (`Representation.finrank_isotypic_translation`, `Representation.blochWaveEquiv`).  For the
coset `ℤψ₀` itself the characters are the multiples of `ψ₀`
(`AddChar.card_filter_blochPair_eq_blochPair_zero`): this is the count of Supplement
`S-prop:one-loop-window`, Step 2, "its fibres are the points of `ℤp₀` modulo `2π`".

## Main statements

* `AddChar.blochPair_eq_blochPair_zero_iff`, `AddChar.card_filter_blochPair_eq_blochPair_zero`:
  the characters of the pair of `ℤψ₀` are its elements.
* `Representation.fibreTrace_id`: the fibre trace of the identity is the dimension of the isotypic
  component.
* `Representation.finrank_blochBlock_eq_sum`: the dimension of a real Bloch block is the sum of the
  dimensions of the isotypic components of its characters.
* `Representation.finrank_isotypic_translation`: the isotypic components of the translations have
  the dimension of the functions on a cell.
* `Representation.finrank_blochBlock_translationL2_mul_card`: the dimension of a block for a free
  action.
* `Representation.finrank_blochBlock_translationL2_blochPair_zero_mul_card`: the dimension of the
  block of the coset `ℤψ₀` for a free action.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 2).
-/

open Finset Module

namespace AddChar

variable {G : Type*} [AddCommGroup G] {ψ₀ ψ : AddChar G ℂ}

/-- **The pair of a character is that of the coset `ℤψ₀` exactly when the character is a multiple
of `ψ₀`.** -/
theorem blochPair_eq_blochPair_zero_iff :
    ψ₀.blochPair ψ = ψ₀.blochPair 0 ↔ ψ ∈ AddSubgroup.zmultiples ψ₀ := by
  rw [blochPair_eq_blochPair_iff]
  simp [QuotientAddGroup.eq_zero_iff]

variable [Finite G] (ψ₀)

/-- **The characters of the pair of the coset `ℤψ₀` are the multiples of `ψ₀`**, as many as the
order of `ψ₀`. -/
theorem card_filter_blochPair_eq_blochPair_zero :
    #{ψ | ψ₀.blochPair ψ = ψ₀.blochPair 0} = Nat.card (AddSubgroup.zmultiples ψ₀) := by
  classical
  simp_rw [blochPair_eq_blochPair_zero_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end AddChar

namespace Representation

open AddAction

section Fibre

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ (Multiplicative H) W)

/-- **The fibre trace of the identity is the dimension of the isotypic component**: `tr Q_χ` is
the rank of the projection `Q_χ`. -/
theorem fibreTrace_id (e : RealForm V W) (χ : AddChar H ℂ) :
    σ.fibreTrace e χ LinearMap.id = finrank ℂ (σ.isotypic χ) := by
  rw [fibreTrace_apply, RealForm.extend_id, LinearMap.comp_id, ← σ.range_isotypicProj χ]
  exact (LinearMap.IsIdempotentElem.isProj_range _
    (σ.orthogonalIdempotents_isotypicProj.idem χ)).trace

end Fibre

section Block

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {ρ : Representation ℝ (Multiplicative H) V}
  {σ : Representation ℂ (Multiplicative H) W} {e : RealForm V W}

/-- **The dimension of a real Bloch block is the sum of the dimensions of the isotypic components
of its characters**: `dim X_j = Σ_{χ ∈ 𝒪 ∪ (-𝒪)} dim W_χ` for a complexification `σ` of `ρ`, the
trace of the identity of the block (`IsKerIntertwining.ofReal_trace_blochBlockMap`). -/
theorem finrank_blochBlock_eq_sum (hρσ : e.IsComplexification ρ σ) (ψ₀ : AddChar H ℂ)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ (ρ.blochBlock ψ₀ j) = ∑ χ with ψ₀.blochPair χ = j, finrank ℂ (σ.isotypic χ) := by
  have h := IsKerIntertwining.ofReal_trace_blochBlockMap hρσ (ψ₀ := ψ₀) (f := LinearMap.id)
    (isIntertwiningMap_id _) j
  rw [blochBlockMap_id, LinearMap.trace_id] at h
  simp_rw [fibreTrace_id] at h
  exact_mod_cast h

end Block

section Translation

variable {k H D X V : Type*} [Field k] [AddCommGroup H] [AddAction H X] [AddCommGroup V]
  [Module k V] [FiniteDimensional k V]

/-- **The isotypic components of the translations have the dimension of the functions on a
cell**: they consist of the Bloch waves, one for each function on the cell
(`blochWaveEquiv`). -/
theorem finrank_isotypic_translation (c : FundamentalChart H D X) [Finite D] (χ : AddChar H k) :
    finrank k ((translation k V H X).isotypic χ) = Nat.card D * finrank k V := by
  have := Fintype.ofFinite D
  rw [← (blochWaveEquiv c χ).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
    smul_eq_mul, Nat.card_eq_fintype_card]

/-- **A fundamental chart counts the points**: `|X| = |H| |D|`. -/
theorem _root_.AddAction.FundamentalChart.card_eq (c : FundamentalChart H D X) :
    Nat.card X = Nat.card H * Nat.card D := by
  rw [← Nat.card_prod, Nat.card_congr c.equiv]

end Translation

/-- **The dimension of a real Bloch block for a free action**: for a finite abelian group `H`
acting freely on a finite set `X` and a real inner product space `E` with a finite-dimensional
complexification `V`,
the real Bloch block of `j` of the translations of the `ℓ²` functions `X → E` has dimension
`|𝒪 ∪ (-𝒪)| |X| dim E / |H|`, for `j = {𝒪, -𝒪}`. -/
theorem finrank_blochBlock_translationL2_mul_card {H X E V : Type*} [AddCommGroup H] [Fintype H]
    [AddAction H X] [Finite X] (hX : ∀ x : X, stabilizer H x = ⊥) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : RealForm E V) (ψ₀ : AddChar H ℂ) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((translationL2 ℝ E H X).blochBlock ψ₀ j) * Fintype.card H =
      #{χ | ψ₀.blochPair χ = j} * Nat.card X * finrank ℝ E := by
  have := Fintype.ofFinite X
  have : FiniteDimensional ℝ E := e.finite
  have hE : finrank ℂ V = finrank ℝ E := e.isBaseChange.finrank_eq
  let c := FundamentalChart.ofFree hX
  have : Finite (orbitRel.Quotient H X) := c.finite
  rw [finrank_blochBlock_eq_sum (RealForm.isComplexification_translationL2 H X e) ψ₀ j]
  simp_rw [finrank_isotypic_translation c, hE]
  rw [sum_const, smul_eq_mul, c.card_eq, Nat.card_eq_fintype_card (α := H)]
  ring

/-- **The dimension of the real Bloch block of the coset `ℤψ₀` for a free action**:
`dim X_{ℤψ₀} · |H| = |ℤψ₀| · |X| · dim E` (Supplement `S-prop:one-loop-window`, Step 2). -/
theorem finrank_blochBlock_translationL2_blochPair_zero_mul_card {H X E V : Type*}
    [AddCommGroup H] [Fintype H] [AddAction H X] [Finite X] (hX : ∀ x : X, stabilizer H x = ⊥)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (e : RealForm E V) (ψ₀ : AddChar H ℂ) :
    finrank ℝ ((translationL2 ℝ E H X).blochBlock ψ₀ (ψ₀.blochPair 0)) * Fintype.card H =
      Nat.card (AddSubgroup.zmultiples ψ₀) * Nat.card X * finrank ℝ E := by
  rw [finrank_blochBlock_translationL2_mul_card hX e,
    AddChar.card_filter_blochPair_eq_blochPair_zero]

end Representation
