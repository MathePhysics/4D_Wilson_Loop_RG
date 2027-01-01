module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.GaugeGroup.Schur
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Subsingleton

/-!
# The flat value of an insertion with one interval

[WL] `sec:small-field-map`, "The flat parts": the *flat value* of a group of the step is its
insertion at the reference data, the trivial pair `(1, 0)`.  "By gauge covariance under constant
gauge transformations, which fix the trivial background, the flat value of a group on one loop
commutes with `π_i(G)`, and by Schur's lemma it is a multiple `c_W id` of the identity."  The
insertion is then split as `Y_W = c_W π_i(U(I_W)) + Y^d_W`, where the second part vanishes at the
flat data; the number `c_W` enters `cor:production-bound` through `|c_W| ≤ P(W)`, the value of
`Y_W` at the reference data.

This file proves these statements for a covariant insertion (`IsCovariantInsertion`) whose tensor
has one factor, the insertion of a group with one interval (`InsertionGroup.card_intervals_eq_one`
for a group which is not a cross group).

* The constant gauge transformations fix the trivial pair on every set of sites
  (`PairOn.const_smul_trivial`), and they conjugate every factor of an insertion by the same unit
  `ρ(u)`, whatever the endpoints of its interval (`insertionConj_repUnits_const`).  So the flat
  value of a covariant insertion is invariant under these conjugations
  (`IsCovariantInsertion.unitsConjL_apply_trivial`), and with one interval its factor commutes
  with `ρ(G)` (`IsCovariantInsertion.units_mul_subsingletonEquiv_mul_inv`).
* For irreducible unitary representations Schur's lemma
  (`Irrep.eq_ntr_smul_one_of_toHom_mul_mul_toHom_inv_eq`) makes the flat value the multiple
  `c • ⨂ₜ 1` of the identity, with `c` the normalised trace of its factor
  (`IsCovariantInsertion.eq_ntr_smul_tprod_one`); the number is unique and `|c|` is the projective
  norm of the flat value (`IsCovariantInsertion.existsUnique_flatScalar`).
* **The subtraction**: for a covariant `T` with flat value `⨂ₜ 1` (in [WL] the transport
  `π_i(U(I_W))` along the interval), `Y - c T` is covariant and vanishes at the flat data, and
  `|c| ≤ ‖Y q‖` at a pair `q` of the domain, the input of `iSup_enorm_sub_smul_add_enorm_le`
  (`IsCovariantInsertion.exists_flatSubtraction`); holomorphy passes to the difference
  (`PairOn.HolomorphicOn.sub_smul`).

## Main statements

* `CoreLean.WilsonLoop.IsCovariantInsertion.existsUnique_flatScalar`: the flat value of a
  covariant insertion with one interval is `c • ⨂ₜ 1` for one number `c`, and `|c| = ‖Y(1, 0)‖`.
* `CoreLean.WilsonLoop.IsCovariantInsertion.exists_flatSubtraction`: the flat subtraction.

## Implementation notes

* The domain `D` of the insertion is any set of pairs which contains the trivial pair; the trivial
  pair is fixed by the constant gauge transformations on every set `X`, so the covariance law
  applies there with no invariance of `D`.
* The tensor of one factor is identified with the factor by Mathlib's
  `PiTensorProduct.subsingletonEquiv`, an isometry of the projective norm
  (`PiTensorProduct.norm_subsingletonEquiv`), which carries the factorwise conjugation to the
  conjugation of the factor (`PiTensorProduct.subsingletonEquiv_unitsConjL`).
* The interval may be the whole loop, and its endpoints need not lie in `X`: only constant gauge
  transformations enter.  With several intervals (a cross group) the flat value is invariant only
  under the simultaneous conjugation of its factors and need not be a scalar ([WL], ibid.), and
  nothing here applies.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:new-insertions`, `sec:small-field-map` ("The flat
  parts"), `cor:production-bound` (`|c_W| ≤ P(W)`), `prop:new-deviation`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-! ### The constant gauge transformations and the trivial pair -/

namespace PairOn

variable {X : Finset (Site n)}

/-- **The constant gauge transformations fix the trivial pair** ([WL] `sec:small-field-map`,
"constant gauge transformations, which fix the trivial background"): `(1, 0)^g = (g 1 g⁻¹,
Ad_g 0) = (1, 0)`, on every set `X` of sites. -/
@[simp]
theorem gauge_const_trivial (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (trivial : PairOn N X).gauge (fun _ ↦ g) = trivial := by
  ext b : 2 <;> simp [Ad]

/-- The constant gauge transformations fix the trivial pair, for the gauge action. -/
@[simp]
theorem const_smul_trivial (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (GaugeTransform.ofFun fun _ ↦ g : GaugeTransform _ n) • (trivial : PairOn N X) = trivial :=
  gauge_const_trivial g

/-- **A holomorphic function minus a multiple of another is holomorphic** on a set of pairs. -/
theorem HolomorphicOn.sub_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Set (PairOn N X)} {Y T : PairOn N X → F} (hY : HolomorphicOn G D Y)
    (hT : HolomorphicOn G D T) (c : ℂ) : HolomorphicOn G D (Y - c • T) :=
  HolomorphicOnSet.sub hY <| (holomorphicOnSet_const c).smul hT

end PairOn

/-! ### Covariant insertions at the trivial pair -/

section Covariant

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} {γ : κ → List (Bond n)}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ} {S : Finset (Σ c, CyclicArc (γ c).length)}
  {X : Finset (Site n)} {D : Set (PairOn N X)} {Y T : PairOn N X → ⨂[𝕜] I : S, 𝒜 I.1.1}

omit [NeZero n] in
variable (𝕜 γ ρ S) in
/-- **A constant gauge transformation conjugates every factor by the same unit**: the
conjugation of an insertion by the constant `u` is the factorwise conjugation by `ρ(u)`, whatever
the endpoints of the intervals. -/
theorem insertionConj_repUnits_const (u : G.carrier) :
    insertionConj 𝕜 γ ((GaugeTransform.ofFun fun _ ↦ u : GaugeTransform _ n).repUnits ρ) S =
      unitsConjL 𝕜 (fun I : S ↦ ρ I.1.1 u) (fun I : S ↦ ρ I.1.1 u) :=
  rfl

namespace IsCovariantInsertion

/-- **The difference of covariant insertions is covariant.** -/
theorem sub (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (hT : IsCovariantInsertion 𝕜 γ ρ S D T) :
    IsCovariantInsertion 𝕜 γ ρ S D (Y - T) :=
  fun v q hq hq' ↦ by simp only [Pi.sub_apply, map_sub, hY v q hq hq', hT v q hq hq']

/-- **The flat value is invariant under the constant gauge transformations** ([WL]
`sec:small-field-map`, "The flat parts"): if the trivial pair lies in the domain, the factorwise
conjugation of `Y(1, 0)` by `ρ(u)` is `Y(1, 0)`, for every `u ∈ G`. -/
theorem unitsConjL_apply_trivial (hY : IsCovariantInsertion 𝕜 γ ρ S D Y)
    (hD : PairOn.trivial ∈ D) (u : G.carrier) :
    unitsConjL 𝕜 (fun I : S ↦ ρ I.1.1 u) (fun I : S ↦ ρ I.1.1 u) (Y PairOn.trivial) =
      Y PairOn.trivial := by
  have h := PairOn.const_smul_trivial (X := X) (n := n) (u : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  have := hY.map_gauge (.ofFun fun _ ↦ u) hD ((congrArg (· ∈ D) h).mpr hD)
  rw [← insertionConj_repUnits_const, ← this]
  exact congrArg Y h

/-- **The flat value of an insertion with one interval commutes with `ρ(G)`** ([WL]
`sec:small-field-map`, "the flat value of a group on one loop commutes with `π_i(G)`"): if the
intervals are at most one, `i`, the factor of `Y(1, 0)` satisfies `ρ(u) Y ρ(u)⁻¹ = Y`. -/
theorem units_mul_subsingletonEquiv_mul_inv [Subsingleton S] (i : S)
    (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (hD : PairOn.trivial ∈ D) (u : G.carrier) :
    (ρ i.1.1 u : 𝒜 i.1.1) * subsingletonEquiv i (Y PairOn.trivial) * ↑(ρ i.1.1 u)⁻¹ =
      subsingletonEquiv i (Y PairOn.trivial) := by
  have h := subsingletonEquiv_unitsConjL i (fun I : S ↦ ρ I.1.1 u) (fun I : S ↦ ρ I.1.1 u)
    (Y PairOn.trivial)
  rw [hY.unitsConjL_apply_trivial hD u] at h
  exact h.symm

end IsCovariantInsertion

variable [∀ c, NormOneClass (𝒜 c)]

omit [NeZero n] in
/-- **The identity tensor of one interval has norm one**, for the projective norm of algebras
whose identity has norm one. -/
theorem norm_tprod_one_of_card_eq_one (hS : S.card = 1) :
    ‖⨂ₜ[𝕜] I : S, (1 : 𝒜 I.1.1)‖ = 1 := by
  have : Subsingleton S := card_le_one_iff_subsingleton_coe.1 hS.le
  obtain ⟨i⟩ : Nonempty S := (card_pos.1 (by omega)).coe_sort
  rw [norm_tprod_of_subsingleton i, norm_one]

end Covariant

/-! ### The flat scalar of an insertion with one interval -/

section Irrep

variable {κ : Type*} {γ : κ → List (Bond n)} {π : κ → Irrep G}
  {S : Finset (Σ c, CyclicArc (γ c).length)} {X : Finset (Site n)} {D : Set (PairOn N X)}
  {Y T : PairOn N X → ⨂[ℂ] I : S, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ}

namespace IsCovariantInsertion

/-- **The flat value of an insertion with one interval is a multiple of the identity** ([WL]
`sec:small-field-map`, "The flat parts": "by Schur's lemma it is a multiple `c_W id` of the
identity"): for irreducible unitary representations `π_c` of the loops, a covariant insertion
with the one interval `i` and the trivial pair in its domain has
`Y(1, 0) = tr(Y_i(1, 0)) • ⨂ₜ 1`, with the normalised trace `tr` of its factor. -/
theorem eq_ntr_smul_tprod_one [Subsingleton S] (i : S)
    (hY : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D Y)
    (hD : PairOn.trivial ∈ D) :
    Y PairOn.trivial = ntr (subsingletonEquiv i (Y PairOn.trivial)) •
      ⨂ₜ[ℂ] I : S, (1 : Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ) := by
  have hA := (π i.1.1).eq_ntr_smul_one_of_toHom_mul_mul_toHom_inv_eq fun u ↦ by
    simpa [← map_inv] using hY.units_mul_subsingletonEquiv_mul_inv i hD u
  apply (subsingletonEquiv i).injective
  rw [map_smul, subsingletonEquiv_apply_tprod]
  exact hA

/-- **The flat scalar** ([WL] `sec:small-field-map`, "The flat parts"; `cor:production-bound`):
the flat value `Y(1, 0)` of a covariant insertion with one interval, for irreducible unitary
representations of the loops and a domain containing the trivial pair, is `c • ⨂ₜ 1` for exactly
one number `c`, and `|c|` is the projective norm of the flat value.  The number is the normalised
trace of the factor (`IsCovariantInsertion.eq_ntr_smul_tprod_one`). -/
theorem existsUnique_flatScalar (hS : S.card = 1) (hD : PairOn.trivial ∈ D)
    (hY : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D Y) :
    ∃! c : ℂ, Y PairOn.trivial =
        c • (⨂ₜ[ℂ] I : S, (1 : Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ)) ∧
      ‖c‖ = ‖Y PairOn.trivial‖ := by
  have : Subsingleton S := card_le_one_iff_subsingleton_coe.1 hS.le
  obtain ⟨i⟩ : Nonempty S := (card_pos.1 (by omega)).coe_sort
  have hone := norm_tprod_one_of_card_eq_one (𝕜 := ℂ)
    (𝒜 := fun c ↦ Matrix (Fin (π c).dim) (Fin (π c).dim) ℂ) hS
  have hnorm (c : ℂ) (h : Y PairOn.trivial = c • ⨂ₜ[ℂ] I : S, (1 : Matrix _ _ ℂ)) :
      ‖c‖ = ‖Y PairOn.trivial‖ := by
    rw [h, norm_smul, hone, mul_one]
  have hY₀ := hY.eq_ntr_smul_tprod_one i hD
  refine ⟨_, ⟨hY₀, hnorm _ hY₀⟩, fun c hc ↦ ?_⟩
  exact smul_left_injective ℂ (norm_ne_zero_iff.1 (hone ▸ one_ne_zero)) (hc.1.symm.trans hY₀)

/-- **The flat subtraction** ([WL] `sec:small-field-map`, "The flat parts": "the insertion is
split as `Y_W = c_W π_i(U_{k+1}(I_W)) + Y^d_W` … the second part `Y^d_W` vanishes at flat
data"; `cor:production-bound`, `|c_𝒢| ≤ P(𝒢)`): for a covariant insertion `Y` with one interval
and a covariant `T` (in [WL] the transport along the interval) whose flat value is `⨂ₜ 1`, there
is a number `c` such that `Y - c T` vanishes at the trivial pair and is covariant, and `|c|` is at
most `‖Y q‖` at a pair `q` of the domain (the hypothesis of `iSup_enorm_sub_smul_add_enorm_le`).
The holomorphy of the difference is `PairOn.HolomorphicOn.sub_smul`. -/
theorem exists_flatSubtraction (hS : S.card = 1) (hD : PairOn.trivial ∈ D)
    (hY : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D Y)
    (hT : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D T)
    (hT₀ : T PairOn.trivial =
      ⨂ₜ[ℂ] I : S, (1 : Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ)) :
    ∃ c : ℂ, (Y - c • T) PairOn.trivial = 0 ∧
      IsCovariantInsertion ℂ γ (fun k ↦ (π k).toUnitaryRep.toGL) S D (Y - c • T) ∧
      ∃ q ∈ D, ‖c‖ ≤ ‖Y q‖ := by
  obtain ⟨c, ⟨hc, hcn⟩, -⟩ := hY.existsUnique_flatScalar hS hD
  refine ⟨c, ?_, hY.sub (hT.smul c), PairOn.trivial, hD, hcn.le⟩
  rw [Pi.sub_apply, Pi.smul_apply, hT₀, hc, sub_self]

end IsCovariantInsertion

end Irrep

end CoreLean.WilsonLoop
