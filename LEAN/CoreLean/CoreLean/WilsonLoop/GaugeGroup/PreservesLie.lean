module

public import CoreLean.Algebra
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiMapsTo

/-!
# The maps which preserve the `𝔤`- and the `𝔤^c`-valued functions

Many operators of the sequences act on matrix-valued functions on a lattice and map the functions
with values in the Lie algebra `𝔤` (resp. in its complexification `𝔤^c`, Core `def:group`(i)) to
functions with values in `𝔤` (resp. `𝔤^c`): the covariant derivatives, the averages, the Hessians
and the compressed inverses built from them.  On such maps the compressions to the `𝔤`- and the
`𝔤^c`-valued functions are restrictions, hence multiplicative.  This file names the two
properties and gives their closure properties.

## Main definitions

* `GaugeGroup.PreservesLie G T`: the map `T : (ι → M_N(ℂ)) → (κ → M_N(ℂ))` maps the `𝔤`-valued
  functions to `𝔤`-valued functions.
* `GaugeGroup.PreservesLieC G T`: the same for `𝔤^c`.

## Main statements

* `GaugeGroup.PreservesLie.comp`, `GaugeGroup.PreservesLie.add`, …: closure under composition and
  the real linear operations (the complex ones for `PreservesLieC`).
* `GaugeGroup.PreservesLie.preservesLieC`: **a complex linear map which preserves the `𝔤`-valued
  functions preserves the `𝔤^c`-valued ones**, since `𝔤^c = 𝔤 ⊕ i𝔤`.
* `GaugeGroup.preservesLie_of_comp_comm`, `GaugeGroup.preservesLieC_of_comp_comm`: **a map which
  commutes with the pointwise real linear maps preserves the `𝔤`- and the `𝔤^c`-valued
  functions**, as the operators of the sequences at the trivial configuration do;
  `GaugeGroup.preservesLie_uncurry_comp_of_comp_comm`,
  `GaugeGroup.preservesLie_comp_curry_of_comp_comm`, `GaugeGroup.preservesLie_uncurry_of_comp_comm`
  for the curried forms.

## References

* Core `def:group`(i), `lem:lie-algebra`.
-/

@[expose] public section

namespace CoreLean.GaugeGroup

variable {N : ℕ} (G : GaugeGroup N) {ι κ ν : Type*}

/-- **`T` preserves the `𝔤`-valued functions**: it maps the functions `ι → M_N(ℂ)` with values in
the Lie algebra `𝔤` to functions `κ → M_N(ℂ)` with values in `𝔤`. -/
def PreservesLie (T : (ι → Matrix (Fin N) (Fin N) ℂ) → (κ → Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  Set.MapsTo T (Set.univ.pi fun _ ↦ G.lie) (Set.univ.pi fun _ ↦ G.lie)

/-- **`T` preserves the `𝔤^c`-valued functions**: it maps the functions `ι → M_N(ℂ)` with values in
the complexified Lie algebra `𝔤^c` to functions `κ → M_N(ℂ)` with values in `𝔤^c`. -/
def PreservesLieC (T : (ι → Matrix (Fin N) (Fin N) ℂ) → (κ → Matrix (Fin N) (Fin N) ℂ)) : Prop :=
  Set.MapsTo T (Set.univ.pi fun _ ↦ G.lieC) (Set.univ.pi fun _ ↦ G.lieC)

variable {G} {T : (κ → Matrix (Fin N) (Fin N) ℂ) → (ν → Matrix (Fin N) (Fin N) ℂ)}
  {S S' : (ι → Matrix (Fin N) (Fin N) ℂ) → (κ → Matrix (Fin N) (Fin N) ℂ)}

theorem preservesLie_iff :
    PreservesLie G S ↔ ∀ A, (∀ i, A i ∈ G.lie) → ∀ k, S A k ∈ G.lie := by
  simp [PreservesLie, Set.MapsTo]

theorem preservesLieC_iff :
    PreservesLieC G S ↔ ∀ A, (∀ i, A i ∈ G.lieC) → ∀ k, S A k ∈ G.lieC := by
  simp [PreservesLieC, Set.MapsTo]

theorem PreservesLie.apply_mem (hS : PreservesLie G S) {A : ι → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i, A i ∈ G.lie) (k : κ) : S A k ∈ G.lie :=
  preservesLie_iff.1 hS A hA k

theorem PreservesLieC.apply_mem (hS : PreservesLieC G S) {A : ι → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i, A i ∈ G.lieC) (k : κ) : S A k ∈ G.lieC :=
  preservesLieC_iff.1 hS A hA k

/-- A map whose values all lie in `𝔤^c` preserves the `𝔤^c`-valued functions. -/
theorem preservesLieC_of_forall_mem (hS : ∀ A k, S A k ∈ G.lieC) : PreservesLieC G S :=
  preservesLieC_iff.2 fun A _ ↦ hS A

/-! ### Closure properties -/

variable (G) in
theorem preservesLie_id : PreservesLie G (id : (ι → Matrix (Fin N) (Fin N) ℂ) → _) :=
  Set.mapsTo_id _

variable (G) in
theorem preservesLieC_id : PreservesLieC G (id : (ι → Matrix (Fin N) (Fin N) ℂ) → _) :=
  Set.mapsTo_id _

theorem PreservesLie.comp (hT : PreservesLie G T) (hS : PreservesLie G S) :
    PreservesLie G (T ∘ S) :=
  Set.MapsTo.comp hT hS

theorem PreservesLieC.comp (hT : PreservesLieC G T) (hS : PreservesLieC G S) :
    PreservesLieC G (T ∘ S) :=
  Set.MapsTo.comp hT hS

variable (G ι κ) in
theorem preservesLie_zero :
    PreservesLie G (0 : (ι → Matrix (Fin N) (Fin N) ℂ) → κ → Matrix (Fin N) (Fin N) ℂ) :=
  preservesLie_iff.2 fun _ _ _ ↦ G.zero_mem_lie

theorem PreservesLie.add (hG : G.LieInput) (hS : PreservesLie G S) (hS' : PreservesLie G S') :
    PreservesLie G (S + S') :=
  preservesLie_iff.2 fun _ hA k ↦ hG.add_mem _ (hS.apply_mem hA k) _ (hS'.apply_mem hA k)

theorem PreservesLie.neg (hS : PreservesLie G S) : PreservesLie G (-S) :=
  preservesLie_iff.2 fun _ hA k ↦ G.neg_mem_lie (hS.apply_mem hA k)

theorem PreservesLie.sub (hG : G.LieInput) (hS : PreservesLie G S) (hS' : PreservesLie G S') :
    PreservesLie G (S - S') :=
  preservesLie_iff.2 fun _ hA k ↦ hG.sub_mem (hS.apply_mem hA k) (hS'.apply_mem hA k)

theorem PreservesLie.smul (hS : PreservesLie G S) (r : ℝ) : PreservesLie G (r • S) :=
  preservesLie_iff.2 fun _ hA k ↦ by
    simpa [Pi.smul_apply, ← Complex.coe_smul] using G.smul_mem_lie (hS.apply_mem hA k) r

variable (G ι κ) in
theorem preservesLieC_zero (hG : G.LieInput) :
    PreservesLieC G (0 : (ι → Matrix (Fin N) (Fin N) ℂ) → κ → Matrix (Fin N) (Fin N) ℂ) :=
  preservesLieC_iff.2 fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem

theorem PreservesLieC.add (hG : G.LieInput) (hS : PreservesLieC G S) (hS' : PreservesLieC G S') :
    PreservesLieC G (S + S') :=
  preservesLieC_iff.2 fun _ hA k ↦
    (G.lieCSubmodule hG).add_mem (hS.apply_mem hA k) (hS'.apply_mem hA k)

theorem PreservesLieC.sub (hG : G.LieInput) (hS : PreservesLieC G S) (hS' : PreservesLieC G S') :
    PreservesLieC G (S - S') :=
  preservesLieC_iff.2 fun _ hA k ↦
    (G.lieCSubmodule hG).sub_mem (hS.apply_mem hA k) (hS'.apply_mem hA k)

theorem PreservesLieC.smul (hG : G.LieInput) (hS : PreservesLieC G S) (c : ℂ) :
    PreservesLieC G (c • S) :=
  preservesLieC_iff.2 fun _ hA k ↦ (G.lieCSubmodule hG).smul_mem c (hS.apply_mem hA k)

/-- **A complex linear map which preserves the `𝔤`-valued functions preserves the `𝔤^c`-valued
ones**: a `𝔤^c`-valued function is `A + iB` with `A`, `B` `𝔤`-valued (`𝔤^c = 𝔤 ⊕ i𝔤`), and
`T(A + iB) = TA + i TB`. -/
theorem PreservesLie.preservesLieC
    {S : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    (hS : PreservesLie G S) : PreservesLieC G S := by
  refine preservesLieC_iff.2 fun F hF k ↦ ?_
  choose A hA B hB hF using hF
  rw [show F = A + Complex.I • B from funext hF, map_add, map_smul]
  exact ⟨_, hS.apply_mem hA k, _, hS.apply_mem hB k, rfl⟩

/-! ### The maps commuting with the pointwise real linear maps

The operators of the sequences at the trivial configuration act on the values of the functions
only through real coefficients: they commute with every real linear map `f` of `M_N(ℂ)` applied
value by value.  Such a map preserves the functions with values in any real subspace
(`Submodule.mapsTo_univ_pi_of_comp_comm`), `𝔤` and `𝔤^c` in particular. -/

/-- **A map commuting with the pointwise real linear maps preserves the `𝔤`-valued functions**
(`Submodule.mapsTo_univ_pi_of_comp_comm`). -/
theorem preservesLie_of_comp_comm (hG : G.LieInput)
    (hS : ∀ (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) A, S (f ∘ A) = f ∘ S A) :
    PreservesLie G S :=
  (G.lieSubmodule hG).mapsTo_univ_pi_of_comp_comm hS

/-- **A map commuting with the pointwise real linear maps preserves the `𝔤^c`-valued
functions**, the sibling of `preservesLie_of_comp_comm` for `PreservesLieC`. -/
theorem preservesLieC_of_comp_comm (hG : G.LieInput)
    (hS : ∀ (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) A, S (f ∘ A) = f ∘ S A) :
    PreservesLieC G S :=
  ((G.lieCSubmodule hG).restrictScalars ℝ).mapsTo_univ_pi_of_comp_comm hS

/-! #### Curried forms

The `1`-forms `Fin 4 → Site n → M_N(ℂ)` of upstream are curried; a map from or to them is read on
the functions on `Fin 4 × Site n` through the currying. -/

/-- **A map to curried forms commuting with the pointwise real linear maps preserves the
`𝔤`-valued functions**, its values read through the uncurrying (`preservesLie_of_comp_comm`). -/
theorem preservesLie_uncurry_comp_of_comp_comm (hG : G.LieInput) {γ δ : Type*}
    {T : (ι → Matrix (Fin N) (Fin N) ℂ) → (γ → δ → Matrix (Fin N) (Fin N) ℂ)}
    (hT : ∀ (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) A,
      T (f ∘ A) = fun c d ↦ f (T A c d)) :
    PreservesLie G fun A : ι → Matrix (Fin N) (Fin N) ℂ ↦ Function.uncurry (T A) :=
  preservesLie_of_comp_comm hG fun f A ↦ by
    simp only [hT]
    rfl

/-- **A map of curried forms commuting with the pointwise real linear maps preserves the
`𝔤`-valued functions**, its arguments read through the currying (`preservesLie_of_comp_comm`). -/
theorem preservesLie_comp_curry_of_comp_comm (hG : G.LieInput) {α β : Type*}
    {T : (α → β → Matrix (Fin N) (Fin N) ℂ) → (κ → Matrix (Fin N) (Fin N) ℂ)}
    (hT : ∀ (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) A,
      T (fun a b ↦ f (A a b)) = f ∘ T A) :
    PreservesLie G fun A : α × β → Matrix (Fin N) (Fin N) ℂ ↦ T (Function.curry A) :=
  preservesLie_of_comp_comm hG fun f A ↦ hT f (Function.curry A)

/-- **A map of curried forms commuting with the pointwise real linear maps preserves the
`𝔤`-valued forms**, read through the currying on both sides: the uncurried conjugate
`uncurry ∘ T ∘ curry` commutes with the pointwise real linear maps
(`preservesLie_uncurry_comp_of_comp_comm`). -/
theorem preservesLie_uncurry_of_comp_comm (hG : G.LieInput) {α β γ δ : Type*}
    {T : (α → β → Matrix (Fin N) (Fin N) ℂ) → (γ → δ → Matrix (Fin N) (Fin N) ℂ)}
    (hT : ∀ (f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ) A,
      T (fun a b ↦ f (A a b)) = fun c d ↦ f (T A c d)) :
    PreservesLie G fun A : α × β → Matrix (Fin N) (Fin N) ℂ ↦
      Function.uncurry (T (Function.curry A)) :=
  preservesLie_uncurry_comp_of_comp_comm hG fun f A ↦ hT f (Function.curry A)

end CoreLean.GaugeGroup
