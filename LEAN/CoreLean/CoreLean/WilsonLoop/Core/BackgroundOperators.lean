module

public import CoreLean.WilsonLoop.Core.ActivityRestrict

@[expose] public section

/-!
# The operators of the walk families at the background

The fluctuation integrals of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`, `lem:fluctuation-identity`, `lem:activity-term`) are formed with the
conditioning operators of the walk families, `O(λ; Z₀; s)`, in the parameters `λ ∈ 𝓛`, the unions
`Z₀` of cubes of `π_n` and the parameters `s` of the cubes of `π_{n+1}`.  The Core's proofs use four
of their properties, which the walk families of a step owe:

* the bounds of the walk expansions for the nonempty `Z₀` (`IsBackgroundActivityOperators`, the
  steps A–C of `lem:activity-term`);
* the locality in the parameters (`IsParamLocal`, `lem:fluctuation-identity`(ii));
* at `s = (1, …, 1)`, the operators of the background quadruple (`IsBackgroundFamily`, from
  `ConditioningOperators.IsBackgroundAt`, `lem:fluctuation-identity`(i));
* the locality of the linked classes (`IsClassLocal`, `lem:fluctuation-identity`(iii)).

The first three give the expansion of the fluctuation integral in the activities, the fourth their
factorisation.  This file bundles them, at one parameter `λ` and at all of them.

## Main definitions

* `IsBackgroundFamily`: at `s = (1, …, 1)`, the operators of the background quadruple for every
  nonempty `Z₀` (`lem:fluctuation-identity`(i)).
* `IsBackgroundExpansionOperatorsAt`, `IsBackgroundOperatorsAt`: **the operators at the background
  quadruple, at a parameter `λ`**: the bounds on the domain of all the parameters `𝓛`, and at `λ`
  the locality in the parameters and the background (`lem:fluctuation-identity`(i), (ii)), and the
  locality of the linked classes (with (iii)).
* `IsBackgroundExpansionOperators`, `IsBackgroundOperators`: the same at every `λ ∈ 𝓛`, which the
  walk families of a step owe.

## Main statements

* `IsBackgroundExpansionOperators.at`, `IsBackgroundOperators.at`: the properties at every
  `λ ∈ 𝓛` give those at `λ`.
* `IsBackgroundOperators.mono`, `IsBackgroundOperators.mono_consts`: on a smaller set of
  parameters `λ`, and with a smaller `γ` and larger `η`, `C_B`.

## Implementation notes

* **Nonempty `Z₀`.**  The Core forms the operators for nonempty `Z₀` only; the bounds and the
  background are asked there.  The locality properties are statements about all the unions.
* **One parameter.**  The statements at one `λ` (the polymer representation of `𝖨(λ)`) take the
  forms at `λ`; the bounds are asked on all of `𝓛`, since they include the holomorphy in `λ`.
* **The quadruples of the case (b)** carry the bounds of the walk expansions only, at the activity
  pairs of their polymer (`IsActivityOperatorsOn`, `Core/ActivityRestrict.lean`); the background
  bounds give them (`IsBackgroundActivityOperators.isActivityOperatorsOn`).

## References

* Core, `def:fluctuation-activities`(iii), `lem:fluctuation-identity`(i)–(iii) and their proofs,
  `lem:activity-term` (the steps A–C), `lem:walk-expansion-parameters`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F W ι 𝔊 P : Type*} [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup P] [NormedSpace ℂ P]

/-! ### The background -/

/-- **The family of the operators of the background quadruple** (Core, the proof of
`lem:fluctuation-identity`(i), from `lem:walk-expansion-parameters`(iii) at `s = (1, …, 1)`): for
every nonempty union `Z₀` of cubes, the operators `O(Z₀; 1)` at the parameters `s = (1, …, 1)` are
those of the background quadruple on the bonds of `Z₀`, for the form `Γ` and the root `Tr`
(`ConditioningOperators.IsBackgroundAt`).  The Core forms the operators for nonempty `Z₀` only.
The walk families of a step owe it at every parameter `λ`. -/
def IsBackgroundFamily {Q Q' : Type*} [DecidableEq Q] (c : FibrePairing F W)
    (K : FluctuationGeometry T ι 𝔊 Q) (O : Finset Q → (Q' → ℂ) → ConditioningOperators T W)
    (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) : Prop :=
  ∀ Z₀ : Finset Q, Z₀.Nonempty → (O Z₀ 1).IsBackgroundAt c (K.bondsIn Z₀) Γ Tr

/-! ### At one parameter -/

/-- **The operators of the expansion at the background quadruple, at a parameter `λ`** (Core,
`def:fluctuation-activities`(iii), the proofs of `lem:fluctuation-identity`(i), (ii) and the steps
A–C of `lem:activity-term`): the family `O(λ'; Z₀; s)` of the conditioning operators

* satisfies the bounds of the walk expansions (`IsBackgroundActivityOperators`, with `γ = γ_f`,
  `η = c_A M⁻⁴`, `C_B`) on the polydisc `|s(Δ)| < e^{κ₁+1}` of the parameters outside the centre
  `Z'₀`, times `𝓛`, for every nonempty `Z₀`;
* at `λ`, does not read the parameters of the centre, and `f(Z₀; ·)` does not read those of a
  component without a cube of the centre (`IsParamLocal`);
* at `λ` and `s = (1, …, 1)`, is the operators of the background quadruple for the form `Γ` and the
  root `Tr`, for every nonempty `Z₀` (`IsBackgroundFamily`).

These are the hypotheses on the operators of the expansion `𝖨 = ∫ 𝖥(∅) dμ_𝖢 + Σ_Z 𝖧(Z)` of
`lem:fluctuation-identity`(iv). -/
structure IsBackgroundExpansionOperatorsAt (c : FibrePairing F W)
    (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (κ₁ : ℝ) (𝓛 : Set P)
    (γ η CB : ℝ) (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F))
    (l : P) : Prop where
  /-- The bounds of the walk expansions on the polydisc of the parameters outside the centre. -/
  isBackgroundActivityOperators : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB
  /-- The locality in the parameters at `λ`. -/
  isParamLocal : IsParamLocal g G K c (O l)
  /-- The operators of the background quadruple at `λ` and `s = (1, …, 1)`. -/
  isBackgroundAt : IsBackgroundFamily c K (O l) Γ Tr

/-- **The operators of the walk families at the background quadruple, at a parameter `λ`** (Core,
the proofs of `lem:fluctuation-identity`(i)–(iii)): `IsBackgroundExpansionOperatorsAt`, and at `λ`
the operators split over separated parts (`IsClassLocal`).  These are the hypotheses on the
operators of the factorisation of the activities and of the polymer representation
`eq:fluctuation-polymers`. -/
structure IsBackgroundOperatorsAt (c : FibrePairing F W) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (κ₁ : ℝ) (𝓛 : Set P)
    (γ η CB : ℝ) (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F))
    (l : P) : Prop extends IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr l where
  /-- The locality of the linked classes at `λ`. -/
  isClassLocal : IsClassLocal g G K c (O l)

/-! ### At every parameter -/

/-- **The operators of the expansion at the background quadruple** (Core,
`def:fluctuation-activities`(iii), the proofs of `lem:fluctuation-identity`(i), (ii) and the steps
A–C of `lem:activity-term`): `IsBackgroundExpansionOperatorsAt` at every `λ ∈ 𝓛`. -/
structure IsBackgroundExpansionOperators (c : FibrePairing F W)
    (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (κ₁ : ℝ) (𝓛 : Set P)
    (γ η CB : ℝ) (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) :
    Prop where
  /-- The bounds of the walk expansions on the polydisc of the parameters outside the centre. -/
  isBackgroundActivityOperators : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB
  /-- The locality in the parameters. -/
  isParamLocal : ∀ l ∈ 𝓛, IsParamLocal g G K c (O l)
  /-- The operators of the background quadruple at `s = (1, …, 1)`. -/
  isBackgroundAt : ∀ l ∈ 𝓛, IsBackgroundFamily c K (O l) Γ Tr

/-- **The operators of the walk families at the background quadruple** (Core,
`def:fluctuation-activities`(iii), the proofs of `lem:fluctuation-identity`(i)–(iii) and the steps
A–C of `lem:activity-term`): `IsBackgroundOperatorsAt` at every `λ ∈ 𝓛`.  The walk families of a
step owe it. -/
structure IsBackgroundOperators (c : FibrePairing F W) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (κ₁ : ℝ) (𝓛 : Set P)
    (γ η CB : ℝ) (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) :
    Prop extends IsBackgroundExpansionOperators c K O κ₁ 𝓛 γ η CB Γ Tr where
  /-- The locality of the linked classes. -/
  isClassLocal : ∀ l ∈ 𝓛, IsClassLocal g G K c (O l)

variable {c : FibrePairing F W} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {κ₁ : ℝ} {𝓛 : Set P}
  {γ η CB : ℝ} {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)}
  {l : P}

/-- **The properties at a parameter, pulled back along a holomorphic map** `φ : P' → P` which maps
`𝓛'` into `𝓛`: the family `λ' ↦ O(φ λ')` has them at `λ'` if `O` has them at `φ λ'`. -/
theorem IsBackgroundExpansionOperatorsAt.comp {P' : Type*} [NormedAddCommGroup P']
    [NormedSpace ℂ P'] {𝓛' : Set P'} {φ : P' → P} {l : P'}
    (h : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr (φ l))
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsBackgroundExpansionOperatorsAt c K (fun l ↦ O (φ l)) κ₁ 𝓛' γ η CB Γ Tr l where
  isBackgroundActivityOperators := h.isBackgroundActivityOperators.comp hφ hmaps
  isParamLocal := h.isParamLocal
  isBackgroundAt := h.isBackgroundAt

/-- **The properties at a parameter, with the locality of the linked classes, pulled back** along
a holomorphic map `φ : P' → P` which maps `𝓛'` into `𝓛`. -/
theorem IsBackgroundOperatorsAt.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P']
    {𝓛' : Set P'} {φ : P' → P} {l : P'} (h : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr (φ l))
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsBackgroundOperatorsAt c K (fun l ↦ O (φ l)) κ₁ 𝓛' γ η CB Γ Tr l :=
  { h.toIsBackgroundExpansionOperatorsAt.comp hφ hmaps with isClassLocal := h.isClassLocal }

namespace IsBackgroundExpansionOperators

variable (h : IsBackgroundExpansionOperators c K O κ₁ 𝓛 γ η CB Γ Tr)
include h

/-- The properties at every `λ ∈ 𝓛` give those at `λ`. -/
theorem «at» (hl : l ∈ 𝓛) : IsBackgroundExpansionOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr l where
  isBackgroundActivityOperators := h.isBackgroundActivityOperators
  isParamLocal := h.isParamLocal l hl
  isBackgroundAt := h.isBackgroundAt l hl

/-- The properties hold on every smaller set of parameters `λ`. -/
theorem mono {𝓛' : Set P} (h𝓛 : 𝓛' ⊆ 𝓛) :
    IsBackgroundExpansionOperators c K O κ₁ 𝓛' γ η CB Γ Tr where
  isBackgroundActivityOperators := h.isBackgroundActivityOperators.mono h𝓛
  isParamLocal l hl := h.isParamLocal l (h𝓛 hl)
  isBackgroundAt l hl := h.isBackgroundAt l (h𝓛 hl)

/-- The properties hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem mono_consts {γ' η' CB' : ℝ} (hγ : γ' ≤ γ) (hη : η ≤ η') (hCB : CB ≤ CB') :
    IsBackgroundExpansionOperators c K O κ₁ 𝓛 γ' η' CB' Γ Tr :=
  { h with
    isBackgroundActivityOperators := h.isBackgroundActivityOperators.mono_consts hγ hη hCB }

/-- **The properties pulled back along a holomorphic map** `φ : P' → P` which maps `𝓛'` into
`𝓛`. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P'] {𝓛' : Set P'} {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsBackgroundExpansionOperators c K (fun l ↦ O (φ l)) κ₁ 𝓛' γ η CB Γ Tr where
  isBackgroundActivityOperators := h.isBackgroundActivityOperators.comp hφ hmaps
  isParamLocal _ hl := h.isParamLocal _ (hmaps hl)
  isBackgroundAt _ hl := h.isBackgroundAt _ (hmaps hl)

end IsBackgroundExpansionOperators

namespace IsBackgroundOperators

variable (h : IsBackgroundOperators c K O κ₁ 𝓛 γ η CB Γ Tr)
include h

/-- The properties at every `λ ∈ 𝓛` give those at `λ`. -/
theorem «at» (hl : l ∈ 𝓛) : IsBackgroundOperatorsAt c K O κ₁ 𝓛 γ η CB Γ Tr l :=
  { h.toIsBackgroundExpansionOperators.at hl with isClassLocal := h.isClassLocal l hl }

/-- The properties hold on every smaller set of parameters `λ`. -/
theorem mono {𝓛' : Set P} (h𝓛 : 𝓛' ⊆ 𝓛) : IsBackgroundOperators c K O κ₁ 𝓛' γ η CB Γ Tr :=
  { h.toIsBackgroundExpansionOperators.mono h𝓛 with
    isClassLocal := fun l hl ↦ h.isClassLocal l (h𝓛 hl) }

/-- The properties hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem mono_consts {γ' η' CB' : ℝ} (hγ : γ' ≤ γ) (hη : η ≤ η') (hCB : CB ≤ CB') :
    IsBackgroundOperators c K O κ₁ 𝓛 γ' η' CB' Γ Tr :=
  { h.toIsBackgroundExpansionOperators.mono_consts hγ hη hCB with isClassLocal := h.isClassLocal }

/-- **The properties pulled back along a holomorphic map** `φ : P' → P` which maps `𝓛'` into
`𝓛`. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P'] {𝓛' : Set P'} {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsBackgroundOperators c K (fun l ↦ O (φ l)) κ₁ 𝓛' γ η CB Γ Tr :=
  { h.toIsBackgroundExpansionOperators.comp hφ hmaps with
    isClassLocal := fun _ hl ↦ h.isClassLocal _ (hmaps hl) }

end IsBackgroundOperators

end CoreLean.WilsonLoop
