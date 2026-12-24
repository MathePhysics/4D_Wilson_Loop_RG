module

public import CoreLean.WilsonLoop.Core.ActivityMarks
public import CoreLean.WilsonLoop.Core.ActivitySumBounds
public import CoreLean.WilsonLoop.Core.FurtherPotentials

@[expose] public section

/-!
# Local factors and data with other potentials and marked factors

The proof of the Core's `lem:odd-factors` (`Continuum Limit Drafts/BALABAN_CORE.tex`) replaces the
data of `def:fluctuation-data`: the potentials `𝐕 = 𝐕^ev + 𝐕^od` by `𝐕^ev + u𝐕^od`, with a new
parameter `u`, and the marked factors by a single factor, the even or the odd part of their
product.  This file provides the general tools: the even and the odd parts of a function, the
conditions on a local function of the parameters and the field (a marked factor, or a potential),
and the data and the settings of `lem:activity-term` with other potentials and other marked
factors on the same domains.

## Main definitions

* `evenPart f`, `oddPart f`: the even and the odd parts `½(f(x) ± f(-x))` of a function.
* `DomainGeometry.HasPotentialBounds`: potentials satisfy `eq:data-potential-bounds`.
* `IsLocalFunction`: a function `𝒳(λ, A)` Borel in the field, reading the field on a set of
  bonds and holomorphic in `λ` below the threshold (`def:fluctuation-data`(ii), (iii)).
* `IsLocalFactor`: a local function bounded below the threshold (`def:fluctuation-data`(iii)).
* `FluctuationData.withPotential`: the data with other potentials.

## Main statements

* `evenPart_add_of_even_of_odd`, `oddPart_add_of_even_of_odd`: the parts of `g + h`, `g` even and
  `h` odd, are `g` and `h`; the parts are linear (`evenPart_add`, `evenPart_smul`, ...).
* `IsLocalFunction.evenPart`, `IsLocalFactor.evenPart` and the odd forms: the parts of a local
  function (factor) are local functions (factors).
* `FluctuationData.IsData.isLocalFunction_potential`,
  `FluctuationData.IsData.exists_isLocalFactor_potential`,
  `FluctuationData.IsData.exists_isLocalFactor_marked`,
  `DomainGeometry.IsFurtherPotential.isLocalFactor`: the potentials, the marked factors and the
  further potentials are local factors.
* `FluctuationData.IsData.withPotential`, `FluctuationData.IsData.addSmulPotential`,
  `FluctuationData.IsData.withMarks`: data with other potentials, with the potentials `𝐕 + u𝐖`
  in the parameters `(λ, u)` (the Core's "data with the parameter `u`, the potentials being affine
  in `u`"), and with other marked factors.
* `IsActivitySetting.of_isData`: the setting of `lem:activity-term` for other data on the same
  domains.
* `IsActivitySetting.isLocalFactor_prod`: the product of the marked factors is a local factor on
  the bonds of `S` in `D^#`.

## Implementation notes

* **The parts of a function** are defined for functions with values in a complex vector space, the
  values of the potentials and of the marked factors.
* **The forms for other marks** `IsActivitySumSetting.withMarks`,
  `IsBackgroundActivityOperators.withMarks`, `IsActivityOperatorsOn.withMarks`,
  `IsActivitySetting.of_isData` and `FluctuationData.IsData.withMarks` hold for any sets `N G'`
  of the marks; the `comapMarks` forms of the earlier files are their cases
  `N = K.markedCubes ∘ f`, not yet derived from them.

## References

* Core, `def:fluctuation-data`, `lem:activity-term`, `lem:odd-factors` and its proof.
-/

open Finset Metric

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The even and the odd parts of a function -/

section EvenOdd

variable {α β : Type*} [Neg α] [AddCommGroup β] [Module ℂ β]

/-- **The even part** `½(f(x) + f(-x))` of a function under `x ↦ -x`. -/
def evenPart (f : α → β) (x : α) : β :=
  (2 : ℂ)⁻¹ • (f x + f (-x))

/-- **The odd part** `½(f(x) - f(-x))` of a function under `x ↦ -x`. -/
def oddPart (f : α → β) (x : α) : β :=
  (2 : ℂ)⁻¹ • (f x - f (-x))

theorem evenPart_apply (f : α → β) (x : α) : evenPart f x = (2 : ℂ)⁻¹ • (f x + f (-x)) :=
  rfl

theorem oddPart_apply (f : α → β) (x : α) : oddPart f x = (2 : ℂ)⁻¹ • (f x - f (-x)) :=
  rfl

/-- A function is the sum of its even and its odd parts. -/
theorem evenPart_add_oddPart (f : α → β) : evenPart f + oddPart f = f := by
  funext x
  rw [Pi.add_apply, evenPart_apply, oddPart_apply, ← smul_add, add_add_sub_cancel, smul_add,
    ← invOf_eq_inv, invOf_two_smul_add_invOf_two_smul]

@[simp]
theorem evenPart_zero : evenPart (0 : α → β) = 0 := by
  funext x
  simp [evenPart_apply]

@[simp]
theorem oddPart_zero : oddPart (0 : α → β) = 0 := by
  funext x
  simp [oddPart_apply]

/-- The even part is additive. -/
theorem evenPart_add (f g : α → β) : evenPart (f + g) = evenPart f + evenPart g := by
  funext x
  simp only [evenPart_apply, Pi.add_apply, ← smul_add, add_add_add_comm]

/-- The odd part is additive. -/
theorem oddPart_add (f g : α → β) : oddPart (f + g) = oddPart f + oddPart g := by
  funext x
  simp only [oddPart_apply, Pi.add_apply, ← smul_add, add_sub_add_comm]

/-- The even part commutes with the scalars. -/
theorem evenPart_smul {S : Type*} [DistribSMul S β] [SMulCommClass S ℂ β] (c : S) (f : α → β) :
    evenPart (c • f) = c • evenPart f := by
  funext x
  simp only [evenPart_apply, Pi.smul_apply, ← smul_add, smul_comm c]

/-- The odd part commutes with the scalars. -/
theorem oddPart_smul {S : Type*} [DistribSMul S β] [SMulCommClass S ℂ β] (c : S) (f : α → β) :
    oddPart (c • f) = c • oddPart f := by
  funext x
  simp only [oddPart_apply, Pi.smul_apply, ← smul_sub, smul_comm c]

/-- The even part of an even function is the function. -/
theorem evenPart_of_even {f : α → β} (hf : f.Even) : evenPart f = f := by
  funext x
  rw [evenPart_apply, hf x, smul_add, ← invOf_eq_inv, invOf_two_smul_add_invOf_two_smul]

/-- The odd part of an odd function is the function. -/
theorem oddPart_of_odd {f : α → β} (hf : f.Odd) : oddPart f = f := by
  funext x
  rw [oddPart_apply, hf x, sub_neg_eq_add, smul_add, ← invOf_eq_inv,
    invOf_two_smul_add_invOf_two_smul]

/-- The even part of an odd function vanishes. -/
theorem evenPart_of_odd {f : α → β} (hf : f.Odd) : evenPart f = 0 := by
  funext x
  rw [evenPart_apply, hf x, add_neg_cancel, smul_zero, Pi.zero_apply]

/-- The odd part of an even function vanishes. -/
theorem oddPart_of_even {f : α → β} (hf : f.Even) : oddPart f = 0 := by
  funext x
  rw [oddPart_apply, hf x, sub_self, smul_zero, Pi.zero_apply]

/-- The even part of the sum of an even and an odd function is the even one. -/
theorem evenPart_add_of_even_of_odd {g h : α → β} (hg : g.Even) (hh : h.Odd) :
    evenPart (g + h) = g := by
  rw [evenPart_add, evenPart_of_even hg, evenPart_of_odd hh, add_zero]

/-- The odd part of the sum of an even and an odd function is the odd one. -/
theorem oddPart_add_of_even_of_odd {g h : α → β} (hg : g.Even) (hh : h.Odd) :
    oddPart (g + h) = h := by
  rw [oddPart_add, oddPart_of_even hg, oddPart_of_odd hh, zero_add]

end EvenOdd

section Parity

variable {α β : Type*} [InvolutiveNeg α] [AddCommGroup β] [Module ℂ β]

/-- The even part is even. -/
theorem evenPart_even (f : α → β) : (evenPart f).Even := fun x ↦ by
  rw [evenPart_apply, evenPart_apply, neg_neg, add_comm]

/-- The odd part is odd. -/
theorem oddPart_odd (f : α → β) : (oddPart f).Odd := fun x ↦ by
  rw [oddPart_apply, oddPart_apply, neg_neg, ← smul_neg, neg_sub]

end Parity

/-! ### The bounds of the potentials and the data with other potentials -/

/-- **`eq:data-potential-bounds`** (Core, `def:fluctuation-data`(ii)): where `ν(A(b)) < t` on the
bonds of `Y`, `𝐕(Y; λ, A) = ½⟨A, 𝒬 A⟩ + 𝐕''(Y; λ, A)` with
`|𝒬(b, b')(X, X')| ≤ ε_V e^{-2κ(d_n(Y) + #Y)} ν(X) ν(X')` and
`|𝐕''(Y; λ, A)| ≤ E₀ ε_V e^{-4/5 κ d_n(Y)}`, for `λ ∈ 𝓛`: the clause
`FluctuationData.IsData.potential_decomposition` for any potentials `𝐕`. -/
def DomainGeometry.HasPotentialBounds {T F P ι : Type*} [AddCommGroup F] [Module ℝ F]
    (Y : DomainGeometry T ι) (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV t : ℝ)
    (V : ι → P → (T → F) → ℂ) : Prop :=
  ∀ y, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ Y.bonds y, ν (A b) < t) →
    ∃ K : T → T → LinearMap.BilinMap ℝ F ℂ,
      (∀ b b' X X', ‖K b b' X X'‖ ≤
        εV * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * ν X * ν X') ∧
      ‖V y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ ≤
        E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y))

/-- **A local function on the bonds `S`**: a function `𝒳(λ, A)` of the parameters and the field,
Borel in the field, reading the field on `S` only and holomorphic in `λ ∈ 𝓛` where
`ν(A(b)) < t` on `S`.  These are the conditions of `def:fluctuation-data`(ii) on the potentials
(on the bonds of their domains) and of `def:fluctuation-data`(iii) on the marked factors, but for
the bounds (`IsLocalFactor`). -/
structure IsLocalFunction {T F P E' : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [MeasurableSpace E'] (ν : Seminorm ℝ F) (𝓛 : Set P) (t : ℝ) (S : Finset T)
    (X : P → (T → F) → E') : Prop where
  /-- The function is Borel in the field. -/
  measurable : ∀ l ∈ 𝓛, Measurable (X l)
  /-- The function reads the field on `S` only. -/
  congr : ∀ l (A A' : T → F), (∀ b ∈ S, A b = A' b) → X l A = X l A'
  /-- The function is holomorphic in the parameters, below the threshold. -/
  differentiableOn : ∀ A : T → F, (∀ b ∈ S, ν (A b) < t) → DifferentiableOn ℂ (fun l ↦ X l A) 𝓛

/-- **A local factor on the bonds `S`** with the bound `C`: a local function (`IsLocalFunction`)
bounded by `C` where `ν(A(b)) < t` on `S`.  With values in a complex normed space of finite
dimension, these are the conditions of `def:fluctuation-data`(iii) on a marked factor on `S`
(`FluctuationData.IsData.withMarks`, `FluctuationData.IsData.exists_isLocalFactor_marked`); the
potentials of data satisfy them on the bonds of their domains
(`FluctuationData.IsData.exists_isLocalFactor_potential`), and so do further potentials
(`DomainGeometry.IsFurtherPotential.isLocalFactor`). -/
structure IsLocalFactor {T F P E' : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [MeasurableSpace E'] (ν : Seminorm ℝ F) (𝓛 : Set P) (t : ℝ) (S : Finset T)
    (X : P → (T → F) → E') (C : ℝ) : Prop extends IsLocalFunction ν 𝓛 t S X where
  /-- The factor is bounded by `C` below the threshold. -/
  norm_le : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ S, ν (A b) < t) → ‖X l A‖ ≤ C

section LocalFunctions

variable {T F P E' : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [MeasurableSpace E'] {ν : Seminorm ℝ F} {𝓛 : Set P} {t : ℝ} {S : Finset T}
  {X X' : P → (T → F) → E'} {C C' : ℝ}

omit [MeasurableSpace F] in
/-- Where `ν(A(b)) < t` on `S`, so is `ν(-A(b))`. -/
private theorem neg_lt {A : T → F} (hA : ∀ b ∈ S, ν (A b) < t) : ∀ b ∈ S, ν ((-A) b) < t :=
  fun b hb ↦ by simpa only [Pi.neg_apply, map_neg_eq_map] using hA b hb

namespace IsLocalFunction

/-- The sum of two local functions on the same bonds is a local function. -/
theorem add [BorelSpace E'] [SecondCountableTopology E'] (h : IsLocalFunction ν 𝓛 t S X)
    (h' : IsLocalFunction ν 𝓛 t S X') : IsLocalFunction ν 𝓛 t S (X + X') where
  measurable l hl := (h.measurable l hl).add (h'.measurable l hl)
  congr l A A' hA := by simp only [Pi.add_apply, h.congr l A A' hA, h'.congr l A A' hA]
  differentiableOn A hA := (h.differentiableOn A hA).add (h'.differentiableOn A hA)

/-- **A local function at parameters pulled back** along a holomorphic map `φ` which maps `𝓛'`
into `𝓛`. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P'] {𝓛' : Set P'}
    (h : IsLocalFunction ν 𝓛 t S X) {φ : P' → P} (hφ : DifferentiableOn ℂ φ 𝓛')
    (hmaps : Set.MapsTo φ 𝓛' 𝓛) : IsLocalFunction ν 𝓛' t S (fun l ↦ X (φ l)) where
  measurable _ hl := h.measurable _ (hmaps hl)
  congr l := h.congr (φ l)
  differentiableOn A hA := (h.differentiableOn A hA).comp hφ hmaps

variable [MeasurableNeg F] [BorelSpace E'] [SecondCountableTopology E']

/-- **The even part of a local function** is a local function. -/
theorem evenPart (h : IsLocalFunction ν 𝓛 t S X) :
    IsLocalFunction ν 𝓛 t S (fun l ↦ evenPart (X l)) where
  measurable l hl :=
    ((h.measurable l hl).add ((h.measurable l hl).comp measurable_neg)).const_smul _
  congr l A A' hA := by
    simp only [evenPart_apply, h.congr l A A' hA,
      h.congr l (-A) (-A') fun b hb ↦ by simp [hA b hb]]
  differentiableOn A hA :=
    ((h.differentiableOn A hA).add (h.differentiableOn (-A) (neg_lt hA))).const_smul _

/-- **The odd part of a local function** is a local function. -/
theorem oddPart (h : IsLocalFunction ν 𝓛 t S X) :
    IsLocalFunction ν 𝓛 t S (fun l ↦ oddPart (X l)) where
  measurable l hl :=
    ((h.measurable l hl).sub ((h.measurable l hl).comp measurable_neg)).const_smul _
  congr l A A' hA := by
    simp only [oddPart_apply, h.congr l A A' hA,
      h.congr l (-A) (-A') fun b hb ↦ by simp [hA b hb]]
  differentiableOn A hA :=
    ((h.differentiableOn A hA).sub (h.differentiableOn (-A) (neg_lt hA))).const_smul _

end IsLocalFunction

namespace IsLocalFactor

/-- The sum of two local factors on the same bonds is a local factor, with the sum of the
bounds. -/
theorem add [BorelSpace E'] [SecondCountableTopology E'] (h : IsLocalFactor ν 𝓛 t S X C)
    (h' : IsLocalFactor ν 𝓛 t S X' C') : IsLocalFactor ν 𝓛 t S (X + X') (C + C') where
  toIsLocalFunction := h.toIsLocalFunction.add h'.toIsLocalFunction
  norm_le l hl A hA := (norm_add_le _ _).trans (add_le_add (h.norm_le l hl A hA)
    (h'.norm_le l hl A hA))

/-- **A local factor at parameters pulled back** along a holomorphic map `φ` which maps `𝓛'`
into `𝓛`. -/
theorem comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P'] {𝓛' : Set P'}
    (h : IsLocalFactor ν 𝓛 t S X C) {φ : P' → P} (hφ : DifferentiableOn ℂ φ 𝓛')
    (hmaps : Set.MapsTo φ 𝓛' 𝓛) : IsLocalFactor ν 𝓛' t S (fun l ↦ X (φ l)) C where
  toIsLocalFunction := h.toIsLocalFunction.comp hφ hmaps
  norm_le _ hl := h.norm_le _ (hmaps hl)

/-- A local factor has every bound of it. -/
theorem of_norm_le (h : IsLocalFactor ν 𝓛 t S X C)
    (hC' : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ S, ν (A b) < t) → ‖X l A‖ ≤ C') :
    IsLocalFactor ν 𝓛 t S X C' :=
  { h with norm_le := hC' }

omit [MeasurableSpace E'] in
private theorem norm_inv_two_smul_le {x y z : E'} (hx : ‖x‖ ≤ ‖y‖ + ‖z‖) (hy : ‖y‖ ≤ C)
    (hz : ‖z‖ ≤ C) : ‖(2 : ℂ)⁻¹ • x‖ ≤ C := by
  rw [norm_smul, norm_inv, Complex.norm_two]
  linarith

variable [MeasurableNeg F] [BorelSpace E'] [SecondCountableTopology E']

/-- **The even part of a local factor** is a local factor, with the same bound. -/
theorem evenPart (h : IsLocalFactor ν 𝓛 t S X C) :
    IsLocalFactor ν 𝓛 t S (fun l ↦ evenPart (X l)) C where
  toIsLocalFunction := h.toIsLocalFunction.evenPart
  norm_le l hl A hA := norm_inv_two_smul_le (norm_add_le _ _) (h.norm_le l hl A hA)
    (h.norm_le l hl (-A) (neg_lt hA))

/-- **The odd part of a local factor** is a local factor, with the same bound. -/
theorem oddPart (h : IsLocalFactor ν 𝓛 t S X C) :
    IsLocalFactor ν 𝓛 t S (fun l ↦ oddPart (X l)) C where
  toIsLocalFunction := h.toIsLocalFunction.oddPart
  norm_le l hl A hA := norm_inv_two_smul_le (norm_sub_le _ _) (h.norm_le l hl A hA)
    (h.norm_le l hl (-A) (neg_lt hA))

end IsLocalFactor

end LocalFunctions

/-- **Further potentials are local factors** on the bonds of their domains, with the bounds
`E₀ ε_W e^{-4/5 κ d_n(Y)}`. -/
theorem DomainGeometry.IsFurtherPotential.isLocalFactor {T F P ι : Type*} [AddCommGroup F]
    [Module ℝ F] [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εW t : ℝ}
    {W : ι → P → (T → F) → ℂ} (h : Y.IsFurtherPotential ν 𝓛 κ E₀ εW t W) (y : ι) :
    IsLocalFactor ν 𝓛 t (Y.bonds y) (W y) (E₀ * εW * Real.exp (-(4 / 5 * κ * Y.size y))) :=
  ⟨⟨h.measurable y, h.congr y, h.differentiableOn y⟩, h.norm_le y⟩

namespace FluctuationData

variable {T F P ι 𝔊 𝔊' : Type*} {E : 𝔊 → Type*} {E'' : 𝔊' → Type*}
  (D : FluctuationData T F P ι 𝔊 E)

/-- **The data with the potentials `V`**, and the cut-offs and the marked factors of `D`. -/
@[simps]
def withPotential (V : ι → P → (T → F) → ℂ) : FluctuationData T F P ι 𝔊 E :=
  { D with potential := V }

/-- The data with their own potentials are the data. -/
theorem withPotential_eq_self {V : ι → P → (T → F) → ℂ} (hV : V = D.potential) :
    D.withPotential V = D := by
  subst hV
  rfl

/-- The data with the potentials `𝐕 + 𝐖` are the data with the potentials `𝐕 + 𝐖`. -/
theorem addPotential_eq_withPotential (W : ι → P → (T → F) → ℂ) :
    D.addPotential W = D.withPotential (D.potential + W) :=
  rfl

variable [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G', NormedAddCommGroup (E'' G')] [∀ G', NormedSpace ℂ (E'' G')] [AddCommGroup F]
  [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)] [∀ G', MeasurableSpace (E'' G')] {D} {Y : DomainGeometry T ι}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- The potentials of data satisfy `eq:data-potential-bounds`. -/
theorem IsData.hasPotentialBounds (hD : D.IsData Y ν 𝓛 κ E₀ εV t) :
    Y.HasPotentialBounds ν 𝓛 κ E₀ εV t D.potential :=
  hD.potential_decomposition

/-- **The potentials of data are local functions** on the bonds of their domains. -/
theorem IsData.isLocalFunction_potential (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (y : ι) :
    IsLocalFunction ν 𝓛 t (Y.bonds y) (D.potential y) :=
  ⟨hD.measurable_potential y, hD.potential_congr y, hD.differentiableOn_potential y⟩

/-- **The potentials of data are local factors** on the bonds of their domains: local functions,
bounded below the threshold (`IsData.norm_potential_le`). -/
theorem IsData.exists_isLocalFactor_potential (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (y : ι) :
    ∃ C, IsLocalFactor ν 𝓛 t (Y.bonds y) (D.potential y) C :=
  ⟨_, hD.isLocalFunction_potential y, fun _ hl _ hA ↦ hD.norm_potential_le y hl hA⟩

/-- **The marked factors of data are local factors** on their bonds (`def:fluctuation-data`(iii));
the converse of `IsData.withMarks`. -/
theorem IsData.exists_isLocalFactor_marked (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (G : 𝔊) :
    ∃ C, IsLocalFactor ν 𝓛 t (D.markedBonds G) (D.marked G) C :=
  (hD.bounded_marked G).imp fun _ hC ↦
    ⟨⟨hD.measurable_marked G, hD.marked_congr G, hD.differentiableOn_marked G⟩, hC⟩

/-- **Data with other potentials** `V`, local functions on the bonds of their domains with the
bounds of `eq:data-potential-bounds`, are data. -/
theorem IsData.withPotential (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {V : ι → P → (T → F) → ℂ}
    (hV : ∀ y, IsLocalFunction ν 𝓛 t (Y.bonds y) (V y))
    (hb : Y.HasPotentialBounds ν 𝓛 κ E₀ εV t V) :
    (D.withPotential V).IsData Y ν 𝓛 κ E₀ εV t :=
  { hD with
    measurable_potential := fun y ↦ (hV y).measurable
    potential_congr := fun y ↦ (hV y).congr
    differentiableOn_potential := fun y ↦ (hV y).differentiableOn
    potential_decomposition := hb }

/-- **The data with the potentials `𝐕 + u𝐖` in the parameters `(λ, u)`** (Core, the proof of
`lem:odd-factors`: "data with the parameter `u`, the potentials being affine in `u`"): for local
functions `𝐖` on the bonds of the domains, they are data on `𝓛 × U` if the potentials `𝐕 + u𝐖`
satisfy `eq:data-potential-bounds` for every `u ∈ U`. -/
theorem IsData.addSmulPotential (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {U : Set ℂ}
    {W : ι → P → (T → F) → ℂ} (hW : ∀ y, IsLocalFunction ν 𝓛 t (Y.bonds y) (W y))
    (hb : ∀ u ∈ U, Y.HasPotentialBounds ν 𝓛 κ E₀ εV t (D.potential + u • W)) :
    (D.addSmulPotential W).IsData Y ν (𝓛 ×ˢ U) κ E₀ εV t :=
  have hmaps : Set.MapsTo Prod.fst (𝓛 ×ˢ U) 𝓛 := fun _ hp ↦ hp.1
  (hD.comapParam differentiableOn_fst hmaps).withPotential
    (fun y ↦
      { measurable := fun p hp ↦
          (hD.measurable_potential y p.1 hp.1).add (((hW y).measurable p.1 hp.1).const_mul _)
        congr := fun p A A' hA ↦ by
          simp only [comapParam_potential, hD.potential_congr y p.1 A A' hA,
            (hW y).congr p.1 A A' hA]
        differentiableOn := fun A hA ↦
          ((hD.differentiableOn_potential y A hA).comp differentiableOn_fst hmaps).add
            (differentiableOn_snd.mul (((hW y).differentiableOn A hA).comp differentiableOn_fst
              hmaps)) })
    fun y p hp ↦ hb p.2 hp.2 y p.1 hp.1

/-- **Data with other marked factors** `X G'` on the bonds `S G'`, local factors
(`def:fluctuation-data`(iii)), are data. -/
theorem IsData.withMarks (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {S : 𝔊' → Finset T}
    {X : (G' : 𝔊') → P → (T → F) → E'' G'} {C : 𝔊' → ℝ}
    (hX : ∀ G', IsLocalFactor ν 𝓛 t (S G') (X G') (C G')) :
    (D.withMarks S X).IsData Y ν 𝓛 κ E₀ εV t where
  εV_nonneg := hD.εV_nonneg
  measurable_cutoff := hD.measurable_cutoff
  cutoff_mem_Icc := hD.cutoff_mem_Icc
  cutoff_eq_one := hD.cutoff_eq_one
  cutoff_eq_zero := hD.cutoff_eq_zero
  measurable_potential := hD.measurable_potential
  potential_congr := hD.potential_congr
  differentiableOn_potential := hD.differentiableOn_potential
  potential_decomposition := hD.potential_decomposition
  measurable_marked G' := (hX G').measurable
  marked_congr G' := (hX G').congr
  differentiableOn_marked G' := (hX G').differentiableOn
  bounded_marked G' := ⟨C G', (hX G').norm_le⟩

end FluctuationData

/-! ### The settings for other data on the same domains -/

namespace FluctuationGeometry

variable {T ι 𝔊 𝔊' Q : Type*} {K : FluctuationGeometry T ι 𝔊 Q}

/-- The geometry of the Core's estimates does not read the marks. -/
theorem IsCoreGeometry.withMarks [Fintype T] [Fintype ι] [DecidableEq Q] {M κ C : ℝ}
    (h : K.IsCoreGeometry M κ C) (N : 𝔊' → Finset Q) : (K.withMarks N).IsCoreGeometry M κ C :=
  ⟨h.nonnegSize, h.isBondBounded, h.isDomainSummable⟩

/-- A geometry on a grid with other marks is one: the domains and the bonds are the same. -/
theorem IsGridGeometry.withMarks {n : ℕ} [NeZero n] {g : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} (hK : IsGridGeometry g K) (N : 𝔊' → Finset g.Idx) :
    IsGridGeometry g (K.withMarks N) :=
  ⟨⟨hK.isConn_domainCubes, hK.isConn_endCubes⟩, hK.linSize_domainCubes_le, hK.card_endCubes_le,
    hK.injective_domainCubes⟩

end FluctuationGeometry

/-- **The setting of `lem:activity-sum` does not read the marks**: it holds for the geometry with
the sets `N G'`. -/
theorem IsActivitySumSetting.withMarks {T ι 𝔊 𝔊' : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁)
    (N : 𝔊' → Finset g.Idx) : IsActivitySumSetting g G (K.withMarks N) κ κ₁ where
  isGridGeometry := hA.isGridGeometry.withMarks N
  side_dvd := hA.side_dvd
  le_ratio := hA.le_ratio
  ten_kappa2_le := hA.ten_kappa2_le
  κ₁_eq := hA.κ₁_eq

/-- **The bounds of the operators of the background do not read the marks**: they hold for the
geometry with the sets `N G'`. -/
theorem IsBackgroundActivityOperators.withMarks {T ι 𝔊 𝔊' P F W : Type*} [Fintype T]
    [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {c : FibrePairing F W} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {κ₁ : ℝ} {𝓛 : Set P}
    {γ η CB : ℝ} (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB)
    (N : 𝔊' → Finset g.Idx) : IsBackgroundActivityOperators c (K.withMarks N) O κ₁ 𝓛 γ η CB :=
  h

/-- **The bounds of the operators of the case (b) do not read the marks**: they hold for the
geometry with the sets `N G'`. -/
theorem IsActivityOperatorsOn.withMarks {T ι 𝔊 𝔊' P F W : Type*} [Fintype T]
    [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {c : FibrePairing F W} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z : Finset G.Idx}
    {κ₁ : ℝ} {𝓛 : Set P} {γ η CB : ℝ} (h : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γ η CB)
    (N : 𝔊' → Finset g.Idx) : IsActivityOperatorsOn c (K.withMarks N) O Z κ₁ 𝓛 γ η CB :=
  h

namespace IsActivitySetting

variable {T F P P' ι 𝔊 𝔊' E' Q : Type*} {E : 𝔊 → Type*} {E'' : 𝔊' → Type*} [Fintype T]
  [Fintype ι] [Fintype 𝔊] [Fintype 𝔊'] [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup P']
  [NormedSpace ℂ P'] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G, MeasurableSpace (E G)] [∀ G', NormedAddCommGroup (E'' G')]
  [∀ G', NormedSpace ℂ (E'' G')] [∀ G', MeasurableSpace (E'' G')] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}
  (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include h

/-- **The setting of `lem:activity-term` for other data on the same domains**: data `D'`, with any
parameters on an open set `𝓛'`, any marks marked on their sets `N G'` and any product `m'` of the
marked factors bounded by `X'_sup` below the threshold, are in the setting with the geometry with
the sets `N G'` if they are data with the constants of the setting. -/
theorem of_isData {D' : FluctuationData T F P' ι 𝔊' E''} {E''' : Type*}
    [NormedAddCommGroup E'''] [NormedSpace ℂ E''']
    {m' : ContinuousMultilinearMap ℂ E'' E'''} {𝓛' : Set P'} {Xsup' : ℝ}
    (N : 𝔊' → Finset Q) (hD : D'.IsData K.toDomainGeometry ν 𝓛' κ E₀ εV t)
    (hN : D'.IsMarkedOn (K.withMarks N)) (h𝓛' : IsOpen 𝓛')
    (hm' : ∀ l ∈ 𝓛', ∀ A : T → F, (∀ G, ∀ b ∈ D'.markedBonds G, ν (A b) < t) →
      ‖m' fun G ↦ D'.marked G l A‖ ≤ Xsup') :
    IsActivitySetting (K.withMarks N) D' m' ν 𝓛' κ E₀ εV t κ₁ δI M Xsup' cA CA where
  toIsCoreGeometry := h.toIsCoreGeometry.withMarks N
  toActivityConditions := h.toActivityConditions
  isData := hD
  isMarkedOn := hN
  isOpen := h𝓛'
  E₀_pos := h.E₀_pos
  εV_pos := h.εV_pos
  t_pos := h.t_pos
  le_norm := h.le_norm
  norm_marked_le := hm'

variable [MeasurableSpace E'] [BorelSpace E'] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, BorelSpace (E G)]

/-- **The product of the marked factors is a local factor on `D^#`** (Core, the proof of
`lem:odd-factors`: "a single factor with the support `D` and the values `𝒳_{𝔊'}`"): `𝒳 = m(𝒳_G)_G`
on the bonds of `S` in `D^#`, with the bound `X_sup` of the setting. -/
theorem isLocalFactor_prod :
    IsLocalFactor ν 𝓛 t (K.bondsIn (K.markedUnion univ)) (fun l A ↦ m fun G ↦ D.marked G l A)
      Xsup := by
  have hsub (G : 𝔊) : D.markedBonds G ⊆ K.bondsIn (K.markedUnion univ) := by
    rw [h.isMarkedOn G]
    exact FluctuationGeometry.bondsIn_mono
      (FluctuationGeometry.markedCubes_subset_markedUnion (mem_univ G))
  refine ⟨⟨fun l hl ↦ (h.isData.stronglyMeasurable_map_marked m hl).measurable,
    fun l A A' hA ↦ ?_, fun A hA ↦ ?_⟩, fun l hl A hA ↦
      h.norm_marked_le l hl A fun G b hb ↦ hA b (hsub G hb)⟩
  · simp only [h.isData.marked_congr _ l A A' fun b hb ↦ hA b (hsub _ hb)]
  · classical
    exact fun l hl ↦ (m.hasFDerivAt _).differentiableAt.comp_differentiableWithinAt l
      (differentiableOn_pi.2 (fun G ↦ h.isData.differentiableOn_marked G A fun b hb ↦
        hA b (hsub G hb)) l hl)

end IsActivitySetting

end CoreLean.WilsonLoop
