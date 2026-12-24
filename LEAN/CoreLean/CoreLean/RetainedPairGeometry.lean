module

public import CoreLean.RetainedBlockSize
public import CoreLean.HolderNorm
public import CoreLean.RetainedSupportRestriction

@[expose] public section

/-!
# Domains, local norms and second entries of Section 10

The geometric notions on the actual torus of a sequence `S : SeqDom` used by `def:local-divergence-form` and the
pair spaces of Section 10, BALABAN_CORE.tex (`caba3218c234`, lines 7313–7331), and `def:localisation`.

* The grid `π^{M'}_j` has the cubes `cell s c`, `c ∈ Lat ℓ s`, of side `s = M'a_j` (`gridSide`). `cubesOf`,
  `IsCubeUnion`, and `gridCentres` handle unions of its cubes.
* `def:localisation`(i), (ii) on this torus: two cubes *touch* if they have a point in common (`Touch`,
  literally). `tilde`, `tildeIter`, `cubeCompl` and `tildeNeg` are the operations `X^∼`, `X^{∼n}`, `X^c` and
  `X^{∼-n}`. Two cubes *share a wall* (`ShareWall`) if their centres differ by `±s e_μ`; for the closed cubes of a
  grid this is the manuscript's condition that the intersection contains a three-dimensional face. A localisation
  domain (`IsLocDomain`) is a union of grid cubes any two of which are joined by a chain of cubes of the union in
  which consecutive cubes share a wall (`def:localisation`(i), (iv)).
* The bonds and plaquettes of `X` are those at scale `0`: a positive fine bond with both ends in `X`
  (`SequenceOperators.bondsOf`), and a plaquette with its four corners in `X` (`LatticePaths.PlaqIn`), on the
  fine points `S.ef ⁻¹' X` of `X`. A bond is *interior* (`IsInteriorBond`) if every plaquette of `T^{(0)}` which
  contains it, namely `p_{μν}(x)` and `p_{μν}(x - e_ν)` up to orientation for `ν ≠ μ`, is a plaquette of `X`.
* `holderNormOn`: the supremum `eq:holder` restricted to a set of components and pairs of sites. Its instances
  `holder2On` and `holder0On` are the numbers `‖K‖^{(j)}_{β,X}` and `‖ψ‖^{(j)}_{β,X}` of
  `def:local-divergence-form`. The pair `x ≠ x'` enters if the smallest rectangular box containing the cells of the
  two values lies in `X` (`pairBox`). The cell of `K_{μν}(x)` is the plaquette `p_{μν}(x)`, and that of a `0`-form
  is the site. The box is formed in the covering space at the representative of `x' - x` of least norm
  (`ZMod.valMinAbs`), which is the displacement realised by the shortest paths. `holderGradOn` is the same number
  for the gradient of a `1-form`, with the cell of `(∇A)_{μν}(x)` formed by the bonds `(x, x + a₀e_ν)` and
  `(x + a₀e_μ, x + a₀e_μ + a₀e_ν)`.
* **`def:local-divergence-form`** (`IsOfSize`): `𝐉 = D^*_UK + D_Uψ + p` on the interior bonds of `X`, with the five
  numbers `eq:local-divergence-size` at most `γ`.

Modelling. The gauge field `U` and the forms are given on the whole fine lattice (`Config`, `Form0/1/2`). Every
quantity of the definition reads them only on `X`: the plaquettes of `X`, the stars of the interior bonds, the
sites of `X`, and the shortest paths inside the boxes of the Hölder numbers, which lie in `X`. The existence of
forms on `X` with the stated properties is therefore the existence of forms on the torus with these properties
on `X`. The pairs of Section 10, which are given on the bonds of `X` only, are read through
`supportedConfigValue` (`RetainedPairSpace.lean`).
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} (S : SeqDom)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-! ### Grids, unions of cubes, and localisation domains -/

/-- The side `M'a_j` of the cubes of the grid `π^{M'}_j`. -/
def gridSide (M' j : ℕ) : ℝ := (M' : ℝ) * sp S.L S.k j

/-- The union of the cubes of side `s` centred at the points of `C`. -/
def cubesOf (s : ℝ) (C : Set Torus) : Set Torus := ⋃ c ∈ C, cell s c

/-- `X` is a union of cubes of the grid of side `s`. -/
def IsCubeUnion (s : ℝ) (X : Set Torus) : Prop :=
  ∃ C ⊆ Lat (ellT S.L S.mT) s, X = cubesOf S s C

/-- The centres of the grid cubes contained in `X`. -/
def gridCentres (s : ℝ) (X : Set Torus) : Set Torus :=
  {c | c ∈ Lat (ellT S.L S.mT) s ∧ cell s c ⊆ X}

/-- Two cubes of the grid *touch* if they have a point in common (`def:localisation`(i)). -/
def Touch (s : ℝ) (c c' : Torus) : Prop := (cell s c ∩ cell s c').Nonempty

/-- `X^∼`: `X` with the cubes of the grid which touch a cube of `X` (`def:localisation`(ii)). -/
def tilde (s : ℝ) (X : Set Torus) : Set Torus :=
  X ∪ cubesOf S s {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ ∃ c ∈ gridCentres S s X, Touch S s c c'}

/-- `X^{∼n}`, the result of `n` operations `∼`. -/
def tildeIter (s : ℝ) (n : ℕ) (X : Set Torus) : Set Torus := (tilde S s)^[n] X

/-- `X^c`: the union of the cubes of the grid which are not in `X`. -/
def cubeCompl (s : ℝ) (X : Set Torus) : Set Torus :=
  cubesOf S s (Lat (ellT S.L S.mT) s \ gridCentres S s X)

/-- `X^{∼-n} = ((X^c)^{∼n})^c` (`def:localisation`(ii)). -/
def tildeNeg (s : ℝ) (n : ℕ) (X : Set Torus) : Set Torus :=
  cubeCompl S s (tildeIter S s n (cubeCompl S s X))

/-- The vector `s e_μ` of the torus. -/
def wallVec (s : ℝ) (μ : Fin 4) : Torus := Pi.single μ ((s : ℝ) : AddCircle (ellT S.L S.mT))

/-- Two cubes of the grid of side `s` *share a wall*: their centres differ by `±s e_μ`. -/
def ShareWall (s : ℝ) (c c' : Torus) : Prop :=
  ∃ μ : Fin 4, c' = c + wallVec S s μ ∨ c = c' + wallVec S s μ

/-- **A localisation domain** of the grid of side `s` (`def:localisation`(i), (iv), with `s = Ma_j`): a union of
cubes of the grid, any two of which are joined by a chain of its cubes in which consecutive cubes share a wall. -/
def IsLocDomainSide (s : ℝ) (X : Set Torus) : Prop :=
  ∃ C ⊆ Lat (ellT S.L S.mT) s, X = cubesOf S s C ∧
    ∀ c ∈ C, ∀ c' ∈ C, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ ShareWall S s a b) c c'

/-- **`X ∈ 𝐃_j`** for the grid `π_j = π^M_j` with the block size `M = L^{m_M}` of the sequence `S`. -/
def IsLocDomain (j : ℕ) (X : Set Torus) : Prop := IsLocDomainSide S (gridSide S (S.L ^ S.mM) j) X

theorem IsLocDomainSide.isCubeUnion {s : ℝ} {X : Set Torus} (h : IsLocDomainSide S s X) :
    IsCubeUnion S s X :=
  let ⟨C, hC, hX, _⟩ := h
  ⟨C, hC, hX⟩

/-! ### Bonds, plaquettes, and interior bonds of a set -/

/-- The fine points of a set of the torus. -/
abbrev fineSet (X : Set Torus) : Set Fine := S.ef ⁻¹' X

/-- A positive fine bond `(x, x + a₀e_μ)` of `X` is *interior* if every plaquette of `T^{(0)}` which contains it
is a plaquette of `X`. These plaquettes are `p_{μν}(x)` and `p_{μν}(x - a₀e_ν)`, `ν ≠ μ`, and their reverses. -/
def IsInteriorBond (W : Set Fine) (μ : Fin 4) (x : Fine) : Prop :=
  x ∈ bondsOf W μ ∧ ∀ ν, ν ≠ μ → PlaqIn W μ ν x ∧ PlaqIn W μ ν (x - unit _ ν)

/-! ### Suprema and Hölder numbers restricted to a set -/

/-- The supremum of `f` over the points with the property `P`; `0` if there are none. -/
def supOn {α : Type*} (P : α → Prop) (f : α → ℝ) : ℝ := sSup (f '' {a | P a})

theorem supOn_le_iff {α : Type*} [Finite α] {P : α → Prop} {f : α → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    supOn P f ≤ γ ↔ ∀ a, P a → f a ≤ γ := by
  constructor
  · intro h a ha
    exact (le_csSup ((Set.toFinite (f '' {a | P a})).bddAbove) ⟨a, ha, rfl⟩).trans h
  · intro h
    refine Real.sSup_le ?_ hγ
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha

theorem le_supOn {α : Type*} [Finite α] {P : α → Prop} {f : α → ℝ} {a : α} (ha : P a) :
    f a ≤ supOn P f :=
  le_csSup ((Set.toFinite (f '' {a | P a})).bddAbove) ⟨a, ha, rfl⟩

theorem supOn_nonneg {α : Type*} {P : α → Prop} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ supOn P f :=
  Real.sSup_nonneg (by rintro _ ⟨a, -, rfl⟩; exact hf a)

/-- The terms of `eq:holder` restricted to the components and pairs of sites with the property `P`. -/
def holderTermsOn {n : ℕ} [NeZero n] {ι : Type*} (L j : ℕ) (U : Config N n) (β : ℝ)
    (f : ι → Site n → Mat) (P : ι → Site n → Site n → Prop) : Set ℝ :=
  {t | ∃ i x x' γ, P i x x' ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ L ^ j ∧ Transports.IsShortest x x' γ ∧
    t = ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖}

/-- The Hölder number `eq:holder` at scale `j` restricted to the components and pairs with the property `P`. -/
def holderNormOn {n : ℕ} [NeZero n] {ι : Type*} (L j : ℕ) (U : Config N n) (β : ℝ)
    (f : ι → Site n → Mat) (P : ι → Site n → Site n → Prop) : ℝ :=
  sSup (holderTermsOn L j U β f P)

theorem holderTermsOn_subset {n : ℕ} [NeZero n] {ι : Type*} (L j : ℕ) (U : Config N n) (β : ℝ)
    (f : ι → Site n → Mat) (P : ι → Site n → Site n → Prop) :
    holderTermsOn L j U β f P ⊆ Transports.holderTerms L j U β f := by
  rintro t ⟨i, x, x', γ, -, hne, hd, hγ, rfl⟩
  exact ⟨i, x, x', γ, hne, hd, hγ, rfl⟩

/-- **`‖f‖^{(j)}_{β,P} ≤ H` iff every term of `eq:holder` with the property `P` is at most `H`.** -/
theorem holderNormOn_le_iff {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j : ℕ} {U : Config N n} {β : ℝ}
    {f : ι → Site n → Mat} {P : ι → Site n → Site n → Prop} {H : ℝ} (hH : 0 ≤ H) :
    holderNormOn L j U β f P ≤ H ↔ ∀ i x x' (γ : List (Bond n)), P i x x' → x ≠ x' →
      Blocks.d1 x x' ≤ L ^ j → Transports.IsShortest x x' γ →
      ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ H := by
  have hfin : (holderTermsOn L j U β f P).Finite :=
    Transports.holderTerms_finite.subset (holderTermsOn_subset L j U β f P)
  constructor
  · intro h i x x' γ hP hne hd hγ
    exact (le_csSup hfin.bddAbove ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩).trans h
  · intro h
    refine Real.sSup_le ?_ hH
    rintro t ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
    exact h i x x' γ hP hne hd hγ

theorem holderNormOn_nonneg {n : ℕ} [NeZero n] {ι : Type*} {L j : ℕ} {U : Config N n} {β : ℝ}
    {f : ι → Site n → Mat} {P : ι → Site n → Site n → Prop} : 0 ≤ holderNormOn L j U β f P := by
  refine Real.sSup_nonneg ?_
  rintro t ⟨i, x, x', γ, -, -, -, -, rfl⟩
  positivity

/-- The offsets of the corners of the cell of a component `K_{μν}(x)` of a `2`-form (the plaquette
`p_{μν}(x)`), and of the cell of a component `(∇A)_{μν}(x)` of the gradient of a `1`-form (the bonds
`(x, x + a₀e_ν)` and `(x + a₀e_μ, x + a₀e_μ + a₀e_ν)`). -/
def squareOffsets (μ ν : Fin 4) : Finset (Fin 4 → ℤ) :=
  {0, Pi.single μ 1, Pi.single ν 1, Pi.single μ 1 + Pi.single ν 1}

/-- The offset of the cell of the value of a `0`-form: the site itself. -/
def siteOffsets : Finset (Fin 4 → ℤ) := {0}

theorem squareOffsets_nonempty (μ ν : Fin 4) : (squareOffsets μ ν).Nonempty := ⟨0, by simp [squareOffsets]⟩

theorem siteOffsets_nonempty : siteOffsets.Nonempty := ⟨0, by simp [siteOffsets]⟩

/-- The smallest rectangular box containing the cells with the offsets `O` at the sites `x` and `x'`. It is formed
in the covering space, at the representative `d` of `x' - x` of least norm, and projected to the torus. -/
def pairBox (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty) (x x' : Fine) : Set Torus :=
  let d : Fin 4 → ℤ := fun ν => (x' ν - x ν).valMinAbs
  let lo : Fin 4 → ℝ := fun ν => (min 0 (d ν) + O.inf' hO (fun o => o ν) : ℤ)
  let hi : Fin 4 → ℝ := fun ν => (max 0 (d ν) + O.sup' hO (fun o => o ν) : ℤ)
  {z | ∃ t : Fin 4 → ℝ, (∀ ν, a0 S * ((x ν).val + lo ν) ≤ t ν ∧ t ν ≤ a0 S * ((x ν).val + hi ν)) ∧
    z = fun ν => ((t ν : ℝ) : AddCircle (ellT S.L S.mT))}

/-- `‖K‖^{(j)}_{β,X}` for a `2`-form: the components `K_{μν}`, `μ ≠ ν`, and the pairs of sites whose box lies in
`X`, with the transports of `U`. -/
def holder2On (X : Set Torus) (j : ℕ) (U : Cfg) (β : ℝ) (K : Form2 N (SequenceAverages.N0 S)) : ℝ :=
  holderNormOn S.L j U β (fun q : Fin 4 × Fin 4 => K q.1 q.2)
    (fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)

/-- `‖ψ‖^{(j)}_{β,X}` for a `0`-form. -/
def holder0On (X : Set Torus) (j : ℕ) (U : Cfg) (β : ℝ) (ψ : Form0 N (SequenceAverages.N0 S)) : ℝ :=
  holderNormOn S.L j U β (fun _ : Unit => ψ) (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X)

/-- `‖∇_UA‖^{(j)}_{β,X}` for the gradient of a `1`-form, with the cells of the gradient. -/
def holderGradOn (X : Set Torus) (j : ℕ) (U : Cfg) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  holderNormOn S.L j U β (Transports.gradU (aC S) U A)
    (fun q x x' => pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)

/-- `‖K‖_∞` over the plaquettes of `X`. -/
def sup2On (X : Set Torus) (K : Form2 N (SequenceAverages.N0 S)) : ℝ :=
  supOn (fun q : Fin 4 × Fin 4 × Fine => q.1 ≠ q.2.1 ∧ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
    (fun q => ‖K q.1 q.2.1 q.2.2‖)

/-- `‖ψ‖_∞` over the sites of `X`. -/
def sup0On (X : Set Torus) (ψ : Form0 N (SequenceAverages.N0 S)) : ℝ :=
  supOn (fun x : Fine => x ∈ fineSet S X) (fun x => ‖ψ x‖)

/-- `‖p‖_∞` over the interior bonds of `X`. -/
def supInteriorOn (X : Set Torus) (p : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  supOn (fun q : Fin 4 × Fine => IsInteriorBond S (fineSet S X) q.1 q.2) (fun q => ‖p q.1 q.2‖)

/-- `‖A‖_∞` over the bonds of `X`. -/
def sup1On (X : Set Torus) (A : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  supOn (fun q : Fin 4 × Fine => q.2 ∈ bondsOf (fineSet S X) q.1) (fun q => ‖A q.1 q.2‖)

/-- `‖∇_UA‖_∞` over the components of the gradient whose cells lie in `X`. -/
def supGradOn (X : Set Torus) (U : Cfg) (A : Form1 N (SequenceAverages.N0 S)) : ℝ :=
  supOn (fun q : Fin 4 × Fin 4 × Fine => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
    (fun q => ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖)

/-! ### Second entries on a domain -/

/-- The forms `K`, `ψ`, `p` of `def:local-divergence-form` for `𝐉` at scale `j` on `X`. They take values in `𝔤^c`
on the plaquettes, sites and interior bonds of `X`. The identity `𝐉 = D^*_UK + D_Uψ + p` (`eq:divergence-form`)
holds on the interior bonds of `X`, and the five numbers `eq:local-divergence-size`, with the exponent `β_d`, are
at most `γ`. -/
structure DivergenceFormsOn {G : GaugeGroup N} (hG : G.LieInput) (βd : ℝ) (X : Set Torus) (U : Cfg) (j : ℕ)
    (γ : ℝ) (J : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : Prop where
  K_mem : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lieC
  ψ_mem : ∀ x ∈ fineSet S X, ψ x ∈ G.lieC
  p_mem : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p μ x ∈ G.lieC
  eq : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
    J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x
  K_sup : sp S.L S.k j ^ 2 * sup2On S X K ≤ γ
  K_holder : sp S.L S.k j ^ 2 * holder2On S X j U βd K ≤ γ
  ψ_sup : sp S.L S.k j ^ 2 * sup0On S X ψ ≤ γ
  ψ_holder : sp S.L S.k j ^ 2 * holder0On S X j U βd ψ ≤ γ
  p_sup : sp S.L S.k j ^ 3 * supInteriorOn S X p ≤ γ
  /-- `K` is a `2`-form: it is antisymmetric on the plaquettes of `X`. -/
  K_skew : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K ν μ x = -K μ ν x

/-- **`def:local-divergence-form`**: `𝐉` is *of the size `γ` at scale `j` on `X`*, with respect to `U`. -/
def IsOfSize {G : GaugeGroup N} (hG : G.LieInput) (βd : ℝ) (X : Set Torus) (U : Cfg) (j : ℕ) (γ : ℝ)
    (J : Form1 N (SequenceAverages.N0 S)) : Prop :=
  0 ≤ γ ∧ ∃ K ψ p, DivergenceFormsOn S hG βd X U j γ J K ψ p

end RetainedSmallField
end CoreLean
