module

public import CoreLean.WilsonLoop.Core.BareFeynmanGaugeFactorChannels
public import CoreLean.WilsonLoop.Core.MomentumMonomial
public import CoreLean.WilsonLoop.Core.SymbolsAtOneBounds
public import CoreLean.WilsonLoop.Core.VertexSymbolsJetBounds

/-!
# The singularities of the integrand of the factor of the Feynman gauge determinant

Supplement `S-prop:bare-polarisation`, Step 2: the one-loop integrand of the factor `1 + S_D 𝒲` of
the Feynman gauge determinant (`bareFeynmanGaugeFactorSymbols`, with the propagator `1`) has
singularities of degree at most `3` at `p' ∈ {0, ±p}`.

The vertices of `S_D 𝒲` are products of the propagators `s⁻¹`, the differences `D₀`, `D₀ᵀ`, the
symbol `𝐇₀` of the Hessian, the projections `Π` and the vertices of `𝐇`, `D`, `Dᵀ`, `Dᵀ D`
(`bareFeynmanGaugeFactorSymbols_s₁_eq`, `bareFeynmanGaugeFactorSymbols_s₂_eq`), between which the
identities `𝐇₀ D₀ = 0`, `D₀ᵀ 𝐇₀ = 0` remove the terms that the norms alone would count with
degree `4` (`Core/BareSchurHessianSandwich.lean`).  Each remaining product is bounded by a
monomial in the distances `d(p' + kp)` (`momentumMonomial`): the factors at `0` are
`d^1` (`D₀`, `D₀ᵀ`), `d^2` (`𝐇₀`), `d^{-2}` (the propagators) and `d^0` (`Π`), and the vertices
are bounded on the bounded sets of momenta (`VertexSymbols.IsContinuous`).  The degrees are
then counted by `isBigO_momentumMonomial_sum`, separately on the two channels of the vertex of
second order: the products with the internal lines at `p' + p`, singular at `p' ≡ 0, -p`, and those
with the internal lines at `p' - p`, singular at `p' ≡ 0, p`.

## Main statements

* `isBigO_bareCovariantDerivativeSymbols_f₀` and its twins: the symbols at `0` of the factors as
  monomials.
* `isBigO_cellMap_comp`, `isBigO_cellMap_add`, `isBigO_cellMap_sub`, `isBigO_cellMap_neg`: the
  calculus of the bounds of the maps between the cells `D → 𝔤^c`; `isBigO_cellMap_add_add`,
  `isBigO_cellMap_sub_sub`: sums of maps with different nonnegative bounds;
  `isBigO_cellMap_comp_mul` and its one-sided versions: with weights, the bounds of the vertices
  which vanish at zero momenta.
* `hasJetBounds_cells_add`, `hasJetBounds_cells_sub`, `hasJetBounds_cells_withSymbolZero`: the
  calculus of the jet bounds (`VertexSymbols.HasJetBounds`) for vertex symbols between the cells.
* `isBigO_bareSchurHessianSymbols_s₁_comp`, `isBigO_comp_bareSchurHessianSymbols_s₁'_add` and
  their twins: the vertices of the Schur Hessian between the differences have the degree of one
  difference, times the bound of the vertex of `𝐇`.
* `isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul`, `isBigO_bareFeynmanGaugeFactorSymbols_s₁'_mul`:
  the vertices of first order of `S_D 𝒲` with the weight of the vertex of `𝐇`;
  `isBigO_bareFeynmanGaugeFactorSymbols_s₁`, `isBigO_bareFeynmanGaugeFactorSymbols_s₁'`: the
  degrees of the vertices of `S_D 𝒲` on the bounded momenta.
* `isBigO_oneLoopSymbol_cells`: the bound of the one-loop integrand by those of its vertices,
  for vertex symbols between the cells of `𝔤^c`.

The vertices are bounded with a weight `w` of the vertices of first order of `𝐇` and `Dᵀ D`:
`w = 1` on the bounded momenta, and `w = |p|` on the inner region near zero momenta, where these
vertices vanish.  The two channels of the vertex of second order are bounded in
`Core/BareFeynmanGaugeFactorChannelBounds.lean`, the integrand of the factor itself in
`Core/BareFeynmanGaugeIntegrand.lean` (`isBigO_oneLoopSymbol_bareFeynmanGaugeFactorSymbols`).

## Implementation notes

The vertex symbols carry the additive groups of the submodule `𝔤^c`, and their cells
`D → 𝔤^c` the induced ones; a freshly elaborated `(D → 𝔤^c) →ₗ[ℂ] (D' → 𝔤^c)` carries
`Pi.addCommMonoid` instead.  The two are defeq, but checking it under
`LinearMap.toContinuousLinearMap` makes the kernel unfold the vertex symbols.  Hence:

* the composites are stated in `VertexSymbols.CellMap`, whose instances are those of the vertex
  symbols, and distributed with `VertexSymbols.CellMap.comp_add`, `VertexSymbols.CellMap.comp_sub`
  rather than `LinearMap.comp_add`, `LinearMap.comp_sub`;
* before the bounds are composed, the vertex symbols and the shifted momenta `p' ± p` are
  generalized (`generalize`, or an existential witness), so that the kernel cannot unfold them;
* the general lemmas of `VertexSymbols.HasJetBounds` state the sums and the composites of the
  vertex symbols in the additive groups induced by the norms of their cells.  The composites of the
  symbols of the Feynman gauge are matched with them directly, but
  `VertexSymbols.HasJetBounds.add` applied to two such composites reaches the recursion limit of
  the elaborator, or the time limit of the kernel.  Hence the sums and differences go through
  `hasJetBounds_cells_add`, `hasJetBounds_cells_sub`, `hasJetBounds_cells_withSymbolZero`, stated
  for arbitrary symbols between the cells of `𝔤^c`, with their summands stated first (`have`) in
  the instances of the definitions;
* long composites are built one factor at a time (`have`), each kernel check then meeting a
  single β-redex of the λ-terms that instantiate `isBigO_cellMap_comp`;
* the products of the channels, unfolded from their definitions, carry the proofs of
  `RingHomCompTriple` of `∘ₗ` as auxiliary lemmas of the definitions, and the bounds built with
  `isBigO_cellMap_comp` carry them inline: the two are matched with `convert … using 4`, which
  closes the proof arguments by proof irrelevance, where a direct `exact` makes the kernel time
  out on the composites of eight factors.

## References

* Supplement `S-prop:bare-polarisation` (Step 2).
-/

@[expose] public section

open Asymptotics Filter Set CoreLean.MomentumSymbols
open scoped Real LinearMap.ModuleTopology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : Finset ℤ}
  {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}

/-! ### The symbols at `0` as monomials -/

section Atoms

variable {k : ℤ} (hk : k ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2)
include hk hq

/-- **`D₀ = O(d)`** at the momentum `p' + kp` (`isBigO_forwardDifferenceSymbol`). -/
theorem isBigO_bareCovariantDerivativeSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareCovariantDerivativeSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K (Pi.single k 1) := by
  rw [← momentumMonomial_single_eq hk hq, bareCovariantDerivativeSymbols_f₀]
  simpa only [Real.rpow_one] using isBigO_forwardDifferenceSymbol hG l q

/-- **`D₀ᵀ = O(d)`** at the momentum `p' + kp` (`isBigO_backwardDifferenceSymbol`). -/
theorem isBigO_bareAdjointCovariantDerivativeSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k 1) := by
  rw [← momentumMonomial_single_eq hk hq, bareAdjointCovariantDerivativeSymbols_f₀]
  simpa only [Real.rpow_one] using isBigO_backwardDifferenceSymbol hG l q

/-- **`𝐇₀ = O(d²)`** at the momentum `p' + kp` (`isBigO_hessianSymbol`). -/
theorem isBigO_bareLevelHessianSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareLevelHessianSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k 2) := by
  rw [← momentumMonomial_single_eq hk hq, bareLevelHessianSymbols_f₀]
  exact isBigO_hessianSymbol hG l q

/-- **The ghost propagator is `O(d⁻²)`** at the momentum `p' + kp`
(`isBigO_toContinuousLinearMap_inv_Del0_smul_one`). -/
theorem isBigO_bareGhostInverseSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareGhostInverseSymbols hG).f₀ (q x))) =O[l]
      momentumMonomial K (Pi.single k (-2)) := by
  rw [← momentumMonomial_single_eq hk hq, bareGhostInverseSymbols_f₀]
  exact isBigO_toContinuousLinearMap_inv_Del0_smul_one l q

/-- **The propagator of the internal lines is `O(d⁻²)`** at the momentum `p' + kp`
(`isBigO_toContinuousLinearMap_inv_Del0_smul_one`). -/
theorem isBigO_bareCosetFeynmanInverseSymbols_f₀ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareCosetFeynmanInverseSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K (Pi.single k (-2)) := by
  rw [← momentumMonomial_single_eq hk hq, bareCosetFeynmanInverseSymbols_f₀]
  exact isBigO_toContinuousLinearMap_inv_Del0_smul_one l q

end Atoms

/-- **`Π = 1 - Π_D` is bounded** (`isBigO_one_sub_gradientProjSymbol`). -/
theorem isBigO_bareOneSubCosetRangeProjSymbols_f₀
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareOneSubCosetRangeProjSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K 0 := by
  simp only [bareOneSubCosetRangeProjSymbols_f₀_eq_one_sub_gradientProjSymbol]
  exact (isBigO_one_sub_gradientProjSymbol hG l q).trans isBigO_one_momentumMonomial_zero

/-- **The internal line `Π s⁻¹ Π 𝐇₀` is bounded** at the momentum `p' + kp`: the propagator
`s⁻¹` and `𝐇₀` have the opposite degrees. -/
theorem isBigO_bareSchurInternalLineSymbols_f₀ {k : ℤ} (hk : k ∈ K)
    {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hq : ∀ x, q x = x.1 + k • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurInternalLineSymbols hG).f₀ (q x)))
      =O[l] momentumMonomial K 0 := by
  simp only [bareSchurInternalLineSymbols_f₀_eq_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) q
  have h := hP.toContinuousLinearMap_comp_momentumMonomial
    ((isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk hq).toContinuousLinearMap_comp_momentumMonomial
      (hP.toContinuousLinearMap_comp_momentumMonomial (isBigO_bareLevelHessianSymbols_f₀ hG hk hq)))
  convert h using 2
  ext j
  simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-! ### The calculus of the bounds on the maps between the cells -/

section Cells

variable {hG} {D D' D'' : Type*} [Fintype D] [Fintype D'] [Fintype D''] {α : Type*} {l' : Filter α}
  {u : α → ℝ}

/-- The bound of a sum of maps between the cells `D → 𝔤^c`, with the operations of the vertex
symbols (see the implementation note). -/
theorem isBigO_cellMap_add
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x + B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] u := by
  simpa only [map_add] using hA.add hB

/-- The bound of a difference of maps between the cells. -/
theorem isBigO_cellMap_sub
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x - B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] u := by
  simpa only [map_sub] using hA.sub hB

/-- The bound of the negative of a map between the cells. -/
theorem isBigO_cellMap_neg
    {A : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (-A x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG))) =O[l'] u := by
  simpa only [map_neg] using hA.neg_left

/-- A sum of two nonnegative functions bounds the sum of what they bound. -/
private theorem isBigO_add_add_of_nonneg {E : Type*} [SeminormedAddCommGroup E] {f g : α → E}
    {u v : α → ℝ} (hf : f =O[l'] u) (hg : g =O[l'] v) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (fun x ↦ f x + g x) =O[l'] fun x ↦ u x + v x :=
  (hf.add_add hg).trans <| isBigO_of_le l' fun x ↦ by
    rw [Real.norm_of_nonneg (hu x), Real.norm_of_nonneg (hv x)]

/-- **The bound of a sum of maps between the cells by the sum of their bounds**
(`Asymptotics.IsBigO.add_add`), for nonnegative bounds; `positivity` supplies the nonnegativity
of the weighted monomials. -/
theorem isBigO_cellMap_add_add {v : α → ℝ}
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] v)
    (hu : ∀ x, 0 ≤ u x := by intro x; positivity) (hv : ∀ x, 0 ≤ v x := by intro x; positivity) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x + B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] fun x ↦ u x + v x := by
  simpa only [map_add] using isBigO_add_add_of_nonneg hA hB hu hv

/-- The bound of a difference of maps between the cells by the sum of their bounds. -/
theorem isBigO_cellMap_sub_sub {v : α → ℝ}
    {A B : α → VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l'] u)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l'] v)
    (hu : ∀ x, 0 ≤ u x := by intro x; positivity) (hv : ∀ x, 0 ≤ v x := by intro x; positivity) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x - B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)))
      =O[l'] fun x ↦ u x + v x := by
  have h := isBigO_add_add_of_nonneg hA hB.neg_left hu hv
  simp only [← sub_eq_add_neg] at h
  simpa only [map_sub] using h

/-- **The degrees of a composite of maps between the cells add up**
(`Asymptotics.IsBigO.toContinuousLinearMap_comp_momentumMonomial`). -/
theorem isBigO_cellMap_comp {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {A : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap D' (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG)}
    {B : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)} {e e' : ℤ → ℝ}
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l] momentumMonomial K e)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l] momentumMonomial K e') :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x ∘ₗ B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG))) =O[l]
      momentumMonomial K (e + e') :=
  hA.toContinuousLinearMap_comp_momentumMonomial hB

section Weighted

variable {l : Filter (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
  {A : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    VertexSymbols.CellMap D' (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG)}
  {B : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    VertexSymbols.CellMap D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)} {e e' : ℤ → ℝ}
  {u v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}

/-- **The weighted degrees of a composite of maps between the cells add up**
(`Asymptotics.IsBigO.toContinuousLinearMap_comp_mul_momentumMonomial`): the weights `u`, `v` of
the vertices which vanish at zero momenta multiply. -/
theorem isBigO_cellMap_comp_mul
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l]
      fun x ↦ u x * momentumMonomial K e x)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l]
      fun x ↦ v x * momentumMonomial K e' x) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x ∘ₗ B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG))) =O[l]
      fun x ↦ u x * v x * momentumMonomial K (e + e') x :=
  hA.toContinuousLinearMap_comp_mul_momentumMonomial hB

/-- The weighted degrees of a composite of maps between the cells add up, only the left factor
being weighted. -/
theorem isBigO_cellMap_comp_mul_left
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l]
      fun x ↦ u x * momentumMonomial K e x)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l] momentumMonomial K e') :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x ∘ₗ B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG))) =O[l]
      fun x ↦ u x * momentumMonomial K (e + e') x :=
  (isBigO_cellMap_comp_mul hA (v := fun _ ↦ 1)
    (hB.congr_right fun x ↦ (one_mul _).symm)).congr_right fun x ↦ by rw [mul_one]

/-- The weighted degrees of a composite of maps between the cells add up, only the right factor
being weighted. -/
theorem isBigO_cellMap_comp_mul_right
    (hA : (fun x ↦ LinearMap.toContinuousLinearMap (A x)) =O[l] momentumMonomial K e)
    (hB : (fun x ↦ LinearMap.toContinuousLinearMap (B x)) =O[l]
      fun x ↦ v x * momentumMonomial K e' x) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      (A x ∘ₗ B x : VertexSymbols.CellMap D (G.lieCSubmodule hG) D'' (G.lieCSubmodule hG))) =O[l]
      fun x ↦ v x * momentumMonomial K (e + e') x :=
  (isBigO_cellMap_comp_mul (u := fun _ ↦ 1) (hA.congr_right fun x ↦ (one_mul _).symm)
    hB).congr_right fun x ↦ by rw [one_mul]

end Weighted

end Cells

/-! ### The calculus of the jet bounds of the vertex symbols between the cells -/

section CellsJetBounds

variable {hG} {D D' : Type*} [Fintype D] [Fintype D']
  {σ σ' : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
  {α : Type*} {n : ℕ} {l' : Filter α} {x' x : α → EuclideanSpace ℝ (Fin 4)} {u κ : α → ℝ}

/-- **`VertexSymbols.HasJetBounds.add` for vertex symbols between the cells of `𝔤^c`**, with the
sum in the instances of `VertexSymbols` rather than in those of the normed space `𝔤^c` (see the
implementation notes). -/
theorem hasJetBounds_cells_add (h : σ.HasJetBounds n l' x' x u κ)
    (h' : σ'.HasJetBounds n l' x' x u κ) : (σ + σ').HasJetBounds n l' x' x u κ :=
  h.add h'

/-- **`VertexSymbols.HasJetBounds.sub` for vertex symbols between the cells of `𝔤^c`**, as
`hasJetBounds_cells_add`. -/
theorem hasJetBounds_cells_sub (h : σ.HasJetBounds n l' x' x u κ)
    (h' : σ'.HasJetBounds n l' x' x u κ) : (σ - σ').HasJetBounds n l' x' x u κ :=
  h.sub h'

/-- **`VertexSymbols.HasJetBounds.withSymbolZero` for vertex symbols between the cells of
`𝔤^c`**, as `hasJetBounds_cells_add`. -/
theorem hasJetBounds_cells_withSymbolZero (h : σ.HasJetBounds n l' x' x u κ)
    {g₀ : EuclideanSpace ℝ (Fin 4) →
      (D → G.lieCSubmodule hG) →ₗ[ℂ] (D' → G.lieCSubmodule hG)}
    (hg : ∀ k ∈ Icc (-1 : ℤ) 1, IsBigOJet ℝ n l'
      (fun a p ↦ LinearMap.toContinuousLinearMap (g₀ (x' a + k • p))) x u κ) :
    (σ.withSymbolZero g₀).HasJetBounds n l' x' x u κ :=
  h.withSymbolZero hg

end CellsJetBounds

/-! ### The vertices on the bounded momenta -/

namespace VertexSymbols.IsContinuous

variable {hG} {D D' : Type*} [Fintype D] [Fintype D']
  {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D' (G.lieCSubmodule hG)}
  (hσ : σ.IsContinuous)
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  {k : ℤ} {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2)
include hσ hfst hsnd hq

/-- The vertices of first order of continuous vertex symbols between the cells of `𝔤^c` are
bounded on the bounded momenta: their degree is `0` (`VertexSymbols.IsContinuous.isBigO_s₁`). -/
theorem isBigO_s₁_momentumMonomial (ν : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₁ (q x) x.2 ν X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₁ ν X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

/-- The vertices of first order at the conjugate plane waves have degree `0`. -/
theorem isBigO_s₁'_momentumMonomial (μ : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₁' (q x) x.2 μ X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₁' μ X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

/-- The vertices of second order have degree `0`. -/
theorem isBigO_s₂_momentumMonomial (μ ν : Fin 4) (X : LieSpace hG) :
    (fun x ↦ LinearMap.toContinuousLinearMap (σ.s₂ (q x) x.2 μ ν X)) =O[l]
      momentumMonomial K 0 :=
  (hσ.isBigO_s₂ μ ν X (isBigO_add_zsmul_one hfst hsnd hq) hsnd).trans
    isBigO_one_momentumMonomial_zero

end VertexSymbols.IsContinuous

/-! ### The vertices of the Schur Hessian between the differences -/

/-- Compares two exponents of momentum monomials built from `Pi.single`, pointwise on `K`. -/
local macro "exponent_le" : tactic =>
  `(tactic| (intro j _
             simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
             split_ifs <;> norm_num))

section Schur

variable {hG} (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2))
  {k k' : ℤ} (hk : k ∈ K) (hk' : k' ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2) (μ ν : Fin 4) (X : LieSpace hG)
  {u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
include hl hk hk' hq

/-- **`𝐇_{S,1} D₀` has the degree of `D₀` times the bound of `𝐇₁`** (Supplement
`S-prop:bare-polarisation`, Step 2): `𝐇_{S,1} D₀ = 𝐇₁ D₀ - 𝐇₀ Π s⁻¹ Π 𝐇₁ D₀`
(`bareSchurHessianSymbols_s₁_comp`), where the internal line at `p' + p` is bounded by `𝐇₀`
against `s⁻¹`.  The vertex `𝐇₁` is bounded by a weight `u`: `1` on the bounded momenta, the size
`a + a'` of the momenta near zero momenta, where it vanishes. -/
theorem isBigO_bareSchurHessianSymbols_s₁_comp
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ (q x) x.2 ν X)) =O[l] u)
    (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurHessianSymbols hG).s₁ (q x) x.2 ν X ∘ₗ
      (bareCovariantDerivativeSymbols hG).f₀ (q x) :
        VertexSymbols.CellMap Unit (G.lieCSubmodule hG) (Fin 4 × Unit) (G.lieCSubmodule hG)))
      =O[l] fun x ↦ u x * momentumMonomial K (Pi.single k 1) x := by
  simp only [bareSchurHessianSymbols_s₁_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) fun x ↦ q x + x.2
  have hH' : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ (q x) x.2 ν X)) =O[l]
      fun x ↦ u x * momentumMonomial K 0 x :=
    hH.congr_right fun x ↦ by rw [momentumMonomial_zero, mul_one]
  have h₁ := isBigO_cellMap_comp_mul_left hH' (isBigO_bareCovariantDerivativeSymbols_f₀ hG hk hq)
  refine isBigO_cellMap_sub (h₁.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u))
    ((isBigO_cellMap_comp_mul_right (isBigO_bareLevelHessianSymbols_f₀ hG hk' hq')
      (isBigO_cellMap_comp_mul_right hP (isBigO_cellMap_comp_mul_right
        (isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk' hq')
        (isBigO_cellMap_comp_mul_right hP h₁)))).trans
      (isBigO_mul_momentumMonomial_of_le hl ?_ u)) <;>
  exponent_le

/-- The twin of `isBigO_bareSchurHessianSymbols_s₁_comp` at the conjugate plane waves, with the
internal line at `p' - p` (`bareSchurHessianSymbols_s₁'_comp`). -/
theorem isBigO_bareSchurHessianSymbols_s₁'_comp
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (q x) x.2 μ X)) =O[l] u)
    (hq' : ∀ x, q x - x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareSchurHessianSymbols hG).s₁' (q x) x.2 μ X ∘ₗ
      (bareCovariantDerivativeSymbols hG).f₀ (q x) :
        VertexSymbols.CellMap Unit (G.lieCSubmodule hG) (Fin 4 × Unit) (G.lieCSubmodule hG)))
      =O[l] fun x ↦ u x * momentumMonomial K (Pi.single k 1) x := by
  simp only [bareSchurHessianSymbols_s₁'_comp]
  have hP := isBigO_bareOneSubCosetRangeProjSymbols_f₀ hG (l := l) (K := K) fun x ↦ q x - x.2
  have hH' : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (q x) x.2 μ X)) =O[l]
      fun x ↦ u x * momentumMonomial K 0 x :=
    hH.congr_right fun x ↦ by rw [momentumMonomial_zero, mul_one]
  have h₁ := isBigO_cellMap_comp_mul_left hH' (isBigO_bareCovariantDerivativeSymbols_f₀ hG hk hq)
  refine isBigO_cellMap_sub (h₁.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u))
    ((isBigO_cellMap_comp_mul_right (isBigO_bareLevelHessianSymbols_f₀ hG hk' hq')
      (isBigO_cellMap_comp_mul_right hP (isBigO_cellMap_comp_mul_right
        (isBigO_bareCosetFeynmanInverseSymbols_f₀ hG hk' hq')
        (isBigO_cellMap_comp_mul_right hP h₁)))).trans
      (isBigO_mul_momentumMonomial_of_le hl ?_ u)) <;>
  exponent_le

/-- **`D₀ᵀ 𝐇_{S,1}'` has the degree of `D₀ᵀ` times the bound of `𝐇₁'`** (Supplement
`S-prop:bare-polarisation`, Step 2): the divergence at `p'` of the vertex from `p' + p` to `p'` is
`D₀ᵀ 𝐇₁' - D₀ᵀ 𝐇₁' Π s⁻¹ Π 𝐇₀` (`comp_bareSchurHessianSymbols_s₁'_add`), the internal line at
`p' + p` bounded by `𝐇₀` against `s⁻¹` (`isBigO_bareSchurInternalLineSymbols_f₀`). -/
theorem isBigO_comp_bareSchurHessianSymbols_s₁'_add
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (q x + x.2) x.2 μ X)) =O[l] u)
    (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x) ∘ₗ
        (bareSchurHessianSymbols hG).s₁' (q x + x.2) x.2 μ X :
          VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)))
      =O[l] fun x ↦ u x * momentumMonomial K (Pi.single k 1) x := by
  simp only [comp_bareSchurHessianSymbols_s₁'_add]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr] at hH ⊢
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  have hH₁ : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (r x) x.2 μ X)) =O[l]
      fun x ↦ u x * momentumMonomial K 0 x :=
    hH.congr_right fun x ↦ by rw [momentumMonomial_zero, mul_one]
  have hA := isBigO_cellMap_comp_mul_right hDt hH₁
  have hB := isBigO_cellMap_comp_mul_left hH₁ (isBigO_bareSchurInternalLineSymbols_f₀ hG hk' hr')
  have hC := isBigO_cellMap_comp_mul_right hDt hB
  refine isBigO_cellMap_sub (hA.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u))
    (hC.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u)) <;>
  exponent_le

/-- The twin of `isBigO_comp_bareSchurHessianSymbols_s₁'_add`: the divergence at `p'` of the
vertex from `p' - p` to `p'` (`comp_bareSchurHessianSymbols_s₁_sub`). -/
theorem isBigO_comp_bareSchurHessianSymbols_s₁_sub
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ (q x - x.2) x.2 ν X)) =O[l] u)
    (hq' : ∀ x, q x - x.2 = x.1 + k' • x.2) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareAdjointCovariantDerivativeSymbols hG).f₀ (q x) ∘ₗ
        (bareSchurHessianSymbols hG).s₁ (q x - x.2) x.2 ν X :
          VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) Unit (G.lieCSubmodule hG)))
      =O[l] fun x ↦ u x * momentumMonomial K (Pi.single k 1) x := by
  simp only [comp_bareSchurHessianSymbols_s₁_sub]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x - x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr] at hH ⊢
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      VertexSymbols.CellMap (Fin 4 × Unit) (G.lieCSubmodule hG) (Fin 4 × Unit)
        (G.lieCSubmodule hG), ∀ x, (bareLevelHessianSymbols hG).s₁ (r x) x.2 ν X = b x :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hb] at hH ⊢
  have hH₁ : (fun x ↦ LinearMap.toContinuousLinearMap (b x)) =O[l]
      fun x ↦ u x * momentumMonomial K 0 x :=
    hH.congr_right fun x ↦ by rw [momentumMonomial_zero, mul_one]
  have hA := isBigO_cellMap_comp_mul_right hDt hH₁
  have hC := isBigO_cellMap_comp_mul_right hDt
    (isBigO_cellMap_comp_mul_left hH₁ (isBigO_bareSchurInternalLineSymbols_f₀ hG hk' hr'))
  refine isBigO_cellMap_sub (hA.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u))
    (hC.trans (isBigO_mul_momentumMonomial_of_le hl ?_ u)) <;>
  exponent_le

end Schur

/-! ### The vertices of the factor family -/

section Factor

variable {hG} (hl : ∀ᶠ x in l, ∀ k ∈ K, 0 < momentumDist (x.1 + k • x.2))
  (hfst : (Prod.fst : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  (hsnd : (Prod.snd : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4)) =O[l] fun _ ↦ (1 : ℝ))
  {k k' : ℤ} (hk : k ∈ K) (hk' : k' ∈ K)
  {q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  (hq : ∀ x, q x = x.1 + k • x.2) (hq' : ∀ x, q x + x.2 = x.1 + k' • x.2) (μ ν : Fin 4)
  (X : LieSpace hG) {u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ}
include hl hk hk' hq hq'

/-- **The vertices of first order of `S_D 𝒲` have the degree `d(p' + p)⁻³ d(p')`, times the
bound of `𝐇₁`** (Supplement `S-prop:bare-polarisation`, Step 2, the term `S_D 𝒲₁` with
`𝒲₁ = D₀ᵀ 𝐇_{S,1} D₀`): the vertex from `p'` to `p' + p` is `s⁻² D₀ᵀ` at `p' + p` against
`𝐇_{S,1} D₀` at `p'` (`bareFeynmanGaugeFactorSymbols_s₁_eq`,
`isBigO_bareSchurHessianSymbols_s₁_comp`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁ (q x) x.2 ν X)) =O[l] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ (q x) x.2 ν X))
      =O[l] fun x ↦ u x * momentumMonomial K (Pi.single k' (-3) + Pi.single k 1) x := by
  simp only [bareFeynmanGaugeFactorSymbols_s₁_eq]
  have hX := isBigO_bareSchurHessianSymbols_s₁_comp hl hk hk' hq ν X hH hq'
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr]
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hk' hr'
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk' hr'
  generalize bareSchurHessianSymbols hG = HS at hX ⊢
  generalize bareCovariantDerivativeSymbols hG = D at hX ⊢
  exact (isBigO_cellMap_comp_mul_right hΓ (isBigO_cellMap_comp_mul_right hΓ
    (isBigO_cellMap_comp_mul_right hDt hX))).trans
    (isBigO_mul_momentumMonomial_of_le hl (by exponent_le) u)

/-- The twin of `isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul` at the conjugate plane waves: the
vertex from `p' + p` to `p'` has the degree `d(p')⁻³ d(p' + p)` times the bound of `𝐇₁'`
(`bareFeynmanGaugeFactorSymbols_s₁'_eq`, `isBigO_bareSchurHessianSymbols_s₁'_comp`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁'_mul
    (hH : (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareLevelHessianSymbols hG).s₁' (q x + x.2) x.2 μ X)) =O[l] u) :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₁' (q x + x.2) x.2 μ X)) =O[l]
      fun x ↦ u x * momentumMonomial K (Pi.single k (-3) + Pi.single k' 1) x := by
  simp only [bareFeynmanGaugeFactorSymbols_s₁'_eq, add_sub_cancel_right]
  obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4), ∀ x, q x + x.2 = r x := ⟨_, fun _ ↦ rfl⟩
  simp only [hr] at hH ⊢
  have hr' : ∀ x, r x = x.1 + k' • x.2 := fun x ↦ hr x ▸ hq' x
  have hX := isBigO_bareSchurHessianSymbols_s₁'_comp hl hk' hk hr' μ X hH
    fun x ↦ by rw [← hr, add_sub_cancel_right, hq]
  have hΓ := isBigO_bareGhostInverseSymbols_f₀ hG (l := l) hk hq
  have hDt := isBigO_bareAdjointCovariantDerivativeSymbols_f₀ hG (l := l) hk hq
  generalize bareSchurHessianSymbols hG = HS at hX ⊢
  generalize bareCovariantDerivativeSymbols hG = D at hX ⊢
  exact (isBigO_cellMap_comp_mul_right hΓ (isBigO_cellMap_comp_mul_right hΓ
    (isBigO_cellMap_comp_mul_right hDt hX))).trans
    (isBigO_mul_momentumMonomial_of_le hl (by exponent_le) u)

include hfst hsnd in
/-- **The vertices of first order of `S_D 𝒲` have the degree `d(p' + p)⁻³ d(p')`** on the bounded
momenta (`isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul`, with `𝐇₁ = O(1)` there). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁ :
    (fun x ↦ LinearMap.toContinuousLinearMap ((bareFeynmanGaugeFactorSymbols hG).s₁ (q x) x.2 ν X))
      =O[l] momentumMonomial K (Pi.single k' (-3) + Pi.single k 1) := by
  simpa only [one_mul] using isBigO_bareFeynmanGaugeFactorSymbols_s₁_mul hl hk hk' hq hq' ν X
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁ ν X (isBigO_add_zsmul_one hfst hsnd hq)
      hsnd)

include hfst hsnd in
/-- The twin of `isBigO_bareFeynmanGaugeFactorSymbols_s₁` at the conjugate plane waves: the vertex
from `p' + p` to `p'` has the degree `d(p')⁻³ d(p' + p)` on the bounded momenta
(`isBigO_bareFeynmanGaugeFactorSymbols_s₁'_mul`). -/
theorem isBigO_bareFeynmanGaugeFactorSymbols_s₁' :
    (fun x ↦ LinearMap.toContinuousLinearMap
      ((bareFeynmanGaugeFactorSymbols hG).s₁' (q x + x.2) x.2 μ X)) =O[l]
      momentumMonomial K (Pi.single k (-3) + Pi.single k' 1) := by
  simpa only [one_mul] using isBigO_bareFeynmanGaugeFactorSymbols_s₁'_mul hl hk hk' hq hq' μ X
    ((isContinuous_bareLevelHessianSymbols hG).isBigO_s₁' μ X
      (isBigO_add_zsmul_one hfst hsnd (q := fun x ↦ q x + x.2) hq') hsnd)

end Factor

/-! ### The one-loop integrand -/

variable {hG} in
/-- **`isBigO_oneLoopSymbol` for vertex symbols between the cells of `𝔤^c`**, with the bounds of
the vertices in the instances of `VertexSymbols` (those of the calculus of the bounds above)
rather than in those of the normed space `D → 𝔤^c` of `oneLoopSymbol`. -/
theorem isBigO_oneLoopSymbol_cells {D : Type*} [Fintype D]
    {σ : VertexSymbols (LieSpace hG) D (G.lieCSubmodule hG) D (G.lieCSubmodule hG)} {α : Type*}
    {l : Filter α} {s₀ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D → G.lieCSubmodule hG)}
    {x' x : α → EuclideanSpace ℝ (Fin 4)} {w₀ w₀' w₁ w₁' w₂ : α → ℝ}
    (h₀ : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y))) =O[l] w₀)
    (h₀' : (fun y ↦ LinearMap.toContinuousLinearMap (s₀ (x' y + x y))) =O[l] w₀')
    (h₁ : ∀ ν X, (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁ (x' y) (x y) ν X)) =O[l] w₁)
    (h₁' : ∀ μ X,
      (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₁' (x' y + x y) (x y) μ X)) =O[l] w₁')
    (h₂ : ∀ μ ν X,
      (fun y ↦ LinearMap.toContinuousLinearMap (σ.s₂ (x' y) (x y) μ ν X)) =O[l] w₂) :
    (fun y ↦ oneLoopSymbol s₀ σ.s₁ σ.s₁' σ.s₂ (x' y) (x y)) =O[l]
      fun y ↦ ‖w₀ y * w₂ y‖ + ‖w₀ y * w₁' y * w₀' y * w₁ y‖ :=
  isBigO_oneLoopSymbol h₀ h₀' h₁ h₁' h₂

end CoreLean.WilsonLoop
