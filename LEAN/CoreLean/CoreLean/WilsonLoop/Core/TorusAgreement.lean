module

public import CoreLean.WilsonLoop.Core.StepSymmetric

@[expose] public section

/-!
# The terms of a density on two tori

Core (`BALABAN_CORE.tex`), `thm:step-density`(iii), `thm:inductive`(ii), and `lem:polarisation-covering`: the regular terms and the `𝐑`-terms do not depend on the torus if the coefficients of the
steps do not. A term of a domain which fits into half of the smaller torus is compared with the term of its image in a larger torus with the same spacings.

* `CubeSystem.onTorus`: the same system of scales on a larger torus.
* `LocalShift`: a translation of a small set of sites of one torus into another one; `LocalShift.Corr`: the pairs which correspond.
* `RTermFamily.Agrees`, `RegularFamily.Agrees`: two families agree on the small domains, the domains of the `𝐑`-terms included.
* `StepFrame.FamiliesAgree`: the families of two densities agree on the small domains, and the coefficients are the same numbers.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal PairConcrete RetainedSmallField SequenceOperators
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **The same system on a larger torus**, of the side `2L^m` with `m ≥ m_𝕋`: the spacings, the block sizes, and the separations do not change. -/
def CubeSystem.onTorus (C : CubeSystem) (m : ℕ) (h : C.mT ≤ m) : CubeSystem :=
  { C with
    mT := m
    one_le_mT := C.one_le_mT.trans h
    fits := fun j hj => (C.fits j hj).trans (Nat.add_le_add_right h C.k) }

/-- **A small shift of a set of sites** of the torus with `n` sites per side into the torus with `n'` sites (Core, `def:grid-maps`(i)): the lifts of the sites lie in a box of a side below half of
both tori, and they are translated by a vector whose components are multiples of `d`. -/
structure LocalShift (n n' d : ℕ) (X : Set (Site n)) where
  lift : Site n → Fin 4 → ℤ
  v : Fin 4 → ℤ
  corner : Fin 4 → ℤ
  side : ℕ
  lift_spec : ∀ x ∈ X, ∀ μ, ((lift x μ : ℤ) : ZMod n) = x μ
  lift_box : ∀ x ∈ X, ∀ μ, corner μ ≤ lift x μ ∧ lift x μ < corner μ + side
  side_lt : 2 * side < n ∧ 2 * side < n'
  dvd : ∀ μ, (d : ℤ) ∣ v μ

namespace LocalShift

variable {n n' d : ℕ} {X : Set (Site n)} (τ : LocalShift n n' d X)

/-- The map of the sites. -/
def map (x : Site n) : Site n' := fun μ => ((τ.lift x μ + τ.v μ : ℤ) : ZMod n')

/-- **The pairs `q` on `Y` and `q'` on `Y'` correspond**: they have the same values at the bonds which the shift relates. -/
def Corr [NeZero n] [NeZero n'] {Y : Finset (Site n)} {Y' : Finset (Site n')} (q : PairOn N Y) (q' : PairOn N Y') : Prop :=
  ∀ μ x (h : (μ, x) ∈ bondsIn Y) (h' : (μ, τ.map x) ∈ bondsIn Y'), q'.U ⟨(μ, τ.map x), h'⟩ = q.U ⟨(μ, x), h⟩ ∧ q'.J ⟨(μ, τ.map x), h'⟩ = q.J ⟨(μ, x), h⟩

end LocalShift

section Families

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- **Two families of `𝐑`-terms agree on the small domains**: for a shift of the set of a term which carries its polymer to a polymer, the domains correspond, and the values are the same. -/
structure RTermFamily.Agrees {π : CubeGrid n} {π' : CubeGrid n'} (R : RTermFamily N π) (R' : RTermFamily N π') (d : ℕ) : Prop where
  width : R'.width = R.width
  agree : ∀ X ∈ domains π.num, ∀ X' ∈ domains π'.num, ∀ τ : LocalShift n n' d (R.sites X), (π.unionSites X).image τ.map = π'.unionSites X' →
    ∀ (q : PairOn N (R.sites X)) (q' : PairOn N (R'.sites X')), τ.Corr q q' → (q ∈ R.domain X ↔ q' ∈ R'.domain X') ∧ (q ∈ R.domain X → R' X' q' = R X q)

/-- **Two families of regular terms agree on the small domains** at the pairs of two families of sets. -/
def RegularFamily.Agrees {π c : CubeGrid n} {π' c' : CubeGrid n'} (E : RegularFamily N π c) (E' : RegularFamily N π' c') (𝒮 : PairSets N π) (𝒮' : PairSets N π') (d : ℕ) : Prop :=
  ∀ X ∈ domains π.num, ∀ X' ∈ domains π'.num, ∀ τ : LocalShift n n' d (π.unionSites X), (π.unionSites X).image τ.map = π'.unionSites X' →
    ∀ q ∈ 𝒮 X, ∀ q' ∈ 𝒮' X', τ.Corr q q' → ∀ z z', c.centre z ∈ π.unionSites X → c'.centre z' = τ.map (c.centre z) → E' X' q' z' = E X q z

end Families

/-- **The families of two densities of the order `n` agree on the small domains**, and the coefficients of the steps are the same numbers. The terms of the second family are compared at the pairs
of the open classes. -/
structure StepFrame.FamiliesAgree {m m' : ℕ} {h : C.mT ≤ m} {h' : C.mT ≤ m'} (Φ : StepFrame (C.onTorus m h) G) (Φ' : StepFrame (C.onTorus m' h') G) (n : ℕ)
    (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m h).pi j hj)) (Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N ((C.onTorus m' h').pi j hj)) (D : DensityCouplings N (C.onTorus m h))
    (D' : DensityCouplings N (C.onTorus m' h')) : Prop where
  β : ∀ j, 1 ≤ j → j ≤ n → D'.β j = D.β j
  βc : ∀ j, 1 ≤ j → j ≤ n → D'.βc j = D.βc j
  rTerm : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Rf j hj).Agrees (Rf' j hj) (C.r j hj).side
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (D.E j hj).Agrees (D'.E j hj) (Φ.Sp.regularPairs Φ.c j hj) (Φ'.Sp.regularPairs Φ'.c j hj) (C.r j hj).side
  regularC : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (D.Ec j hj).Agrees (D'.Ec j hj) (overPairs (torusOver (C := C.onTorus m h) Φ.D₀ hj (Φ.openOver Rf j))) (overPairs (torusOver (C := C.onTorus m' h') Φ'.D₀ hj (Φ'.openOver Rf' j))) (C.r j hj).side

end CoreLean.WilsonLoop

end
