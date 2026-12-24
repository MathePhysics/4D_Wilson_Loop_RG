module

public import CoreLean.RetainedRegularTerms
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import Mathlib.RingTheory.PicardGroup

@[expose] public section

/-!
# Holomorphy on upstream's sets of pairs — the API of `HolomorphicOnPairs`

The terms of an effective action of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, sec:terms,
the paragraph before `def:pair-families`, and `def:regular-terms`(i)) are holomorphic on the
closed sets `𝔘^c_j(X; α₀, α₁)` of pairs: each is the restriction of a holomorphic function on an
open subset of the complex manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs on the bonds of `X` which
contains the set.  Upstream states this as `RetainedSmallField.HolomorphicOnPairs`: on an open set
`O` of the ambient coordinates `M_N(ℂ)^𝖻 × M_N(ℂ)^𝖻` containing the set, the function agrees
near every point of the manifold in `O` with an analytic function of the coordinates.  This file
gives the notion its API.

## Main statements

* `CoreLean.RetainedSmallField.holomorphicOnPairs_of_forall_exists_differentiableOn`: **the local
  criterion**: a function which near every pair of `𝔇` agrees on the manifold with a function of
  the coordinates which is complex differentiable on a neighbourhood is holomorphic on `𝔇`.  The
  open set is the union of the interiors of these neighbourhoods, and differentiability is
  analyticity in finitely many complex variables
  (`DifferentiableOn.analyticAt_of_finiteDimensional`).  This is how the Core proves holomorphy
  (`lem:pair-terms`(ii): "holomorphic on a neighbourhood of `q₀` in the manifold of the pairs, and
  hence on the union of these neighbourhoods").
* `CoreLean.RetainedSmallField.HolomorphicOnPairs.holomorphicOnSet`: upstream's notion implies
  ours (`CoreLean.WilsonLoop.HolomorphicOnSet`, `Core/PairFamilies.lean`), whose API (holomorphy
  along holomorphic maps and families of pairs) then applies.
* Closure properties: constants, `HolomorphicOnPairs.comp₂_differentiable` (composition with an
  entire function of two variables, as `HolomorphicOnSet.comp₂_differentiable`), sums, products,
  differences, `exp`, finite sums and products, determinants (`HolomorphicOnPairs.det`), and
  `HolomorphicOnPairs.congr` (the values off the manifold do not enter).

## References

* Core, sec:terms, `def:pair-families`, `def:regular-terms`(i), `lem:pair-terms`(ii).
-/

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
  {f g : PairOn (N := N) S X → ℂ} {𝔇 : Set (PairOn (N := N) S X)}

/-! ### The local criterion -/

/-- **The local criterion for holomorphy on a set of pairs** (Core, sec:terms; the proof of
`lem:pair-terms`(ii)): if near every pair `q` of `𝔇` the function `f` agrees on the manifold of
the pairs with a function `F` of the ambient coordinates which is complex differentiable on a
neighbourhood `V` of the coordinates of `q`, then `f` is holomorphic on `𝔇`
(`HolomorphicOnPairs`).  The open set is the union of the interiors of the neighbourhoods `V`. -/
theorem holomorphicOnPairs_of_forall_exists_differentiableOn
    (h : ∀ q ∈ 𝔇, ∃ V ∈ 𝓝 (pairCoords S q), ∃ F : PairCoords (N := N) S X → ℂ,
      DifferentiableOn ℂ F V ∧
        ∀ q' ∈ PairManifold S G X, pairCoords S q' ∈ V → f q' = F (pairCoords S q')) :
    HolomorphicOnPairs S G f 𝔇 := by
  choose! V hV F hF hfF using h
  refine ⟨⋃ q ∈ 𝔇, interior (V q), isOpen_biUnion fun _ _ ↦ isOpen_interior,
    fun q hq ↦ mem_biUnion hq (mem_interior_iff_mem_nhds.2 (hV q hq)), fun p _ hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp
  refine ⟨F q, ((hF q hq).mono interior_subset).analyticAt_of_finiteDimensional
    (isOpen_interior.mem_nhds hpq), ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hpq] with y hy q' hq' hq'y
  subst hq'y
  exact hfF q hq q' hq' (interior_subset hy)

/-- **Holomorphy on a set of pairs in the sense of upstream is holomorphy in the sense of
`Core/PairFamilies.lean`** (`CoreLean.WilsonLoop.HolomorphicOnSet`, with the embedding
`pairCoords` and the manifold `PairManifold`): an analytic function is complex differentiable on
the neighbourhood where it is analytic. -/
theorem HolomorphicOnPairs.holomorphicOnSet (hf : HolomorphicOnPairs S G f 𝔇) :
    WilsonLoop.HolomorphicOnSet (pairCoords S) (PairManifold S G X) 𝔇 f := by
  obtain ⟨O, hO, hmem, hF⟩ := hf
  refine ⟨O, hO, image_subset_iff.2 hmem, f, fun _ _ ↦ rfl, fun q hq hqO ↦ ?_⟩
  obtain ⟨F, hFa, hev⟩ := hF q hq hqO
  refine ⟨_, hFa.eventually_analyticAt.and hev, F,
    fun y hy ↦ hy.1.differentiableAt.differentiableWithinAt, fun p hp hpV _ ↦ hpV.2 p hp rfl⟩

/-! ### Closure properties -/

variable (G S 𝔇) in
/-- Constants are holomorphic on every set of pairs. -/
theorem holomorphicOnPairs_const (c : ℂ) : HolomorphicOnPairs S G (fun _ ↦ c) 𝔇 :=
  ⟨univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun _ _ _ ↦
    ⟨fun _ ↦ c, analyticAt_const, Eventually.of_forall fun _ _ _ _ ↦ rfl⟩⟩

/-- **Holomorphy reads the values on the manifold only**: a function which agrees on the manifold
of the pairs with a holomorphic one is holomorphic. -/
theorem HolomorphicOnPairs.congr (hf : HolomorphicOnPairs S G f 𝔇)
    (h : ∀ q ∈ PairManifold S G X, f q = g q) : HolomorphicOnPairs S G g 𝔇 := by
  obtain ⟨O, hO, hmem, hF⟩ := hf
  refine ⟨O, hO, hmem, fun q hq hqO ↦ ?_⟩
  obtain ⟨F, hFa, hev⟩ := hF q hq hqO
  exact ⟨F, hFa, hev.mono fun y hy q' hq' hq'y ↦ (h q' hq').symm.trans (hy q' hq' hq'y)⟩

/-- **The composition with an entire function of two variables** of two functions holomorphic on
a set of pairs is holomorphic on it; an entire function of finitely many complex variables is
analytic (`DifferentiableOn.analyticAt_of_finiteDimensional`). -/
theorem HolomorphicOnPairs.comp₂_differentiable (hf : HolomorphicOnPairs S G f 𝔇)
    (hg : HolomorphicOnPairs S G g 𝔇) {h : ℂ × ℂ → ℂ} (hh : Differentiable ℂ h) :
    HolomorphicOnPairs S G (fun q ↦ h (f q, g q)) 𝔇 := by
  obtain ⟨O, hO, hmem, hF⟩ := hf
  obtain ⟨O', hO', hmem', hG⟩ := hg
  refine ⟨O ∩ O', hO.inter hO', fun q hq ↦ ⟨hmem q hq, hmem' q hq⟩, fun q hq hqO ↦ ?_⟩
  obtain ⟨F, hFa, hev⟩ := hF q hq hqO.1
  obtain ⟨F', hFa', hev'⟩ := hG q hq hqO.2
  refine ⟨fun y ↦ h (F y, F' y),
    (hh.differentiableOn.analyticAt_of_finiteDimensional univ_mem).comp (hFa.prod hFa'), ?_⟩
  filter_upwards [hev, hev'] with y hy hy' q' hq' hq'y
  rw [hy q' hq' hq'y, hy' q' hq' hq'y]

/-- The composition with an entire function of a function holomorphic on a set of pairs is
holomorphic on it. -/
theorem HolomorphicOnPairs.comp_differentiable (hf : HolomorphicOnPairs S G f 𝔇) {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) : HolomorphicOnPairs S G (fun q ↦ h (f q)) 𝔇 :=
  hf.comp₂_differentiable (holomorphicOnPairs_const G S 𝔇 0) (h := fun z ↦ h z.1)
    (hh.comp differentiable_fst)

theorem HolomorphicOnPairs.add (hf : HolomorphicOnPairs S G f 𝔇)
    (hg : HolomorphicOnPairs S G g 𝔇) : HolomorphicOnPairs S G (f + g) 𝔇 :=
  hf.comp₂_differentiable hg (h := fun z ↦ z.1 + z.2) (differentiable_fst.add differentiable_snd)

theorem HolomorphicOnPairs.mul (hf : HolomorphicOnPairs S G f 𝔇)
    (hg : HolomorphicOnPairs S G g 𝔇) : HolomorphicOnPairs S G (f * g) 𝔇 :=
  hf.comp₂_differentiable hg (h := fun z ↦ z.1 * z.2) (differentiable_fst.mul differentiable_snd)

theorem HolomorphicOnPairs.neg (hf : HolomorphicOnPairs S G f 𝔇) :
    HolomorphicOnPairs S G (-f) 𝔇 :=
  hf.comp_differentiable (h := fun z ↦ -z) differentiable_neg

theorem HolomorphicOnPairs.sub (hf : HolomorphicOnPairs S G f 𝔇)
    (hg : HolomorphicOnPairs S G g 𝔇) : HolomorphicOnPairs S G (f - g) 𝔇 :=
  hf.comp₂_differentiable hg (h := fun z ↦ z.1 - z.2) (differentiable_fst.sub differentiable_snd)

theorem HolomorphicOnPairs.const_mul (hf : HolomorphicOnPairs S G f 𝔇) (c : ℂ) :
    HolomorphicOnPairs S G (fun q ↦ c * f q) 𝔇 :=
  hf.comp_differentiable (h := fun z ↦ c * z) (differentiable_const c |>.mul differentiable_id)

/-- `exp f` is holomorphic on the sets of pairs on which `f` is. -/
theorem HolomorphicOnPairs.cexp (hf : HolomorphicOnPairs S G f 𝔇) :
    HolomorphicOnPairs S G (fun q ↦ Complex.exp (f q)) 𝔇 :=
  hf.comp_differentiable Complex.differentiable_exp

/-- Finite sums of functions holomorphic on a set of pairs are holomorphic on it. -/
theorem HolomorphicOnPairs.sum {ι : Type*} (s : Finset ι) {f : ι → PairOn (N := N) S X → ℂ}
    (hf : ∀ i ∈ s, HolomorphicOnPairs S G (f i) 𝔇) :
    HolomorphicOnPairs S G (fun q ↦ ∑ i ∈ s, f i q) 𝔇 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphicOnPairs_const G S 𝔇 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite products of functions holomorphic on a set of pairs are holomorphic on it. -/
theorem HolomorphicOnPairs.prod {ι : Type*} (s : Finset ι)
    {f : ι → PairOn (N := N) S X → ℂ} (hf : ∀ i ∈ s, HolomorphicOnPairs S G (f i) 𝔇) :
    HolomorphicOnPairs S G (fun q ↦ ∏ i ∈ s, f i q) 𝔇 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphicOnPairs_const G S 𝔇 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **The determinant of a matrix of functions holomorphic on a set of pairs** is holomorphic on
it (the Leibniz formula: a polynomial in the entries). -/
theorem HolomorphicOnPairs.det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → PairOn (N := N) S X → ℂ} (hM : ∀ i j, HolomorphicOnPairs S G (M i j) 𝔇) :
    HolomorphicOnPairs S G (fun q ↦ (Matrix.of fun i j ↦ M i j q).det) 𝔇 := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact HolomorphicOnPairs.sum _ fun σ _ ↦
    (HolomorphicOnPairs.prod _ fun i _ ↦ hM (σ i) i).const_mul _

end RetainedSmallField

end CoreLean
