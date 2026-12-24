module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.DependsOn

@[expose] public section

/-!
# The alternating sum over the corners of a box — Core `lem:parameter-expansion`

For a function `f : (ι → R) → G` with values in an additive group, a finite set `σ` of variables
and a base point `s`, the corners of the box of `σ` at `s` are the points `p_τ`, `τ ⊆ σ`, which
are `1` in the variables of `τ`, `0` in those of `σ \ τ`, and `s` elsewhere. Their alternating sum
`Σ_{τ ⊆ σ} (-1)^{#(σ \ τ)} f(p_τ)` is the mixed difference of `f` in the variables of `σ`, the
iterate over `Δ ∈ σ` of `g ↦ g(s(Δ) = 1) - g(s(Δ) = 0)`. It is the value of the coefficient `f_σ`
of the Core's expansion in parameters (`ParamExp.coeff_eq_boxDiff`), and this file gives its
algebra.

## Main definitions

* `ParamExp.boxDiff σ f s`: the alternating sum of `f` over the corners of the box of `σ` at `s`.

## Main statements

* `ParamExp.boxDiff_insert`: the difference over `insert a σ` is the difference over `σ` of
  `p ↦ f(p(a) = 1) - f(p(a) = 0)`.
* `ParamExp.boxDiff_congr`, `ParamExp.boxDiff_eq_zero_of_update`: it reads `f` at the corners only,
  and vanishes if `f` there does not see some `s(Δ)`, `Δ ∈ σ`.
* `ParamExp.boxDiff_map_equiv`: relabelling the variables along an equivalence.
* `ParamExp.boxDiff_add`, `…_sum`, `…_smul`, `ParamExp.map_boxDiff`: it is additive in `f`, and
  commutes with additive maps.
* `ParamExp.boxDiff_biUnion_multilinear`: **the difference of a multilinear map of factors in
  separate variables** is the map of the differences: over pairwise disjoint `σ k`, of
  `p ↦ J ((f k) p)_k` for a multilinear `J`, each `f k` blind to the variables of the other sets.

## Implementation notes

The signs are integers acting on `G`, as in Mathlib's `fwdDiff_iter_eq_sum_shift`; the variables
take values in any type `R` with `0` and `1` (the Core's parameters are complex).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`.
-/

open Function

namespace CoreLean

namespace ParamExp

variable {ι R G : Type*} [DecidableEq ι] [Zero R] [One R] [AddCommGroup G]

/-- The alternating sum of `f` over the corners of the box of `σ` at `s`:
`Σ_{τ ⊆ σ} (-1)^{#(σ \ τ)} f(p_τ)`, where `p_τ` is `1` in the variables of `τ`, `0` in those of
`σ \ τ`, and `s` elsewhere. It is the Core's coefficient `f_σ` (`coeff_eq_boxDiff`). -/
def boxDiff (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) : G :=
  ∑ τ ∈ σ.powerset, (-1 : ℤ) ^ (σ \ τ).card • f (τ.piecewise 1 (σ.piecewise 0 s))

/-- The signs of the alternating sum read in any ring acting on `G`. -/
theorem boxDiff_eq_sum_smul (K : Type*) [Ring K] [Module K G] (σ : Finset ι) (f : (ι → R) → G)
    (s : ι → R) :
    boxDiff σ f s =
      ∑ τ ∈ σ.powerset, (-1 : K) ^ (σ \ τ).card • f (τ.piecewise 1 (σ.piecewise 0 s)) :=
  Finset.sum_congr rfl fun τ _ => by rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- Over no variable, the alternating sum is the value at the base point. -/
@[simp]
theorem boxDiff_empty (f : (ι → R) → G) (s : ι → R) : boxDiff ∅ f s = f s := by
  simp [boxDiff]

/-- The alternating sum over `insert a σ` is that over `σ` of the difference in the variable
`a`. -/
theorem boxDiff_insert {σ : Finset ι} {a : ι} (ha : a ∉ σ) (f : (ι → R) → G) (s : ι → R) :
    boxDiff (insert a σ) f s = boxDiff σ (fun p => f (update p a 1) - f (update p a 0)) s := by
  simp only [boxDiff, Finset.sum_powerset_insert ha, smul_sub, Finset.sum_sub_distrib]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun τ hτ => ?_
  · have haτ : a ∉ τ := fun h => ha (Finset.mem_powerset.1 hτ h)
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, Finset.piecewise_insert,
      Finset.piecewise_insert, ← Finset.update_piecewise_of_notMem (hi := haτ), update_idem,
      Pi.one_apply]
  · have haτ : a ∉ τ := fun h => ha (Finset.mem_powerset.1 hτ h)
    rw [Finset.insert_sdiff_of_notMem _ haτ, Finset.card_insert_of_notMem
      (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ, mul_neg_one, neg_smul,
      Finset.piecewise_insert, ← Finset.update_piecewise_of_notMem (hi := haτ), Pi.zero_apply]

/-- Over one variable, the alternating sum is the difference in that variable. -/
theorem boxDiff_singleton (a : ι) (f : (ι → R) → G) (s : ι → R) :
    boxDiff {a} f s = f (update s a 1) - f (update s a 0) := by
  rw [← insert_empty_eq a, boxDiff_insert (Finset.notMem_empty a), boxDiff_empty]

/-- The alternating sum reads `f` at the corners of the box only. -/
theorem boxDiff_congr {σ : Finset ι} {f g : (ι → R) → G} {s : ι → R}
    (h : ∀ τ ⊆ σ, f (τ.piecewise 1 (σ.piecewise 0 s)) = g (τ.piecewise 1 (σ.piecewise 0 s))) :
    boxDiff σ f s = boxDiff σ g s :=
  Finset.sum_congr rfl fun τ hτ => by rw [h τ (Finset.mem_powerset.1 hτ)]

/-! ### Additivity in the function -/

@[simp]
theorem boxDiff_zero (σ : Finset ι) (s : ι → R) : boxDiff σ (0 : (ι → R) → G) s = 0 := by
  simp [boxDiff]

theorem boxDiff_add (σ : Finset ι) (f g : (ι → R) → G) (s : ι → R) :
    boxDiff σ (f + g) s = boxDiff σ f s + boxDiff σ g s := by
  simp [boxDiff, smul_add, Finset.sum_add_distrib]

theorem boxDiff_neg (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) :
    boxDiff σ (-f) s = -boxDiff σ f s := by
  simp [boxDiff]

theorem boxDiff_sub (σ : Finset ι) (f g : (ι → R) → G) (s : ι → R) :
    boxDiff σ (f - g) s = boxDiff σ f s - boxDiff σ g s := by
  simp [boxDiff, smul_sub, Finset.sum_sub_distrib]

theorem boxDiff_sum {α : Type*} (σ : Finset ι) (t : Finset α) (f : α → (ι → R) → G)
    (s : ι → R) : boxDiff σ (∑ a ∈ t, f a) s = ∑ a ∈ t, boxDiff σ (f a) s := by
  simp only [boxDiff, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

theorem boxDiff_smul {M : Type*} [Monoid M] [DistribMulAction M G] (σ : Finset ι) (c : M)
    (f : (ι → R) → G) (s : ι → R) : boxDiff σ (c • f) s = c • boxDiff σ f s := by
  rw [boxDiff, boxDiff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, smul_comm]

/-- Additive maps commute with the alternating sum. -/
theorem map_boxDiff {H F : Type*} [AddCommGroup H] [FunLike F G H] [AddMonoidHomClass F G H]
    (L : F) (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) :
    L (boxDiff σ f s) = boxDiff σ (fun p => L (f p)) s := by
  simp only [boxDiff, map_sum, map_zsmul]

/-! ### Vanishing and relabelling -/

/-- The alternating sum vanishes if, at the corners of the box, `f` takes the same values at
`s(Δ) = 1` and at `s(Δ) = 0` for some `Δ ∈ σ`. -/
theorem boxDiff_eq_zero_of_update {σ : Finset ι} {Δ : ι} (hΔ : Δ ∈ σ) {f : (ι → R) → G}
    {s : ι → R}
    (h : ∀ τ ⊆ σ, f (update (τ.piecewise 1 (σ.piecewise 0 s)) Δ 1) =
      f (update (τ.piecewise 1 (σ.piecewise 0 s)) Δ 0)) :
    boxDiff σ f s = 0 := by
  rw [← Finset.insert_erase hΔ, boxDiff_insert (Finset.notMem_erase Δ σ), ← boxDiff_zero _ s]
  refine boxDiff_congr fun τ hτ => ?_
  have hτσ : τ ⊆ σ := hτ.trans (Finset.erase_subset Δ σ)
  -- a corner of the box of `σ.erase Δ`, with `Δ` updated, is a corner of the box of `σ`
  have hu : ∀ c : R, update (τ.piecewise (1 : ι → R) ((σ.erase Δ).piecewise 0 s)) Δ c =
      update (τ.piecewise (1 : ι → R) (σ.piecewise 0 s)) Δ c := fun c => funext fun i => by
    by_cases hiΔ : i = Δ
    · subst hiΔ
      simp
    · simp only [update_of_ne hiΔ, Finset.piecewise, Finset.mem_erase, hiΔ, ne_eq,
        not_false_eq_true, true_and]
  rw [hu, hu, h τ hτσ, sub_self, Pi.zero_apply]

/-- Relabelling the variables along `e : ι ≃ κ`: the alternating sum over `σ.map e` of `f` at `s`
is the alternating sum over `σ` of `f` read through `e` at `s ∘ e`. -/
theorem boxDiff_map_equiv {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (σ : Finset ι)
    (f : (κ → R) → G) (s : κ → R) :
    boxDiff (σ.map e.toEmbedding) f s = boxDiff σ (fun p => f (p ∘ e.symm)) (s ∘ e) := by
  refine (Finset.sum_nbij' (fun τ => τ.map e.toEmbedding) (fun τ => τ.map e.symm.toEmbedding)
    (fun τ hτ => by simpa using hτ) (fun τ hτ => ?_) (fun τ _ => by simp [Finset.map_map])
    (fun τ _ => by simp [Finset.map_map]) fun τ _ => ?_).symm
  · rw [Finset.mem_powerset] at hτ ⊢
    intro i hi
    rw [Finset.mem_map_equiv] at hi
    exact (Finset.mem_map' e.toEmbedding).1 (hτ hi)
  · rw [← Finset.map_sdiff, Finset.card_map]
    congr 1
    dsimp only
    congr 1
    funext k
    simp only [comp_apply, Finset.piecewise, Finset.mem_map_equiv, Pi.one_apply, Pi.zero_apply,
      Equiv.apply_symm_apply]

/-! ### Multilinear maps of factors in separate variables -/

section Multilinear

open Finset

variable {K : Type*} [Fintype K]
  {𝕜 : Type*} [CommRing 𝕜] {M : K → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module 𝕜 (M k)]
  {H : Type*} [AddCommGroup H] [Module 𝕜 H] {σ : K → Finset ι}

/-- For pairwise disjoint sets `σ k` and `r k ⊆ σ k`, `(⋃_l r l) ∩ σ k = r k`. -/
private theorem biUnion_inter_eq (hσ : Pairwise (Disjoint on σ)) {r : K → Finset ι}
    (hr : ∀ k, r k ⊆ σ k) (k : K) : univ.biUnion r ∩ σ k = r k := by
  ext i
  rw [Finset.mem_inter, mem_biUnion]
  refine ⟨fun ⟨⟨l, _, hl⟩, hk⟩ ↦ ?_, fun h ↦ ⟨⟨k, mem_univ k, h⟩, hr k h⟩⟩
  obtain rfl : l = k := by
    by_contra hlk
    exact disjoint_left.1 (hσ hlk) (hr l hl) hk
  exact hl

/-- **The alternating sum of a multilinear map of factors in separate parameters** is the map of
the alternating sums of the factors: for pairwise disjoint `σ k` and factors `f k` blind to the
parameters of `⋃_l σ l` outside `σ k`,
`boxDiff (⋃_k σ k) (J ∘ (f k)_k) s = J((boxDiff (σ k) (f k) s)_k)`. -/
theorem boxDiff_biUnion_multilinear (J : (Π k, M k) →ₘₗ[𝕜] H)
    (hσ : Pairwise (Disjoint on σ)) {f : ∀ k, (ι → R) → M k}
    (hf : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ) (s : ι → R) :
    boxDiff (univ.biUnion σ) (fun p ↦ J fun k ↦ f k p) s =
      J fun k ↦ boxDiff (σ k) (f k) s := by
  classical
  set S := univ.biUnion σ
  simp_rw [boxDiff_eq_sum_smul 𝕜, J.map_sum_finset, J.map_smul_univ]
  symm
  refine sum_nbij' (fun r ↦ univ.biUnion r) (fun τ k ↦ τ ∩ σ k) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    exact Finset.mem_powerset.2 (biUnion_subset_biUnion_of_subset_left _ (subset_univ _) |>.trans
      (biUnion_mono fun k _ ↦ hr k))
  · intro τ _
    simp
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    exact funext (biUnion_inter_eq hσ hr)
  · intro τ hτ
    rw [Finset.mem_powerset] at hτ
    rw [← inter_biUnion, inter_eq_left.2 hτ]
  · intro r hr
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hr
    -- the sign of the corner is the product of the signs of its parts
    have hsd : S \ univ.biUnion r = univ.biUnion fun k ↦ σ k \ r k := by
      ext i
      simp only [S, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
      refine ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, hk, h k⟩, fun ⟨k, hk, hr'⟩ ↦ ⟨⟨k, hk⟩, fun l hl ↦ ?_⟩⟩
      rcases eq_or_ne l k with rfl | hlk
      · exact hr' hl
      · exact disjoint_left.1 (hσ hlk) (hr l hl) hk
    have hcard : (S \ univ.biUnion r).card = ∑ k, (σ k \ r k).card := by
      rw [hsd, card_biUnion fun k _ l _ hkl ↦
        (hσ hkl).mono sdiff_subset sdiff_subset]
    rw [hcard, ← Finset.prod_pow_eq_pow_sum]
    simp only [RingHom.id_apply]
    congr 1
    refine congrArg J (funext fun k ↦ hf k fun i hi ↦ ?_)
    -- the corners agree on the parameters of `σ k` and outside `⋃_l σ l`
    simp only [Set.mem_compl_iff, mem_coe, mem_sdiff, not_and, not_not] at hi
    by_cases hik : i ∈ σ k
    · have : i ∈ univ.biUnion r ↔ i ∈ r k := by
        rw [← biUnion_inter_eq hσ hr k, Finset.mem_inter, and_iff_left hik]
      by_cases hir : i ∈ r k
      · simp [piecewise_eq_of_mem _ _ _ (this.2 hir), hir]
      · simp [piecewise_eq_of_notMem _ _ _ (mt this.1 hir), hir, hik, S,
          mem_biUnion.2 ⟨k, mem_univ k, hik⟩]
    · have hiS : i ∉ S := fun h ↦ hik (hi h)
      have hir : i ∉ univ.biUnion r := fun h ↦ hiS
        (biUnion_mono (fun k _ ↦ hr k) h)
      simp [piecewise_eq_of_notMem _ _ _ hir, piecewise_eq_of_notMem _ _ _ hiS,
        piecewise_eq_of_notMem _ _ _ hik, piecewise_eq_of_notMem _ _ _ (fun h ↦ hik (hr k h))]

end Multilinear

end ParamExp

end CoreLean
