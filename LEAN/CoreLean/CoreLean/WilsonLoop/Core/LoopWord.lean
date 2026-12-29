module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Interleave
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.PartitionSplitting
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.MultilinearExt

/-!
# The words of the loops and their bound by the projective norms of the insertions

The words of [WL] Section `sec:dressed-loops`(c).  On each loop `c` the insertions sit at `n c`
places, in the order of the loop from its base point, and the arcs between them carry
transports: `n c + 1` of them, the first from the base point to the first insertion and the last
from the last insertion back to the base point.  The *word of the loop* at operators
`A_1, …, A_{n c}` at the places is the functional `τ_c` (in [WL] the normalised trace on the
space of the representation of the loop) of the ordered product `T_0 A_1 T_1 A_2 ⋯ A_{n c} T_{n c}`
along the loop (`ContinuousMultilinearMap.mkPiAlgebraFinInterleave`), and the *word of the loops*
is the product of the words of the loops.  It is a continuous multilinear map of the operators at
the places `p : Σ c, Fin (n c)` of all the loops (`CoreLean.WilsonLoop.loopsWord`), of norm at most
`Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖` (`CoreLean.WilsonLoop.norm_loopsWord_le`).

A family of groups puts an insertion `Y_a ∈ ⨂_{p ∈ b a} 𝒜_p` on each of the disjoint sets `b a` of
places which together cover all the places (an indexed partition), and its word is the word of
the loops contracted with the insertions (`CoreLean.WilsonLoop.familyLoopsWord`): on elementary
tensors `Y_a = ⨂ₜ_{p ∈ b a} A_p` it is the word at the operators `A_p`
(`CoreLean.WilsonLoop.familyLoopsWord_tprod`), and it is the only continuous multilinear map with
these values (`CoreLean.WilsonLoop.eq_familyLoopsWord_of_tprod`): it is defined from them by
multilinearity, as in [WL].  The word of a family is bounded by the product of the norms of the
functionals and the transports and of the projective norms of the insertions
(`CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le`); for functionals and transports of norm at
most one this is [WL] `lem:word-norm`
(`CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le_of_norm_le_one`).  The word
`w(𝔅, 𝔜, 𝔐)` of `eq:pre-grouping`, in which the tensors `Ĥ(M)` of the marked polymers are
contracted with the other insertions, is such a word.

## Main definitions

* `CoreLean.WilsonLoop.loopWord`: the word `τ(T_0 A_1 T_1 ⋯ A_n T_n)` of one loop, a continuous
  multilinear map of `A_1, …, A_n`.
* `CoreLean.WilsonLoop.loopsWord`: the product of the words of the loops.
* `CoreLean.WilsonLoop.familyLoopsWord`: the word of the loops contracted with insertions on the
  parts of an indexed partition of the places.

## Main statements

* `CoreLean.WilsonLoop.norm_loopWord_le`, `CoreLean.WilsonLoop.norm_loopsWord_le`: the norm of the
  word is at most the product of the norms of the functionals and of the transports;
  `CoreLean.WilsonLoop.norm_loopsWord_le_of_le`,
  `CoreLean.WilsonLoop.norm_familyLoopsWord_le_of_le`: the same with bounds `K_{c,j}` on the
  transports.
* `CoreLean.WilsonLoop.familyLoopsWord_tprod`, `CoreLean.WilsonLoop.eq_familyLoopsWord_of_tprod`,
  `CoreLean.WilsonLoop.eq_toMultilinearMap_familyLoopsWord_of_tprod`:
  on elementary tensors the word of a family is the word at their factors, and this determines it.
* `CoreLean.WilsonLoop.familyLoopsWord_empty`: the word of the empty family is the product of the
  leading words `τ_c(T_{c,0})`.
* `CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le`:
  `|w(𝔅)| ≤ Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖ · Π_{W ∈ 𝔅} ‖Y_W‖`;
  `CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le_of_le`: the same with bounds `K_{c,j}` and
  `C_W` on the transports and the insertions;
  `CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le_of_norm_le_one`: [WL] `lem:word-norm`,
  `|w(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖` for transports and functionals of norm at most one.

## Implementation notes

* The algebras `𝒜 c` of the loops are any normed `𝕜`-algebras and the functionals `τ c` any
  continuous linear functionals; in [WL] `𝒜 c = End(V_{π_c})` with the operator norm and `τ c` is
  the normalised trace, of norm one.  `lem:word-norm` assumes `‖τ c‖ ≤ 1` and `‖T c j‖ ≤ 1` (the
  transports are unitary in [WL]); the general bound serves [WL]'s uses with non-unitary
  transports (the remark after `lem:word-norm`).
* The names carry `loops`: `CoreLean.WilsonLoop` is the namespace of the whole project, where words
  of other objects (paths, groups) may come.
* The places of the insertions are numbered along each loop from its base point; the transports
  are those of the arcs between consecutive places, so a loop without insertions has the one
  transport `T_0`, the transport around the whole loop, and its word is the leading word
  `τ(T_0)` (`CoreLean.WilsonLoop.loopWord_apply_zero`).  The product is taken from left to right
  in the direction of the loop.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(b), (c),
  `eq:projective-norm`, `lem:word-norm` and the remark after it; Section `sec:groups-of-step`,
  `eq:pre-grouping`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section LoopWord

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra 𝕜 𝒜] {n : ℕ}

/-- **The word of a loop** ([WL] `sec:dressed-loops`(c)): for a functional `τ` (the normalised
trace) and the transports `T_0, …, T_n` of the arcs between the places of the insertions, the
continuous multilinear map `(A_1, …, A_n) ↦ τ(T_0 A_1 T_1 ⋯ A_n T_n)` of the operators at the
places. -/
noncomputable def loopWord (τ : 𝒜 →L[𝕜] 𝕜) (T : Fin (n + 1) → 𝒜) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n ↦ 𝒜) 𝕜 :=
  τ.compContinuousMultilinearMap (ContinuousMultilinearMap.mkPiAlgebraFinInterleave 𝕜 T)

/-- The word of a loop is `τ(T_0 Π_j (A_j T_{j+1}))`, the product in the order of the loop. -/
theorem loopWord_apply (τ : 𝒜 →L[𝕜] 𝕜) (T : Fin (n + 1) → 𝒜) (A : Fin n → 𝒜) :
    loopWord τ T A = τ (T 0 * (List.ofFn fun j ↦ A j * T j.succ).prod) := by
  rw [loopWord, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.mkPiAlgebraFinInterleave_apply]

/-- **The leading word**: the word of a loop without insertions is `τ(T_0)`, the functional of the
transport around the loop. -/
@[simp]
theorem loopWord_apply_zero (τ : 𝒜 →L[𝕜] 𝕜) (T : Fin 1 → 𝒜) (A : Fin 0 → 𝒜) :
    loopWord τ T A = τ (T 0) := by
  simp [loopWord_apply]

/-- **The norm of the word of a loop** is at most `‖τ‖ Π_j ‖T_j‖`. -/
theorem norm_loopWord_le (τ : 𝒜 →L[𝕜] 𝕜) (T : Fin (n + 1) → 𝒜) :
    ‖loopWord τ T‖ ≤ ‖τ‖ * ∏ j, ‖T j‖ :=
  (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans <|
    mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_mkPiAlgebraFinInterleave_le T)
      (norm_nonneg τ)

end LoopWord

section LoopsWord

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)]

/-- **The word of the loops** ([WL] `sec:dressed-loops`(c)): the product over the loops `c` of
their words `τ_c(T_{c,0} A_{c,1} T_{c,1} ⋯ A_{c,n c} T_{c,n c})`, a continuous multilinear map of
the operators `A_p ∈ 𝒜_c` at the places `p = ⟨c, j⟩` of all the loops. -/
noncomputable def loopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c) :
    ContinuousMultilinearMap 𝕜 (fun p : Σ c, Fin (n c) ↦ 𝒜 p.1) 𝕜 :=
  (ContinuousMultilinearMap.mkPiAlgebra 𝕜 κ 𝕜).compContinuousMultilinearMap fun c ↦
    loopWord (τ c) (T c)

/-- The word of the loops is the product of the words of the loops. -/
theorem loopsWord_apply (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    (A : ∀ p : Σ c, Fin (n c), 𝒜 p.1) :
    loopsWord τ T A = ∏ c, loopWord (τ c) (T c) fun j ↦ A ⟨c, j⟩ :=
  rfl

/-- **The norm of the word of the loops** is at most `Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖`. -/
theorem norm_loopsWord_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c) :
    ‖loopsWord τ T‖ ≤ ∏ c, (‖τ c‖ * ∏ j, ‖T c j‖) :=
  (ContinuousMultilinearMap.norm_compContinuousMultilinearMap_le _ _).trans <| by
    rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ norm_loopWord_le _ _

/-- **The word of the loops at bounded transports**: if `‖T_{c,j}‖ ≤ K_{c,j}`, then
`‖w_T‖ ≤ Π_c ‖τ_c‖ Π_j K_{c,j}` in operator norm. -/
theorem norm_loopsWord_le_of_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) {T : ∀ c, Fin (n c + 1) → 𝒜 c}
    {K : ∀ c, Fin (n c + 1) → ℝ} (hT : ∀ c j, ‖T c j‖ ≤ K c j) :
    ‖loopsWord τ T‖ ≤ ∏ c, (‖τ c‖ * ∏ j, K c j) :=
  (norm_loopsWord_le τ T).trans <| prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦
    mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hT c j)
      (norm_nonneg _)

/-- **The word of the loops has norm at most one** if the functionals and the transports have norm
at most one (in [WL], the normalised traces and unitary transports). -/
theorem norm_loopsWord_le_one {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜} {T : ∀ c, Fin (n c + 1) → 𝒜 c}
    (hτ : ∀ c, ‖τ c‖ ≤ 1) (hT : ∀ c j, ‖T c j‖ ≤ 1) : ‖loopsWord τ T‖ ≤ 1 :=
  (norm_loopsWord_le τ T).trans <| prod_le_one₀ (fun _ _ ↦ by positivity) fun c _ ↦
    (mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ norm_nonneg _) (hτ c)).trans
      (prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hT c j)

variable [DecidableEq κ] {α : Type*}

/-- **The word of a family** ([WL] `sec:dressed-loops`(c), `eq:pre-grouping`): the word of the
loops contracted with insertions `Y_a ∈ ⨂_{p ∈ b a} 𝒜_p` on the sets `b a`, `a ∈ 𝔐`, of places,
for the projective tensor products (`eq:projective-norm`).  If the sets `b a` are an indexed
partition of the places, then on elementary tensors it is the word at their factors
(`familyLoopsWord_tprod`); otherwise it is `0` (`familyLoopsWord_of_not`). -/
noncomputable def familyLoopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    ContinuousMultilinearMap 𝕜 (fun a : 𝔐 ↦ ⨂[𝕜] p : b a, 𝒜 p.1.1) 𝕜 :=
  (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct (loopsWord τ T)).glueAlong b 𝔐

/-- **The word of a family of elementary tensors** ([WL] `sec:dressed-loops`(c)): for an indexed
partition of the places into the sets `b a`, `a ∈ 𝔐`, and insertions `Y_a = ⨂ₜ_{p ∈ b a} A_p`, the
word of the family is the word of the loops at the operators `A_p`. -/
theorem familyLoopsWord_tprod (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (n c))))
    (A : ∀ p : Σ c, Fin (n c), 𝒜 p.1) :
    familyLoopsWord τ T b 𝔐 (fun a ↦ ⨂ₜ[𝕜] p : b a, A p) = loopsWord τ T A :=
  ((ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct
    (loopsWord τ T)).apply_eq_glueAlong P A).symm

/-- **The word of a family is defined by multilinearity** ([WL] `sec:dressed-loops`(c)): for an
indexed partition of the places into the sets `b a`, `a ∈ 𝔐`, a multilinear map of the insertions
which is the word of the loops at the factors of elementary tensors is the word of the family. -/
theorem eq_toMultilinearMap_familyLoopsWord_of_tprod (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (T : ∀ c, Fin (n c + 1) → 𝒜 c) {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (n c))))
    {w : (Π a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1) →ₘₗ[𝕜] 𝕜}
    (h : ∀ A : ∀ p : Σ c, Fin (n c), 𝒜 p.1, (w fun a ↦ ⨂ₜ[𝕜] p : b a, A p) = loopsWord τ T A) :
    w = (familyLoopsWord τ T b 𝔐).toMultilinearMap :=
  multilinearMap_ext fun m ↦ by
    obtain ⟨A, rfl⟩ : ∃ A : ∀ p : Σ c, Fin (n c), 𝒜 p.1, m = fun (a : 𝔐) (p : b a) ↦ A p := by
      refine ⟨fun p ↦ m (P.index p) ⟨p, P.mem_index p⟩, funext fun a ↦ funext fun q ↦ ?_⟩
      obtain ⟨q, hq⟩ := q
      obtain rfl : P.index q = a := P.mem_iff_index_eq.1 hq
      rfl
    exact (h A).trans (familyLoopsWord_tprod τ T P A).symm

/-- **The word of a family is defined by multilinearity** ([WL] `sec:dressed-loops`(c)): for an
indexed partition of the places into the sets `b a`, `a ∈ 𝔐`, a continuous multilinear map of
the insertions which is the word of the loops at the factors of elementary tensors is the word of
the family. -/
theorem eq_familyLoopsWord_of_tprod (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (n c))))
    {w : ContinuousMultilinearMap 𝕜 (fun a : 𝔐 ↦ ⨂[𝕜] p : b a, 𝒜 p.1.1) 𝕜}
    (h : ∀ A : ∀ p : Σ c, Fin (n c), 𝒜 p.1, (w fun a ↦ ⨂ₜ[𝕜] p : b a, A p) = loopsWord τ T A) :
    w = familyLoopsWord τ T b 𝔐 :=
  ContinuousMultilinearMap.toMultilinearMap_injective <|
    eq_toMultilinearMap_familyLoopsWord_of_tprod τ T P h

/-- **The word of the empty family** ([WL] `sec:dressed-loops`(c)): without insertions there are
no places, and the word is the product `Π_c τ_c(T_{c,0})` of the leading words. -/
theorem familyLoopsWord_empty (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin 1 → 𝒜 c)
    (b : α → Finset (Σ _ : κ, Fin 0)) (Y : ∀ a : (∅ : Finset α), ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    familyLoopsWord (n := fun _ ↦ 0) τ T b ∅ Y = ∏ c, τ c (T c 0) := by
  let P : IndexedPartition fun a : (∅ : Finset α) ↦ (b a : Set (Σ _ : κ, Fin 0)) :=
    { eq_of_mem := fun {_ i} _ _ ↦ (notMem_empty _ i.2).elim
      some := fun i ↦ (notMem_empty _ i.2).elim
      some_mem := fun i ↦ (notMem_empty _ i.2).elim
      index := fun p ↦ p.2.elim0
      mem_index := fun p ↦ p.2.elim0 }
  rw [Subsingleton.elim Y fun a ↦ ⨂ₜ[𝕜] p : b a, (p.1.2.elim0 : 𝒜 p.1.1),
    familyLoopsWord_tprod τ T P fun p ↦ p.2.elim0, loopsWord_apply]
  simp

/-- The word of a family whose sets of places are not an indexed partition of the places is `0`
(the junk value). -/
theorem familyLoopsWord_of_not (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    (h : ¬Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (n c))))) :
    familyLoopsWord τ T b 𝔐 = 0 :=
  ContinuousMultilinearMap.PartitionSplitting.glueAlong_of_not _ h

/-- The word of a family has norm at most that of the word of the loops. -/
theorem norm_familyLoopsWord_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    ‖familyLoopsWord τ T b 𝔐‖ ≤ ‖loopsWord τ T‖ :=
  ContinuousMultilinearMap.PartitionSplitting.norm_ofPiTensorProduct_glueAlong_le _ b 𝔐

/-- **The word of a family is bounded by the norms of the functionals, the transports and the
insertions** (the remark after [WL] `lem:word-norm`):
`|w(𝔅)| ≤ Π_c ‖τ_c‖ Π_j ‖T_{c,j}‖ · Π_{W ∈ 𝔅} ‖Y_W‖` for the projective norms of the insertions
(`eq:projective-norm`), whatever the norms of the transports. -/
theorem norm_familyLoopsWord_apply_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (T : ∀ c, Fin (n c + 1) → 𝒜 c)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} (Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    ‖familyLoopsWord τ T b 𝔐 Y‖ ≤ (∏ c, (‖τ c‖ * ∏ j, ‖T c j‖)) * ∏ a, ‖Y a‖ :=
  (ContinuousMultilinearMap.PartitionSplitting.norm_ofPiTensorProduct_glueAlong_apply_le
    (loopsWord τ T) Y).trans <|
    mul_le_mul_of_nonneg_right (norm_loopsWord_le τ T) (prod_nonneg fun a _ ↦ norm_nonneg (Y a))

/-- **The word of a family at bounded transports**: if `‖T_{c,j}‖ ≤ K_{c,j}`, then
`‖w_T‖ ≤ Π_c ‖τ_c‖ Π_j K_{c,j}` in operator norm, uniformly in the family. -/
theorem norm_familyLoopsWord_le_of_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) {T : ∀ c, Fin (n c + 1) → 𝒜 c}
    {K : ∀ c, Fin (n c + 1) → ℝ} (hT : ∀ c j, ‖T c j‖ ≤ K c j) (b : α → Finset (Σ c, Fin (n c)))
    (𝔐 : Finset α) : ‖familyLoopsWord τ T b 𝔐‖ ≤ ∏ c, (‖τ c‖ * ∏ j, K c j) :=
  (norm_familyLoopsWord_le τ T b 𝔐).trans (norm_loopsWord_le_of_le τ hT)

/-- **The word of a family at bounded transports and insertions**: if `‖T_{c,j}‖ ≤ K_{c,j}` and
`‖Y_a‖ ≤ C_a`, then `|w_T(Y)| ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a` (the remark after [WL]
`lem:word-norm`, with bounds in place of the norms). -/
theorem norm_familyLoopsWord_apply_le_of_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    {T : ∀ c, Fin (n c + 1) → 𝒜 c} {K : ∀ c, Fin (n c + 1) → ℝ} (hT : ∀ c j, ‖T c j‖ ≤ K c j)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} {Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1}
    {C : 𝔐 → ℝ} (hY : ∀ a, ‖Y a‖ ≤ C a) :
    ‖familyLoopsWord τ T b 𝔐 Y‖ ≤ (∏ c, (‖τ c‖ * ∏ j, K c j)) * ∏ a, C a :=
  ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (norm_familyLoopsWord_le_of_le τ hT b 𝔐) hY

/-- **[WL] `lem:word-norm`**: if the functionals and the transports have norm at most one, the
word of a family is bounded by the product of the projective norms (`eq:projective-norm`) of its
insertions, `|w(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`. -/
theorem norm_familyLoopsWord_apply_le_of_norm_le_one {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜}
    {T : ∀ c, Fin (n c + 1) → 𝒜 c} (hτ : ∀ c, ‖τ c‖ ≤ 1) (hT : ∀ c j, ‖T c j‖ ≤ 1)
    {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} (Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    ‖familyLoopsWord τ T b 𝔐 Y‖ ≤ ∏ a, ‖Y a‖ :=
  (ContinuousMultilinearMap.PartitionSplitting.norm_ofPiTensorProduct_glueAlong_apply_le
    (loopsWord τ T) Y).trans <| mul_le_of_le_one_left (prod_nonneg fun a _ ↦ norm_nonneg (Y a))
    (norm_loopsWord_le_one hτ hT)

end LoopsWord

end CoreLean.WilsonLoop
