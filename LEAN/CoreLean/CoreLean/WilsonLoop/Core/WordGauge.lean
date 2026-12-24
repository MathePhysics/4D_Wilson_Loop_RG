module

public import CoreLean.WilsonLoop.Core.FamilyInsertions
public import CoreLean.WilsonLoop.Core.InsertionCovariance
public import CoreLean.WilsonLoop.Core.LoopWordConj

@[expose] public section

/-!
# The word of a family is invariant under the conjugations at the sites

[WL] `sec:localisation-expansion`, "The expansion of a word": "by the covariance of its factors
the word of `𝔅` is gauge invariant".  A gauge transformation `v` multiplies the transport along a
bond `b` by `π(v(b₋))` on the left and by `π(v(b₊))⁻¹` on the right, and the factor at an interval
`I` of an insertion from `x_I` to `x'_I` by `π(v(x_I))` and `π(v(x'_I))⁻¹` ([WL]
`eq:covariance-law`).  This file proves that [WL]'s word of a family (`IsArcFamily.word`) does not
change under these conjugations, for any units `w_c(x)` of the algebras of the loops at the sites
(in [WL] `π_c(v(x))`) and class functions `τ_c` (in [WL] the normalised traces,
`isClassFunction_ntrL`): `IsArcFamily.word_units_conj`.

The proof reads the word on the places of the splitting of the loops at the intervals.  On a closed
loop the pieces of the splitting are paths between consecutive sites
(`ArcSplitting.exists_isPathFromTo`), so the transport along an arc `J` from `y` to `z` is
conjugated to `w(y) u(J) w(z)⁻¹` (`IsPathFromTo.prod_map_units_mul_mul_inv`), and each interval
begins where the arc before it ends and ends where the arc after it begins
(`CyclicArc.startSite_eq_of_isPathFromTo`, `CyclicArc.endSite_eq_of_isPathFromTo`).  Read on the
places of the word, the conjugation of an insertion is the conjugation of its factors by the units
at the endpoints of their places (`IsArcFamily.intervalInsertion_insertionConj`), and the
invariance of the word of a family under conjugations with matching endpoints
(`familyLoopsWord_units_conj`) concludes.

## Main statements

* `CoreLean.WilsonLoop.ArcSplitting.exists_isPathFromTo`: the arcs and the intervals of a
  splitting of a closed path are paths between consecutive sites, the last arc ending where the
  first begins.
* `CoreLean.WilsonLoop.IsArcFamily.intervalInsertion_insertionConj`: reading an insertion on the
  places of the word commutes with the conjugations.
* `CoreLean.WilsonLoop.IsArcFamily.word_units_conj`: **the word of a family is invariant under the
  conjugations at the sites** ([WL] `sec:localisation-expansion`).
* `CoreLean.WilsonLoop.isClassFunction_ntrL`: the normalised trace is a class function.

## Implementation notes

* The loops are any closed paths `γ_c` of bonds, the algebras of the loops any normed algebras,
  the units at the sites any units, and the sets of intervals any arc families; [WL]'s case is
  `𝒜_c = End(V_{π_c})`, `w_c(x) = π_c(v(x))` and `τ_c` the normalised trace.  The gauge
  transformations of the pairs and the covariant insertions are in
  `Core/CovariantInsertion.lean`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(a)–(c),
  `def:dressed-loop`(iii) (`eq:covariance-law`); Section `sec:localisation-expansion`, "The
  expansion of a word".
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- **The normalised trace is a class function**: `ntr(g A g⁻¹) = ntr(A)`. -/
theorem isClassFunction_ntrL {N : ℕ} :
    IsClassFunction (ntrL : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ) :=
  .of_apply_mul_comm fun a b ↦ by rw [ntrL_apply, ntrL_apply, ntr_mul_comm]

/-! ### The sites between the pieces of a splitting of a closed path -/

/-- **The pieces of a splitting of a closed path are paths between consecutive sites**: there are
sites `y_j`, `z_j` with the arc `J_j` a path from `y_j` to `z_j` and the interval `I_{j+1}` a path
from `z_j` to `y_{j+1}`, and the last arc ends where the first begins, `z_k = y_0`. -/
theorem ArcSplitting.exists_isPathFromTo {k : ℕ} {x : Site n} {γ : List (Bond n)}
    (hγ : IsPathFromTo x γ x) (S : ArcSplitting γ k) :
    ∃ y z : Fin (k + 1) → Site n, (∀ j, IsPathFromTo (y j) (S.arc j) (z j)) ∧
      (∀ j : Fin k, IsPathFromTo (z j.castSucc) (S.interval j) (y j.succ)) ∧
        y 0 = z (Fin.last k) := by
  obtain ⟨x', hx'⟩ := hγ.exists_rotate S.start
  rw [← S.flatten_toList, isPathFromTo_flatten] at hx'
  obtain ⟨v, h0, h1, hv⟩ := hx'
  have hl := S.length_toList
  refine ⟨fun j ↦ v ⟨2 * j.1, by omega⟩, fun j ↦ v ⟨2 * j.1 + 1, by omega⟩, fun j ↦ ?_,
    fun j ↦ ?_, ?_⟩
  · have := hv ⟨2 * j.1, by omega⟩
    simp only [Fin.getElem_fin, S.getElem_toList_two_mul] at this
    exact this
  · simpa [Fin.castSucc_mk, Fin.succ_mk, Nat.mul_add] using hv ⟨2 * j.1 + 1, by omega⟩
  · refine (congrArg v (Fin.ext rfl)).trans (h0.trans (h1.symm.trans (congrArg v (Fin.ext ?_))))
    simp [hl]

namespace CyclicArc

variable {γ : List (Bond n)} {a : CyclicArc γ.length} {x y z : Site n}

/-- **A nonempty arc of a closed path begins at the beginning of any path along it.** -/
theorem startSite_eq_of_isPathFromTo (hγ : IsPathFromTo x γ x) (ha : 0 < a.len)
    (h : IsPathFromTo y (elems γ a) z) : a.startSite γ = y :=
  (isPathFromTo_elems hγ).left_unique h <| by
    rw [← List.length_pos_iff, length_elems]
    exact ha

/-- **A nonempty arc of a closed path ends at the end of any path along it.** -/
theorem endSite_eq_of_isPathFromTo (hγ : IsPathFromTo x γ x) (ha : 0 < a.len)
    (h : IsPathFromTo y (elems γ a) z) : a.endSite γ = z := by
  have h' := isPathFromTo_elems (a := a) hγ
  rw [startSite_eq_of_isPathFromTo hγ ha h] at h'
  exact h'.right_unique h

end CyclicArc

/-! ### The invariance of the word of a family -/

section Word

open CyclicArc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}

/-- **Reading an insertion on the places of [WL]'s word commutes with the conjugations**: the
conjugate of `Y_W` by the units at the endpoints of its intervals (`insertionConj`), read on the
places of the word, is the conjugate of `Y_W` read there by the units at the endpoints of the
arcs at the places. -/
theorem IsArcFamily.intervalInsertion_insertionConj (h : IsArcFamily ints 𝔅) {W : Q}
    (hW : W ∈ 𝔅) (w : ∀ c, Site n → (𝒜 c)ˣ) (Y : ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    h.intervalInsertion 𝕜 𝒜 hW (insertionConj 𝕜 γ w (ints W) Y) =
      unitsConjL 𝕜
        (fun p : intervalPlaces ints 𝔅 W ↦ w p.1.1 ((arcAt _ p.1).2.startSite (γ p.1.1)))
        (fun p ↦ w p.1.1 ((arcAt _ p.1).2.endSite (γ p.1.1))) (h.intervalInsertion 𝕜 𝒜 hW Y) :=
  reindexOver_unitsConjL (fun I : Σ c, CyclicArc (γ c).length ↦ w I.1 (I.2.startSite (γ I.1)))
    (fun I ↦ w I.1 (I.2.endSite (γ I.1))) (h.arcAtEquiv hW).symm (h.arcAt_arcAtEquiv_symm hW) Y

/-- **The word of a family is invariant under the conjugations at the sites** ([WL]
`sec:localisation-expansion`: "by the covariance of its factors the word of `𝔅` is gauge
invariant"; `eq:covariance-law`): on closed loops, for class functions `τ_c` and units `w_c(x)`
at the sites, [WL]'s word of a family at the transports `w(b₋) u(b) w(b₊)⁻¹` and at the
insertions conjugated at the endpoints of their intervals (`insertionConj`) is the word at the
transports `u` and the insertions `Y`. -/
theorem IsArcFamily.word_units_conj {x : κ → Site n} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    (h : IsArcFamily ints 𝔅) {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜} (hτ : ∀ c, IsClassFunction (τ c))
    (w : ∀ c, Site n → (𝒜 c)ˣ) (u : ∀ c, Bond n → 𝒜 c)
    (Y : ∀ W : 𝔅, ⨂[𝕜] I : ints W, 𝒜 I.1.1) :
    h.word τ (fun c b ↦ w c b.site * u c b * ↑(w c b.plus)⁻¹)
        (fun W ↦ insertionConj 𝕜 γ w (ints W) (Y W)) =
      h.word τ u Y := by
  choose y z hy hz hyz using fun c ↦ (h.isDisjointArcs.arcSplitting c).exists_isPathFromTo (hγ c)
  have hT : h.isDisjointArcs.arcTransport (fun c b ↦ w c b.site * u c b * ↑(w c b.plus)⁻¹) =
      fun c j ↦ w c (y c j) * h.isDisjointArcs.arcTransport u c j * ↑(w c (z c j))⁻¹ :=
    funext₂ fun c j ↦ (hy c j).prod_map_units_mul_mul_inv (w c) (u c)
  have hI (W : 𝔅) : h.intervalInsertion 𝕜 𝒜 W.2 (insertionConj 𝕜 γ w (ints W) (Y W)) =
      unitsConjL 𝕜 (fun p : intervalPlaces ints 𝔅 W ↦ w p.1.1 (z p.1.1 p.1.2.castSucc))
        (fun p ↦ w p.1.1 (y p.1.1 p.1.2.succ)) (h.intervalInsertion 𝕜 𝒜 W.2 (Y W)) := by
    have hpos (p : intervalPlaces ints 𝔅 W) := h.isDisjointArcs.len_pos _
      (h.isDisjointArcs.arcAt_mem p.1)
    have hp (p : intervalPlaces ints 𝔅 W) := hz p.1.1 p.1.2
    simp only [IsDisjointArcs.arcSplitting_interval] at hp
    rw [h.intervalInsertion_insertionConj]
    congr 2 <;> funext p <;> congr 1
    · exact startSite_eq_of_isPathFromTo (hγ _) (hpos p) (hp p)
    · exact endSite_eq_of_isPathFromTo (hγ _) (hpos p) (hp p)
  rw [word_apply, word_apply, hT]
  simp only [hI]
  exact familyLoopsWord_units_conj hτ _ (fun c j ↦ w c (y c j)) (fun c j ↦ w c (z c j))
    (fun c ↦ congrArg (w c) (hyz c)) _ _ _

end Word

end CoreLean.WilsonLoop
