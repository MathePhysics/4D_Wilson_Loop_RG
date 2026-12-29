module

public import CoreLean.WilsonLoop.Core.LoopWord
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.Group.List.Telescope
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.ClassFunction
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.UnitsConj

/-!
# The words of the loops are invariant under conjugations with matching endpoints

A gauge transformation `v` acts on the factors of a word ([WL] `sec:dressed-loops`(c)) by
conjugations: the transport along an arc from `x` to `y` becomes `π(v(x)) T π(v(y))⁻¹`, and the
operator of an insertion on an interval from `x` to `x'` becomes `π(v(x)) A π(v(x'))⁻¹` ([WL]
`eq:covariance-law`).  Along a loop the end of each factor is the beginning of the next one, and
the last factor ends where the first begins, so the units telescope
(`List.prod_ofFn_units_mul_mul_inv`) and the ordered product around the loop is conjugated by
one unit, which a conjugation-invariant functional (the normalised trace) does not see.  This is
the invariance of the word which [WL] `sec:localisation-expansion` uses ("by the covariance of its
factors the word of `𝔅` is gauge invariant"), stated here for the words of `Core/LoopWord.lean`
and any units with matching endpoints.

On the loop `c` with `n c` places, the transport `T_{c,j}` (`j ≤ n c`) runs from the unit
`s_{c,j}` to the unit `e_{c,j}`; the operator at the place `j` sits between the transports `j` and
`j + 1`, so it is conjugated by `e_{c,j}` on the left and by `s_{c,j+1}⁻¹` on the right; and the
loop is closed, `s_{c,0} = e_{c,n c}`.

## Main statements

* `CoreLean.WilsonLoop.loopWord_units_conj`: the word of a loop at
  `s_j T_j e_j⁻¹` and `e_j A_{j+1} s_{j+1}⁻¹` is the word at `T` and `A`, for a class function `τ`
  and `s_0 = e_n`.
* `CoreLean.WilsonLoop.loopsWord_units_conj`: the same for the word of the loops.
* `CoreLean.WilsonLoop.familyLoopsWord_units_conj`: the same for the word of a family, each
  factor of each insertion being conjugated (`PiTensorProduct.unitsConjL`).

## Implementation notes

* The algebras are any normed algebras and the conjugations are by any units; the functionals need
  only be class functions (`IsClassFunction`), invariant under conjugation by units,
  `τ(g a g⁻¹) = τ(a)`.  In [WL] the units are the values `π_c(v(x))` of a gauge transformation in
  the representation of the loop, and `τ_c` is the normalised trace.
* The word of a family is `0` unless its sets of places are an indexed partition of the places
  (`CoreLean.WilsonLoop.familyLoopsWord_of_not`), so the invariance of the word of a family needs no
  hypothesis on them.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c), def:dressed-loop(iii)
  (`eq:covariance-law`); Section `sec:localisation-expansion`, "The expansion of a word".
-/

@[expose] public section

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section LoopWord

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra 𝕜 𝒜] {n : ℕ}

/-- **The word of a loop is invariant under conjugations with matching endpoints** ([WL]
`sec:localisation-expansion`, from `eq:covariance-law`): if the transport `T_j` is conjugated to
`s_j T_j e_j⁻¹` and the operator `A_{j+1}` between the transports `j` and `j + 1` to
`e_j A_{j+1} s_{j+1}⁻¹`, and the loop closes, `s_0 = e_n`, then the word is unchanged, for a
class function `τ` (`IsClassFunction`: invariant under conjugation by units). -/
theorem loopWord_units_conj {τ : 𝒜 →L[𝕜] 𝕜} (hτ : IsClassFunction τ) (T : Fin (n + 1) → 𝒜)
    (A : Fin n → 𝒜) (s e : Fin (n + 1) → 𝒜ˣ) (hse : s 0 = e (Fin.last n)) :
    loopWord τ (fun j ↦ s j * T j * ↑(e j)⁻¹) (fun j ↦ e j.castSucc * A j * ↑(s j.succ)⁻¹) =
      loopWord τ T A := by
  have h (j : Fin n) : (e j.castSucc : 𝒜) * A j * ↑(s j.succ)⁻¹ *
      (s j.succ * T j.succ * ↑(e j.succ)⁻¹) = e j.castSucc * (A j * T j.succ) * ↑(e j.succ)⁻¹ := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [loopWord_apply, loopWord_apply]
  simp only [h]
  rw [List.prod_ofFn_units_mul_mul_inv (g := e), ← hse]
  simpa [mul_assoc] using
    hτ.apply_units_mul_mul_inv (s 0) (T 0 * (List.ofFn fun j ↦ A j * T j.succ).prod)

end LoopWord

section LoopsWord

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜}

/-- **The word of the loops is invariant under conjugations with matching endpoints** ([WL]
`sec:localisation-expansion`): on each loop `c` the transport `T_{c,j}` is conjugated to
`s_{c,j} T_{c,j} e_{c,j}⁻¹` and the operator at the place `j` to
`e_{c,j} A_{c,j} s_{c,j+1}⁻¹`, with `s_{c,0} = e_{c,n c}`. -/
theorem loopsWord_units_conj (hτ : ∀ c, IsClassFunction (τ c))
    (T : ∀ c, Fin (n c + 1) → 𝒜 c) (A : ∀ p : Σ c, Fin (n c), 𝒜 p.1)
    (s e : ∀ c, Fin (n c + 1) → (𝒜 c)ˣ) (hse : ∀ c, s c 0 = e c (Fin.last (n c))) :
    loopsWord τ (fun c j ↦ s c j * T c j * ↑(e c j)⁻¹)
        (fun p ↦ e p.1 p.2.castSucc * A p * ↑(s p.1 p.2.succ)⁻¹) =
      loopsWord τ T A := by
  simp only [loopsWord_apply]
  exact prod_congr rfl fun c _ ↦
    loopWord_units_conj (hτ c) (T c) (fun j ↦ A ⟨c, j⟩) (s c) (e c) (hse c)

variable [DecidableEq κ] {α : Type*}

/-- **The word of a family is invariant under conjugations with matching endpoints** ([WL]
`sec:localisation-expansion`: "by the covariance of its factors the word of `𝔅` is gauge
invariant"): if the transports are conjugated as in `loopsWord_units_conj` and each factor of each
insertion `Y_a ∈ ⨂_{p ∈ b a} 𝒜_p` at the place `p = (c, j)` is conjugated,
`A ↦ e_{c,j} A s_{c,j+1}⁻¹` (`PiTensorProduct.unitsConjL`; [WL] `eq:covariance-law`: "each factor
of the tensor is transformed in this way"), the word of the family is unchanged. -/
theorem familyLoopsWord_units_conj (hτ : ∀ c, IsClassFunction (τ c))
    (T : ∀ c, Fin (n c + 1) → 𝒜 c) (s e : ∀ c, Fin (n c + 1) → (𝒜 c)ˣ)
    (hse : ∀ c, s c 0 = e c (Fin.last (n c))) (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α)
    (Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1) :
    familyLoopsWord τ (fun c j ↦ s c j * T c j * ↑(e c j)⁻¹) b 𝔐
        (fun a ↦ unitsConjL 𝕜 (fun p : b a ↦ e p.1.1 p.1.2.castSucc)
          (fun p : b a ↦ s p.1.1 p.1.2.succ) (Y a)) =
      familyLoopsWord τ T b 𝔐 Y := by
  by_cases hP : Nonempty (IndexedPartition fun a : 𝔐 ↦ (b a : Set (Σ c, Fin (n c))))
  · obtain ⟨P⟩ := hP
    have hw := eq_toMultilinearMap_familyLoopsWord_of_tprod τ T P
      (w := (familyLoopsWord τ (fun c j ↦ s c j * T c j * ↑(e c j)⁻¹) b
        𝔐).toMultilinearMap.compLinearMap fun a ↦
          (unitsConjL 𝕜 (fun p : b a ↦ e p.1.1 p.1.2.castSucc)
            (fun p : b a ↦ s p.1.1 p.1.2.succ)).toLinearMap) fun A ↦ by
        simp only [MultilinearMap.compLinearMap_apply, ContinuousLinearMap.coe_coe,
          unitsConjL_tprod, ContinuousMultilinearMap.coe_coe]
        rw [familyLoopsWord_tprod _ _ P fun p ↦ e p.1 p.2.castSucc * A p * ↑(s p.1 p.2.succ)⁻¹]
        exact loopsWord_units_conj hτ T A s e hse
    exact congr($hw Y)
  · simp [familyLoopsWord_of_not _ _ hP]

end LoopsWord

end CoreLean.WilsonLoop
