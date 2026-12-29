module

public import CoreLean.WilsonLoop.Core.LoopWordIrrep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Summable
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm
public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# The sum over the families of a dressed loop — [WL] `eq:family-sum`

[WL] (the proof of `lem:term-bound`) bounds the sum over the families of groups of a term by a
product over the groups: the word of a family is at most the product of the projective norms of
its insertions (`lem:word-norm`), its interaction at most `Π_{W ∈ 𝔅} e^{θ(W)}`
(`def:dressed-loop`(i)), so that, when `Σ_W e^{θ(W)} ‖Y_W‖` over the groups of the term is finite,
the sum over the families converges absolutely and

`|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ Π_W (1 + e^{θ(W)} ‖Y_W‖) ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖)`

(`eq:family-sum`), the sum without the leading term being at most the right side minus one.

This file proves `eq:family-sum` for the objects of a dressed loop (`DressedLoopForm`).

## Main statements

* `UnitaryRep.norm_apply_le_one`: the matrices of a unitary representation have norm at most one,
  in every dimension; `CoreTerm.norm_prod_map_loopTransport_le_one`,
  `CoreTerm.norm_leadingWord_le_one`: so have the transports of the background of a term along a
  path and the product of the leading words.
* `DressedLoopForm.norm_word_le`: **[WL] `lem:word-norm`** for the words of the form,
  `|w_k(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`.
* `DressedLoopForm.norm_familyTerm_le`: `|Q_k(𝔅) w_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)} ‖Y_W‖`.
* `DressedLoopForm.summable_norm_familyTerm`,
  `DressedLoopForm.norm_leadingWord_add_familySum_le_tprod`,
  `DressedLoopForm.tprod_one_add_le_exp_tsum`: **[WL] `eq:family-sum`**, its two inequalities;
  `DressedLoopForm.norm_leadingWord_add_familySum_le`, `DressedLoopForm.norm_familySum_le`: the
  two together, and the sum without the leading term; and `DressedLoopForm.norm_value_le`, the
  bound of the value `eq:dressed-loop`.
* `DressedLoopForm.IsDressed.norm_familySum_le` and its companions: the same for a dressed loop
  of the class, whose interactions satisfy clause (i).

## Implementation notes

* The statements on a form take the bound `|Q_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)}` of the interactions of
  the families as a hypothesis, so that they can also be used to prove the first clause of
  `DressedLoopForm.IsDressed` (the absolute convergence of the sum over the families), which
  follows from clause (i) and the convergence of `Σ_W e^{θ(W)} ‖Y_W‖`.
* The sum `Σ_W e^{θ(W)} ‖Y_W‖` is over the groups of the term (`DressedLoopForm.groups`), written
  with an indicator, as the sums of the clauses are.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:dressed-loops`,
  `lem:word-norm`, `def:dressed-loop`(i), `eq:dressed-loop`, `eq:family-sum`, `lem:term-bound`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-- **The matrices of a unitary representation have norm at most one** for the operator norm, in
every dimension (the norm is one in a positive dimension, `UnitaryRep.norm_apply`). -/
theorem UnitaryRep.norm_apply_le_one {n : ℕ} (π : UnitaryRep G n) (g : G.carrier) :
    ‖(π g : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (π g : Matrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]
    exact zero_le_one
  · have : NeZero n := ⟨hn.ne'⟩
    exact (π.norm_apply g).le

variable {k : ℕ} (t : CoreTerm C G k) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c)) (γ : κ → List (Bond C.size))

namespace CoreTerm

omit [DecidableEq κ] in
/-- **The transports of the background along a path have norm at most one**: the ordered product
of the matrices `π_c(U(b))` along the bonds of a path is the matrix `π_c(U(γ))` of the transport
along the path. -/
theorem norm_prod_map_loopTransport_le_one (x : t.Field) (c : κ) (l : List (Bond C.size)) :
    ‖(l.map (t.loopTransport π x c)).prod‖ ≤ 1 := by
  have e : (π c ((t.backgroundField x).hol l) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      (l.map (t.loopTransport π x c)).prod := (π c).coe_apply_hol _ l
  rw [← e]
  exact (π c).norm_apply_le_one _

omit [DecidableEq κ] in
/-- **The product of the leading words is at most one in modulus**: the leading words are
normalised traces of unitary matrices. -/
theorem norm_leadingWord_le_one [Fintype κ] (x : t.Field) : ‖t.leadingWord π γ x‖ ≤ 1 := by
  rw [leadingWord, GField.leadingWord, norm_prod]
  refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ?_
  refine (ContinuousLinearMap.le_of_opNorm_le _ norm_ntrL_le_one _).trans ?_
  rw [one_mul]
  exact t.norm_prod_map_loopTransport_le_one π x c (γ c)

end CoreTerm

namespace DressedLoopForm

variable {t π γ} (F : DressedLoopForm t γ (d := d)) [Fintype κ]

/-- **[WL] `lem:word-norm`** for the words of a dressed loop: the word of a family, with the
normalised traces and the unitary transports of the background along the arcs outside the
intervals, is bounded by the product of the projective norms of its insertions,
`|w_k(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`. -/
theorem norm_word_le (a : ℂ) (hG : G.LieInput) (x : t.Field)
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h : F.IsFamily 𝔅) :
    ‖F.word π a hG x h‖ ≤ ∏ W ∈ 𝔅, ‖F.insertionAt a hG x W‖ := by
  rw [← prod_coe_sort 𝔅 fun W ↦ ‖F.insertionAt a hG x W‖]
  exact h.isArcFamily.norm_word_apply_le_of_norm_le_one (fun _ ↦ norm_ntrL_le_one)
    (fun c _ ↦ t.norm_prod_map_loopTransport_le_one π x c _) _

/-- **The term of a family is bounded by the product of the weighted norms of the insertions**
([WL], the proof of `lem:term-bound`): `|Q_k(𝔅) w_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)} ‖Y_W‖` for a family
(`lem:word-norm` and the bound of the interactions), and the term of a set of groups which is not
a family is `0`.  The factors of the right side vanish off the groups of the term. -/
theorem norm_familyTerm_le
    (hQ : ∀ 𝔅, F.IsFamily 𝔅 → ‖F.interaction 𝔅‖ ≤ ∏ W ∈ 𝔅, Real.exp (F.θ W))
    (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    ‖F.familyTerm π a hG x 𝔅‖ ≤
      ∏ W ∈ 𝔅, F.groups.indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W := by
  classical
  have h0 : ∀ W, 0 ≤ F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W := fun W ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W
  by_cases h : F.IsFamily 𝔅
  · rw [familyTerm, dite_eq_left h, norm_mul]
    refine (mul_le_mul (hQ 𝔅 h) (F.norm_word_le a hG x h) (norm_nonneg _)
      (prod_nonneg fun W _ ↦ (Real.exp_pos _).le)).trans_eq ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun W hW ↦ (Set.indicator_of_mem (h.1 hW)
      fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖).symm
  · rw [familyTerm, dite_eq_right h, norm_zero]
    exact prod_nonneg fun W _ ↦ h0 W

/-- **The sum over all the families** ([WL] `eq:dressed-loop`): when the sum over the families
converges, `Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅) = Σ_𝔅 Q_k(𝔅) w_k(𝔅)`, the empty family
carrying the leading words. -/
theorem leadingWord_add_familySum_eq_tsum (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (hs : Summable (F.familyTerm π a hG x)) :
    t.leadingWord π γ x + F.familySum π a hG x = ∑' 𝔅, F.familyTerm π a hG x 𝔅 := by
  classical
  rw [familySum, hs.tsum_eq_add_tsum_ite ∅, familyTerm_empty]
  congr 2
  ext 𝔅
  by_cases h : 𝔅 = ∅
  · simp [h]
  · simp [Set.indicator, nonempty_iff_ne_empty, h]

section Summable

variable {F} {a : ℂ} {hG : G.LieInput} {x : t.Field}
  (hQ : ∀ 𝔅, F.IsFamily 𝔅 → ‖F.interaction 𝔅‖ ≤ ∏ W ∈ 𝔅, Real.exp (F.θ W))
  (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖))

include hQ hs

/-- **The sum over the families converges absolutely** ([WL], the proof of `lem:term-bound`),
when `Σ_W e^{θ(W)} ‖Y_W‖` over the groups of the term converges. -/
theorem summable_norm_familyTerm : Summable fun 𝔅 ↦ ‖F.familyTerm π a hG x 𝔅‖ :=
  (summable_finsetProd_of_summable_nonneg (fun W ↦ Set.indicator_nonneg
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W) hs).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (F.norm_familyTerm_le hQ a hG x)

/-- **[WL] `eq:family-sum`, without the leading term**:
`|Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖) - 1`, the sum over the groups of the
term. -/
theorem norm_familySum_le :
    ‖F.familySum π a hG x‖ ≤ Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) - 1 :=
  norm_tsum_nonempty_le_of_norm_le_prod
    (fun W ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W)
    hs (F.norm_familyTerm_le hQ a hG x)

/-- **[WL] `eq:family-sum`, the first inequality**:
`|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ Π_W (1 + e^{θ(W)} ‖Y_W‖)`, the product over the groups
of the term (the limit of the products over the finite sets of groups): the left side is the sum
over all the families, the empty one carrying the leading words. -/
theorem norm_leadingWord_add_familySum_le_tprod :
    ‖t.leadingWord π γ x + F.familySum π a hG x‖ ≤ ∏' W, (1 + F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) := by
  rw [F.leadingWord_add_familySum_eq_tsum a hG x (summable_norm_familyTerm hQ hs).of_norm]
  exact norm_tsum_le_tprod_one_add_of_norm_le_prod
    (fun W ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W)
    hs (F.norm_familyTerm_le hQ a hG x)

omit hQ [Fintype κ] in
/-- **[WL] `eq:family-sum`, the second inequality**:
`Π_W (1 + e^{θ(W)} ‖Y_W‖) ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖)`, over the groups of the term. -/
theorem tprod_one_add_le_exp_tsum :
    ∏' W, (1 + F.groups.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) ≤
      Real.exp (∑' W, F.groups.indicator
        (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) :=
  Real.tprod_one_add_le_exp_tsum
    (fun W ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) W) hs

/-- **[WL] `eq:family-sum`**:
`|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖)`, the sum over the groups
of the term: its two inequalities together. -/
theorem norm_leadingWord_add_familySum_le :
    ‖t.leadingWord π γ x + F.familySum π a hG x‖ ≤ Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) :=
  (norm_leadingWord_add_familySum_le_tprod hQ hs).trans (tprod_one_add_le_exp_tsum hs)

/-- **The value of a dressed loop is bounded** ([WL] `eq:dressed-loop`, `eq:family-sum`):
`|κ e^{𝓔_k} [Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)]| ≤
|κ| e^{Re 𝓔_k} exp (Σ_W e^{θ(W)} ‖Y_W‖)`. -/
theorem norm_value_le (κ₀ : ℂ) :
    ‖F.value π a hG κ₀ x‖ ≤ ‖κ₀‖ * Real.exp F.exponent.re * Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) := by
  rw [value, norm_mul, norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (norm_leadingWord_add_familySum_le hQ hs)
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)

end Summable

namespace IsDressed

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {x : t.Field}

/-- **The sum over the families of a dressed loop of the class converges absolutely** wherever
`Σ_W e^{θ(W)} ‖Y_W‖` over the groups of the term converges ([WL], the proof of
`lem:term-bound`). -/
theorem summable_norm_familyTerm (h : F.IsDressed π c b a hG)
    (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)) :
    Summable fun 𝔅 ↦ ‖F.familyTerm π a hG x 𝔅‖ :=
  DressedLoopForm.summable_norm_familyTerm (fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1) hs

/-- **[WL] `eq:family-sum`, without the leading term**, for a dressed loop of the class:
`|Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖) - 1`. -/
theorem norm_familySum_le (h : F.IsDressed π c b a hG)
    (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)) :
    ‖F.familySum π a hG x‖ ≤ Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) - 1 :=
  DressedLoopForm.norm_familySum_le (fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1) hs

/-- **[WL] `eq:family-sum`, the first inequality**, for a dressed loop of the class:
`|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ Π_W (1 + e^{θ(W)} ‖Y_W‖)`; the second is
`DressedLoopForm.tprod_one_add_le_exp_tsum`. -/
theorem norm_leadingWord_add_familySum_le_tprod (h : F.IsDressed π c b a hG)
    (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)) :
    ‖t.leadingWord π γ x + F.familySum π a hG x‖ ≤ ∏' W, (1 + F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) :=
  DressedLoopForm.norm_leadingWord_add_familySum_le_tprod
    (fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1) hs

/-- **[WL] `eq:family-sum`** for a dressed loop of the class:
`|Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)| ≤ exp (Σ_W e^{θ(W)} ‖Y_W‖)`. -/
theorem norm_leadingWord_add_familySum_le (h : F.IsDressed π c b a hG)
    (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)) :
    ‖t.leadingWord π γ x + F.familySum π a hG x‖ ≤ Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) :=
  DressedLoopForm.norm_leadingWord_add_familySum_le (fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1) hs

/-- **The value of a dressed loop of the class is bounded** ([WL] `eq:dressed-loop`,
`eq:family-sum`): `|𝒲_k| ≤ |κ| e^{Re 𝓔_k} exp (Σ_W e^{θ(W)} ‖Y_W‖)`. -/
theorem norm_value_le (h : F.IsDressed π c b a hG)
    (hs : Summable (F.groups.indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖))
    (κ₀ : ℂ) :
    ‖F.value π a hG κ₀ x‖ ≤ ‖κ₀‖ * Real.exp F.exponent.re * Real.exp (∑' W, F.groups.indicator
      (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W) :=
  DressedLoopForm.norm_value_le (fun _ h𝔅 ↦ h.norm_interaction_le h𝔅.1) hs κ₀

end IsDressed

end DressedLoopForm

end CoreLean.WilsonLoop
