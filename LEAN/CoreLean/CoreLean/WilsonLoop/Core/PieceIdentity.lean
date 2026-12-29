module

public import CoreLean.WilsonLoop.Core.PieceExpansion
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.Fin

/-!
# The sum of the pieces of a term — `lem:term-pieces`(i)

A term of the label is expanded in the outer parameters of three fields, one after the other (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:term-pieces`), and the sum of its pieces is its
value at the parameters one, that is, at the background of the label (`lem:term-pieces`(i)).  This
file proves the identity for any number of expansions, in two forms.

In the first form one function of all the parameters is expanded.  In the Core the function of a
later expansion is not known before the earlier ones are made: the expansion of the first field
gives the sets `σ_1`, they determine the domain `Y_2(σ_1)`, and only on this domain is the second
configuration of the chain formed.  So there is a function `F j σ` for the expansion `j`, which
depends on the sets `σ` of the expansions before it.  The functions are tied to each other by one
condition: if the parameters of the new expansion are one, the new function is the one before it.

## Main statements

* `ParamExp.stagesCoeff_snoc`: the last expansion split off.
* `ParamExp.sum_stagesCoeff_snoc`: the sum over the sets of the last expansion.
* `ParamExp.sum_stagesCoeff`: the first form, `∑_σ f_σ = f(1)`.
* `ParamExp.sum_stagesCoeff_of_apply_snoc_one`: the second form.
* `ParamExp.sum_stagesCoeff_three`: the second form for the three expansions of the Core.

## Implementation notes

* **The sets `σ`.**  The Core sums over all triples of sets of outer cubes, those with an impossible
  connection included; these contribute zero by `ParamExp.stagesCoeff_eq_zero`.  Here the sum is
  over the families of subsets of `Nᶜ`, the parameters which are not inner.
* **What is held at one.**  In an expansion the inner parameters are one and the outer ones are
  expanded.  The condition on the functions is at all parameters of the new expansion equal to one,
  the inner and the outer ones, and at the parameters of the earlier expansions which vanish
  outside `σ` and the inner cubes (`ParamExp.admissibleParams`).
* **The chain.**  The configurations of the chain are not used.  For the chain at the new background
  the condition is `prop:chain-real` of the Core: at the parameters one a configuration is the
  restriction of the member of the chain which the expansion before it reads.  It is needed on the
  domain formed with `σ` only, by the locality of `lem:term-pieces`(ii).
* **The last domain.**  The function of the last expansion does not depend on the sets of this
  expansion.  In the Core the piece is read on the domain `Y(σ)`, which does; by the locality this
  is the same function at the parameters which the piece reads, and `ParamExp.stagesCoeff_congr`
  exchanges the two.

## References

* Core, `def:term-pieces`, `lem:term-pieces`(i), (ii), `lem:parameter-expansion`,
  `prop:chain-real`.
-/

@[expose] public section

open Function Finset Metric

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {N : Finset ι} {k : ℕ} {r : ℝ}

/-- **The last expansion split off**: the coefficient of `k + 1` successive expansions is the
coefficient, in the parameters of the last one, of the coefficient of the first `k`. -/
theorem stagesCoeff_snoc (σ : Fin k → Finset ι) (τ : Finset ι)
    (f : (Fin (k + 1) → ι → ℂ) → E) :
    stagesCoeff N (Fin.snoc σ τ : Fin (k + 1) → Finset ι) f =
      outerCoeff N τ (fun s ↦ stagesCoeff N σ fun t ↦ f (Fin.snoc t s)) 1 := by
  induction k with
  | zero =>
    rw [stagesCoeff_succ, stagesCoeff_zero]
    simp only [stagesCoeff_zero]
    congr 1
    ext s
    congr 1
    ext i : 1
    rw [Fin.fin_one_eq_zero i]
    rfl
  | succ k ih =>
    rw [stagesCoeff_succ, ← Fin.cons_self_tail σ, ← Fin.cons_snoc_eq_snoc_cons, Fin.tail_cons,
      Fin.cons_zero, ih]
    simp only [stagesCoeff_succ, Fin.tail_cons, Fin.cons_zero, Fin.cons_snoc_eq_snoc_cons]

variable [Fintype ι] [CompleteSpace E]

omit [DecidableEq ι] in
/-- Parameters of the earlier and of the last expansion in the polydiscs of the radius `r`. -/
theorem snoc_mem_ball {t : Fin k → ι → ℂ} {s : ι → ℂ} (ht : t ∈ ball (0 : Fin k → ι → ℂ) r)
    (hs : s ∈ ball (0 : ι → ℂ) r) :
    (Fin.snoc t s : Fin (k + 1) → ι → ℂ) ∈ ball (0 : Fin (k + 1) → ι → ℂ) r := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hs)
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr0]
  exact Fin.lastCases (by simpa using hs) fun j ↦
    by simpa using (norm_le_pi_norm t j).trans_lt (mem_ball_zero_iff.1 ht)

omit [DecidableEq ι] [CompleteSpace E] in
/-- The function is analytic in the last and in the earlier parameters jointly. -/
theorem analyticOnNhd_comp_snoc {f : (Fin (k + 1) → ι → ℂ) → E}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    AnalyticOnNhd ℂ (fun x : (ι → ℂ) × (Fin k → ι → ℂ) ↦ f (Fin.snoc x.2 x.1))
      (ball 0 r ×ˢ ball 0 r) := fun x hx ↦ by
  refine AnalyticAt.comp (g := f) (f := fun x : (ι → ℂ) × (Fin k → ι → ℂ) ↦
    (Fin.snoc x.2 x.1 : Fin (k + 1) → ι → ℂ)) (hf _ (snoc_mem_ball hx.2 hx.1)) ?_
  refine analyticAt_pi_iff.2 (Fin.lastCases ?_ fun j ↦ ?_)
  · simpa using analyticAt_fst
  · simpa using analyticAt_pi_iff.1 (analyticAt_snd (𝕜 := ℂ) (p := x)) j

omit [DecidableEq ι] [CompleteSpace E] in
/-- The function of the earlier parameters at the last ones equal to one is analytic. -/
theorem analyticOnNhd_comp_snoc_one {f : (Fin (k + 1) → ι → ℂ) → E} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    AnalyticOnNhd ℂ (fun t : Fin k → ι → ℂ ↦ f (Fin.snoc t 1)) (ball 0 r) := fun _ ht ↦
  AnalyticAt.comp (g := fun x : (ι → ℂ) × (Fin k → ι → ℂ) ↦ f (Fin.snoc x.2 x.1))
    (f := fun t ↦ (1, t)) (analyticOnNhd_comp_snoc hf _ ⟨one_mem_ball hr, ht⟩)
    (analyticAt_const.prod analyticAt_id)

/-- **The sum over the sets of the last expansion**: the last parameters are put equal to one. -/
theorem sum_stagesCoeff_snoc {f : (Fin (k + 1) → ι → ℂ) → E} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (σ : Fin k → Finset ι) :
    ∑ τ ∈ Nᶜ.powerset, stagesCoeff N (Fin.snoc σ τ : Fin (k + 1) → Finset ι) f =
      stagesCoeff N σ fun t ↦ f (Fin.snoc t 1) := by
  simp only [stagesCoeff_snoc]
  exact (apply_one_eq_sum_outerCoeff hr (analyticOnNhd_stagesCoeff hr isOpen_ball
    (analyticOnNhd_comp_snoc hf))).symm

/-- **The sum of the pieces is the value at the parameters one** (Core, `lem:term-pieces`(i)), for
one function of the parameters of all the expansions: the sum is over the families of sets of outer
parameters. -/
theorem sum_stagesCoeff {f : (Fin k → ι → ℂ) → E} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin k ↦ Nᶜ.powerset), stagesCoeff N σ f = f 1 := by
  induction k with
  | zero => simp [Subsingleton.elim Fin.elim0 (1 : Fin 0 → ι → ℂ)]
  | succ k ih =>
    rw [Fin.sum_piFinset_snoc]
    simp only [sum_stagesCoeff_snoc hr hf]
    rw [ih (analyticOnNhd_comp_snoc_one hr hf)]
    congr 1
    ext j : 1
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp

/-- **The sum of the pieces, each expansion with a function of its own** (Core,
`lem:term-pieces`(i)).  After the expansions with the sets `σ`, the function `F j σ` of the
parameters of these and of one more expansion is formed; the piece of `σ_0, …, σ_k` is the
coefficient of `F k (σ_0, …, σ_{k-1})`.  If each function is, at the parameters one of its last
expansion, the function before it, the sum of the pieces is the value of the first function at the
parameters one.

The condition `hone` is needed at the parameters of the earlier expansions which vanish outside
their sets and the inner cubes.  For the chain at the new background it is `prop:chain-real` of the
Core, with the locality of `lem:term-pieces`(ii). -/
theorem sum_stagesCoeff_of_apply_snoc_one
    {F : (j : ℕ) → (Fin j → Finset ι) → (Fin (j + 1) → ι → ℂ) → E} (hr : 1 < r)
    (hF : ∀ j ≤ k, ∀ σ ∈ Fintype.piFinset (fun _ : Fin j ↦ Nᶜ.powerset),
      AnalyticOnNhd ℂ (F j σ) (ball 0 r))
    (hone : ∀ j < k, ∀ σ ∈ Fintype.piFinset (fun _ : Fin (j + 1) ↦ Nᶜ.powerset),
      ∀ t ∈ admissibleParams N σ r, F (j + 1) σ (Fin.snoc t 1) = F j (Fin.init σ) t) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Nᶜ.powerset),
      stagesCoeff N σ (F k (Fin.init σ)) = F 0 Fin.elim0 1 := by
  -- the sum over the sets of the last expansion, for each choice of the earlier ones
  have hlast : ∀ j ≤ k, ∑ σ ∈ Fintype.piFinset (fun _ : Fin (j + 1) ↦ Nᶜ.powerset),
      stagesCoeff N σ (F j (Fin.init σ)) = ∑ σ ∈ Fintype.piFinset (fun _ : Fin j ↦ Nᶜ.powerset),
        stagesCoeff N σ fun t ↦ F j σ (Fin.snoc t 1) := fun j hj ↦ by
    rw [Fin.sum_piFinset_snoc]
    refine sum_congr rfl fun σ hσ ↦ ?_
    simp only [Fin.init_snoc]
    exact sum_stagesCoeff_snoc hr (hF j hj σ hσ) σ
  induction k with
  | zero =>
    rw [hlast 0 le_rfl]
    simp only [Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton, stagesCoeff_zero]
    congr 1
  | succ k ih =>
    rw [hlast (k + 1) le_rfl, ← ih (fun j hj ↦ hF j (hj.trans k.le_succ))
      (fun j hj ↦ hone j (hj.trans k.lt_succ_self)) fun j hj ↦ hlast j (hj.trans k.le_succ)]
    refine sum_congr rfl fun σ hσ ↦ ?_
    refine stagesCoeff_congr hr (analyticOnNhd_comp_snoc_one hr (hF (k + 1) le_rfl σ hσ))
      (hF k k.le_succ (Fin.init σ) ?_) (hone k k.lt_succ_self σ hσ)
    rw [Fintype.mem_piFinset] at hσ ⊢
    exact fun i ↦ hσ i.castSucc

/-- **The sum of the pieces of the three expansions of the Core** (`lem:term-pieces`(i)).  The
function `f₁` of the parameters `s₁` is the term at the third configuration of the chain formed with
the member `U_1`; `f₂ σ₁` is the term at the third configuration formed with the second one on
`Y_2(σ₁)`, with the parameters `s₂`; and `f₃ σ₁ σ₂` has also the first configuration, on
`Y_3(σ₁, σ₂)`, with the parameters `s₃`.  At `s₂ = 1` and at `s₃ = 1` the new configuration is the
restriction of the member which it replaces (Core, `prop:chain-real`). -/
theorem sum_stagesCoeff_three {f₁ : (ι → ℂ) → E} {f₂ : Finset ι → (ι → ℂ) → (ι → ℂ) → E}
    {f₃ : Finset ι → Finset ι → (ι → ℂ) → (ι → ℂ) → (ι → ℂ) → E} (hr : 1 < r)
    (h₁ : AnalyticOnNhd ℂ f₁ (ball 0 r))
    (h₂ : ∀ σ₁ ⊆ Nᶜ, AnalyticOnNhd ℂ (fun s : Fin 2 → ι → ℂ ↦ f₂ σ₁ (s 0) (s 1)) (ball 0 r))
    (h₃ : ∀ σ₁ ⊆ Nᶜ, ∀ σ₂ ⊆ Nᶜ,
      AnalyticOnNhd ℂ (fun s : Fin 3 → ι → ℂ ↦ f₃ σ₁ σ₂ (s 0) (s 1) (s 2)) (ball 0 r))
    (h₁₂ : ∀ σ₁ ⊆ Nᶜ, ∀ s₁ ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ₁ ∪ N, s₁ i = 0) →
      f₂ σ₁ s₁ 1 = f₁ s₁)
    (h₂₃ : ∀ σ₁ ⊆ Nᶜ, ∀ σ₂ ⊆ Nᶜ, ∀ s₁ ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ₁ ∪ N, s₁ i = 0) →
      ∀ s₂ ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ₂ ∪ N, s₂ i = 0) → f₃ σ₁ σ₂ s₁ s₂ 1 = f₂ σ₁ s₁ s₂) :
    ∑ σ₁ ∈ Nᶜ.powerset, ∑ σ₂ ∈ Nᶜ.powerset, ∑ σ₃ ∈ Nᶜ.powerset,
      stagesCoeff N ![σ₁, σ₂, σ₃] (fun s ↦ f₃ σ₁ σ₂ (s 0) (s 1) (s 2)) = f₁ 1 := by
  have key := sum_stagesCoeff_of_apply_snoc_one (N := N) (k := 2) (r := r)
    (F := fun j ↦ match j with
      | 0 => fun _ s ↦ f₁ (s 0)
      | 1 => fun σ s ↦ f₂ (σ 0) (s 0) (s 1)
      | _ + 2 => fun σ s ↦ f₃ (σ 0) (σ 1) (s 0) (s 1) (s 2)) hr ?_ ?_
  · simp only [Fin.sum_piFinset_snoc, Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton,
      Fin.init_snoc] at key
    refine (sum_congr rfl fun σ₁ _ ↦ sum_congr rfl fun σ₂ _ ↦ sum_congr rfl fun σ₃ _ ↦ ?_).trans
      key
    have hσ : (![σ₁, σ₂, σ₃] : Fin 3 → Finset ι) =
        Fin.snoc (Fin.snoc (Fin.snoc default σ₁) σ₂) σ₃ := by
      ext i : 1
      fin_cases i <;> rfl
    rw [hσ]
    rfl
  · intro j hj σ hσ
    rw [Fintype.mem_piFinset] at hσ
    have hσ' := fun i ↦ mem_powerset.1 (hσ i)
    match j, hj with
    | 0, _ =>
      exact fun s hs ↦ AnalyticAt.comp (g := f₁) (f := fun s : Fin 1 → ι → ℂ ↦ s 0)
        (h₁ _ (by simpa using (norm_le_pi_norm s 0).trans_lt (mem_ball_zero_iff.1 hs)))
        (analyticAt_pi_iff.1 analyticAt_id 0)
    | 1, _ => exact h₂ _ (hσ' 0)
    | 2, _ => exact h₃ _ (hσ' 0) _ (hσ' 1)
  · intro j hj σ hσ t ht
    rw [Fintype.mem_piFinset] at hσ
    have hσ' := fun i ↦ mem_powerset.1 (hσ i)
    have hball := fun i ↦ mem_ball_zero_iff.2 ((pi_norm_lt_iff (one_pos.trans hr)).2 (ht i).1)
    match j, hj with
    | 0, _ => exact h₁₂ _ (hσ' 0) _ (hball 0) (ht 0).2
    | 1, _ => exact h₂₃ _ (hσ' 0) _ (hσ' 1) _ (hball 0) (ht 0).2 _ (hball 1) (ht 1).2

end CoreLean.ParamExp
