module

public import CoreLean.WilsonLoop.Core.OuterExpansion
public import CoreLean.WilsonLoop.Core.PieceDomains

/-!
# The pieces of a term: successive expansions — `lem:term-pieces`(ii)–(iv)

The operation of the order `n` expands every term of the label in the parameters of the three fields
of a chain, one set of parameters after the other (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:term-pieces`).  The value of the term at the configuration of the chain is a function of three
families of parameters `s_1, s_2, s_3`, each indexed by the cubes of the grid of `π_n`, and a piece
is its coefficient in all three (`Core/OuterExpansion.lean` has one expansion).  This file proves
the statements of `lem:term-pieces` about such functions: which pieces vanish, the bound of a piece
by the number `q` of the cubes which it uses, and the connectedness of its index domain.  The number
of expansions is arbitrary.

## Main definitions

* `ParamExp.stagesCoeff N σ f`: the coefficient of `k` successive expansions, with the parameters
  of the inner cubes `N` equal to one.
* `ParamExp.admissibleParams N σ r`: the parameters which this coefficient reads.
* `ParamExp.joinNumber Γ A N σ`: the number `m°` of inner cubes needed to join `σ` to `A`.

## Main statements

* `ParamExp.exists_subset_of_stagesCoeff_ne_zero`: `lem:term-pieces`(ii), a piece vanishes unless
  the outer cubes of each expansion are reached.
* `ParamExp.stagesCoeff_congr`: a piece reads the function at the parameters of its cubes only.
* `ParamExp.norm_stagesCoeff_le_exp_joinNumber`: `lem:term-pieces`(iii),
  `|𝖥_{T;σ}| ≤ ‖T‖ e^{-(κ₁ - 1) q}` with `q = ∑_i (#σ_i + m_i°)`; an impossible connection gives
  zero (`ParamExp.stagesCoeff_eq_zero`).
* `ParamExp.analyticOnNhd_stagesCoeff`: `lem:term-pieces`(iii), a piece is holomorphic in the
  variables on which the function depends.
* `Cubes.connected_nearGraph_indexDomain_of_stagesCoeff_ne_zero`: `lem:term-pieces`(iv), the index
  domain of a piece which does not vanish is connected after bridging small gaps.

## Implementation notes

* **The term and the chain.**  The configurations of the chain (`def:chain-pair`,
  `def:chain-fields`) are not formalised.  The statements are about any function `f` of the families
  of parameters which is analytic on the open polydiscs, with the locality which
  `prop:parameter-field`(iv) gives as the hypothesis `hdep`: at read parameters, `f` depends on the
  parameters of the expansion `j` through the reached ones only.
* **The sets `J_X`.**  The Core joins the groups of `σ_i` to a set `J_X` by wall adjacency, stopping
  before its first cube.  This is `joinNumber Γ A N σ` with `A` the cubes which lie in a `J_X` or
  have a common wall with one.

## References

* Core, `def:term-pieces`, `lem:term-pieces`(ii)–(iv), `prop:parameter-field`(iv).
-/

@[expose] public section

open Function Finset Metric

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι]

/-! ### Successive expansions -/

section Stages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : Finset ι} {k : ℕ}

/-- **The coefficient of `k` successive expansions** (Core, `def:term-pieces`): the parameters of
the first set are expanded first. -/
def stagesCoeff (N : Finset ι) : {k : ℕ} → (Fin k → Finset ι) → ((Fin k → ι → ℂ) → E) → E
  | 0, _, f => f Fin.elim0
  | _ + 1, σ, f => stagesCoeff N (Fin.tail σ) fun t ↦
      outerCoeff N (σ 0) (fun s ↦ f (Fin.cons s t)) 1

@[simp]
theorem stagesCoeff_zero (σ : Fin 0 → Finset ι) (f : (Fin 0 → ι → ℂ) → E) :
    stagesCoeff N σ f = f Fin.elim0 := rfl

theorem stagesCoeff_succ (σ : Fin (k + 1) → Finset ι) (f : (Fin (k + 1) → ι → ℂ) → E) :
    stagesCoeff N σ f = stagesCoeff N (Fin.tail σ) fun t ↦
      outerCoeff N (σ 0) (fun s ↦ f (Fin.cons s t)) 1 := rfl

/-- **The coefficient without outer parameters is the value** at the inner parameters one and the
others zero. -/
theorem stagesCoeff_empty [CompleteSpace E] (f : (Fin k → ι → ℂ) → E) :
    stagesCoeff N (fun _ ↦ ∅) f = f fun _ ↦ N.piecewise 1 0 := by
  induction k with
  | zero => exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    refine (ih _).trans ((coeff_empty _ _).trans (congrArg f (funext fun i ↦ ?_)))
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- The parameters which the coefficient of `σ` reads: in the open polydisc, and zero outside the
inner cubes and the cubes of `σ`. -/
def admissibleParams (N : Finset ι) (σ : Fin k → Finset ι) (r : ℝ) : Set (Fin k → ι → ℂ) :=
  {s | ∀ j, (∀ i, ‖s j i‖ < r) ∧ ∀ i ∉ σ j ∪ N, s j i = 0}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The function of the first parameters at fixed later ones reads the reached parameters. -/
theorem dependsOnReached_cons_left {σ : Fin (k + 1) → Finset ι} {ρ : Finset ι → Finset ι}
    {S₀ : Finset ι} {r : ℝ} {f : (Fin (k + 1) → ι → ℂ) → E} (hr : 0 < r)
    (hdep : ∀ s ∈ admissibleParams N σ r, DependsOnReached ρ S₀ r fun t ↦ f (update s 0 t))
    {t : Fin k → ι → ℂ} (ht : t ∈ admissibleParams N (Fin.tail σ) r) :
    DependsOnReached ρ S₀ r fun s ↦ f (Fin.cons s t) := by
  have h0 : (Fin.cons 0 t : Fin (k + 1) → ι → ℂ) ∈ admissibleParams N σ r :=
    Fin.cases ⟨fun _ ↦ by simpa using hr, fun _ _ ↦ rfl⟩ ht
  simpa only [Fin.update_cons_zero] using hdep _ h0

variable [Fintype ι] [CompleteSpace E] {σ : Fin k → Finset ι} {f : (Fin k → ι → ℂ) → E} {r F : ℝ}

/-- The parameters which are read lie in the open polydisc. -/
theorem admissibleParams_subset_ball (hr : 0 < r) : admissibleParams N σ r ⊆ ball 0 r :=
  fun s hs ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
    exact fun j ↦ (pi_norm_lt_iff hr).2 (hs j).1

/-! The function of the other parameters after the first expansion. -/

section FirstStage

variable {σ₀ : Finset ι} {σ : Fin k → Finset ι} {f : (Fin (k + 1) → ι → ℂ) → E}

/-- Read parameters of the first expansion and of the later ones together are read parameters. -/
theorem cons_mem_admissibleParams {σ : Fin (k + 1) → Finset ι} {s : ι → ℂ} {t : Fin k → ι → ℂ}
    (hs : s ∈ ball (0 : ι → ℂ) r) (hs' : ∀ i ∉ σ 0 ∪ N, s i = 0)
    (ht : t ∈ admissibleParams N (Fin.tail σ) r) :
    (Fin.cons s t : Fin (k + 1) → ι → ℂ) ∈ admissibleParams N σ r := by
  refine Fin.cases ⟨?_, hs'⟩ ht
  have hr0 : 0 < r := (norm_nonneg s).trans_lt (mem_ball_zero_iff.1 hs)
  simpa [pi_norm_lt_iff hr0] using hs

omit [DecidableEq ι] in
/-- Parameters of the first and of the later expansions in the polydiscs of the radius `r`. -/
theorem cons_mem_ball {s : ι → ℂ} {t : Fin k → ι → ℂ} (hs : s ∈ ball (0 : ι → ℂ) r)
    (ht : t ∈ ball (0 : Fin k → ι → ℂ) r) :
    (Fin.cons s t : Fin (k + 1) → ι → ℂ) ∈ ball (0 : Fin (k + 1) → ι → ℂ) r := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hs)
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr0]
  exact Fin.cases (by simpa using hs) fun j ↦
    (norm_le_pi_norm t j).trans_lt (by simpa using ht)

omit [DecidableEq ι] [CompleteSpace E] in
/-- The function is analytic in the first and in the later parameters jointly. -/
theorem analyticOnNhd_comp_cons (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    AnalyticOnNhd ℂ (fun x : (Fin k → ι → ℂ) × (ι → ℂ) ↦ f (Fin.cons x.2 x.1))
      (ball 0 r ×ˢ ball 0 r) := fun x hx ↦ by
  refine AnalyticAt.comp (g := f) (f := fun x : (Fin k → ι → ℂ) × (ι → ℂ) ↦
    (Fin.cons x.2 x.1 : Fin (k + 1) → ι → ℂ)) (hf _ (cons_mem_ball hx.2 hx.1)) ?_
  refine analyticAt_pi_iff.2 (Fin.cases ?_ fun j ↦ ?_)
  · simpa using analyticAt_snd
  · simpa using analyticAt_pi_iff.1 (analyticAt_fst (𝕜 := ℂ) (p := x)) j

omit [DecidableEq ι] [CompleteSpace E] in
/-- The function is analytic in the first parameters at fixed later ones. -/
theorem analyticOnNhd_comp_cons_right (hf : AnalyticOnNhd ℂ f (ball 0 r)) {t : Fin k → ι → ℂ}
    (ht : t ∈ ball (0 : Fin k → ι → ℂ) r) :
    AnalyticOnNhd ℂ (fun s : ι → ℂ ↦ f (Fin.cons s t)) (ball 0 r) := fun _ hp ↦
  AnalyticAt.comp (g := fun x : (Fin k → ι → ℂ) × (ι → ℂ) ↦ f (Fin.cons x.2 x.1))
    (f := fun p ↦ (t, p)) (analyticOnNhd_comp_cons hf _ ⟨ht, hp⟩)
    (analyticAt_const.prod analyticAt_id)

/-- The coefficient of the first expansion is analytic in the later parameters. -/
theorem analyticOnNhd_firstStage (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    AnalyticOnNhd ℂ (fun t : Fin k → ι → ℂ ↦ outerCoeff N σ₀ (fun s ↦ f (Fin.cons s t)) 1)
      (ball 0 r) :=
  analyticOnNhd_outerCoeff (z := fun _ ↦ 1) hr isOpen_ball (analyticOnNhd_comp_cons hf)
    analyticOnNhd_const fun _ _ ↦ one_mem_ball hr

/-- The first expansion keeps the parameters which are read in a later one. -/
theorem dependsOnReached_firstStage {σ : Fin (k + 1) → Finset ι} {ρ : Finset ι → Finset ι}
    {S₀ : Finset ι} (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r)) {j : Fin k}
    (hdep : ∀ s ∈ admissibleParams N σ r, DependsOnReached ρ S₀ r fun t ↦ f (update s j.succ t))
    {t : Fin k → ι → ℂ} (ht : t ∈ admissibleParams N (Fin.tail σ) r) :
    DependsOnReached ρ S₀ r fun u ↦
      outerCoeff N (σ 0) (fun s ↦ f (Fin.cons s (update t j u))) 1 := fun S hS p hp hpS ↦ by
  have hr0 : 0 < r := one_pos.trans hr
  have ht' (u : ι → ℂ) (hu : ∀ i, ‖u i‖ < r) : update t j u ∈ ball (0 : Fin k → ι → ℂ) r := by
    have := admissibleParams_subset_ball hr0 ht
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr0] at this ⊢
    intro l
    obtain rfl | hl := eq_or_ne l j
    · simpa [pi_norm_lt_iff hr0] using hu
    · simpa [hl] using this l
  refine outerCoeff_congr hr (analyticOnNhd_comp_cons_right hf (ht' _ hp))
    (analyticOnNhd_comp_cons_right hf (ht' _ fun i ↦ ?_)) (one_mem_ball hr) fun q hq hq' ↦ ?_
  · by_cases hi : i ∈ ρ S <;> simp [hi, hp i, hr0]
  · have := hdep _ (cons_mem_admissibleParams hq hq' ht) S hS p hp hpS
    simpa only [Fin.cons_update] using this

end FirstStage

/-- **A piece reads the function at the parameters of its cubes only**, those which vanish outside
the inner cubes and the cubes of `σ`.  So if the function depends, at these parameters, on a part of
the data only, the piece does (Core, `lem:term-pieces`(ii), the last clause: a piece depends on the
pair on `Y` and on the fields of the components in `Y_ι`). -/
theorem stagesCoeff_congr {g : (Fin k → ι → ℂ) → E} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (h : ∀ s ∈ admissibleParams N σ r, f s = g s) : stagesCoeff N σ f = stagesCoeff N σ g := by
  induction k with
  | zero => exact h _ fun j ↦ j.elim0
  | succ k ih =>
    refine ih (analyticOnNhd_firstStage hr hf) (analyticOnNhd_firstStage hr hg) fun t ht ↦ ?_
    have ht' := admissibleParams_subset_ball (one_pos.trans hr) ht
    exact outerCoeff_congr hr (analyticOnNhd_comp_cons_right hf ht')
      (analyticOnNhd_comp_cons_right hg ht') (one_mem_ball hr)
      fun p hp hp' ↦ h _ (cons_mem_admissibleParams hp hp' ht)

/-- **A piece is holomorphic along the families** (Core, `lem:term-pieces`(iii)): if the function is
analytic in further variables `x` and in the parameters jointly, the piece is analytic in `x`. -/
theorem analyticOnNhd_stagesCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {U : Set X}
    {f : X → (Fin k → ι → ℂ) → E} (hr : 1 < r) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ (fun x : X × (Fin k → ι → ℂ) ↦ f x.1 x.2) (U ×ˢ ball 0 r)) :
    AnalyticOnNhd ℂ (fun x ↦ stagesCoeff N σ (f x)) U := by
  induction k with
  | zero =>
    exact fun x hx ↦ AnalyticAt.comp (g := fun x : X × (Fin 0 → ι → ℂ) ↦ f x.1 x.2)
      (f := fun x ↦ (x, Fin.elim0)) (hf _ ⟨hx, by
        rw [Subsingleton.elim Fin.elim0 (0 : Fin 0 → ι → ℂ)]
        exact mem_ball_self (one_pos.trans hr)⟩) (analyticAt_id.prod analyticAt_const)
  | succ k ih =>
    -- the first expansion, with the later parameters among the further variables
    refine ih (f := fun x t ↦ outerCoeff N (σ 0) (fun s ↦ f x (Fin.cons s t)) 1) ?_
    refine analyticOnNhd_outerCoeff (z := fun _ ↦ 1)
      (f := fun (y : X × (Fin k → ι → ℂ)) s ↦ f y.1 (Fin.cons s y.2)) hr
      (hU.prod isOpen_ball) (fun w hw ↦ ?_) analyticOnNhd_const fun _ _ ↦ one_mem_ball hr
    have hcons := analyticOnNhd_comp_cons (k := k) (r := r) (f := id) analyticOnNhd_id
      (w.1.2, w.2) ⟨hw.1.2, hw.2⟩
    exact AnalyticAt.comp (g := fun x : X × (Fin (k + 1) → ι → ℂ) ↦ f x.1 x.2)
      (f := fun w : (X × (Fin k → ι → ℂ)) × (ι → ℂ) ↦ (w.1.1, Fin.cons w.2 w.1.2))
      (hf _ ⟨hw.1.1, cons_mem_ball hw.2 hw.1.2⟩)
      ((analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.comp
        (g := fun x : (Fin k → ι → ℂ) × (ι → ℂ) ↦ (Fin.cons x.2 x.1 : Fin (k + 1) → ι → ℂ))
        (f := fun w : (X × (Fin k → ι → ℂ)) × (ι → ℂ) ↦ (w.1.2, w.2)) hcons
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)))

/-- **The bound of a piece** (Core, `lem:term-pieces`(iii)). -/
theorem norm_stagesCoeff_le {ρ : Fin k → Finset ι → Finset ι} {m : Fin k → ℕ} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hF : ∀ s ∈ admissibleParams N σ r, ‖f s‖ ≤ F)
    (hdep : ∀ j, ∀ s ∈ admissibleParams N σ r,
      DependsOnReached (ρ j) (σ j ∪ N) r fun t ↦ f (update s j t))
    (hm : ∀ j, ∀ T ⊆ N, σ j ⊆ ρ j (σ j ∪ T) → m j ≤ #T) :
    ‖stagesCoeff N σ f‖ ≤ F / ∏ j, ((r - 1) ^ #(σ j) * r ^ m j) := by
  have hr0 : 0 < r := one_pos.trans hr
  induction k generalizing F with
  | zero => simpa using hF Fin.elim0 fun j ↦ j.elim0
  | succ k ih =>
    rw [stagesCoeff_succ, Fin.prod_univ_succ, ← div_div]
    refine ih (ρ := fun j ↦ ρ j.succ) (m := fun j ↦ m j.succ) (analyticOnNhd_firstStage hr hf)
      (fun t ht ↦ ?_) (fun j t ht ↦ dependsOnReached_firstStage hr hf (hdep j.succ) ht)
      fun j ↦ hm j.succ
    exact norm_outerCoeff_one_le hr
      (analyticOnNhd_comp_cons_right hf (admissibleParams_subset_ball hr0 ht))
      (fun p hp hp' ↦ hF _ (cons_mem_admissibleParams hp hp' ht))
      (dependsOnReached_cons_left hr0 (hdep 0) ht) (hm 0)

/-- **The bound of a piece** (Core, `lem:term-pieces`(iii)), on the polydiscs of the radius
`e^{κ₁}`: `|𝖥_{T;σ}| ≤ ‖T‖ e^{-(κ₁ - 1) q}` with `q = ∑_i (#σ_i + m_i°)`. -/
theorem norm_stagesCoeff_le_exp {κ₁ : ℝ} (hκ : 1 ≤ κ₁) {ρ : Fin k → Finset ι → Finset ι}
    {m : Fin k → ℕ} (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁)))
    (hF : ∀ s ∈ admissibleParams N σ (Real.exp κ₁), ‖f s‖ ≤ F)
    (hdep : ∀ j, ∀ s ∈ admissibleParams N σ (Real.exp κ₁),
      DependsOnReached (ρ j) (σ j ∪ N) (Real.exp κ₁) fun t ↦ f (update s j t))
    (hm : ∀ j, ∀ T ⊆ N, σ j ⊆ ρ j (σ j ∪ T) → m j ≤ #T) :
    ‖stagesCoeff N σ f‖ ≤ F * Real.exp (-(κ₁ - 1) * ∑ j, (#(σ j) + m j : ℕ)) := by
  have hr : 1 < Real.exp κ₁ := Real.one_lt_exp_iff.2 (by linarith)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans
    (hF 0 fun _ ↦ ⟨fun _ ↦ by simpa using Real.exp_pos κ₁, fun _ _ ↦ rfl⟩)
  have h1 : Real.exp (κ₁ - 1) ≤ Real.exp κ₁ - 1 := by
    have h2 : Real.exp κ₁ = Real.exp (κ₁ - 1) * Real.exp 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.add_one_le_exp (1 : ℝ)
    have h4 : 1 ≤ Real.exp (κ₁ - 1) := Real.one_le_exp (by linarith)
    nlinarith
  refine (norm_stagesCoeff_le hr hf hF hdep hm).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hF0
  rw [neg_mul, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  push_cast
  rw [mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
  rw [mul_add, Real.exp_add, mul_comm _ (#(σ j) : ℝ), mul_comm _ (m j : ℝ), Real.exp_nat_mul,
    Real.exp_nat_mul]
  gcongr
  linarith

/-- **An impossible connection gives zero** (Core, `lem:term-pieces`(iii)): a piece vanishes if the
outer cubes of some expansion are not reached through any inner cubes. -/
theorem stagesCoeff_eq_zero {ρ : Finset ι → Finset ι} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (j : Fin k)
    (hdep : ∀ s ∈ admissibleParams N σ r,
      DependsOnReached ρ (σ j ∪ N) r fun t ↦ f (update s j t))
    (h : ∀ T ⊆ N, ¬σ j ⊆ ρ (σ j ∪ T)) : stagesCoeff N σ f = 0 := by
  have hr0 : 0 < r := one_pos.trans hr
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    rw [stagesCoeff_succ]
    induction j using Fin.cases with
    | zero =>
      -- the function of the other parameters is zero where it is read
      have key := norm_stagesCoeff_le (N := N) (σ := Fin.tail σ) (F := 0) (m := 0)
        (ρ := fun _ _ ↦ univ) hr (analyticOnNhd_firstStage (N := N) (σ₀ := σ 0) hr hf)
        (fun t ht ↦ ?_) (fun _ _ _ _ _ _ _ _ ↦ by simp) (by simp)
      · simpa using key
      · rw [norm_le_zero_iff]
        exact outerCoeff_eq_zero hr
          (analyticOnNhd_comp_cons_right hf (admissibleParams_subset_ball hr0 ht))
          (dependsOnReached_cons_left hr0 hdep ht) Subset.rfl (h N Subset.rfl) (one_mem_ball hr)
          fun i hi hi' ↦ absurd hi hi'
    | succ j =>
      exact ih (analyticOnNhd_firstStage hr hf) j
        (fun t ht ↦ dependsOnReached_firstStage hr hf hdep ht) h

/-- **A piece vanishes unless the outer cubes of each expansion are reached** through inner cubes
(Core, `lem:term-pieces`(ii)). -/
theorem exists_subset_of_stagesCoeff_ne_zero {ρ : Finset ι → Finset ι} (hr : 1 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (j : Fin k)
    (hdep : ∀ s ∈ admissibleParams N σ r,
      DependsOnReached ρ (σ j ∪ N) r fun t ↦ f (update s j t))
    (h : stagesCoeff N σ f ≠ 0) : ∃ T ⊆ N, σ j ⊆ ρ (σ j ∪ T) := by
  contrapose! h
  exact stagesCoeff_eq_zero hr hf j hdep h

end Stages

/-! ### The number of inner cubes which join a set to another -/

section JoinNumber

variable {Γ : SimpleGraph ι} {A N T σ : Finset ι}

/-- **The number `m°`** (Core, `lem:term-pieces`(iii)): the least number of vertices of `N` which,
together with `σ`, join each component of `σ` to `A` (and `0` if this is impossible). -/
def joinNumber (Γ : SimpleGraph ι) (A N σ : Finset ι) : ℕ :=
  sInf {n | ∃ T ⊆ N, σ ⊆ Γ.touchingPart (σ ∪ T) A ∧ #T = n}

theorem joinNumber_le (hT : T ⊆ N) (h : σ ⊆ Γ.touchingPart (σ ∪ T) A) :
    joinNumber Γ A N σ ≤ #T :=
  Nat.sInf_le ⟨T, hT, h, rfl⟩

/-- The minimum is attained. -/
theorem exists_card_eq_joinNumber (hT : T ⊆ N) (h : σ ⊆ Γ.touchingPart (σ ∪ T) A) :
    ∃ T' ⊆ N, σ ⊆ Γ.touchingPart (σ ∪ T') A ∧ #T' = joinNumber Γ A N σ :=
  Nat.sInf_mem (s := {n | ∃ T ⊆ N, σ ⊆ Γ.touchingPart (σ ∪ T) A ∧ #T = n}) ⟨_, T, hT, h, rfl⟩

@[simp]
theorem joinNumber_empty : joinNumber Γ A N ∅ = 0 :=
  Nat.le_zero.1 ((joinNumber_le (empty_subset N) (empty_subset _)).trans_eq card_empty)

/-- **The bound of a piece by the number of its cubes** (Core, `lem:term-pieces`(iii)):
`|𝖥_{T;σ}| ≤ ‖T‖ e^{-(κ₁ - 1) q}` with `q = ∑_i (#σ_i + m_i°)`, if the function reads, at the
parameters of the expansion `j`, only the components of the support which meet `A j`.  If `m_i°` is
the minimum over the empty set, the piece is zero (`ParamExp.stagesCoeff_eq_zero`). -/
theorem norm_stagesCoeff_le_exp_joinNumber [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {k : ℕ} {A σ : Fin k → Finset ι}
    {f : (Fin k → ι → ℂ) → E} {F κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁)))
    (hF : ∀ s ∈ admissibleParams N σ (Real.exp κ₁), ‖f s‖ ≤ F)
    (hdep : ∀ j, ∀ s ∈ admissibleParams N σ (Real.exp κ₁),
      DependsOnReached (fun S ↦ Γ.touchingPart S (A j)) (σ j ∪ N) (Real.exp κ₁)
        fun t ↦ f (update s j t)) :
    ‖stagesCoeff N σ f‖ ≤
      F * Real.exp (-(κ₁ - 1) * ∑ j, (#(σ j) + joinNumber Γ (A j) N (σ j) : ℕ)) :=
  norm_stagesCoeff_le_exp hκ hf hF hdep fun _ _ hT h ↦ joinNumber_le hT h

end JoinNumber

end CoreLean.ParamExp

namespace CoreLean.WilsonLoop.Cubes

open ParamExp

/-! ### The pieces and their index domains -/

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] {X : κ → Finset (Fin 4 → ZMod m)}
  {D J : Finset (Fin 4 → ZMod m)} {σ : ℕ → Finset (Fin 4 → ZMod m)} {k : ℕ} {r : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : (Fin k → (Fin 4 → ZMod m) → ℂ) → E}

/-- **The index domain of a piece which does not vanish is connected after bridging small gaps**
(Core, `lem:term-pieces`(ii), (iv)).  The inner cubes are those of the sets `X^{∼3}` of the
components, `J` (a union of inner cubes) is the union of the sets `J_X` of the sources and centres,
and the function reads, at the parameters of the expansion `j` which vanish outside `S`, only the
components of `S ∪ J` which meet the domain of this expansion, enlarged by one layer: the first
configuration is read on `Y_1 = D_*^⊛ ⊆ D_*^∼`, the others on the domains themselves
(`ParamExp.DependsOnReached.mono`). -/
theorem connected_nearGraph_indexDomain_of_stagesCoeff_ne_zero (hr : 1 < r)
    (hsep : Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)))
    (hD : IsConn D) (hX : ∀ k, IsConn (X k))
    (hJ : J ⊆ innerCubes X) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hdep : ∀ j : Fin k, ∀ s ∈ admissibleParams (innerCubes X)
        (fun j : Fin k ↦ σ j) r,
      DependsOnReached
        (fun S ↦ (wallGraph (ZMod m)).touchingPart (S ∪ J) (enlarge (pieceDomain X D σ j)))
        (σ j ∪ innerCubes X) r fun t ↦ f (update s j t))
    (h : stagesCoeff (innerCubes X) (fun j : Fin k ↦ σ j) f ≠ 0) :
    ((nearGraph m (max k 1)).induce (indexDomain X D σ k : Set (Fin 4 → ZMod m))).Connected := by
  refine connected_nearGraph_indexDomain hsep hD hX fun i hi ↦ ?_
  obtain ⟨T, hT, hσ⟩ := exists_subset_of_stagesCoeff_ne_zero hr hf ⟨i, hi⟩ (hdep ⟨i, hi⟩) h
  refine ⟨T ∪ J, union_subset hT hJ, fun c hc ↦ ?_⟩
  obtain ⟨d, hd, hdD⟩ := not_disjoint_iff.1 (SimpleGraph.mem_touchingPart.1 (hσ hc)).2
  refine ⟨d, hdD, ?_⟩
  rw [← union_assoc]
  exact (SimpleGraph.mem_part_componentsIn.1 hd).2.2

end CoreLean.WilsonLoop.Cubes
