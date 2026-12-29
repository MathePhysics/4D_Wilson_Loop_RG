module

public import CoreLean.WilsonLoop.Core.LocalisationExpansion
public import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# The expansion in the outer parameters — one expansion of `def:term-pieces`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:term-pieces`) expands a function of the
parameters `s(Δ)` of the cubes `Δ` of a grid in some of them only: the parameters of the *inner*
cubes, those of a set `N`, are kept equal to one, and `eq:parameter-expansion` is applied to the
others, the *outer* ones.  The coefficient of a set `σ` of outer cubes is then a sum over the sets
of inner cubes, and it is estimated without expanding this sum: give all inner parameters the
values `z`; the coefficient is holomorphic in `z`, and it vanishes at the points `z` at which fewer
than `m` coordinates differ from zero if fewer than `m` inner cubes cannot make the function read
the parameters of `σ`; so it vanishes at `z = 0` to the order `m`, and the lemma of Schwarz gives
the factor `r^{-m}` at `z = 1` on the polydisc of the radius `r` (`lem:term-pieces`(iii)).

This file has one expansion, for any finite set of parameters; `Core/PieceExpansion.lean` has the
successive ones.

## Main definitions

* `ParamExp.outerCoeff N σ f z`: the coefficient of `σ` with the inner parameters equal to `z`.
* `ParamExp.DependsOnReached ρ S₀ r f`: at the parameters of the open polydisc of the radius `r`
  which vanish outside a set `S ⊆ S₀`, the function `f` reads only the parameters of `ρ S`.

## Main statements

* `ParamExp.norm_le_mul_div_pow_of_support_card`: the lemma of Schwarz for a function which
  vanishes at the points of small support.
* `ParamExp.outerCoeff_eq_zero`: a coefficient vanishes if some cube of `σ` is not reached
  (`lem:term-pieces`(ii)).
* `ParamExp.norm_outerCoeff_one_le`: `‖f_σ‖ ≤ F (r - 1)^{-#σ} r^{-m}` (`lem:term-pieces`(iii)).
* `ParamExp.apply_one_eq_sum_outerCoeff`, `ParamExp.outerCoeff_one_eq_sum`: the value at the
  parameters one is the sum of the coefficients over `σ`, and a coefficient is the sum over the
  sets of inner cubes of the coefficients of the full expansion.

## Implementation notes

* **The map `ρ`.**  In the Core the function reads the components of the support which meet two
  sets: the sources, and the domain on which the configuration is read.  Both are of the form
  `ρ S = Γ.touchingPart S' A`; `DependsOnReached` takes any map `ρ`, and
  `DependsOnReached.inter` combines two of them; `DependsOnReached.mono` enlarges it.
* **Complex parameters.**  `ParamExp.DependsOnTouching` asks the locality at the real points of the
  unit box, which gives the vanishing of coefficients.  The bound needs the function at complex
  inner parameters, so the locality is asked on the polydisc, as `prop:parameter-field`(iv) has it.
  It is the stronger of the two (`DependsOnReached.dependsOnTouching`).
* **The Taylor series.**  The Core counts the inner cubes of a monomial of the Taylor series.  Here
  the function is the sum over `S` of its alternating sums over the faces `S`, each of which is
  `O(‖z‖^#S)` by the lemma of Schwarz in each variable.

## References

* Core, `def:term-pieces`, `lem:term-pieces`(i)–(iii), `lem:parameter-expansion`,
  `prop:parameter-field`(iv).
-/

@[expose] public section

open Function Finset Metric Asymptotics Filter
open scoped Topology

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι]

/-! ### The value at one as a sum of alternating sums -/

/-- **The value at the corner `1` of a box is the sum of the alternating sums over the faces** at
the base point `0`: the algebraic form of `eq:parameter-expansion`, for any function. -/
theorem apply_piecewise_one_eq_sum_boxDiff {R G : Type*} [Zero R] [One R] [AddCommGroup G]
    (σ₀ : Finset ι) (f : (ι → R) → G) :
    f (σ₀.piecewise 1 0) = ∑ σ ∈ σ₀.powerset, boxDiff σ f 0 := by
  induction σ₀ using Finset.induction_on generalizing f with
  | empty => simp
  | insert a σ₀ ha ih =>
    have hadd : ∑ σ ∈ σ₀.powerset, boxDiff (insert a σ) f 0 =
        ∑ σ ∈ σ₀.powerset, boxDiff σ (fun p ↦ f (update p a 1) - f (update p a 0)) 0 :=
      sum_congr rfl fun σ hσ ↦ boxDiff_insert (fun h ↦ ha (mem_powerset.1 hσ h)) f 0
    rw [sum_powerset_insert ha, hadd, ← ih, ← ih, piecewise_insert]
    have h0 : update (σ₀.piecewise (1 : ι → R) 0) a 0 = σ₀.piecewise (1 : ι → R) 0 := by
      rw [update_eq_self_iff]
      simp [ha]
    rw [h0]
    simp

/-- The alternating sum over `σ` with the variables of `N` equal to `1` is the sum over the subsets
`T ⊆ N` of the alternating sums over `σ ∪ T`. -/
theorem boxDiff_piecewise_one_eq_sum {R G : Type*} [Zero R] [One R] [AddCommGroup G]
    {σ N : Finset ι} (hσ : Disjoint σ N) (f : (ι → R) → G) :
    boxDiff σ (fun s ↦ f (N.piecewise 1 s)) 0 = ∑ T ∈ N.powerset, boxDiff (σ ∪ T) f 0 := by
  induction σ using Finset.induction_on generalizing f with
  | empty => simpa using apply_piecewise_one_eq_sum_boxDiff N f
  | insert a σ ha ih =>
    rw [disjoint_insert_left] at hσ
    have hupd (p : ι → R) (t : R) :
        N.piecewise (1 : ι → R) (update p a t) = update (N.piecewise (1 : ι → R) p) a t := by
      ext i
      obtain rfl | hi := eq_or_ne i a
      · simp [hσ.1]
      · by_cases hiN : i ∈ N <;> simp [hi, hiN]
    rw [boxDiff_insert ha]
    simp only [hupd]
    rw [ih hσ.2 fun p ↦ f (update p a 1) - f (update p a 0)]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [insert_union, boxDiff_insert]
    exact notMem_union.2 ⟨ha, fun h ↦ hσ.1 (mem_powerset.1 hT h)⟩

section Schwarz

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {g : (ι → ℂ) → E} {R M : ℝ} {m : ℕ}

/-- The alternating sum over `S` of `p ↦ g (p x)` vanishes at `x = 0` to the order `#S`. -/
theorem isBigO_boxDiff_mul (S : Finset ι) (hR : 0 < R) (hd : DifferentiableOn ℂ g (ball 0 R))
    (hM : ∀ x ∈ ball (0 : ι → ℂ) R, ‖g x‖ ≤ M) :
    (fun x : ι → ℂ ↦ boxDiff S (fun p : ι → ℂ ↦ g (p * x)) 0) =O[𝓝 0] fun x ↦ ‖x‖ ^ #S := by
  have hsub : ∀ τ : Finset ι, ∀ x ∈ Set.univ.pi (fun _ : ι ↦ closedBall (0 : ℂ) (R / 2)),
      τ.piecewise (1 : ι → ℂ) (S.piecewise 0 0) * x ∈ ball (0 : ι → ℂ) R := fun τ x hx ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
    intro i
    have hxi : ‖x i‖ ≤ R / 2 := by simpa using hx i (Set.mem_univ i)
    by_cases hi : i ∈ τ <;> simp [hi, piecewise_same] <;> linarith
  refine IsBigO.of_bound (2 ^ #S * M * (∏ _i ∈ S, (R / 2)⁻¹)) ?_
  filter_upwards [closedBall_mem_nhds (0 : ι → ℂ) (half_pos hR)] with x hx
  have hx' : x ∈ Set.univ.pi (fun _ : ι ↦ closedBall (0 : ℂ) (R / 2)) := by
    rw [closedBall_pi _ (half_pos hR).le] at hx
    exact hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  have key := Complex.norm_le_mul_prod_div_of_eq_zero (F := E) (T := fun _ : ι ↦ R / 2)
    (g := fun x : ι → ℂ ↦ boxDiff S (fun p : ι → ℂ ↦ g (p * x)) 0) (M := 2 ^ #S * M) S
    (fun _ _ ↦ half_pos hR) ?_ ?_ ?_ hx'
  · refine key.trans ?_
    rw [norm_pow, norm_norm, mul_assoc (2 ^ #S * M)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hM0)
    rw [← prod_const, ← prod_mul_distrib]
    gcongr with i
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)
  · simp only [boxDiff_eq_sum_smul ℂ]
    refine DifferentiableOn.fun_sum fun τ _ ↦ DifferentiableOn.const_smul ?_ _
    exact hd.comp (f := fun x : ι → ℂ ↦ τ.piecewise (1 : ι → ℂ) (S.piecewise 0 0) * x)
      (differentiableOn_id.const_mul _) (hsub τ)
  · intro y hy
    rw [boxDiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ τ ∈ S.powerset,
          ‖(-1 : ℤ) ^ #(S \ τ) • g (τ.piecewise (1 : ι → ℂ) (S.piecewise 0 0) * y)‖
        ≤ ∑ _τ ∈ S.powerset, M := sum_le_sum fun τ _ ↦ by
          rcases neg_one_pow_eq_or ℤ (#(S \ τ)) with h | h <;> rw [h] <;>
            simpa using hM _ (hsub τ y hy)
      _ = 2 ^ #S * M := by simp
  · intro y _ i hi hyi
    refine boxDiff_eq_zero_of_update hi fun τ _ ↦ ?_
    congr 1
    ext j
    obtain rfl | hj := eq_or_ne j i
    · simp [hyi]
    · simp [hj]

omit [DecidableEq ι] in
/-- **The lemma of Schwarz for a function which vanishes at the points of small support** (Core, the
proof of `lem:term-pieces`(iii)): let `g` be holomorphic on the polydisc of the radius `R`, bounded
by `M`, and zero at the points with fewer than `m` coordinates different from zero.  Then
`‖g x‖ ≤ M (‖x‖ / R)^m`.  The coefficient of a monomial with fewer than `m` variables vanishes, so
`g` vanishes at `0` to the order `m`. -/
theorem norm_le_mul_div_pow_of_support_card (hd : DifferentiableOn ℂ g (ball 0 R))
    (hM : ∀ x ∈ ball (0 : ι → ℂ) R, ‖g x‖ ≤ M)
    (h0 : ∀ x ∈ ball (0 : ι → ℂ) R, #{i | x i ≠ 0} < m → g x = 0) {x : ι → ℂ}
    (hx : x ∈ ball (0 : ι → ℂ) R) : ‖g x‖ ≤ M * (‖x‖ / R) ^ m := by
  classical
  obtain _ | n := m
  · simpa using hM x hx
  have hR : 0 < R := (norm_nonneg x).trans_lt (mem_ball_zero_iff.1 hx)
  have hg0 : g 0 = 0 := h0 0 (mem_ball_self hR) (by simp)
  have hO : g =O[𝓝 0] fun x ↦ ‖x‖ ^ (n + 1) := by
    have hsum : g = fun x ↦ ∑ S : Finset ι, boxDiff S (fun p : ι → ℂ ↦ g (p * x)) 0 := by
      ext x
      simpa using apply_piecewise_one_eq_sum_boxDiff univ fun p : ι → ℂ ↦ g (p * x)
    rw [hsum]
    refine IsBigO.fun_sum fun S _ ↦ ?_
    by_cases hS : #S < n + 1
    · refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [ball_mem_nhds (0 : ι → ℂ) hR] with y hy
      refine (sum_eq_zero fun τ hτ ↦ ?_).symm
      beta_reduce
      rw [h0, smul_zero]
      · rw [mem_ball_zero_iff, pi_norm_lt_iff hR] at hy ⊢
        intro i
        by_cases hi : i ∈ τ <;> simp [hi, hy i, hR, piecewise_same]
      · refine (card_le_card fun i hi ↦ ?_).trans_lt hS
        by_contra hiS
        have : i ∉ τ := fun h ↦ hiS (mem_powerset.1 hτ h)
        simp [this, piecewise_same] at hi
    · refine (isBigO_boxDiff_mul S hR hd hM).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [closedBall_mem_nhds (0 : ι → ℂ) one_pos] with y hy
      rw [norm_pow, norm_pow, norm_norm, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg y) (by simpa using hy) (by omega)
  have key := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := n) hd
    (R₂ := M) (fun y hy ↦ by simpa [hg0] using hM y hy) ?_ hx
  · simpa [hg0] using key
  · simp only [hg0, sub_zero]
    exact hO.trans_isLittleO <| (isLittleO_pow_pow (𝕜 := ℝ) n.lt_succ_self).comp_tendsto
      (tendsto_norm_zero (E := ι → ℂ))

end Schwarz

/-! ### Functions which read the reached parameters -/

section Reached

variable {F : Type*} {ρ ρ' : Finset ι → Finset ι} {S₀ S T A N σ : Finset ι} {r : ℝ}
  {f : (ι → ℂ) → F}

/-- `f` reads, at the parameters of the open polydisc of the radius `r` which vanish outside a set
`S ⊆ S₀`, only the parameters of `ρ S`. -/
def DependsOnReached (ρ : Finset ι → Finset ι) (S₀ : Finset ι) (r : ℝ) (f : (ι → ℂ) → F) : Prop :=
  ∀ S ⊆ S₀, ∀ p : ι → ℂ, (∀ i, ‖p i‖ < r) → (∀ i ∉ S, p i = 0) → f p = f ((ρ S).piecewise p 0)

/-- A function which reads the parameters of `ρ S` only and those of `ρ' S` only reads those of
`ρ S ∩ ρ' S` only. -/
theorem DependsOnReached.inter (h : DependsOnReached ρ S₀ r f) (h' : DependsOnReached ρ' S₀ r f)
    (hr : 0 < r) : DependsOnReached (fun S ↦ ρ S ∩ ρ' S) S₀ r f := fun S hS p hp hpS ↦ by
  rw [h S hS p hp hpS, h' S hS]
  · congr 1
    ext i
    by_cases hi : i ∈ ρ S <;> by_cases hi' : i ∈ ρ' S <;> simp [hi, hi']
  · intro i
    by_cases hi : i ∈ ρ S <;> simp [hi, hp i, hr]
  · intro i hi
    by_cases hi' : i ∈ ρ S <;> simp [hi', hpS i hi]

/-- A function which reads the parameters of `ρ S` only reads those of any larger `ρ' S` only. -/
theorem DependsOnReached.mono (h : DependsOnReached ρ S₀ r f) (hρ : ∀ S ⊆ S₀, ρ S ⊆ ρ' S)
    (hr : 0 < r) : DependsOnReached ρ' S₀ r f := fun S hS p hp hpS ↦ by
  rw [h S hS p hp hpS, h S hS ((ρ' S).piecewise p 0)]
  · congr 1
    ext i
    by_cases hi : i ∈ ρ S
    · simp [hi, hρ S hS hi]
    · simp [hi]
  · intro i
    by_cases hi : i ∈ ρ' S <;> simp [hi, hp i, hr]
  · intro i hi
    by_cases hi' : i ∈ ρ' S <;> simp [hi', hpS i hi]

/-- **The locality on the polydisc gives the locality on the unit box**: a function which reads, at
the complex parameters of a polydisc of a radius `r > 1`, only the components of the support which
meet `A` depends on the components touching `A` in the sense of `ParamExp.DependsOnTouching`. -/
theorem DependsOnReached.dependsOnTouching [Fintype ι] {Γ : SimpleGraph ι} (hr : 1 < r)
    (h : DependsOnReached (fun S ↦ Γ.touchingPart S A) univ r f) : DependsOnTouching Γ A f :=
  fun S p hp ↦ h S (subset_univ S) p
    ((pi_norm_lt_iff (one_pos.trans hr)).1 (mem_ball_zero_iff.1
      (unitBox_subset_ball hr (mem_ball_self (one_pos.trans hr)) hp))) hp.2

end Reached

/-! ### One expansion -/

section Outer

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ρ : Finset ι → Finset ι} {N T σ : Finset ι} {f g : (ι → ℂ) → E} {r F : ℝ} {m : ℕ} {z : ι → ℂ}

/-- **The coefficient of `σ` with the inner parameters equal to `z`** (Core, `def:term-pieces`). -/
def outerCoeff (N σ : Finset ι) (f : (ι → ℂ) → E) (z : ι → ℂ) : E :=
  coeff σ (fun s ↦ f (N.piecewise z s)) 0

/-- A point of the polydisc with the coordinates of another one in `N` lies in it. -/
theorem piecewise_mem_ball {p : ι → ℂ} (hz : z ∈ ball (0 : ι → ℂ) r)
    (hp : p ∈ ball (0 : ι → ℂ) r) : N.piecewise z p ∈ ball (0 : ι → ℂ) r := by
  have hr : 0 < r := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at *
  intro i
  by_cases hi : i ∈ N <;> simp [hi, hz i, hp i]

omit [DecidableEq ι] in
/-- The parameters one lie in the open polydisc of a radius `r > 1`. -/
theorem one_mem_ball (hr : 1 < r) : (1 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff (one_pos.trans hr)]
  exact fun _ ↦ by simpa using hr

omit [DecidableEq ι] in
/-- The unit box at the base point `0` lies in the open polydisc of a radius `r > 1`. -/
theorem unitBox_zero_subset_ball (hr : 1 < r) : unitBox σ (0 : ι → ℂ) ⊆ ball 0 r :=
  unitBox_subset_ball hr (mem_ball_self (one_pos.trans hr))

/-- The function of the outer parameters at fixed inner ones is analytic. -/
theorem analyticOnNhd_comp_piecewise_ball (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hz : z ∈ ball (0 : ι → ℂ) r) :
    AnalyticOnNhd ℂ (fun s ↦ f (N.piecewise z s)) (ball 0 r) := fun _ hp ↦
  AnalyticAt.comp (g := f) (f := fun s ↦ N.piecewise z s) (hf _ (piecewise_mem_ball hz hp))
    (analyticAt_const.finsetPiecewise analyticAt_id)

variable [CompleteSpace E]

/-- The coefficient reads the function at the parameters which vanish outside `σ ∪ N`. -/
theorem outerCoeff_congr (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (hz : z ∈ ball (0 : ι → ℂ) r)
    (h : ∀ p ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ ∪ N, p i = 0) → f p = g p) :
    outerCoeff N σ f z = outerCoeff N σ g z := by
  refine coeff_congr_of_eqOn
    ((analyticOnNhd_comp_piecewise_ball hf hz).mono (unitBox_zero_subset_ball hr))
    ((analyticOnNhd_comp_piecewise_ball hg hz).mono (unitBox_zero_subset_ball hr)) fun p hp ↦ ?_
  refine h _ (piecewise_mem_ball hz (unitBox_zero_subset_ball hr hp)) fun i hi ↦ ?_
  rw [mem_union, not_or] at hi
  simpa [hi.2] using hp.2 i hi.1

/-- The coefficient is analytic in the inner parameters and in further variables. -/
theorem analyticOnNhd_outerCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {U : Set X}
    {f : X → (ι → ℂ) → E} {z : X → ι → ℂ} (hr : 1 < r) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ (fun x : X × (ι → ℂ) ↦ f x.1 x.2) (U ×ˢ ball 0 r))
    (hz : AnalyticOnNhd ℂ z U) (hzU : ∀ x ∈ U, z x ∈ ball (0 : ι → ℂ) r) :
    AnalyticOnNhd ℂ (fun x ↦ outerCoeff N σ (f x) (z x)) U := by
  have key (τ : Finset ι) (hτ : τ ⊆ σ) : AnalyticOnNhd ℂ
      (fun x ↦ f x (N.piecewise (z x) (τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 0)))) U :=
    fun x hx ↦ AnalyticAt.comp (g := fun y : X × (ι → ℂ) ↦ f y.1 y.2)
      (f := fun x ↦ (x, N.piecewise (z x) (τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 0))))
      (hf _ ⟨hx, piecewise_mem_ball (hzU x hx)
        (unitBox_zero_subset_ball hr (piecewise_mem_unitBox hτ 0))⟩)
      (analyticAt_id.prod ((hz x hx).finsetPiecewise analyticAt_const))
  have hslice (x) (hx : x ∈ U) : AnalyticOnNhd ℂ (f x) (ball 0 r) := fun p hp ↦
    AnalyticAt.comp (g := fun y : X × (ι → ℂ) ↦ f y.1 y.2) (f := fun p ↦ (x, p))
      (hf _ ⟨hx, hp⟩) (analyticAt_const.prod analyticAt_id)
  refine AnalyticOnNhd.congr (f := fun x ↦ ∑ τ ∈ σ.powerset, (-1 : ℂ) ^ #(σ \ τ) •
      f x (N.piecewise (z x) (τ.piecewise (1 : ι → ℂ) (σ.piecewise 0 0)))) hU ?_ fun x hx ↦ ?_
  · exact Finset.analyticOnNhd_fun_sum _ fun τ hτ ↦
      analyticOnNhd_const.smul (key τ (mem_powerset.1 hτ))
  · rw [outerCoeff, coeff_eq_boxDiff ((analyticOnNhd_comp_piecewise_ball (hslice x hx)
      (hzU x hx)).mono (unitBox_zero_subset_ball hr)), boxDiff_eq_sum_smul ℂ]
/-- **A coefficient vanishes if some outer parameter is not reached** (Core, `lem:term-pieces`(ii)),
at the inner parameters which vanish outside `T`. -/
theorem outerCoeff_eq_zero (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hdep : DependsOnReached ρ (σ ∪ N) r f) (hTN : T ⊆ N)
    (hT : ¬σ ⊆ ρ (σ ∪ T)) (hz : z ∈ ball (0 : ι → ℂ) r) (hzT : ∀ i ∈ N, i ∉ T → z i = 0) :
    outerCoeff N σ f z = 0 := by
  have hr0 : 0 < r := one_pos.trans hr
  obtain ⟨Δ, hΔ, hΔρ⟩ := not_subset.1 hT
  refine coeff_eq_zero_of_update hΔ
    ((analyticOnNhd_comp_piecewise_ball hf hz).mono (unitBox_zero_subset_ball hr)) fun p hp ↦ ?_
  have key (t : ℂ) (ht : ‖t‖ < r) : f (N.piecewise z (update p Δ t)) =
      f ((ρ (σ ∪ T)).piecewise (N.piecewise z p) 0) := by
    have hp' := unitBox_zero_subset_ball hr hp
    rw [hdep (σ ∪ T) (union_subset_union_right hTN)]
    · congr 1
      ext i
      by_cases hi : i ∈ ρ (σ ∪ T)
      · by_cases hiN : i ∈ N <;> simp [hi, hiN, ne_of_mem_of_not_mem hi hΔρ]
      · simp [hi]
    · rw [mem_ball_zero_iff, pi_norm_lt_iff hr0] at hz hp'
      intro i
      by_cases hi : i ∈ N
      · simp [hi, hz i]
      · obtain rfl | hiΔ := eq_or_ne i Δ
        · simp [hi, ht]
        · simp [hi, hiΔ, hp' i]
    · intro i hi
      rw [mem_union, not_or] at hi
      by_cases hiN : i ∈ N
      · simp [hiN, hzT i hiN hi.2]
      · simp [hiN, (ne_of_mem_of_not_mem hΔ hi.1).symm, hp.2 i hi.1]
  rw [key 1 (by simpa using hr), key 0 (by simpa using hr0)]

/-- **The bound of a coefficient with inner parameters** (Core, `lem:term-pieces`(iii), the outer
parameters). -/
theorem norm_outerCoeff_le_div_pow (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hF : ∀ p ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ ∪ N, p i = 0) → ‖f p‖ ≤ F)
    (hz : z ∈ ball (0 : ι → ℂ) r) : ‖outerCoeff N σ f z‖ ≤ F / (r - 1) ^ #σ := by
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := mem_ball_self (one_pos.trans hr)
  have ha := analyticOnNhd_comp_piecewise_ball (N := N) hf hz
  rw [outerCoeff, ← coeff_comp_piecewise (ha.mono (unitBox_zero_subset_ball hr))]
  refine norm_coeff_le_div_pow_of_ball σ hr (fun p hp ↦ ?_) (fun p hp ↦ ?_) h0
  · exact AnalyticAt.comp (g := fun s ↦ f (N.piecewise z s)) (f := fun s ↦ σ.piecewise s 0)
      (ha _ (piecewise_mem_ball hp h0)) (analyticAt_id.finsetPiecewise analyticAt_const)
  · refine hF _ (piecewise_mem_ball hz (piecewise_mem_ball hp h0)) fun i hi ↦ ?_
    rw [mem_union, not_or] at hi
    simp [hi.1, hi.2]

/-- **The bound of one expansion** (Core, `lem:term-pieces`(iii)). -/
theorem norm_outerCoeff_one_le (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hF : ∀ p ∈ ball (0 : ι → ℂ) r, (∀ i ∉ σ ∪ N, p i = 0) → ‖f p‖ ≤ F)
    (hdep : DependsOnReached ρ (σ ∪ N) r f)
    (hm : ∀ T ⊆ N, σ ⊆ ρ (σ ∪ T) → m ≤ #T) :
    ‖outerCoeff N σ f 1‖ ≤ F / ((r - 1) ^ #σ * r ^ m) := by
  have hr0 : 0 < r := one_pos.trans hr
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 (mem_ball_self hr0) fun _ _ ↦ rfl)
  have han : AnalyticOnNhd ℂ (fun z ↦ outerCoeff N σ f z) (ball 0 r) :=
    analyticOnNhd_outerCoeff (f := fun _ ↦ f) hr
      isOpen_ball (fun x hx ↦ AnalyticAt.comp (g := f) (f := Prod.snd) (hf _ hx.2) analyticAt_snd)
      analyticOnNhd_id fun _ h ↦ h
  have key := norm_le_mul_div_pow_of_support_card (m := m) han.differentiableOn
    (fun z hz ↦ norm_outerCoeff_le_div_pow hr hf hF hz) (fun z hz hcard ↦ ?_) (one_mem_ball hr)
  · refine key.trans ?_
    have h1 : ‖(1 : ι → ℂ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
    have hr1 : 0 < r - 1 := sub_pos.2 hr
    rw [div_mul_eq_div_mul_one_div, one_div, ← inv_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity)
    rw [← one_div]
    gcongr
  · refine outerCoeff_eq_zero (T := N.filter fun i ↦ z i ≠ 0) hr hf hdep (filter_subset _ _)
      (fun h ↦ ?_) hz fun i hi hiT ↦ by simpa [hi] using hiT
    refine (hm _ (filter_subset _ _) h).not_gt (lt_of_le_of_lt (card_le_card ?_) hcard)
    exact filter_subset_filter _ (subset_univ N)

/-- **A coefficient with inner parameters equal to one is a sum over the sets of inner cubes** of
the coefficients of the full expansion (Core, `def:term-pieces`: "sum the elementary differences
over all choices of inner cubes before taking a bound"). -/
theorem outerCoeff_one_eq_sum (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hσ : Disjoint σ N) :
    outerCoeff N σ f 1 = ∑ T ∈ N.powerset, coeff (σ ∪ T) f 0 := by
  rw [outerCoeff, coeff_eq_boxDiff ((analyticOnNhd_comp_piecewise_ball hf (one_mem_ball hr)).mono
    (unitBox_zero_subset_ball hr)), boxDiff_piecewise_one_eq_sum hσ]
  exact sum_congr rfl fun T _ ↦
    (coeff_eq_boxDiff (hf.mono (unitBox_zero_subset_ball hr))).symm

/-- **The expansion in the outer parameters** (Core, `lem:term-pieces`(i), one expansion): the value
at the parameters one is the sum of the coefficients over the sets of outer parameters. -/
theorem apply_one_eq_sum_outerCoeff (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r)) :
    f 1 = ∑ σ ∈ Nᶜ.powerset, outerCoeff N σ f 1 := by
  have h1 := one_mem_ball (ι := ι) hr
  have ha := analyticOnNhd_comp_piecewise_ball (N := N) hf h1
  have h := apply_piecewise_one_eq_sum_boxDiff Nᶜ fun s ↦ f (N.piecewise 1 s)
  have h' : N.piecewise (1 : ι → ℂ) (Nᶜ.piecewise 1 0) = 1 := by
    ext i
    by_cases hi : i ∈ N <;> simp [hi]
  rw [h'] at h
  rw [h]
  exact sum_congr rfl fun σ _ ↦ (coeff_eq_boxDiff (ha.mono (unitBox_zero_subset_ball hr))).symm

end Outer

end CoreLean.ParamExp
