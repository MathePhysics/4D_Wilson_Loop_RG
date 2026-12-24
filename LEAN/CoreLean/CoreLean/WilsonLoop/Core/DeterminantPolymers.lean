module

public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.Core.ParameterCoefficient

@[expose] public section

/-!
# A sum over the bonds as a sum over polymers — `lem:determinant-polymers`, `eq:determinant-term`

The Core's `lem:determinant-polymers` (`Continuum Limit Drafts/BALABAN_CORE.tex`) writes the trace
of the logarithm of the form `Γ` of a step as a sum over the polymers of `π_{n+1}`.  The trace is a
sum over the bonds `b ∈ S` of the traces `𝗅_b(1, …, 1)` of the diagonal entries of the operator
with parameters `ℒ_b(s)` of the family of the logarithm (`lem:logarithm-walks`); each `𝗅_b` is a
function of the parameters `s(Δ)` of the cubes `Δ` of `π_{n+1}` other than the cube `𝗄_b` of the
first end of `b`, which the expansion in parameters (`lem:parameter-expansion`) writes as the sum
of its coefficients `𝗅_{b,σ}`; the term of a polymer `X` collects the coefficients with
`X = 𝗄_b ∪ ⋃σ` (`eq:determinant-term`):
`𝖤^d(X) = -½ Σ_{b ∈ S, 𝗄_b ⊆ X} 𝗅_{b, σ(X, b)}`, `σ(X, b)` the cubes of `X` other than `𝗄_b`.

This file states the lemma for any functions `𝗅_b`, a finite set `S` of bonds of any type `β`, the
cube `𝗄_b` of each bond, and any finite type `ι` of cubes: the identity, the bound and (for the
cubes of a grid) the vanishing off the polymers depend on the functions only through the
expansion in parameters.  The functions of the step, formed from the walk family of the logarithm,
are in `Core/DeterminantPolymerTerms.lean`.

## Main definitions

* `CoreLean.WilsonLoop.determinantCoeff S k l X b`: the coefficient `𝗅_{b, σ(X, b)}`, the
  coefficient of `σ(X, b) = X \ {𝗄_b}` of `𝗅_b` read on the parameters of `σ(X, b)`.
* `CoreLean.WilsonLoop.determinantTerm S k l X`: `𝖤^d(X)` of `eq:determinant-term`.
* `CoreLean.WilsonLoop.IsBondComponentLocal`: `𝗅_b`, at parameters which vanish outside `σ`, reads
  only the parameters of the cubes of the component of `𝗄_b` in `𝗄_b ∪ ⋃σ` (the proof of (i)).

## Main statements

* `CoreLean.WilsonLoop.sum_determinantTerm`: **`lem:determinant-polymers`(iii), the sum**: for
  functions holomorphic on a polydisc of a radius `r > 1`, `Σ_X 𝖤^d(X) = -½ Σ_{b ∈ S} 𝗅_b(1)`, the
  parameter of `𝗄_b` set to `0` (`sum_determinantTerm_of_dependsOn` for functions which do not read
  it, at `s = (1, …, 1)`).
* `CoreLean.WilsonLoop.norm_determinantTerm_le`, `norm_determinantTerm_le_of_card_le`:
  **`lem:determinant-polymers`(ii), the bound** `eq:determinant-term-bound`.
* `CoreLean.WilsonLoop.determinantTerm_eq_zero_of_not_isConn`,
  `CoreLean.WilsonLoop.determinantTerm_eq_zero_of_forall_ne`, `isConn_of_determinantTerm_ne_zero`:
  **`lem:determinant-polymers`(i)**: `𝖤^d(X) = 0` unless `X` is a polymer containing a cube `𝗄_b`;
  `sum_domains_determinantTerm`, `sum_determinantTerm_domains`: the sum of (iii) over the polymers
  only.

## Implementation notes

* **The coefficients are read on the slice of `σ(X, b)`**: `ParamExp.coeff` is formed from
  derivatives, which read a function near the box of `σ`, while the Core forms `𝗅_{b,σ}` from the
  values of `𝗅_b` at the parameters which vanish outside `σ` (`lem:parameter-expansion`), where its
  function is defined when the quadruple is given on `X` only (`lem:determinant-polymers`(ii)).  So
  `determinantCoeff` is the coefficient of `s ↦ 𝗅_b(σ.piecewise s 0)`, as for the activities of the
  case (b) (`activityRestrict`, `Core/ActivityRestrict.lean`).  For a function holomorphic on the
  whole polydisc it is the coefficient of `𝗅_b` (`determinantCoeff_eq_coeff`).
* **All the parameters are variables.**  The Core's `𝗅_b` is a function on `ℂ^{σ₀(b)}`, without the
  parameter of `𝗄_b`; here it is a function on `ℂ^ι`, and the identity (iii) evaluates it with the
  parameter of `𝗄_b` set to `0`, which a function on `ℂ^{σ₀(b)}` does not read.
* The sum of (iii) runs over all the unions `X` of cubes; by (i) only the polymers contribute.

## References

* Core, `lem:determinant-polymers`, `eq:determinant-term`, `eq:determinant-term-bound`,
  `lem:parameter-expansion`, `eq:parameter-expansion`.
-/

open Finset Metric Function

noncomputable section

namespace CoreLean.WilsonLoop

section General

variable {β ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Finset β) (k : β → ι) (l : β → (ι → ℂ) → E)

/-- **The coefficient `𝗅_{b, σ(X, b)}`** (Core, `eq:determinant-term`): the coefficient of
`eq:parameter-expansion` (`ParamExp.coeff`, at the base point `0`) of the cubes
`σ(X, b) = X \ {𝗄_b}` of the function `𝗅_b` read on the parameters of these cubes,
`s ↦ 𝗅_b(σ.piecewise s 0)` (see the module docstring). -/
def determinantCoeff (X : Finset ι) (b : β) : E :=
  ParamExp.coeff (X.erase (k b)) (fun s ↦ l b ((X.erase (k b)).piecewise s 0)) 0

/-- **`𝖤^d(X)`** (Core, `eq:determinant-term`): `-½ Σ_{b ∈ S, 𝗄_b ⊆ X} 𝗅_{b, σ(X, b)}`. -/
def determinantTerm (X : Finset ι) : E :=
  -(1 / 2 : ℂ) • ∑ b ∈ S with k b ∈ X, determinantCoeff k l X b

theorem determinantTerm_def (X : Finset ι) :
    determinantTerm S k l X = -(1 / 2 : ℂ) • ∑ b ∈ S with k b ∈ X, determinantCoeff k l X b :=
  rfl

variable {S k l}

/-- **`𝖤^d(X) = 0` if `X` contains no cube `𝗄_b`** (Core, `lem:determinant-polymers`(i), its last
part). -/
theorem determinantTerm_eq_zero_of_forall_ne {X : Finset ι} (h : ∀ b ∈ S, k b ∉ X) :
    determinantTerm S k l X = 0 := by
  rw [determinantTerm_def, filter_false_of_mem h, sum_empty, smul_zero]

@[simp]
theorem determinantTerm_empty : determinantTerm S k l ∅ = 0 :=
  determinantTerm_eq_zero_of_forall_ne fun _ _ ↦ notMem_empty _

variable [Fintype ι] [CompleteSpace E]

/-- **For a function holomorphic near the box of `σ(X, b)`, the coefficient `𝗅_{b, σ(X, b)}` is
the coefficient of the function** (`ParamExp.coeff_comp_piecewise`). -/
theorem determinantCoeff_eq_coeff {X : Finset ι} {b : β}
    (hl : AnalyticOnNhd ℂ (l b) (ParamExp.unitBox (X.erase (k b)) 0)) :
    determinantCoeff k l X b = ParamExp.coeff (X.erase (k b)) (l b) 0 :=
  ParamExp.coeff_comp_piecewise hl

/-- **The expansion of one function**: for `𝗅_b` holomorphic on the polydisc of a radius `r > 1`,
the sum of its coefficients `𝗅_{b, σ(X, b)}` over the unions `X ∋ 𝗄_b` is `𝗅_b` at the parameters
`1` outside `𝗄_b` and `0` at `𝗄_b` (`eq:parameter-expansion`, with `σ₀(b)` the cubes other than
`𝗄_b`). -/
theorem sum_determinantCoeff {r : ℝ} (hr : 1 < r) {b : β}
    (hl : AnalyticOnNhd ℂ (l b) (ball 0 r)) :
    ∑ X with k b ∈ X, determinantCoeff k l X b = l b (({k b}ᶜ : Finset ι).piecewise 1 0) := by
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) r := mem_ball_self (by linarith)
  have hbox : ∀ σ : Finset ι, AnalyticOnNhd ℂ (l b) (ParamExp.unitBox σ 0) := fun σ ↦
    hl.mono (ParamExp.unitBox_subset_ball hr h0)
  rw [ParamExp.expansion_coeff_of_ball _ hr _ hl 0 h0, piecewise_same]
  refine sum_nbij' (fun X ↦ X.erase (k b)) (fun σ ↦ insert (k b) σ) (fun X _ ↦ ?_)
    (fun σ _ ↦ by simp) (fun X hX ↦ insert_erase (mem_filter.1 hX).2)
    (fun σ hσ ↦ erase_insert fun h ↦ by simpa using mem_powerset.1 hσ h) fun X _ ↦
      determinantCoeff_eq_coeff (hbox _)
  simp only [mem_powerset]
  intro i hi
  simpa using (mem_erase.1 hi).1

/-- **`lem:determinant-polymers`(iii), the sum over the polymers** (Core, the proof of (iii):
"by `eq:parameter-expansion` for each `𝗅_b`, every pair `(b, σ)` being counted in exactly one
`X = 𝗄_b ∪ ⋃σ`"): for functions `𝗅_b` holomorphic on the polydisc of a radius `r > 1`,
`Σ_X 𝖤^d(X) = -½ Σ_{b ∈ S} 𝗅_b(1)`, the sum over all the unions `X` of cubes and `𝗅_b` taken at
the parameters `1` outside `𝗄_b` and `0` at `𝗄_b`. -/
theorem sum_determinantTerm {r : ℝ} (hr : 1 < r) (hl : ∀ b ∈ S, AnalyticOnNhd ℂ (l b) (ball 0 r)) :
    ∑ X, determinantTerm S k l X =
      -(1 / 2 : ℂ) • ∑ b ∈ S, l b (({k b}ᶜ : Finset ι).piecewise 1 0) := by
  simp_rw [determinantTerm_def, ← smul_sum]
  congr 1
  rw [sum_comm' (t' := S) (s' := fun b ↦ univ.filter (k b ∈ ·)) (by simp [and_comm])]
  exact sum_congr rfl fun b hb ↦ sum_determinantCoeff hr (hl b hb)

/-- **`lem:determinant-polymers`(iii), the sum, at `s = (1, …, 1)`**: for functions `𝗅_b`
holomorphic on the polydisc of a radius `r > 1` which do not read the parameter of `𝗄_b` (the
Core's functions on `ℂ^{σ₀(b)}`), `Σ_X 𝖤^d(X) = -½ Σ_{b ∈ S} 𝗅_b(1, …, 1)`. -/
theorem sum_determinantTerm_of_dependsOn {r : ℝ} (hr : 1 < r)
    (hl : ∀ b ∈ S, AnalyticOnNhd ℂ (l b) (ball 0 r))
    (hd : ∀ b ∈ S, DependsOn (l b) {k b}ᶜ) :
    ∑ X, determinantTerm S k l X = -(1 / 2 : ℂ) • ∑ b ∈ S, l b 1 := by
  rw [sum_determinantTerm hr hl]
  refine congrArg _ (sum_congr rfl fun b hb ↦ hd b hb fun i hi ↦ ?_)
  have : i ≠ k b := by simpa using hi
  simp [this]

/-- **`lem:determinant-polymers`(ii), the bound of a coefficient** (Core, the proof of (ii), by
`eq:parameter-expansion`): if `𝗅_b`, read on the parameters of `σ(X, b)`, is holomorphic and
bounded by `F` on the polydisc `|s(Δ)| < e^{κ₁}`, `κ₁ ≥ 1`, then
`|𝗅_{b, σ(X, b)}| ≤ F e^{-(κ₁ - 1)(#X - 1)}` for `𝗄_b ∈ X`. -/
theorem norm_determinantCoeff_le {κ₁ F : ℝ} (hκ : 1 ≤ κ₁) {X : Finset ι} {b : β} (hb : k b ∈ X)
    (hl : AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0)) (ball 0 (Real.exp κ₁)))
    (hF : ∀ s ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖l b ((X.erase (k b)).piecewise s 0)‖ ≤ F) :
    ‖determinantCoeff k l X b‖ ≤ F * Real.exp (-(κ₁ - 1) * ((#X - 1 : ℕ) : ℝ)) := by
  rw [← card_erase_of_mem hb]
  exact ParamExp.norm_coeff_le_of_ball _ hκ hl hF (mem_ball_self (Real.exp_pos κ₁))

/-- **`lem:determinant-polymers`(ii), the bound `eq:determinant-term-bound`, before the count of the
bonds**: if, for the bonds `b ∈ S` with `𝗄_b ∈ X`, `𝗅_b` read on the parameters of `σ(X, b)` is
holomorphic and bounded by `F` on the polydisc `|s(Δ)| < e^{κ₁}`, `κ₁ ≥ 1`, then
`|𝖤^d(X)| ≤ ½ #{b ∈ S, 𝗄_b ∈ X} F e^{-(κ₁ - 1)(#X - 1)}`. -/
theorem norm_determinantTerm_le {κ₁ F : ℝ} (hκ : 1 ≤ κ₁) {X : Finset ι}
    (hl : ∀ b ∈ S, k b ∈ X →
      AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0)) (ball 0 (Real.exp κ₁)))
    (hF : ∀ b ∈ S, k b ∈ X →
      ∀ s ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖l b ((X.erase (k b)).piecewise s 0)‖ ≤ F) :
    ‖determinantTerm S k l X‖ ≤
      1 / 2 * #{b ∈ S | k b ∈ X} * (F * Real.exp (-(κ₁ - 1) * ((#X - 1 : ℕ) : ℝ))) := by
  rw [determinantTerm_def, norm_smul, mul_assoc]
  have h2 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b hb ↦ ?_
  obtain ⟨hbS, hbX⟩ := mem_filter.1 hb
  exact norm_determinantCoeff_le hκ hbX (hl b hbS hbX) (hF b hbS hbX)

/-- **`lem:determinant-polymers`(ii), the bound `eq:determinant-term-bound`**: if every cube is the
cube `𝗄_b` of at most `m` bonds `b ∈ S` (the Core's `4(LM + 1)⁴`), and the functions are as in
`norm_determinantTerm_le` with `F ≥ 0`, then `|𝖤^d(X)| ≤ ½ m F e^{κ₁ - 1} #X e^{-(κ₁ - 1)#X}`. -/
theorem norm_determinantTerm_le_of_card_le {κ₁ F : ℝ} {m : ℕ} (hκ : 1 ≤ κ₁) (hF0 : 0 ≤ F)
    (hm : ∀ c, #{b ∈ S | k b = c} ≤ m) {X : Finset ι}
    (hl : ∀ b ∈ S, k b ∈ X →
      AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0)) (ball 0 (Real.exp κ₁)))
    (hF : ∀ b ∈ S, k b ∈ X →
      ∀ s ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖l b ((X.erase (k b)).piecewise s 0)‖ ≤ F) :
    ‖determinantTerm S k l X‖ ≤
      1 / 2 * m * F * Real.exp (κ₁ - 1) * #X * Real.exp (-(κ₁ - 1) * #X) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  refine (norm_determinantTerm_le hκ hl hF).trans ?_
  -- the count: `#{b ∈ S, 𝗄_b ∈ X} ≤ m #X`
  have hcard : (#{b ∈ S | k b ∈ X} : ℝ) ≤ m * #X := by
    have : #{b ∈ S | k b ∈ X} ≤ ∑ c ∈ X, #{b ∈ S | k b = c} :=
      calc #{b ∈ S | k b ∈ X} = ∑ c ∈ X, #{b ∈ {b ∈ S | k b ∈ X} | k b = c} :=
            card_eq_sum_card_fiberwise fun b hb ↦ (mem_filter.1 hb).2
        _ ≤ ∑ c ∈ X, #{b ∈ S | k b = c} := sum_le_sum fun c _ ↦ card_le_card fun b hb ↦ by
            simp only [mem_filter] at hb ⊢
            exact ⟨hb.1.1, hb.2⟩
    have h' := this.trans (sum_le_sum fun c (_ : c ∈ X) ↦ hm c)
    rw [sum_const, smul_eq_mul] at h'
    exact_mod_cast h'.trans (by rw [mul_comm])
  have hexp : Real.exp (-(κ₁ - 1) * ((#X - 1 : ℕ) : ℝ)) =
      Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * #X) := by
    rw [Nat.cast_sub (one_le_card.2 hX), ← Real.exp_add]
    ring_nf
  rw [hexp]
  have : 0 ≤ F * (Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * #X)) := by positivity
  calc 1 / 2 * (#{b ∈ S | k b ∈ X} : ℝ) * (F * (Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * #X)))
      ≤ 1 / 2 * (m * #X) * (F * (Real.exp (κ₁ - 1) * Real.exp (-(κ₁ - 1) * #X))) := by
        gcongr
    _ = _ := by ring

end General

/-! ### The vanishing off the polymers -/

section Polymers

variable {β E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {m : ℕ}
  [NeZero m] {S : Finset β} {k : β → Fin 4 → ZMod m} {l : β → ((Fin 4 → ZMod m) → ℂ) → E}

variable (S k l) in
/-- **`𝗅_b` reads only the parameters of the component of `𝗄_b`** (Core, the proof of
`lem:determinant-polymers`(i): "`𝗅_b(s)` depends on `s(Δ)` only for the cubes `Δ` of the connected
component of `𝗄_b ∪ ⋃σ` which contains `𝗄_b`", for `s` vanishing outside `σ`): for `b ∈ S`, at
parameters `p` which vanish outside `σ`, changing the parameter of a cube `Δ ∈ σ` outside the
component of `𝗄_b` in `𝗄_b ∪ ⋃σ` (`Cubes.component`, chains of cubes sharing walls) from `0` to `1`
does not change `𝗅_b`. -/
def IsBondComponentLocal : Prop :=
  ∀ b ∈ S, ∀ (σ : Finset (Fin 4 → ZMod m)) (p : (Fin 4 → ZMod m) → ℂ), (∀ Δ ∉ σ, p Δ = 0) →
    ∀ Δ ∈ σ, Δ ∉ Cubes.component (insert (k b) σ) (k b) →
      l b (update p Δ 1) = l b (update p Δ 0)

/-- **`lem:determinant-polymers`(i), the coefficient** (Core, the proof of (i), by the last
statement of `lem:parameter-expansion`): for functions which read only the parameters of the
component of `𝗄_b` (`IsBondComponentLocal`), `𝗅_{b, σ(X, b)} = 0` unless `X` is connected. -/
theorem determinantCoeff_eq_zero_of_not_isConn (hloc : IsBondComponentLocal S k l) {X b}
    (hbS : b ∈ S) (hbX : k b ∈ X)
    (hl : AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0))
      (ParamExp.unitBox (X.erase (k b)) 0))
    (hX : ¬Cubes.IsConn X) : determinantCoeff k l X b = 0 := by
  classical
  -- a cube of `X` outside the component of `𝗄_b`
  obtain ⟨Δ, hΔX, hΔ⟩ : ∃ Δ ∈ X, Δ ∉ Cubes.component X (k b) := by
    by_contra! h
    exact hX (Subset.antisymm (Cubes.component_subset X (k b)) h ▸ Cubes.isConn_component hbX)
  have hΔb : Δ ≠ k b := fun h ↦ hΔ (by rw [h]; exact Cubes.self_mem_component hbX)
  set σ := X.erase (k b)
  have hΔσ : Δ ∈ σ := mem_erase.2 ⟨hΔb, hΔX⟩
  have hins : insert (k b) σ = X := insert_erase hbX
  refine ParamExp.coeff_eq_zero_of_update hΔσ hl fun p _ ↦ ?_
  rw [← Finset.update_piecewise_of_mem (s := σ) (f := p) (g := 0) hΔσ,
    ← Finset.update_piecewise_of_mem (s := σ) (f := p) (g := 0) hΔσ]
  exact hloc b hbS σ (σ.piecewise p 0) (fun i hi ↦ by simp [hi]) Δ hΔσ (by rwa [hins])

/-- **`lem:determinant-polymers`(i)**: for functions which read only the parameters of the
component of `𝗄_b` (`IsBondComponentLocal`) and are holomorphic near the boxes of their
coefficients, `𝖤^d(X) = 0` unless `X` is connected (a polymer). -/
theorem determinantTerm_eq_zero_of_not_isConn (hloc : IsBondComponentLocal S k l) {X}
    (hl : ∀ b ∈ S, k b ∈ X → AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0))
      (ParamExp.unitBox (X.erase (k b)) 0))
    (hX : ¬Cubes.IsConn X) : determinantTerm S k l X = 0 := by
  rw [determinantTerm_def, sum_eq_zero fun b hb ↦ ?_, smul_zero]
  obtain ⟨hbS, hbX⟩ := mem_filter.1 hb
  exact determinantCoeff_eq_zero_of_not_isConn hloc hbS hbX (hl b hbS hbX) hX

/-- **`lem:determinant-polymers`(i), in the Core's form**: a union `X` with `𝖤^d(X) ≠ 0` is a
polymer which contains a cube `𝗄_b` of a bond `b ∈ S` (for `S = 𝖻^*(Λ)` a cube of `Λ`). -/
theorem isConn_of_determinantTerm_ne_zero (hloc : IsBondComponentLocal S k l) {X}
    (hl : ∀ b ∈ S, k b ∈ X → AnalyticOnNhd ℂ (fun s ↦ l b ((X.erase (k b)).piecewise s 0))
      (ParamExp.unitBox (X.erase (k b)) 0))
    (h : determinantTerm S k l X ≠ 0) : Cubes.IsConn X ∧ ∃ b ∈ S, k b ∈ X := by
  refine ⟨by_contra fun hX ↦ h (determinantTerm_eq_zero_of_not_isConn hloc hl hX), ?_⟩
  by_contra! hb
  exact h (determinantTerm_eq_zero_of_forall_ne hb)

/-- **Only the polymers contribute to the sum of (iii)** (Core, `lem:determinant-polymers`(i)): for
functions holomorphic on the polydisc of a radius `r > 1` which read only the parameters of the
component of `𝗄_b`, the sum of the terms `𝖤^d(X)` over the polymers `X` of the grid
(`Cubes.domains`) is their sum over all the unions of cubes. -/
theorem sum_domains_determinantTerm (hloc : IsBondComponentLocal S k l) {r : ℝ} (hr : 1 < r)
    (hl : ∀ b ∈ S, AnalyticOnNhd ℂ (l b) (ball 0 r)) :
    ∑ X ∈ Cubes.domains m, determinantTerm S k l X = ∑ X, determinantTerm S k l X := by
  refine sum_subset (subset_univ _) fun X _ hX ↦ determinantTerm_eq_zero_of_not_isConn hloc
    (fun b hb _ ↦ ?_) (by simpa using hX)
  have h0 : (0 : (Fin 4 → ZMod m) → ℂ) ∈ ball 0 r := mem_ball_self (by linarith)
  exact ParamExp.analyticOnNhd_comp_piecewise ((hl b hb).mono (ParamExp.unitBox_subset_ball hr h0))

/-- **`lem:determinant-polymers`(iii), the sum over the polymers**: for functions holomorphic on the
polydisc of a radius `r > 1` which read only the parameters of the component of `𝗄_b`,
`Σ_X 𝖤^d(X) = -½ Σ_{b ∈ S} 𝗅_b(1)` with the sum over the polymers `X` of the grid
(`Cubes.domains`). -/
theorem sum_determinantTerm_domains (hloc : IsBondComponentLocal S k l) {r : ℝ} (hr : 1 < r)
    (hl : ∀ b ∈ S, AnalyticOnNhd ℂ (l b) (ball 0 r)) :
    ∑ X ∈ Cubes.domains m, determinantTerm S k l X =
      -(1 / 2 : ℂ) • ∑ b ∈ S, l b (({k b}ᶜ : Finset _).piecewise 1 0) := by
  rw [sum_domains_determinantTerm hloc hr hl, sum_determinantTerm hr hl]

end Polymers

end CoreLean.WilsonLoop
