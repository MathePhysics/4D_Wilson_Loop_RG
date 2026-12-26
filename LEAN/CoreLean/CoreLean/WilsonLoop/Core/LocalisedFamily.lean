module

public import CoreLean.WilsonLoop.Core.ParameterCoefficientHolomorphy
public import CoreLean.WilsonLoop.Core.ParameterLocalisation

/-!
# Sums of local functions of a field with parameters, localised about their centres

The Balaban Core writes a function of the fluctuation field `A` as a sum `Σ_k g_k(A)` of
functions of `A` and of the field with parameters, one for each cube `□` of the step, and
localises each about its centre `Y_c(□)` by `eq:parameter-localisation`; collecting the terms of
each union `Y` of cubes gives a sum `Σ_Y F_Y(A)` of local functions (the proof of
`lem:remainder-local`, the terms `f_{□,Y}`).  This file does this for any finite family of
functions `g_k(A; s)` of a field `A` in a set `U` and of parameters `s ∈ ℂ^ι` indexed by the
vertices of a graph `Γ`, each local about a centre `D_k` (`ParamExp.IsLocalAbout`), holomorphic in
`s` on a polydisc of radius `r > 1` and in `A ∈ U`.

## Main definitions

* `ParamExp.IsLocalisedFamily Γ D g U r`: each `g_k(A; ·)` is local about `D_k` and holomorphic
  on the polydisc of radius `r`, and each `g_k(·; s)` is holomorphic on `U`.
* `ParamExp.localisedTerm Γ D g Y A`: the term `Σ_k g_{k, Y}(A)` of the set `Y`, the sum of the
  coefficients `g_k(A)_{Y \ D_k}` over the `k` whose centre lies in `Y` and meets every component
  of `Y`.

## Main statements

* `ParamExp.IsLocalisedFamily.sum_localisedTerm`: `Σ_Y F_Y(A) = Σ_k g_k(A; 1)`;
  `ParamExp.IsLocalisedFamily.sum_localisedTerm_connected`: the same sum over the connected `Y`
  for connected centres.
* `ParamExp.IsLocalisedFamily.analyticOnNhd_localisedTerm`: `F_Y` is holomorphic on `U`.
* `ParamExp.IsLocalisedFamily.norm_localisedTerm_le`: for `g_k` bounded by `C_k` on the polydisc
  of radius `e^{κ₁}`, `|F_Y(A)| ≤ Σ_{k : D_k ⊆ Y} C_k e^{-(κ₁ - 1)#(Y \ D_k)}`.
* `ParamExp.IsLocalisedFamily.norm_localisedTerm_le_of_card`: with at most `a` vertices in each
  centre and at most `c #Y` centres in `Y`, `|F_Y(A)| ≤ c C e^{a κ₁} e^{-(κ₁ - 2) #Y}`.
* `ParamExp.IsLocalisedFamily.localisedTerm_congr`: `F_Y(A)` reads `g_k(A; ·)` on the boxes of
  the sets `Y \ D_k` only; with the locality of the field with parameters
  (`prop:parameter-field`(iv)) it depends on `A` in `Y` only.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `eq:parameter-localisation`, the proof
  of `lem:remainder-local` ("The parameters", "The terms", (iii)).
-/

@[expose] public section

open Function Finset Metric

noncomputable section

/-- **`y e^{-(κ₁ - 1)(y - a)} ≤ e^{a κ₁} e^{-(κ₁ - 2) y}`** for `a ≥ 0`, from `y e^{-y} ≤ 1`: the
arithmetic of the bound of the localised terms in the proof of Balaban Core `lem:remainder-local`
(iii), where the number of centres in `Y` is at most a multiple of `#Y` and each centre has at most
`a` cubes. -/
theorem Real.mul_exp_neg_mul_sub_le (y : ℝ) {a κ₁ : ℝ} (ha : 0 ≤ a) :
    y * Real.exp (-(κ₁ - 1) * (y - a)) ≤ Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * y)) := by
  have hy : y * Real.exp (-y) ≤ 1 :=
    calc y * Real.exp (-y) ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp y)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc y * Real.exp (-(κ₁ - 1) * (y - a)) =
        y * Real.exp (-y) * (Real.exp (a * (κ₁ - 1)) * Real.exp (-((κ₁ - 2) * y))) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ 1 * (Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * y))) := by
        gcongr
        nlinarith
    _ = _ := one_mul _

namespace CoreLean.ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : SimpleGraph ι} {K : Type*} [Fintype K]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {D : K → Finset ι} {g : K → X → (ι → ℂ) → E} {U : Set X}
  {r : ℝ}

variable (Γ) in
/-- **A family of functions of a field and of the parameters, localised about their centres**
(Balaban Core, the proof of `lem:remainder-local`, "The parameters"): for every `k` and every field
`A ∈ U`, `g_k(A; ·)` is local about the centre `D_k` (`ParamExp.IsLocalAbout`) and holomorphic on
the open polydisc of radius `r`, and at every point `s` of the polydisc `g_k(·; s)` is holomorphic
on `U`.  In the Core, `k` runs over the cubes `□` of the step, `D_k = Y_c(□)`, and
`g_k(A; s) = f_□(s; A)` is the action of the cube at the field with parameters. -/
structure IsLocalisedFamily (D : K → Finset ι) (g : K → X → (ι → ℂ) → E) (U : Set X) (r : ℝ) :
    Prop where
  /-- Each function is local about its centre. -/
  isLocalAbout : ∀ k, ∀ A ∈ U, IsLocalAbout Γ (D k) (g k A)
  /-- Each function is holomorphic in the parameters on the polydisc. -/
  analyticOnNhd_params : ∀ k, ∀ A ∈ U, AnalyticOnNhd ℂ (g k A) (ball 0 r)
  /-- Each function is holomorphic in the field on `U`. -/
  analyticOnNhd_field : ∀ k, ∀ p ∈ ball (0 : ι → ℂ) r, AnalyticOnNhd ℂ (fun A ↦ g k A p) U

variable (Γ) in
/-- **The term of a set `Y` of the localised family** (Balaban Core, the proof of
`lem:remainder-local`, "The terms": `Σ_{□ : Y_c(□) ⊂ Y} f_{□,Y}`): the sum over the `k` whose
centre `D_k` lies in `Y` and meets every component of `Y` of the coefficient of
`lem:parameter-expansion` of `g_k(A; ·)` for the set `Y \ D_k` at the base point `0`, the term of
`Y` in `eq:parameter-localisation`. -/
def localisedTerm (D : K → Finset ι) (g : K → X → (ι → ℂ) → E) (Y : Finset ι) (A : X) : E :=
  ∑ k with D k ⊆ Y ∧ Γ.ComponentsMeet Y (D k), coeff (Y \ D k) (g k A) 0

namespace IsLocalisedFamily

/-- **The localised terms sum to the family at `s = 1`** (Balaban Core, the proof of
`lem:remainder-local`(i): "the sums over the cubes and the unions `Y₀` are finite"):
`Σ_Y F_Y(A) = Σ_k g_k(A; 1)`, by `eq:parameter-localisation` for each `k`. -/
theorem sum_localisedTerm (h : IsLocalisedFamily Γ D g U r) (hr : 1 < r) {A : X} (hA : A ∈ U) :
    ∑ Y, localisedTerm Γ D g Y A = ∑ k, g k A 1 := by
  simp only [localisedTerm, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [(h.isLocalAbout k A hA).apply_one_eq_sum_coeff hr (h.analyticOnNhd_params k A hA),
    sum_filter]

/-- **For connected centres the localised terms of the sets which are not connected vanish**, so
that `Σ_Y F_Y(A) = Σ_k g_k(A; 1)` is a sum over the connected sets `Y`, the domains of the
Core: a set which contains a connected centre meeting each of its components is connected
(`SimpleGraph.ComponentsMeet.connected_induce`). -/
theorem sum_localisedTerm_connected
    [DecidablePred fun Y : Finset ι ↦ (Γ.induce (Y : Set ι)).Connected]
    (h : IsLocalisedFamily Γ D g U r) (hr : 1 < r)
    (hD : ∀ k, (Γ.induce (D k : Set ι)).Connected) {A : X} (hA : A ∈ U) :
    ∑ Y with (Γ.induce ((Y : Finset ι) : Set ι)).Connected, localisedTerm Γ D g Y A =
      ∑ k, g k A 1 := by
  rw [← h.sum_localisedTerm hr hA]
  refine sum_filter_of_ne fun Y _ hY ↦ ?_
  obtain ⟨k, hk, -⟩ := exists_ne_zero_of_sum_ne_zero hY
  obtain ⟨hkY, hkm⟩ := (mem_filter.1 hk).2
  exact hkm.connected_induce (hD k) hkY

/-- **The localised terms are holomorphic in the field** on an open set `U` (Balaban Core, the
proof of `lem:remainder-local`: "Holomorphy and locality follow from the construction"), by the
analyticity of the coefficients in an outer variable (`ParamExp.analyticOnNhd_coeff`). -/
theorem analyticOnNhd_localisedTerm (h : IsLocalisedFamily Γ D g U r) (hU : IsOpen U)
    (hr : 1 < r) (Y : Finset ι) : AnalyticOnNhd ℂ (localisedTerm Γ D g Y) U := by
  have hbox (k : K) : unitBox (Y \ D k) 0 ⊆ ball (0 : ι → ℂ) r :=
    unitBox_subset_ball hr (mem_ball_self (by linarith))
  exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦ analyticOnNhd_coeff hU
    (fun A hA ↦ (h.analyticOnNhd_params k A hA).mono (hbox k))
    fun p hp ↦ h.analyticOnNhd_field k p (hbox k hp)

/-- **The bound of the localised terms** (Balaban Core, `eq:parameter-localisation` and the proof
of `lem:remainder-local`(iii)): if each `g_k(A; ·)` is bounded by `C_k` on the polydisc of radius
`e^{κ₁}`, `κ₁ ≥ 1`, then `|F_Y(A)| ≤ Σ_{k : D_k ⊆ Y} C_k e^{-(κ₁ - 1)#(Y \ D_k)}`. -/
theorem norm_localisedTerm_le {κ₁ : ℝ} (h : IsLocalisedFamily Γ D g U (Real.exp κ₁))
    (hκ : 1 ≤ κ₁) {C : K → ℝ} {A : X} (hA : A ∈ U)
    (hC : ∀ k, ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖g k A p‖ ≤ C k) (Y : Finset ι) :
    ‖localisedTerm Γ D g Y A‖ ≤
      ∑ k with D k ⊆ Y, C k * Real.exp (-(κ₁ - 1) * #(Y \ D k)) := by
  have h0 : (0 : ι → ℂ) ∈ ball (0 : ι → ℂ) (Real.exp κ₁) := mem_ball_self (Real.exp_pos κ₁)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦
    norm_coeff_le_of_ball _ hκ (h.analyticOnNhd_params k A hA) (hC k) h0).trans
    (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ ↦ And.left)
      fun k _ _ ↦ mul_nonneg ((norm_nonneg _).trans (hC k 0 h0)) (Real.exp_pos _).le))

/-- **The bound of the localised terms by the size of `Y`** (Balaban Core, the proof of
`lem:remainder-local`(iii)): if each `g_k(A; ·)` is bounded by `C` on the polydisc of radius
`e^{κ₁}`, `κ₁ ≥ 1`, every centre has at most `a` vertices and at most `c #Y` centres lie in `Y`,
then `|F_Y(A)| ≤ c C e^{a κ₁} e^{-(κ₁ - 2) #Y}`.  In the Core the centres `Y_c(□)` have at most `4⁴`
cubes and each cube of `Y` lies in at most `2⁴` of them. -/
theorem norm_localisedTerm_le_of_card {κ₁ : ℝ} (h : IsLocalisedFamily Γ D g U (Real.exp κ₁))
    (hκ : 1 ≤ κ₁) {C : ℝ} (hC0 : 0 ≤ C) {A : X} (hA : A ∈ U)
    (hC : ∀ k, ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ₁), ‖g k A p‖ ≤ C) {a c : ℕ}
    (hcard : ∀ k, #(D k) ≤ a) {Y : Finset ι} (hcount : #{k | D k ⊆ Y} ≤ c * #Y) :
    ‖localisedTerm Γ D g Y A‖ ≤ c * C * Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * #Y)) := by
  have hterm (k) (_ : k ∈ ({k | D k ⊆ Y} : Finset K)) :
      C * Real.exp (-(κ₁ - 1) * #(Y \ D k)) ≤ C * Real.exp (-(κ₁ - 1) * (#Y - a)) := by
    have hc : (#Y : ℝ) ≤ #(Y \ D k) + a := by
      exact_mod_cast card_le_card_sdiff_add_card.trans (by gcongr; exact hcard k)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC0
  calc ‖localisedTerm Γ D g Y A‖
      ≤ #{k | D k ⊆ Y} • (C * Real.exp (-(κ₁ - 1) * (#Y - a))) :=
        (h.norm_localisedTerm_le hκ hA hC Y).trans (sum_le_card_nsmul _ _ _ hterm)
    _ ≤ (c * #Y) • (C * Real.exp (-(κ₁ - 1) * (#Y - a))) :=
        nsmul_le_nsmul_left (by positivity) hcount
    _ = c * C * (#Y * Real.exp (-(κ₁ - 1) * (#Y - a))) := by
        rw [nsmul_eq_mul]
        push_cast
        ring
    _ ≤ c * C * (Real.exp (a * κ₁) * Real.exp (-((κ₁ - 2) * #Y))) :=
        mul_le_mul_of_nonneg_left (Real.mul_exp_neg_mul_sub_le _ (Nat.cast_nonneg a))
          (by positivity)
    _ = _ := by ring

/-- **The localised term of `Y` reads each `g_k(A; ·)` on the box of `Y \ D_k` only**
(`ParamExp.coeff_congr_of_eqOn`): two fields of `U` at which the functions of the family agree on
these boxes have the same term.  With the locality of the field with parameters
(`prop:parameter-field`(iv)) this is the Core's "`f_{□,Y}` depends on `A` on `Y` only". -/
theorem localisedTerm_congr (h : IsLocalisedFamily Γ D g U r) (hr : 1 < r) {A A' : X}
    (hA : A ∈ U) (hA' : A' ∈ U) {Y : Finset ι}
    (hAA' : ∀ k, D k ⊆ Y → ∀ p ∈ unitBox (Y \ D k) 0, g k A p = g k A' p) :
    localisedTerm Γ D g Y A = localisedTerm Γ D g Y A' := by
  have hbox (k : K) : unitBox (Y \ D k) 0 ⊆ ball (0 : ι → ℂ) r :=
    unitBox_subset_ball hr (mem_ball_self (by linarith))
  refine sum_congr rfl fun k hk ↦ coeff_congr_of_eqOn
    ((h.analyticOnNhd_params k A hA).mono (hbox k))
    ((h.analyticOnNhd_params k A' hA').mono (hbox k)) fun p hp ↦ hAA' k (mem_filter.1 hk).2.1 p hp

end IsLocalisedFamily

end CoreLean.ParamExp
