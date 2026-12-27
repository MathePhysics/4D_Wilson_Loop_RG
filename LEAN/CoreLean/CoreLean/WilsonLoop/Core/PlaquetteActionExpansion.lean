module

public import CoreLean.ActionCoefficientI
public import CoreLean.BlockHolonomies
public import CoreLean.CurrentPlaquettes
public import CoreLean.HessianBound
public import CoreLean.UnitLatticeIVLandau
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.WeightedActionGradient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm

/-!
# The expansion of the action of a moved plaquette in the units of a layer

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) expands in the steps (4), (5a) and (6) of the
proof of `prop:wilson-terms` the action of `e^{ia₀𝓗}U₀` with a weight of the plaquettes to the
second order in the form `𝓗`, about a gauge field `U₀` with small plaquettes.  A plaquette `p` of
the layer `j` has `|U₀(∂p) - 1| ≤ α (a₀/a_j)²`, and `𝓗` has `a_j‖𝓗‖, a_j²‖∇𝓗‖ ≤ ρ` at its corners.
All the errors are multiples of `(a₀/a_j)⁴`, so that they can be summed over the sites of the
layers.  This file proves the bounds of one plaquette, for any gauge field and any form, and the
sum.

## Main definitions

* `CoreLean.WilsonLoop.IsPlaquetteFormBound`: the bounds of a form at the corners of a plaquette.

## Main statements

* `CoreLean.WilsonLoop.fderiv_actionTerm_expMul_zero`: the derivative of the term of a plaquette at
  the form `0`, `a₀² tr (Im U(∂p) (D_U A)(p))`, and
  `CoreLean.WilsonLoop.norm_fderiv_actionTerm_expMul_zero_le`: **(P1)** of the Core.
* `CoreLean.WilsonLoop.norm_fderiv_actionTerm_expMul_le_of_small`: **(P2)** of the Core.
* `CoreLean.WilsonLoop.norm_hessTerm_le`: the part of the second derivative which vanishes at a flat
  plaquette (step (6)).
* `CoreLean.WilsonLoop.norm_actionTerm_expMul_sub_le`: the expansion to the second order (steps (4)
  and (6)); `CoreLean.WilsonLoop.norm_actionTerm_expMul_sub_le_of_sub`: the same with a form `K`
  near `𝓗` in the terms of the first and the second order (steps (5a) and (6)).
* `CoreLean.WilsonLoop.norm_plaquetteActionOn_expMul_sub_le`: the sum over the plaquettes of a
  support, with a weight.

## Implementation notes

* **The derivatives** are those of `X ↦ a((e^{ia₀X}U)(∂p))` on the space of forms.  In the notation
  of the Core `f'_p(0)` is the derivative at `0` in the direction `𝓗`, and `g'_p(0)` that at `F` in
  the direction `h`.
* **The constants.**  The Core has `30 ρ √𝗇 α` in (P1), under conditions on `α` and `ρ`.  The
  explicit derivative gives `2 ρ α` without them.  In (P2) it has `3 η`, here it is `η`; in step (6)
  it has `50 ρ² α`, here it is `16 ρ² α`.  The remainder `2 (512 ρ)³` of step (4) is that of the
  Core.
* **The condition `ρ ≤ 1/1024`** in the expansion.  The Core sums the Taylor coefficients from the
  third on to at most twice the first of them, which needs the radius `(512 ρ)⁻¹` of the disc to be
  at least two.
* **The remainder of the third order.**  Upstream's `actionTerm_expansion_le` gives the
  coefficients, with a remainder of the order `(a₀ρ/a_j)³`.  This is too large for the sum over the
  sites, and Cauchy's estimate on the disc improves it to `(a₀/a_j)⁴ρ³`.

## References

* Core, `prop:wilson-terms` (steps (4)--(6) of the proof), `cor:moved-plaquette`,
  `lem:product-plaquette`, `lem:norms`, `eq:hessian-form`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open MovedPlaquette LatticePaths Metric Finset

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds of a form at a plaquette** `p = p_{μν}(x)` in the units of a layer of the spacing
`a` (Core, `cor:moved-plaquette`, `prop:wilson-terms`): `a‖A‖ ≤ ρ` at the four bonds of `p`, and
`a²‖∇_U A‖ ≤ ρ` for the two differences which form `(D_U A)(p)`.  Here `η` is the fine spacing
`a₀`. -/
structure IsPlaquetteFormBound (U : Config N n) (A : Form1 N n) (η a ρ : ℝ) (μ ν : Fin 4)
    (x : Site n) : Prop where
  /-- The value at the first bond, from `x` in the direction `μ`. -/
  fst : a * ‖A μ x‖ ≤ ρ
  /-- The value at the second bond, from `x + e_μ` in the direction `ν`. -/
  snd : a * ‖A ν (x + unit n μ)‖ ≤ ρ
  /-- The value at the third bond, from `x + e_ν` in the direction `μ`. -/
  trd : a * ‖A μ (x + unit n ν)‖ ≤ ρ
  /-- The value at the fourth bond, from `x` in the direction `ν`. -/
  fth : a * ‖A ν x‖ ≤ ρ
  /-- The difference of `A_ν` in the direction `μ`. -/
  dfst : a ^ 2 * ‖Dfw (η : ℂ) U μ (A ν) x‖ ≤ ρ
  /-- The difference of `A_μ` in the direction `ν`. -/
  dsnd : a ^ 2 * ‖Dfw (η : ℂ) U ν (A μ) x‖ ≤ ρ

namespace IsPlaquetteFormBound

variable {U : Config N n} {A : Form1 N n} {η a ρ : ℝ} {μ ν : Fin 4} {x : Site n}

/-- The bounds of a multiple of a form. -/
theorem smul (h : IsPlaquetteFormBound U A η a ρ μ ν x) (t : ℂ) :
    IsPlaquetteFormBound U (t • A) η a (‖t‖ * ρ) μ ν x := by
  have hD (i k : Fin 4) : Dfw (η : ℂ) U k ((t • A) i) x = t • Dfw (η : ℂ) U k (A i) x :=
    DirectAction.Dcov_smul U t A η k i x
  have hs {c : ℝ} {X : Mat} (hX : c * ‖X‖ ≤ ρ) : c * ‖t • X‖ ≤ ‖t‖ * ρ := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hX (norm_nonneg t)
  exact ⟨hs h.fst, hs h.snd, hs h.trd, hs h.fth, hD ν μ ▸ hs h.dfst, hD μ ν ▸ hs h.dsnd⟩

/-- The bounds hold for a larger number. -/
theorem mono {ρ' : ℝ} (h : IsPlaquetteFormBound U A η a ρ μ ν x) (hρ : ρ ≤ ρ') :
    IsPlaquetteFormBound U A η a ρ' μ ν x :=
  ⟨h.fst.trans hρ, h.snd.trans hρ, h.trd.trans hρ, h.fth.trans hρ, h.dfst.trans hρ,
    h.dsnd.trans hρ⟩

/-- `a²‖(D_U A)(p)‖ ≤ 2ρ`, so that `|a₀²(D_U A)(p)| ≤ 2ρ(a₀/a)²` (Core, `prop:wilson-terms`, step
(6)). -/
theorem sq_mul_norm_D1_le (h : IsPlaquetteFormBound U A η a ρ μ ν x) :
    a ^ 2 * ‖D1 (η : ℂ) U A μ ν x‖ ≤ 2 * ρ :=
  (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg a)).trans
    (by linarith [h.dfst, h.dsnd])

end IsPlaquetteFormBound

variable [NeZero N] [NeZero n]

/-- **The remainder of a second order expansion by Cauchy's estimate**: if `f` is holomorphic and
bounded by `M` on the disc of the radius `r ≥ 2`, and `c₁`, `c₂` are the coefficients of an
expansion of `f` at `0` with any remainder of the third order, then
`|f(1) - f(0) - c₁ - ½ c₂| ≤ 2 M r⁻³` (Core, `prop:wilson-terms`, step (4)). -/
theorem norm_sub_le_of_isTaylorTwo {f : ℂ → ℂ} {r M C : ℝ} {c₁ c₂ : ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hr : 2 ≤ r) (hM : ∀ s ∈ ball (0 : ℂ) r, ‖f s‖ ≤ M)
    (h : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖f s - f 0 - s * c₁ - s ^ 2 / 2 * c₂‖ ≤ C * ‖s‖ ^ 3) :
    ‖f 1 - f 0 - c₁ - 1 / 2 * c₂‖ ≤ 2 * M * r⁻¹ ^ 3 := by
  have h' : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖f s - f 0 - s * fderiv ℂ f 0 1 -
      s ^ 2 / 2 * fderiv ℂ (fderiv ℂ f) 0 1 1‖ ≤ 2 * M * r⁻¹ ^ 3 * ‖s‖ ^ 3 := fun s hs ↦ by
    have hv := hf.norm_taylor_remainder_two_le_of_ball (by linarith) hM (v := s) (by linarith)
    have h1 : fderiv ℂ f 0 s = s * fderiv ℂ f 0 1 := by
      simpa only [smul_eq_mul, mul_one] using (fderiv ℂ f 0).map_smul s 1
    have h2 : fderiv ℂ (fderiv ℂ f) 0 s s = s ^ 2 * fderiv ℂ (fderiv ℂ f) 0 1 1 := by
      have e := (fderiv ℂ (fderiv ℂ f) 0).map_smul s 1
      have e' := (fderiv ℂ (fderiv ℂ f) 0 1).map_smul s 1
      simp only [smul_eq_mul, mul_one] at e e'
      rw [e, smul_apply, e', smul_eq_mul, sq, mul_assoc]
    rw [zero_add, h1, h2, smul_eq_mul] at hv
    calc _ = _ := by congr 1; ring
      _ ≤ _ := hv
      _ = _ := by ring
  obtain ⟨rfl, rfl⟩ := RetainedSmallField.SignedPerm.taylor2_unique h h'
  simpa using h' 1 (by simp)

section OnePlaquette

variable {U : Config N n} {A K : Form1 N n} {μ ν : Fin 4} {x : Site n} {η a ρ α : ℝ}

omit [NeZero N] in
/-- `|Re W - 1| ≤ |W - 1|` for unitary `W`. -/
theorem hs_reW_sub_one_le {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    hs (reW W - 1) ≤ hs ((W : Mat) - 1) := by
  have h := hs_add_le ((W : Mat) - 1) (((W⁻¹ : GLN) : Mat) - 1)
  rw [BlockHolonomies.hs_inv_sub_one hW] at h
  have he : reW W - 1 = (1 / 2 : ℂ) • (((W : Mat) - 1) + (((W⁻¹ : GLN) : Mat) - 1)) := by
    rw [reW]
    module
  rw [he, RegularAverages.hs_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h2]
  linarith

omit [NeZero N] in
/-- **The derivative of the term of a plaquette at the form `0`** (Core, `prop:wilson-terms`, step
(5); `lem:hessian`(i)): `f'_p(0) = a₀² tr (Im U(∂p) (D_U A)(p))`. -/
theorem fderiv_actionTerm_expMul_zero (hη : η ≠ 0) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (x : Site n) :
    fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A =
      (η : ℂ) ^ 2 * ntr (imW (plaq U μ ν x) * D1 (η : ℂ) U A μ ν x) := by
  have hl : HasDerivAt (fun s : ℂ ↦ s • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const A
  have h1 := (analyticAt_actionTerm_expMul (η : ℂ) U 0 μ ν x).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hl (zero_smul ℂ A).symm
  have h2 := (hasDerivAt_ntr_reW (η : ℂ) (Complex.ofReal_ne_zero.2 hη) A U μ ν x).const_sub 1
  rw [neg_neg] at h2
  exact h1.unique h2

/-- **(P1) of the proof of `prop:wilson-terms`** (Core): for a gauge field `U` with
`|U(∂p) - 1| ≤ α (a₀/a)²` and a form `A` of the size `ρ` at `p`, the derivative at `t = 0` of
`a((e^{ia₀tA}U)(∂p))` is at most `2 ρ α (a₀/a)⁴`.  The Core has `30 ρ √𝗇 α` and the conditions
`√𝗇 α ≤ 1/512`, `ρ ≤ 1/512`, which are not needed. -/
theorem norm_fderiv_actionTerm_expMul_zero_le (hU : LatticeKappa.IsGField G U) (hη : 0 < η)
    (ha : 0 < a) (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hA : IsPlaquetteFormBound U A η a ρ μ ν x) :
    ‖fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A‖ ≤
      2 * ρ * α * (η / a) ^ 4 := by
  have hW : ((plaq U μ ν x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU.hol_mem _)
  have h1 := (hs_imW_le hW).trans hP
  have h2 := hs_le_opNorm (NeZero.pos N) (D1 (η : ℂ) U A μ ν x)
  have h3 : ‖D1 (η : ℂ) U A μ ν x‖ ≤ 2 * ρ / a ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact hA.sq_mul_norm_D1_le
  rw [fderiv_actionTerm_expMul_zero hη.ne', norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hη.le]
  calc _ ≤ η ^ 2 * (α * (η / a) ^ 2 * (2 * ρ / a ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ((norm_ntr_mul_le _ _).trans ?_) (sq_nonneg η)
        exact mul_le_mul h1 (h2.trans h3) (hs_nonneg _) ((hs_nonneg _).trans hP)
    _ = _ := by field_simp

/-- **(P2) of the proof of `prop:wilson-terms`** (Core): for a gauge field `U` with
`√𝗇 |U(∂p) - 1| ≤ (a₀/a)²/512`, a form `A` (the Core's `F`) with `a‖A‖, a²‖∇_U A‖ ≤ ⅛ c_p`,
`c_p = (512 √𝗇)⁻¹`, and a form `K` (the Core's `h`) with `a‖K‖, a²‖∇_U K‖ ≤ γ`, the derivative at
`σ = 0` of `a((e^{ia₀(A + σK)}U)(∂p))` is at most `γ (a₀/a)⁴`.  The Core has `3 γ`.  The bounds of
the forms are needed at the base point `x` of `p` only. -/
theorem norm_fderiv_actionTerm_expMul_le_of_small {γ : ℝ} (hU : LatticeKappa.IsGField G U)
    (hη : 0 < η) (ha : η ≤ a)
    (hP : Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ (η / a) ^ 2 / 512)
    (hA : ∀ i, a * ‖A i x‖ ≤ 1 / 8 * (512 * Real.sqrt N)⁻¹)
    (hdA : ∀ i k, a ^ 2 * ‖Dfw (η : ℂ) U k (A i) x‖ ≤ 1 / 8 * (512 * Real.sqrt N)⁻¹)
    (hK : ∀ i, a * ‖K i x‖ ≤ γ) (hdK : ∀ i k, a ^ 2 * ‖Dfw (η : ℂ) U k (K i) x‖ ≤ γ) :
    ‖fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) A K‖ ≤ γ * (η / a) ^ 4 := by
  have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hN0 : 0 < Real.sqrt N := by linarith
  have ha0 := hη.trans_le ha
  have hγ : 0 ≤ γ := le_trans (by positivity) (hK 0)
  have hsm : 1 / 8 * (512 * Real.sqrt N)⁻¹ ≤ 1 / 4096 := by
    rw [mul_inv]
    linarith [inv_le_one_of_one_le₀ hN]
  have h := norm_fderiv_actionTerm_expMul_le (d := 2 * γ) (ρ := 1 / 4096)
    (α := (512 * Real.sqrt N)⁻¹) hU hη ha (by positivity) (μ := μ) (ν := ν) (x := x) (A := A)
    (K := K) ?_ ?_ (by norm_num) (fun i ↦ (hA i).trans hsm) (fun i k ↦ (hdA i k).trans hsm)
    fun i k ↦ by linarith [hK i, hdK i k]
  · refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hc : Real.sqrt N * (512 * Real.sqrt N)⁻¹ = 1 / 512 := by field_simp
    rw [hc]
    linarith
  · rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact le_of_eq (by field_simp)

omit [NeZero N] [NeZero n] in
/-- The four exponents of `eq:product-exponents` are at most `ρ/a`. -/
theorem IsPlaquetteFormBound.norm_pexp_le (hU : LatticeKappa.IsGField G U) (ha : 0 < a)
    (hA : IsPlaquetteFormBound U A η a ρ μ ν x) (k : Fin 4) : ‖pexp A U μ ν x k‖ ≤ ρ / a := by
  rw [le_div_iff₀' ha]
  fin_cases k <;> simp only [pexp, norm_neg, G.opNorm_Ad (hU _ x), Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [hA.fst, hA.snd, hA.trd, hA.fth]

/-- **The part of the second derivative which vanishes at a flat plaquette** (Core,
`prop:wilson-terms`, step (6)): with `W₀ = U(∂p)`,
`|½ tr (Y₁² (W₀ + W₀⁻¹ - 2)) - tr (Y₂ (W₀ - W₀⁻¹))| ≤ 16 ρ² α (a₀/a)⁴`.  The Core has `50`. -/
theorem norm_hessTerm_le (hU : LatticeKappa.IsGField G U) (hη : 0 < η) (ha : η ≤ a)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hA : IsPlaquetteFormBound U A η a ρ μ ν x) :
    ‖hessTerm (η : ℂ) A U μ ν x‖ ≤ 16 * ρ ^ 2 * α * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have hW : ((plaq U μ ν x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU.hol_mem _)
  have hα := (hs_nonneg _).trans hP
  have hη' : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hD : ‖D1 (η : ℂ) U A μ ν x‖ ≤ 2 * ρ / a ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact hA.sq_mul_norm_D1_le
  have hD2 : hs (D1 (η : ℂ) U A μ ν x ^ 2) ≤ (2 * ρ / a ^ 2) ^ 2 :=
    (hs_le_opNorm (NeZero.pos N) _).trans <| (norm_pow_le _ 2).trans <| by gcongr
  have hC : hs (commP (pexp A U μ ν x)) ≤ 12 * (ρ / a) ^ 2 := by
    have hB := hA.norm_pexp_le hU ha0
    have h := norm_commPBil_le (B' := pexp A U μ ν x) hB
    rw [commPBil_self] at h
    refine (hs_le_opNorm (NeZero.pos N) _).trans <| h.trans ?_
    calc _ ≤ 3 * (ρ / a) * (ρ / a + ρ / a + ρ / a + ρ / a) := by
          have := (norm_nonneg _).trans (hB 0)
          gcongr <;> exact hB _
      _ = _ := by ring
  have h1 := (norm_ntr_mul_le (D1 (η : ℂ) U A μ ν x ^ 2) (reW (plaq U μ ν x) - 1)).trans
    (mul_le_mul hD2 ((hs_reW_sub_one_le hW).trans hP) (hs_nonneg _) (by positivity))
  have h2 := (norm_ntr_mul_le (commP (pexp A U μ ν x)) (imW (plaq U μ ν x))).trans
    (mul_le_mul hC ((hs_imW_le hW).trans hP) (hs_nonneg _) (by positivity))
  have ht : (η / a) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ha0).2 ha)
  have hr : 0 ≤ 4 * ρ ^ 2 * (η / a) ^ 4 * (α * (η / a) ^ 2) := by positivity
  unfold hessTerm
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hη', Complex.norm_I, one_mul]
  calc _ ≤ η ^ 4 * ((2 * ρ / a ^ 2) ^ 2 * (α * (η / a) ^ 2)) +
        η ^ 2 * (12 * (ρ / a) ^ 2 * (α * (η / a) ^ 2)) := by gcongr
    _ = 4 * ρ ^ 2 * (η / a) ^ 4 * (α * (η / a) ^ 2) + 12 * ρ ^ 2 * α * (η / a) ^ 4 := by
        field_simp
        ring
    _ ≤ 4 * ρ ^ 2 * (η / a) ^ 4 * (α * 1) + 12 * ρ ^ 2 * α * (η / a) ^ 4 := by
        have hα' : α * (η / a) ^ 2 ≤ α * 1 := by
          rcases le_or_gt 0 α with h | h
          · exact mul_le_mul_of_nonneg_left ht h
          · exact absurd hα (not_le.2 (mul_neg_of_neg_of_pos h (by positivity)))
        gcongr
    _ = _ := by ring

/-- **The term of a moved plaquette** (Core, `prop:wilson-terms`, step (4); `cor:moved-plaquette`):
at a form of the size `1/512` it is at most `(a₀/a)⁴`. -/
theorem norm_actionTerm_expMul_le (hU : LatticeKappa.IsGField G U) (hη : 0 < η) (ha : η ≤ a)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hA : IsPlaquetteFormBound U A η a (1 / 512) μ ν x) :
    ‖actionTerm (expMul (η : ℂ) A U) μ ν x‖ ≤ (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have ht : (η / a) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ha0).2 ha)
  have hmove := (moved_plaquette G (NeZero.pos N) U hU A μ ν x hη ha hα (by norm_num) hP
    hA.fst hA.snd hA.trd hA.fth hA.dfst hA.dsnd hαs le_rfl).2
  rw [DirectAction.move_eq_expMul] at hmove
  have h1 : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ 1 / 512 * (η / a) ^ 2 := by
    refine (opNorm_le_sqrt_mul_hs _).trans <| (mul_le_mul_of_nonneg_left hP
      (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    gcongr
  have hW : ‖((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) - 1‖ ≤ 11 / 512 * (η / a) ^ 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub
      ((plaq (expMul (η : ℂ) A U) μ ν x : GLN) : Mat) ((plaq U μ ν x : GLN) : Mat) 1
    linarith
  have h := DirectAction.norm_aW_sub_le (plaq (expMul (η : ℂ) A U) μ ν x) 1
    (δ := 11 / 512 * (η / a) ^ 2) (by linarith) hW
    (by rw [Units.val_one, sub_self, norm_zero]; positivity)
  have h0 : (1 : ℂ) - ntr (reW (1 : GLN)) = 0 := by
    simp [reW, ← two_smul ℂ, ntr_one]
  rw [h0, sub_zero, Units.val_one] at h
  refine h.trans <| (mul_le_mul_of_nonneg_left hW (by positivity)).trans ?_
  nlinarith [pow_nonneg (div_nonneg hη.le ha0.le) 4]

/-- **The expansion of the term of a plaquette to the second order** (Core, `prop:wilson-terms`,
steps (4) and (6)): let `U` be a gauge field with `|U(∂p) - 1| ≤ α (a₀/a)²`, `√𝗇 α ≤ 1/512`, and `A`
a form of the size `ρ ≤ 1/1024` at `p`.  Then `a((e^{ia₀A}U)(∂p))` differs from
`a(U(∂p)) + f'_p(0) + ½ tr ((a₀²(D_U A)(p))²)` by at most `(2(512ρ)³ + 8ρ²α)(a₀/a)⁴`. -/
theorem norm_actionTerm_expMul_sub_le (hU : LatticeKappa.IsGField G U) (hη : 0 < η) (ha : η ≤ a)
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2) (hρ : 0 < ρ)
    (hρs : ρ ≤ 1 / 1024) (hA : IsPlaquetteFormBound U A η a ρ μ ν x) :
    ‖actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x -
        fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A -
        (η : ℂ) ^ 4 / 2 * ntr (D1 (η : ℂ) U A μ ν x ^ 2)‖ ≤
      (2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α) * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  let f : ℂ → ℂ := fun s ↦ actionTerm (expMul (η : ℂ) (s • A) U) μ ν x
  have hfa : AnalyticOnNhd ℂ f (ball 0 (512 * ρ)⁻¹) := fun s _ ↦
    (analyticAt_actionTerm_expMul (η : ℂ) U (s • A) μ ν x).comp_of_eq
      (f := fun s : ℂ ↦ s • A) (analyticAt_id.smul analyticAt_const) rfl
  have hfM : ∀ s ∈ ball (0 : ℂ) (512 * ρ)⁻¹, ‖f s‖ ≤ (η / a) ^ 4 := fun s hs ↦ by
    refine norm_actionTerm_expMul_le hU hη ha hα hαs hP ((hA.smul s).mono ?_)
    have := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hs).le hρ.le
    rwa [mul_inv, inv_mul_cancel_right₀ hρ.ne', ← one_div] at this
  have hr : 2 ≤ (512 * ρ)⁻¹ := by
    rw [le_inv_comm₀ two_pos (by positivity)]
    linarith
  have h0 : f 0 = actionTerm U μ ν x := by
    simp only [f, zero_smul, expMul_zero_left]
  have h1 : f 1 = actionTerm (expMul (η : ℂ) A U) μ ν x := by simp only [f, one_smul]
  have h := norm_sub_le_of_isTaylorTwo hfa hr hfM fun s hs ↦ by
    rw [h0]
    exact actionTerm_expansion_le (η : ℂ) (Complex.ofReal_ne_zero.2 hη.ne') A U μ ν x s hs
  rw [h0, h1, ← fderiv_actionTerm_expMul_zero hη.ne', inv_inv] at h
  have hH := norm_hessTerm_le hU hη ha hP hA
  have hH2 : ‖(1 / 2 : ℂ) * hessTerm (η : ℂ) A U μ ν x‖ ≤ 8 * ρ ^ 2 * α * (η / a) ^ 4 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    linarith
  calc _ = ‖(actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x -
          fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A -
          1 / 2 * ((η : ℂ) ^ 4 * ntr (D1 (η : ℂ) U A μ ν x ^ 2) + hessTerm (η : ℂ) A U μ ν x)) +
          1 / 2 * hessTerm (η : ℂ) A U μ ν x‖ := by congr 1; ring
    _ ≤ 2 * (η / a) ^ 4 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α * (η / a) ^ 4 :=
        (norm_add_le _ _).trans (add_le_add h hH2)
    _ = _ := by ring

/-- **The expansion with a nearby form in its terms** (Core, `prop:wilson-terms`, steps (4), (5a)
and (6)): in `norm_actionTerm_expMul_sub_le` the form `A` (the Core's `𝓗`) can be replaced by `K` in
the terms of the first and of the second order, at the cost of `(2ρ'α + 4ρρ')(a₀/a)⁴`, `ρ'` the size
of `A - K` (the Core's `𝓗₂`). -/
theorem norm_actionTerm_expMul_sub_le_of_sub {ρ' : ℝ} (hU : LatticeKappa.IsGField G U)
    (hη : 0 < η) (ha : η ≤ a) (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2) (hρ : 0 < ρ)
    (hρs : ρ ≤ 1 / 1024) (hA : IsPlaquetteFormBound U A η a ρ μ ν x)
    (hK : IsPlaquetteFormBound U K η a ρ μ ν x)
    (hAK : IsPlaquetteFormBound U (A - K) η a ρ' μ ν x) :
    ‖actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x -
        fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 K -
        (η : ℂ) ^ 4 / 2 * ntr (D1 (η : ℂ) U K μ ν x ^ 2)‖ ≤
      (2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α + 2 * ρ' * α + 4 * ρ * ρ') * (η / a) ^ 4 := by
  have ha0 := hη.trans_le ha
  have hη' : ‖(η : ℂ)‖ = η := by rw [Complex.norm_real, Real.norm_of_nonneg hη.le]
  have h1 := norm_actionTerm_expMul_sub_le hU hη ha hα hαs hP hρ hρs hA
  have h2 := norm_fderiv_actionTerm_expMul_zero_le hU hη ha0 hP hAK
  have hbd {B : Form1 N n} {b : ℝ} (hB : IsPlaquetteFormBound U B η a b μ ν x) :
      ‖D1 (η : ℂ) U B μ ν x‖ ≤ 2 * b / a ^ 2 := by
    rw [le_div_iff₀' (by positivity)]
    exact hB.sq_mul_norm_D1_le
  set Y := D1 (η : ℂ) U A μ ν x
  set Z := D1 (η : ℂ) U K μ ν x
  have hYZ : D1 (η : ℂ) U (A - K) μ ν x = Y - Z := by
    rw [eq_sub_iff_add_eq, ← D1_add, sub_add_cancel]
  have h3 : ‖ntr (Y ^ 2) - ntr (Z ^ 2)‖ ≤ 8 * ρ * ρ' / a ^ 4 := by
    have e : Y ^ 2 - Z ^ 2 = (Y - Z) * Y + Z * (Y - Z) := by noncomm_ring
    have hd := hbd hAK
    rw [hYZ] at hd
    rw [← ntr_sub, e]
    refine (norm_ntr_le_opNorm _).trans <| (norm_add_le _ _).trans <|
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
    calc _ ≤ 2 * ρ' / a ^ 2 * (2 * ρ / a ^ 2) + 2 * ρ / a ^ 2 * (2 * ρ' / a ^ 2) := by
          have := (norm_nonneg _).trans hd
          exact add_le_add (mul_le_mul hd (hbd hA) (norm_nonneg _) this)
            (mul_le_mul (hbd hK) hd (norm_nonneg _) (by positivity))
      _ = _ := by field_simp; ring
  have h4 : ‖(η : ℂ) ^ 4 / 2 * (ntr (Y ^ 2) - ntr (Z ^ 2))‖ ≤ 4 * ρ * ρ' * (η / a) ^ 4 := by
    rw [norm_mul, norm_div, norm_pow, hη', Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [map_sub] at h2
  calc _ = ‖(actionTerm (expMul (η : ℂ) A U) μ ν x - actionTerm U μ ν x -
          fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A -
          (η : ℂ) ^ 4 / 2 * ntr (Y ^ 2)) +
        (fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 A -
          fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) μ ν x) 0 K) +
        (η : ℂ) ^ 4 / 2 * (ntr (Y ^ 2) - ntr (Z ^ 2))‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le.trans (add_le_add (add_le_add h1 h2) h4)
    _ = _ := by ring

end OnePlaquette

section Weighted

variable {U : Config N n} {H K : Form1 N n} {η α ρ ρ' : ℝ}

omit [NeZero N] [NeZero n] in
/-- `tr ((D_U K)(p)²) = |(D_U K)(p)|²` for a gauge field `U` and a form `K` with Hermitian values
(Core, `prop:wilson-terms`, step (6)). -/
theorem ntr_D1_sq_eq (hU : LatticeKappa.IsGField G U) (hK : ∀ μ x, (K μ x)ᴴ = K μ x) (η : ℝ)
    (μ ν : Fin 4) (x : Site n) :
    ntr (D1 (η : ℂ) U K μ ν x ^ 2) = ((hs (D1 (η : ℂ) U K μ ν x) ^ 2 : ℝ) : ℂ) := by
  rw [hs_sq, RetainedSmallField.ntr_sq_hermitian]
  simp only [D1, Dfw, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_inv₀,
    Complex.star_def, Complex.conj_ofReal, SmallFieldDecay.Ad_conjTranspose (G.unitary _ (hU _ _)),
    hK]

/-- **The expansion of the weighted action** (Core, `prop:wilson-terms`, steps (4), (5a) and (6)):
let the plaquettes `p` in `W` with `ζ(p) ≠ 0` have spacings `a_p ≥ a₀` with
`|U(∂p) - 1| ≤ α (a₀/a_p)²`, and let `H` and `K` be of the size `ρ` and `H - K` of the size `ρ'` at
them.  Then, for Hermitian `K`,
`A(ζ, e^{ia₀H}U) - A(ζ, U) = d/dt|₀ A(ζ, e^{ia₀tK}U) + ½ Σ_p ζ(p) |a₀²(D_U K)(p)|²` up to
`(2(512ρ)³ + 8ρ²α + 2ρ'α + 4ρρ') Σ_p |ζ(p)| (a₀/a_p)⁴`.  In the Core `U = U₀`, `H = 𝓗` and `K` is
its part of the first order in `B'`; the last sum is the count of step (0). -/
theorem norm_plaquetteActionOn_expMul_sub_le (hU : LatticeKappa.IsGField G U)
    (hη : 0 < η) (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 1024)
    {W : Finset (Site n)} {ζ : Site n × Fin 4 × Fin 4 → ℝ} {a : Site n × Fin 4 × Fin 4 → ℝ}
    (ha : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 → η ≤ a p)
    (hP : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 →
      hs (((plaq U p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) ≤ α * (η / a p) ^ 2)
    (hH : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 →
      IsPlaquetteFormBound U H η (a p) ρ p.2.1 p.2.2 p.1)
    (hK : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 →
      IsPlaquetteFormBound U K η (a p) ρ p.2.1 p.2.2 p.1)
    (hHK : ∀ p ∈ plaquettesIn W, ζ p ≠ 0 →
      IsPlaquetteFormBound U (H - K) η (a p) ρ' p.2.1 p.2.2 p.1)
    (hKr : ∀ μ x, (K μ x)ᴴ = K μ x) :
    ‖plaquetteActionOn W ζ (expMul (η : ℂ) H U) - plaquetteActionOn W ζ U -
        fderiv ℂ (fun X ↦ plaquetteActionOn W ζ (expMul (η : ℂ) X U)) 0 K -
        ((1 / 2 * ∑ p ∈ plaquettesIn W, ζ p * (η ^ 2 * hs (D1 (η : ℂ) U K p.2.1 p.2.2 p.1)) ^ 2 :
          ℝ) : ℂ)‖ ≤
      (2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α + 2 * ρ' * α + 4 * ρ * ρ') *
        ∑ p ∈ plaquettesIn W, |ζ p| * (η / a p) ^ 4 := by
  rw [fderiv_plaquetteActionOn_expMul]
  simp only [plaquetteActionOn, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp ↦ ?_)
  by_cases hζ : ζ p = 0
  · simp [hζ]
  have h := norm_actionTerm_expMul_sub_le_of_sub hU hη (ha p hp hζ) hα hαs (hP p hp hζ) hρ hρs
    (hH p hp hζ) (hK p hp hζ) (hHK p hp hζ)
  rw [ntr_D1_sq_eq hU hKr] at h
  calc _ = ‖(ζ p : ℂ) * (actionTerm (expMul (η : ℂ) H U) p.2.1 p.2.2 p.1 -
          actionTerm U p.2.1 p.2.2 p.1 -
          fderiv ℂ (fun X ↦ actionTerm (expMul (η : ℂ) X U) p.2.1 p.2.2 p.1) 0 K -
          (η : ℂ) ^ 4 / 2 * ((hs (D1 (η : ℂ) U K p.2.1 p.2.2 p.1) ^ 2 : ℝ) : ℂ))‖ := by
        congr 1
        push_cast [smul_eq_mul]
        ring
    _ ≤ |ζ p| * ((2 * (512 * ρ) ^ 3 + 8 * ρ ^ 2 * α + 2 * ρ' * α + 4 * ρ * ρ') *
          (η / a p) ^ 4) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

end Weighted

end CoreLean.WilsonLoop
