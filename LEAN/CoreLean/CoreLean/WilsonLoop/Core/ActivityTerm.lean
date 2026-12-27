module

public import CoreLean.ClusterGrid
public import CoreLean.WilsonLoop.Core.ConditionedActivities

/-!
# The bound of a term of an activity — `lem:activity-term`

The activity `𝖧(Z)` of the fluctuation integral (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-activities`) is a sum of terms, one for each set `𝐃` of domains of the potentials,
each set `P` of bonds at which the field is large, and each domain `Z₀ = Z₀(𝐃, P)`.  The term
`f_{𝐃,P}(s)` is the function `f(Z₀; s)` of `def:fluctuation-activities`(iv) with `𝖥(Z₀; A)` replaced
by the term of `(𝐃, P)` in `eq:mayer-resummed`; more generally `f_{𝐃,P,𝔠}` has a factor `𝔠` in the
place of the cut-offs.  `lem:activity-term` bounds them on the polydisc `|s(Δ)| < e^{κ₁+1}`:

`‖f_{𝐃,P}(s)‖ ≤ ‖𝒳‖_sup e^{#(Z₀)} e^{-½γ₂r²#P} Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y`  (`eq:activity-term`),

with `γ₂ = c_A M⁻⁴`, `α₄ = c_A E₀ M⁻⁸`, `r = t/2`, `R_Y = α₄/(E₀ ε_V) e^{4/5 κ d_n(Y)}`.

## Main definitions

* `CubeGrid.activityPolydisc`, `CubeGrid.activityDomain`: the polydisc `|s(Δ)| < R`, `Δ ∈ σ`, of
  the parameters which vanish on the other cubes outside the centre `Z'₀`, and its product
  with the set `𝓛` of the parameters `λ` for `R = e^{κ₁+1}`.
* `ConditioningOperators.IsWalkBounded`: **the bounds of the conditioning operators** which the
  Core's proof takes from the walk expansions (its steps A–C); `IsWalkBoundedOn`,
  `IsActivityOperators`: the operators are holomorphic with these bounds on a set of parameters, and
  on `activityDomain`.
* `FluctuationData.factorParamTerm`, `FluctuationData.pairParamTerm`: the terms `f_{𝐃,P,𝔠}` and
  `f_{𝐃,P}`; `FluctuationGeometry.IsActivityFactor`: the hypotheses on `𝔠`.
* `ActivityConditions`, `IsActivitySetting`: `eq:activity-conditions` with the conditions on the
  numbers, and the setting of the lemma.
* `activityBound`: the right side of `eq:activity-term-general`.
* `cutoffWeight`: the weight `e^{-½γ₂r²}` of the cut-offs, `γ₂ = c_A M⁻⁴`, `r = t/2`.
* `FluctuationData.IsFactorTermBoundedOn`: the conclusion of the lemma for one term, with a mean
  `a(λ)` (`a = 0` here; `lem:data-mean`(iii) for others): defined, holomorphic, bounded.
* `IsActivityTermConstants`: numbers `c_A ∈ (0, 1]`, `C_A ≥ 2` with the property of the lemma; its
  field `bound` is `eq:activity-term-general`.

## Main statements

* `FluctuationData.paramTerm_eq_sum_pairParamTerm`: `f(Z₀; s) = Σ_{Z₀(𝐃,P) = Z₀} f_{𝐃,P}(s)`
  where the integrals converge; `IsActivityTermConstants.paramTerm_eq_sum_pairParamTerm` on the
  polydisc, in the setting of the lemma.
* `FluctuationData.IsData.isActivityFactor_cutoffFactor`: the factor of the cut-offs is a `𝔠`
  with `K_𝔠 = e^{-½γ₂r²#P}` (the Core's step D); `IsActivitySetting.isActivityFactor_cutoffFactor`:
  the same in the setting of the lemma, with `K_𝔠 = (e^{-½γ₂r²})^{#P}`;
  `IsActivityTermConstants.isFactorTermBoundedOn_pair`: **`eq:activity-term`**, derived from
  `eq:activity-term-general` with it, with the three conclusions
  `isCondIntegrable_pairTerm`, `differentiableOn_pairParamTerm`, `norm_pairParamTerm_le`.

The steps D–E of the proof, which give the property for every small `c_A` and every `C_A ≥ 2`
(`exists_isActivityTermConstants`), are in `Core/ActivityTermConstants.lean`.

## Implementation notes

* **The operators are abstract** (`ConditioningOperators`, as in `Core/ConditionedTerm.lean`), a
  family in the parameters `λ` (the forms of the case (b) of the Core depend holomorphically on
  `λ`).  The Core's steps A–C derive from the walk expansions (`lem:unit-localised-positivity`(ii),
  `eq:localised-difference`, `lem:walk-expansion-parameters`(i), `lem:parameter-walks`,
  `lem:square-root-walks`, the test of Schur, and in the case (b) Cauchy's estimate along the
  quadruples `q_t`, `|t| ≤ C_A M⁴`) and from `eq:activity-conditions` that, on the polydisc,
  `Re Q(s) ≥ γ_f/4`, `‖Im Q(s)‖, ‖Im B(s)‖ ≤ c_η M⁻⁴` and `‖B(s)‖ ≤ C + 1`, where `B(s)X = v(s; X)`,
  and that the operators are holomorphic.  These are the named Prop `IsWalkBoundedOn`, with
  `η = c_A M⁻⁴`; the instance of the walk families of a step (`Core/StepWalks.lean`) owes it.
  The Core's bound `c_η M⁻⁴` of the imaginary parts is not `c_A M⁻⁴`: its `c_η = c_A + 2C/C_A`
  (case (b)) is "as small as we wish for `C_A` large and `c_A` small", but never at most `c_A`.
  The instance of the walk families uses instead the sharper error bound of step B,
  `‖E_Q‖ + ‖E_B‖ ≤ C' e^{32(κ₁+1)} e^{-c_A M} ≤ (C'/C_A) c_A M⁻⁴` (by `eq:activity-conditions`),
  which with `C_A ≥ max(2C', 4C/c_A)` gives `η, η' ≤ c_A M⁻⁴`; the walk side also needs
  `c_A ≤ δ_I/128`.  So `exists_isActivityTermConstants` gives the property for every `c_A` below
  a threshold and every `C_A ≥ 2`: the instance takes `c_A` small and then `C_A` large.  The
  numbers `γ_f` and `C + 1`, which depend on `L` and `G` in the Core, are parameters of
  `IsActivityTermConstants`, with the fibre `c` (the Lie algebra).
* **The side `M` of the cubes** is a real number with `1 ≤ M` (the Core's is an integer).
* **The marked factors** enter through a bound `X_sup` of `𝒳 = m (𝒳_G)_G` below the threshold; the
  Core's `‖𝒳‖_sup = Π_G ‖𝒳_G‖_sup` is one for the projective tensor product.
* **The norms.**  `‖A‖² = Σ_b ‖A(b)‖²` is the norm of `PiLp 2`; the Core's `√N |X| ≥ ‖X‖` is the
  hypothesis `ν X ≤ ‖X‖`, the norm of the fibre being `√N` times the Core's normalised `|X|`
  (`IsActivitySetting.le_norm`).
* **The polydisc** is not `WilsonLoop.polydisc` (`Core/PairFamilies.lean`), the product of discs
  in all the coordinates of `ℂ^m`: here the coordinates of the centre are free and the others
  outside `σ` vanish.  For `σ = σ₀` it is a `Set.pi` of balls (`activityPolydisc_compl`).
* **The continuity of `f_{𝐃,P,𝔠}` in a parameter `h`** (the last paragraph of the lemma, step F),
  which does not follow from `bound`, is in `Core/ActivityContinuity.lean`, with
  `lem:activity-parameters`(ii).

## References

* Core, `lem:activity-term`, `eq:activity-conditions`, `eq:activity-term`,
  `eq:activity-term-general`, `def:fluctuation-activities`, `eq:domain-sum`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The polydisc -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g G : CubeGrid n)

/-- **The polydisc of `lem:activity-term`**: the parameters `s` of the cubes of `G` (the Core's
`π_{n+1}`) with `|s(Δ)| < R` for `Δ ∈ σ` and `s(Δ) = 0` for the other cubes `Δ` outside the centre
`Z'₀` (the Core's `s ∈ ℂ^σ`, extended by zero to `σ₀`); the parameters of the cubes of `Z'₀` are
free, the operators of the Core having none there (`IsCentreIndependent`).  For `σ ⊇ σ₀` it is
open. -/
def activityPolydisc (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (R : ℝ) : Set (G.Idx → ℂ) :=
  {s | ∀ Δ ∉ activityCentre g G Z₀, (Δ ∈ σ → ‖s Δ‖ < R) ∧ (Δ ∉ σ → s Δ = 0)}

variable {g G} {Z₀ : Finset g.Idx} {σ τ : Finset G.Idx} {R R' : ℝ} {s : G.Idx → ℂ}

/-- Membership in the polydisc, cube by cube. -/
@[simp]
theorem mem_activityPolydisc :
    s ∈ activityPolydisc g G Z₀ σ R ↔
      ∀ Δ ∉ activityCentre g G Z₀, (Δ ∈ σ → ‖s Δ‖ < R) ∧ (Δ ∉ σ → s Δ = 0) :=
  Iff.rfl

/-- The polydisc grows with the set of the parameters outside the centre. -/
theorem activityPolydisc_subset_of_forall (h : ∀ Δ ∉ activityCentre g G Z₀, Δ ∈ σ → Δ ∈ τ)
    (hR : 0 < R) : activityPolydisc g G Z₀ σ R ⊆ activityPolydisc g G Z₀ τ R := fun s hs Δ hΔ ↦
  ⟨fun _ ↦ by
    by_cases hσ : Δ ∈ σ
    · exact (hs Δ hΔ).1 hσ
    · simpa [(hs Δ hΔ).2 hσ] using hR,
    fun hτ ↦ (hs Δ hΔ).2 fun hσ ↦ hτ (h Δ hΔ hσ)⟩

/-- The polydisc grows with the set of the parameters. -/
theorem activityPolydisc_mono_left (h : σ ⊆ τ) (hR : 0 < R) :
    activityPolydisc g G Z₀ σ R ⊆ activityPolydisc g G Z₀ τ R :=
  activityPolydisc_subset_of_forall (fun _ _ hσ ↦ h hσ) hR

/-- The polydisc grows with the radius. -/
theorem activityPolydisc_mono_right (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (h : R ≤ R') :
    activityPolydisc g G Z₀ σ R ⊆ activityPolydisc g G Z₀ σ R' := fun _ hs Δ hΔ ↦
  ⟨fun hσ ↦ ((hs Δ hΔ).1 hσ).trans_le h, (hs Δ hΔ).2⟩

variable (Z₀ R) in
/-- The polydisc of all the parameters outside the centre, `σ = σ₀`, is the product of the discs
`|s(Δ)| < R` over the cubes outside the centre. -/
theorem activityPolydisc_compl :
    activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R =
      (↑(activityCentre g G Z₀)ᶜ : Set G.Idx).pi fun _ ↦ Metric.ball (0 : ℂ) R := by
  ext s
  simp +contextual [Set.mem_pi]

variable (Z₀ R) in
/-- The polydisc of all the parameters outside the centre is open. -/
theorem isOpen_activityPolydisc_compl :
    IsOpen (activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R) := by
  rw [activityPolydisc_compl]
  exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ Metric.isOpen_ball

/-- Every polydisc lies in the polydisc of all the parameters outside the centre. -/
theorem activityPolydisc_subset_compl (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (hR : 0 < R) :
    activityPolydisc g G Z₀ σ R ⊆ activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R :=
  activityPolydisc_subset_of_forall (fun _ hΔ _ ↦ Finset.mem_compl.2 hΔ) hR

/-- The ball `|s| < R` of the parameters lies in the polydisc of all the parameters outside the
centre. -/
theorem ball_subset_activityPolydisc_compl (Z₀ : Finset g.Idx) (R : ℝ) :
    Metric.ball (0 : G.Idx → ℂ) R ⊆ activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R := by
  intro s hs
  rw [activityPolydisc_compl]
  intro Δ _
  rw [mem_ball_zero_iff] at hs ⊢
  exact (norm_le_pi_norm s Δ).trans_lt hs

/-- The points at which the coefficient `f_σ` reads `f` lie in the polydisc of `σ` of a radius
`R > 1`. -/
theorem unitBox_subset_activityPolydisc (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (hR : 1 < R) :
    ParamExp.unitBox σ 0 ⊆ activityPolydisc g G Z₀ σ R := fun p hp Δ _ ↦
  ⟨fun hΔ ↦ by
    obtain ⟨t, ht, hpt⟩ := hp.1 Δ hΔ
    rw [hpt, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hR,
    fun hΔ ↦ hp.2 Δ hΔ⟩

/-- The points at which the coefficient `f_σ` reads `f` lie in the polydisc of all the parameters
outside the centre, of a radius `R > 1`. -/
theorem unitBox_subset_activityPolydisc_compl (Z₀ : Finset g.Idx) (σ : Finset G.Idx)
    (hR : 1 < R) :
    ParamExp.unitBox σ 0 ⊆ activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ R :=
  (unitBox_subset_activityPolydisc Z₀ σ hR).trans
    (activityPolydisc_subset_compl Z₀ σ (zero_lt_one.trans hR))

/-- The points at which the coefficient `f_σ` reads `f` lie in the polydisc of all the parameters
outside the centre of the radius `e^{κ₁+1}` of `lem:activity-term`, for `κ₁ > -1`. -/
theorem unitBox_subset_activityPolydisc_compl_of_neg_one_lt (Z₀ : Finset g.Idx)
    (σ : Finset G.Idx) {κ₁ : ℝ} (hκ₁ : -1 < κ₁) :
    ParamExp.unitBox σ 0 ⊆ activityPolydisc g G Z₀ (activityCentre g G Z₀)ᶜ (Real.exp (κ₁ + 1)) :=
  unitBox_subset_activityPolydisc_compl Z₀ σ (Real.one_lt_exp_iff.2 (by linarith))

variable (g G) in
/-- **The domain of `lem:activity-term`** in `(s, λ)`: the polydisc `|s(Δ)| < e^{κ₁+1}`, `Δ ∈ σ`,
times the set `𝓛` of the parameters `λ`. -/
def activityDomain {P : Type*} (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (κ₁ : ℝ) (𝓛 : Set P) :
    Set ((G.Idx → ℂ) × P) :=
  activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)) ×ˢ 𝓛

variable {P : Type*} {κ₁ : ℝ} {𝓛 : Set P} {l : P}

/-- Membership in the domain. -/
@[simp]
theorem mk_mem_activityDomain :
    (s, l) ∈ activityDomain g G Z₀ σ κ₁ 𝓛 ↔
      s ∈ activityPolydisc g G Z₀ σ (Real.exp (κ₁ + 1)) ∧ l ∈ 𝓛 :=
  Iff.rfl

/-- Every domain lies in the domain of all the parameters outside the centre. -/
theorem activityDomain_subset_compl (Z₀ : Finset g.Idx) (σ : Finset G.Idx) (κ₁ : ℝ)
    (𝓛 : Set P) :
    activityDomain g G Z₀ σ κ₁ 𝓛 ⊆ activityDomain g G Z₀ (activityCentre g G Z₀)ᶜ κ₁ 𝓛 :=
  Set.prod_mono (activityPolydisc_subset_compl Z₀ σ (Real.exp_pos _)) subset_rfl

/-- The domain of all the parameters outside the centre is open if `𝓛` is. -/
theorem isOpen_activityDomain_compl [TopologicalSpace P] (Z₀ : Finset g.Idx) (κ₁ : ℝ)
    (h𝓛 : IsOpen 𝓛) : IsOpen (activityDomain g G Z₀ (activityCentre g G Z₀)ᶜ κ₁ 𝓛) :=
  (isOpen_activityPolydisc_compl Z₀ _).prod h𝓛

end CubeGrid

/-! ### The bounds of the operators -/

namespace ConditioningOperators

variable {T F W X : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup X]
  [NormedSpace ℂ X]

/-- **The bounds of the conditioning operators** at one value of the parameters, which the Core's
proof of `lem:activity-term` takes from the walk expansions (its steps A–C), for the bonds `S₀` of
`Z₀`, with `BY = v(Y)`, the source `A ↦ ⟨A, v(Y)⟩`, and the norms `‖A‖² = Σ_b |A(b)|²`:

* (A) `Re Q ≥ γ/4` (`lem:unit-localised-positivity`(ii), at `q` and `q̄`);
* (C) `|Im Q(A, A')| ≤ η ‖A‖ ‖A'‖` and `|Im ⟨A, v(Y)⟩| ≤ η ‖Y‖ ‖A‖` (the Core's
  `η, η' ≤ c_η M⁻⁴`: in the case (a) the quadruple is real, in the case (b) Cauchy's estimate);
* (B) `|⟨A, v(Y)⟩| ≤ C_B ‖Y‖ ‖A‖` (the Core's `‖B(s)‖₂ ≤ C + 1`, from `eq:localised-difference`,
  `lem:walk-expansion-parameters`(i), `lem:parameter-walks` and the test of Schur), and
  `|Q(A, A')| ≤ C_B ‖A‖ ‖A'‖` (`‖Q(s)‖₂ ≤ ‖Q_c‖₂ + ε_M ≤ C + 1` in the same way; the step E of
  `lem:data-mean`(iii) uses it, "with `‖Q‖₂ ≤ C`").

The Core proves them under `eq:activity-conditions`, with `γ = γ_f` and `C_B = C + 1` depending
on `L` and `G`; the instance of the walk families of a step owes them. -/
structure IsWalkBounded (O : ConditioningOperators T W) (c : FibrePairing F W) (S₀ : Finset T)
    (γ η CB : ℝ) : Prop where
  /-- (A) `Re Q ≥ γ/4`. -/
  re_condForm_ge : ∀ A : S₀ → F, γ / 4 * ‖WithLp.toLp 2 A‖ ^ 2 ≤ (O.condForm c S₀ A A).re
  /-- (C) `‖Im Q‖ ≤ η`. -/
  abs_im_condForm_le : ∀ A A' : S₀ → F,
    |(O.condForm c S₀ A A').im| ≤ η * ‖WithLp.toLp 2 A‖ * ‖WithLp.toLp 2 A'‖
  /-- (B) `‖Q‖ ≤ C_B`. -/
  norm_condForm_le : ∀ A A' : S₀ → F,
    ‖O.condForm c S₀ A A'‖ ≤ CB * ‖WithLp.toLp 2 A‖ * ‖WithLp.toLp 2 A'‖
  /-- (B) `‖B‖ ≤ C_B`. -/
  norm_source_le : ∀ (Y : T → F) (A : S₀ → F),
    ‖O.source c S₀ Y A‖ ≤ CB * ‖WithLp.toLp 2 Y‖ * ‖WithLp.toLp 2 A‖
  /-- (C) `‖Im B‖ ≤ η`. -/
  abs_im_source_le : ∀ (Y : T → F) (A : S₀ → F),
    |(O.source c S₀ Y A).im| ≤ η * ‖WithLp.toLp 2 Y‖ * ‖WithLp.toLp 2 A‖

namespace IsWalkBounded

variable {O : ConditioningOperators T W} {c : FibrePairing F W} {S₀ : Finset T}
  {γ γ' η η' CB CB' : ℝ}

/-- The bounds of the operators hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem mono_consts (h : O.IsWalkBounded c S₀ γ η CB) (hγ : γ' ≤ γ) (hη : η ≤ η')
    (hCB : CB ≤ CB') : O.IsWalkBounded c S₀ γ' η' CB' where
  re_condForm_ge A := (h.re_condForm_ge A).trans' <|
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  abs_im_condForm_le A A' := (h.abs_im_condForm_le A A').trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (norm_nonneg _)) (norm_nonneg _)
  norm_condForm_le A A' := (h.norm_condForm_le A A').trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (norm_nonneg _)) (norm_nonneg _)
  norm_source_le Y A := (h.norm_source_le Y A).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (norm_nonneg _)) (norm_nonneg _)
  abs_im_source_le Y A := (h.abs_im_source_le Y A).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (norm_nonneg _)) (norm_nonneg _)

/-- **`Q ∈ 𝒬`** where the bounds of the operators hold with `γ > 0`: `Q` is symmetric with a
positive definite real part, so that the Gaussian integrals of `𝖦` are those of
`lem:complex-gaussian`. -/
theorem condForm_mem_complexGaussianForms (h : O.IsWalkBounded c S₀ γ η CB) (hγ : 0 < γ) :
    O.condForm c S₀ ∈ complexGaussianForms (S₀ → F) :=
  ⟨O.isSymmForm_condForm c S₀, fun A hA ↦ (h.re_condForm_ge A).trans_lt' <| by
    have : 0 < ‖WithLp.toLp 2 A‖ := norm_pos_iff.2 fun h0 ↦ hA (by simpa using h0)
    positivity⟩

end IsWalkBounded

/-- **The bounds of the conditioning operators on a set `U` of parameters** (Core,
`lem:activity-term`, the proof, steps A–C): the operators are holomorphic on `U`
(`lem:walk-expansion-parameters`, and in the forms of the quadruple of the case (b)), and have the
bounds `IsWalkBounded` at every point of `U`. -/
structure IsWalkBoundedOn (c : FibrePairing F W) (S₀ : Finset T)
    (O : X → ConditioningOperators T W) (U : Set X) (γ η CB : ℝ) : Prop where
  /-- `Γ` is holomorphic. -/
  differentiableOn_gamma : DifferentiableOn ℂ (fun x ↦ (O x).gamma) U
  /-- `T` is holomorphic. -/
  differentiableOn_invSqrt : DifferentiableOn ℂ (fun x ↦ (O x).invSqrt) U
  /-- `Γ₀` is holomorphic. -/
  differentiableOn_gammaZero : DifferentiableOn ℂ (fun x ↦ (O x).gammaZero) U
  /-- The bounds (A)–(C) hold at every point. -/
  isWalkBounded : ∀ x ∈ U, (O x).IsWalkBounded c S₀ γ η CB

namespace IsWalkBoundedOn

variable {c : FibrePairing F W} {S₀ : Finset T} {O : X → ConditioningOperators T W}
  {U V : Set X} {γ γ' η η' CB CB' : ℝ}

/-- The bounds of the operators hold on every smaller set of parameters. -/
theorem mono (h : IsWalkBoundedOn c S₀ O U γ η CB) (hVU : V ⊆ U) :
    IsWalkBoundedOn c S₀ O V γ η CB where
  differentiableOn_gamma := h.differentiableOn_gamma.mono hVU
  differentiableOn_invSqrt := h.differentiableOn_invSqrt.mono hVU
  differentiableOn_gammaZero := h.differentiableOn_gammaZero.mono hVU
  isWalkBounded x hx := h.isWalkBounded x (hVU hx)

/-- The bounds of the operators hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem mono_consts (h : IsWalkBoundedOn c S₀ O U γ η CB) (hγ : γ' ≤ γ) (hη : η ≤ η')
    (hCB : CB ≤ CB') : IsWalkBoundedOn c S₀ O U γ' η' CB' :=
  { h with isWalkBounded := fun x hx ↦ (h.isWalkBounded x hx).mono_consts hγ hη hCB }

/-- **The bounds of the operators pulled back along a holomorphic map** `ψ : X' → X` of the
parameters which maps `V` into `U`: the family `x' ↦ O(ψ x')` satisfies them on `V`. -/
theorem comp {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℂ X'] {V' : Set X'}
    (h : IsWalkBoundedOn c S₀ O U γ η CB) {ψ : X' → X} (hψ : DifferentiableOn ℂ ψ V')
    (hmaps : Set.MapsTo ψ V' U) : IsWalkBoundedOn c S₀ (fun x ↦ O (ψ x)) V' γ η CB where
  differentiableOn_gamma := h.differentiableOn_gamma.comp hψ hmaps
  differentiableOn_invSqrt := h.differentiableOn_invSqrt.comp hψ hmaps
  differentiableOn_gammaZero := h.differentiableOn_gammaZero.comp hψ hmaps
  isWalkBounded _ hx := h.isWalkBounded _ (hmaps hx)

end IsWalkBoundedOn

end ConditioningOperators

section Operators

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {T F W ι 𝔊 P : Type*} [Fintype T]
  [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- **The operators of `lem:activity-term`**: the family `O l Z₀ s` of the conditioning operators,
in the parameters `λ = l`, the unions `Z₀` of cubes and the parameters `s`, satisfies the bounds
of the walk expansions (`ConditioningOperators.IsWalkBoundedOn`) for the bonds of `Z₀`, jointly in
`(s, λ)` on the domain `|s(Δ)| < e^{κ₁+1}`, `Δ ∈ σ`, `λ ∈ 𝓛` (`CubeGrid.activityDomain`). -/
def IsActivityOperators (c : FibrePairing F W) (K : FluctuationGeometry T ι 𝔊 g.Idx)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (Z₀ : Finset g.Idx)
    (σ : Finset G.Idx) (κ₁ : ℝ) (𝓛 : Set P) (γ η CB : ℝ) : Prop :=
  ConditioningOperators.IsWalkBoundedOn c (K.bondsIn Z₀) (fun p ↦ O p.2 Z₀ p.1)
    (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) γ η CB

variable {c : FibrePairing F W} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
  {σ : Finset G.Idx} {κ₁ : ℝ} {𝓛 : Set P} {γ η CB : ℝ}

/-- The bounds of the operators on the polydisc of all the parameters outside the centre give
those on the polydisc of every set `σ` of parameters (the Core's `s ∈ ℂ^σ`, extended by zero). -/
theorem IsActivityOperators.of_compl
    (h : IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γ η CB)
    (σ : Finset G.Idx) : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB :=
  ConditioningOperators.IsWalkBoundedOn.mono h (CubeGrid.activityDomain_subset_compl Z₀ σ κ₁ 𝓛)

/-- `Q(s) ∈ 𝒬` on the domain, for `γ > 0`. -/
theorem IsActivityOperators.condForm_mem_complexGaussianForms
    (h : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB) (hγ : 0 < γ) {s : G.Idx → ℂ} {l : P}
    (hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) :
    (O l Z₀ s).condForm c (K.bondsIn Z₀) ∈ complexGaussianForms (K.bondsIn Z₀ → F) :=
  (h.isWalkBounded (s, l) hp).condForm_mem_complexGaussianForms hγ

/-- The bounds of the operators hold on a smaller set of parameters `λ`. -/
theorem IsActivityOperators.mono (h : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB)
    {𝓛' : Set P} (h𝓛 : 𝓛' ⊆ 𝓛) : IsActivityOperators c K O Z₀ σ κ₁ 𝓛' γ η CB :=
  ConditioningOperators.IsWalkBoundedOn.mono h (Set.prod_mono subset_rfl h𝓛)

/-- **The bounds of the operators at parameters pulled back along a holomorphic map**
`φ : P' → P` which maps `𝓛'` into `𝓛`: the family `λ' ↦ O(φ λ')` satisfies them on `𝓛'`. -/
theorem IsActivityOperators.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P']
    {𝓛' : Set P'} (h : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB) {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsActivityOperators c K (fun l ↦ O (φ l)) Z₀ σ κ₁ 𝓛' γ η CB :=
  ConditioningOperators.IsWalkBoundedOn.comp (ψ := Prod.map id φ) h
    (differentiableOn_fst.prodMk (hφ.comp differentiableOn_snd fun _ hx ↦ hx.2))
    fun _ hx ↦ ⟨hx.1, hmaps hx.2⟩

/-- The bounds of the operators hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem IsActivityOperators.mono_consts (h : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ η CB)
    {γ' η' CB' : ℝ} (hγ : γ' ≤ γ) (hη : η ≤ η') (hCB : CB ≤ CB') :
    IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γ' η' CB' :=
  ConditioningOperators.IsWalkBoundedOn.mono_consts h hγ hη hCB

variable (c K O κ₁ 𝓛 γ η CB) in
/-- **The operators of the background quadruple satisfy the bounds of the walk expansions**
(Core, `lem:activity-term`, the case (a), and `def:fluctuation-activities`(iii)): for every
nonempty union `Z₀` of cubes of `π_n`, for which the Core forms the operators, `IsActivityOperators`
on the polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters outside the centre `Z'₀`, times `𝓛`.
The walk families of a step owe it; `IsActivityOperatorsOn` is its counterpart at a quadruple of
the case (b). -/
def IsBackgroundActivityOperators : Prop :=
  ∀ Z₀ : Finset g.Idx, Z₀.Nonempty →
    IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γ η CB

/-- The background bounds hold on a smaller set of parameters `λ`. -/
theorem IsBackgroundActivityOperators.mono (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB)
    {𝓛' : Set P} (h𝓛 : 𝓛' ⊆ 𝓛) : IsBackgroundActivityOperators c K O κ₁ 𝓛' γ η CB :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).mono h𝓛

/-- **The background bounds at parameters pulled back along a holomorphic map** `φ : P' → P`
which maps `𝓛'` into `𝓛`. -/
theorem IsBackgroundActivityOperators.comp {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℂ P']
    {𝓛' : Set P'} (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB) {φ : P' → P}
    (hφ : DifferentiableOn ℂ φ 𝓛') (hmaps : Set.MapsTo φ 𝓛' 𝓛) :
    IsBackgroundActivityOperators c K (fun l ↦ O (φ l)) κ₁ 𝓛' γ η CB :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).comp hφ hmaps

/-- The background bounds hold with a smaller `γ` and larger `η`, `C_B`. -/
theorem IsBackgroundActivityOperators.mono_consts
    (h : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ η CB) {γ' η' CB' : ℝ} (hγ : γ' ≤ γ)
    (hη : η ≤ η') (hCB : CB ≤ CB') : IsBackgroundActivityOperators c K O κ₁ 𝓛 γ' η' CB' :=
  fun Z₀ hZ₀ ↦ (h Z₀ hZ₀).mono_consts hγ hη hCB

end Operators

/-! ### The terms of an activity -/

/-- **The hypotheses on the factor `𝔠` of `eq:activity-term-general`** (Core, `lem:activity-term`):
`𝔠` is Borel, vanishes unless `ν(A(b)) < t` on the bonds of `Y₀(𝐃)`, and
`|𝔠(A)| ≤ K_𝔠 e^{½γ‖A‖²}`, `‖A‖² = Σ_{b ∈ S₀(Z₀)} |A(b)|²` (the Core's `γ = γ₂`). -/
structure FluctuationGeometry.IsActivityFactor {T F ι 𝔊 Q : Type*} [Fintype T] [Fintype 𝔊]
    [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (K : FluctuationGeometry T ι 𝔊 Q) (ν : Seminorm ℝ F) (𝒟 : Finset ι) (Z₀ : Finset Q)
    (t γ K𝔠 : ℝ) (𝔠 : (T → F) → ℂ) : Prop where
  /-- `𝔠` is Borel. -/
  measurable : Measurable 𝔠
  /-- `𝔠` vanishes unless the field is below the threshold on the bonds of `Y₀(𝐃)`. -/
  eq_zero_of_le : ∀ A, (∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t ≤ ν (A b)) → 𝔠 A = 0
  /-- `|𝔠(A)| ≤ K_𝔠 e^{½γ‖A‖²}`. -/
  norm_le : ∀ A, ‖𝔠 A‖ ≤ K𝔠 * Real.exp (1 / 2 * γ * ∑ b ∈ K.bondsIn Z₀, ‖A b‖ ^ 2)

/-- A factor `𝔠` of `eq:activity-term-general` is one for every larger `K_𝔠`. -/
theorem FluctuationGeometry.IsActivityFactor.mono_const {T F ι 𝔊 Q : Type*} [Fintype T]
    [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    {K : FluctuationGeometry T ι 𝔊 Q} {ν : Seminorm ℝ F} {𝒟 : Finset ι} {Z₀ : Finset Q}
    {t γ K𝔠 K𝔠' : ℝ} {𝔠 : (T → F) → ℂ} (h : K.IsActivityFactor ν 𝒟 Z₀ t γ K𝔠 𝔠)
    (hK : K𝔠 ≤ K𝔠') : K.IsActivityFactor ν 𝒟 Z₀ t γ K𝔠' 𝔠 :=
  ⟨h.measurable, h.eq_zero_of_le, fun A ↦
    (h.norm_le A).trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩

namespace FluctuationData

variable {T F P ι 𝔊 Q Q' W : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] (D : FluctuationData T F P ι 𝔊 E) {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

/-- **`f_{𝐃,P,𝔠}(s)`** (Core, `lem:activity-term`): the function `f(Z₀; s)` of
`def:fluctuation-activities`(iv) formed with the integrand `𝔠 𝖬_𝐃 𝒳` (`factorTerm`), at the
parameter `λ = l` of the data and of the operators, with a mean `a` (`def:data-mean`(ii); `a = 0`
for the Core's `f_{𝐃,P,𝔠}`). -/
def factorParamTerm (l : P) (a : (T → F) × (T → F)) (𝔠 : (T → F) → ℂ) (𝒟 : Finset ι)
    (Z₀ : Finset Q) (s : Q' → ℂ) : E' :=
  paramIntegral K c (O l) a Z₀ (D.factorTerm m l 𝔠 𝒟) s

/-- `f_{𝐃,P,𝔠}` is `f` of the integrand with the factor `𝔠`. -/
theorem factorParamTerm_def (l : P) (a : (T → F) × (T → F)) (𝔠 : (T → F) → ℂ) (𝒟 : Finset ι)
    (Z₀ : Finset Q) (s : Q' → ℂ) :
    D.factorParamTerm K m c O l a 𝔠 𝒟 Z₀ s =
      paramIntegral K c (O l) a Z₀ (D.factorTerm m l 𝔠 𝒟) s :=
  rfl

/-- **`f_{𝐃,P}(s)`** (Core, `lem:activity-term`): the function `f(Z₀; s)` with `𝖥(Z₀; A)` replaced
by the term of `(𝐃, P)` in `eq:mayer-resummed`, `Z₀ = Z₀(𝐃, P)`: the term `f_{𝐃,P,𝔠}` of the
factor `𝔠` of the cut-offs of the pair. -/
def pairParamTerm [Fintype 𝔊] (l : P) (a : (T → F) × (T → F)) (𝒟 : Finset ι) (B : Finset T) :
    (Q' → ℂ) → E' :=
  D.factorParamTerm K m c O l a (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟 (K.pairUnion 𝒟 B)

/-- `f_{𝐃,P}` is `f` of the term of the pair in `eq:mayer-resummed`. -/
theorem pairParamTerm_def [Fintype 𝔊] (l : P) (a : (T → F) × (T → F)) (𝒟 : Finset ι)
    (B : Finset T) (s : Q' → ℂ) :
    D.pairParamTerm K m c O l a 𝒟 B s =
      paramIntegral K c (O l) a (K.pairUnion 𝒟 B) (D.pairTerm K m l 𝒟 B) s :=
  rfl

/-- **`f(Z₀; s)` is the sum of the terms `f_{𝐃,P}(s)`** over the pairs with `Z₀(𝐃, P) = Z₀`
(`FluctuationGeometry.pairSum`; Core, the remark before `lem:activity-term`: "the activity of a
polymer is a sum of terms"), where the integrals of the terms converge. -/
theorem paramTerm_eq_sum_pairParamTerm [Fintype ι] [Fintype 𝔊] (l : P) (a : (T → F) × (T → F))
    (Z₀ : Finset Q) (s : Q' → ℂ)
    (h : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ →
      (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
        (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict a)
        fun A ↦ D.pairTerm K m l 𝒟 B (extendByZero ℝ F (↑) A)) :
    D.paramTerm K m c O l a Z₀ s = K.pairSum (fun 𝒟 B ↦ D.pairParamTerm K m c O l a 𝒟 B s) Z₀ := by
  rw [paramTerm_def, paramIntegral_def]
  simp_rw [resummedTerm, FluctuationGeometry.pairSum_def]
  rw [ConditioningOperators.condIntegral_finsetSum _ ?_]
  · refine Finset.sum_congr rfl (FluctuationGeometry.forall_mem_pairsOf.2 fun 𝒟 B _ hZ ↦ ?_)
    rw [pairParamTerm_def, hZ, paramIntegral_def]
  · exact FluctuationGeometry.forall_mem_pairsOf.2 h

/-- **The conclusion of `lem:activity-term` for a term `f_{𝐃,P,𝔠}`** on a set `U` of `(s, λ)`,
with a mean `a(λ)` (`def:data-mean`(ii); `a = 0` for `lem:activity-term`, and the terms of
`lem:data-mean`(iii) otherwise): the term is defined (its integrals converge,
`ConditioningOperators.IsCondIntegrable`), it is holomorphic in `(s, λ)`, and its norm is at
most `C`. -/
structure IsFactorTermBoundedOn [NormedAddCommGroup P] [NormedSpace ℂ P]
    (a : P → (T → F) × (T → F)) (𝔠 : (T → F) → ℂ) (𝒟 : Finset ι) (Z₀ : Finset Q)
    (U : Set ((Q' → ℂ) × P)) (C : ℝ) : Prop where
  /-- The integrals of the term converge. -/
  isCondIntegrable : ∀ s l, (s, l) ∈ U → (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀)
    (Prod.map (K.bondsIn Z₀).restrict (K.bondsIn Z₀).restrict (a l))
    fun A ↦ D.factorTerm m l 𝔠 𝒟 (extendByZero ℝ F (↑) A)
  /-- The term is holomorphic in `(s, λ)`. -/
  differentiableOn :
    DifferentiableOn ℂ (fun p ↦ D.factorParamTerm K m c O p.2 (a p.2) 𝔠 𝒟 Z₀ p.1) U
  /-- The bound of the term. -/
  norm_le : ∀ s l, (s, l) ∈ U → ‖D.factorParamTerm K m c O l (a l) 𝔠 𝒟 Z₀ s‖ ≤ C

variable {D} [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, MeasurableSpace (E G)] [Fintype 𝔊]
  {K}

omit [DecidableEq T] [FiniteDimensional ℝ F] [BorelSpace F] in
/-- **The factor of the cut-offs of a pair is a factor `𝔠` with `K_𝔠 = e^{-½γr²#P}`**, `r = t/2`
(Core, the proof of `lem:activity-term`, step D): it is Borel, it vanishes unless the field is
below `t` on `Y₀(𝐃)` and at least `r` on `P`, and it is at most `1`, so that
`|𝔠(A)| ≤ e^{-½γr²#P} e^{½γ‖A‖²}`, the bonds of `P` being bonds of `Z₀(𝐃, P)` and `|X| ≥ ‖X‖`. -/
theorem IsData.isActivityFactor_cutoffFactor {Y : DomainGeometry T ι} {ν : Seminorm ℝ F}
    {𝓛 : Set P} {κ E₀ εV t γ : ℝ} (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (hν : ∀ X, ν X ≤ ‖X‖)
    (ht : 0 < t) (hγ : 0 ≤ γ) (𝒟 : Finset ι) (B : Finset T) :
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t γ
      (Real.exp (-(1 / 2 * γ * (t / 2) ^ 2 * B.card)))
      fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ) := by
  refine ⟨Complex.measurable_ofReal.comp (hD.measurable_cutoffFactor 𝒟 B),
    fun A ⟨b, hb, h⟩ ↦ by simp [hD.cutoffFactor_eq_zero_of_le hb h], fun A ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  by_cases hA : ∃ b ∈ B, ν (A b) < t / 2
  · obtain ⟨b, hb, h⟩ := hA
    rw [hD.cutoffFactor_eq_zero_of_lt hb h, abs_zero]
    positivity
  push Not at hA
  refine (hD.abs_cutoffFactor_le_one 𝒟 B A).trans ?_
  rw [← Real.exp_add, Real.one_le_exp_iff]
  have hsq : (t / 2) ^ 2 * B.card ≤ ∑ b ∈ K.bondsIn (K.pairUnion 𝒟 B), ‖A b‖ ^ 2 := by
    calc (t / 2) ^ 2 * B.card = ∑ _b ∈ B, (t / 2) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ B, ‖A b‖ ^ 2 := Finset.sum_le_sum fun b hb ↦
          pow_le_pow_left₀ (by linarith) ((hA b hb).trans (hν _)) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (K.subset_bondsIn_pairUnion 𝒟 B)
          fun _ _ _ ↦ by positivity
  linarith [mul_le_mul_of_nonneg_left hsq hγ]

end FluctuationData

/-! ### `lem:activity-term` -/

/-- **`eq:activity-conditions` and the conditions on the numbers of `lem:activity-term`** (Core):
`M ≥ 1` (the side of the cubes; the Core's is an integer), `κ ≥ κ₂`, `κ₁ ≥ 1`, and
`δ_I M ≥ 2¹⁷(κ₁ + 1)`, `C_A e^{32(κ₁+1)} e^{-c_A M} ≤ c_A M⁻⁴`, `2 ε_V M⁸ ≤ c_A`. -/
structure ActivityConditions (κ κ₁ δI M εV cA CA : ℝ) : Prop where
  /-- `M ≥ 1`. -/
  one_le_M : 1 ≤ M
  /-- `κ ≥ κ₂`. -/
  kappa2_le : PolymerGrid.kappa2 ≤ κ
  /-- `κ₁ ≥ 1`. -/
  one_le_κ₁ : 1 ≤ κ₁
  /-- `eq:activity-conditions`, first. -/
  le_δI_mul : 2 ^ 17 * (κ₁ + 1) ≤ δI * M
  /-- `eq:activity-conditions`, second. -/
  exp_le : CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) ≤ cA / M ^ 4
  /-- `eq:activity-conditions`, third. -/
  εV_le : 2 * εV * M ^ 8 ≤ cA

/-- The side of the cubes is positive. -/
theorem ActivityConditions.M_pos {κ κ₁ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) : 0 < M :=
  zero_lt_one.trans_le h.one_le_M

/-- The radius `e^{κ₁+1}` of the polydisc exceeds `1`, so that the polydisc contains the box
`[0, 1]^σ` of the coefficients `f_σ`. -/
theorem ActivityConditions.one_lt_exp {κ κ₁ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) : 1 < Real.exp (κ₁ + 1) :=
  Real.one_lt_exp_iff.2 (by linarith [h.one_le_κ₁])

/-- The points of the unit box at `0` lie in the polydisc of all the parameters outside the
centre, of the radius `e^{κ₁+1}` of `lem:activity-term`. -/
theorem ActivityConditions.unitBox_subset_activityPolydisc_compl {κ κ₁ δI M εV cA CA : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) {n : ℕ} [NeZero n] {g G : CubeGrid n}
    (Z₀ : Finset g.Idx) (σ : Finset G.Idx) :
    ParamExp.unitBox σ 0 ⊆ CubeGrid.activityPolydisc g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ
      (Real.exp (κ₁ + 1)) :=
  CubeGrid.unitBox_subset_activityPolydisc_compl Z₀ σ h.one_lt_exp

/-- The conditions on the numbers hold for every smaller `C_A`. -/
theorem ActivityConditions.mono_CA {κ κ₁ δI M εV cA CA CA' : ℝ}
    (h : ActivityConditions κ κ₁ δI M εV cA CA) (hCA : CA' ≤ CA) :
    ActivityConditions κ κ₁ δI M εV cA CA' :=
  { h with exp_le := h.exp_le.trans' (by gcongr) }

/-- **The setting of `lem:activity-term`** (Core), for numbers `c_A`, `C_A`: data of a fluctuation
integral on the bonds `T` (`FluctuationData.IsData`, with positive constants `E₀`, `ε_V`, `t`, an
open set `𝓛` of parameters, and the Core's `√N |X| ≥ ‖X‖`), with the marked factors on their cubes
and bounded by `X_sup` below the threshold, on a cube geometry `K` with the properties of the
Core's grid (`FluctuationGeometry.IsCoreGeometry`, with the constant `c_dom` of `eq:domain-sum`),
and the conditions on the numbers (`ActivityConditions`). -/
structure IsActivitySetting {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι]
    [Fintype 𝔊] [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (K : FluctuationGeometry T ι 𝔊 Q) (D : FluctuationData T F P ι 𝔊 E)
    (m : ContinuousMultilinearMap ℂ E E') (ν : Seminorm ℝ F) (𝓛 : Set P)
    (κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ) : Prop
    extends K.IsCoreGeometry M κ PolymerGrid.D7, ActivityConditions κ κ₁ δI M εV cA CA where
  /-- The data of the fluctuation integral. -/
  isData : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t
  /-- The marked factors live on their cubes. -/
  isMarkedOn : D.IsMarkedOn K
  /-- The set of parameters `λ` is open. -/
  isOpen : IsOpen 𝓛
  /-- `E₀ > 0`. -/
  E₀_pos : 0 < E₀
  /-- `ε_V > 0`. -/
  εV_pos : 0 < εV
  /-- `t > 0`. -/
  t_pos : 0 < t
  /-- The norm of the Lie algebra is at most that of the fibre: the Core's `‖X‖ ≤ √N |X|`, `|X|` its
  normalised norm.  The norm of `F` is `√N |X|`, so that the growth `e^{½γ₂‖A‖²}` of the
  factors `𝔠` (`FluctuationGeometry.IsActivityFactor`) is the Core's `e^{½Nγ₂‖A‖²}`, in which
  `‖A‖² = Σ_b |A(b)|²` is the normalised norm: the exponent is the same number. -/
  le_norm : ∀ X, ν X ≤ ‖X‖
  /-- The bound `X_sup` of the marked factors below the threshold. -/
  norm_marked_le : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ G, ∀ b ∈ D.markedBonds G, ν (A b) < t) →
    ‖m fun G ↦ D.marked G l A‖ ≤ Xsup

/-- **The bound of `lem:activity-term`**, the right side of `eq:activity-term-general`:
`X_sup K_𝔠 e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y`, `α₄ = c_A E₀ M⁻⁸`,
`R_Y = α₄/(E₀ ε_V) e^{4/5 κ d_n(Y)}`. -/
def activityBound {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι)
    (Z₀ : Finset Q) (κ E₀ εV M Xsup K𝔠 cA : ℝ) : ℝ :=
  Xsup * K𝔠 * Real.exp Z₀.card * ∏ y ∈ 𝒟, 4 * Real.exp (cA * E₀ / M ^ 8) /
    (cA * E₀ / M ^ 8 / (E₀ * εV) * Real.exp (4 / 5 * κ * K.size y))

section ActivityBound

variable {T ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q) (𝒟 : Finset ι) (Z₀ : Finset Q)
  {κ E₀ εV M Xsup K𝔠 cA : ℝ}

/-- The bound of `lem:activity-term` is nonnegative. -/
theorem activityBound_nonneg (hX : 0 ≤ Xsup) (hK : 0 ≤ K𝔠) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀)
    (hεV : 0 ≤ εV) : 0 ≤ activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- The bound of `lem:activity-term` is linear in `K_𝔠`. -/
theorem activityBound_mul (a : ℝ) :
    activityBound K 𝒟 Z₀ κ E₀ εV M Xsup (a * K𝔠) cA =
      a * activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA := by
  simp only [activityBound]
  ring

/-- The bound of `lem:activity-term` grows with `K_𝔠`. -/
theorem activityBound_mono (hX : 0 ≤ Xsup) (hcA : 0 ≤ cA) (hE₀ : 0 ≤ E₀) (hεV : 0 ≤ εV) :
    Monotone fun K𝔠 ↦ activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA :=
  fun K𝔠 K𝔠' h ↦ by
    simp only
    rw [← mul_one K𝔠, ← mul_one K𝔠', activityBound_mul, activityBound_mul]
    exact mul_le_mul_of_nonneg_right h (activityBound_nonneg K 𝒟 Z₀ hX zero_le_one hcA hE₀ hεV)

end ActivityBound

/-! ### The factor of the cut-offs -/

/-- **The weight `e^{-½γ₂r²}` of the cut-offs** (Core, `lem:activity-term`, step D;
`lem:activity-sum`(i)), with `γ₂ = c_A M⁻⁴` and `r = t/2`: the factor of the cut-offs of a pair
`(𝐃, P)` has `K_𝔠 = (e^{-½γ₂r²})^{#P}` (`IsActivitySetting.isActivityFactor_cutoffFactor`). -/
def cutoffWeight (cA M t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2))

/-- `e^{-½γ₂r²} > 0`. -/
theorem cutoffWeight_pos {M cA t : ℝ} : 0 < cutoffWeight cA M t :=
  Real.exp_pos _

/-- `e^{-½γ₂r²} ≤ 1`. -/
theorem cutoffWeight_le_one {M cA t : ℝ} (hcA : 0 ≤ cA) : cutoffWeight cA M t ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- `(e^{-½γ₂r²})^k = e^{-½γ₂r²k}`. -/
theorem cutoffWeight_pow {M cA t : ℝ} (k : ℕ) :
    cutoffWeight cA M t ^ k = Real.exp (-(1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2 * k)) := by
  rw [cutoffWeight, ← Real.exp_nat_mul]
  ring_nf

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}

section Normed

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- The setting of `lem:activity-term` holds for every smaller `C_A`. -/
theorem mono_CA {CA' : ℝ} (hCA : CA' ≤ CA) :
    IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA' :=
  { hS with toActivityConditions := hS.toActivityConditions.mono_CA hCA }

/-- `c_A > 0`: `2 ε_V M⁸ ≤ c_A` (`eq:activity-conditions`) with `ε_V, M > 0`. -/
theorem cA_pos : 0 < cA :=
  lt_of_lt_of_le (by have := hS.εV_pos; have := hS.M_pos; positivity) hS.εV_le

/-- `X_sup ≥ 0`: it bounds the norm of the marked factors at the field `0`, which lies below the
threshold `t > 0`. -/
theorem Xsup_nonneg {l : P} (hl : l ∈ 𝓛) : 0 ≤ Xsup :=
  (norm_nonneg _).trans (hS.norm_marked_le l hl 0 fun _ _ _ ↦ by simpa using hS.t_pos)

end Normed

section Inner

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- **The factor of the cut-offs of a pair is a factor `𝔠` of `lem:activity-term`** (Core, step D
of its proof), with `K_𝔠 = (e^{-½γ₂r²})^{#P}`, `γ₂ = c_A M⁻⁴`, `r = t/2`
(`FluctuationData.IsData.isActivityFactor_cutoffFactor`). -/
theorem isActivityFactor_cutoffFactor (𝒟 : Finset ι) (B : Finset T) :
    K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (cutoffWeight cA M t ^ #B)
      fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ) := by
  classical
  rw [cutoffWeight_pow]
  exact hS.isData.isActivityFactor_cutoffFactor hS.le_norm hS.t_pos
    (div_nonneg hS.cA_pos.le (by positivity)) 𝒟 B

end Inner

end IsActivitySetting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The numbers `c_A ∈ (0, 1]` and `C_A ≥ 2` of `lem:activity-term`** (Core), for the fibre `c`
(the Core's `𝔤 ⊂ 𝔤^c`) and the numbers `γ_f` and `C_B` of the bounds of the operators
(`ConditioningOperators.IsWalkBoundedOn`; in the Core they depend on `L` and `G`).  In the setting
of the lemma (`IsActivitySetting`; the marked factors have values in spaces of finite dimension
with their Borel sets, `def:fluctuation-data`(iii)), let `(𝐃, P)` be a pair with `Z₀ = Z₀(𝐃, P)`
nonempty, `σ` a set of cubes of the coarser grid `G` (`π_{n+1}`) outside the centre `Z'₀`, and let
the operators satisfy the bounds of the walk expansions on the polydisc `|s(Δ)| < e^{κ₁+1}`,
`Δ ∈ σ`, times `𝓛`, with `η = c_A M⁻⁴` (`IsActivityOperators`).  Then for every Borel `𝔠` which
vanishes unless `ν(A(b)) < t` on the bonds of `Y₀(𝐃)` and satisfies `|𝔠(A)| ≤ K_𝔠 e^{½γ₂‖A‖²}`
(`FluctuationGeometry.IsActivityFactor`, with `γ₂ = c_A M⁻⁴`), the term `f_{𝐃,P,𝔠}(s)` is defined
(its integrals converge), holomorphic in `(s, λ)`, and satisfies `eq:activity-term-general`
(`FluctuationData.IsFactorTermBoundedOn`).

The last statement of the lemma, the continuity of `f_{𝐃,P,𝔠}(s)` in a parameter `h` of the data
(the step F of its proof), is not part of this property; it is
`IsActivitySetting.continuousWithinAt_factorParamTerm` (`Core/ActivityContinuity.lean`), for `c_A`
below the threshold of `Core/ActivityTermConstants.lean`.

The types of the setting are quantified in a universe `u`. -/
structure IsActivityTermConstants (c : FibrePairing F W) (γf CB cA CA : ℝ) : Prop where
  /-- `c_A > 0`. -/
  cA_pos : 0 < cA
  /-- `c_A ≤ 1`. -/
  cA_le_one : cA ≤ 1
  /-- `C_A ≥ 2`. -/
  two_le_CA : 2 ≤ CA
  /-- `eq:activity-term-general`, with the holomorphy and the convergence of the integrals. -/
  bound : ∀ {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
    [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
    [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
    [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
    {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
    {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
    {κ E₀ εV t κ₁ δI M Xsup K𝔠 : ℝ}
    {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx}
    {σ : Finset G.Idx} {𝒟 : Finset ι} {B : Finset T} {𝔠 : (T → F) → ℂ},
    IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA →
    B ⊆ K.outerBonds 𝒟 → K.pairUnion 𝒟 B = Z₀ → Z₀.Nonempty →
    Disjoint σ (CubeGrid.activityCentre g G Z₀) →
    IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB →
    K.IsActivityFactor ν 𝒟 Z₀ t (cA / M ^ 4) K𝔠 𝔠 →
    D.IsFactorTermBoundedOn K m c O 0 𝔠 𝒟 Z₀ (CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛)
      (activityBound K 𝒟 Z₀ κ E₀ εV M Xsup K𝔠 cA)

namespace IsActivityTermConstants

variable {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {n : ℕ} [NeZero n]
  {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
  {σ : Finset G.Idx} {𝒟 : Finset ι} {B : Finset T}

/-- **The property of `lem:activity-term` holds for every larger `C_A`**: `C_A` enters only the
hypothesis `C_A e^{32(κ₁+1)} e^{-c_A M} ≤ c_A M⁻⁴` of `eq:activity-conditions`. -/
theorem mono_CA {CA' : ℝ} (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hCA : CA ≤ CA') :
    IsActivityTermConstants.{u} c γf CB cA CA' :=
  ⟨hc.cA_pos, hc.cA_le_one, hc.two_le_CA.trans hCA, fun hS ↦ hc.bound (hS.mono_CA hCA)⟩

section Pair

variable (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hB : B ⊆ K.outerBonds 𝒟)
  (hZ₀ : (K.pairUnion 𝒟 B).Nonempty)
  (hσ : Disjoint σ (CubeGrid.activityCentre g G (K.pairUnion 𝒟 B)))
  (hO : IsActivityOperators c K O (K.pairUnion 𝒟 B) σ κ₁ 𝓛 γf (cA / M ^ 4) CB)

include hc hS hB hZ₀ hσ hO

/-- **`eq:activity-term`** (Core, `lem:activity-term`): in the setting of the lemma, the term
`f_{𝐃,P}(s)` is defined, holomorphic in `(s, λ)`, and
`‖f_{𝐃,P}(s)‖ ≤ X_sup e^{-½γ₂r²#P} e^{#(Z₀)} Π_{Y ∈ 𝐃} 4e^{α₄}/R_Y`, with `γ₂ = c_A M⁻⁴`,
`r = t/2`; the factor `e^{-½γ₂r²#P}` is `(e^{-½γ₂r²})^{#P}` (`cutoffWeight`, `cutoffWeight_pow`).
As in the Core's proof (step D), it is `eq:activity-term-general` for the factor of the cut-offs
(`IsActivitySetting.isActivityFactor_cutoffFactor`). -/
theorem isFactorTermBoundedOn_pair :
    D.IsFactorTermBoundedOn K m c O 0 (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟
      (K.pairUnion 𝒟 B) (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛)
      (activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (cutoffWeight cA M t ^ #B) cA) :=
  hc.bound hS hB rfl hZ₀ hσ hO (hS.isActivityFactor_cutoffFactor 𝒟 B)

variable {s : G.Idx → ℂ} {l : P}

/-- `lem:activity-term`: the integrals of the term `f_{𝐃,P}(s)` converge. -/
theorem isCondIntegrable_pairTerm
    (hp : (s, l) ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛) :
    (O l (K.pairUnion 𝒟 B) s).IsCondIntegrable c (K.bondsIn (K.pairUnion 𝒟 B)) 0
      fun A ↦ D.pairTerm K m l 𝒟 B (extendByZero ℝ F (↑) A) :=
  (hc.isFactorTermBoundedOn_pair hS hB hZ₀ hσ hO).isCondIntegrable s l hp

/-- `lem:activity-term`: the term `f_{𝐃,P}` is holomorphic in `(s, λ)`. -/
theorem differentiableOn_pairParamTerm :
    DifferentiableOn ℂ (fun p ↦ D.pairParamTerm K m c O p.2 0 𝒟 B p.1)
      (CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛) :=
  (hc.isFactorTermBoundedOn_pair hS hB hZ₀ hσ hO).differentiableOn

/-- **`eq:activity-term`**: the bound of the term `f_{𝐃,P}(s)`. -/
theorem norm_pairParamTerm_le
    (hp : (s, l) ∈ CubeGrid.activityDomain g G (K.pairUnion 𝒟 B) σ κ₁ 𝓛) :
    ‖D.pairParamTerm K m c O l 0 𝒟 B s‖ ≤
      activityBound K 𝒟 (K.pairUnion 𝒟 B) κ E₀ εV M Xsup (cutoffWeight cA M t ^ #B) cA :=
  (hc.isFactorTermBoundedOn_pair hS hB hZ₀ hσ hO).norm_le s l hp

end Pair

/-- **`f(Z₀; s)` is the sum of the terms `f_{𝐃,P}(s)` on the polydisc**, in the setting of
`lem:activity-term`: the sum over the pairs with `Z₀(𝐃, P) = Z₀`, every term of which is defined
by the lemma. -/
theorem paramTerm_eq_sum_pairParamTerm (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) {Z₀ : Finset g.Idx}
    (hZ₀ : Z₀.Nonempty) (hσ : Disjoint σ (CubeGrid.activityCentre g G Z₀))
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB) {s : G.Idx → ℂ} {l : P}
    (hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) :
    D.paramTerm K m c O l 0 Z₀ s = K.pairSum (fun 𝒟 B ↦ D.pairParamTerm K m c O l 0 𝒟 B s) Z₀ := by
  refine FluctuationData.paramTerm_eq_sum_pairParamTerm D K m c O l 0 Z₀ s fun 𝒟 B hB hZ ↦ ?_
  subst hZ
  exact hc.isCondIntegrable_pairTerm hS hB hZ₀ hσ hO hp

end IsActivityTermConstants

end CoreLean.WilsonLoop
