module

public import CoreLean.NearChainTwo
public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellEnergy
public import CoreLean.WilsonLoop.Core.EvaluationRoots
public import CoreLean.WilsonLoop.Core.FieldTermDerivatives
public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import CoreLean.WilsonLoop.Core.PartialTotal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The second derivative of a part of the terms as a form of the fine field

For a family `𝐄` of terms of the scale `j` and a finite set `D y` of domains for every point `y` of
`T^{(j)}` let

`H_D(A, A') = ∑_y ∑_{X ∈ D y} D²[𝐀 ↦ 𝐄(X, (e^{i a₀ 𝐀}, J(e^{i a₀ 𝐀})), y)](0)[A, A']`,

a complex bilinear form of the fields `A`, `A'` with values in `𝔤^c`. In Core `lem:cell-energy` the
forms `H_{X,z}` of `eq:cell-energy` are its terms: for the domains of a cell, the energy
`𝔈_□(F̂)` is `H_D(L^{F̂}, L^{F̂})`, the counterterm being a part of the family. The polarisation of
the same terms is `H_D` at the derivatives of the minimal configurations, since the terms have no
first derivative at `0`. As `H_D` vanishes on the gradients, only the fine fields up to a gradient
enter. The Core compares the two in this way ("The fine field"), and `lem:cell-smooth` uses the
bilinear form.

## Main definitions

* `CoreLean.WilsonLoop.fieldForm`: the form `H_D`, complex bilinear.

## Main statements

* `CoreLean.WilsonLoop.HasRealFieldBounds.fieldForm_comm`, `fieldForm_gradient`,
  `fieldForm_add_gradient`: it is symmetric, and does not see the gradients.
* `CoreLean.WilsonLoop.HasRealFieldBounds.partialForm_eq_fieldForm`: the polarisation of a part of
  the terms is the form at the derivatives of the minimal configurations.
* `CoreLean.WilsonLoop.HasRealFieldBounds.norm_fieldForm_sub_le`: the difference of its values at
  two fields, in the numbers of `eq:shift-domain` of the fields.
* `CoreLean.WilsonLoop.HasRealFieldBounds.iteratedDeriv_two_sum_sumIn`: its value at `(A, A)` for a
  family of a cube system, as a second derivative of the sums of the family.
* `CoreLean.WilsonLoop.RegularFamily.cellEnergy_eq_fieldForm`: `𝔈_□(F̂)` is the form at `L^{F̂}`.

## References

* Core `lem:cell-energy` ("The fine field"), `eq:cell-energy`, `lem:cell-smooth`,
  `def:polarisation`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {j : ℕ}

/-- The second derivative of a holomorphic function along a real line through `0`. -/
private theorem iteratedDeriv_two_comp_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (v : E) :
    iteratedDeriv 2 (fun s : ℝ ↦ f ((s : ℂ) • v)) 0 = fderiv ℂ (fderiv ℂ f) 0 v v := by
  have hg : ContDiffAt ℂ 2 (fun s : ℂ ↦ f (s • v)) ((0 : ℝ) : ℂ) := by
    have hf' : AnalyticAt ℂ f (((0 : ℝ) : ℂ) • v) := by rwa [Complex.ofReal_zero, zero_smul]
    exact ContDiffAt.comp (g := f) (f := fun s : ℂ ↦ s • v) _ hf'.contDiffAt
      (contDiffAt_id.smul contDiffAt_const)
  have h := (hf.contDiffAt (n := 2)).iteratedDeriv_comp_line v le_rfl
  simp only [zero_add] at h
  rw [hg.iteratedDeriv_comp_ofReal, Complex.ofReal_zero, h, iteratedFDeriv_two_apply]

/-- **The second derivative at `0` of a part of the terms as a function of the fine field** (Core
`eq:cell-energy`): `∑_y ∑_{X ∈ D y} H_{X,y}[A, B]`, `H_{X,y}` the second derivative at `0` of
`𝐀 ↦ 𝐄(X, (e^{i a₀ 𝐀}, J(e^{i a₀ 𝐀})), y)`, as a complex bilinear form of the fields with values in
`𝔤^c`. -/
def fieldForm (hG : G.LieInput) (E : TermFamily (N := N) S)
    (D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))) :
    (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) →ₗ[ℂ]
      (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun A B ↦ ∑ y, ∑ X ∈ D y,
      iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![A, B])
    (fun A A' B ↦ by simp [iteratedFDeriv_two_apply, Finset.sum_add_distrib])
    (fun t A B ↦ by simp [iteratedFDeriv_two_apply, Finset.mul_sum])
    (fun A B B' ↦ by simp [iteratedFDeriv_two_apply, Finset.sum_add_distrib])
    (fun t A B ↦ by simp [iteratedFDeriv_two_apply, Finset.mul_sum])

variable {hG : G.LieInput} {Q : PairSetting hG S} {hj : j ≤ S.k} {E : TermFamily (N := N) S}
  {ρ E₀ κ : ℝ} {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}

local notation "𝔽" => Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG

omit [NeZero N] in
/-- The field form in Core `lem:cell-energy` sums the Hessians at the base points. -/
theorem fieldForm_apply (A B : 𝔽) : fieldForm hG E D A B = ∑ y, ∑ X ∈ D y,
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![A, B] :=
  rfl

namespace HasRealFieldBounds

/-- The terms are holomorphic near the zero field. -/
theorem analyticAt_zero_of_nonneg (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    {y : Site (nn (hS S) S.mT S.k j)} {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y)) :
    AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) 0 :=
  h.analyticAt y X hX 0 ((xNorm_isSupOf hG X j Q.βd).zero_le.trans hρ)

/-- The form `fieldForm` is symmetric. -/
theorem fieldForm_comm (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A B : 𝔽) :
    fieldForm hG E D A B = fieldForm hG E D B A := by
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun X hX ↦ ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  exact (h.analyticAt_zero_of_nonneg hρ (hD y hX)).contDiffAt.isSymmSndFDerivAt (n := ⊤) (by simp)
    A B

/-- **The form vanishes on the gradients**, for simple `𝔤` (Core `lem:cell-energy`, "The fine
field"): each term is gauge invariant. -/
theorem fieldForm_gradient (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (l : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) (A : 𝔽) :
    fieldForm hG E D (fun μ x ↦ l (x + unit _ μ) - l x) A = 0 := by
  rw [fieldForm_apply]
  exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun X hX ↦
    h.iteratedFDeriv_two_fieldTerm_gradient hρ hsimple y (hD y hX) l A

/-- Two fields which differ by a gradient have the same value of the form. -/
theorem fieldForm_add_gradient (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    {A B : 𝔽} {l : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (hA : ∀ μ x, A μ x = B μ x + (l (x + unit _ μ) - l x)) :
    fieldForm hG E D A A = fieldForm hG E D B B := by
  have hA' : A = B + fun μ x ↦ l (x + unit _ μ) - l x := funext fun μ ↦ funext fun x ↦ hA μ x
  have h₁ := h.fieldForm_gradient hρ hsimple hD l
  have h₂ (C : 𝔽) := (h.fieldForm_comm hρ.le hD C _).trans (h₁ C)
  rw [hA']
  simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]

/-- **The polarisation of a part of the terms is the form at the derivatives of the minimal
configurations** (Core `lem:cell-energy`, "The fine field"): the second derivative along the curve
of the minimal configurations is that in its tangent, since each term has no first derivative at the
trivial pair. -/
theorem partialForm_eq_fieldForm (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (c : ZoneChart S Q univ j hj) (B B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    partialForm S c E D B B' =
      fieldForm hG E D (fderiv ℂ (zoneHK c) 0 B) (fderiv ℂ (zoneHK c) 0 B') := by
  have hr := Q.C_d_mul_cubeEps_pos
  have hH : ∀ᶠ B in 𝓝 0, AnalyticAt ℂ (zoneHK c) B := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with B hB
    exact zoneHK_analyticAt c (mem_ball_zero_iff.1 hB)
  have ha (y) (X) (hX : X ∈ D y) : ∀ᶠ A in 𝓝 (zoneHK c 0),
      AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) A := by
    rw [zoneHK_zero]
    exact (h.analyticAt_zero_of_nonneg hρ.le (hD y hX)).eventually_analyticAt
  have he : partialPhi S c E D =ᶠ[𝓝 0]
      fun B ↦ ∑ y, ∑ X ∈ D y, (fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c) B := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with B hB
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun X _ ↦
      nearTerm_eq c E X _ (mem_ball_zero_iff.1 hB)
  have hcd (y) (X) (hX : X ∈ D y) :
      ContDiffAt ℂ 2 (fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c) 0 :=
    ((ha y X hX).self_of_nhds.comp hH.self_of_nhds).contDiffAt
  rw [partialForm, (he.iteratedFDeriv ℂ 2).eq_of_nhds,
    iteratedFDeriv_finsetSum_apply fun y _ ↦ ContDiffAt.sum fun X hX ↦ hcd y X hX, sum_apply,
    fieldForm_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iteratedFDeriv_finsetSum_apply (hcd y), sum_apply]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [iteratedFDeriv_two_comp_analytic (ha y X hX) hH, zoneHK_zero,
    h.fderiv_fieldTerm_zero hρ hsimple y (hD y hX), zero_apply, add_zero]

/-- The form at `(A, A)` is the second derivative of the terms along the real line of `A`. -/
theorem iteratedDeriv_two_sum_fieldTerm (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A : 𝔽) :
    iteratedDeriv 2 (fun s : ℝ ↦
      ∑ y, ∑ X ∈ D y, fieldTerm hG E X (levelPoint S j y) ((s : ℂ) • A)) 0 =
        fieldForm hG E D A A := by
  have ha (y) (X) (hX : X ∈ D y) := h.analyticAt_zero_of_nonneg hρ (hD y hX)
  have hc (y) (X) (hX : X ∈ D y) := (ha y X hX).contDiffAt (n := 2)
  rw [iteratedDeriv_two_comp_ofReal_smul
    (f := fun A ↦ ∑ y, ∑ X ∈ D y, fieldTerm hG E X (levelPoint S j y) A)
    (Finset.analyticAt_fun_sum _ fun y _ ↦ Finset.analyticAt_fun_sum _ fun X hX ↦ ha y X hX),
    fieldForm_apply]
  refine (iteratedFDeriv_two_apply _ _ ![A, A]).symm.trans ?_
  rw [iteratedFDeriv_finsetSum_apply fun y _ ↦ ContDiffAt.sum fun X hX ↦ hc y X hX, sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iteratedFDeriv_finsetSum_apply (hc y), sum_apply]

/-- **The comparison of the form at two fields** (Core `lem:cell-energy`, "The fine field"): with
Cauchy's estimate for each term, the difference is bounded by the numbers `‖·‖_X` of `A - B` and
`B`. -/
theorem norm_fieldForm_sub_le (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A B : 𝔽) :
    ‖fieldForm hG E D A A - fieldForm hG E D B B‖ ≤ ∑ y, ∑ X ∈ D y,
      4 * (E₀ * Real.exp (-κ * linearSize S j X)) / ρ ^ 2 *
        (xNorm hG X j Q.βd (A - B) * (2 * xNorm hG X j Q.βd B + xNorm hG X j Q.βd (A - B))) := by
  have he : fieldForm hG E D A A - fieldForm hG E D B B =
      fieldForm hG E D (A - B) (A - B) + 2 * fieldForm hG E D (A - B) B := by
    obtain ⟨Z, rfl⟩ : ∃ Z, A = B + Z := ⟨A - B, by abel⟩
    simp only [add_sub_cancel_left, map_add, LinearMap.add_apply, h.fieldForm_comm hρ.le hD B Z]
    ring
  rw [he, fieldForm_apply, fieldForm_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X hX ↦ ?_)
  have h₁ := h.norm_iteratedFDeriv_two_fieldTerm_le hρ y (hD y hX) (A - B) (A - B)
  have h₂ := h.norm_iteratedFDeriv_two_fieldTerm_le hρ y (hD y hX) (A - B) B
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linear_combination h₁ + 2 * h₂

end HasRealFieldBounds

/-! ### The fields with values in `𝔤ᶜ` -/

namespace HasFieldBounds

/-- Special case of `HasRealFieldBounds.analyticAt_zero_of_nonneg`. -/
theorem analyticAt_zero_of_nonneg (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    {y : Site (nn (hS S) S.mT S.k j)} {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y)) :
    AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) 0 :=
  h.hasRealFieldBounds.analyticAt_zero_of_nonneg hρ hX

/-- Special case of `HasRealFieldBounds.fieldForm_comm`. -/
theorem fieldForm_comm (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A B : 𝔽) :
    fieldForm hG E D A B = fieldForm hG E D B A :=
  h.hasRealFieldBounds.fieldForm_comm hρ hD A B

/-- Special case of `HasRealFieldBounds.fieldForm_gradient`. -/
theorem fieldForm_gradient (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (l : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) (A : 𝔽) :
    fieldForm hG E D (fun μ x ↦ l (x + unit _ μ) - l x) A = 0 :=
  h.hasRealFieldBounds.fieldForm_gradient hρ hsimple hD l A

/-- Special case of `HasRealFieldBounds.fieldForm_add_gradient`. -/
theorem fieldForm_add_gradient (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    {A B : 𝔽} {l : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (hA : ∀ μ x, A μ x = B μ x + (l (x + unit _ μ) - l x)) :
    fieldForm hG E D A A = fieldForm hG E D B B :=
  h.hasRealFieldBounds.fieldForm_add_gradient hρ hsimple hD hA

/-- Special case of `HasRealFieldBounds.partialForm_eq_fieldForm`. -/
theorem partialForm_eq_fieldForm (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (c : ZoneChart S Q univ j hj) (B B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    partialForm S c E D B B' =
      fieldForm hG E D (fderiv ℂ (zoneHK c) 0 B) (fderiv ℂ (zoneHK c) 0 B') :=
  h.hasRealFieldBounds.partialForm_eq_fieldForm hρ hsimple hD c B B'

/-- Special case of `HasRealFieldBounds.iteratedDeriv_two_sum_fieldTerm`. -/
theorem iteratedDeriv_two_sum_fieldTerm (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 ≤ ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A : 𝔽) :
    iteratedDeriv 2 (fun s : ℝ ↦
      ∑ y, ∑ X ∈ D y, fieldTerm hG E X (levelPoint S j y) ((s : ℂ) • A)) 0 =
        fieldForm hG E D A A :=
  h.hasRealFieldBounds.iteratedDeriv_two_sum_fieldTerm hρ hD A

/-- Special case of `HasRealFieldBounds.norm_fieldForm_sub_le`. -/
theorem norm_fieldForm_sub_le (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) (A B : 𝔽) :
    ‖fieldForm hG E D A A - fieldForm hG E D B B‖ ≤ ∑ y, ∑ X ∈ D y,
      4 * (E₀ * Real.exp (-κ * linearSize S j X)) / ρ ^ 2 *
        (xNorm hG X j Q.βd (A - B) * (2 * xNorm hG X j Q.βd B + xNorm hG X j Q.βd (A - B))) :=
  h.hasRealFieldBounds.norm_fieldForm_sub_le hρ hD A B

end HasFieldBounds

/-! ### The energy of an affine field in a cell -/

section Cell

variable {C : CubeSystem} {j : ℕ} {hj : j + 1 ≤ C.k}

omit [NeZero N] in
/-- **The sum of the terms of a part at the pair of `e^{i a₀ 𝐀}`** is the sum of the family over the
domains in `Λ` with a base point in `T` (Core `eq:regular-sum`). -/
theorem RegularFamily.sum_fieldTerm_toTermFamily {hG : G.LieInput}
    (E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)) (Λ T : Finset (Site C.size))
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    ∑ y, ∑ X ∈ C.cellDomains hj Λ T y,
        fieldTerm hG E.toTermFamily X (levelPoint C.seqDom (j + 1) y) A =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn T, E.sumIn (C.spacing 0 : ℂ) hG Λ
        (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1) z := by
  rw [← E.sum_toTermFamily_restrictPair]
  have hU : (expMul (C.spacing 0 : ℂ) (C.ofLiftForm A) 1).cast C.size_eq_N0 =
      expMul (PairConcrete.aC C.seqDom) (liftForm hG A) (fun _ _ ↦ 1) := by
    rw [expMul_cast, C.cast_ofLiftForm, Config.cast_one, C.aC_seqDom]
    rfl
  rw [hU]
  rfl

/-- **The value of the form at `(A, A)` for a family of a cube system** (Core `eq:cell-energy`): the
second derivative at `s = 0` of the sum of the family over the domains in `Λ` with a base point in
`T`, at the pair of `e^{i a₀ s A}`. -/
theorem HasRealFieldBounds.iteratedDeriv_two_sum_sumIn {hG : G.LieInput}
    {Q : PairSetting hG C.seqDom} {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)}
    {ρ E₀ κ : ℝ} (h : HasRealFieldBounds Q hj E.toTermFamily ρ E₀ κ) (hρ : 0 ≤ ρ)
    (Λ T : Finset (Site C.size))
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    iteratedDeriv 2 (fun s : ℝ ↦ ∑ z ∈ (C.cells (j + 1) hj).pointsIn T,
        E.sumIn (C.spacing 0 : ℂ) hG Λ
          (expMul (C.spacing 0 : ℂ) ((s : ℂ) • C.ofLiftForm A) 1) z) 0 =
      fieldForm hG E.toTermFamily (C.cellDomains hj Λ T) A A := by
  have hs (s : ℂ) : s • C.ofLiftForm A = C.ofLiftForm (s • A) := by
    funext μ x
    simp only [CubeSystem.ofLiftForm, Form1.cast_apply_eq, liftForm, Pi.smul_apply,
      Submodule.coe_smul]
  rw [← h.iteratedDeriv_two_sum_fieldTerm hρ (C.cellDomains_subset _ _)]
  simp only [hs, RegularFamily.sum_fieldTerm_toTermFamily]

/-- **The energy of the affine field in a cell is the form of the terms at this field** (Core
`eq:cell-energy`): `𝔈_□(F̂) = H_D(L^{F̂}, L^{F̂})`, `D` the domains in `Q_c` with a base
point in the cell, for the family less its counterterm, on a torus of at least eight cells. Here
`F̂` may have its values in `𝔤^c`. -/
theorem RegularFamily.cellEnergy_eq_fieldForm {hG : G.LieInput} {Q : PairSetting hG C.seqDom}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {β ρ E₀ κ : ℝ}
    (h : HasRealFieldBounds Q hj (E.subAction β).toTermFamily ρ E₀ κ) (hρ : 0 ≤ ρ)
    (h8 : 8 * (C.pi (j + 1) hj).side ≤ C.size) (b : (C.pi (j + 1) hj).Idx) (x₀ : Site C.size)
    {F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ}
    {A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG}
    (hA : C.ofLiftForm A = constCurvatureForm (C.spacing 0) x₀ F) :
    E.cellEnergy (C.spacing 0) hG β (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4))
        ((C.pi (j + 1) hj).sites b) x₀ F =
      fieldForm hG (E.subAction β).toTermFamily (C.cellDomains hj
        (siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) ((C.pi (j + 1) hj).sites b)) A A := by
  rw [← h.iteratedDeriv_two_sum_sumIn hρ, hA, cellEnergy]
  simp only [E.cellSum_siteBox_eq_sum_sumIn (Nat.le_of_dvd (C.pi (j + 1) hj).side_pos
    (CubeSystem.cells_side_dvd_pi hj)) h8]

/-- Special case of `HasRealFieldBounds.iteratedDeriv_two_sum_sumIn`. -/
theorem HasFieldBounds.iteratedDeriv_two_sum_sumIn {hG : G.LieInput} {Q : PairSetting hG C.seqDom}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {ρ E₀ κ : ℝ}
    (h : HasFieldBounds Q hj E.toTermFamily ρ E₀ κ) (hρ : 0 ≤ ρ) (Λ T : Finset (Site C.size))
    (A : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule hG) :
    iteratedDeriv 2 (fun s : ℝ ↦ ∑ z ∈ (C.cells (j + 1) hj).pointsIn T,
        E.sumIn (C.spacing 0 : ℂ) hG Λ
          (expMul (C.spacing 0 : ℂ) ((s : ℂ) • C.ofLiftForm A) 1) z) 0 =
      fieldForm hG E.toTermFamily (C.cellDomains hj Λ T) A A :=
  h.hasRealFieldBounds.iteratedDeriv_two_sum_sumIn hρ Λ T A

end Cell

end WilsonLoop

end CoreLean
