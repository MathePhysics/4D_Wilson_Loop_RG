module

public import CoreLean.CubicGradient
public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.PlaquetteBonds
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Re

/-!
# The level Hessian is a bond-local stencil

Core `def:hessian`; Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols` and
`S-lem:naive-continuum` ("Trigonometric polynomials").  The Hessian `𝐇 = Δ(U)` of the Wilson
action is characterised by its quadratic form, a sum over the plaquettes
(`pair1_hessOp_eq`, upstream's `hessBil`):
`⟨B, Δ(U) A⟩ = Σ_{p} q(U|_p; A|_p, B|_p)`,
where the summand `q` of the plaquette `p = p_{μν}(x)` depends only on the values of `U`, `A` and
`B` on the four bonds of `p` (`plaqHessForm`; `pair2_add_hessBil_eq_sum_plaqHessForm`).  Reading
the value of `Δ(U) A` on a bond `(ρ, y)` against the forms `B = δ_{(ρ,y)} Z` picks the plaquettes
through the bond (`sum_plaqRestrict_single1`), so that

`(Δ(U) A)_ρ(y) = Σ_{μ<ν} Σ_{k : dir_k = ρ} Σ_l C_{kl}(U|_p) A_{dir_l}(y - o_k + o_l)`,
`p = p_{μν}(y - o_k)`,

with `o_k`, `dir_k` the offsets and the directions of the four bonds of `p_{μν}(0)`
(`plaqOffset`, `plaqDir`, in `CoreLean.WilsonLoop.Core.PlaquetteBonds`), and `C_{kl}(u)` the
operator of `𝔤` of the bilinear form `(v, w) ↦ Re q(u; v e_l, w e_k)` (`plaqHessOp`).  At
`U = e^{ib}` the family `b ↦ 𝐇(e^{ib})` is therefore a bond-local stencil
(`IsBondLocalStencil`): its shifts are the differences `o_l - o_k` of the bonds of a plaquette,
its slots the bonds of the plaquettes through the site, and its coefficients
`levelHessianCoeff`, real analytic functions of the field on the slots, which do not depend on the
torus (`isBondLocalStencil_bareLevelHessianFamily`,
`contDiffAt_levelHessianCoeff`).  Its vertices have the symbols of the bond-local stencils,
trigonometric polynomials in the momenta (`hasVertexSymbols_bareLevelHessianFamily`).

## Main definitions

* `plaqHessForm u`: the summand of the quadratic form of the Hessian at one plaquette, as a
  bilinear form of the values of two `1`-forms on its bonds, at the values `u` of the
  configuration.
* `plaqHessOp k l u`: the operator of `𝔤` of the bilinear form `(v, w) ↦ Re q(u; v e_l, w e_k)`;
  `plaqExpChart β`: the values `e^{iβ}` on the bonds.
* `levelHessianShift`, `levelHessianSlotDir`, `levelHessianSlotOffset`, `levelHessianCoeff`: the
  data of the bond-local stencil of `b ↦ 𝐇(e^{ib})`. They are named after `levelHessian`, to keep
  them apart from the stencil `hessShift`, `hessCoeff` of `𝐇(1)` (`extend_levelHessian_one`).
* `bareLevelHessianFamily`: the family `b ↦ 𝐇(e^{ib})` on the bare torus.

## Main statements

* `pair2_add_hessBil_eq_sum_plaqHessForm`: the quadratic form of the Hessian as a sum over the
  plaquettes; `sum_plaqRestrict_single1`: against a form on one bond, the plaquettes through it.
* `inner_ofLp_levelHessian`: the value of `𝐇(U) f` on a bond, through the plaquettes.
* `analyticAt_plaqHessForm`, `contDiffAt_plaqHessOp`: analyticity in the configuration.
* `isBondLocalStencil_bareLevelHessianFamily`, `contDiffAt_levelHessianCoeff`: `b ↦ 𝐇(e^{ib})` is a
  bond-local stencil with real analytic coefficients.
* `stencilOp_levelHessianCoeff_zero`: at `b = 0` it is the stencil `hessShift`, `hessCoeff` of
  `𝐇(1) = ∂ᵀ ∂`.
* `hasVertexSymbols_bareLevelHessianFamily`: its vertices have explicit symbols.

## References

* Core `def:hessian`, `eq:hessian-form`.
* Supplement `S-sec:symbols` ("Symbols"), `S-eq:vertex-symbols`, `S-lem:naive-continuum`.
-/

@[expose] public section

open Filter Function Representation
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The quadratic form of the Hessian on a plaquette -/

section Form

/-- **The curvature of a `1`-form on a plaquette**: `(D_U A)_{μν}(x)` at the spacing `1` from the
values `u` of `U` and `α` of `A` on the bonds of `p_{μν}(x)`; at the spacing `a` the curvature is
`a⁻¹` times it (`D1_eq_inv_smul_plaqD1`). -/
def plaqD1 (u : Fin 4 → GLN) (α : Fin 4 → Mat) : Mat :=
  Ad (u 0) (α 1) - α 3 - (Ad (u 3) (α 2) - α 0)

/-- **The exponents of a plaquette**: upstream's `pexp` from the values on the bonds. -/
def plaqExp (u : Fin 4 → GLN) (α : Fin 4 → Mat) : Fin 4 → Mat :=
  ![α 0, Ad (u 0) (α 1), Ad (u 3) (-α 2), -α 3]

theorem plaqD1_add (u : Fin 4 → GLN) (α α' : Fin 4 → Mat) :
    plaqD1 u (α + α') = plaqD1 u α + plaqD1 u α' := by
  simp only [plaqD1, Pi.add_apply, Ad_add]
  abel

theorem plaqD1_smul (u : Fin 4 → GLN) (c : ℂ) (α : Fin 4 → Mat) :
    plaqD1 u (c • α) = c • plaqD1 u α := by
  simp only [plaqD1, Pi.smul_apply, Ad_smul, smul_sub]

theorem plaqExp_add (u : Fin 4 → GLN) (α α' : Fin 4 → Mat) :
    plaqExp u (α + α') = plaqExp u α + plaqExp u α' := by
  funext k
  fin_cases k <;> simp [plaqExp, Ad_add, Ad_neg] <;> abel

theorem plaqExp_smul (u : Fin 4 → GLN) (c : ℂ) (α : Fin 4 → Mat) :
    plaqExp u (c • α) = c • plaqExp u α := by
  funext k
  fin_cases k <;> simp [plaqExp, Ad_smul, Ad_neg]

/-- The summand of the quadratic form of the Hessian at one plaquette, as a function. -/
def plaqHessFormAux (u : Fin 4 → GLN) (α α' : Fin 4 → Mat) : ℂ :=
  ntr (plaqD1 u α' * plaqD1 u α) +
    (ntr ((2 : ℂ)⁻¹ • (plaqD1 u α * plaqD1 u α' + plaqD1 u α' * plaqD1 u α) *
      (reW (plaqHol u) - 1)) +
    Complex.I * ntr (commPBil (plaqExp u α) (plaqExp u α') * imW (plaqHol u)))

/-- `plaqHessFormAux` is additive in the second form. -/
theorem plaqHessFormAux_add_right (u : Fin 4 → GLN) (α α' α'' : Fin 4 → Mat) :
    plaqHessFormAux u α (α' + α'') = plaqHessFormAux u α α' + plaqHessFormAux u α α'' := by
  simp only [plaqHessFormAux, plaqD1_add, plaqExp_add, commPBil_add_right, add_mul, mul_add,
    smul_add, ntr_add']
  ring

/-- `plaqHessFormAux` is homogeneous in the second form. -/
theorem plaqHessFormAux_smul_right (u : Fin 4 → GLN) (c : ℂ) (α α' : Fin 4 → Mat) :
    plaqHessFormAux u α (c • α') = c * plaqHessFormAux u α α' := by
  simp only [plaqHessFormAux, plaqD1_smul, plaqExp_smul, commPBil_smul_right, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_add, smul_comm (2 : ℂ)⁻¹ c, ntr_smul]
  ring

/-- `plaqHessFormAux` is symmetric in the two forms. -/
theorem plaqHessFormAux_comm (u : Fin 4 → GLN) (α α' : Fin 4 → Mat) :
    plaqHessFormAux u α α' = plaqHessFormAux u α' α := by
  simp only [plaqHessFormAux, commPBil_comm (plaqExp u α), add_comm (plaqD1 u α * plaqD1 u α')]
  rw [ntr_mul_comm (plaqD1 u α')]

/-- **The summand of the quadratic form of the Hessian at one plaquette** (Core `def:hessian`,
`eq:hessian-form`, at the spacing `1`): for the values `u` of the configuration and `α`, `α'` of
two `1`-forms on the four bonds of a plaquette `p` (in the order of `plaqDir`),

`q(u; α, α') = tr(F' F) + tr(½ (F F' + F' F)(Re U_p - 1)) + i tr(C_p(α, α') Im U_p)`,

`F`, `F'` the curvatures (`plaqD1`), `U_p` the holonomy (`plaqHol`) and `C_p` the symmetrised
commutator form of the exponents (`commPBil`, `plaqExp`): the summand of `⟨D_U B, D_U A⟩` and of
upstream's `hessBil`, so that `⟨B, Δ(U) A⟩ = Σ_p q(U|_p; A|_p, B|_p)`
(`pair2_add_hessBil_eq_sum_plaqHessForm`). -/
def plaqHessForm (u : Fin 4 → GLN) : (Fin 4 → Mat) →ₗ[ℂ] (Fin 4 → Mat) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (plaqHessFormAux u)
    (fun α α' α'' ↦ by
      rw [plaqHessFormAux_comm u (α + α'), plaqHessFormAux_add_right,
        plaqHessFormAux_comm u α'' α, plaqHessFormAux_comm u α'' α'])
    (fun c α α' ↦ by
      rw [plaqHessFormAux_comm, plaqHessFormAux_smul_right, plaqHessFormAux_comm, smul_eq_mul])
    (plaqHessFormAux_add_right u) (plaqHessFormAux_smul_right u)

theorem plaqHessForm_apply (u : Fin 4 → GLN) (α α' : Fin 4 → Mat) :
    plaqHessForm u α α' = ntr (plaqD1 u α' * plaqD1 u α) +
      (ntr ((2 : ℂ)⁻¹ • (plaqD1 u α * plaqD1 u α' + plaqD1 u α' * plaqD1 u α) *
        (reW (plaqHol u) - 1)) +
      Complex.I * ntr (commPBil (plaqExp u α) (plaqExp u α') * imW (plaqHol u))) :=
  rfl

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- At the spacing `a` the curvature `(D_U A)_{μν}(x)` is `a⁻¹` times the curvature of the values on
the plaquette (`plaqD1`). -/
theorem D1_eq_inv_smul_plaqD1 (a : ℂ) (U : Config N n) (A : Form1 N n) (μ ν : Fin 4)
    (x : Site n) :
    D1 a U A μ ν x = a⁻¹ • plaqD1 (plaqRestrict U μ ν x) (plaqRestrict A μ ν x) := by
  simp only [D1, Dfw, plaqD1, plaqRestrict_zero, plaqRestrict_one, plaqRestrict_two,
    plaqRestrict_three, smul_sub]

omit [NeZero n] in
theorem pexp_eq_plaqExp (U : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    pexp A U μ ν x = plaqExp (plaqRestrict U μ ν x) (plaqRestrict A μ ν x) := by
  simp [pexp, plaqExp]

/-- **The quadratic form of the Hessian is a sum over the plaquettes** (Core `def:hessian`,
`eq:hessian-form`): at the spacing `a`,
`⟨D_U B, D_U A⟩ + β(A, B) = a² Σ_x Σ_{μ<ν} q(U|_p; A|_p, B|_p)` over the plaquettes
`p = p_{μν}(x)` (`plaqHessForm`). -/
theorem pair2_add_hessBil_eq_sum_plaqHessForm (a : ℂ) (U : Config N n) (A B : Form1 N n) :
    pair2 a (D1 a U B) (D1 a U A) + hessBil a A B U = a ^ 2 * ∑ x, ∑ μ, ∑ ν,
      if μ < ν then plaqHessForm (plaqRestrict U μ ν x) (plaqRestrict A μ ν x)
        (plaqRestrict B μ ν x) else 0 := by
  have h : pair2 a (D1 a U B) (D1 a U A) = ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then a ^ 4 * ntr (D1 a U B μ ν x * D1 a U A μ ν x) else 0 := by
    have h₀ (μ ν : Fin 4) : (if μ < ν then pair0 a (D1 a U B μ ν) (D1 a U A μ ν) else 0) =
        ∑ x : Site n, if μ < ν then a ^ 4 * ntr (D1 a U B μ ν x * D1 a U A μ ν x) else 0 := by
      split_ifs <;> simp [pair0]
    simp only [pair2, h₀]
    exact (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have ha : a ^ 4 * (a⁻¹ * a⁻¹) = a ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · field_simp
  rw [h, hessBil, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [plaqHessForm_apply, hessTermBil, D1_eq_inv_smul_plaqD1, pexp_eq_plaqExp,
      plaq_eq_plaqHol, smul_mul_smul_comm, add_mul, Matrix.smul_mul, ntr_add', ntr_smul]
    rw [← ha]
    ring
  · simp

/-- **The bonds of the plaquettes through a bond** (Core `def:hessian`: `(Δ'A)(b)` reads the
plaquettes of the star of `b`): against the form `δ_{(ρ,y)} Z` on one bond, a sum over the
plaquettes `p_{μν}(x)` of additive functions `L_x` of the restrictions to the plaquettes picks the
plaquettes `p_{μν}(y - o_k)` whose bond `k` is `(ρ, y)`. -/
theorem sum_plaqRestrict_single1 {M : Type*} [AddCommMonoid M]
    (L : Site n → (Fin 4 → Mat) →+ M) (μ ν ρ : Fin 4) (y : Site n) (Z : Mat) :
    ∑ x, L x (plaqRestrict (single1 ρ y Z) μ ν x) =
      ∑ k, if plaqDir μ ν k = ρ then L (y - plaqSite n μ ν k) (Pi.single k Z) else 0 := by
  have hδ (x : Site n) : plaqRestrict (single1 ρ y Z) μ ν x =
      ∑ k, if plaqDir μ ν k = ρ ∧ x + plaqSite n μ ν k = y then Pi.single k Z else 0 := by
    funext m
    rw [Finset.sum_apply, Finset.sum_eq_single m (fun k _ hk ↦ by split_ifs <;> simp [hk.symm])
      (by simp)]
    by_cases h : plaqDir μ ν m = ρ
    · by_cases h' : x + plaqSite n μ ν m = y
      · simp [plaqRestrict, single1, h, h']
      · simp [plaqRestrict, single1, h, h']
    · simp [plaqRestrict, single1, h]
  simp only [hδ, map_sum, apply_ite (L _), map_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : plaqDir μ ν k = ρ
  · simp [hk, ← eq_sub_iff_add_eq]
  · simp [hk]

end Form

/-! ### Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

/-- The normalised trace is real analytic along real analytic families of matrices. -/
theorem analyticAt_ntr {f : E → Mat} (hf : AnalyticAt ℝ f p₀) :
    AnalyticAt ℝ (fun p ↦ ntr (f p)) p₀ := by
  exact ((((ntrL (N := N)).restrictScalars ℝ).analyticAt (f p₀)).comp hf).congr
    (.of_forall fun p ↦ ntrL_apply (f p))

/-- The symmetrised commutator form of upstream's `commPBil` is real analytic along real analytic
families of exponents. -/
theorem analyticAt_commPBil {B B' : E → Fin 4 → Mat} (hB : ∀ k, AnalyticAt ℝ (fun p ↦ B p k) p₀)
    (hB' : ∀ k, AnalyticAt ℝ (fun p ↦ B' p k) p₀) :
    AnalyticAt ℝ (fun p ↦ CoreLean.commPBil (B p) (B' p)) p₀ := by
  simp only [CoreLean.commPBil, plaqPairs, brk, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have t (k l : Fin 4) : AnalyticAt ℝ (fun p ↦ B p k * B' p l - B' p l * B p k +
      (B' p k * B p l - B p l * B' p k)) p₀ :=
    (((hB k).mul (hB' l)).sub ((hB' l).mul (hB k))).add
      (((hB' k).mul (hB l)).sub ((hB l).mul (hB' k)))
  exact ((t 2 3).add ((t 2 0).add ((t 2 1).add ((t 3 0).add ((t 3 1).add
    (t 0 1)))))).fun_const_smul (c := (2 : ℂ)⁻¹)

/-- **The quadratic form of the Hessian on a plaquette is real analytic in the configuration**:
along a family `u(p)` of values on the bonds whose entries and inverses are real analytic at `p₀`,
`p ↦ q(u(p); α, α')` is real analytic at `p₀`. -/
theorem analyticAt_plaqHessForm {u : E → Fin 4 → GLN}
    (hu : ∀ m, AnalyticAt ℝ (fun p ↦ (u p m : Mat)) p₀)
    (hu' : ∀ m, AnalyticAt ℝ (fun p ↦ (((u p m)⁻¹ : GLN) : Mat)) p₀) (α α' : Fin 4 → Mat) :
    AnalyticAt ℝ (fun p ↦ plaqHessForm (u p) α α') p₀ := by
  have hAd (m : Fin 4) (X : Mat) : AnalyticAt ℝ (fun p ↦ Ad (u p m) X) p₀ :=
    ((hu m).mul analyticAt_const).mul (hu' m)
  have hD1 (α : Fin 4 → Mat) : AnalyticAt ℝ (fun p ↦ plaqD1 (u p) α) p₀ :=
    ((hAd 0 _).sub analyticAt_const).sub ((hAd 3 _).sub analyticAt_const)
  have hExp (α : Fin 4 → Mat) (k : Fin 4) : AnalyticAt ℝ (fun p ↦ plaqExp (u p) α k) p₀ := by
    fin_cases k
    · exact analyticAt_const
    · exact hAd 0 _
    · exact hAd 3 _
    · exact analyticAt_const
  have hHol : AnalyticAt ℝ (fun p ↦ (plaqHol (u p) : Mat)) p₀ := by
    simp only [plaqHol, Units.val_mul]
    exact (((hu 0).mul (hu 1)).mul (hu' 2)).mul (hu' 3)
  have hHol' : AnalyticAt ℝ (fun p ↦ (((plaqHol (u p))⁻¹ : GLN) : Mat)) p₀ := by
    simp only [plaqHol, mul_inv_rev, inv_inv, Units.val_mul]
    exact (hu 3).fun_mul ((hu 2).fun_mul ((hu' 1).fun_mul (hu' 0)))
  have hre : AnalyticAt ℝ (fun p ↦ reW (plaqHol (u p))) p₀ :=
    (hHol.add hHol').fun_const_smul (c := (1 / 2 : ℂ))
  have him : AnalyticAt ℝ (fun p ↦ imW (plaqHol (u p))) p₀ :=
    (hHol.sub hHol').fun_const_smul (c := (1 / (2 * Complex.I) : ℂ))
  simp only [plaqHessForm_apply]
  have hsym := (((hD1 α).fun_mul (hD1 α')).fun_add ((hD1 α').fun_mul (hD1 α))).fun_const_smul
    (c := (2 : ℂ)⁻¹)
  exact (analyticAt_ntr ((hD1 α').fun_mul (hD1 α))).fun_add
    ((analyticAt_ntr (hsym.fun_mul (hre.fun_sub analyticAt_const))).fun_add
      (analyticAt_const.fun_mul (analyticAt_ntr ((analyticAt_commPBil (hExp α) (hExp α')).fun_mul
        him))))

end Analytic

/-! ### The coefficients -/

section Coefficients

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The real bilinear form `(v, w) ↦ Re q(u; v e_l, w e_k)` on `𝔤` of the quadratic form of the
Hessian on a plaquette (`plaqHessForm`), with `v` on the bond `l` and `w` on the bond `k`. -/
def plaqHessRealForm (k l : Fin 4) (u : Fin 4 → GLN) :
    LieSpace hG →ₗ[ℝ] LieSpace hG →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.re (plaqHessForm u) |>.compl₁₂
    (LinearMap.single ℝ (fun _ : Fin 4 ↦ Mat) l ∘ₗ LieSpace.val)
    (LinearMap.single ℝ (fun _ : Fin 4 ↦ Mat) k ∘ₗ LieSpace.val)

/-- **The operator of the Hessian between two bonds of a plaquette**: the operator `C_{kl}(u)` of
`𝔤` with `⟪C_{kl}(u) v, w⟫ = Re q(u; v e_l, w e_k)` (`plaqHessForm`), the coefficient by which the
value on the bond `l` of a plaquette enters the value of the Hessian on its bond `k`
(`inner_plaqHessOp_apply`). -/
def plaqHessOp (k l : Fin 4) (u : Fin 4 → GLN) : LieSpace hG →L[ℝ] LieSpace hG :=
  InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ plaqHessRealForm hG k l u))

theorem inner_plaqHessOp_apply (k l : Fin 4) (u : Fin 4 → GLN) (v w : LieSpace hG) :
    ⟪plaqHessOp hG k l u v, w⟫ =
      (plaqHessForm u (Pi.single l (LieSpace.val v)) (Pi.single k (LieSpace.val w))).re := by
  simp only [plaqHessOp, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

/-- The values of the configuration `e^{iβ}` on the bonds of a plaquette, from the values `β` of
the field on them. -/
def plaqExpChart (β : Fin 4 → LieSpace hG) : Fin 4 → GLN :=
  fun m ↦ ((LieSpace.expChart (β m) : G.carrier) : GLN)

/-- **The coefficients of the Hessian between two bonds of a plaquette are real analytic** in the
field `β` on the bonds: `β ↦ C_{kl}(e^{iβ})` (`plaqHessOp`, `plaqExpChart`). -/
theorem contDiffAt_plaqHessOp {n : WithTop ℕ∞} (k l : Fin 4) (β₀ : Fin 4 → LieSpace hG) :
    ContDiffAt ℝ n (fun β ↦ plaqHessOp hG k l (plaqExpChart hG β)) β₀ := by
  have hu (m : Fin 4) : AnalyticAt ℝ (fun β ↦ (plaqExpChart hG β m : Mat)) β₀ :=
    (LieSpace.analyticAt_coe_expChart _).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ LieSpace hG) m).analyticAt β₀)
  have hu' (m : Fin 4) : AnalyticAt ℝ (fun β ↦ (((plaqExpChart hG β m)⁻¹ : GLN) : Mat)) β₀ := by
    refine ((LieSpace.analyticAt_coe_expChart _).comp
      ((-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ LieSpace hG) m).analyticAt
        β₀)).congr (.of_forall fun β ↦ ?_)
    simp [plaqExpChart, -LieSpace.coe_expChart]
  -- the bilinear forms depend analytically on `β`
  have hB : ContDiffAt ℝ n (fun β ↦ LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
        plaqHessRealForm hG k l (plaqExpChart hG β))) β₀ := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    rw [contDiffWithinAt_clm_apply]
    intro w
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, comp_apply,
      LinearEquiv.coe_coe, LinearMap.coe_toContinuousLinearMap', plaqHessRealForm,
      LinearMap.compl₁₂_apply, LinearMap.BilinForm.re_apply]
    exact (Complex.reCLM.analyticAt _).comp (analyticAt_plaqHessForm hu hu' _ _)
      |>.contDiffAt.contDiffWithinAt
  exact contDiffAt_const.clm_comp hB

end Coefficients

/-! ### The level Hessian as a bond-local stencil -/

section Stencil

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The shifts of the stencil of the Hessian**: for the index `(μ, ν, k, l)`, the difference
`o_l - o_k` of the base points of the bonds `l` and `k` of the plaquette `p_{μν}` (`plaqOffset`).
-/
def levelHessianShift : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Fin 4 → ℤ
  | (μ, ν, k, l) => plaqOffset μ ν l - plaqOffset μ ν k

/-- **The directions of the slots of the stencil of the Hessian**: for the index `(μ, ν, k, m)`,
the direction of the bond `m` of the plaquette `p_{μν}` (`plaqDir`). -/
def levelHessianSlotDir : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Fin 4
  | (μ, ν, _, m) => plaqDir μ ν m

/-- **The offsets of the slots of the stencil of the Hessian**: for the index `(μ, ν, k, m)`, the
offset `o_m - o_k` of the bond `m` of the plaquette `p_{μν}(y - o_k)` whose bond `k` is at `y`. -/
def levelHessianSlotOffset : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Fin 4 → ℤ
  | (μ, ν, k, m) => plaqOffset μ ν m - plaqOffset μ ν k

/-- **The coefficients of the stencil of `b ↦ 𝐇(e^{ib})`** (Core `def:hessian`): for the index
`(μ, ν, k, l)` with `μ < ν`, from the component `dir_l` to the component `dir_k`, the operator
`C_{kl}(e^{iβ})` of the plaquette `p_{μν}(y - o_k)` through the bond `(dir_k, y)`, read at the
field `β` on the slots `(μ, ν, k, ·)`, the bonds of that plaquette (`plaqHessOp`); `0` otherwise.
-/
def levelHessianCoeff : Fin 4 × Fin 4 × Fin 4 × Fin 4 → Fin 4 × Unit → Fin 4 × Unit →
    (Fin 4 × Fin 4 × Fin 4 × Fin 4 → LieSpace hG) → LieSpace hG →L[ℝ] LieSpace hG
  | (μ, ν, k, l), d', d => fun β ↦
    if μ < ν ∧ plaqDir μ ν k = d'.1 ∧ plaqDir μ ν l = d.1 then
      plaqHessOp hG k l (plaqExpChart hG fun m ↦ β (μ, ν, k, m)) else 0

/-- **The coefficients of the stencil of the Hessian are real analytic** in the field on the
slots. -/
theorem contDiffAt_levelHessianCoeff {n : WithTop ℕ∞} (r : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (d' d : Fin 4 × Unit) (β₀ : Fin 4 × Fin 4 × Fin 4 × Fin 4 → LieSpace hG) :
    ContDiffAt ℝ n (levelHessianCoeff hG r d' d) β₀ := by
  obtain ⟨μ, ν, k, l⟩ := r
  dsimp only [levelHessianCoeff]
  split_ifs
  · refine (contDiffAt_plaqHessOp hG k l _).comp β₀ (contDiff_pi.2 fun m ↦ ?_).contDiffAt
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 × Fin 4 × Fin 4 × Fin 4 ↦ LieSpace hG) (μ, ν, k, m)).contDiff
  · exact contDiffAt_const

variable [NeZero N]

/-- **The value of the level Hessian on a bond** (Core `def:hessian`): against `w ∈ 𝔤`, the value
of `𝐇(U) f` on the bond `(ρ, y)` is the sum over the plaquettes `p_{μν}(y - o_k)` whose bond `k`
is `(ρ, y)` of `Re q(U|_p; f_l e_l, w e_k)` over the bonds `l` of the plaquette
(`plaqHessForm`). -/
theorem inner_ofLp_levelHessian {n : ℕ} [NeZero n] (U : Config N n)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) (ρ : Fin 4) (y : Site n) (w : LieSpace hG) :
    ⟪w, (levelHessian hG U f).ofLp (ρ, y)⟫ = ∑ μ, ∑ ν, if μ < ν then ∑ k,
      if plaqDir μ ν k = ρ then ∑ l, (plaqHessForm (plaqRestrict U μ ν (y - plaqSite n μ ν k))
        (Pi.single l (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν (y - plaqSite n μ ν k) l))
        (Pi.single k (LieSpace.val w))).re else 0 else 0 := by
  set F := LieSpace.valForm1L2 hG n f
  have hB : single1 ρ y (LieSpace.val w) ∈ lieForms hG :=
    single1_mem hG ρ y (G.lie_subset_lieC (LieSpace.val_mem w))
  have hpair := pair1_single1 1 ρ y (LieSpace.val w) (hessOp 1 hG U F)
  have hpl := pair2_add_hessBil_eq_sum_plaqHessForm (1 : ℂ) U F (single1 ρ y (LieSpace.val w))
  rw [one_pow, one_mul] at hpair hpl
  have hval : (levelHessian hG U f).ofLp (ρ, y) = LieSpace.proj hG (hessOp 1 hG U F ρ y) := rfl
  rw [hval, LieSpace.inner_proj, traceForm_apply, (LieSpace.isHermitian_val w).eq,
    ← hpair, pair1_hessOp_eq 1 hG one_ne_zero U F hB,
    hpl, Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hμν
  · have h := sum_plaqRestrict_single1 (fun x ↦ (plaqHessForm (plaqRestrict U μ ν x)
      (plaqRestrict F μ ν x)).toAddMonoidHom) μ ν ρ y (LieSpace.val w)
    simp only [LinearMap.toAddMonoidHom_coe] at h
    rw [h, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · conv_lhs => rw [← Finset.univ_sum_single (plaqRestrict F μ ν (y - plaqSite n μ ν k))]
      simp only [map_sum, LinearMap.sum_apply, Complex.re_sum]
    · simp
  · simp

/-- **The family of the level Hessian on the bare torus**: `b ↦ 𝐇(e^{ib})` (`bareFamily`, Core
`def:hessian`). -/
abbrev bareLevelHessianFamily {K : ℕ} [NeZero K] :
    (Fin 4 × Site K → LieSpace hG) →
      LieSpace.L2 hG (Fin 4 × Site K) →L[ℝ] LieSpace.L2 hG (Fin 4 × Site K) :=
  bareFamily hG (levelHessian hG)

/-- **The family `b ↦ 𝐇(e^{ib})` is a bond-local stencil** (Core `def:hessian`; Supplement
`S-sec:symbols`, "Symbols"): on every torus,
`(𝐇(e^{ib}) f)_ρ(y) = Σ_{μ<ν} Σ_{k : dir_k = ρ} Σ_l C_{kl}(e^{ib}|_{p_{μν}(y - o_k)})
f_{dir_l}(y - o_k + o_l)`,
with the coefficients `levelHessianCoeff`, which do not depend on the torus.  The value on the bond
`(ρ, y)` is read against the forms `δ_{(ρ,y)} w`, through the quadratic form of the Hessian
(`pair1_hessOp_eq`), a sum over the plaquettes (`pair2_add_hessBil_eq_sum_plaqHessForm`), of which
only those through the bond remain (`sum_plaqRestrict_single1`). -/
theorem isBondLocalStencil_bareLevelHessianFamily (K : ℕ) [NeZero K] :
    IsBondLocalStencil ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      ((AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4)) levelHessianShift
      levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
      (bareLevelHessianFamily hG (K := K)) := by
  rintro b f y ⟨ρ, ⟨⟩⟩
  dsimp only [id]
  set U := (expField hG 1 b).toConfig
  have hsite (μ ν k m : Fin 4) : (y + fun i ↦ ((plaqOffset μ ν m - plaqOffset μ ν k) i : ZMod K)) =
      y - plaqSite K μ ν k + plaqSite K μ ν m := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub, plaqSite]
    ring
  have hU (μ ν k : Fin 4) : plaqExpChart hG (fun m ↦ b (levelHessianSlotDir (μ, ν, k, m),
      y + fun i ↦ (levelHessianSlotOffset (μ, ν, k, m) i : ZMod K))) =
        plaqRestrict U μ ν (y - plaqSite K μ ν k) := by
    funext m
    simp only [plaqExpChart, plaqRestrict, levelHessianSlotDir, levelHessianSlotOffset, hsite]
    simp [U, GField.toConfig_apply]
  refine ext_inner_left ℝ fun w ↦ ?_
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply, inner_sum, Fintype.sum_prod_type,
    Fintype.sum_unique]
  rw [show (bareLevelHessianFamily hG b f).ofLp (ρ, y) = (levelHessian hG U f).ofLp (ρ, y) from rfl,
    inner_ofLp_levelHessian]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases hμν : μ < ν
  · rw [ite_eq_left hμν]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : plaqDir μ ν k = ρ
    · rw [ite_eq_left hk]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single (plaqDir μ ν l)
        (fun d _ hd ↦ by simp [levelHessianCoeff, Ne.symm hd]) (by simp)]
      simp only [levelHessianCoeff, hμν, hk, and_self, ite_true, hU]
      rw [real_inner_comm, inner_plaqHessOp_apply]
      simp only [levelHessianShift, hsite]
      simp [plaqRestrict]
    · rw [ite_eq_right hk]
      exact (Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        simp [levelHessianCoeff, hk]).symm
  · rw [ite_eq_right hμν]
    exact (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero
      fun d _ ↦ by simp [levelHessianCoeff, hμν]).symm

/-- **The family `b ↦ 𝐇(e^{ib})` is real analytic, of every class `Cᵏ`, at `0`**: a bond-local
stencil with real analytic coefficients (`IsBondLocalStencil.contDiffAt`). -/
theorem contDiffAt_bareLevelHessianFamily {k : WithTop ℕ∞} (K : ℕ) [NeZero K] :
    ContDiffAt ℝ k (bareLevelHessianFamily hG (K := K)) 0 :=
  (isBondLocalStencil_bareLevelHessianFamily hG K).contDiffAt fun r d' d ↦
    contDiffAt_levelHessianCoeff hG r d' d 0

/-- **At `b = 0` the stencil of `b ↦ 𝐇(e^{ib})` is the stencil of `𝐇(1) = ∂ᵀ ∂`** (Core
`def:hessian`): the stencil of the shifts `levelHessianShift` with the complex extensions of the
coefficients `levelHessianCoeff` at `0`, a sum over the plaquettes, and the scalar stencil of the
shifts `hessShift` and the coefficients `hessCoeff` (`extend_levelHessian_one`) agree on the
`𝔤^c`-valued `1`-forms, both being the complex extension of `𝐇(1)`
(`IsBondLocalStencil.extendHom_apply_zero`). -/
theorem stencilOp_levelHessianCoeff_zero (K : ℕ) [NeZero K]
    (g : Fin 4 × Site K → G.lieCSubmodule hG) (ρ : Fin 4) (x : Site K) :
    stencilOp (fun r i ↦ (levelHessianShift r i : ZMod K))
        (fun r d' d ↦ (LieSpace.realForm hG).extendHom (LieSpace.realForm hG)
          (levelHessianCoeff hG r d' d 0 : LieSpace hG →ₗ[ℝ] LieSpace hG))
        (fun b : (Fin 4 × Unit) × Site K ↦ g (b.1.1, b.2)) ((ρ, ()), x) =
      scalarStencilOp ℂ (fun q μ ↦ (hessShift q μ : ZMod K)) hessCoeff g (ρ, x) := by
  have h := (isBondLocalStencil_bareLevelHessianFamily hG K).extendHom_apply_zero
    (LieSpace.realForm hG) (LieSpace.realForm hG) g x (ρ, ())
  simp only [AddAction.FundamentalChart.prodSnd_equiv_apply,
    AddAction.FundamentalChart.self_equiv_apply] at h
  rw [← h, bareLevelHessianFamily, bareFamily_zero, LinearMap.coe_toContinuousLinearMap,
    RealForm.extendHom_self, extend_levelHessian_one]

end Stencil

/-! ### The vertices -/

section Vertices

variable {G : GaugeGroup N} (hG : G.LieInput) [NeZero N]

/-- **The vertices of the level Hessian have explicit symbols** (Supplement `S-eq:vertex-symbols`,
`S-lem:naive-continuum` and its proof, "Trigonometric polynomials"; Core `def:hessian`): the
vertices of first and second order of `b ↦ 𝐇(e^{ib})` at the plane waves of `q` have on the labels
of the tori the symbols of its bond-local stencil (`isBondLocalStencil_bareLevelHessianFamily`),
* `s₁(p', p)_ν[X] = Σ_r e^{ip'·v_r} C̃¹_r[(δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,
* `s₁'(p', p) = s₁(p', -p)` at the conjugate plane waves,
* `s₂(p', p)_{μν}[X] = Σ_r e^{ip'·v_r}
  C̃²_r[(δ_{κ_j μ} e^{-ip·w_j})_j ⊗ X, (δ_{κ_j ν} e^{ip·w_j})_j ⊗ X]`,

with the shifts `v = levelHessianShift`, the slots
`(κ, w) = (levelHessianSlotDir, levelHessianSlotOffset)` and the coefficients
`C = levelHessianCoeff` (`bondStencilVertexSymbol`, `bondStencilVertexSymbol₂`): trigonometric
polynomials in `(p', p)` with no singular points, independent of `K`. -/
theorem hasVertexSymbols_bareLevelHessianFamily
    [TopologicalSpace (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × Unit → G.lieCSubmodule hG))] :
    HasVertexSymbols (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ (AddAction.FundamentalChart.self (Site K)).prodSnd (Fin 4))
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K ↦ RealForm.piLp (fun _ : Fin 4 × Site K ↦ LieSpace.realForm hG) 2)
      (fun K _ ↦ bareLevelHessianFamily hG (K := K))
      (fun p' p ν X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' p ν X)
      (fun p' p μ X ↦ bondStencilVertexSymbol (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' (-p) μ X)
      (fun p' p μ ν X ↦ bondStencilVertexSymbol₂ (LieSpace.realForm hG) (LieSpace.realForm hG)
        levelHessianShift levelHessianSlotDir levelHessianSlotOffset (levelHessianCoeff hG)
        p' p μ ν X) :=
  hasVertexSymbols_of_isBondLocalStencil (LieSpace.realForm hG) (LieSpace.realForm hG)
    (fun K _ ↦ isBondLocalStencil_bareLevelHessianFamily hG K)
    fun r d' d ↦ contDiffAt_levelHessianCoeff hG r d' d 0

end Vertices

end CoreLean.WilsonLoop
