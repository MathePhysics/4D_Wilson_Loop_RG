module

public import CoreLean.WilsonLoop.Core.CellAffine
public import CoreLean.WilsonLoop.Core.CellEnergyForm
public import CoreLean.WilsonLoop.Core.CellWard
public import CoreLean.WilsonLoop.Core.CurrentDerivative
public import CoreLean.WilsonLoop.Core.Locality
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial

/-!
# The current of the affine field to first order

Core `lem:cell-smooth`, "The quadratic part". On the quarter-torus box the
exterior derivative of the affine field is constant. Thus the derivative of
the current vanishes there. This is a local assertion, since the coordinates
of the affine field jump on the far side of the torus.

## Main statements

`dStarD_constCurvatureForm` gives zero divergence of the constant curvature.
`RegularFamily.IsRegular.iteratedDeriv_affine_eq` identifies the affine second derivative.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RelativeAverage GaugeGroup RetainedSmallField

variable {n N : ℕ} [NeZero n] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The forward step of the affine field inside the box of `lem:cell-energy`: the case
`R = n / 4 + 1` of `constCurvatureForm_step`. -/
theorem constCurvatureForm_step_of_twelve_le (hn : 12 ≤ n) (a : ℝ) {o x : Site n}
    (hx : dinf x o ≤ n / 4 + 1) (F : Fin 4 → Fin 4 → Mat) (μ ν : Fin 4) :
    constCurvatureForm a o F ν (x + unit n μ) =
      constCurvatureForm a o F ν x + (2 : ℂ)⁻¹ • (a : ℂ) • F μ ν := by
  rw [← sub_eq_iff_eq_add', constCurvatureForm_step hx (by omega), smul_comm]

/-- Core `lem:cell-smooth`. The affine field has zero linearised current at
every initial site in `Q_c`, including the boundary of `Q_c`. -/
theorem dStarD_constCurvatureForm (hn : 12 ≤ n) (a : ℝ) (F : Fin 4 → Fin 4 → Mat)
    {o x : Site n} (hx : x ∈ siteBox o (n / 4)) (μ : Fin 4) :
    dStarD (a : ℂ) 1 (constCurvatureForm a o F) μ x = 0 := by
  have hx' := mem_siteBox.mp hx
  have h (ν : Fin 4) : dinf (x - unit n ν) o ≤ n / 4 + 1 := by
    have h₁ := dinf_triangle (x - unit n ν) x o
    rw [dinf_comm (x - unit n ν) x] at h₁
    exact h₁.trans ((Nat.add_le_add (dinf_self_sub_unit x ν) hx').trans (by omega))
  rw [dStarD_apply, Ds2]
  refine sum_eq_zero fun ν _ ↦ ?_
  split_ifs
  · simp only [Dbw, Config.val, Pi.one_apply, _root_.inv_one, ite_self, Ad_one, D1, Dfw,
      constCurvatureForm_step_of_twelve_le hn a (h ν),
      constCurvatureForm_step_of_twelve_le hn a (show dinf x o ≤ n / 4 + 1 by omega),
      add_sub_cancel_left, sub_self, smul_zero]
  · rfl

/-- Insert the current restricted to the initial sites in the box. -/
private def insertCurrent (hG : G.LieInput) (Q : Finset (Site n)) :
    Form1 N n →L[ℝ] (CellPairIdx n → G.lieCSubmodule hG) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun J ↦ Sum.elim 0 fun b ↦
        if b.2 ∈ Q then ⟨piProj hG (J b.1 b.2), proj_mem hG _⟩ else 0
      map_add' := by
        intro A B
        funext i
        apply Subtype.ext
        cases i <;> simp [apply_ite Subtype.val, proj_add]
        split <;> simp
      map_smul' := by
        intro c A
        funext i
        apply Subtype.ext
        cases i <;> simp [apply_ite Subtype.val, ← Complex.coe_smul, proj_smul] }

private theorem insertCurrent_inl (hG : G.LieInput) (Q : Finset (Site n)) (J : Form1 N n)
    (b : Fin 4 × Site n) : insertCurrent hG Q J (.inl b) = 0 := rfl

private theorem insertCurrent_inr (hG : G.LieInput) (Q : Finset (Site n)) (J : Form1 N n)
    (b : Fin 4 × Site n) : insertCurrent hG Q J (.inr b) =
      if b.2 ∈ Q then ⟨piProj hG (J b.1 b.2), proj_mem hG _⟩ else 0 := rfl

variable [NeZero N]

private theorem hasDerivAt_insertCurrent (hG : G.LieInput) {a : ℝ} (ha : 0 < a)
    (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC) (Q : Finset (Site n))
    (hQ : ∀ x ∈ Q, ∀ μ, dStarD (a : ℂ) 1 A μ x = 0) :
    HasDerivAt (fun t : ℝ ↦ insertCurrent hG Q
      (current (a : ℂ) hG (expMul (a : ℂ) ((t : ℂ) • A) 1))) 0 0 := by
  let ι := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hι (t : ℝ) (μ : Fin 4) (x : Site n) : ι t μ x ∈ G.lieC := by
    change t • A μ x ∈ G.lieC
    rw [← Complex.coe_smul]
    exact (G.lieCSubmodule hG).smul_mem _ (hA μ x)
  have hd := hasFDerivAt_current_expMul_oneC (a : ℂ) hG (by exact_mod_cast ha.ne') ι hι
  have h := ((insertCurrent hG Q).hasFDerivAt.comp (0 : ℝ) hd).hasDerivAt
  have hz : insertCurrent hG Q (dStarD (a : ℂ) oneC A) = 0 := by
    funext i
    cases i with
    | inl b => rfl
    | inr b =>
      rw [insertCurrent_inr]
      split
      · next hb =>
        apply Subtype.ext
        rw [RelativeAverage.oneC_eq_one]
        simp [hQ _ hb _, piProj]
      · rfl
  change HasDerivAt (fun t : ℝ ↦ insertCurrent hG Q
    (current (a : ℂ) hG (expMul (a : ℂ) ((t : ℂ) • A) oneC))) 0 0
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ι,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ContinuousLinearMap.coe_restrictScalars', Complex.coe_smul, hz] using h

private theorem iteratedDeriv_pair_of_current (hG : G.LieInput) {a : ℝ} (ha : 0 < a)
    (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC) (Q : Finset (Site n))
    (hQ : ∀ x ∈ Q, ∀ μ, dStarD (a : ℂ) 1 A μ x = 0)
    (V : CellPairIdx n → G.lieCSubmodule hG)
    (hv : ∀ b : bondsIn Q, (V (.inl b.1)).val = (a : ℂ) • A b.1.1 b.1.2)
    (hj : ∀ b : bondsIn Q, V (.inr b.1) = 0) (g : PairOn N Q → ℂ)
    (hf : ContDiffAt ℂ 2 (g ∘ pairExp hG Q) 0) (h₀ : fderiv ℂ (g ∘ pairExp hG Q) 0 = 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ g (PairOn.ofCurrent (a : ℂ) hG Q
      (expMul (a : ℂ) ((t : ℂ) • A) 1))) 0 =
      fderiv ℂ (fderiv ℂ (g ∘ pairExp hG Q)) 0 V V := by
  let U := fun s : ℂ ↦ expMul (a : ℂ) (s • A) 1
  let J := fun t : ℝ ↦ insertCurrent hG Q (current (a : ℂ) hG (U t))
  let γ := fun t : ℝ ↦ t • V + J t
  have he (t : ℝ) : PairOn.ofCurrent (a : ℂ) hG Q (U t) = pairExp hG Q (γ t) := by
    ext b : 2
    · simp only [pairExp, γ, J, Pi.add_apply, Pi.smul_apply, insertCurrent_inl, add_zero,
        Submodule.coe_smul_of_tower, hv, U, PairOn.ofCurrent, PairOn.ofConfig, expMul,
        Pi.one_apply, mul_one]
      rw [← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      ring
    · have hm : ∀ μ x, U t μ x ∈ G.complexified :=
        expMul_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem)
          (fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ (hA μ x))
      simp only [pairExp, γ, J, Pi.add_apply, Pi.smul_apply, hj, smul_zero, zero_add,
        insertCurrent_inr, ite_eq_left (mem_bondsIn.mp b.property).1,
        piProj_self hG (current_mem_lieC _ hG hm _ _)]
      rfl
  have hc : ContDiffAt ℝ 2 J 0 := by
    have h : AnalyticAt ℂ (fun s ↦ current (a : ℂ) hG (U s)) 0 :=
      analyticAt_current _ _ (expMul_family_analyticAt _ (fun _ ↦ 1)
        (fun s : ℂ ↦ s • A) (fun _ _ ↦ analyticAt_const) fun μ x ↦
          analyticAt_id.smul analyticAt_const)
    have h' : ContDiffAt ℝ 2 (fun s ↦ current (a : ℂ) hG (U s)) (Complex.ofRealCLM 0) := by
      rw [map_zero]
      exact (h.contDiffAt (n := 2)).restrict_scalars ℝ
    exact (insertCurrent hG Q).contDiff.contDiffAt.comp 0
      (h'.comp 0 Complex.ofRealCLM.contDiff.contDiffAt)
  have hγ : ContDiffAt ℝ 2 γ 0 :=
    (show ContDiffAt ℝ 2 (fun t : ℝ ↦ t • V) 0 by fun_prop).add hc
  have hγ₀ : γ 0 = 0 := by
    have hU : U 0 = 1 := by funext μ x; simp [U, expMul]
    simp [γ, J, hU, current_one]
  have hγ₁ : fderiv ℝ γ 0 1 = V := by
    have hd : HasDerivAt γ V 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const V).add
        (hasDerivAt_insertCurrent hG ha A hA Q hQ)
      rw [one_smul, add_zero] at h
      exact h
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hz : fderiv ℝ (g ∘ pairExp hG Q) 0 = 0 := by
    rw [((hf.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).fderiv, h₀]
    rfl
  change iteratedDeriv 2 (fun t : ℝ ↦ g (PairOn.ofCurrent (a : ℂ) hG Q (U t))) 0 = _
  simp_rw [he]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply]
  change polarisation ((g ∘ pairExp hG Q) ∘ γ) 1 1 = _
  rw [polarisation_comp_of_fderiv_eq_zero (hf.restrict_scalars ℝ) hγ hγ₀ hz,
    hγ₁, polarisation_apply, hf.fderiv_fderiv_restrictScalars_apply]

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {C : CubeSystem} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L} {j : ℕ} {hj : j ≤ C.k}
    {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

/-- Core `lem:cell-smooth`, "The quadratic part". On a domain in `Q_c` the
affine Hessian of the free pair equals the derivative used in `lem:cell-energy`.
The representative `V` is prescribed only on the bonds of the domain. -/
theorem RegularFamily.IsRegular.iteratedDeriv_affine_eq
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ C.L) (hP₀ : P₀.Good)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : (C.cells j hj).Idx} (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    (hn : 12 ≤ C.size) {o : Site C.size} (hQ : (C.pi j hj).unionSites X ⊆ siteBox o (C.size / 4))
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC)
    (V : CellPairIdx C.size → G.lieCSubmodule P.setting.hG)
    (hv : ∀ b : bondsIn ((C.pi j hj).unionSites X), (V (.inl b.1)).val =
      (C.spacing 0 : ℂ) • constCurvatureForm (C.spacing 0) o F b.1.1 b.1.2)
    (hJ : ∀ b : bondsIn ((C.pi j hj).unionSites X), V (.inr b.1) = 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG
      ((C.pi j hj).unionSites X) (expMul (C.spacing 0 : ℂ)
        ((t : ℂ) • constCurvatureForm (C.spacing 0) o F) 1)) z) 0 =
      fderiv ℂ (fderiv ℂ (E.pairTerm P.setting.hG X z)) 0 V V := by
  obtain ⟨hf, h₀, -⟩ := hE.pairTerm_ward hsimple hL hP₀ rfl hP hα₀ hα₁ hX hz
  refine iteratedDeriv_pair_of_current P.setting.hG (C.spacing_pos 0) _ ?_ _
    (fun x hx μ ↦ dStarD_constCurvatureForm hn _ F (hQ hx) μ)
    V hv hJ (fun q ↦ E X q z) hf.contDiffAt h₀
  intro μ x
  rw [constCurvatureForm_apply]
  exact (G.lieCSubmodule P.setting.hG).smul_mem _ ((G.lieCSubmodule P.setting.hG).sum_mem
    fun i _ ↦ (G.lieCSubmodule P.setting.hG).smul_mem _ (hF i μ))

end CoreLean.WilsonLoop
