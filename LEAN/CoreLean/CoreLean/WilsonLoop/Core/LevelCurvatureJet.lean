module

public import CoreLean.WilsonLoop.Core.BondBracketBounds
public import CoreLean.WilsonLoop.Core.CovariantCurvature
public import CoreLean.WilsonLoop.Core.LevelGradientJet

/-!
# The Hessian of the fine lattice to the first order in the background

For a background `e^{iS(B)}` of the fine lattice, `S(0) = 0`, the change of the covariant curvature
and the defect of the Hessian (`curvatureDefect`) have the degree `0` to the first order in `B`, in
the units of a level and uniformly in the level and the torus (Supplement
`S-prop:current-terms`(d)): the first where `r DS(0)` is bounded in the norm of the supremum, the
second where `r² ∂(DS(0) B)` is, the curvature of the linearised background in these units.

## Main statements

* `IsOneLoopJet.sum`; `isCellReindex_prodSnd`, `isCellReindex_prodMk`: maps of the components.
* `ZeroCouplingSetting.isOneLoopJet_covariantCurvature_sub`,
  `ZeroCouplingSetting.isOneLoopJet_curvatureDefect`.

## References

* Supplement `S-prop:current-terms`(d); Core `eq:hessian-form`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

section Components

variable {n : ℕ} {D Y I I' : Type*} [AddAction (Site n) Y] (c : FundamentalChart (Site n) D Y)

/-- A map of the components. -/
theorem isCellReindex_prodSnd (f : I' → I) : IsCellReindex (c.prodSnd I) (c.prodSnd I')
    (fun y ↦ (f y.1, y.2)) 0 fun d ↦ (f d.1, d.2) := fun h d ↦ by
  simp [← Pi.zero_def]

/-- The inclusion of a component. -/
theorem isCellReindex_prodMk (i : I) :
    IsCellReindex (c.prodSnd I) c (fun y ↦ (i, y)) 0 fun d ↦ (i, d) := fun h d ↦ by
  simp [← Pi.zero_def]

end Components

section Sum

variable {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)} {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')} {w κ : ℝ}

/-- **The jet of a finite sum.** -/
theorem IsOneLoopJet.sum {ι : Type*} (s : Finset ι) {F : ι → ∀ a, Site (K a) →
      (Fin 4 × Site (K a) → E) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
    {M : ι → ℝ} (hs : s.Nonempty)
    (hF : ∀ i ∈ s, IsOneLoopJet l c c' e₀ e₀' ρ σ (F i) w κ (M i)) :
    IsOneLoopJet l c c' e₀ e₀' ρ σ (fun a q B ↦ ∑ i ∈ s, F i a q B) w κ (∑ i ∈ s, M i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sum_singleton] using hF i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    simp only [Finset.sum_cons]
    exact (hF i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))

end Sum

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable {n : ℕ}

/-- **The covariant curvature to the first order in the background** (Supplement
`S-prop:current-terms`(d); Core `eq:hessian-form`): the constant depends on `G` only. -/
theorem isOneLoopJet_covariantCurvature_sub
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop, ∃ S', HasFDerivAt (S m) S' 0 ∧ r m • S' = T m) :
    IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m ↦ translationL2 ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)))
      (fun m _ B ↦ r m •
        (bareMapFamily h𝔤 (covariantCurvature h𝔤 (n := P.levelSize n m 0)) (S m B) -
          bareMapFamily h𝔤 (covariantCurvature h𝔤) 0)) 0 0
      (288 * (covariantDerivativeJetConst G * M)) := by
  have hD := P.isOneLoopJet_covariantDerivative_sub hT hS0 hS
  have h1 (ν : Fin 4) := isOneLoopVertexFamily_funLeftL (E := LieSpace h𝔤) (l := atTop) 𝔤ᵣ
    (fun m ↦ isCellReindex_prodMk (P.towerChart n m 0 (Nat.zero_le _)) ν) (ν := 1) (r := 0)
    (fun d ↦ Finset.card_le_one.2 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simpa [Prod.ext_iff] using ha.trans hb.symm) le_rfl (fun _ _ ↦ by simp) 0
  have h2 (ν : Fin 4) := isOneLoopVertexFamily_funLeftL (E := LieSpace h𝔤) (l := atTop) 𝔤ᵣ
    (fun m ↦ isCellReindex_prodSnd (P.towerChart n m 0 (Nat.zero_le _)) fun μ : Fin 4 ↦ (μ, ν))
    (ν := 1) (r := 0) (fun d ↦ Finset.card_le_one.2 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simpa [Prod.ext_iff] using ha.trans hb.symm) le_rfl (fun _ _ ↦ by simp) 0
  have h3 (ν : Fin 4) := isOneLoopVertexFamily_funLeftL (E := LieSpace h𝔤) (l := atTop) 𝔤ᵣ
    (fun m ↦ isCellReindex_prodSnd (P.towerChart n m 0 (Nat.zero_le _)) fun μ : Fin 4 ↦ (ν, μ))
    (ν := 1) (r := 0) (fun d ↦ Finset.card_le_one.2 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simpa [Prod.ext_iff] using ha.trans hb.symm) le_rfl (fun _ _ ↦ by simp) 0
  have key := IsOneLoopJet.sum Finset.univ Finset.univ_nonempty fun ν _ ↦
    (((h2 ν).adjoint.sub (h3 ν).adjoint).isOneLoopJet.comp
      (hD.comp (h1 ν).isOneLoopJet le_rfl le_rfl (add_zero 0)) le_rfl le_rfl (add_zero 0))
  refine (key.mono (le_of_eq ?_)).congr fun m q B ↦ ?_
  · simp
    ring
  · simp only [bareMapFamily, covariantCurvature_eq_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [formComponent, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

variable (G) in
/-- The constant of the defect of the Hessian to the first order. -/
def curvatureDefectJetConst : ℝ :=
  ∑ i : (Fin 4 × Fin 4) × Fin 4 × Fin 4,
    |if i.1.1 < i.1.2 then plaqBracketCoeff i.2.1 i.2.2 else 0| * (900 * ‖halfBracketC G‖)

/-- The bond `k` of the plaquettes in a plane, in the charts of the cells. -/
private theorem isOneLoopVertexFamily_plaqComponent (n : ℕ) (μ ν k : Fin 4) :
    IsOneLoopVertexFamily (E := LieSpace h𝔤) atTop
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
      (fun m _ _ ↦ plaqComponent h𝔤 (P.levelSize n m 0) μ ν k) 0 0 5 := by
  classical
  obtain ⟨j, δ, hj, hδ, h⟩ := exists_isCellReindex_of_isAffineIntOver (one_mul _)
    (isCellDivision_towerBondOffset P.odd_L n 0) (isCellDivision_towerSiteOffset P.odd_L n 0)
    (fun _ ↦ (plaqDir μ ν k, ())) (v := fun _ ↦ plaqOffset μ ν k) (R := 1) fun _ i ↦ by
      fin_cases k <;> simp [plaqOffset, Pi.single_apply] <;> split_ifs <;> simp
  refine (isOneLoopVertexFamily_funLeftL (E := LieSpace h𝔤) (l := atTop) 𝔤ᵣ (fun m ↦
    h (P.towerBondChart_isAffineIntOver n m 0 (Nat.zero_le _))
      (P.towerChart_isAffineIntOver n m 0 (Nat.zero_le _))
      (P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _)) fun z d' ↦ ?_) hδ (r := 2)
        zero_le_two (fun b i ↦ by exact_mod_cast hj b i) 0).mono (le_of_eq (by simp; norm_num))
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp [plaqSite]

/-- **The defect of the Hessian to the first order in the background** (Supplement
`S-prop:current-terms`(d); Core `eq:hessian-form`): it is bounded through the curvature
`r ∂(DS(0) B)` of the background to the first order.  The constant depends on `G` only. -/
theorem isOneLoopJet_curvatureDefect
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      ((Fin 4 × Fin 4) × Site (P.levelSize n m 0) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop,
      ∃ S' : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
          (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤),
        HasFDerivAt (S m) S' 0 ∧ ∀ B p, r m • bondCurvature (S' B) p.1.1 p.1.2 p.2 = T m B p) :
    IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ B ↦ r m • bareFamily h𝔤 (curvatureDefect h𝔤 (n := P.levelSize n m 0)) (S m B))
      0 0 (curvatureDefectJetConst G * M) := by
  have hZ (p : Fin 4 × Fin 4) := (hT.funLeft (fun m ↦
    isCellReindex_prodMk (P.towerChart n m 0 (Nat.zero_le _)) p) (r := 0) le_rfl
      (fun _ _ ↦ by simp)).isOneLoopVertexFamily_pointwiseMul (e₀ := 𝔤ᵣ) (e₀' := 𝔤ᵣ)
        (β := fun _ ↦ LieSpace.halfAdL h𝔤) (norm_nonneg (halfBracketC G)) fun _ ↦ le_rfl
  have key := IsOneLoopVertexFamily.sum Finset.univ Finset.univ_nonempty
    fun (i : (Fin 4 × Fin 4) × Fin 4 × Fin 4) _ ↦
      ((P.isOneLoopVertexFamily_plaqComponent n i.1.1 i.1.2 i.2.1).adjoint.comp
        ((hZ i.1).comp (P.isOneLoopVertexFamily_plaqComponent n i.1.1 i.1.2 i.2.2) le_rfl le_rfl
          (add_zero 0)) le_rfl le_rfl (add_zero 0)).const_smul
            (if i.1.1 < i.1.2 then plaqBracketCoeff i.2.1 i.2.2 else 0)
  have key' := (key.congr (B := fun m _ B ↦ curvatureBracket h𝔤 (T m B)) fun m q B ↦ rfl).mono
    (M' := curvatureDefectJetConst G * M) (le_of_eq (by
      rw [curvatureDefectJetConst, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring))
  refine ⟨_, key', .of_forall fun m q ↦ ?_, ?_⟩
  · beta_reduce
    rw [hS0, bareFamily_zero, curvatureDefect_one, map_zero, map_zero, smul_zero, curvatureBracket]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [show (fun x ↦ (0 : (Fin 4 × Fin 4) × Site (P.levelSize n m 0) → LieSpace h𝔤) (i.1, x)) = 0
      from rfl, map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, smul_zero]
  · filter_upwards [hS] with m ⟨S', hS', hr⟩ q
    have hN := ((contDiffAt_bareFamily_curvatureDefect h𝔤 (n := P.levelSize n m 0)).differentiableAt
      one_ne_zero).hasFDerivAt
    rw [← hS0 m] at hN
    have h := (hN.comp 0 hS').fun_const_smul (r m)
    refine ⟨_, h, ?_⟩
    refine ContinuousLinearMap.hasFDerivAt (r m • (fderiv ℝ (bareFamily h𝔤 (curvatureDefect h𝔤))
      (S m 0) ∘L S')) |>.congr_of_eventuallyEq (.of_forall fun B ↦ ?_)
    rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hS0, ← map_smul,
      fderiv_bareFamily_curvatureDefect, bondCurvature_smul]
    exact congrArg (curvatureBracket h𝔤) (funext fun p ↦ (hr B p).symm)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
