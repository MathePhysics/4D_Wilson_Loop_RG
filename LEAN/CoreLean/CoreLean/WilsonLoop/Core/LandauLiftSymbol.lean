module

public import CoreLean.WilsonLoop.Core.BoundedFieldKernel
public import CoreLean.WilsonLoop.Core.LandauLiftKernel
public import CoreLean.WilsonLoop.Core.LandauLogCoordinates
public import CoreLean.WilsonLoop.Core.LevelGradientJet
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol

/-!
# The derivative of the background field at the trivial configuration has a bounded symbol

The first order `A₁ = DΦ(0)B` of the background field in the field `B` of the top lattice, on the
fine lattice in the logarithmic coordinates `Φ` (`chainLogField`), and its curvature `∂A₁`, in the
units of the level: `L^{n+1} A₁` and `L^{2(n+1)} ∂A₁` are maps of the fields with a bounded symbol
(`IsBoundedFieldMap`), with a bound which depends on `L` and `G` only (Supplement
`S-prop:current-terms`(d): "the first order of the background is a singular factor").  The symbol
is that of the solution of the Landau system (`eventually_exists_fibreEquation_chainLogField`),
continuous at every momentum; the bounds are those of the sums of the kernels with the weight
`1 + |x - y|` (`exists_eventually_sum_norm_fderiv_landauLift_single_le`).

## Main statements

* `HasFibreSymbol.of_comp_eq`: the fibre symbol of the solution of an equation with an invertible
  symbol.
* `bondCurvatureL`: the curvature `∂` as a continuous linear map of the plain fields.
* `ZeroCouplingSetting.eventually_exists_hasFibreSymbol_fderiv_chainLogField`: the symbol of
  `DΦ(0)`.
* `ZeroCouplingSetting.exists_eventually_isBoundedFieldMap_fderiv_chainLogField`,
  `ZeroCouplingSetting.exists_eventually_isBoundedFieldMap_curvature_fderiv_chainLogField`: the
  bounded symbols of `L^{n+1} A₁` and `L^{2(n+1)} ∂A₁`.

## References

* Supplement `S-prop:current-terms`(d), `S-lem:top-taylor`(i), `S-sec:symbols` ("Symbols"); Core
  `thm:landau-operators`(iii).
-/

@[expose] public section

open AddAction Filter Representation
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The distance to a bond of the top lattice -/

open Blocks in
/-- **The coordinates of a point of `T^{(j)}` are bounded by its distance from the points of the
cube of `r` cells about the origin**, in the units of the level. -/
theorem Scales.one_add_norm_valMinAbs_le_levelDist (S : Scales) {j : ℕ} (hj : j ≤ S.mT + S.k)
    {r : ℕ} {k : Fin 4 → ℤ} (hk : ∀ μ, |k μ| ≤ (r * S.L ^ j : ℕ)) (y : Site (S.cellNum j)) :
    1 + ‖fun i ↦ (y i).valMinAbs‖ ≤
      (r + 1) * (1 + S.levelDist j hj (fun μ ↦ (k μ : ZMod S.size)) y) := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) j
  have h0 : S.levelEmbedding j hj 0 = 0 := by
    funext μ
    change ((_ * ZMod.val (0 : ZMod (S.cellNum j)) : ℕ) : ZMod S.size) = 0
    rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
  have h1 : S.L ^ j * dinf (0 : Site (S.cellNum j)) y = dinf 0 (S.levelEmbedding j hj y) := by
    rw [← h0]
    exact ((S.grid j hj).dinf_centre_centre 0 y).symm
  have h2 : dinf (0 : Site S.size) (fun μ ↦ (k μ : ZMod S.size)) ≤ r * S.L ^ j := by
    refine dinf_le_iff.2 fun μ ↦ ?_
    rw [cd_sub_comm, Pi.zero_apply, sub_zero]
    refine (cd_intCast_le _).trans ?_
    have := hk μ
    rw [Int.abs_eq_natAbs] at this
    omega
  have h3 := dinf_triangle (0 : Site S.size) (fun μ ↦ (k μ : ZMod S.size)) (S.levelEmbedding j hj y)
  have h4 : ‖fun i ↦ (y i).valMinAbs‖ = dinf (0 : Site (S.cellNum j)) y := by
    rw [dinf_comm, dinf_eq_norm_valMinAbs]
    simp
  have h5 : (dinf (0 : Site (S.cellNum j)) y : ℝ) ≤
      r + S.levelDist j hj (fun μ ↦ (k μ : ZMod S.size)) y := by
    rw [levelDist, ← sub_le_iff_le_add', le_div_iff₀ hL]
    rify at h1 h2 h3
    nlinarith
  have := mul_nonneg r.cast_nonneg (S.levelDist_nonneg hj (fun μ ↦ (k μ : ZMod S.size)) y)
  rw [h4]
  linarith

/-! ### The curvature as a map of the fields -/

/-- The curvature of a transported field. -/
theorem bondCurvature_formCast {E : Type*} [AddCommGroup E] [Module ℝ E] {n n' : ℕ} (h : n = n')
    (A : Fin 4 × Site n → E) (μ ν : Fin 4) (x : Site n') :
    bondCurvature (formCast E h A) μ ν x = bondCurvature A μ ν (x.cast h.symm) := by
  subst h
  rfl

open _root_.LinearMap (toContinuousLinearMap) in
/-- **The curvature `∂`** as a continuous linear map of the plain fields. -/
def bondCurvatureL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) [NeZero n] :
    (Fin 4 × Site n → E) →L[ℝ] ((Fin 4 × Fin 4) × Site n → E) :=
  toContinuousLinearMap (scalarStencilOp ℝ (fun p μ ↦ (unitShift 1 p μ : ZMod n)) d1Coeff)

@[simp]
theorem bondCurvatureL_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} [NeZero n] (A : Fin 4 × Site n → E)
    (p : (Fin 4 × Fin 4) × Site n) :
    bondCurvatureL E n A p = bondCurvature A p.1.1 p.1.2 p.2 :=
  (bondCurvature_eq_scalarStencilOp A p.1.1 p.1.2 p.2).symm

/-! ### The symbol of the solution of an equation -/

section FibreEquation

open scoped LinearMap.ModuleTopology

variable {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Y Y' : α → Type*} [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}

/-- **The fibre symbol of the solution of an equation** `A T = F` (Supplement `S-sec:symbols`,
"Symbols": "inverses ... are taken fibrewise"): if `T_a` commutes with the translations and the
symbol `s` of `A` is invertible at every momentum, the symbol of `T` is `s(p)⁻¹ f(p)`.  As
`HasFibreSymbol.isTorusSymbolAlong_blochFibre_of_comp_eq`, with the momentum `0`. -/
theorem HasFibreSymbol.of_comp_eq {T F : ∀ a, (Y a → V) →ₗ[ℂ] (Y' a → W)}
    {A : ∀ a, Module.End ℂ (Y' a → W)} {s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (D' → W)}
    {f : EuclideanSpace ℝ (Fin 4) → (D → V) →ₗ[ℂ] (D' → W)}
    (hA : HasFibreSymbol l c' c' A s) (hF : HasFibreSymbol l c c' F f)
    (hT : ∀ᶠ a in l, (translation ℂ V (Site (K a)) (Y a)).IsIntertwiningMap
      (translation ℂ W (Site (K a)) (Y' a)) (T a))
    (hAT : ∀ᶠ a in l, A a ∘ₗ T a = F a) (hs : ∀ p, IsUnit (s p)) :
    HasFibreSymbol l c c' T fun p ↦ Ring.inverse (s p) ∘ₗ f p := by
  filter_upwards [hA, hF, hT, hAT] with a hAa hFa hTa hATa q
  rw [← hFa, ← hATa, hTa.blochFibre_comp, hAa, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
    Ring.inverse_mul_cancel _ (hs _), Module.End.one_eq_id, LinearMap.id_comp]

end FibreEquation

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-- **The symbol of the first order of the background** (Supplement `S-lem:top-taylor`(i),
`S-sec:symbols`, "Symbols"): the complex extension of `DΦ(0)` has a continuous periodic symbol, at
every momentum. -/
theorem eventually_exists_hasFibreSymbol_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n : ℕ,
      ∃ t : EuclideanSpace ℝ (Fin 4) →
          (Fin 4 × Unit → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ),
        Continuous t ∧ MomentumPeriodic t ∧
        HasFibreSymbol atTop
          (fun m ↦ (FundamentalChart.self
            (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ complexFieldDerivMap 𝔤ᵣ
            (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ) (P.chainLogField n m))
          t := by
  filter_upwards [eventually_exists_fibreEquation_chainLogField,
    eventually_isEquivariantNear_chainLogField] with P h₁ he n
  obtain ⟨A, F, s, f, hA, hF, hs, hsper, hfper, hsc, hfc, hAT⟩ := h₁ n
  have hT := fun m ↦ isIntertwiningMap_complexFieldDerivMap 𝔤ᵣ
    (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
    (RealForm.isComplexification_translation _ _ _) (he n m)
  refine ⟨_, ?_, fun ℓ hℓ p ↦ ?_, hA.of_comp_eq hF (.of_forall hT) hAT hs⟩
  · exact (continuous_iff_continuousAt.2 fun p ↦
      (Module.End.continuousAt_ringInverse (hs p)).comp hsc.continuousAt).linearMap_comp hfc
  · simp only [hsper ℓ hℓ, hfper ℓ hℓ]

/-- `DΦ(0)` commutes with the translations of the top lattice. -/
theorem eventually_isIntertwiningMap_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsIntertwiningMap
      (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))) (fderiv ℝ (P.chainLogField n m) 0).toLinearMap := by
  filter_upwards [eventually_isEquivariantNear_chainLogField] with P he n m
  refine ⟨fun g x ↦ ?_⟩
  have h := (he n m).fderiv_apply g x
  rw [map_zero] at h
  simpa using h

/-- The points of the cell of the fine lattice at the origin, on the fine lattice of the torus. -/
theorem exists_towerChart_zero_cast (P : ZeroCouplingSetting G L) (n m : ℕ)
    (t : Fin 4 → Fin (L ^ (n + 1 - 0))) :
    ∃ k : Fin 4 → ℤ, (∀ μ, |k μ| ≤ (1 * L ^ (n + 1) : ℕ)) ∧
      ((P.towerChart n m 0 (Nat.zero_le _)).equiv (0, t)).cast (P.chainScales n m).size_eq_nn.symm =
        fun μ ↦ (k μ : ZMod (P.chainScales n m).size) := by
  refine ⟨towerSiteOffset L n 0 t, fun μ ↦ ?_, ?_⟩
  · have := (isCellDivision_towerSiteOffset P.odd_L n 0).two_mul_abs_le t μ
    have := abs_nonneg (towerSiteOffset L n 0 t μ)
    rw [one_mul]
    simp only [Nat.sub_zero] at *
    omega
  rw [P.towerChart_isAffineIntOver n m 0 (Nat.zero_le _) 0 t, FundamentalChart.self_equiv_apply]
  simp only [Pi.zero_apply, ZMod.valMinAbs_zero, mul_zero, zero_add]
  exact Site.cast_intCast _ _

/-- **The sums over the bonds of the top lattice, with the weight of the coordinates**, at a point
of the cube of `r` cells about the origin. -/
theorem sum_one_add_norm_valMinAbs_mul_le (P : ZeroCouplingSetting G L) (n m : ℕ) {r : ℕ}
    {k : Fin 4 → ℤ} (hk : ∀ μ, |k μ| ≤ (r * L ^ (n + 1) : ℕ))
    {f : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ} (hf : ∀ c, 0 ≤ f c) :
    ∑ c, (1 + ‖fun i ↦ (c.2 i).valMinAbs‖) * f c ≤
      (r + 1) * ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
        ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
          (fun μ ↦ (k μ : ZMod (P.chainScales n m).size)) c.2) * f c := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((P.chainScales n m).one_add_norm_valMinAbs_le_levelDist _
    (fun μ ↦ ?_) c.2) (hf c)
  rw [P.chainScales_L]
  exact hk μ

/-- The same at a point of the cell of the fine lattice at the origin. -/
private theorem sum_cell_one_add_norm_valMinAbs_mul_le (P : ZeroCouplingSetting G L) (n m : ℕ)
    (t : Fin 4 → Fin (L ^ (n + 1 - 0)))
    {f : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ} (hf : ∀ c, 0 ≤ f c) :
    ∑ c, (1 + ‖fun i ↦ (c.2 i).valMinAbs‖) * f c ≤
      2 * ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
        ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
          (((P.towerChart n m 0 (Nat.zero_le _)).equiv (0, t)).cast
            (P.chainScales n m).size_eq_nn.symm) c.2) * f c := by
  obtain ⟨k, hk, h⟩ := P.exists_towerChart_zero_cast n m t
  refine (P.sum_one_add_norm_valMinAbs_mul_le n m hk hf).trans (le_of_eq ?_)
  rw [h, Nat.cast_one, one_add_one_eq_two]

/-- **The first order of the background is bounded in the norm of the supremum, with a bounded
symbol** (Supplement `S-prop:current-terms`(d)): `L^{n+1} DΦ(0)` is a map of the fields with a
bounded symbol, with a bound depending on `L` and `G` only. -/
theorem exists_eventually_isBoundedFieldMap_fderiv_chainLogField [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ (L : ℝ) ^ (n + 1) • fderiv ℝ (P.chainLogField n m) 0) M := by
  obtain ⟨C, hC0, hC⟩ := exists_eventually_sum_norm_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨4 * (2 * C), by positivity, ?_⟩
  filter_upwards [hC, eventually_exists_hasFibreSymbol_fderiv_chainLogField,
    eventually_isIntertwiningMap_fderiv_chainLogField] with P hP ht hT n
  obtain ⟨t, htc, htp, ht⟩ := ht n
  refine isBoundedFieldMap_of_sum_single_le (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ (hT n m).smul _) (t := fun p ↦ (((L : ℝ) ^ (n + 1) : ℝ) : ℂ) • t p) ?_
    (fun ℓ hℓ p ↦ by simp only [htp ℓ hℓ p]) (htc.const_smul (((L : ℝ) ^ (n + 1) : ℝ) : ℂ))
    (by positivity) (.of_forall fun m B d ↦ ?_)
  · simp only [ContinuousLinearMap.toLinearMap_smul, map_smul]
    exact ht.smul _
  · refine (P.sum_cell_one_add_norm_valMinAbs_mul_le n m d.2 fun _ ↦ norm_nonneg _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hP n m B (d.1,
      ((P.towerChart n m 0 (Nat.zero_le _)).equiv (0, d.2)).cast
        (P.chainScales n m).size_eq_nn.symm))) zero_le_two
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [_root_.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      fderiv_chainLogField_apply]
    rfl

/-- **The curvature of the first order of the background is bounded in the norm of the supremum,
with a bounded symbol** (Supplement `S-prop:current-terms`(d)): `L^{2(n+1)} ∂DΦ(0)` is a map of the
fields with a bounded symbol, with a bound depending on `L` and `G` only.  Its symbol is that of the
curvature (`curvatureSymbol`) after that of `DΦ(0)`. -/
theorem exists_eventually_isBoundedFieldMap_curvature_fderiv_chainLogField
    [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsBoundedFieldMap atTop (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ (L : ℝ) ^ (2 * (n + 1)) •
          (bondCurvatureL (LieSpace h𝔤) (P.levelSize n m 0) ∘L
            fderiv ℝ (P.chainLogField n m) 0)) M := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_eventually_sum_norm_bondCurvature_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨4 * (2 * C), by positivity, ?_⟩
  filter_upwards [hC, eventually_exists_hasFibreSymbol_fderiv_chainLogField,
    eventually_isIntertwiningMap_fderiv_chainLogField] with P hP ht hT n
  obtain ⟨t, htc, htp, ht⟩ := ht n
  set r : ℝ := (L : ℝ) ^ (2 * (n + 1))
  have hr : 0 ≤ r := by positivity
  have hcurv (m : ℕ) : (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).IsIntertwiningMap
      (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)))
      (bondCurvatureL (LieSpace h𝔤) (P.levelSize n m 0)).toLinearMap :=
    ⟨fun g f ↦ congrArg WithLp.ofLp ((isIntertwiningMap_curvatureL2 h𝔤
      (P.towerTranslationHom n m 0)).isIntertwining g (WithLp.toLp 2 f))⟩
  refine isBoundedFieldMap_of_sum_single_le (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ ((hcurv m).comp (hT n m)).smul _)
    (t := fun p ↦ (r : ℂ) • (P.curvatureSymbol n p ∘ₗ t p)) ?_
    (fun ℓ hℓ p ↦ by
      simp only [htp ℓ hℓ p, P.curvatureSymbol_add_of_mem_cubicLattice n p hℓ])
    (((P.continuous_curvatureSymbol n).linearMap_comp htc).const_smul (r : ℂ)) (by positivity)
    (.of_forall fun m B d ↦ ?_)
  · have h1 : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _))
        (fun m ↦ (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ).extendHom
          (RealForm.pi fun _ : (Fin 4 × Fin 4) × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)
          (bondCurvatureL (LieSpace h𝔤) (P.levelSize n m 0)).toLinearMap)
        (P.curvatureSymbol n) := by
      simp only [← RealForm.piLp_extendHom_withLpMap 𝔤ᵣ 𝔤ᵣ 2]
      exact P.hasFibreSymbol_curvatureL2 n
    have h2 := (ht.comp h1 (.of_forall fun m ↦ (RealForm.isComplexification_translation _ _
      _).isIntertwiningMap_extendHom (RealForm.isComplexification_translation _ _ _) (hT n m))).smul
        (r : ℂ)
    filter_upwards [h2] with m hm q
    rw [← hm q, ContinuousLinearMap.toLinearMap_smul, map_smul,
      ContinuousLinearMap.toLinearMap_comp,
      RealForm.extendHom_comp _ (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)]
    rfl
  · refine (P.sum_cell_one_add_norm_valMinAbs_mul_le n m d.2 fun _ ↦ norm_nonneg _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hP n m B d.1.1 d.1.2
      (((P.towerChart n m 0 (Nat.zero_le _)).equiv (0, d.2)).cast
        (P.chainScales n m).size_eq_nn.symm))) zero_le_two
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [_root_.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr,
      ContinuousLinearMap.comp_apply, bondCurvatureL_apply, fderiv_chainLogField_apply]
    exact congrArg (fun v : LieSpace h𝔤 ↦ _ * (r * ‖v‖))
      (bondCurvature_formCast (P.chainScales n m).size_eq_nn _ _ _ _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
