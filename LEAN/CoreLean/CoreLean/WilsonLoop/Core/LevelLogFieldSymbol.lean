module

public import CoreLean.WilsonLoop.Core.AverageStencil
public import CoreLean.WilsonLoop.Core.IsScalingIntCast
public import CoreLean.WilsonLoop.Core.LandauLiftSymbol

/-!
# The first order of the averaged configurations of the levels has a bounded symbol

The logarithm `Φ_j(B)` of the averaged configuration `M^j(U(B))` of the level `j ≤ n + 1` of the
chain (`chainLevelLogField`) is to first order the linear part of the average of the level applied
to the first order of the background (Supplement `S-lem:level-lift`(iii), `S-lem:top-taylor`(i)):
`DΦ_j(0) = (L^j Q_j - d Λ_j) DΦ(0)`, with the stencil `averageStencil L j` of `Core/AverageStencil`,
which is the same on every torus.  Its coefficients have the sum `5 L^j` and it reads the fine
lattice in the distance `2 L^j`, so that with the bounds of the kernel of `DΦ(0)`
(`exists_eventually_sum_norm_fderiv_landauLift_single_le`) the maps `L^{n+1-j} DΦ_j(0)`, the first
order of `M^j(U(B))` in the units of the top lattice, have a bounded symbol, with a bound which
depends neither on `n` nor on `j` (`exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField`;
Supplement `S-prop:current-terms`(d): the averages `Q_j(U(B))` are to first order the sum over the
levels of their steps, each with the first order of the averaged configuration of its level).

## Main definitions

* `ZeroCouplingSetting.towerEmbedding`: the centres of the cells of `T^{(j)}` on the fine lattice,
  on the lattices of the tower.

## Main statements

* `configLog_toConfig`: near `1` the logarithm of a configuration is that of the chart.
* `ZeroCouplingSetting.eventually_hasFDerivAt_chainLevelLogField`: `DΦ_j(0)`.
* `ZeroCouplingSetting.exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField`: the bounded
  symbol of `L^{n+1-j} DΦ_j(0)`.

## References

* Supplement `S-lem:level-lift`(iii), `S-lem:top-taylor`(i), `S-prop:current-terms`(d),
  `S-sec:symbols` ("Symbols"); Core `prop:relative-average`(iii), `prop:relative-average-order`(i).
-/

@[expose] public section

open AddAction Filter Representation
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup
open LatticePaths (ofs)
open LatticeStencil MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The logarithm of the configuration of a gauge field near `1`** is that of the exponential
chart (`LieSpace.logChart_eq_proj_smul_logM`). -/
theorem configLog_toConfig {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {r : ℝ}
    (hr : G.IsLogRadius r) {V : GField G n} (h : ∀ μ x, ‖((V μ x : GLN) : Mat) - 1‖ ≤ r) :
    configLog hG V.toConfig = logField hG 1 V := by
  funext b
  rw [logField_apply, Pi.one_apply, Pi.one_apply, inv_one, mul_one,
    LieSpace.logChart_eq_proj_smul_logM hr (h b.1 b.2)]
  rfl

namespace Scales

variable {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) {r : ℝ}
  (S : Scales) (hr : G.IsLogRadius r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The logarithm of the average of a field near `1`**, on the lattices of the tower, is that of
the average on the lattices of the scales (`toConfig_fieldAverage_cast`), transported. -/
theorem configLog_Mpow_eq_formCast {j : ℕ} (hj : j ≤ S.k) {V : GField G S.size}
    (h : ∀ μ x, ‖((fieldAverage S hr j hj V μ x : GLN) : Mat) - 1‖ ≤ r) :
    configLog hG (Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
      (V.toConfig.cast S.size_eq_nn) j) =
        formCast (LieSpace hG) (cellNum_eq_nn hj) (logField hG 1 (fieldAverage S hr j hj V)) := by
  rw [← GField.toConfig_cast, ← toConfig_fieldAverage_cast hr S hj, GField.toConfig_cast,
    configLog_cast, configLog_toConfig hr h]

include hr in
/-- **The first order of the averages along a family through `1`** (Core
`prop:relative-average`(iii), `prop:relative-average-order`(i)): if `A(p)` is a real analytic family
of forms of the fine lattice with `A(p₀) = 0`, the logarithm of `M^j(e^{iA(p)})` has at `p₀` the
derivative `(L^j Q_j - d Λ_j) DA(p₀)`. -/
theorem hasFDerivAt_configLog_Mpow_expField {j : ℕ} (hj : j ≤ S.k)
    {A : E → Fin 4 × Site S.size → LieSpace hG} {p₀ : E} (hA : AnalyticAt ℝ A p₀)
    (h0 : A p₀ = 0) :
    HasFDerivAt (fun p ↦ configLog hG (Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
        ((expField hG 1 (A p)).toConfig.cast S.size_eq_nn) j))
      ((formCast (LieSpace hG) (cellNum_eq_nn hj)).toLinearMap.toContinuousLinearMap ∘L
        ((averageStencil S.L j).op (LieSpace hG)
          (S.levelEmbedding j (by omega))).toContinuousLinearMap ∘L fderiv ℝ A p₀) p₀ := by
  have hnear : ∀ μ x, ∀ᶠ p in 𝓝 p₀,
      ‖((fieldAverage S hr j hj (expField hG 1 (A p)) μ x : GLN) : Mat) - 1‖ ≤ r := fun μ x ↦ by
    have h1 : expField hG (1 : GField G S.size) (A p₀) = 1 := by rw [h0, expField_zero]
    have hc := (analyticAt_fieldAverage_apply S hr (V := fun p ↦ expField hG 1 (A p))
      (fun σ w ↦ (analyticAt_expField_apply hG 1 σ w (A p₀)).comp hA) h1 hj μ
        x).continuousAt.sub (continuousAt_const (y := (1 : Mat)))
    refine hc.norm.eventually (Iic_mem_nhds ?_)
    simpa [h1] using hr.pos
  have h1 := S.hasFDerivAt_logField_fieldAverage_expField hG hr hj
  rw [← h0] at h1
  refine ((ContinuousLinearMap.hasFDerivAt _).comp p₀
    (h1.comp p₀ hA.differentiableAt.hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with p hp
  exact S.configLog_Mpow_eq_formCast hG hr hj hp

end Scales

namespace ZeroCouplingSetting

open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤

/-- **The centres of the cells of the level `j` on the fine lattice** (Core `def:average`: the
points of `T^{(j)}` in `T^{(0)}`), `Scales.levelEmbedding` read on the lattices of the tower. -/
def towerEmbedding (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n + 1) :
    Site (P.levelSize n m j) → Site (P.levelSize n m 0) :=
  Site.cast (P.chainScales n m).size_eq_nn ∘
    (P.chainScales n m).levelEmbedding j ((P.le_chainScales_k m hj).trans (Nat.le_add_left _ _)) ∘
      Site.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)).symm

/-- The centres of the cells at the integer points. -/
theorem towerEmbedding_intCast (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n + 1)
    (z : Fin 4 → ℤ) :
    P.towerEmbedding n m j hj (fun μ ↦ (z μ : ZMod (P.levelSize n m j))) =
      fun μ ↦ ((L ^ j * z μ : ℤ) : ZMod (P.levelSize n m 0)) := by
  have h0 : (P.chainScales n m).levelEmbedding j
      ((P.le_chainScales_k m hj).trans (Nat.le_add_left _ _)) 0 = 0 := by
    funext μ
    change ((_ * ZMod.val (0 : ZMod ((P.chainScales n m).cellNum j)) : ℕ) :
      ZMod (P.chainScales n m).size) = 0
    rw [ZMod.val_zero, mul_zero, Nat.cast_zero]
  have h := ((P.chainScales n m).isScaling_pow_levelEmbedding
    ((P.le_chainScales_k m hj).trans (Nat.le_add_left _ _))).apply_intCast h0 z
  rw [towerEmbedding, Function.comp_apply, Function.comp_apply, Site.cast_intCast, h,
    Site.cast_intCast]
  simp

/-- **The first order of the averaged configuration of a level** (Supplement `S-lem:level-lift`
(iii), `S-lem:top-taylor`(i)): `DΦ_j(0) = (L^j Q_j - d Λ_j) DΦ(0)`, with the stencil
`averageStencil L j` of the linear part of the average. -/
theorem eventually_hasFDerivAt_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1), ∀ᶠ m in atTop,
      HasFDerivAt (P.chainLevelLogField n m j)
        (((averageStencil L j).op (LieSpace h𝔤)
          (P.towerEmbedding n m j hj)).toContinuousLinearMap ∘L
            fderiv ℝ (P.chainLogField n m) 0) 0 := by
  filter_upwards [eventually_toConfig_expField_landauLift, eventually_analyticAt_landauLift,
    eventually_landauLift_zero] with P hE hA h0 n j hj
  refine .of_forall fun m ↦ ?_
  have h := (P.chainScales n m).hasFDerivAt_configLog_Mpow_expField h𝔤 P.isLogRadius
    (P.le_chainScales_k m hj) (A := P.landauLift n m) (hA n m) (h0 n m)
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.ext fun B ↦ ?_)
  · filter_upwards [hE n m] with B hB
    rw [chainLevelLogField, ← hB]
    rfl
  · refine Eq.trans ?_ (congrArg ((averageStencil L j).op (LieSpace h𝔤)
      (P.towerEmbedding n m j hj)) (P.fderiv_chainLogField_apply n m 0 B)).symm
    have h3 := op_formCast (E := LieSpace h𝔤) (averageStencil L j) (P.chainScales n m).size_eq_nn
      (P.towerEmbedding n m j hj) (fderiv ℝ (P.landauLift n m) 0 B)
    have hι : Site.cast (P.chainScales n m).size_eq_nn.symm ∘ P.towerEmbedding n m j hj =
        (P.chainScales n m).levelEmbedding j
          ((P.le_chainScales_k m hj).trans (Nat.le_add_left _ _)) ∘
            Site.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m hj)).symm :=
      funext fun y ↦ Site.cast_cast _ _ _
    rw [hι] at h3
    exact Eq.trans rfl h3.symm

/-- The bonds of the cell of a level at the origin, in integer coordinates. -/
theorem towerBondChart_equiv_zero (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n + 1)
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    (P.towerBondChart n m j hj).equiv (0, d) =
      (d.1, fun μ ↦ (towerSiteOffset L n j d.2 μ : ZMod (P.levelSize n m j))) := by
  refine Prod.ext rfl ?_
  change (P.towerChart n m j hj).equiv (0, d.2) = _
  rw [P.towerChart_isAffineIntOver n m j hj 0 d.2, FundamentalChart.self_equiv_apply]
  simp only [Pi.zero_apply, ZMod.valMinAbs_zero, mul_zero, zero_add]

/-- `DΦ_j(0)` commutes with the translations of the top lattice. -/
theorem eventually_isIntertwiningMap_fderiv_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsIntertwiningMap
      (translation ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j)))
      (fderiv ℝ (P.chainLevelLogField n m j) 0).toLinearMap := by
  filter_upwards [eventually_isEquivariantNear_chainLevelLogField] with P he n m j hj
  refine ⟨fun g x ↦ ?_⟩
  have h := (he n m j hj).fderiv_apply g x
  rw [map_zero] at h
  simpa using h

/-- **The symbol of the first order of the averaged configuration of a level** (Supplement
`S-lem:top-taylor`(i), `S-sec:symbols`, "Symbols"): the complex extension of `DΦ_j(0)` has a
continuous periodic symbol, that of the stencil of the average after that of `DΦ(0)`. -/
theorem eventually_exists_hasFibreSymbol_fderiv_chainLevelLogField [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1),
      ∃ t : EuclideanSpace ℝ (Fin 4) →
          (Fin 4 × Unit → 𝔤ᶜ) →ₗ[ℂ] (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
        Continuous t ∧ MomentumPeriodic t ∧
        HasFibreSymbol atTop
          (fun m ↦ (FundamentalChart.self
            (Site ((P.chainScales n m).cellNum (n + 1)))).prodSnd (Fin 4))
          (fun m ↦ P.towerBondChart n m j hj)
          (fun m ↦ (RealForm.pi fun _ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) ↦
            𝔤ᵣ).extendHom (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m j) ↦ 𝔤ᵣ)
              (fderiv ℝ (P.chainLevelLogField n m j) 0).toLinearMap) t := by
  filter_upwards [eventually_exists_hasFibreSymbol_fderiv_chainLogField,
    eventually_isIntertwiningMap_fderiv_chainLogField,
    eventually_hasFDerivAt_chainLevelLogField] with P ht hT hD n j hj
  obtain ⟨t, htc, htp, ht⟩ := ht n
  obtain ⟨s, hsc, hsp, hs⟩ := exists_hasFibreSymbol_op 𝔤ᵣ
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _))
    (c' := fun m ↦ P.towerBondChart n m j hj) (ι := fun m ↦ P.towerEmbedding n m j hj)
    (r := Prod.fst) (o' := fun d μ ↦ L ^ j * towerSiteOffset L n j d.2 μ)
    (fun m d ↦ by
      rw [P.towerBondChart_equiv_zero n m j hj d]
      exact ⟨rfl, P.towerEmbedding_intCast n m j hj _⟩) (averageStencil L j)
  refine ⟨fun p ↦ s p ∘ₗ t p, hsc.linearMap_comp htc,
    fun ℓ hℓ p ↦ by simp only [hsp ℓ hℓ p, htp ℓ hℓ p], ?_⟩
  have h2 := ht.comp hs (.of_forall fun m ↦ (RealForm.isComplexification_translation _ _
    _).isIntertwiningMap_extendHom (RealForm.isComplexification_translation _ _ _) (hT n m))
  filter_upwards [h2, hD n j hj] with m hm hd q
  rw [← hm q, hd.fderiv, ContinuousLinearMap.toLinearMap_comp,
    RealForm.extendHom_comp _ (RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ 𝔤ᵣ)]
  rfl

/-- **The first order of the averaged configurations of the levels has a bounded symbol**
(Supplement `S-prop:current-terms`(d)): the maps `L^{n+1-j} DΦ_j(0)`, `j ≤ n + 1`, are maps of the
fields with a bounded symbol, with a bound which depends on `L` and `G` only.  The stencil of the
average has coefficients of sum `5 L^j` and reads the fine lattice in three cells of the top lattice
about the origin, where the sums of the kernel of `L^{n+1} DΦ(0)` with the weight of the distance
are bounded (`exists_eventually_sum_norm_fderiv_landauLift_single_le`). -/
theorem exists_eventually_isBoundedFieldMap_fderiv_chainLevelLogField
    [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1),
      IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ (L : ℝ) ^ (n + 1 - j) • fderiv ℝ (P.chainLevelLogField n m j) 0) M := by
  obtain ⟨C, hC0, hC⟩ := exists_eventually_sum_norm_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨4 * (20 * C), by positivity, ?_⟩
  filter_upwards [hC, eventually_exists_hasFibreSymbol_fderiv_chainLevelLogField,
    eventually_isIntertwiningMap_fderiv_chainLevelLogField,
    eventually_hasFDerivAt_chainLevelLogField] with P hP ht hT hD n j hj
  obtain ⟨t, htc, htp, ht⟩ := ht n j hj
  have hL : 1 ≤ L := P.odd_L.pos
  have hpow : (L : ℝ) ^ (n + 1 - j) * (L : ℝ) ^ j = (L : ℝ) ^ (n + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  refine isBoundedFieldMap_of_sum_single_le (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ (hT n m j hj).smul _) (t := fun p ↦ (((L : ℝ) ^ (n + 1 - j) : ℝ) : ℂ) • t p) ?_
    (fun ℓ hℓ p ↦ by simp only [htp ℓ hℓ p]) (htc.const_smul (((L : ℝ) ^ (n + 1 - j) : ℝ) : ℂ))
    (by positivity) ?_
  · simp only [ContinuousLinearMap.toLinearMap_smul, map_smul]
    exact ht.smul _
  filter_upwards [hD n j hj] with m hd B d
  set D := fderiv ℝ (P.chainLogField n m) 0
  have hσ := isBounded_averageStencil P.odd_L P.three_le_L j
  have hread : ∀ μ (v : Fin 4 → ℤ), (∀ ν, |v ν| ≤ (2 * L ^ j : ℕ)) →
      ∑ c, (1 + ‖fun i ↦ (c.2 i).valMinAbs‖) * ‖((L : ℝ) ^ (n + 1 - j) • D (Pi.single c (B c)))
        (μ, ofs (P.towerEmbedding n m j hj ((P.towerBondChart n m j hj).equiv (0, d)).2) v)‖ ≤
          4 * (C * ‖B‖) / (L : ℝ) ^ j := by
    intro μ v hv
    set k : Fin 4 → ℤ := fun ν ↦ L ^ j * towerSiteOffset L n j d.2 ν + v ν
    have hk (ν) : |k ν| ≤ (3 * L ^ (n + 1) : ℕ) := by
      have h1 := (isCellDivision_towerSiteOffset P.odd_L n j).two_mul_abs_le d.2 ν
      have h2 : (L : ℤ) ^ j * (2 * |towerSiteOffset L n j d.2 ν|) ≤ (L : ℤ) ^ (n + 1) := by
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
        rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hj]
      have h3 : (L : ℤ) ^ j ≤ (L : ℤ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hL) hj
      have h4 := abs_add_le ((L : ℤ) ^ j * towerSiteOffset L n j d.2 ν) (v ν)
      have h5 := hv ν
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (L : ℤ) ^ j)] at h4
      have h6 : 0 ≤ (L : ℤ) ^ j * |towerSiteOffset L n j d.2 ν| := by positivity
      push_cast at h5 ⊢
      exact h4.trans (by linarith)
    have hpt : ofs (P.towerEmbedding n m j hj ((P.towerBondChart n m j hj).equiv (0, d)).2) v =
        fun ν ↦ (k ν : ZMod (P.levelSize n m 0)) := by
      rw [P.towerBondChart_equiv_zero n m j hj d, P.towerEmbedding_intCast n m j hj]
      funext ν
      simp [ofs, k]
    rw [hpt]
    refine (P.sum_one_add_norm_valMinAbs_mul_le n m hk fun _ ↦ norm_nonneg _).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul (by norm_num) ?_ (Finset.sum_nonneg fun c _ ↦ mul_nonneg
      (add_nonneg zero_le_one (Scales.levelDist_nonneg _ _ _ _)) (norm_nonneg _)) (by norm_num)
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    refine le_trans (le_of_eq ?_)
      (hP n m B (μ, fun ν ↦ (k ν : ZMod (P.chainScales n m).size)))
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      mul_right_comm ((L : ℝ) ^ (n + 1 - j)), hpow]
    refine congrArg (fun v : LieSpace h𝔤 ↦ _ * (_ * ‖v‖))
      ((congrFun (P.fderiv_chainLogField_apply n m 0 (Pi.single c (B c))) (μ, _)).trans ?_)
    exact congrArg (fun y ↦ (fderiv ℝ (P.landauLift n m) 0 (Pi.single c (B c)) :
      Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) (μ, y))
        (Site.cast_intCast (P.chainScales n m).size_eq_nn.symm k)
  refine (le_of_eq ?_).trans ((hσ.sum_mul_norm_op_le ((P.towerBondChart n m j hj).equiv (0, d))
    (fun c _ ↦ by positivity) (by positivity) hread).trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hd.fderiv, map_smul]
    rfl
  · have : (L : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
