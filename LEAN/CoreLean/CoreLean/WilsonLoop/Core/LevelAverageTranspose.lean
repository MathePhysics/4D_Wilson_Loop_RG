module

public import CoreLean.WilsonLoop.Core.LevelSecondOrderBounds
public import CoreLean.WilsonLoop.Core.LevelSlotTranspose

/-!
# The transposes of the averages along the background, applied to a field of the current

The current of the vertices of the averages is carried from a level to the finer ones by the
transposes of the averages at the background `U(x)` (Supplement `S-prop:current-terms`(d),
`S-eq:current-leg`).  At `U = 1` the transpose of a step maps the current of the level `i + 1` to
that of the level `i`, up to the factor `L^{-2}`, and has the norm `L^{-2}` for the norms of the
supremum.  The first order of a step in the background is local, and that of the averaged
configuration of the level `i` is at most `M L^{-(n+1-i)}`.  So for a field `u(x, y)` of the level
`j` whose part linear in the current is a multiple of the current of the level `j`, the mixed part
of `L^{2(j-i)} Q_{i→j}(U(x))ᵀ u(x, y)` is bounded in the norm of the supremum uniformly in the
levels: the changes of the steps are summable.

## Main statements

* `ZeroCouplingSetting.isBoundedFieldMap_levelCurrentField`: the current of a level is bounded.
* `ZeroCouplingSetting.adjoint_chainLevelStepAt_expField`: the transpose of a step at `e^{iz}`.
* `ZeroCouplingSetting.hasBoundedMixedPart_adjoint_chainLevelStep`: one step.
* `ZeroCouplingSetting.hasBoundedMixedPart_adjoint_seqCompFrom`: all the steps
  between two levels.

## References

* Core `prop:relative-average`(viii).  Supplement `S-prop:current-terms`(d), `S-eq:current-leg`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

attribute [local instance] AddAction.prodSnd

namespace ZeroCouplingSetting

open GaugeGroup LatticePaths MultiscaleAverages
open scoped TowerAction LinearMap.ModuleTopology Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The current of a level is a bounded map of the fields** (Supplement
`S-prop:current-terms`(d)), by `8`, for all the levels. -/
theorem isBoundedFieldMap_levelCurrentField (n : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i hi) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelCurrentField n m hi) 8 :=
  ⟨_, P.isBoundedFieldSymbol_levelCurrentSymbol n hi,
    fun m ↦ P.isIntertwiningMap_levelCurrentField n m hi, P.hasFibreSymbol_levelCurrentField n hi⟩

variable (G) in
/-- The coefficients of a step of the averages at the slots `(ν, x)` of the reference torus
(`bareStepCoeff`). -/
def stepSlotCoeff (h : ℕ) (μ : Fin 4)
    (z : Fin 4 × Site (4 * h + 2) → LieSpace G.lieInput_of_compactSpace)
    (s : Fin 4 × Site (4 * h + 2)) :
    LieSpace G.lieInput_of_compactSpace →L[ℝ] LieSpace G.lieInput_of_compactSpace :=
  bareStepCoeff G.lieInput_of_compactSpace h s.2 (μ, ()) (s.1, ()) z

/-- **The values of a step of the averages at `e^{iz}`** by the readings of the stencil (Core
`prop:relative-average`(viii)). -/
theorem chainLevelStepAt_expField_apply {n i : ℕ} (hi : i ≤ n) (m : ℕ)
    (z : Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m i)))
    (b : Fin 4 × Site (P.levelSize n m (i + 1))) :
    (P.chainLevelStepAt n m i (expField h𝔤 1 z).toConfig A).ofLp b =
      ∑ s : Fin 4 × Site (4 * ((L - 1) / 2) + 2), stepSlotCoeff G ((L - 1) / 2) b.1
        (fun j ↦ z (j.1, ofs (up (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k i b.2) (stepBoxOffset ((L - 1) / 2) j.2))) s
        ((P.levelSlotReading n m i s.1 (stepBoxOffset ((L - 1) / 2) s.2) A).ofLp b) := by
  refine (P.isDecimatedBondLocalStencil_bareChainLevelStep m hi z A b.2 (b.1, ())).trans ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  exact Finset.sum_comm

/-- **The transpose of a step of the averages at `e^{iz}`** (Core `prop:relative-average`(viii)): it
differs from that at `1` by the transposes of the readings of the stencil, applied to the transposed
changes of the coefficients. -/
theorem adjoint_chainLevelStepAt_expField {n i : ℕ} (hi : i ≤ n) (m : ℕ)
    (z : Fin 4 × Site (P.levelSize n m i) → LieSpace G.lieInput_of_compactSpace)
    (u : Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace G.lieInput_of_compactSpace) :
    fieldMapL2 h𝔤 (P.chainLevelStepAt n m i (expField h𝔤 1 z).toConfig).adjoint u =
      fieldMapL2 h𝔤 (P.chainLevelStepAt n m i 1).adjoint u +
        ∑ s, fieldMapL2 h𝔤 (P.levelSlotReading n m i s.1
          (stepBoxOffset ((L - 1) / 2) s.2)).adjoint fun b ↦
            slotCoeffChange (stepSlotCoeff G ((L - 1) / 2)) s b.1 (fun j ↦ z (j.1, ofs
              (up (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k i
                b.2) (stepBoxOffset ((L - 1) / 2) j.2))) (u b) := by
  have h1 : (expField h𝔤 1 (0 : Fin 4 × Site (P.levelSize n m i) → LieSpace h𝔤)).toConfig = 1 := by
    rw [expField_zero]
    rfl
  refine WithLp.toLp_injective 2 (ext_inner_right ℝ fun A ↦ ?_)
  rw [WithLp.toLp_add, WithLp.toLp_sum, inner_add_left, sum_inner]
  simp only [fieldMapL2_apply, WithLp.toLp_ofLp, LinearMap.adjoint_inner_left, PiLp.inner_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← h1, P.chainLevelStepAt_expField_apply hi, P.chainLevelStepAt_expField_apply hi, inner_sum,
    inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [slotCoeffChange, ContinuousLinearMap.adjoint_inner_left, _root_.sub_apply, inner_sub_right]
  exact (add_sub_cancel _ _).symm

variable (G L) in
/-- The constant of the transpose of a step of the averages to the first order. -/
def stepTransposeConst : ℝ :=
  (L : ℝ) ^ 2 * slotTransposeConst (stepSlotCoeff G ((L - 1) / 2)) (2 * L)

omit [NeZero N] in
theorem stepTransposeConst_nonneg : 0 ≤ stepTransposeConst G L :=
  mul_nonneg (by positivity) (slotTransposeConst_nonneg _ _)

/-- **One step of the averages, transposed, along the background** (Supplement
`S-prop:current-terms`(d)): if the first order `L^{n+1-i} DΦ_i(0)` of the averaged configuration of
the level `i` is bounded by `C`, the mixed part of `L² Q̃_i(U(x))ᵀ u(x, y)` is that of `u`, up to a
term which decays geometrically in the number `n + 1 - i` of the levels above.  This term contains
the part `T` of `u` linear in the current only. -/
theorem hasBoundedMixedPart_adjoint_chainLevelStep {n i : ℕ} (hi : i ≤ n) {C : ℝ}
    (hP : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ (L : ℝ) ^ (n + 1 - i) • fderiv ℝ (P.chainLevelLogField n m i) 0) C)
    (hid : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, P.chainLevelConfig n m (P.chainLandauConfig n m B) i =
      (expField h𝔤 1 (P.chainLevelLogField n m i B)).toConfig)
    {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace h𝔤}
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m (i + 1)) → LieSpace h𝔤)} {M₀ M : ℝ}
    (hu : HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
      𝔤ᵣ 𝔤ᵣ u T M₀)
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m (i + 1) (Nat.succ_le_succ hi))
      𝔤ᵣ 𝔤ᵣ T M) :
    HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m i (hi.trans n.le_succ)) 𝔤ᵣ 𝔤ᵣ
      (fun m p ↦ (L : ℝ) ^ 2 • fieldMapL2 h𝔤
        (P.chainLevelStep n m (P.chainLandauConfig n m p.1) i).adjoint (u m p))
      (fun m ↦ (L : ℝ) ^ 2 • (fieldMapL2 h𝔤 (P.chainLevelStep n m 1 i).adjoint ∘L T m))
      (M₀ + ((L : ℝ) ^ (n + 1 - i))⁻¹ * (stepTransposeConst G L * C * M)) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  have hi' := hi.trans n.le_succ
  have := P.neZero_pow (n + 1 - i)
  have := P.neZero_pow (n + 1 - (i + 1))
  have h1 (m) := P.chainLandauConfig_zero n m
  -- the step at `1`
  have h0 := hu.comp_adjoint_left (e₂ := 𝔤ᵣ) (R := fun m ↦ P.chainLevelStep n m 1 i)
    (fun m ↦ P.isIntertwiningMap_chainLevelStep_one (.id _) hi)
    (P.hasFibreSymbol_chainLevelStep_one n i hi) (fun m f ↦ fieldMapL2_apply h𝔤 _ f)
    (C := ((L : ℝ) ^ 2)⁻¹) (by
      have h := (P.norm_columnL_phaseTwist_levelStepSymbol_le hi 0 0).1
      rwa [phaseTwist_apply_zero] at h)
  -- the change
  have hS := hP.const_smul ((L : ℝ) ^ (n + 1 - i))⁻¹
  simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero (n + 1 - i) hL), one_smul] at hS
  have hz : ∀ᶠ m in atTop, P.chainLevelLogField n m i 0 = 0 ∧
      ContDiffAt ℝ 2 (P.chainLevelLogField n m i) 0 ∧
        fderiv ℝ (P.chainLevelLogField n m i) 0 = fderiv ℝ (P.chainLevelLogField n m i) 0 :=
    .of_forall fun m ↦ ⟨P.chainLevelLogField_zero hi',
      (P.analyticAt_chainLevelLogField hi' (h1 m)
        (P.analyticAt_chainLandauConfig n m)).contDiffAt, rfl⟩
  have h2 := P.hasBoundedMixedPart_sum_adjoint_levelSlotReading hi (ν := Prod.fst)
    (w := fun s : Fin 4 × Site (4 * ((L - 1) / 2) + 2) ↦ stepBoxOffset ((L - 1) / 2) s.2)
    (R := 2 * L) (fun s μ ↦ P.abs_stepBoxOffset_le s.2 μ) (Γ := stepSlotCoeff G ((L - 1) / 2))
    (fun μ s ↦ (analyticAt_bareStepCoeff _ _ _ _ _).contDiffAt) hu hT hS hz
  have h3 := ((h0.add h2).const_smul ((L : ℝ) ^ 2)).congr_of_eventuallyEq
    (w' := fun m p ↦ (L : ℝ) ^ 2 • fieldMapL2 h𝔤
      (P.chainLevelStep n m (P.chainLandauConfig n m p.1) i).adjoint (u m p)) ?_
  · simp only [add_zero] at h3
    refine h3.mono (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), stepTransposeConst]
    field_simp
  · filter_upwards [hid] with m hm
    filter_upwards [(continuous_fst.tendsto' _ _ rfl).eventually hm] with p hp
    refine congrArg _ ?_
    have h4 : P.chainLevelStepAt n m i 1 = P.chainLevelStep n m 1 i := by
      rw [chainLevelStep_eq_chainLevelStepAt, P.chainLevelConfig_one hi']
    rw [chainLevelStep_eq_chainLevelStepAt, hp, P.adjoint_chainLevelStepAt_expField hi m, h4]

/-- **The averages between two levels, transposed, along the background** (Supplement
`S-prop:current-terms`(d), `S-eq:current-leg`): if the part of a field `u(x, y)` of the level `j`
linear in the current is the multiple by `r` of the current of the level `j`, then that of the field
`L^{2(j-i)} Q_{i→j}(U(x))ᵀ u(x, y)` is the same multiple of the current of the level `i`, and the
bound of the mixed part increases by at most `|r|` times a constant, uniformly in the levels. -/
theorem hasBoundedMixedPart_adjoint_seqCompFrom {n j : ℕ} (hj : j ≤ n + 1) {C : ℝ}
    (hP : ∀ i (hi : i ≤ n + 1), IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m i hi) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ (L : ℝ) ^ (n + 1 - i) • fderiv ℝ (P.chainLevelLogField n m i) 0) C)
    (hid : ∀ i ≤ n + 1, ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0,
      P.chainLevelConfig n m (P.chainLandauConfig n m B) i =
        (expField h𝔤 1 (P.chainLevelLogField n m i B)).toConfig)
    {u : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) ×
      (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
        Fin 4 × Site (P.levelSize n m j) → LieSpace h𝔤} {r M₀ : ℝ}
    (hu : HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ u
      (fun m ↦ r • P.levelCurrentField n m hj) M₀) {i : ℕ} (hij : i ≤ j) :
    HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m i (hij.trans hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m p ↦ (L : ℝ) ^ (2 * (j - i)) • fieldMapL2 h𝔤 (seqCompFrom
        (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) hij).adjoint (u m p))
      (fun m ↦ r • P.levelCurrentField n m (hij.trans hj))
      (M₀ + 48 * (stepTransposeConst G L * C) * |r|) := by
  have hC : 0 ≤ C := (hP j hj).nonneg
  have hK := stepTransposeConst_nonneg (G := G) (L := L)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  suffices h : HasBoundedMixedPart atTop (fun m ↦ P.towerBondChart n m i (hij.trans hj)) 𝔤ᵣ 𝔤ᵣ
      (fun m p ↦ (L : ℝ) ^ (2 * (j - i)) • fieldMapL2 h𝔤 (seqCompFrom
        (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) hij).adjoint (u m p))
      (fun m ↦ r • P.levelCurrentField n m (hij.trans hj))
      (M₀ + (∑ k ∈ Finset.Ico i j, ((L : ℝ) ^ (n + 1 - k))⁻¹) *
        (stepTransposeConst G L * C * (|r| * 8))) by
    refine h.mono (add_le_add_right ?_ _)
    have h1 : ∑ k ∈ Finset.Ico i j, ((L : ℝ) ^ (n + 1 - k))⁻¹ ≤ 6 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2
        (Finset.mem_Ico.1 hk).2) fun _ _ _ ↦ by positivity).trans (sum_inv_pow_le P.three_le_L hj)
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  induction hd : j - i generalizing i with
  | zero =>
    obtain rfl : i = j := by omega
    simpa [fieldMapL2] using hu
  | succ d ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    have h2 := P.hasBoundedMixedPart_adjoint_chainLevelStep (by omega) (hP i (by omega))
      (hid i (by omega)) h1 ((P.isBoundedFieldMap_levelCurrentField n _).const_smul r)
    convert h2 using 1
    · funext m p
      rw [seqCompFrom_eq_comp _ (show i + 1 ≤ j by omega), LinearMap.adjoint_comp,
        ContinuousLinearMap.map_smul, smul_smul, ← pow_add,
        show 2 + 2 * d = 2 * (d + 1) by ring]
      rfl
    · funext m
      refine ContinuousLinearMap.ext fun B ↦ ?_
      have h3 := P.adjoint_chainLevelStep_levelCurrentField m (j := i) (by omega) B
      rw [_root_.smul_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        _root_.smul_apply, map_smul, fieldMapL2_apply, h3, WithLp.ofLp_smul, smul_comm r, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero 2 hL), one_smul]
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
