module

public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.StepGaugeFixingPoints
public import CoreLean.WilsonLoop.Core.TorusBackground

/-!
# The gauge fixing of a step at a small fluctuation

The identity `Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})` of the proof of `lem:remainder-local`
(Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The gauge fixing and the Jacobian") is
proved at real `A` in `Core/StepGaugeFixingPoints.lean`
(`DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm`) under two smallness conditions: the form
`C(gX)` of upstream's coordinates is at most both numbers `a_7`, and the moved field
`e^{iB'(gA)}V^{(n)}` lies in the domain of the mean at the points of the blocks of `Γ_{n+1}` but
the centres.  This file derives both from a bound of `A`, with constants uniform in the block size:
the first from the bound of `C` (`norm_Cmap_ofReal_smul_le`, `Core/LinearisedFormBridge.lean`), the
second from the bounds of the plaquettes of `V^{(n)}`
(`DomainSeq.IsStepSetting.plaqDev_evaluationField_le`) and of the move.

## Main definitions

* `CoreLean.WilsonLoop.stepGaugeFixingRadius N r L`: a radius `r_* > 0`, depending on `N`, `r_G`
  and `L` only, below which the fluctuations satisfy all the smallness conditions.

## Main statements

* `CoreLean.WilsonLoop.GField.expChart_mul_eq_move`: `e^{iB} V` is the move `V.move B`.
* `CoreLean.WilsonLoop.a7_hS_avgHoloRadius`, `CoreLean.WilsonLoop.Cul_hS_avgHoloRadius`: upstream's
  numbers `a_7` and `C_ul` of a sequence at `r_M = r_G/(16L)` are ours.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.meanDomain_stepMovedField`: the moved field of a step
  by a move of size `t` lies in the domain of the mean at the points of the blocks of `Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.norm_val_stepMove_le`: the move `B'(gA)`
  is at most `(7/6)(1 + 2L³C_ul) |g| ‖A‖_∞` at every bond.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le`: the functions
  of the points of `Γ_{n+1}` sum to the gauge fixing at every real fluctuation with `g ‖A‖_∞ ≤ t`,
  for `t` small uniformly in the block size.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius`: **the
  same for the setting of the radius `r_0(r_G/(16L))` and `g ‖A‖_∞ ≤ r_*`**.

## References

* Core, `lem:remainder-local` (the proof), `def:unit-average`(iii), `lem:group-mean`,
  `prop:regular-averages`(ii), `eq:fluctuation-weight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **`e^{iB} V` is the move of `V` by `B`**: the product of the field `e^{iB}` (`GField.expChart`)
and `V` is `V.move B`, with `B` read as matrices. -/
theorem GField.expChart_mul_eq_move {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
    (B : Fin 4 × Site n → LieSpace hG) (V : GField G n) :
    GField.expChart B * V = V.move (fun μ x ↦ LieSpace.val (B (μ, x)))
      (fun _ _ ↦ LieSpace.val_mem _) :=
  rfl

/-! ### Upstream's numbers at `r_M = r_G/(16L)` and the radius of the gauge fixing -/

section Radius

open RetainedUnit SequenceAverages Lattices

variable {r : ℝ}

/-- **Upstream's `a_7` of a sequence at `r_M = r_G/(16L)` is our `a_7`** (`unitFixedRadius`):
`a7_avgHoloRadius` at `h = (L - 1)/2 = L/2`. -/
theorem a7_hS_avgHoloRadius (S : SeqDom) :
    a7 (hS S) (avgHoloRadius r S.L) = unitFixedRadius r S.L := by
  have hL := L_eq S
  rw [show hS S = S.L / 2 by omega]
  exact a7_avgHoloRadius ⟨hS S, hL⟩

/-- **Upstream's `C_ul` of a sequence at `r_M = r_G/(16L)` is our `C_ul`** (`unitConst`):
`Cul_avgHoloRadius` at `h = (L - 1)/2 = L/2`. -/
theorem Cul_hS_avgHoloRadius (S : SeqDom) :
    Cul (hS S) (avgHoloRadius r S.L) = unitConst r S.L := by
  have hL := L_eq S
  rw [show hS S = S.L / 2 by omega]
  exact Cul_avgHoloRadius ⟨hS S, hL⟩

variable (N) (r) in
/-- **The radius `r_*` of the gauge fixing of a step** (Core, the proof of `lem:remainder-local`:
`g ‖A‖_∞ < r_*`): with `C = 1 + 2L³C_ul` and `h = (L - 1)/2`,
`r_* = min{a_7, ϱ_m/(56 √N h²)}/C`.  Below it the form `C(gX)` of upstream's coordinates is at most
`a_7`, and the move `B'(gA)`, at most `(7/6) C r_*`, keeps the moved field in the domain of the
mean (`DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius`).  It depends on `N`,
`r_G` and `L` only. -/
def stepGaugeFixingRadius (L : ℕ) : ℝ :=
  min (unitFixedRadius r L) (meanRadiusOf r / (56 * Real.sqrt N * (((L - 1) / 2 : ℕ) : ℝ) ^ 2)) /
    (1 + 2 * L ^ 3 * unitConst r L)

/-- `r_* > 0` for `r_G > 0` and `L ≥ 3`. -/
theorem stepGaugeFixingRadius_pos [NeZero N] (hr : 0 < r) {L : ℕ} (hL : 3 ≤ L) :
    0 < stepGaugeFixingRadius N r L := by
  have hL0 : 0 < L := by omega
  have h1 : (1 : ℝ) ≤ (((L - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (L - 1) / 2)
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have := unitFixedRadius_pos hr hL0
  have := unitConst_pos hr hL0
  have : 0 < meanRadiusOf r := lt_min (by norm_num) (by linarith)
  unfold stepGaugeFixingRadius
  positivity

/-- At `t ≤ r_*`, `C t` is at most `a_7`, `C = 1 + 2L³C_ul`. -/
theorem mul_le_unitFixedRadius_of_le_stepGaugeFixingRadius (hr : 0 < r) {L : ℕ} (hL : 0 < L)
    {t : ℝ} (ht : t ≤ stepGaugeFixingRadius N r L) :
    (1 + 2 * L ^ 3 * unitConst r L) * t ≤ unitFixedRadius r L := by
  have hC : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr hL
    positivity
  rw [stepGaugeFixingRadius, le_div_iff₀ hC] at ht
  linarith [min_le_left (unitFixedRadius r L)
    (meanRadiusOf r / (56 * Real.sqrt N * (((L - 1) / 2 : ℕ) : ℝ) ^ 2))]

/-- At `t ≤ r_*`, a move of the size `(7/6) C t` adds at most `ϱ_m/2` to the bound of the
quotients of the mean (`Scales.meanDomain_of_plaqBoundHS`): `√N · 6h² · 4 (7/6) C t ≤ ϱ_m/2`,
`C = 1 + 2L³C_ul`, `h = (L - 1)/2`. -/
theorem sqrt_mul_le_meanRadiusOf_div_two_of_le_stepGaugeFixingRadius (hr : 0 < r) {L : ℕ}
    (hL : 0 < L) {t : ℝ} (ht : t ≤ stepGaugeFixingRadius N r L) :
    Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (4 * (7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) * t))) ≤ meanRadiusOf r / 2 := by
  have hC : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr hL
    positivity
  have hρ : 0 ≤ meanRadiusOf r := le_min (by norm_num) (by linarith)
  set K := 56 * Real.sqrt N * (((L - 1) / 2 : ℕ) : ℝ) ^ 2
  have e : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (4 * (7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) * t))) =
        (1 + 2 * L ^ 3 * unitConst r L) * t * K / 2 := by
    simp only [K]
    ring
  rw [e]
  rcases (show 0 ≤ K by positivity).eq_or_lt with hK | hK
  · rw [← hK]
    linarith
  rw [stepGaugeFixingRadius, le_div_iff₀ hC] at ht
  have h := ht.trans (min_le_right _ _)
  rw [le_div_iff₀ hK] at h
  linarith

end Radius

namespace DomainSeq

open RetainedUnit SequenceAverages Lattices

/-! ### The domain of the mean at the moved field -/

section MeanDomain

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}

/-- **The moved field of a step lies in the domain of the mean** (Core, the proof of
`lem:remainder-local`: the transports of `e^{iB'}V^{(n)}` in the blocks of `Γ_{n+1}` are defined;
`lem:group-mean`): in the setting of a step with `L ≤ M_c` and `2 max(B₃, 0) ε₁ ≤ c₂`, if the move
`B'(gA)` of the step (`stepMove`) is at most `t` at every bond and
`√N · 6h² (2 max(B₃, 0) ε₁/L² + 4t) ≤ ϱ_m`, `h = (L - 1)/2`, then the moved field
`e^{iB'(gA)}V^{(n)}` lies in the domain of the mean of the radius `ϱ_m` at every site of `T^{(n)}`
whose block of order one has its centre in `Ω_{n+1}`.  Its values lie within `t` of those of
`V^{(n)}` (`GField.norm_coe_move_apply_sub_le`), so its plaquettes on the block are at most
`2 max(B₃, 0) ε₁/L² + 4t` (`IsStepSetting.plaqDev_evaluationField_le`,
`GField.plaqDev_le_add_of_norm_sub_le`), and `Scales.meanDomain_of_plaqBoundHS` applies. -/
theorem IsStepSetting.meanDomain_stepMovedField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) (g : ℝ)
    (A : D.StepFluct hG n hn) {t : ℝ}
    (ht : ∀ b, ‖LieSpace.val (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A b)‖ ≤ t)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (2 * (max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2) + 4 * t)) ≤ meanRadiusOf r)
    {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∈ D.Ω (n + 1)) :
    S.MeanDomain hn (meanRadiusOf r)
      (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A).toConfig z := by
  have hmove (μ : Fin 4) (x : Site (S.cellNum n)) :
      ‖((D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - ((evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V μ x :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ t := by
    rw [stepMovedField_eq_expChart_mul, GField.expChart_mul_eq_move]
    exact (GField.norm_coe_move_apply_sub_le hG _ _ _ μ x).trans (ht (μ, x))
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (ht (0, z))
  have hα := hset.max_mul_nonneg
  refine S.meanDomain_of_plaqBoundHS hn (GField.isGaugeField_toConfig _)
    (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn (W := D.Ω (n + 1))
      (((D.isUnion_cells hn).centre_mem_iff _).1 hz) fun p hp ↦
        (GField.plaqDev_le_add_of_norm_sub_le hmove p).trans
          (add_le_add (hset.plaqDev_evaluationField_le hLMc hsmall 𝔱 p hp) le_rfl))
    (by positivity) hρ (by linarith [meanRadiusOf_le_inv_1024 r])

end MeanDomain

/-! ### The size of the move -/

section Move

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S}

/-- The move `B'(gA)` of a step at a bond of `T^{(n)}` is at most the supremum of the field
`B'_W(gA)` on `𝖻'` (Core, the proof of `thm:fluctuation-coordinates`: `B'` vanishes off `𝖻'`;
`stepFineMove` extends it by zero). -/
theorem norm_val_stepMove_le_norm_lieForm_linearisedField (g : ℝ) (A : D.StepFluct hG n hn)
    (b : Fin 4 × Site (S.cellNum n)) :
    ‖LieSpace.val (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A b)‖ ≤
      ‖lieForm hG (D.stepCoordinateSets n hn).fine (linearisedField hG r S.L
        (D.stepCoordinateSets n hn) (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
          (g • A))‖ := by
  have : NeZero (S.cellNum (n + 1)) := ⟨by have := S.two_le_cellNum (n + 1); omega⟩
  rw [stepMove, stepFineMove_apply]
  split_ifs with h
  · rw [← lieForm_apply_of_mem _ h]
    exact Form1.norm_apply_le _ _ _
  · simp

/-- **The bound of the move of a step** (Core, the proof of `thm:fluctuation-coordinates`): at a
step whose field `V^{(n)}` is a setting of the coordinates, for `(1 + 2L³C_ul) |g| ‖A‖_∞ ≤ a_7`,
the move `B'(gA)` is at most `(7/6)(1 + 2L³C_ul) |g| ‖A‖_∞` at every bond
(`IsCoordinateSetting.norm_lieForm_linearisedField_le_mul`), uniformly in the block size. -/
theorem IsStepCoordinateSetting.norm_val_stepMove_le
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) (A : D.StepFluct hG n hn)
    (hA : (1 + 2 * S.L ^ 3 * unitConst r S.L) *
      (|g| * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖) ≤ unitFixedRadius r S.L)
    (b : Fin 4 × Site (S.cellNum n)) :
    ‖LieSpace.val (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A b)‖ ≤
      7 / 6 * (1 + 2 * S.L ^ 3 * unitConst r S.L) *
        (|g| * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖) := by
  have hgA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ =
      |g| * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  refine (norm_val_stepMove_le_norm_lieForm_linearisedField g A b).trans ?_
  rw [← hgA] at hA ⊢
  exact IsCoordinateSetting.norm_lieForm_linearisedField_le_mul hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega) hcs hA

end Move

/-! ### The gauge fixing at a small fluctuation -/

section Sum

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {rM : ℝ}

/-- **The functions of the points of `Γ_{n+1}` sum to the gauge fixing at a small fluctuation**
(Core, the proof of `lem:remainder-local`, "The gauge fixing and the Jacobian"): in the setting of
`IsStepSetting.sum_stepGaugeFixingPointTerm`, the identity
`Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` holds at every real fluctuation with
`0 ≤ g` and `g ‖A‖_∞ ≤ t`, for every `t` small against the numbers `a_7` of upstream and of the Core
and against the radius `ϱ_m` of the mean (`ha7`, `hfix`, `hfix'`, `hmove`), uniformly in the block
size.  The hypotheses of the identity are `‖C(gX)‖_∞ ≤ a_7` (`norm_Cmap_ofReal_smul_le`) and the
domain of the mean at the moved field (`IsStepSetting.meanDomain_stepMovedField`, with the size of
the move `IsStepCoordinateSetting.norm_val_stepMove_le` and the plaquettes of `V^{(n)}` within
`ϱ_m/2` by `2 max(B₃, 0) ε₁ ≤ c₂`).  At the radius `r_0(r_G/(16L))` of the Core the four conditions
on `t` are `t ≤ r_*` (`IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius`). -/
theorem IsStepSetting.sum_stepGaugeFixingPointTerm_of_le
    {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast
        (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) (hrM : 0 < rM) {g t : ℝ} (hg : 0 ≤ g)
    (A : D.StepFluct hG n hn)
    (hAt : g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤ t)
    (ha7 : (1 + 2 * Lr (hS D.toSeqDom) ^ 3 * Cul (hS D.toSeqDom) rM) * t ≤ a7 (hS D.toSeqDom) rM)
    (hfix : (1 + 2 * Lr (hS D.toSeqDom) ^ 3 * Cul (hS D.toSeqDom) rM) * t ≤ unitFixedRadius r S.L)
    (hfix' : (1 + 2 * S.L ^ 3 * unitConst r S.L) * t ≤ unitFixedRadius r S.L)
    (hmove : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (4 * (7 / 6 * (1 + 2 * S.L ^ 3 * unitConst r S.L) * t))) ≤ meanRadiusOf r / 2) :
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)),
        D.stepGaugeFixingPointTerm hG hn σ g y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A : ℂ) := by
  have : NeZero (S.L * S.cellNum (n + 1)) :=
    ⟨Nat.mul_ne_zero S.L_pos.ne' (by have := S.two_le_cellNum (n + 1); omega)⟩
  have hgA : |g| * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤ t := by
    rwa [abs_of_nonneg hg]
  have ht : 0 ≤ t := (by positivity : (0 : ℝ) ≤ _).trans hgA
  have hX := norm_Cmap_ofReal_smul_le σ (D.toSeqDom_k ▸ (by omega : n < S.k)) hrM
    (D.nn_toSeqDom_eq_L_mul_cellNum hn) (X := Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
      (lieForm hG _ A)) (B := A) (by rw [Form1.cast_cast]; exact Form1.cast_rfl _)
    hg ht fun b ↦ (mul_le_mul_of_nonneg_left (norm_val_le_norm_lieForm A b) hg).trans hAt
  refine hset.sum_stepGaugeFixingPointTerm hLMc hε₁ hsmall hcs hσ hb hrM A (hX.trans ha7)
    (hX.trans hfix) fun z hz ↦ ?_
  obtain ⟨hz, -⟩ := Scales.mem_offCentrePoints.1 hz
  have hC' : 0 ≤ 1 + 2 * (S.L : ℝ) ^ 3 * unitConst r S.L := by
    have := (unitConst_pos hr.pos S.odd_L.pos).le
    positivity
  have hmv := mul_le_mul_of_nonneg_left hgA hC'
  refine hset.meanDomain_stepMovedField hLMc hsmall _ g A
    (hcs.norm_val_stepMove_le g A (hmv.trans hfix')) ?_ (CubeGrid.mem_pointsIn.1 hz)
  -- the plaquettes of `V^{(n)}` take `ϱ_m/2`, the move the other half
  have hplaq := sqrt_mul_le_meanRadiusOf_div_two_of_two_mul_le_regAvgSmallConst (G := G)
    hr.pos.le (S.three_le_L.trans' (by norm_num)) hsmall
  have hmove' : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (4 * (7 / 6 * (1 + 2 * S.L ^ 3 * unitConst r S.L) *
        (|g| * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖)))) ≤ meanRadiusOf r / 2 :=
    hmove.trans' (by gcongr)
  rw [mul_add, mul_add]
  linarith

/-- **The functions of the points of `Γ_{n+1}` sum to the gauge fixing below the radius `r_*`**
(Core, the proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `g ‖A‖_∞ < r_*`):
`IsStepSetting.sum_stepGaugeFixingPointTerm_of_le` for a setting `σ` of upstream of the radius
`r_0(r_M)` at `r_M = r_G/(16L)`, as `IsStepSetting.isUnitFormSetting` provides it, where upstream's
numbers are ours (`a7_hS_avgHoloRadius`, `Cul_hS_avgHoloRadius`): the identity
`Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` holds at every real fluctuation with `0 ≤ g` and
`g ‖A‖_∞ ≤ r_*` (`stepGaugeFixingRadius`), a radius depending on `N`, `r_G` and `L` only. -/
theorem IsStepSetting.sum_stepGaugeFixingPointTerm_of_le_radius
    {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
      D.toSeqDom.mT D.toSeqDom.k n}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    (hcs : D.IsStepCoordinateSetting hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
    (hσ : σ.IsUnitFormSetting hn r
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast
        (D.size_eq_N0_oldSeq n))
      ((D.stepCoordinateSets n hn).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn)))
    (hb : ∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) {g : ℝ} (hg : 0 ≤ g) (A : D.StepFluct hG n hn)
    (hA : g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ ≤
      stepGaugeFixingRadius N r S.L) :
    ∑ y ∈ (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)),
        D.stepGaugeFixingPointTerm hG hn σ g y (fun b ↦ LieSpace.toLieC hG (A b)) =
      (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g A : ℂ) := by
  have hL : 0 < S.L := S.L_pos
  have hfix := mul_le_unitFixedRadius_of_le_stepGaugeFixingRadius (N := N) hr.pos hL le_rfl
  have hup : 1 + 2 * Lr (hS D.toSeqDom) ^ 3 * Cul (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L) =
      1 + 2 * S.L ^ 3 * unitConst r S.L := by
    have hLr : Lr (hS D.toSeqDom) = S.L := SFBounds.Lr_hS D.toSeqDom
    rw [Cul_hS_avgHoloRadius, hLr]
    rfl
  refine hset.sum_stepGaugeFixingPointTerm_of_le hLMc hε₁ hsmall hcs hσ hb
    (div_pos hr.pos (mul_pos (by norm_num) (by exact_mod_cast hL))) hg A hA ?_ ?_ hfix
    (sqrt_mul_le_meanRadiusOf_div_two_of_le_stepGaugeFixingRadius (N := N) hr.pos hL le_rfl)
  · rw [hup, a7_hS_avgHoloRadius]
    exact hfix
  · rw [hup]
    exact hfix

end Sum

end DomainSeq

end CoreLean.WilsonLoop
