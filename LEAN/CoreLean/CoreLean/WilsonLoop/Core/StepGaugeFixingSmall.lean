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
the centres.  This file derives both from a bound of `A`, with constants uniform in the block size.

## Main statements

* `CoreLean.WilsonLoop.GField.expChart_mul_eq_move`: `e^{iB} V` is the move `V.move B`.
* `CoreLean.WilsonLoop.DomainSeq.norm_Cmap_smul_cast_lieForm_le`:
  `‖C(gX)‖_∞ ≤ (1 + 2L³C_ul) g ‖A‖_∞` for upstream's map `C` of a setting (upstream's
  `norm_Cmap_le`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.plaqDev_evaluationField_le`: the plaquettes of
  `V^{(n)}` in `Ω_{n+1}` are at most `2 max(B₃, 0) ε₁ / L²`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.meanDomain_stepMovedField`: the moved field of a step
  by a move of size `t` lies in the domain of the mean at the points of the blocks of `Γ_{n+1}`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepCoordinateSetting.norm_val_stepMove_le`: the move `B'(gA)`
  is at most `(7/6)(1 + 2L³C_ul) g ‖A‖_∞` at every bond.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.sum_stepGaugeFixingPointTerm_of_le`: **the functions
  of the points of `Γ_{n+1}` sum to the gauge fixing at every real fluctuation with `g ‖A‖_∞ ≤ t`,
  for `t` small uniformly in the block size.**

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

namespace DomainSeq

open RetainedUnit SequenceAverages Lattices

/-! ### The form `C(gX)` -/

section Cmap

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) [NeZero R] {hG : G.LieInput} {n : ℕ} {hn : n + 1 ≤ S.k} {rM : ℝ}

/-- **The bound of upstream's `C` at a fluctuation of a step** (Core, `def:unit-average`(iii), the
proof of `thm:fluctuation-coordinates`): for a setting `σ` of upstream of the radius `r_0(r_M)`
and the form `X` of upstream's lattice equal to the fluctuation `A` on `𝖻^*` and to zero elsewhere,
`‖C(gX)‖_∞ ≤ (1 + 2L³C_ul(r_M)) g ‖A‖_∞` (upstream's `norm_Cmap_le`), uniformly in the block
size. -/
theorem norm_Cmap_smul_cast_lieForm_le
    (σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)
    (hrM : 0 < rM) {g : ℝ} (hg : 0 ≤ g) (A : D.StepFluct hG n hn) :
    ‖σ.Cmap ((g : ℂ) • Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm
        (lieForm hG (D.stepCoordinateSets n hn).starBonds A))‖ ≤
      (1 + 2 * Lr (hS D.toSeqDom) ^ 3 * Cul (hS D.toSeqDom) rM) *
        (g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖) := by
  refine (norm_Cmap_le σ (SFBounds.one_le_hS _ D.toSeqDom.three_le_L) D.toSeqDom.one_le_mT
    (D.toSeqDom_k ▸ (by omega : n < S.k)) hrM _).trans_eq ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg, Form1.norm_cast]

end Cmap

/-! ### The domain of the mean at the moved field -/

section MeanDomain

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}

/-- **The plaquettes of `V^{(n)}` in `Ω_{n+1}`** (Core, `prop:regular-averages`(ii) at the
background of a step): in the setting of a step with `L ≤ M_c` and `2 max(B₃, 0) ε₁ ≤ c₂`, the
plaquettes of `V^{(n)} = M^n(U_{n+1})` with corners in `Ω_{n+1}` are at most `2 max(B₃, 0) ε₁/L²`:
those of `U_{n+1}` in `Ω_{n+1}` are at most `max(B₃, 0) ε₁ (a₀/a_{n+1})²`
(`IsStepSetting.mem_regularFields_max_stepBackgroundField`), and the averages double the bound
(`plaqDev_fieldAverage_le_two_mul_of_le`). -/
theorem IsStepSetting.plaqDev_evaluationField_le
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (p : Site (S.cellNum n) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites n (by omega) p ⊆ D.Ω (n + 1)) :
    (plaqDev (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V) p : ℝ) ≤
      2 * (max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2) := by
  have hα := hset.max_mul_nonneg
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hplaq := HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα
    (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) hn
  have hαL : max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2 ≤ max B₃ 0 * ε₁ := div_le_self hα hL2
  rw [evaluationField_eq_fieldAverage]
  refine plaqDev_fieldAverage_le_two_mul_of_le S hr hn (D.isUnion_cells hn) (n := n)
    n.le_succ (by positivity) (by linarith) (fun x ν σ hx ↦ (hplaq.plaqDev_le hx).trans_eq ?_)
    le_rfl p hp
  rw [Scales.mul_spacing_zero_div_succ_sq]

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
`B'_W(gA)` on `𝖻'` (`stepFineMove` extends it by zero). -/
theorem norm_val_stepMove_le (g : ℝ) (A : D.StepFluct hG n hn) (b : Fin 4 × Site (S.cellNum n)) :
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
step whose field `V^{(n)}` is a setting of the coordinates, for `g ≥ 0` and
`(1 + 2L³C_ul) g ‖A‖_∞ ≤ a_7`, the move `B'(gA)` is at most `(7/6)(1 + 2L³C_ul) g ‖A‖_∞` at every
bond (`IsCoordinateSetting.norm_lieForm_linearisedField_le_mul`), uniformly in the block size. -/
theorem IsStepCoordinateSetting.norm_val_stepMove_le
    (hcs : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) {g : ℝ} (hg : 0 ≤ g)
    (A : D.StepFluct hG n hn)
    (hA : (1 + 2 * S.L ^ 3 * unitConst r S.L) *
      (g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖) ≤ unitFixedRadius r S.L)
    (b : Fin 4 × Site (S.cellNum n)) :
    ‖LieSpace.val (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A b)‖ ≤
      7 / 6 * (1 + 2 * S.L ^ 3 * unitConst r S.L) *
        (g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖) := by
  have hgA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ =
      g * ‖lieForm hG (D.stepCoordinateSets n hn).starBonds A‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hg]
  refine (DomainSeq.norm_val_stepMove_le g A b).trans ?_
  rw [← hgA] at hA ⊢
  exact IsCoordinateSetting.norm_lieForm_linearisedField_le_mul hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega) hcs hA

end Move

/-! ### The gauge fixing at a small fluctuation -/

section Sum

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {rM : ℝ}
  {σ : CoordSetting G (r0 (hS D.toSeqDom) rM) (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}

/-- **The functions of the points of `Γ_{n+1}` sum to the gauge fixing at a small fluctuation**
(Core, the proof of `lem:remainder-local`, "The gauge fixing and the Jacobian"): in the setting of
`IsStepSetting.sum_stepGaugeFixingPointTerm`, with `2 max(B₃, 0) ε₁` small against the radius
`ϱ_m` of the mean (`hplaq`), the identity `Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` holds at
every real fluctuation with `g ‖A‖_∞ ≤ t`, for every `t` small against the numbers `a_7` of
upstream and of the Core and against `ϱ_m` (`ha7`, `hfix`, `hfix'`, `hmove`), uniformly in the block
size.  The hypotheses of the identity are `‖C(gX)‖_∞ ≤ a_7` (`norm_Cmap_smul_cast_lieForm_le`) and
the domain of the mean at the moved field (`IsStepSetting.meanDomain_stepMovedField`, with the
size of the move `IsStepCoordinateSetting.norm_val_stepMove_le`). -/
theorem IsStepSetting.sum_stepGaugeFixingPointTerm_of_le
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L)
    (hplaq : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 *
      (2 * (max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2))) ≤ meanRadiusOf r / 2)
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
  have hC : 0 ≤ 1 + 2 * Lr (hS D.toSeqDom) ^ 3 * Cul (hS D.toSeqDom) rM := by
    have := Lr_pos (hS D.toSeqDom)
    unfold Cul
    positivity
  have hC' : 0 ≤ 1 + 2 * (S.L : ℝ) ^ 3 * unitConst r S.L := by
    have := (unitConst_pos hr.pos S.odd_L.pos).le
    positivity
  have hX := (norm_Cmap_smul_cast_lieForm_le D σ hrM hg A).trans
    (mul_le_mul_of_nonneg_left hAt hC)
  refine hset.sum_stepGaugeFixingPointTerm hLMc hε₁ hsmall hcs hσ hb hrM A (hX.trans ha7)
    (hX.trans hfix) fun z hz ↦ ?_
  obtain ⟨hz, -⟩ := Scales.mem_offCentrePoints.1 hz
  refine hset.meanDomain_stepMovedField hLMc hsmall _ g A
    (hcs.norm_val_stepMove_le hg A ((mul_le_mul_of_nonneg_left hAt hC').trans hfix'))
    ?_ (CubeGrid.mem_pointsIn.1 hz)
  have h₁ := mul_le_mul_of_nonneg_left hAt (by positivity : (0 : ℝ) ≤ 4 * (7 / 6 *
      (1 + 2 * (S.L : ℝ) ^ 3 * unitConst r S.L)))
  have h₂ : (0 : ℝ) ≤ Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2) := by positivity
  nlinarith

end Sum

end DomainSeq

end CoreLean.WilsonLoop
