module

public import CoreLean.SFOpBridge
public import CoreLean.WilsonLoop.Core.ChainSeqOperatorsOne
public import CoreLean.WilsonLoop.Core.FullSeqInverseForms
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.SequenceBlockSurjective

/-!
# The lower bound of `Δ'_𝖺(1)` of a level

`Δ'_𝖺(1) = D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃` of the level `j` satisfies
`‖D̄_0 y‖² + L^{-2j} ‖y‖² ≤ 3 ⟨y, Δ'_𝖺(1) y⟩` on every torus and at every order `j ≤ n + 1`
(`ZeroCouplingSetting.sq_norm_gaugeAction_add_le_inner_levelDeltaPOne`): in the units in which
`a_j = 1` it is bounded below by a number. This is Core `lem:sf-coercivity`, with its constant, on a
sequence with one layer. The inequality of Poincaré on the blocks is upstream's
`SmallFieldCoercivity.sf_coercivity`; here it is read on the matrices, on every sequence
(`SmallFieldDecay.dsqM_add_wnormM_le`), and then on the `𝔤`-valued functions of a level.

## Main statements

* `levelGaugeAverage_one_congr`: the coarse gauge average at `U = 1` does not depend on the group
  mean.
* `ZeroCouplingSetting.inner_levelDeltaPOne_eq_Phi`: the form of `Δ'_𝖺(1)` is upstream's scalar
  form at the trivial field.
* `SmallFieldDecay.dsqM_add_wnormM_le`: `eq:sf-coercivity` for the functions with values in the
  matrices.
* `ZeroCouplingSetting.sq_norm_gaugeAction_add_le_inner_levelDeltaPOne`: `eq:sf-coercivity` for a
  level; `ZeroCouplingSetting.sq_norm_le_inner_levelDeltaPOne`: its consequence without the
  gradient, with the constant `8`.

## References

* Core (`BALABAN_CORE.tex`) `lem:sf-coercivity`, `def:operators`(ii).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace CoreLean

open SequenceIndex SequenceAverages SequenceOperators MultiscaleAverages GaugeGroup LieSpace
  SmallFieldDecay

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **The coarse gauge average at `U = 1` does not depend on the group mean** used for the averaged
fields, for logarithms with `log 1 = 0`: the averages of `1` are `1`. -/
theorem levelGaugeAverage_one_congr {h m k : ℕ}
    {inN inN' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log log' : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} (hlog : log 1 = 0)
    (hlog' : log' 1 = 0) :
    levelGaugeAverage hG h m k inN log 1 = levelGaugeAverage hG h m k inN' log' 1 :=
  funext fun j ↦ by rw [levelGaugeAverage, levelGaugeAverage, Mpow_one hlog, Mpow_one hlog']

/-- **`Δ'_𝖺(1)` of a full sequence in terms of the operator of the scalar form** at the trivial
field, for every group mean with `log 1 = 0`: `a₀⁻²` times it. -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.compressL2_DeltaP_one_eq_DeltaS [NeZero N]
    {S : Lattices.SeqDom} {p : ℕ} (h : S.IsFull p)
    {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} (hlog : log 1 = 0) :
    compressL2 hG ((DeltaP S inN log 1 1).restrictScalars ℝ) =
      (a0 S ^ 2)⁻¹ • compressL2 hG ((DeltaS S.toDomSeq 1 fun _ _ ↦ 1).restrictScalars ℝ) := by
  have hlog' : LogM ((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    rw [Units.val_one, LogM_one]
  have h1 : DeltaP S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) 1 1 =
      (((a0 S ^ 2)⁻¹ : ℝ) : ℂ) • DeltaS S.toDomSeq 1 fun _ _ ↦ 1 := by
    refine (SFBounds.DeltaP_eq S 1).trans ?_
    rw [show SFBounds.Wf S 1 = fun _ _ ↦ 1 from funext₂ (RetainedUnit.Wf_oneC _),
      Complex.ofReal_inv, Complex.ofReal_pow]
  rw [← compressL2_restrictScalars_ofReal_smul, ← h1]
  have h2 := levelGaugeAverage_one_congr (hG := hG) (h := hS S) (m := S.mT) (k := S.k)
    (inN := inN) (inN' := fun _ ↦ True) (log := log)
    (log' := fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) hlog hlog'
  rw [h.compressL2_DeltaP_eq hG LatticeKappa.isGField_one (hasTransportsIn_one hlog),
    h.compressL2_DeltaP_eq hG LatticeKappa.isGField_one (hasTransportsIn_one hlog'),
    h.siteAverageL2_one hG hlog, h.siteAverageL2_one hG hlog', h2]

/-- **The scalar form at the trivial field** (Core `lem:sf-coercivity`, `eq:sf-coercivity`):
`‖∂λ‖₂² + ‖λ‖_w² ≤ 3 ⟨λ^*, Δ'_𝖺(1) λ⟩` for every `λ` with values in the matrices, on every sequence.
It is upstream's `SmallFieldCoercivity.sf_coercivity` for the values read as vectors, with the form
of `SmallFieldDecay.phi_trivial`. -/
theorem _root_.CoreLean.SmallFieldDecay.dsqM_add_wnormM_le [NeZero N] {n : ℕ} [NeZero n]
    (S : Blocks.DomSeq n) (lam : Site n → Matrix (Fin N) (Fin N) ℂ) :
    dsqM lam + wnormM S lam ≤ 3 * (Phi S 1 (fun _ _ ↦ 1) (fun x ↦ (lam x)ᴴ) lam).re := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hΦ := phi_trivial S (fun _ ↦ 0) lam
  rw [conjL_zero, conjR_zero] at hΦ
  have h := SmallFieldCoercivity.sf_coercivity S fun x ↦ flat (lam x)
  have h0 : conjForm0 S (fun _ ↦ 0) (fun x ↦ flat (lam x)) =
      SmallFieldCoercivity.dsq (fun x ↦ flat (lam x)) +
        SmallFieldCoercivity.cform S fun x ↦ flat (lam x) := by
    simp [conjForm0, SmallFieldCoercivity.dsq, SmallFieldCoercivity.cform]
  rw [← h0, dsq_flat, wnorm_flat] at h
  refine le_of_mul_le_mul_left ?_ hN
  refine (mul_add _ _ _).trans_le (h.trans_eq ?_)
  rw [show (Phi S 1 (fun _ _ ↦ 1) (fun x ↦ (lam x)ᴴ) lam).re = _ from hΦ]
  field_simp

/-- **The squared norm of the gradient at `U = 1`** of a `𝔤`-valued function, `‖D(1) y‖² = ‖∂y‖₂²`
in the units in which the spacing is `1`. -/
theorem sq_norm_covariantDerivative_one {n : ℕ} [NeZero n] (y : LieSpace.L2 hG (Site n)) :
    ‖covariantDerivative hG 1 (1 : Config N n) y‖ ^ 2 = dsqM (valL2 hG _ y) := by
  rw [← sum_hs_valL2_sq, Fintype.sum_prod_type_right, dsqM]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  have h := ofLp_covariantDerivative_apply hG (U := (1 : Config N n))
    (fun _ _ ↦ G.carrier.one_mem) 1 y μ x
  rw [Complex.ofReal_one, inv_one, one_smul] at h
  rw [hs_sq, valL2_apply, h, map_sub, LieSpace.val_adIsometry]
  simp [Ad]

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The form of the operator of the scalar form** on the `𝔤`-valued functions. -/
theorem _root_.CoreLean.SmallFieldDecay.inner_compressL2_DeltaS {n : ℕ} [NeZero n]
    (S : Blocks.DomSeq n) (U : Config N n)
    (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y : LieSpace.L2 hG (Site n)) :
    ⟪y, compressL2 hG ((DeltaS S U W).restrictScalars ℝ) y⟫_ℝ =
      (Phi S U W (valL2 hG _ y) (valL2 hG _ y)).re := by
  have h := re_wpair_valL2 hG (fun _ ↦ 1) y (DeltaS S U W (valL2 hG _ y))
  have h' : P0 (DeltaS S U W (valL2 hG _ y)) (valL2 hG _ y) =
      ConcretePairing.wpair (fun _ : Site n ↦ ((1 : ℝ) : ℂ)) (valL2 hG _ y)
        (DeltaS S U W (valL2 hG _ y)) := by
    rw [P0, pairForm0, ConcretePairing.wpair_symm]
    simp [a1]
  rw [← DeltaS_spec, h', h, PiLp.inner_apply]
  simp only [one_mul]
  rfl

/-- **The form of `Δ'_𝖺(1)` is upstream's scalar form at the trivial field** (Core
`eq:scalar-form`), on every old sequence on the torus of the chain which is full of the order `j`:
the old sequence `levelSeq` of a level `j ≤ n` (`isFull_levelSeq`) and the torus sequence `chainSeq`
of an order `j ≤ n + 1` (`isFull_chainSeq`). -/
theorem inner_levelDeltaPOne_eq_Phi {n m j : ℕ}
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)
    (hD : (RetainedUnit.oldSeq D.toSeqDom j).IsFull j)
    (y : LieSpace.L2 hG (Site (P.levelSize n m 0))) :
    ⟪y, P.levelDeltaPOne n m j y⟫_ℝ =
      (Phi (RetainedUnit.oldSeq D.toSeqDom j).toDomSeq 1 (fun _ _ ↦ 1) (valL2 hG _ y)
        (valL2 hG _ y)).re := by
  have h0 : ((P.chainScales n m).spacing 0 ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')
  have h : (P.levelDeltaPOne n m j : Module.End ℝ (LieSpace.L2 hG (Site (P.levelSize n m 0)))) =
      compressL2 hG ((DeltaS (RetainedUnit.oldSeq D.toSeqDom j).toDomSeq 1
        fun _ _ ↦ 1).restrictScalars ℝ) := by
    refine smul_right_injective _ h0 ((P.compressL2_DeltaP_oldSeq_one D hD).symm.trans ?_)
    refine (hD.compressL2_DeltaP_one_eq_DeltaS Average.logU_one).trans ?_
    exact congrArg (fun a : ℝ ↦ (a ^ 2)⁻¹ • _) D.a0_toSeqDom
  exact (congrArg (fun T : Module.End ℝ _ ↦ ⟪y, T y⟫_ℝ) h).trans (inner_compressL2_DeltaS _ _ _ y)

/-- **The scalar form of a level at `U = 1`** (Core `lem:sf-coercivity`, `eq:sf-coercivity`), in the
units of the levels, on all the tori and at all the levels `j ≤ n + 1`:
`‖D̄_0 y‖² + L^{-2j} ‖y‖² ≤ 3 ⟨y, Δ'_𝖺(1) y⟩`, with the gradient `D̄_0` of the fine lattice and the
weight `a_j^{-2} = L^{-2j}` of a sequence with one layer. -/
theorem sq_norm_gaugeAction_add_le_inner_levelDeltaPOne (n m j : ℕ) (hj : j ≤ n + 1)
    (y : LieSpace.L2 hG (Site (P.levelSize n m 0))) :
    ‖P.chainLevelGaugeAction n m 1 0 y‖ ^ 2 + ((L : ℝ) ^ (2 * j))⁻¹ * ‖y‖ ^ 2 ≤
      3 * ⟪y, P.levelDeltaPOne n m j y⟫_ℝ := by
  have h := dsqM_add_wnormM_le (P.chainSeq n m j).toDomSeq (valL2 hG _ y)
  have hw : wnormM (P.chainSeq n m j).toDomSeq (valL2 hG _ y) =
      ((L : ℝ) ^ (2 * j))⁻¹ * ‖y‖ ^ 2 := by
    rw [← sum_hs_valL2_sq, Finset.mul_sum, wnormM]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [(P.isFull_chainSeq hj m).sc_eq, hs_sq]
    rfl
  have hy : (fun x ↦ (valL2 hG (Site (SequenceAverages.N0 (P.chainSeq n m j))) y x)ᴴ) =
      valL2 hG _ y := funext fun x ↦ (valL2_apply_mem _ x).1
  have hd : ‖P.chainLevelGaugeAction n m 1 0 y‖ ^ 2 =
      dsqM (valL2 hG (Site (SequenceAverages.N0 (P.chainSeq n m j))) y) := by
    rw [← P.covariantDerivative_oldSeq_one (P.chainTorus n m)]
    exact sq_norm_covariantDerivative_one _
  rw [hy, hw] at h
  exact (congrArg (· + _) hd).trans_le (h.trans_eq (congrArg (3 * ·)
    (P.inner_levelDeltaPOne_eq_Phi (P.chainTorus n m) (P.isFull_chainSeq hj m) y).symm))

/-- **`Δ'_𝖺(1)` is bounded below in the units of the level**: `‖y‖² ≤ 8 L^{2j} ⟨y, Δ'_𝖺(1) y⟩` on
all the tori. It is weaker than Core `lem:sf-coercivity`
(`sq_norm_gaugeAction_add_le_inner_levelDeltaPOne`), which has the constant `3` and the gradient. -/
theorem sq_norm_le_inner_levelDeltaPOne (n m j : ℕ) (hj : j ≤ n + 1)
    (y : LieSpace.L2 hG (Site (P.levelSize n m 0))) :
    ‖y‖ ^ 2 ≤ 8 * (L : ℝ) ^ (2 * j) * ⟪y, P.levelDeltaPOne n m j y⟫_ℝ := by
  have h := P.sq_norm_gaugeAction_add_le_inner_levelDeltaPOne n m j hj y
  have hw : 0 ≤ ((L : ℝ) ^ (2 * j))⁻¹ * ‖y‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (P.L_pow_pos _).le) (sq_nonneg _)
  have h' : ((L : ℝ) ^ (2 * j))⁻¹ * ‖y‖ ^ 2 ≤ 8 * ⟪y, P.levelDeltaPOne n m j y⟫_ℝ := by
    linarith [sq_nonneg ‖P.chainLevelGaugeAction n m 1 0 y‖]
  exact ((inv_mul_le_iff₀ (P.L_pow_pos _)).1 h').trans_eq (by ring)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
