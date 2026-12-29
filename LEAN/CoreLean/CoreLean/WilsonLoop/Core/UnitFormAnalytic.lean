module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.StepUnitFormSetting
public import CoreLean.WilsonLoop.Core.UnitLatticeHolomorphy
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ComplexMatrixElements
public import CoreLean.WilsonLoop.Lattice.ConfigFamily
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The form of the unit lattice of a step is analytic in the pair: `thm:unit-lattice`(iii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:unit-lattice`(iii)) states that the
kernel of `Γ = C^* Δ^{(n)} C` on the functions on `𝖻^*(Λ)`, at the pairs `(e^{ia₀A'}U_{n+1}, 𝐉)`
near the background pair, is holomorphic in `(A', 𝐉)`.  This file proves it for our form of the
unit lattice of a step (`unitGamma`, `unitRealForm` of `DomainSeq.stepData`), along real analytic
families of gauge fields `U(p)` and currents `𝐉(p)` through any regular field `U₀ ∈ 𝔘(α)` with
`M α` small and its current: the entries of the kernels of `Γ` and the values of the form are real
analytic in `p`.  It is read from upstream's holomorphy of the entries of its matrix `GamV`
(`RetainedUnit.exists_analyticAt_GamV_zero_current_of_isStepSequence`,
`Core/UnitLatticeHolomorphy.lean`).

## Main statements

* `CoreLean.WilsonLoop.analyticAt_inner_apply_of_basis`,
  `apply_eq_sum_inner_blockKernel`, `analyticAt_apply_of_analyticAt_inner_blockKernel`: a family of
  quadratic forms on the functions `T → F` is analytic where the entries of the kernels of its
  operators are.
* `CoreLean.WilsonLoop.analyticAt_logField_comp`: the exponential coordinates
  `(1/i) log (U(p) U₀⁻¹)` of an analytic family of gauge fields through `U₀` are analytic;
  `CoreLean.Config.AnalyticFamilyAt.analyticAt_current`: so is the current of an analytic family
  of configurations.
* `CoreLean.WilsonLoop.regularFields_mem_nhds`, `eventually_restrict_mem_regularFields`: `𝔘_W(α')`
  is a neighbourhood of `𝔘_W(α)` for `α < α'`, so a continuous family through a field of `𝔘(α)`
  lies in `𝔘(α')` near the base point.
* `CoreLean.RetainedUnit.CoordSetting.IsStepAt.inner_blockKernel_unitGamma_stepData_eq_re_GamV`:
  at a setting of the step at a field, the entries of the kernels of our `Γ` in upstream's
  orthonormal basis of `𝔤` are the real parts of the entries of upstream's `GamV`, which do not
  depend on the setting.
* `CoreLean.WilsonLoop.DomainSeq.exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV`:
  so along a continuous family of gauge fields near a regular field, without a setting.
* `CoreLean.WilsonLoop.DomainSeq.exists_analyticAt_inner_blockKernel_unitGamma_stepData`:
  **`thm:unit-lattice`(iii)**, the entries of the kernels of `Γ` are real analytic along the
  analytic families through a regular field;
  `DomainSeq.exists_analyticAt_unitRealForm_stepData`: so are the values of the form.

## Implementation notes

* **The families.**  The Core states holomorphy in complex `(A', 𝐉)`, `A'` with values in `𝔤^c`.
  The statements here are real analyticity along real families `U(p)` of gauge fields (values in
  `G`) and of currents, over a real normed space: the families are written in the exponential
  coordinates centred at the base field, `U(p) = e^{i a₀ A'(p)} U₀` with
  `a₀ A'(p) = (1/i) log (U(p) U₀⁻¹)` (`expField_logField`), and upstream's holomorphic entries are
  composed with the real analytic `p ↦ (A'(p), 𝐉(p))` (`AnalyticAt.restrictScalars`).  Only the
  holomorphy at the base pair `(0, 𝐉(p₀))` is used; the faithful complex statement, in upstream's
  objects, is `RetainedUnit.exists_analyticAt_GamV_of_isStepSequence`.
* **The domain of the currents.**  The base current `𝐉(p₀)` lies in the domain about `J(U₀)`:
  values in `𝔤^c` and `a_{j(x)}³ |𝐉(p₀)(x) - J(U₀)(x)| < a`, `a_{j(x)}` the spacing of the layer of
  `x` in the old sequence, which bounds upstream's `vectorBlockSpacing`
  (`DomainSeq.vectorBlockSpacing_oldSeq_cast_le`).
* **The coordinates.**  The settings of the step (`CoordSetting.IsStepAt`) at the fields `U(p)`
  depend on `p`; upstream's matrix `GamV` and its index type `IdxO` do not, and the entries of our
  kernels in the orthonormal basis `LieSpace.hsOrthonormalBasis` are the real parts of its entries
  at every setting (`inner_blockKernel_unitGamma_stepData_eq_re_GamV`).

## References

* Core, `thm:unit-lattice`(iii), `def:unit-form`, `def:unit-walks`(iii), `def:regular-fields`,
  `lem:logarithm`.
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup

/-! ### Analytic families of forms from their kernels -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- **A family of operators is analytic in the inner products where its entries are**: if the
entries `⟪e_i, K(p) e_j⟫` in an orthonormal basis are analytic at `p₀`, so is `⟪X, K(p) Y⟫` for
all `X, Y` (`OrthonormalBasis.inner_eq_sum_repr_mul_inner`). -/
theorem analyticAt_inner_apply_of_basis (e : OrthonormalBasis ι ℝ F) {K : E → F →ₗ[ℝ] F}
    (h : ∀ i j, AnalyticAt ℝ (fun p ↦ ⟪e i, K p (e j)⟫) p₀) (X Y : F) :
    AnalyticAt ℝ (fun p ↦ ⟪X, K p Y⟫) p₀ := by
  rw [funext fun p ↦ e.inner_eq_sum_repr_mul_inner e (K p) X Y]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
    analyticAt_const.mul (h i j)

variable [FiniteDimensional ℝ F] {T : Type*} [Fintype T] [DecidableEq T]

/-- **A quadratic form in the kernels of its operator**: `Q(x) = Σ_{b,b'} ⟪x(b), 𝒦(b, b') x(b')⟫`,
`𝒦` the kernel (`blockKernel`) of the operator of `Q` for the pairing `fluctPairing`. -/
theorem apply_eq_sum_inner_blockKernel (Q : QuadraticForm ℝ (T → F)) (x : T → F) :
    Q x = ∑ b, ∑ b', ⟪x b, blockKernel (formOperator Q) b b' (x b')⟫ := by
  rw [← fluctPairing_formOperator_self, fluctPairing_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [blockKernel_sum, real_inner_comm, inner_sum]

/-- **A family of quadratic forms is analytic where the entries of its kernels are**: if the
entries `⟪X, 𝒦_p(b, b') Y⟫` of the kernels of the operators of `Q(p)` are analytic at `p₀`, so is
`Q(p)(x)` for every `x` (`apply_eq_sum_inner_blockKernel`). -/
theorem analyticAt_apply_of_analyticAt_inner_blockKernel {Q : E → QuadraticForm ℝ (T → F)}
    (h : ∀ b b' X Y, AnalyticAt ℝ (fun p ↦ ⟪X, blockKernel (formOperator (Q p)) b b' Y⟫) p₀)
    (x : T → F) : AnalyticAt ℝ (fun p ↦ Q p x) p₀ := by
  simp only [apply_eq_sum_inner_blockKernel]
  exact Finset.analyticAt_fun_sum _ fun b _ ↦ Finset.analyticAt_fun_sum _ fun b' _ ↦ h b b' _ _

end Kernel

/-! ### Exponential coordinates of analytic families of gauge fields -/

section Families

variable {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ} {n : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → GField G n} {p₀ : E}

/-- **The exponential coordinates of an analytic family of gauge fields are analytic** (Core
`lem:logarithm`): along a family `U(p)` of gauge fields whose values are real analytic at `p₀`,
the `1`-form `(1/i) log (U(p) U(p₀)⁻¹)` (`logField`) with values in `𝔤` is real analytic at `p₀`
(`LieSpace.analyticAt_logChart_comp_of_eq_one`).  The chart `Config.logChart` of the
configurations, at any centre, is analytic along analytic families as well
(`Config.AnalyticFamilyAt.logChart`). -/
theorem analyticAt_logField_comp [NeZero n] (hr : G.IsLogRadius r)
    (hU : GField.AnalyticFamilyAt U p₀) :
    AnalyticAt ℝ (fun p ↦ logField hG (U p₀) (U p)) p₀ := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  simp only [logField_apply]
  refine LieSpace.analyticAt_logChart_comp_of_eq_one hG hr ?_ (mul_inv_cancel _)
  simp only [Subgroup.coe_mul, Units.val_mul]
  exact (hU c.1 c.2).mul analyticAt_const

omit [NormedSpace ℝ E] in
/-- **Along a continuous family the quotients by a field stay as close to `1` as at `p₀`**: if
the family of gauge fields `U` is continuous at `p₀` and every value of `U(p₀) V₀⁻¹` lies within
`t` of `1`, then so do those of `U(p) V₀⁻¹` for `p` near `p₀`.  With `V₀ = U(p₀)` this is
`GField.eventually_norm_mul_inv_sub_one_le`; with `U(p₀) = e^{iB₀}V₀` it reads the family in the
chart of `V₀` (`GField.move_logChart`, `GField.norm_move_mul_inv_sub_one_le`). -/
theorem GField.ContinuousFamilyAt.eventually_norm_mul_inv_sub_one_lt [NeZero n]
    (hU : GField.ContinuousFamilyAt U p₀) (V₀ : GField G n) {t : ℝ}
    (h : ∀ σ w, ‖((U p₀ σ w * (V₀ σ w)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ < t) :
    ∀ᶠ p in 𝓝 p₀, ∀ σ w, ‖((U p σ w * (V₀ σ w)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ < t := by
  refine eventually_all.2 fun σ ↦ eventually_all.2 fun w ↦ ?_
  have hc : ContinuousAt (fun p ↦ ((U p σ w * (V₀ σ w)⁻¹ : G.carrier) : GLN) - (1 : Mat)) p₀ := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact ((hU σ w).mul continuousAt_const).sub continuousAt_const
  exact hc.norm.eventually (gt_mem_nhds (h σ w))

omit [NormedSpace ℝ E] in
/-- **A family of gauge fields continuous at `p₀` is near `U(p₀)` in the exponential chart**:
eventually every value of `U(p) U(p₀)⁻¹` lies in the ball `‖W - 1‖ ≤ r`, `r > 0`, so that
`U(p) = e^{i (1/i) log (U(p) U(p₀)⁻¹)} U(p₀)` for a logarithm radius (`expField_logField`). -/
theorem GField.eventually_norm_mul_inv_sub_one_le [NeZero n] {r : ℝ} (hr : 0 < r)
    (hU : GField.ContinuousFamilyAt U p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ σ w, ‖((U p σ w * (U p₀ σ w)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r :=
  (hU.eventually_norm_mul_inv_sub_one_lt (U p₀) (by simpa [mul_inv_cancel] using hr)).mono
    fun _ h σ w ↦ (h σ w).le

/-- **The current is real analytic along real analytic families** of configurations (Core,
`def:current`, `eq:current`): it is holomorphic along complex families (`analyticAt_current`), hence
real analytic along real ones (`Config.analyticAt_comp_of_forall_analyticAt`). -/
theorem _root_.CoreLean.Config.AnalyticFamilyAt.analyticAt_current [NeZero n]
    {U : E → Config N n} (hU : Config.AnalyticFamilyAt U p₀) (a : ℂ) :
    AnalyticAt ℝ (fun p ↦ current a hG (U p)) p₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := current a hG)
    (fun _ _ hV _ ↦ _root_.CoreLean.analyticAt_current a hG hV) hU

end Families

/-! ### The regular fields near a regular field -/

section Regular

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)} {hG : G.LieInput} {α α' : ℝ}

/-- **`𝔘_W(α')` is a neighbourhood of the fields of `𝔘_W(α)` for `α < α'`** (Core,
`def:regular-fields`(i)): the bounds of `𝔘_W(α)` are finitely many inequalities between continuous
functions of the field and positive multiples of `α`, which hold strictly with `α'`
(`ContinuousAt.eventually_plaqDev_le` for the plaquettes). -/
theorem regularFields_mem_nhds {U : SupportField G W} (hU : U ∈ regularFields D W hG α)
    (h : α < α') : regularFields D W hG α' ∈ 𝓝 U := by
  have h1 : ∀ᶠ V in 𝓝 U, ∀ j ∈ Set.Iic S.k, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev (V.extend 1) p : ℝ) ≤ α' * (S.spacing 0 / S.spacing j) ^ 2 :=
    (eventually_all_finite (Set.finite_Iic _)).2 fun j hj ↦
      (SupportField.continuous_extend 1).continuousAt.eventually_plaqDev_le
        (Finset.finite_toSet _) fun p hp ↦ (hU.1 j hj p hp).trans_lt <|
          mul_lt_mul_of_pos_right h (pow_pos (div_pos (S.spacing_pos 0) (S.spacing_pos j)) 2)
  have h2 : ∀ᶠ V in 𝓝 U, ∀ j ∈ Set.Iic S.k, ∀ b ∈ innerBondsIn W, b ∈ bondsIn (D.Ω j) →
      ‖current (S.spacing 0 : ℂ) hG (V.extend 1).toConfig b.1 b.2‖ ≤
        α' / S.spacing j ^ 3 := by
    refine (eventually_all_finite (Set.finite_Iic _)).2 fun j hj ↦
      (eventually_all_finset _).2 fun b hb ↦ eventually_imp_distrib_left.2 fun hbj ↦ ?_
    have hc : ContinuousAt (fun V : SupportField G W ↦
        ‖current (S.spacing 0 : ℂ) hG (V.extend 1).toConfig b.1 b.2‖) U :=
      ((continuous_current _ hG b.1 b.2).comp (SupportField.continuous_extend 1)).norm.continuousAt
    have hlt : ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖ <
        α' / S.spacing j ^ 3 :=
      (hU.2 j hj b hb hbj).trans_lt (div_lt_div_of_pos_right h (pow_pos (S.spacing_pos j) 3))
    filter_upwards [hc.eventually_lt continuousAt_const hlt] with V hV using hV.le
  filter_upwards [h1, h2] with V h1 h2
  exact ⟨fun j hj p hp ↦ h1 j hj p hp, fun j hj b hb hbj ↦ h2 j hj b hb hbj⟩

/-- **A family of gauge fields continuous at `p₀` through a field of `𝔘(α)` lies in `𝔘(α')` near
`p₀`** for `α < α'` (`regularFields_mem_nhds`). -/
theorem eventually_restrict_mem_regularFields {E : Type*} [TopologicalSpace E]
    {U : E → GField G S.size} {p₀ : E} (hU : GField.ContinuousFamilyAt U p₀)
    (h₀ : SupportField.restrict W (U p₀) ∈ regularFields D W hG α) (h : α < α') :
    ∀ᶠ p in 𝓝 p₀, SupportField.restrict W (U p) ∈ regularFields D W hG α' := by
  have hc : ContinuousAt (fun p ↦ SupportField.restrict W (U p)) p₀ := by
    refine continuousAt_pi.2 fun b ↦ ?_
    refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
    exact Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.2 (hU b.1.1 b.1.2)
  exact hc.eventually_mem (regularFields_mem_nhds h₀ h)

end Regular

end WilsonLoop

/-! ### The entries of the kernels of `Γ` at a setting of the step -/

namespace RetainedUnit.CoordSetting.IsStepAt

open WilsonLoop MultiscaleAverages SequenceAverages RetainedGauge _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R] {n : ℕ} {U : GField G S.size}
  {α : ℝ} {σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
    D.toSeqDom.mT D.toSeqDom.k n}

variable (hG : G.LieInput)

/-- **The entries of the kernels of our `Γ` are those of upstream's `GamV`** (Core,
`def:unit-form`(iii), `def:unit-walks`(iii)): at a setting of the step at a field with small
plaquettes on every `Ω_i`, `i ≤ n`, at every current `𝐉` and every set `Λ` of fine sites, the
entry `⟪e_a, 𝒦(b, b') e_{a'}⟫` of the kernel of `Γ_T = C^* Δ^{(n)} C` of our data of the step on
`T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`, `e` upstream's orthonormal basis of `𝔤`, is the real part of the entry
of upstream's matrix `GamV` of the form at the pair `(U, 𝐉)` with `V^{(n)} = M^n(U)`, at the indices
`(b, a)`, `(b', a')` of upstream's `IdxO`.  Neither side depends on the setting: `GamV` and `IdxO`
are read from the step only.

The matrix of `Γ_T` in upstream's coordinates is upstream's `Γ_R` (`GamR_eq_toMatrix'_unitGamma`),
the real part of `GamC`, which is `GamV` at the reference configuration `V^{(n)}` of the setting
(`GamV_eq_GamC_of`), and the kernels are invariant under the transport to upstream's lattice
(`blockKernel_unitGamma_cast`). -/
theorem inner_blockKernel_unitGamma_stepData_eq_re_GamV
    (hσ : σ.IsStepAt D.toSeqDom (U.toConfig.cast D.size_eq_N0)) (hr : G.IsLogRadius r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hα : 0 ≤ α) (hc : α ≤ regAvgSmallConst G r S.L)
    (hU : ∀ i ≤ n, D.HasSmallPlaquettes i U α) (hn : n + 1 ≤ S.k) (J : Form1 N S.size)
    (Λ : Finset (Site S.size)) (b b' : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
    (i j : IdxO hG D.toSeqDom n (S.emb '' (Λ : Set (Site S.size))))
    (hi : i.1.1 = (b.1.1, b.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm))
    (hj : j.1.1 = (b'.1.1, b'.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm)) :
    ⟪LieSpace.hsOrthonormalBasis hG i.2, blockKernel (unitGamma hG
        (D.stepData r n hn U.toConfig J) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)) b b'
          (LieSpace.hsOrthonormalBasis hG j.2)⟫ =
      (GamV hG D.toSeqDom n Set.univ (U.toConfig.cast (D.size_eq_N0_oldSeq n))
        (Form1.cast (D.size_eq_N0_oldSeq n) J)
        (averaged D.toSeqDom (U.toConfig.cast D.size_eq_N0) n)
        (S.emb '' (Λ : Set (Site S.size))) i j).re := by
  classical
  set Λ' := S.emb '' (Λ : Set (Site S.size))
  have hΓ := hσ.GamR_eq_toMatrix'_unitGamma hG hr hRM hα hc hU hn J (Λ := Λ')
  -- our bonds and kernels are upstream's, transported
  have h := congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)
  have hT := (D.map_unitStarBondsIn_eq_bStarLUnit hn hσ.mem_cset_iff hσ.mem_bset_iff Λ h).symm
  set c : bStarLUnit D.toSeqDom n hn σ Λ' :=
    ⟨Site.bondCastEquiv h b.1, hT ▸ Finset.mem_map_of_mem _ b.2⟩
  set c' : bStarLUnit D.toSeqDom n hn σ Λ' :=
    ⟨Site.bondCastEquiv h b'.1, hT ▸ Finset.mem_map_of_mem _ b'.2⟩
  rw [← blockKernel_unitGamma_cast hG _ D.toSeqDom_L.symm (D.cellNum_eq_nn hn) h hT
    (c := c) (c' := c') rfl rfl]
  -- the entries of the kernel are those of the matrix in upstream's coordinates
  have hcoe := toMatrix'_unitCoords_conj_apply (unitGamma hG
    ((D.stepData r n hn U.toConfig J).cast D.toSeqDom_L.symm (D.cellNum_eq_nn hn))
    (bStarLUnit D.toSeqDom n hn σ Λ')) ((bStarLEquiv D.toSeqDom n hn σ Λ').symm c, i.2)
    ((bStarLEquiv D.toSeqDom n hn σ Λ').symm c', j.2)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hΓ] at hcoe
  dsimp only at hcoe
  refine hcoe.symm.trans ?_
  simp only [GamR, Matrix.map_apply]
  rw [← hσ.Vref_eq,
    GamV_eq_GamC_of hG σ
      (Finset.ext fun c ↦ (hσ.mem_cset_iff c).trans (Finset.mem_filter_univ c).symm)
      (fun b hb ↦ (CoordSetting.mem_bStar_iff_mem_bStarO hσ.mem_cset_iff hσ.mem_bset_iff b).2 hb)]
  -- the indices agree
  congr 2 <;> refine Prod.ext (Subtype.ext ?_) rfl
  · change ((bStarLEquiv D.toSeqDom n hn σ Λ').symm c : Fin 4 × _) = i.1.1
    rw [hi]
    exact Prod.ext rfl (Site.cast_cast _ _ _)
  · change ((bStarLEquiv D.toSeqDom n hn σ Λ').symm c' : Fin 4 × _) = j.1.1
    rw [hj]
    exact Prod.ext rfl (Site.cast_cast _ _ _)

end RetainedUnit.CoordSetting.IsStepAt

/-! ### `thm:unit-lattice`(iii) -/

namespace WilsonLoop.DomainSeq

open MultiscaleAverages SequenceAverages RetainedGauge RetainedUnit _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The spacing of the block of a fine site in upstream's old sequence**: the spacing
`vectorBlockSpacing` of the block of `x` in the old sequence of the step `n` of `D.toSeqDom` is at
most `a_{min(j(x), n)}`, `j(x)` the scale of `x` in `D` (in fact equal: the old sequence has the
domains `Ω_0 ⊇ ⋯ ⊇ Ω_n`). -/
theorem vectorBlockSpacing_oldSeq_cast_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq S e he R) (n : ℕ) (x : Site S.size) :
    WalkLocal.vectorBlockSpacing (oldSeq D.toSeqDom n) (x.cast D.size_eq_N0) ≤
      S.spacing (min (D.toDomSeq.sc x) n) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  set m := min (D.toDomSeq.sc x) n
  have hm : (oldSeq D.toSeqDom n).toDomSeq.sc (x.cast D.size_eq_N0) ≤ m :=
    le_min ((sc_oldSeq_le _ n _).trans (D.sc_toSeqDom_cast x).le) (sc_oldSeq_le_n _ n _)
  have hsp : S.spacing m = S.spacing 0 * (S.L : ℝ) ^ m := by
    have h := S.spacing_div_spacing m 0
    rw [div_eq_iff (S.spacing_pos 0).ne', Nat.cast_zero, sub_zero, zpow_natCast] at h
    rw [h, mul_comm]
  rw [hsp, ← D.a0_toSeqDom]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hm) (SequenceAverages.a0_pos _).le

/-- **Near a regular field the entries of the kernels of `Γ` are the real parts of those of
upstream's `GamV`** (Core, `def:unit-form`(iii), `def:unit-walks`(iii)): for every logarithm
radius `r` there is a number `a > 0`, depending on `L`, `G` and `r` only, such that for every
sequence of domains of a step (the scale factor `L`, `R ≥ 27`, `M = L^e ≥ L`, `Ω_{n+2} = ∅`) and
every family `U(p)` of gauge fields continuous at `p₀` with `U(p₀) ∈ 𝔘(α)`, `0 ≤ α`, `M α < a`:
for `p` near `p₀`, at every current `𝐉` and every set `Λ` of fine sites, the entry
`⟪e_a, 𝒦(b, b') e_{a'}⟫` of the kernel of `Γ_T = C^* Δ^{(n)} C` of the data of the step at
`(U(p), 𝐉)`, on `T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`, is the real part of the entry of upstream's `GamV` at
`(U(p), 𝐉)` with `V^{(n)} = M^n(U(p))`, at the indices `(b, a)`, `(b', a')` of `IdxO`.

Near `p₀` the fields lie in `𝔘(a/M)` (`eventually_restrict_mem_regularFields`), at which a setting
of the step exists (`exists_coordSetting_of_mem_regularFields_of_mul_le`), and the entries are
those of `GamV` at every such setting
(`RetainedUnit.CoordSetting.IsStepAt.inner_blockKernel_unitGamma_stepData_eq_re_GamV`). -/
theorem exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → S.L ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α < a →
      ∀ {X : Type*} [TopologicalSpace X] {U : X → GField G S.size} {p₀ : X},
        SupportField.restrict univ (U p₀) ∈ regularFields D univ hG α →
        GField.ContinuousFamilyAt U p₀ →
      ∀ᶠ p in 𝓝 p₀, ∀ (J : Form1 N S.size) (Λ : Finset (Site S.size))
        (b b' : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
        (i j : IdxO hG D.toSeqDom n (S.emb '' (Λ : Set (Site S.size)))),
        i.1.1 = (b.1.1, b.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm) →
        j.1.1 = (b'.1.1, b'.1.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm) →
        ⟪LieSpace.hsOrthonormalBasis hG i.2, blockKernel (unitGamma hG
          (D.stepData r n hn (U p).toConfig J) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)) b b'
            (LieSpace.hsOrthonormalBasis hG j.2)⟫ =
          (GamV hG D.toSeqDom n Set.univ ((U p).toConfig.cast (D.size_eq_N0_oldSeq n))
            (Form1.cast (D.size_eq_N0_oldSeq n) J)
            (averaged D.toSeqDom ((U p).toConfig.cast D.size_eq_N0) n)
            (S.emb '' (Λ : Set (Site S.size))) i j).re := by
  obtain ⟨a, ha, hset⟩ := exists_coordSetting_of_mem_regularFields_of_mul_le hr hG L
  refine ⟨a, ha, fun {S} hSL e he R _ D n hn hR hLe hΩ α hα hMα X _ U p₀ hU₀ hU ↦ ?_⟩
  subst hSL
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) hLe
  have hM : (0 : ℝ) < ((S.L ^ e : ℕ) : ℝ) := by
    have := S.L_pos
    positivity
  -- near `p₀` the fields lie in `𝔘(α')`, `M α' = a`
  set α' := a / ((S.L ^ e : ℕ) : ℝ)
  have hMα' : ((S.L ^ e : ℕ) : ℝ) * α' = a := mul_div_cancel₀ _ hM.ne'
  have hαα' : α < α' := (lt_div_iff₀ hM).2 (by rwa [mul_comm])
  have hα' : 0 ≤ α' := hα.trans hαα'.le
  filter_upwards [eventually_restrict_mem_regularFields hU hU₀ hαα'] with p hp J Λ b b' i j hi hj
  obtain ⟨hc, hplaq, σ, hσ⟩ := hset rfl D hn hR hLe hΩ hα' hMα'.le (U p) hp
  exact hσ.inner_blockKernel_unitGamma_stepData_eq_re_GamV hG hr hRM hα' hc hplaq hn J Λ b b' i j
    hi hj

/-- **`thm:unit-lattice`(iii): the kernels of `Γ` are analytic in the pair** (Core,
`thm:unit-lattice`(iii), along real families): for a connected `G` there is a number `M_c ≥ L`,
depending on `L` and `G` only, and for every logarithm radius `r` a number `a > 0`, depending on
`L`, `G` and `r` only, such that for every sequence of domains of a step (the scale factor `L`,
`R ≥ 27`, `M = L^e ≥ M_c`, `Ω_{n+2} = ∅`), every field `U₀ ∈ 𝔘(α)` of the torus with `0 ≤ α`,
`M α ≤ a`, and every family `(U(p), 𝐉(p))` of gauge fields and currents over a real normed space,
real analytic at `p₀`, with `U(p₀) = U₀` and `𝐉(p₀)` in the domain of the currents about `J(U₀)`
(values in `𝔤^c`, `a_{j(x)}³ |𝐉(p₀)(x) - J(U₀)(x)| < a` on the layer of `x` in the old sequence),
the entries `⟪X, 𝒦_p(b, b') Y⟫` of the kernels of `Γ_T = C^* Δ^{(n)} C` of the data of the step at
`(U(p), 𝐉(p))`, on `T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b` for every set `Λ` of fine sites, are real analytic at
`p₀`.

The departures from the Core's statement:
* **Real families.**  The Core states holomorphy in complex `(A', 𝐉)`, `A'` and `𝐉` with values in
  `𝔤^c`, on the domain of `a₉`; the statement here is real analyticity along real families of
  `G`-valued gauge fields and of currents, at their base point.  The complex statement, in
  upstream's objects, is `RetainedUnit.exists_analyticAt_GamV_of_isStepSequence`.
* **The base point.**  The family passes through `(U₀, 𝐉(p₀))` with `(0, 𝐉(p₀))` in the Core's
  domain about `(U₀, J(U₀))` (with `A' = 0`); the field `U₀` is any field of `𝔘(α)`, of which the
  background `U_{n+1}` is one.
* **The object.**  The form is `Γ_T = C^* Δ^{(n)} C` on the functions on `𝖻^*(𝒪) ∩ Λ^{(n)}_b` with
  values in `𝔤`, not `Δ^{(n)}` on the `1`-forms on `𝖻(𝒪)`.
* **The covariance.**  Nothing is stated about the covariance `C^{(n)}(Λ)`, nor that (ii) holds at
  the pairs of the domain.

The proof: in upstream's coordinates `U(p) = e^{i a₀ A'(p)} U₀` (`expField_logField`,
`analyticAt_logField_comp`) the entries of upstream's `GamV` are holomorphic in `(A', 𝐉)` at
`(0, 𝐉(p₀))` (`exists_analyticAt_GamV_of_isStepSequence`, `zero_mem_pairDomain`,
`vectorBlockSpacing_oldSeq_cast_le`); near `p₀` the entries of our kernels in upstream's
orthonormal basis of `𝔤` are the real parts of the entries of `GamV`
(`exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV`). -/
theorem exists_analyticAt_inner_blockKernel_unitGamma_stepData [ConnectedSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a →
      ∀ U₀ : GField G S.size, SupportField.restrict univ U₀ ∈ regularFields D univ hG α →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size}
        {J : E → Form1 N S.size} {p₀ : E}, U p₀ = U₀ →
        (∀ μ x, J p₀ μ x ∈ G.lieC ∧ S.spacing (min (D.toDomSeq.sc x) n) ^ 3 *
          ‖J p₀ μ x - current (S.spacing 0 : ℂ) hG U₀.toConfig μ x‖ < a) →
        GField.AnalyticFamilyAt U p₀ → AnalyticAt ℝ J p₀ →
      ∀ (Λ : Finset (Site S.size)) (b b' : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)
        (X Y : LieSpace hG),
        AnalyticAt ℝ (fun p ↦ ⟪X, blockKernel (unitGamma hG
          (D.stepData r n hn (U p).toConfig (J p)) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ))
            b b' Y⟫) p₀ := by
  obtain ⟨a₁, ha₁, Mc, hLMc, Hhol⟩ := exists_analyticAt_GamV_of_isStepSequence hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₃, ha₃, hre⟩ := exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV hr hG L
  have ha : 0 < min a₁ a₃ := lt_min ha₁ ha₃
  refine ⟨min a₁ a₃ / 2, by positivity, fun {S} hSL e he R _ D n hn hR hMc hΩ α hα hMα
    U₀ hU₀ E _ _ U J p₀ hp₀ hJ₀ hU hJ Λ b b' X Y ↦ ?_⟩
  subst hSL hp₀
  have hLe : S.L ≤ S.L ^ e := hLMc.trans hMc
  have ha₁' : min a₁ a₃ / 2 ≤ a₁ := (half_le_self ha.le).trans (min_le_left _ _)
  have ha₃' : min a₁ a₃ / 2 < a₃ := (half_lt_self ha).trans_le (min_le_right _ _)
  -- the entries in the orthonormal basis, at upstream's indices of the coordinates
  refine analyticAt_inner_apply_of_basis (LieSpace.hsOrthonormalBasis hG) (fun k k' ↦ ?_) X Y
  set i := D.starIdx hG hn rfl ⟨b, k⟩
  set j := D.starIdx hG hn rfl ⟨b', k'⟩
  -- upstream's entry, holomorphic in `(A', 𝐉)` at `(0, 𝐉(p₀))`
  have hmem : ((0 : Form1 N (SequenceAverages.N0 D.toSeqDom)),
      Form1.cast (D.size_eq_N0_oldSeq n) (J p₀)) ∈
        PairDomain hG (oldSeq D.toSeqDom n) ((U p₀).toConfig.cast D.size_eq_N0) a₁ := by
    refine zero_mem_pairDomain hG ha₁ fun μ x ↦ ?_
    obtain ⟨x, rfl⟩ := Site.cast_surjective (D.size_eq_N0_oldSeq n) x
    have hcur := congrFun (congrFun (D.cast_current_spacing_zero hG n (U p₀).toConfig) μ)
      (x.cast (D.size_eq_N0_oldSeq n))
    rw [Form1.cast_apply_cast] at hcur
    change Form1.cast _ (J p₀) μ _ ∈ G.lieC ∧ WalkLocal.vectorBlockSpacing (oldSeq D.toSeqDom n)
      (x.cast D.size_eq_N0) ^ 3 * ‖Form1.cast _ (J p₀) μ _ -
        current (PairConcrete.aC D.toSeqDom) hG ((U p₀).toConfig.cast D.size_eq_N0) μ _‖ < a₁
    rw [Form1.cast_apply_cast, ← hcur]
    refine ⟨(hJ₀ μ x).1, lt_of_le_of_lt ?_ ((hJ₀ μ x).2.trans_le ha₁')⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (WalkLocal.vectorBlockSpacing_pos _ _).le (vectorBlockSpacing_oldSeq_cast_le D n x) 3)
      (norm_nonneg _)
  have hf := Hhol D.toSeqDom rfl (D.isStepSequence_toSeqDom hn hΩ hMc hR) _ hα
    ((restrict_univ_mem_regularFields_iff hG hα _).1 hU₀) (hMα.trans ha₁') le_rfl _ hmem _ i j
  -- the family in upstream's exponential coordinates centred at `U(p₀)`
  set V : E → GField G (SequenceAverages.N0 D.toSeqDom) := fun p ↦ (U p).cast D.size_eq_N0
  have hV : GField.AnalyticFamilyAt V p₀ := fun σ w ↦ by
    obtain ⟨w, rfl⟩ := Site.cast_surjective D.size_eq_N0 w
    simpa only [V, GField.toConfig_apply, GField.cast_apply_cast] using hU σ w
  set a₀ : ℂ := ((SequenceAverages.a0 (oldSeq D.toSeqDom n) : ℝ) : ℂ)
  have ha₀ : a₀ ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos _).ne'
  set q : E → Form1 N (SequenceAverages.N0 D.toSeqDom) × Form1 N (SequenceAverages.N0 D.toSeqDom) :=
    fun p ↦ (a₀⁻¹ • valForm hG (logField hG (V p₀) (V p)), Form1.cast D.size_eq_N0 (J p))
  have hq : AnalyticAt ℝ q p₀ := by
    have hlog := analyticAt_pi_iff.1 (analyticAt_logField_comp hG hr hV)
    refine AnalyticAt.prod (AnalyticAt.fun_const_smul (c := a₀⁻¹) ?_) ?_
    · refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
      exact (LieSpace.valL.analyticAt _).comp (hlog (μ, x))
    · refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
      simpa only [Form1.cast_apply_cast] using
        analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ μ) x
  have hq₀ : q p₀ = ((0 : Form1 N (SequenceAverages.N0 D.toSeqDom)),
      Form1.cast (D.size_eq_N0_oldSeq n) (J p₀)) := by
    refine Prod.ext ?_ rfl
    simp only [q, logField_self, map_zero, smul_zero]
  refine ((Complex.reCLM.analyticAt _).comp
    ((hf.restrictScalars (𝕜 := ℝ)).comp_of_eq hq hq₀)).congr ?_
  -- near `p₀`, our entry is the real part of upstream's
  filter_upwards [hre rfl D hn hR hLe hΩ hα (hMα.trans_lt ha₃') hU₀ hU.continuousFamilyAt,
    GField.eventually_norm_mul_inv_sub_one_le hr.pos hV.continuousFamilyAt] with p hpU hpV
  refine Eq.trans ?_ (hpU (J p) Λ b b' i j rfl rfl).symm
  have hmove : AverageHolo.moveC ((U p₀).toConfig.cast D.size_eq_N0) (a₀ • (q p).1) =
      (U p).toConfig.cast D.size_eq_N0 := by
    simp only [q, smul_smul, mul_inv_cancel₀ ha₀, one_smul]
    rw [← GField.toConfig_cast, ← toConfig_expField, expField_logField hG hr hpV,
      GField.toConfig_cast]
  simp only [Function.comp_apply, Complex.reCLM_apply, hmove]
  congr 2

/-- **`thm:unit-lattice`(iii): the form of the unit lattice is analytic in the pair** (Core,
`thm:unit-lattice`(iii), `def:unit-form`): under the hypotheses of
`exists_analyticAt_inner_blockKernel_unitGamma_stepData`, the values
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` of the form of the unit lattice of the step at `(U(p), 𝐉(p))`, on
`T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`, are real analytic at `p₀`.

The departures from the Core's statement are those of
`exists_analyticAt_inner_blockKernel_unitGamma_stepData`: real analyticity along real `G`-valued
families, where the Core has holomorphy in complex `(A', 𝐉)` on the domain of `a₉` (in upstream's
objects: `RetainedUnit.exists_analyticAt_GamV_of_isStepSequence`); the base pair is `(U₀, 𝐉(p₀))`
with `(0, 𝐉(p₀))` in the domain about `(U₀, J(U₀))`; the form is `Γ_T = C^* Δ^{(n)} C` on
`𝖻^*(𝒪) ∩ Λ^{(n)}_b`, not `Δ^{(n)}` on `𝖻(𝒪)`; nothing is stated about the covariance
`C^{(n)}(Λ)`, nor that (ii) holds at the pairs of the domain. -/
theorem exists_analyticAt_unitRealForm_stepData [ConnectedSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a →
      ∀ U₀ : GField G S.size, SupportField.restrict univ U₀ ∈ regularFields D univ hG α →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size}
        {J : E → Form1 N S.size} {p₀ : E}, U p₀ = U₀ →
        (∀ μ x, J p₀ μ x ∈ G.lieC ∧ S.spacing (min (D.toDomSeq.sc x) n) ^ 3 *
          ‖J p₀ μ x - current (S.spacing 0 : ℂ) hG U₀.toConfig μ x‖ < a) →
        GField.AnalyticFamilyAt U p₀ → AnalyticAt ℝ J p₀ →
      ∀ (Λ : Finset (Site S.size)) (x : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ → LieSpace hG),
        AnalyticAt ℝ (fun p ↦ unitRealForm hG (D.stepData r n hn (U p).toConfig (J p))
          (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ) x) p₀ := by
  obtain ⟨Mc, hLMc, H⟩ := exists_analyticAt_inner_blockKernel_unitGamma_stepData hG L
  refine ⟨Mc, hLMc, fun hr ↦ ?_⟩
  obtain ⟨a, ha, H⟩ := H hr
  refine ⟨a, ha, fun {S} hSL e he R _ D n hn hR hMc hΩ α hα hMα U₀ hU₀ E _ _ U J p₀ hp₀ hJ₀ hU hJ
    Λ ↦
    analyticAt_apply_of_analyticAt_inner_blockKernel
      (H hSL D hn hR hMc hΩ hα hMα U₀ hU₀ hp₀ hJ₀ hU hJ Λ)⟩

end WilsonLoop.DomainSeq

end CoreLean
