module

public import CoreLean.LevelsBridge
public import CoreLean.RAF7
public import CoreLean.RelativeAverageRef
public import CoreLean.RemainderAnalytic
public import CoreLean.RetainedVariationalTangent
public import CoreLean.WilsonLoop.Core.LandauTrivialField
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm

/-!
# The linearisation of the Landau critical field at the trivial base

A trivial Landau family `φ` (`RetainedVariational.IsTrivialLandauFamily`, Core
`thm:background-field`(ii) at `V₀ = 1`, `U₀ = 1`) has, for the real rows `Y` near `0`, the relative
average of the data: `X(φ(Y)) = 𝔟_Y` (`LandauCriticalField.relativeAverage_eq`).  At the trivial
configuration the relative average `X = Q(1) + a_c^{-1}𝖢` has the derivative `Q(1)` at `0`, the
remainder `𝖢` vanishing to the second order (`RemainderLink.Cseq_hasFDerivAt`); so the derivative
`H = Dφ(0)` of the family satisfies `Q(1) H Y = D𝔟(0) Y` along the real rows with values in `𝔤`
(Supplement `S-lem:level-lift`(ii), (iii): `Q_k H_k = id` up to the scale).  On a bond `c` above
which the rows vanish, the constraint is `𝔟_Y(c) = a_c^{-1} Y(c)` for small `Y`, and
`Q(1) H Y (c) = a_c^{-1} Y(c)`.

## Main statements

* `RetainedVariational.analyticAt_relativeAverage_oneC`,
  `RetainedVariational.hasFDerivAt_relativeAverage_oneC`: the relative average at the trivial
  configuration is analytic at `0`, with the derivative `Q(1)`.
* `RetainedVariational.retainedBackgroundConstraint_one_apply`: `𝔟_Y(c) = a_c^{-1} Y(c)` at the
  trivial base if `Y` vanishes on the bonds below `c` and `‖Y(c)‖ < log 2`.
* `RetainedVariational.aC_mul_inv_ac`: `a₀/a_c = L^{-j}`, `j` the scale of `c`.
* `RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_eq`: `Q(1) H ℓ = Λ` for a real
  linear map `ℓ` into the rows with values in `𝔤`, `Λ` the derivative of `𝔟 ∘ ℓ` at `0`.
* `RetainedVariational.IsTrivialLandauFamily.Qseq_oneC_fderiv_apply`: `Q(1) H Y (c) = a_c^{-1} Y(c)`
  for the rows `Y = ℓ e` which vanish below the bonds where they are read.
* `RetainedVariational.IsTrivialLandauFamily.inLandauGauge_fderiv`: `H ℓ` is in the linearised
  Landau gauge, `R(1) D^*(1) H ℓ = 0`.
* `RetainedVariational.IsTrivialLandauFamily.fderiv_mem_lie`: `H ℓ` takes its values in `𝔤`.
* `DomainSeq.scale_torus`: the bonds of the layers of the torus sequence of the scale `p` have the
  scale `p`.

## References

* Supplement `S-lem:level-lift`(ii), (iii).
* Core `thm:background-field`(ii), `prop:relative-average-order`(i), `eq:constraint-field`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex SequenceAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The relative average at the trivial configuration is analytic at `0` with the derivative
`Q(1)`** (Core `prop:relative-average-order`(i) at `U = 1`: `X(A) = Q(1)A + a_c^{-1}𝖢(1; A)`, the
remainder analytic with vanishing derivative at `0`).  The levels of the trivial configuration
are trivial (`LevelsBridge.mpow_oneC`), where the relative averages are analytic
(`RelativeAverage.goodAt_oneC`, `RelativeAverage.loopsGood_oneC`), so that
`relativeAverage_expansion_at_zero_of_rows` applies. -/
private theorem relativeAverage_oneC_expansion (S : SeqDom) :
    AnalyticAt ℂ (relativeAverage (N := N) S RelativeAverage.oneC) 0 ∧
      HasFDerivAt (relativeAverage S RelativeAverage.oneC)
        (Qseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat))
          RelativeAverage.oneC).toContinuousLinearMap 0 := by
  have hlev : ∀ j < S.k, RemainderLink.AnLevel (MultiscaleAverages.Mpow (hS S) S.mT S.k
      (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) RelativeAverage.oneC j) (hS S) :=
    fun j _ ↦ by
      rw [LevelsBridge.mpow_oneC]
      exact RemainderLink.anLevel_of_good (fun _ ↦ RelativeAverage.goodAt_oneC _ _)
        fun _ _ ↦ RelativeAverage.loopsGood_oneC _ _ _
  exact relativeAverage_expansion_at_zero_of_rows S _
    (fun c ↦ RemainderLink.remMap_analyticAt S _ _ _ hlev c)
    fun c ↦ RemainderLink.remMap_hasFDerivAt S _ _ _ (fun j hj ↦ (hlev j hj).diffLevel) c

/-- **The relative average at the trivial configuration is analytic at `0`**
(`relativeAverage_oneC_expansion`). -/
theorem analyticAt_relativeAverage_oneC (S : SeqDom) :
    AnalyticAt ℂ (relativeAverage (N := N) S RelativeAverage.oneC) 0 :=
  (relativeAverage_oneC_expansion S).1

/-- **The derivative of the relative average at the trivial configuration is `Q(1)`**
(`relativeAverage_oneC_expansion`). -/
theorem hasFDerivAt_relativeAverage_oneC (S : SeqDom) :
    HasFDerivAt (relativeAverage S RelativeAverage.oneC)
      (Qseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat))
        RelativeAverage.oneC).toContinuousLinearMap 0 :=
  (relativeAverage_oneC_expansion S).2

/-- **The constraint of the data `e^{iY}` at the trivial base** (Core `eq:constraint-field`;
Supplement `S-lem:level-lift`(ii): "at the trivial data the constraint field on a bond `c` of the
single layer is `(1/ia_c) log e^{iY(c)}`"): if `Y` vanishes on the bonds of the scales below that
of `c`, the endpoint factors of `c` are `1` (`RetainedUnit.principalConstraintFactor_eq_one`), and
if `‖Y(c)‖ < log 2` the constraint is `𝔟_Y(c) = a_c^{-1} Y(c)`. -/
theorem retainedBackgroundConstraint_one_apply {S : SeqDom} {Y : LBond S → Mat} {c : LBond S}
    (hY : ∀ c' : LBond S, c'.scale < c.scale → Y c' = 0) (hc : ‖Y c‖ < Real.log 2) :
    retainedBackgroundConstraint 1 Y c = ((c.ac : ℝ) : ℂ)⁻¹ • Y c := by
  have e0 : expU (0 : Mat) = 1 := Units.ext (by simp)
  have hV : ∀ c' : LBond S, c'.scale < c.scale →
      retainedBackgroundMovedData 1 Y c' = (1 : LBond S → GLN) c' := fun c' h ↦ by
    simp [retainedBackgroundMovedData, hY c' h, e0]
  have hIY : ‖Complex.I • Y c‖ < Real.log 2 := by rwa [norm_smul, Complex.norm_I, one_mul]
  unfold retainedBackgroundConstraint principalConstraintField constraintQuotientWithFactor
  rw [RetainedUnit.principalConstraintFactor_eq_one S hV le_rfl,
    RetainedUnit.principalConstraintFactor_eq_one S hV le_rfl]
  simp only [inv_one, one_mul, mul_one, Pi.one_apply, retainedBackgroundMovedData]
  rw [CoreLean.expU_val, Logarithm.principalLog_eq_LogM (norm_exp_sub_one_lt_one hIY),
    LogM_exp hIY, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]

/-- **`a₀/a_c = L^{-j}`**, `j` the scale of the bond `c` (Core `def:operators`: `a_j = L^j a₀`):
the spacing of the fine lattice over that of the bond. -/
theorem aC_mul_inv_ac (S : SeqDom) (c : LBond S) :
    PairConcrete.aC S * ((c.ac : ℝ) : ℂ)⁻¹ = (((S.L : ℝ) ^ c.scale)⁻¹ : ℝ) := by
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hL : (S.L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
  change ((SequenceAverages.a0 S : ℝ) : ℂ) *
    ((((S.L : ℝ) ^ c.scale * SequenceAverages.a0 S : ℝ)) : ℂ)⁻¹ = _
  push_cast
  field_simp

variable {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The linearisation of a trivial Landau family inverts the linear average up to the
constraint** (Supplement `S-lem:level-lift`(ii), (iii); Core `thm:background-field`(ii)): for a
trivial Landau family `φ` with the derivative `H = Dφ(0)`, a real linear map `ℓ` into the rows with
values in `𝔤`, and the derivative `Λ` at `0` of the constraint `e ↦ 𝔟_{ℓ e}` of the data
`e^{iℓ e}`, `Q(1) H (ℓ e) = Λ e`.  For `e` near `0` the relative average of `φ(ℓ e)` is
`𝔟_{ℓ e}` (`LandauCriticalField.relativeAverage_eq`), and the derivative of the relative average
at `0` is `Q(1)` (`hasFDerivAt_relativeAverage_oneC`). -/
theorem IsTrivialLandauFamily.Qseq_oneC_fderiv_eq (hφ : IsTrivialLandauFamily S hG φ)
    (ℓ : E →L[ℝ] (LBond S → Mat)) (hℓ : ∀ e c, ℓ e c ∈ G.lie) {Λ : E →L[ℝ] (LBond S → Mat)}
    (hΛ : HasFDerivAt (fun e ↦ retainedBackgroundConstraint 1 (ℓ e)) Λ 0) (e : E) :
    Qseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) RelativeAverage.oneC
      (fderiv ℂ φ 0 (ℓ e)) = Λ e := by
  obtain ⟨han, h0, hL⟩ := hφ
  have hX := hasFDerivAt_relativeAverage_oneC (N := N) S
  rw [← h0] at hX
  have h1 := (hX.comp 0 han.differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hd := HasFDerivAt.comp (0 : E) (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))
  have heq : (fun e ↦ retainedBackgroundConstraint 1 (ℓ e)) =ᶠ[𝓝 0]
      fun e ↦ relativeAverage S RelativeAverage.oneC (φ (ℓ e)) := by
    have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [ht.eventually hL] with e he
    exact (he (hℓ e)).relativeAverage_eq.symm
  have h := (hd.congr_of_eventuallyEq heq).unique hΛ
  exact DFunLike.congr_fun h e

/-- **The linearisation of a trivial Landau family on the rows which vanish below** (Supplement
`S-lem:level-lift`(ii): `a_k Q_k H_k = id` on the single layer): for a trivial Landau family `φ`
with the derivative `H = Dφ(0)` and a real linear map `ℓ` into the rows with values in `𝔤` which
vanish on the bonds below every bond `c` where they are read,
`Q(1) H (ℓ e) (c) = a_c^{-1} (ℓ e)(c)`.
The constraint of `e^{iℓ e}` is `a_c^{-1} ℓ e` near `0` (`retainedBackgroundConstraint_one_apply`),
so `IsTrivialLandauFamily.Qseq_oneC_fderiv_eq` applies. -/
theorem IsTrivialLandauFamily.Qseq_oneC_fderiv_apply (hφ : IsTrivialLandauFamily S hG φ)
    (ℓ : E →L[ℝ] (LBond S → Mat)) (hℓ : ∀ e c, ℓ e c ∈ G.lie)
    (hsc : ∀ e (c c' : LBond S), c'.scale < c.scale → ℓ e c' = 0) (e : E) (c : LBond S) :
    Qseq S (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) RelativeAverage.oneC
      (fderiv ℂ φ 0 (ℓ e)) c = ((c.ac : ℝ) : ℂ)⁻¹ • ℓ e c := by
  let Λ : E →L[ℝ] (LBond S → Mat) :=
    (ContinuousLinearMap.pi fun c : LBond S ↦
      ((c.ac : ℝ) : ℂ)⁻¹ • (ContinuousLinearMap.proj c : (LBond S → Mat) →L[ℝ] Mat)) ∘L ℓ
  have hev : (fun e ↦ retainedBackgroundConstraint 1 (ℓ e)) =ᶠ[𝓝 0] Λ := by
    have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (Real.log_pos one_lt_two))] with e he
    funext c
    refine retainedBackgroundConstraint_one_apply (hsc e c) ?_
    exact (norm_le_pi_norm (ℓ e) c).trans_lt (mem_ball_zero_iff.1 he)
  exact congrFun (hφ.Qseq_oneC_fderiv_eq ℓ hℓ (Λ.hasFDerivAt.congr_of_eventuallyEq hev) e) c

/-- **The linearisation of a trivial Landau family is in the linearised Landau gauge** (Core
`thm:background-field`(ii): `R D^* 𝓗(𝔟_Y) = 0`; at the trivial configuration the operators `R(1)`
and `D^*(1)` of the Landau gauge do not depend on the field, so the condition is linear): for a
trivial Landau family `φ` with the derivative `H = Dφ(0)` and a real linear map `ℓ` into the rows
with values in `𝔤`, `H (ℓ e)` is in the Landau gauge of `1`, `R(1) D^*(1) H (ℓ e) = 0`.  For `e`
near `0`, `φ(ℓ e)` is in the Landau gauge of `1` (`LandauCriticalField.inLandauGauge`). -/
theorem IsTrivialLandauFamily.inLandauGauge_fderiv (hφ : IsTrivialLandauFamily S hG φ)
    (ℓ : E →L[ℝ] (LBond S → Mat)) (hℓ : ∀ e c, ℓ e c ∈ G.lie) (e : E) :
    InLandauGauge S hG Set.univ RelativeAverage.oneC (fderiv ℂ φ 0 (ℓ e)) := by
  obtain ⟨han, -, hL⟩ := hφ
  -- the linear map `A ↦ R(1) D^*(1) A`
  let T : Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat) :=
    LinearMap.toContinuousLinearMap
      (SFBounds.RsD S hG (fun _ ↦ True) (fun W : GLN ↦ LogM (W : Mat)) RelativeAverage.oneC 1
          (S.ef ⁻¹' Set.univ) ∘ₗ
        SequenceOperators.Ds1L (PairConcrete.aC S) RelativeAverage.oneC)
  have h1 := ((T.hasFDerivAt.comp 0 han.differentiableAt.hasFDerivAt).restrictScalars ℝ)
  have hd := HasFDerivAt.comp (0 : E) (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))
  have heq : (fun e ↦ T (φ (ℓ e))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [ht.eventually hL] with e he
    exact (he (hℓ e)).inLandauGauge
  have h := (hd.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_const 0 0)
  exact DFunLike.congr_fun h e

/-- **The linearisation of a trivial Landau family is real on the real rows** (Core
`thm:background-field`(ii): `𝓗(𝔟_Y)` takes its values in `𝔤` for real `Y`): for a trivial Landau
family `φ` with the derivative `H = Dφ(0)` and a real linear map `ℓ` into the rows with values in
`𝔤`, `H (ℓ e)` takes its values in `𝔤`.  For `e` near `0`, `φ(ℓ e)` does
(`LandauCriticalField.mem_lie`), so the component of `φ(ℓ e)` orthogonal to `𝔤`, `Z - proj Z`
(`GaugeGroup.LieSpace.proj`), vanishes near `0`, and so does its derivative. -/
theorem IsTrivialLandauFamily.fderiv_mem_lie (hφ : IsTrivialLandauFamily S hG φ)
    (ℓ : E →L[ℝ] (LBond S → Mat)) (hℓ : ∀ e c, ℓ e c ∈ G.lie) (e : E) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : fderiv ℂ φ 0 (ℓ e) μ x ∈ G.lie := by
  obtain ⟨han, -, hL⟩ := hφ
  -- the component orthogonal to `𝔤` at `(μ, x)`
  let Ψ : Form1 N (SequenceAverages.N0 S) →L[ℝ] Mat :=
    (ContinuousLinearMap.id ℝ Mat - GaugeGroup.LieSpace.valL ∘L GaugeGroup.LieSpace.projL hG) ∘L
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦
          Mat) x).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) μ))
  have hΨ : ∀ Z : Form1 N (SequenceAverages.N0 S), Z μ x ∈ G.lie → Ψ Z = 0 := fun Z hZ ↦ by
    change Z μ x - GaugeGroup.LieSpace.val (GaugeGroup.LieSpace.proj hG (Z μ x)) = 0
    rw [GaugeGroup.LieSpace.proj_eq_mk hZ, GaugeGroup.LieSpace.val_mk, sub_self]
  have h1 := (han.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd := (Ψ.hasFDerivAt.comp (0 : E)
    (HasFDerivAt.comp (0 : E) (by rw [map_zero]; exact h1) (ℓ.hasFDerivAt (x := 0))))
  have heq : (fun e ↦ Ψ (φ (ℓ e))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
    filter_upwards [ht.eventually hL] with e he
    exact hΨ _ ((he (hℓ e)).mem_lie μ x)
  have h := DFunLike.congr_fun ((hd.congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_const 0 0)) e
  have h' : fderiv ℂ φ 0 (ℓ e) μ x -
      GaugeGroup.LieSpace.val (GaugeGroup.LieSpace.proj hG (fderiv ℂ φ 0 (ℓ e) μ x)) = 0 := h
  rw [sub_eq_zero] at h'
  rw [h']
  exact GaugeGroup.LieSpace.val_mem _

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k}

/-- **The bonds of the layers of the torus sequence of the scale `p` have the scale `p`**: the
layer `Γ_p = T^{(p)}` is the only one (`mem_torus_layerBonds`). -/
theorem scale_torus (c : SequenceIndex.LBond (torus S e he R p hp).toSeqDom) : c.scale = p :=
  mem_torus_layerBonds.1 ((torus S e he R p hp).mem_layerBonds_lbondSite c)

end CoreLean.WilsonLoop.DomainSeq
