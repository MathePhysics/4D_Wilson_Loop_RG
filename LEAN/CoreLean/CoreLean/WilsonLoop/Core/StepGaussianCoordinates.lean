module

public import CoreLean.WilsonLoop.Core.JacobianTermBridge
public import CoreLean.WilsonLoop.Core.OrderZeroStep
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiLp

/-!
# The free Gaussian and the Jacobian terms of a step in the coordinates of the level

## Main statements

* `exists_fldR_isometry`: upstream's real coordinates of a step are linearly isometric to the fields
  on the free bonds with values in `𝔤`.
* `FluctStep.gauss_eq_integral`: the Gaussian integral of the step is the one over these fields.
* `FluctStep.sum_zJ_eq_sum_realJacobianTerm`: the sum of the numbers `𝗓_c` of the step is that of
  the real numbers `realJacobianTerm` of the level.

## Implementation notes

The coefficients of the real field in the trace-orthonormal basis and the functions on the free
bonds with values in the Lie algebra have the same volume. This removes the walk coordinates from
the Gaussian before its quadratic form is compared with that of the level.

## References

[WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`. Core `eq:unit-form`,
`lem:jacobian-factor`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational ComplexGauss ConjAlgebra JacReal JacZ ParamExp

open GaugeGroup WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

section Coordinates

variable (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {Sb : Set (Bd S n)}

open Classical in
/-- The real coordinates of a step are isometric to the Lie algebra fields on its free
bonds, also when the size of the lattice is written differently ([WL]
`eq:gaussian-normalisation`). -/
theorem exists_fldR_isometry (hn : n < S.k) (hSb : Sb ⊆ bStarO S n)
    {m : ℕ} [NeZero m] (e : nn (hS S) S.mT S.k n = m) (T : Finset (Fin 4 × Site m))
    (hT : ∀ b : Bd S n, b ∈ Sb ↔ (b.1, b.2.cast e) ∈ T) :
    ∃ φ : EuclideanSpace ℝ (Cix hG (ulpS S mw hmw hC Sb)) ≃ₗᵢ[ℝ]
        PiLp 2 fun _ : T ↦ LieSpace hG, ∀ x,
      Form1.cast e (fldR hG (ulpS S mw hmw hC Sb) (WithLp.ofLp x)) =
        lieForm hG T (WithLp.ofLp (φ x)) := by
  subst m
  let R := ulpS S mw hmw hC Sb
  let f : EuclideanSpace ℝ (Cix hG R) →ₗ[ℝ] PiLp 2 fun _ : T ↦ LieSpace hG :=
    { toFun := fun x ↦ WithLp.toLp 2 (lieRestrict hG T (fldR hG R (WithLp.ofLp x)))
      map_add' := by
        intro x y
        rw [WithLp.ofLp_add, fldR_add, map_add, WithLp.toLp_add]
      map_smul' := by
        intro r x
        rw [WithLp.ofLp_smul, fldR_smul, Complex.coe_smul, map_smul, WithLp.toLp_smul]
        rfl }
  have hoff (x : Cix hG R → ℝ) (μ y) (h : (μ, y) ∉ T) : fldR hG R x μ y = 0 := by
    rw [fldR_eq_form hG hn (hSb.trans Set.sdiff_subset)]
    exact formOfDataL_of_not _ (b := (μ, y)) (mt (hT _).mp h)
  have hf (x) : lieForm hG T (WithLp.ofLp (f x)) = fldR hG R (WithLp.ofLp x) :=
    lieForm_lieRestrict (fun _ _ ↦ fldR_lie _ _ _) (hoff _)
  have hiso (x) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      ← fluctPairing_self_eq_sum_norm_sq (WithLp.ofLp (f x)),
      fluctPairing_self_eq_sum_hs2_lieForm, hf, sum_sq_fldR hG hn hSb]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
    have h : b ∉ T := mt (hT _).mpr fun h ↦
      hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSb h⟩)
    rw [hoff _ _ _ h, ← traceForm_self, map_zero]
  have hsur : Function.Surjective f := by
    intro B
    let A := lieForm hG T (WithLp.ofLp B)
    refine ⟨WithLp.toLp 2 (coF hG A), ?_⟩
    change WithLp.toLp 2 (lieRestrict hG T (fldR hG R (coF hG A))) = B
    rw [fldR_coF hG hn (hSb.trans Set.sdiff_subset) (lieForm_apply_mem _)
      (fun μ y h ↦ lieForm_apply_of_notMem _ (mt (hT (μ, y)).mpr h)), lieRestrict_lieForm]
  exact ⟨LinearIsometryEquiv.ofSurjective ⟨f, hiso⟩ hsur, fun x ↦ (hf x).symm⟩

end Coordinates

namespace FluctStep

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

variable (X : FluctStep 𝔫 𝒢 𝒞)

/-- The background of the setting is the average of the background of the step
(Core `def:step-setting`). -/
theorem Vref_eq_avg : X.σ.Vref = X.avg := by
  have hU : X.qBg.U = 𝒢.D.U :=
    congrArg Quad.U (pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_G)
  exact X.bg.st.1.trans
    (congrArg (fun V ↦ RetainedUnit.Vq (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k V n) hU)

/-- At a torus step all free bonds of the setting are integrated
([WL] `eq:gaussian-normalisation`). -/
theorem mem_bs_iff_bStar (hΛ : 𝒢.Λ = univ) (b : Bd 𝒢.S n) :
    b ∈ 𝒢.bs ↔ b ∈ X.σ.bStar := by
  obtain ⟨-, hc, hb⟩ := X.bg.st
  rw [X.bs_eq, hΛ]
  simp only [bStarΛ, Set.mem_ofPred_eq, Set.mem_univ, and_self, and_true]
  exact ⟨fun h ↦ ⟨(hb b).2 (Or.inl h.1), fun ⟨c, h', e⟩ ↦ h.2 ⟨c, (hc c).1 h', e⟩⟩,
    fun h ↦ ⟨Or.inl (X.inner.sub (hΛ ▸ Set.mem_univ _)), fun ⟨c, h', e⟩ ↦ h.2 ⟨c, (hc c).2 h', e⟩⟩⟩

open Classical in
/-- The dimension of the real integration space in `gauss` ([WL] `lem:zero-coupling-family`). -/
theorem finrank_gauss :
    Module.finrank ℝ (EuclideanSpace ℝ (Cix hG (ulpS 𝒢.S 𝔫.mw X.hmw X.hC 𝒢.bs))) =
      Module.finrank ℝ (VR hG) * X.nBonds := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, mul_comm,
    Fintype.card_subtype]
  rfl

open Classical in
/-- **Change of variables of the free Gaussian** ([WL] `eq:gaussian-normalisation`).
For any identification of the free bonds with `T`, the integral of the corresponding
quadratic form has measure factor one. The dimension is `dim 𝔤 · nBonds`. -/
theorem gauss_eq_integral (hΛ : 𝒢.Λ = univ)
    {m : ℕ} [NeZero m] (e : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = m)
    (T : Finset (Fin 4 × Site m))
    (hT : ∀ b : Bd 𝒢.S n, b ∈ X.σ.bStar ↔ (b.1, b.2.cast e) ∈ T)
    (Q : (T → LieSpace hG) → ℝ)
    (hQ : ∀ B A, Form1.cast e B = lieForm hG T A →
      (RetainedUnit.unitForm hG 𝒢.S n 𝒢.ΩD 𝒢.D.U
        (current (PairConcrete.aC (oldSeq 𝒢.S n)) hG 𝒢.D.U) X.σ (X.σ.Cmap B)).re = Q A) :
    X.gauss = ∫ A, Real.exp (-Q A / 2) := by
  have hn : n < 𝒢.S.k := 𝒢.step.lt_k
  obtain ⟨φ, hφ⟩ := exists_fldR_isometry hG (hmw := X.hmw) (hC := X.hC) hn X.bs_sub e T
    (fun b ↦ (X.mem_bs_iff_bStar hΛ b).trans (hT b))
  have hs : ∀ b ∈ bStarO 𝒢.S n, b ∈ X.σ.bStar := fun b hb ↦
    (X.mem_bs_iff_bStar hΛ b).mp (by rw [X.bs_eq, hΛ]; exact ⟨hb, trivial, trivial⟩)
  let f := fun A : PiLp 2 fun _ : T ↦ LieSpace hG ↦ Real.exp (-Q (WithLp.ofLp A) / 2)
  refine Eq.trans ?_ ((φ.measurePreserving.integral_comp
    φ.toHomeomorph.measurableEmbedding f).trans
      (PiLp.volume_preserving_toLp_pi.integral_comp
        (MeasurableEquiv.toLp 2 (T → LieSpace hG)).measurableEmbedding f).symm)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h := (congrArg Complex.re (X.quadF_eq X.Vref_eq_avg X.bg.st.2.1 hs x)).trans
    (hQ _ _ (hφ x))
  change Real.exp (-X.quadF x / 2) = _
  change X.quadF x = _ at h
  rw [h]

open Classical in
/-- The dimension is also independent of the choice of walk coordinates
([WL] `lem:zero-coupling-family`). -/
theorem dim_eq_card_star (hΛ : 𝒢.Λ = univ)
    {m : ℕ} [NeZero m] (e : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = m)
    (T : Finset (Fin 4 × Site m))
    (hT : ∀ b : Bd 𝒢.S n, b ∈ X.σ.bStar ↔ (b.1, b.2.cast e) ∈ T) :
    Module.finrank ℝ (VR hG) * X.nBonds = Module.finrank ℝ (LieSpace hG) * T.card := by
  obtain ⟨φ, -⟩ := exists_fldR_isometry hG (hmw := X.hmw) (hC := X.hC) 𝒢.step.lt_k X.bs_sub e T
    (fun b ↦ (X.mem_bs_iff_bStar hΛ b).trans (hT b))
  rw [← X.finrank_gauss, φ.toLinearEquiv.finrank_eq,
    (WithLp.linearEquiv 2 ℝ (T → LieSpace hG)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

/-- **The sum of the numbers `𝗓_c` of a torus step** (Core `lem:jacobian-factor`(iv)) is that of
the real numbers `realJacobianTerm` of our setting, when the setting of the step corresponds to it
(`CastsTo`): the coarse bonds are all those of `T^{(n+1)}`. -/
theorem sum_zJ_eq_sum_realJacobianTerm [ConnectedSpace G.carrier] (hΛ : 𝒢.Λ = univ)
    {m : ℕ} [NeZero m] [NeZero (𝒢.S.L * m)] {r : ℝ} (hr : G.IsLogRadius r)
    {em : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1) = m}
    {e : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = 𝒢.S.L * m}
    {sets : CoordinateSets 𝒢.S.L m} {F V : Config N (𝒢.S.L * m)}
    (H : X.σ.CastsTo em e sets V) (hV : IsRealCoordinateSetting G r sets F V) :
    ∑ c : Bd 𝒢.S (n + 1), JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S) =
      ((∑ c ∈ sets.coarse, realJacobianTerm hG r 𝒢.S.L V c : ℝ) : ℂ) := by
  have hc (c : Bd 𝒢.S (n + 1)) : c ∈ X.σ.cset :=
    (X.bg.st.2.1 c).2 (Or.inl (X.inner.sub (hΛ ▸ Set.mem_univ _)))
  rw [Complex.ofReal_sum, ← X.Vref_eq_avg]
  exact Finset.sum_equiv (Site.bondCastEquiv em)
    (fun c ↦ iff_of_true (Finset.mem_univ c) ((H.mem_cset_iff c).1 (hc c)))
    fun c _ ↦ H.zJ_eq_realJacobianTerm hG 𝒢.step.lt_k hr hV (hc c)

end FluctStep

end CoreLean.WalkFamilies
