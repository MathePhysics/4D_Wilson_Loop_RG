module

public import CoreLean.WilsonLoop.Core.LandauLift
public import CoreLean.WilsonLoop.Core.LandauSystemOne

/-!
# The constraint of the Landau system as a map of the fields of the fine lattice

Supplement `S-lem:top-taylor` (i), `S-lem:level-lift`(ii); Core `thm:background-field`(ii),
`prop:relative-average-order`(i), `eq:constraint-field`.  The configuration `U(B) = e^{ia₀𝓗(ℓB)}`
in the Landau gauge of the top level of the chain is a Landau critical field of the data `e^{iℓB}`
(`RetainedVariational.LandauCriticalField`): among its defining equations is the constraint
`X(𝓗(ℓB)) = 𝔟_{ℓB}`, `X = Q(1) + a_c⁻¹𝖢` the relative average at `1` and `𝔟_Y = a_c⁻¹Y` the
constraint of the data on the single layer `Γ_{n+1} = T^{(n+1)}` of the torus sequence of the chain.

This file reads the constraint on the `ℓ²` fields of the tower.  The **constraint map**
`F₁(X) = L^{2(n+1)} a₀ X(a₀⁻¹X)`, the relative average of a field `X` of the fine lattice read on
the bonds of `T^{(n+1)}` (`chainConstraintMap`), is real analytic at `0`
(`analyticAt_chainConstraintMap`), its derivative at `0` is the average `E₁ = Q_{n+1}(1)` of the
tower (`hasFDerivAt_chainConstraintMap`, the remainder `𝖢` vanishing to the second
order), and at the lift `Φ(B)` of a field `B` of the top lattice it is `L^{n+1}B`
(`eventually_chainConstraintMap_formCast_landauLift`): the constraint is linear in `B`.

## Main definitions

* `ZeroCouplingSetting.chainFineForm P n m`: a field of the fine lattice of the tower as a form of
  the fine lattice of the torus sequence of the chain.
* `ZeroCouplingSetting.chainTopRows P n m`: the rows on the bonds of the single layer of the torus
  sequence as an `ℓ²` field of the level `n + 1` of the tower, projected onto `𝔤`.
* `ZeroCouplingSetting.chainConstraintMap P n m`: the constraint map `F₁`.

## Main statements

* `ZeroCouplingSetting.chainAverageOne_toLp`: `E₁ = L^{2(n+1)} Q(1)`, read through the two
  transports.
* `ZeroCouplingSetting.chainTopRows_layerRows`: the rows of a field of `T^{(n+1)}` read back.
* `ZeroCouplingSetting.eq_zero_of_chainTopRows_eq_zero`: `chainTopRows` is injective on the rows
  with values in `𝔤`.
* `ZeroCouplingSetting.eventually_exists_landauCriticalField_chainFineForm`: the lift `Φ(B)`, read
  on the torus sequence, is `a₀𝓗` for a Landau critical field `𝓗` of the data `e^{iℓB}`.
* `ZeroCouplingSetting.analyticAt_chainConstraintMap`,
  `ZeroCouplingSetting.hasFDerivAt_chainConstraintMap`: `F₁` is analytic at `0` with `DF₁(0) = E₁`.
* `ZeroCouplingSetting.eventually_chainConstraintMap_formCast_landauLift`: `F₁(Φ(B)) = L^{n+1}B`
  near `0`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-lem:level-lift`(ii).
* Core `thm:background-field`(ii), `prop:relative-average-order`(i), `eq:constraint-field`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transports between the tower and the torus sequence -/

/-- The fine lattice of the torus sequence of the chain is the lattice `T^{(0)}` of the tower. -/
theorem N0_chainTorus_eq_levelSize (n m : ℕ) :
    SequenceAverages.N0 (P.chainTorus n m).toSeqDom = P.levelSize n m 0 :=
  (P.chainTorus n m).size_eq_N0.symm.trans (P.chainScales n m).size_eq_nn

/-- **A field of the fine lattice of the tower as a form of the torus sequence**: the values in
`𝔤` read as matrices (`LieSpace.val`), on the fine lattice of the torus sequence of the chain. -/
def chainFineForm (n m : ℕ) :
    (Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      Form1 N (SequenceAverages.N0 (P.chainTorus n m).toSeqDom) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X μ x ↦ LieSpace.val (X (μ, x.cast (P.N0_chainTorus_eq_levelSize n m)))
      map_add' := fun _ _ ↦ by funext μ x; simp
      map_smul' := fun _ _ ↦ by funext μ x; simp }

@[simp]
theorem chainFineForm_apply (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 (P.chainTorus n m).toSeqDom)) :
    P.chainFineForm n m X μ x =
      LieSpace.val (X (μ, x.cast (P.N0_chainTorus_eq_levelSize n m))) :=
  rfl

/-- **`chainFineForm` is the transport of the values** (`valForm`) along
`N0_chainTorus_eq_levelSize`. -/
theorem chainFineForm_eq_cast (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    P.chainFineForm n m X = Form1.cast (P.N0_chainTorus_eq_levelSize n m).symm
      (valForm G.lieInput_of_compactSpace X) := by
  funext μ x
  rw [Form1.cast_apply_eq]
  rfl

/-- **The rows on the single layer of the torus sequence as a field of the level `n + 1`**: the
row at the bond `(μ, y)` of `Γ_{n+1} = T^{(n+1)}` (`DomainSeq.toLBond`,
`DomainSeq.mem_torus_layerBonds`), projected onto `𝔤`, as an `ℓ²` field of the level `n + 1` of
the tower. -/
def chainTopRows (n m : ℕ) :
    (SequenceIndex.LBond (P.chainTorus n m).toSeqDom → Mat) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R ↦ WithLp.toLp 2 fun b ↦ LieSpace.proj G.lieInput_of_compactSpace
        (R ((P.chainTorus n m).toLBond (P.le_chainScales_k m le_rfl)
          (b.1, b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm)
          (DomainSeq.mem_torus_layerBonds.2 rfl)))
      map_add' := fun _ _ ↦ by ext b; simp
      map_smul' := fun _ _ ↦ by ext b; simp }

@[simp]
theorem chainTopRows_apply (n m : ℕ) (R : SequenceIndex.LBond (P.chainTorus n m).toSeqDom → Mat)
    (b : Fin 4 × Site (P.levelSize n m (n + 1))) :
    (P.chainTopRows n m R).ofLp b = LieSpace.proj G.lieInput_of_compactSpace
      (R ((P.chainTorus n m).toLBond (P.le_chainScales_k m le_rfl)
        (b.1, b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm)
        (DomainSeq.mem_torus_layerBonds.2 rfl))) :=
  rfl

/-- **Every bond of the single layer of the torus sequence is read by `chainTopRows`**: the
bonds of the layers of the torus sequence of the chain have the scale `n + 1`
(`DomainSeq.scale_torus`), and are those of `T^{(n+1)}` (`DomainSeq.layerBondEquiv`). -/
theorem exists_chainTopRows_apply_eq (n m : ℕ)
    (R : SequenceIndex.LBond (P.chainTorus n m).toSeqDom → Mat)
    (c : SequenceIndex.LBond (P.chainTorus n m).toSeqDom) :
    ∃ b, (P.chainTopRows n m R).ofLp b = LieSpace.proj G.lieInput_of_compactSpace (R c) := by
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  obtain rfl : j = n + 1 := DomainSeq.scale_torus ⟨(j, y, μ), hc⟩
  have hk : n + 1 ≤ (P.chainScales n m).k := P.le_chainScales_k m le_rfl
  refine ⟨(μ, ((P.chainTorus n m).lbondSite ⟨(n + 1, y, μ), hc⟩).cast
    (Scales.cellNum_eq_nn hk)), ?_⟩
  rw [chainTopRows_apply]
  congr 2
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  have hx := Site.cast_symm_cast (Scales.cellNum_eq_nn hk)
    ((P.chainTorus n m).lbondSite ⟨(n + 1, y, μ), hc⟩ : Site ((P.chainScales n m).cellNum (n + 1)))
  exact (congrArg (fun x ↦ (P.chainScales n m).emb (((P.chainScales n m).cells (n + 1) hk).centre
    x)) hx).trans ((P.chainTorus n m).emb_centre_lbondSite ⟨(n + 1, y, μ), hc⟩)

/-- **A row with values in `𝔤` which `chainTopRows` reads as `0` is `0`**
(`exists_chainTopRows_apply_eq`). -/
theorem eq_zero_of_chainTopRows_eq_zero {n m : ℕ}
    {R : SequenceIndex.LBond (P.chainTorus n m).toSeqDom → Mat} (hR : ∀ c, R c ∈ G.lie)
    (h : P.chainTopRows n m R = 0) : R = 0 := by
  funext c
  obtain ⟨b, hb⟩ := P.exists_chainTopRows_apply_eq n m R c
  rw [h, PiLp.zero_apply, LieSpace.proj_eq_mk (hR c)] at hb
  exact (congrArg LieSpace.val hb).symm.trans (by simp)

/-- **The rows of a field of `T^{(n+1)}` read back are the field**, on the level `n + 1` of the
tower (`topFieldCast`). -/
theorem chainTopRows_layerRows (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.chainTopRows n m ((P.chainTorus n m).layerRows G.lieInput_of_compactSpace (n + 1) B) =
      P.topFieldCast n m B := by
  ext b
  rw [chainTopRows_apply, DomainSeq.layerRows_apply, DomainSeq.lieRows_toLBond, Pi.single_eq_same,
    LieSpace.proj_val, topFieldCast_apply, WithLp.ofLp_toLp, formCast_apply]

/-- **`E₁ = L^{2(n+1)} Q(1)`** (Core `eq:composite-linear-part` at `U = 1`,
`prop:momentum-space`(i)): the average `Q_{n+1}(1)` of the tower (`chainAverageOne`) is
`L^{2(n+1)}` times the linear part `Q(1)` of the relative average of the torus sequence at `1`,
read through the transports (`chainAverageOne_toLp_formCast`,
`DomainSeq.Qseq_oneC_eq_levelAverage`; the projection onto `𝔤` commutes with the averages,
`Scales.comp_levelAverage`). -/
theorem chainAverageOne_toLp (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    P.chainAverageOne n m (WithLp.toLp 2 X) =
      (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) • P.chainTopRows n m
        (SequenceAverages.Qseq (P.chainTorus n m).toSeqDom (fun _ ↦ True)
          (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (P.chainFineForm n m X)) := by
  set A := (formCast (LieSpace G.lieInput_of_compactSpace) (P.chainScales n m).size_eq_nn).symm X
  have hX : X = formCast _ (P.chainScales n m).size_eq_nn A :=
    (LinearEquiv.apply_symm_apply _ _).symm
  have hF : P.chainFineForm n m X = fun μ x ↦
      (LieSpace.val ∘ A) (μ, x.cast (P.chainTorus n m).size_eq_N0.symm) := by
    funext μ x
    rw [chainFineForm_apply, hX, formCast_apply, Site.cast_cast]
    rfl
  rw [hX, chainAverageOne_toLp_formCast, ← hX, hF]
  congr 1
  refine PiLp.ext fun b ↦ ?_
  rw [chainTopRows_apply, DomainSeq.Qseq_oneC_eq_levelAverage, DomainSeq.lbondSite_toLBond,
    WithLp.ofLp_toLp, formCast_apply]
  have e := congrFun (Scales.comp_levelAverage (LieSpace.proj G.lieInput_of_compactSpace)
    ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)) (LieSpace.val ∘ A))
    (b.1, b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm)
  rw [show (LieSpace.proj G.lieInput_of_compactSpace ∘ LieSpace.val ∘ A) = A from
    funext fun _ ↦ LieSpace.proj_val _] at e
  exact e.symm

/-! ### The constraint map -/

/-- **The constraint map** `F₁(X) = L^{2(n+1)} a₀ X(a₀⁻¹X)` (Core `thm:background-field`(ii),
`prop:relative-average-order`(i): the constraint `X(A) = 𝔟` of a Landau critical field): the
relative average `X = Q(1) + a_c⁻¹𝖢` at `1` (`RetainedGauge.relativeAverage`) of the form `a₀⁻¹X`
of the torus sequence of the chain (`chainFineForm`), read on the bonds of `T^{(n+1)}`
(`chainTopRows`).  The normalisations make its derivative at `0` the average `E₁ = Q_{n+1}(1)` of
the tower (`hasFDerivAt_chainConstraintMap`), and its value at the lift `Φ(B)` of a field `B` of
the top lattice `L^{n+1}B` (`eventually_chainConstraintMap_formCast_landauLift`). -/
def chainConstraintMap (n m : ℕ)
    (X : Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) • P.chainTopRows n m
    (PairConcrete.aC (P.chainTorus n m).toSeqDom •
      RetainedGauge.relativeAverage (P.chainTorus n m).toSeqDom RelativeAverage.oneC
        ((PairConcrete.aC (P.chainTorus n m).toSeqDom)⁻¹ • P.chainFineForm n m X))

/-- **`F₁` is real analytic at `0`** (Core `prop:relative-average-order`(i)): the relative average
at `1` is holomorphic at `0` (`RetainedVariational.analyticAt_relativeAverage_oneC`), and the other
factors are linear. -/
theorem analyticAt_chainConstraintMap (n m : ℕ) : AnalyticAt ℝ (P.chainConstraintMap n m) 0 := by
  have hι : AnalyticAt ℝ (fun X ↦ (PairConcrete.aC (P.chainTorus n m).toSeqDom)⁻¹ •
      P.chainFineForm n m X) 0 :=
    ((P.chainFineForm n m).analyticAt 0).const_smul
      (c := (PairConcrete.aC (P.chainTorus n m).toSeqDom)⁻¹)
  have hR : AnalyticAt ℝ (fun X ↦ RetainedGauge.relativeAverage (P.chainTorus n m).toSeqDom
      RelativeAverage.oneC ((PairConcrete.aC (P.chainTorus n m).toSeqDom)⁻¹ •
        P.chainFineForm n m X)) 0 :=
    AnalyticAt.comp_of_eq
      (RetainedVariational.analyticAt_relativeAverage_oneC _).restrictScalars hι (by simp)
  exact (((P.chainTopRows n m).analyticAt _).comp
    (hR.const_smul (c := PairConcrete.aC (P.chainTorus n m).toSeqDom))).const_smul
      (c := (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ))

/-- **`DF₁(0) = E₁`** (Core `prop:relative-average-order`(i): the derivative of the relative
average at `1` is its linear part `Q(1)`; `eq:composite-linear-part`): the derivative at `0` of the
constraint map is the average `Q_{n+1}(1)` of the tower (`chainAverageOne`), read on the fields of
the fine lattice (`hasFDerivAt_relativeAverage_oneC`, `chainAverageOne_toLp`; `Q(1)` is complex
linear, so that the factors `a₀` and `a₀⁻¹` cancel). -/
theorem hasFDerivAt_chainConstraintMap (n m : ℕ) :
    HasFDerivAt (P.chainConstraintMap n m)
      (LinearMap.toContinuousLinearMap (P.chainAverageOne n m ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin 4 × Site (P.levelSize n m 0) →
          LieSpace G.lieInput_of_compactSpace)).symm.toLinearMap)) 0 := by
  set S := (P.chainTorus n m).toSeqDom
  have hR := (RetainedVariational.hasFDerivAt_relativeAverage_oneC (N := N) S).restrictScalars ℝ
  have hι : HasFDerivAt (fun X ↦ (PairConcrete.aC S)⁻¹ • P.chainFineForm n m X)
      ((PairConcrete.aC S)⁻¹ • P.chainFineForm n m) 0 :=
    (P.chainFineForm n m).hasFDerivAt.const_smul (PairConcrete.aC S)⁻¹
  have h := ((P.chainTopRows n m).hasFDerivAt.comp 0
    ((HasFDerivAt.comp 0 (by simpa only [map_zero, smul_zero] using hR) hι).const_smul
      (PairConcrete.aC S))).const_smul
      (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
  have ha : PairConcrete.aC S ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap', map_smul,
    smul_inv_smul₀ ha]
  exact (P.chainAverageOne_toLp n m X).symm

/-- **Near `0` the lift is `a₀` times a Landau critical field** (Core `thm:background-field`(ii);
Supplement `S-lem:level-lift`: `B_0 = a₀𝓗_k`): in the regime, on every torus of the chain, for `B`
near `0` the lift `Φ(B)` of `B` in the Landau gauge, transported to the lattice `T^{(0)}` of the
tower (`landauLift`; this is `chainLogField`) and read on the fine lattice of the torus sequence
(`chainFineForm`), is `a₀A` for a Landau critical field `A` of the data `e^{iℓB}`
(`RetainedVariational.LandauCriticalField`), `ℓB` the rows of `B` on the torus sequence.

`A = 𝓗(ℓB)`, the Landau-gauge field: near `0`, `Φ(B)` is `a₀𝓗(ℓB)` projected on `𝔤`
(`eventually_landauLift_eq`), and `𝓗(ℓB)` is a Landau critical field with values in `𝔤`
(`RetainedVariational.IsLandauFamily`), where the projection is the identity. -/
theorem eventually_exists_landauCriticalField_chainFineForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      ∃ A, RetainedVariational.LandauCriticalField (P.chainTorus n m).toSeqDom
          G.lieInput_of_compactSpace 1 RelativeAverage.oneC
          ((P.chainTorus n m).layerRows G.lieInput_of_compactSpace (n + 1) B) A ∧
        P.chainFineForm n m (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) =
          PairConcrete.aC (P.chainTorus n m).toSeqDom • A := by
  obtain ⟨Mc, _, _, hspec⟩ := RetainedVariational.exists_trivialLandauField_spec
    G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier L
  filter_upwards [ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ h ↦ h⟩,
    eventually_landauLift_eq] with P hMc hlift n m
  set D := P.chainTorus n m
  obtain ⟨⟨-, -, hL⟩, -, -⟩ := hspec D.toSeqDom rfl hMc P.twentySeven_le_R
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hlift n m, ht.eventually hL] with B hB hc
  have hc := hc fun c ↦ D.lieRows_mem_lie _ c
  refine ⟨_, hc, funext fun μ ↦ funext fun x ↦ ?_⟩
  rw [chainFineForm_apply]
  rw [formCast_landauLift_apply, hB]
  simp only [Site.cast_cast, Site.cast_rfl, Pi.smul_apply]
  rw [LieSpace.proj_eq_mk (G.smul_mem_lie (hc.mem_lie _ _) _)]
  rfl

/-- **`F₁(Φ(B)) = L^{n+1}B` near `0`** (Core `thm:background-field`(ii), `eq:constraint-field`;
Supplement `S-lem:level-lift`(ii)): in the regime, on every torus of the chain, for `B` near `0`
the constraint map at the lift `Φ(B)` of `B` in the Landau gauge, transported to the lattice
`T^{(0)}` of the tower (`landauLift`; this is `chainLogField`), is `L^{n+1}B`, `B` read on the
level `n + 1` (`topFieldCast`).

Near `0`, `Φ(B) = a₀A` for a Landau critical field `A` of the data `e^{iℓB}`
(`eventually_exists_landauCriticalField_chainFineForm`): the relative average of `A` at `1` is the
constraint `𝔟_{ℓB}`, which is `a_{n+1}⁻¹ℓB` on the single layer
(`retainedBackgroundConstraint_one_apply`), with `a₀/a_{n+1} = L^{-(n+1)}`
(`RetainedVariational.aC_mul_inv_ac`) and `L^{2(n+1)}L^{-(n+1)} = L^{n+1}`. -/
theorem eventually_chainConstraintMap_formCast_landauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
      P.chainConstraintMap n m
          (formCast _ (P.chainScales n m).size_eq_nn (P.landauLift n m B)) =
        ((L : ℝ) ^ (n + 1)) • P.topFieldCast n m B := by
  filter_upwards [eventually_exists_landauCriticalField_chainFineForm] with P hP n m
  set D := P.chainTorus n m
  set S := D.toSeqDom
  set ℓ := D.layerRows G.lieInput_of_compactSpace (n + 1)
  have ht : Tendsto ℓ (𝓝 0) (𝓝 0) := ℓ.continuous.tendsto' 0 0 (map_zero _)
  filter_upwards [hP n m, ht.eventually (Metric.ball_mem_nhds 0 (Real.log_pos one_lt_two))]
    with B ⟨A, hc, hF⟩ hball
  have ha : PairConcrete.aC S ≠ 0 :=
    Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [chainConstraintMap, hF, inv_smul_smul₀ ha, hc.relativeAverage_eq]
  refine PiLp.ext fun b ↦ ?_
  have hk : n + 1 ≤ (P.chainScales n m).k := P.le_chainScales_k m le_rfl
  set c := D.toLBond hk (b.1, b.2.cast (Scales.cellNum_eq_nn hk).symm)
    (DomainSeq.mem_torus_layerBonds.2 rfl)
  have hℓc : ℓ B c = LieSpace.val ((P.topFieldCast n m B).ofLp b) := by
    change D.layerRows _ (n + 1) B c = _
    rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_toLBond, Pi.single_eq_same,
      topFieldCast_apply, WithLp.ofLp_toLp, formCast_apply]
  have hY : ∀ c' : SequenceIndex.LBond S, c'.scale < c.scale → ℓ B c' = 0 := fun c' h ↦ by
    have h₁ := DomainSeq.scale_torus c
    have h₂ := DomainSeq.scale_torus c'
    omega
  rw [PiLp.smul_apply, chainTopRows_apply, Pi.smul_apply,
    RetainedVariational.retainedBackgroundConstraint_one_apply hY
      (((norm_le_pi_norm (ℓ B) c)).trans_lt (mem_ball_zero_iff.1 hball)),
    smul_smul, RetainedVariational.aC_mul_inv_ac, hℓc, Complex.coe_smul, map_smul,
    LieSpace.proj_val, PiLp.smul_apply, smul_smul]
  congr 1
  have hL : ((L : ℝ) ^ (n + 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := P.three_le_L; omega))
  change (((P.chainScales n m).L ^ (2 * (n + 1)) : ℕ) : ℝ) *
    (((P.chainScales n m).L : ℝ) ^ (n + 1))⁻¹ = _
  rw [P.chainScales_L, Nat.cast_pow, pow_mul', sq, mul_assoc, mul_inv_cancel₀ hL, mul_one]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
