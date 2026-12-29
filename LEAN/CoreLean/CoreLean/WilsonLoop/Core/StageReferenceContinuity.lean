module

public import CoreLean.WilsonLoop.Core.AxialMinimiserContinuity
public import CoreLean.WilsonLoop.Core.BackgroundFieldContinuity
public import CoreLean.WilsonLoop.Core.StageMapMeasurability

/-!
# The coordinates of a stage are continuous in the fixed fields — `lem:stage-coordinates`

The coordinates `(W, B) ↦ Ψ(W, g_j B)` of a stage of the operation (Core,
`lem:stage-coordinates`) depend on the data `V` which the stage does not integrate, through the
reference field `V^ref_W`.  This file proves that they are continuous in `V` and `(W, B)` jointly,
on the domain of the coordinates.

**This is `lem:stage-coordinates` with the data as a parameter, which the Core does not state.**
The Core has the continuity in the integrated fields `W` at fixed data
(`thm:fluctuation-coordinates`).  The continuity in the data is what the Supplement's
`S-prop:flat-values` needs: there the integral over the old fields is read as a function of the new
field, which is part of the data.

## Main statements

* `Data.continuousOn_comp_of_forall_le`: a function of the data which reads the orders `≤ p` only is
  continuous along data which are continuous at these orders.
* `MinimiserConstants.continuousOn_stageReference`: the reference field `V^ref_W` is continuous in
  `(V, W)` where the data of `U^{(m+1)}_{n,X}` are regular with `a^v_1`.
* `MinimiserConstants.IsStageNumbers.continuousOn_stageMap`,
  `MinimiserConstants.IsStageNumbers.continuousOn_stageDensity`: the map and the density of the
  coordinates are continuous in `(V, W, B)` on the domains.

## References

* Core, `lem:stage-coordinates`(i), (iii), `eq:stage-jacobian`, `thm:fluctuation-coordinates`,
  `thm:background-field`(iii).
-/

@[expose] public section

open Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open GaugeGroup

/-- **A function of the data which reads the orders `≤ p` only is continuous along data which are
continuous at these orders**: if `f V = f V'` for data equal at the orders `≤ p`, `f` is continuous
on `s`, and `s` reads these orders only, then `f ∘ d` is continuous on the preimage of `s`. -/
theorem Data.continuousOn_comp_of_forall_le {G : GaugeGroup N} {S : Scales} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Data G S → Y} {s : Set (Data G S)} {p : ℕ}
    (hf : ContinuousOn f s) (hfp : ∀ {V V'}, (∀ i ≤ p, V i = V' i) → f V = f V')
    (hsp : ∀ {V V'}, (∀ i ≤ p, V i = V' i) → (V ∈ s ↔ V' ∈ s)) {d : X → Data G S}
    (hd : ∀ i ≤ p, Continuous fun x ↦ d x i) : ContinuousOn (f ∘ d) (d ⁻¹' s) := by
  set d' : X → Data G S := fun x i ↦ if i ≤ p then d x i else 1
  have he (x) : ∀ i ≤ p, d' x i = d x i := fun i hi ↦ ite_eq_left hi
  have hd' : Continuous d' := continuous_pi fun i ↦ by
    by_cases hi : i ≤ p
    · simpa only [d', hi, ↓reduceIte] using hd i hi
    · simpa only [d', hi, ↓reduceIte] using continuous_const
  exact (hf.comp hd'.continuousOn fun x hx ↦ (hsp (he x)).2 hx).congr fun x _ ↦ (hfp (he x)).symm

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {m : ℕ} {hm : P.oldOrder n + m < n}

/-- **The data of `U^{(m+1)}_{n,X}` depend continuously on the data `V` and on `W` jointly on the
scales `i ≤ n`** (Core, the proof of `lem:stage-coordinates`(i)): the joint form of
`continuous_stageLocalData_stageNewData`. -/
theorem continuous_stageLocalData_stageNewData_uncurry {i : ℕ} (hin : i ≤ n) :
    Continuous fun p : Data G C.toScales ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ↦
      hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm p.1 p.2) i := by
  have hnew (i : ℕ) := (continuous_apply i).comp (continuous_stageNewData_uncurry (ℓ := ℓ)
    (P := P.toOperationParams) (X := X) (hj := hm) (G := G))
  simp only [stageLocalData_eq_piecewise, Data.piecewise, hin.trans ℓ.ord_le, ↓reduceDIte]
  exact (GField.continuous_glue _).comp (((GField.continuous_restrict _).comp (hnew i)).prodMk
    ((continuous_cubeData_of_le C 𝔫.cubeTest.hr ℓ.ord_le hin).comp (hnew n)))

end Label.IsSmallOld

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The field `V^{(n)}` on the bonds which meet `Ω_{n+1}` is continuous along data continuous at
the orders which it reads** (Core, `thm:background-field`(iii), `eq:evaluation-field`): for a
connected `G`, with the minimisers in the axial gauge of the mean transports, where the data are
regular with `a^v_1`. -/
theorem IsMinimalOrbit.continuousOn_restrict_evaluationField_comp [ConnectedSpace G.carrier]
    (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} (hK : K.Fits D) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) {n p : ℕ} (hn : n + 1 ≤ S.k) (hΩ : D.Ω (p + 1) = ∅)
    {B : Finset (Fin 4 × Site _)} (hB : B ⊆ (D.stepCoordinateSets n hn).fine) {X : Type*}
    [TopologicalSpace X] {d : X → Data G S} (hd : ∀ i ≤ p, Continuous fun x ↦ d x i) :
    ContinuousOn (fun x ↦ GField.restrict B
      ((evaluationField hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v n hn (d x)).cast
        (S.L_mul_cellNum_succ (by omega)).symm)) {x | IsRegularData hr D W.sites (d x) K.a₁v} := by
  refine Data.continuousOn_comp_of_forall_le (s := {V | IsRegularData hr D W.sites V K.a₁v})
    (h.continuousOn_restrict_evaluationField hK W _ hn hB le_rfl (fun _ hV ↦ hV)
      (h.continuousOn_axialMinimiser hK W (d := id) (D.Ω_eq_empty _ S.k.lt_succ_self)
        fun i _ ↦ continuous_apply i)) (fun {V V'} hV ↦ ?_)
    (fun hV ↦ isRegularData_congr_of_forall_le hV hΩ) hd
  rw [evaluationField, evaluationField, stepBackgroundField, stepBackgroundField,
    axialMinimiser_congr_of_forall_le hV hΩ, Data.background, Data.background, hV 0 p.zero_le]

/-- **`V^{(n)}` on the bonds which meet `Ω_{n+1}` is continuous along data continuous at the orders
which it reads, for tests in the setting of `thm:minimiser`** with the mean transports: the form of
`IsMinimalOrbit.continuousOn_restrict_evaluationField_comp` at the numbers of the tests. -/
theorem continuousOn_restrict_evaluationField_of_minimiserSetting [ConnectedSpace G.carrier]
    {eMc : ℕ} {C : CubeSystem} {H : HistoryTests C G} (hS : H.MinimiserSetting K hr hG eMc)
    (hm : H.UsesMeanTransports) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (hle : eMc ≤ e)
    (D : DomainSeq C.toScales e he R) {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂)
    {n p : ℕ} (hn : n + 1 ≤ C.k) (hΩ : D.Ω (p + 1) = ∅) {B : Finset (Fin 4 × Site _)}
    (hB : B ⊆ (D.stepCoordinateSets n hn).fine) {X : Type*} [TopologicalSpace X]
    {d : X → Data G C.toScales} (hd : ∀ i ≤ p, Continuous fun x ↦ d x i) :
    ContinuousOn (fun x ↦ GField.restrict B
      ((evaluationField H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v n hn
        (d x)).cast (C.L_mul_cellNum_succ (by omega)).symm))
      {x | IsRegularData H.cubeTest.hr D W.sites (d x) K.a₁v} := by
  rw [hS.𝔱_eq hm, hS.cubeTest_eq]
  exact hS.isMinimalOrbit.continuousOn_restrict_evaluationField_comp
    (hS.fits hle (Nat.pos_of_ne_zero (NeZero.ne R)) D) W hn hΩ hB hd

variable {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- **The reference field `V^ref_W` of a stage is continuous in the data `V` and `W` jointly**
(Core, `lem:stage-coordinates`(i) and its proof), where the data of `U^{(m+1)}_{n,X}` are regular
with the constant `a^v_1`. -/
theorem continuousOn_stageReference [ConnectedSpace G.carrier]
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry (hX.stageReference hL 𝔫 m hm))
      {p | p.2 ∈ hX.stageRegularSet hL 𝔫 m hm p.1 K.a₁v} := by
  have hE := continuousOn_restrict_evaluationField_of_minimiserSetting hS h𝔱 hS.eMc_eq.ge
    (hX.stageLocalSeq hL 𝔫 (m + 1)) (hS.stageSupport hX hL (m + 1)) (hm.trans_le ℓ.ord_le)
    (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self)
    (hX.isPartOfStep_stageLocalSeq hL 𝔫 hm).fine_subset
    fun i hi ↦ hX.continuous_stageLocalData_stageNewData_uncurry hL 𝔫 (hm := hm) hi
  have hV : Continuous fun p : Data G C.toScales × ((ℓ.stageCoordinateSets P.toOperationParams X
      (P.oldOrder n + m) hm).coarse → G.carrier) ↦
        (p.1 (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm) :=
    (GField.continuous_cast _).comp ((continuous_apply _).comp continuous_fst)
  have h := (GField.continuous_glue _).comp_continuousOn (hE.prodMk hV.continuousOn)
  dsimp only [Function.comp_def] at h
  exact h.congr fun p _ ↦ hX.stageReference_eq_evaluationReference hL 𝔫
    (hS.minimiserHyp_stageLocalSeq hX hL (m + 1)).toMinimiserUniquenessHyp p.2

/-- The point `(V^ref_W, g_j B)` of the domain of `Ψ` is continuous in the data and the coordinates
jointly on the domain of the coordinates of a stage, for `2 a_⋆ ≤ a^v_1`. -/
theorem IsStageNumbers.continuousOn_stageChartPoint [ConnectedSpace G.carrier] {c : ℝ}
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (ha : 2 * P.aStar ≤ K.a₁v)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) :
    ContinuousOn (fun q : Data G C.toScales ×
        (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
          G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
            hm).starBonds → LieSpace 𝔫.cubeTest.hG)) ↦
        (hX.stageReference hL 𝔫 m hm q.1 q.2.1, 𝔫.g (P.oldOrder n + m) • q.2.2))
      {q | q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} := by
  have hW : ContinuousOn (fun q : Data G C.toScales ×
      (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) × ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m)
          hm).starBonds → LieSpace 𝔫.cubeTest.hG)) ↦ (q.1, q.2.1))
      {q | q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} := by fun_prop
  have h := (continuousOn_stageReference hN.minimiserSetting hN.usesMeanTransports hX hL hm).comp hW
    fun q hq ↦ IsRegularData.mono (hX.stageFactorSet_subset hL 𝔫 hq.1) ha
  dsimp only [Function.comp_def, uncurry] at h
  exact h.prodMk (by fun_prop)

/-- **The map of the coordinates of a stage is continuous in the data and the coordinates jointly**
(Core, `lem:stage-coordinates`(iii), `thm:fluctuation-coordinates`(iii)): `Ψ` is continuous on its
domain (`continuousOn_fluctCoord_prod`), and the reference field is (`continuousOn_stageReference`),
for `2 a_⋆ ≤ a^v_1`. -/
theorem IsStageNumbers.continuousOn_stageMap [ConnectedSpace G.carrier] {c : ℝ}
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (ha : 2 * P.aStar ≤ K.a₁v) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry (hX.stageMap hL 𝔫 m hm))
      {q | q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} := by
  have h := (continuousOn_fluctCoord_prod (hG := 𝔫.cubeTest.hG) 𝔫.cubeTest.hr C.odd_L
    (by have := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le); omega)
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)).comp
      (hN.continuousOn_stageChartPoint ha hX hL hm)
        fun q hq ↦ hN.mem_fluctChartDomain hc hX hL hm hq
  dsimp only [Function.comp_def] at h
  exact h

/-- **The density of the coordinates of a stage is continuous in the data and the coordinates
jointly** (Core, `eq:stage-jacobian`; `continuousOn_fluctJacobian`). -/
theorem IsStageNumbers.continuousOn_stageDensity [ConnectedSpace G.carrier] {c : ℝ}
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (ha : 2 * P.aStar ≤ K.a₁v) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) :
    ContinuousOn (uncurry (hX.stageDensity hL 𝔫 m hm))
      {q | q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1} := by
  have h := (continuousOn_fluctJacobian (hG := 𝔫.cubeTest.hG) 𝔫.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)).comp
      (hN.continuousOn_stageChartPoint ha hX hL hm)
        fun q hq ↦ hN.mem_fluctChartDomain hc hX hL hm hq
  dsimp only [Function.comp_def] at h
  exact continuousOn_const.mul h

end MinimiserConstants

end WilsonLoop

end CoreLean
